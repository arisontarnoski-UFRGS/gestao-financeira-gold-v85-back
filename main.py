"""
Gestão Financeira Gold API  (v8.4.1)

v8.4.1:
- Blindagem na consulta à SEFAZ/RS contra ConnectionResetError(104) e quedas intermitentes:
  retentativa automática (até 3x com pausa), cabeçalhos completos de navegador,
  Connection: close (evita sockets zumbis) e fechamento seguro da sessão HTTP.
- Resolução de iframe usando a URL final após redirecionamentos da SEFAZ/RS.

v8.4:
- Cache de memoria_da_planilha protegido com threading.Lock e backoff de 15s em falha.
- Removidos "PARQUE" e "LIVRARIA" de REGRAS_LOJA_PRIORITARIA (evita falsos positivos).
- Validação de tamanho de chaves e valores em /api/salvar-configuracoes.
- Extração de CNPJ tolerante a espaços e fallback journal_mode=DELETE no SQLite.

v8.3:
- Nova rota /api/salvar-configuracoes para sincronizar configurações na planilha.
"""
import hmac
import json
import logging
import os
import re
import sqlite3
import threading
import time
import unicodedata
from contextlib import closing
from datetime import datetime
from decimal import Decimal, InvalidOperation
from typing import Any, Dict, List, NamedTuple, Optional, Tuple
from urllib.parse import urljoin, urlparse

import requests
from bs4 import BeautifulSoup
from fastapi import BackgroundTasks, Depends, FastAPI, Header, HTTPException
from fastapi.middleware.cors import CORSMiddleware
from pydantic import BaseModel, Field

VERSAO = "8.4.1"
log = logging.getLogger("nfce")

# --------------------------------------------------------------------------- #
# Configuração (variáveis de ambiente)
# --------------------------------------------------------------------------- #
ALLOWED_ORIGINS = [o.strip() for o in os.getenv("ALLOWED_ORIGINS", "*").split(",") if o.strip()]
APP_TOKEN = os.getenv("APP_TOKEN", "").strip()
WEBHOOK_URL_ENV = os.getenv("WEBHOOK_URL", "").strip()
WEBHOOK_SECRET = os.getenv("WEBHOOK_SECRET", "").strip()
DOMINIOS_SEFAZ = tuple(
    d.strip().lower()
    for d in os.getenv(
        "SEFAZ_DOMINIOS",
        "sefaz.rs.gov.br,svrs.rs.gov.br,dfe-portal.svrs.rs.gov.br,dfe.svrs.rs.gov.br,fazenda.rs.gov.br",
    ).split(",")
    if d.strip()
)
HEADERS_HTTP = {
    "User-Agent": (
        "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
        "(KHTML, like Gecko) Chrome/131.0.0.0 Safari/537.36"
    ),
    "Accept": "text/html,application/xhtml+xml,application/xml;q=0.9,image/avif,image/webp,*/*;q=0.8",
    "Accept-Language": "pt-BR,pt;q=0.9,en-US;q=0.8,en;q=0.7",
    "Cache-Control": "no-cache",
    "Pragma": "no-cache",
    "Upgrade-Insecure-Requests": "1",
    "Connection": "close",
}
SEFAZ_MAX_TENTATIVAS = 3
SEFAZ_TIMEOUT_S = (10, 20)
SEFAZ_STATUS_RETENTAR = (429, 500, 502, 503, 504)
FORMAS_PAGAMENTO = ("À vista", "Crédito")
MAX_PARCELAS = 24
MAX_ITENS_NOTA = 500
_ID_COMPRA = re.compile(r"ONLINE-[A-Za-z0-9-]{6,80}")
_ID_FIXA = re.compile(r"FIXA-REC-[A-Za-z0-9-]{6,120}")
_ID_REC = re.compile(r"REC-[A-Za-z0-9-]{6,80}")
_ID_SEMNOTA = re.compile(r"SEMNOTA-[A-Za-z0-9-]{6,80}")
_MES_REF = re.compile(r"(0[1-9]|1[0-2])/\d{4}")
ORIGENS_VALIDAS = ("NFC-e", "Sem Nota")
FREQUENCIAS = ("Mensal", "Anual")


def _caminho_db() -> str:
    if os.getenv("CATEGORIAS_DB"):
        return os.environ["CATEGORIAS_DB"]
    if os.path.isdir("/data") and os.access("/data", os.W_OK):
        return "/data/categorias_aprendidas.db"
    return "categorias_aprendidas.db"


DB_PATH = _caminho_db()

if "*" in ALLOWED_ORIGINS:
    log.warning("ALLOWED_ORIGINS='*': defina o domínio do seu front em produção.")
if not APP_TOKEN:
    log.warning("APP_TOKEN não definido: qualquer pessoa com a URL pode usar a API.")

app = FastAPI(title="Gestão Financeira Gold API", version=VERSAO)
app.add_middleware(
    CORSMiddleware,
    allow_origins=ALLOWED_ORIGINS,
    allow_credentials=False,
    allow_methods=["*"],
    allow_headers=["*"],
)


def exigir_token(x_app_token: Optional[str] = Header(default=None)):
    """Se APP_TOKEN estiver configurado, exige o header X-App-Token."""
    if not APP_TOKEN:
        return
    recebido = (x_app_token or "").encode("utf-8")
    if not hmac.compare_digest(recebido, APP_TOKEN.encode("utf-8")):
        raise HTTPException(status_code=401, detail="Senha de acesso inválida ou ausente.")


# --------------------------------------------------------------------------- #
# Utilidades
# --------------------------------------------------------------------------- #
def _sem_acento_upper(texto: str) -> str:
    nfkd = unicodedata.normalize("NFKD", texto or "")
    return "".join(c for c in nfkd if not unicodedata.combining(c)).upper()


def normalizar_texto(texto: str) -> str:
    """Maiúsculas, sem acentos, sem pontuação (mantém / para 'C/ GAS')."""
    limpo = re.sub(r"[^A-Z0-9/ ]+", " ", _sem_acento_upper(texto))
    return re.sub(r"\s+", " ", limpo).strip()


def brl_para_decimal(valor) -> Optional[Decimal]:
    """'1.234,56' / 'R$ 12,90' / '1.234' -> Decimal. None se não for número."""
    if valor is None:
        return None
    s = re.sub(r"[^\d,.\-]", "", str(valor))
    if not re.search(r"\d", s):
        return None
    if "," in s:
        s = s.replace(".", "").replace(",", ".")
    elif re.fullmatch(r"-?\d{1,3}(\.\d{3})+", s):
        s = s.replace(".", "")
    try:
        return Decimal(s)
    except InvalidOperation:
        return None


def formatar_brl(d: Decimal) -> str:
    return f"{d.quantize(Decimal('0.01')):.2f}".replace(".", ",")


# --------------------------------------------------------------------------- #
# Regras de categorização  (EDITE AQUI)
#   Termos casam por PALAVRA INTEIRA (CUCA não casa em ACUCAR) e aceitam plural com S.
#   Terminado em * = prefixo ("BOVIN*" -> BOVINA, BOVINO).
# --------------------------------------------------------------------------- #
REGRAS_LOJA_PRIORITARIA_BRUTAS = [
    ("Restaurante", ["RESTAURANTE", "CHURRASCARIA", "PIZZARIA", "HAMBURGUERIA", "LANCHERIA",
                     "LANCHONETE", "BISTRO", "SUSHI", "CANTINA"]),
    ("Lazer / Viagens", ["HOTEL", "POUSADA", "RESORT", "CINEMA", "TURISMO"]),
    ("Higiene & Perfumaria", ["BOTICARIO", "NATURA"]),
]

REGRAS_PRODUTO_BRUTAS = [
    ("Açougue", ["PICANHA", "ALCATRA", "CONTRA FILE", "COXAO", "PATINHO", "COSTELA", "CARNE", "BOVIN*",
                 "SUIN*", "LOMBO", "BISTECA", "LINGUICA", "SALSICHA", "FRANGO", "SASSAMI", "FILEZINHO",
                 "COXA", "SOBRECOXA", "PEITO DE FRANGO", "CHICKEN", "BACON", "PEIXE", "TILAPIA",
                 "SALMAO", "HAMBURGUER"]),
    ("Laticínios & Frios", ["LEITE", "QUEIJO", "QUEIJO PRATO", "MUSSARELA", "PARMESAO", "PROVOLONE", "REQUEIJAO",
                            "MANTEIGA", "MARGARINA", "IOGURTE", "BEBIDA LACTEA", "LEITE FERMENTADO", "NATA",
                            "CREME DE LEITE", "LEITE CONDENSADO", "PRESUNTO", "MORTADELA", "SALAME",
                            "PEITO DE PERU", "RICOTA", "COALHADA"]),
    ("Bebidas", ["REFRESCO", "SUCO", "REFRIGERANTE", "REFRIG*", "COCA", "PEPSI", "GUARANA", "FANTA",
                 "SPRITE", "AGUA MINERAL", "AGUA COM GAS", "AGUA C/ GAS", "AGUA S/ GAS", "AGUA DE COCO",
                 "CERVEJA", "VINHO", "ESPUMANTE", "CHOPP", "ENERGETICO", "CHA", "ISOTONICO", "NECTAR",
                 "VODKA", "WHISKY", "CACHACA", "H2OH", "MATE LEAO"]),
    ("Hortifrúti", ["BANANA", "MACA", "LARANJA", "LIMAO", "MANGA", "MAMAO", "MELANCIA", "MELAO", "UVA",
                    "MORANGO", "ABACAXI", "PERA", "ABACATE", "TOMATE", "CEBOLA", "BATATA", "CENOURA",
                    "BETERRABA", "ALFACE", "RUCULA", "COUVE", "BROCOLIS", "REPOLHO", "PEPINO", "PIMENTAO",
                    "ABOBRINHA", "MORANGA", "MANDIOCA", "AIPIM", "ALHO", "CHEIRO VERDE", "TEMPERO VERDE",
                    "HORTIFRUTI", "VERDURA", "LEGUME", "FRUTA", "OVO"]),
    ("Padaria", ["PAO", "PAES", "FRANCES", "CACETINHO", "CACHORRO QUENTE", "HAMBURGUER PAO", "BOLO", "CUCA",
                 "SONHO", "CROISSANT", "ROSCA", "BISNAGUINHA", "TORRADA", "TORTA", "SALGADO", "COXINHA",
                 "PASTEL", "EMPADA", "SANDUICHE", "BROA", "CHIPA", "PAO DE QUEIJO"]),
    ("Limpeza", ["DETERGENTE", "SABAO", "AMACIANTE", "AGUA SANITARIA", "DESINFETANTE", "ESPONJA", "LIMPADOR",
                 "ALVEJANTE", "SACO LIXO", "PAPEL TOALHA", "GUARDANAPO", "LUSTRA MOVEIS", "MULTIUSO",
                 "INSETICIDA", "CLORO", "VASSOURA", "RODO"]),
    ("Higiene & Perfumaria", ["SABONETE", "SHAMPOO", "CONDICIONADOR", "CREME DENTAL", "PASTA DE DENTE",
                              "ESCOVA DENTAL", "FIO DENTAL", "DESODORANTE", "PAPEL HIGIENICO", "FRALDA",
                              "ABSORVENTE", "PERFUME", "COLONIA", "HIDRATANTE", "PROTETOR SOLAR", "BARBEAR",
                              "ESTJ", "EGEO", "BOTICARIO", "NATURA"]),
    ("Despensa / Básico", ["ARROZ", "FEIJAO", "ACUCAR", "CAFE", "OLEO", "OLEO DE SOJA", "OLEO SOJA",
                           "AZEITE", "FARINHA", "TRIGO", "MILHO", "FUBA", "MACARRAO", "MASSA", "MOLHO",
                           "MOLHO DE TOMATE", "MOLHO TOMATE", "EXTRATO", "EXTRATO TOMATE", "MAIONESE",
                           "KETCHUP", "MOSTARDA", "TEMPERO", "CALDO", "FERMENTO", "SAL", "BISCOITO", "BISC*",
                           "BOLACHA", "WAFER", "ACHOCOLATADO", "NESCAU", "TODDY", "CEREAL", "AVEIA",
                           "GRANOLA", "ERVA MATE", "CHIMARRAO", "ATUM", "SARDINHA", "ERVILHA", "CHOCOLATE",
                           "BOMBOM", "SALGADINHO", "PIPOCA", "GELEIA"]),
    ("Contas Fixas", ["CORSAN", "AEGEA", "CEEE", "EQUATORIAL", "ENERGIA ELETRICA", "BANDA LARGA",
                      "IPTU", "IPVA", "CONDOMINIO", "ALUGUEL", "NETFLIX", "SPOTIFY", "PRIME VIDEO",
                      "ICLOUD", "GOOGLE ONE"]),
    ("Combustível / Veículo", ["GASOLINA", "ETANOL", "DIESEL", "GNV", "OLEO MOTOR", "ADITIVO", "LAVAGEM",
                               "LAVA JATO", "ESTACIONAMENTO", "PNEU", "LUBRIFICANTE", "AUTO PECAS", "PEDAGIO"]),
    ("Farmácia / Saúde", ["DIPIRONA", "PARACETAMOL", "IBUPROFENO", "REMEDIO", "MEDICAMENTO", "VITAMINA",
                          "CURATIVO", "ALCOOL GEL", "TERMOMETRO", "FARMACIA", "ALGODAO", "SERINGA",
                          "POMADA", "XAROPE"]),
    ("Restaurante", ["PIZZA", "LANCHE", "XIS", "REFEICAO", "ALMOCO", "JANTAR", "BUFFET", "MARMITA",
                     "MARMITEX", "SORVETE", "ACAI", "PRATO FEITO", "BATATA FRITA", "CAFE EXPRESSO",
                     "CAPPUCCINO", "SELF SERVICE", "RODIZIO", "TEMAKI", "PORCAO"]),
    ("Calçados", ["TENIS", "SAPATO", "SANDALIA", "BOTA", "CHINELO", "CHUTEIRA", "MOCASSIM", "RASTEIRINHA",
                  "SCARPIN", "TAMANCO", "SAPATENIS", "CALCADO", "PALMILHA"]),
    ("Vestuário", ["CAMISETA", "CALCA", "BERMUDA", "VESTIDO", "BLUSA", "MEIA", "CUECA", "CALCINHA",
                   "JAQUETA", "MOLETOM", "CAMISA", "SHORT", "SAIA", "CASACO"]),
    ("Casa & Utilidades", ["LAMPADA", "PILHA", "FERRAMENTA", "TINTA", "MASSA CORRIDA", "LIXA", "CHAVE",
                           "PARAFUSO", "FIO", "TOMADA", "UTENSILIO", "POTE", "PANELA", "COPO", "PRATO",
                           "TALHER", "PAPEL ALUMINIO"]),
    ("Lazer / Viagens", ["INGRESSO", "CINEMA", "TEATRO", "SHOW", "MUSEU", "PARQUE", "DIARIA", "HOSPEDAGEM",
                         "HOTEL", "POUSADA", "RESORT", "PASSAGEM", "BRINQUEDO", "JOGO", "LIVRO", "PAPELARIA",
                         "CAMPING", "PASSEIO"]),
]

REGRAS_LOJA_BRUTAS = [
    ("Contas Fixas", ["CORSAN", "AEGEA", "CEEE", "EQUATORIAL", "RGE", "PREFEITURA", "DETRAN"]),
    ("Combustível / Veículo", ["POSTO", "COMBUSTIV", "AUTO PECAS"]),
    ("Farmácia / Saúde", ["FARMACIA", "DROGARIA"]),
    ("Higiene & Perfumaria", ["PERFUM", "TOKKY"]),
    ("Açougue", ["ACOUGUE", "CASA DE CARNES", "BOUTIQUE DE CARNES"]),
    ("Bebidas", ["ADEGA", "DISTRIBUIDORA DE BEBIDAS", "CONVENIENCIA"]),
    ("Hortifrúti", ["FRUTEIRA", "HORTIFRUTI", "SACOLAO"]),
    ("Padaria", ["PADARIA", "PANIFICADORA", "CONFEITARIA"]),
    ("Calçados", ["CALCADO", "SAPATARIA", "TENIS"]),
    ("Vestuário", ["MODA", "CONFECCOES", "ROUPA"]),
    ("Casa & Utilidades", ["FERRAGEM", "CONSTRUCAO", "UTILIDADES"]),
    ("Despensa / Básico", ["SUPERMERCADO", "MERCADO", "ATACADAO", "MINI MERCADO", "ALIMENTICIOS"]),
]


class Regra(NamedTuple):
    categoria: str
    palavras: int
    ordem: int
    padrao: "re.Pattern"


def _compilar(regras_brutas) -> List[Regra]:
    compiladas: List[Regra] = []
    for ordem, (categoria, termos) in enumerate(regras_brutas):
        for termo in termos:
            prefixo = termo.endswith("*")
            tn = normalizar_texto(termo)
            if not tn:
                continue
            fim = r"[A-Z0-9]*" if prefixo else r"S?(?![A-Z0-9])"
            padrao = re.compile(r"(?<![A-Z0-9])" + re.escape(tn) + fim)
            compiladas.append(Regra(categoria, len(tn.split()), ordem, padrao))
    return compiladas


REGRAS_LOJA_PRIORITARIA = _compilar(REGRAS_LOJA_PRIORITARIA_BRUTAS)
REGRAS_PRODUTO = _compilar(REGRAS_PRODUTO_BRUTAS)
REGRAS_LOJA = _compilar(REGRAS_LOJA_BRUTAS)

CATEGORIAS: List[str] = []
for _lista in (REGRAS_PRODUTO_BRUTAS, REGRAS_LOJA_PRIORITARIA_BRUTAS, REGRAS_LOJA_BRUTAS):
    for _cat, _ in _lista:
        if _cat not in CATEGORIAS:
            CATEGORIAS.append(_cat)
CATEGORIAS.append("Outros")


def melhor_categoria(texto_norm: str, regras: List[Regra]) -> Optional[str]:
    """Regra mais específica: mais palavras > aparece mais cedo > ordem da categoria."""
    if not texto_norm:
        return None
    melhor: Optional[Tuple[tuple, str]] = None
    for r in regras:
        m = r.padrao.search(texto_norm)
        if not m:
            continue
        chave = (-r.palavras, m.start(), r.ordem)
        if melhor is None or chave < melhor[0]:
            melhor = (chave, r.categoria)
    return melhor[1] if melhor else None


# --------------------------------------------------------------------------- #
# Memória de correções: SQLite local + aba "Memoria_Categorias" na planilha
# --------------------------------------------------------------------------- #
_MEDIDA = re.compile(
    r"\b\d+(?:[.,]\d+)?\s*(?:LITROS?|LTS?|ML|L|KG|GR?|UND?|CX|PCT?|PC|MM|CM|M)\b"
)


def chave_memoria(descricao: str) -> str:
    """
    Remove só MEDIDAS: 'COCA COLA 2L' e 'COCA COLA 600ML' viram 'COCA COLA';
    'PILHA AA' e 'PILHA AAA 4UN' continuam distintas. Se sobrar vazio, usa o texto todo.
    """
    sem_medida = _MEDIDA.sub(" ", _sem_acento_upper(descricao))
    return normalizar_texto(sem_medida) or normalizar_texto(descricao)


def _conectar() -> sqlite3.Connection:
    con = sqlite3.connect(DB_PATH, timeout=30)
    con.execute("PRAGMA busy_timeout=30000")
    try:
        con.execute("PRAGMA journal_mode=WAL")
    except sqlite3.Error:
        try:
            con.execute("PRAGMA journal_mode=DELETE")
        except sqlite3.Error:
            pass
    with con:
        con.execute("CREATE TABLE IF NOT EXISTS aprendidas (chave TEXT PRIMARY KEY, categoria TEXT NOT NULL)")
        colunas = [row[1] for row in con.execute("PRAGMA table_info(aprendidas)").fetchall()]
        if "descricao_norm" in colunas and "chave" not in colunas:
            antigas = con.execute("SELECT descricao_norm, categoria FROM aprendidas").fetchall()
            con.execute("DROP TABLE aprendidas")
            con.execute("CREATE TABLE aprendidas (chave TEXT PRIMARY KEY, categoria TEXT NOT NULL)")
            for desc_antiga, cat in antigas:
                nova = chave_memoria(desc_antiga)
                if nova and cat:
                    con.execute("INSERT OR REPLACE INTO aprendidas(chave, categoria) VALUES(?, ?)", (nova, cat))
    return con


def carregar_memoria() -> Dict[str, str]:
    try:
        with closing(_conectar()) as con:
            return dict(con.execute("SELECT chave, categoria FROM aprendidas").fetchall())
    except sqlite3.Error as e:
        log.warning("SQLite indisponível: %s", e)
        return {}


def salvar_memoria(chave: str, categoria: str) -> None:
    with closing(_conectar()) as con, con:
        con.execute(
            "INSERT INTO aprendidas(chave, categoria) VALUES(?, ?) "
            "ON CONFLICT(chave) DO UPDATE SET categoria = excluded.categoria",
            (chave, categoria),
        )


_cache_planilha = {"url": "", "ts": 0.0, "dados": {}}
_cache_lock = threading.Lock()
CACHE_TTL_S = 60
CACHE_FALHA_BACKOFF_S = 15


def _invalidar_cache_planilha() -> None:
    with _cache_lock:
        _cache_planilha["ts"] = 0.0


def memoria_da_planilha(url: Optional[str]) -> Dict[str, str]:
    """Lê a aba Memoria_Categorias via Apps Script (cache 60s; backoff 15s em falha)."""
    if not url:
        return {}
    agora = time.time()
    with _cache_lock:
        if _cache_planilha["url"] == url and agora - _cache_planilha["ts"] < CACHE_TTL_S:
            return dict(_cache_planilha["dados"])
    try:
        params = {"acao": "memoria"}
        if WEBHOOK_SECRET:
            params["segredo"] = WEBHOOK_SECRET
        resp = requests.get(url, params=params, timeout=8)
        resp.raise_for_status()
        bruto = resp.json().get("memoria") or {}
        dados = {str(k): str(v) for k, v in bruto.items()} if isinstance(bruto, dict) else {}
        with _cache_lock:
            _cache_planilha.update(url=url, ts=agora, dados=dados)
        return dict(dados)
    except (requests.RequestException, ValueError, AttributeError) as e:
        log.warning("Memória da planilha indisponível: %s", e)
        with _cache_lock:
            if _cache_planilha["url"] != url:
                _cache_planilha.update(url=url, ts=agora - CACHE_TTL_S + CACHE_FALHA_BACKOFF_S, dados={})
            else:
                _cache_planilha["ts"] = agora - CACHE_TTL_S + CACHE_FALHA_BACKOFF_S
            return dict(_cache_planilha["dados"])


def memoria_completa(url: Optional[str]) -> Dict[str, str]:
    return {**carregar_memoria(), **memoria_da_planilha(url)}  # planilha prevalece


def classificar(descricao: str, estabelecimento: str = "",
                memoria: Optional[Dict[str, str]] = None) -> Tuple[str, str]:
    """Retorna (categoria, origem)."""
    if memoria:
        cat = memoria.get(chave_memoria(descricao))
        if cat:
            return cat, "memoria"
    desc, loja = normalizar_texto(descricao), normalizar_texto(estabelecimento)
    for texto, regras, origem in (
        (loja, REGRAS_LOJA_PRIORITARIA, "loja_prioritaria"),
        (desc, REGRAS_PRODUTO, "produto"),
        (loja, REGRAS_LOJA, "loja"),
    ):
        cat = melhor_categoria(texto, regras)
        if cat:
            return cat, origem
    return "Outros", "padrao"


# --------------------------------------------------------------------------- #
# Segurança / HTTP
# --------------------------------------------------------------------------- #
def url_sefaz_valida(url: str) -> bool:
    try:
        p = urlparse((url or "").strip())
    except ValueError:
        return False
    host = (p.hostname or "").lower()
    return p.scheme == "https" and any(host == d or host.endswith("." + d) for d in DOMINIOS_SEFAZ)


def validar_webhook(url: str) -> str:
    url = (url or "").strip()
    p = urlparse(url)
    if p.scheme != "https" or (p.hostname or "").lower() != "script.google.com":
        raise HTTPException(status_code=400, detail="Informe uma URL válida (/exec) do Google Apps Script.")
    return url


def resolver_webhook(url_req: Optional[str], obrigatorio: bool = True) -> Optional[str]:
    """Prioriza a URL configurada no servidor (WEBHOOK_URL); senão usa a enviada pelo front."""
    if WEBHOOK_URL_ENV:
        return WEBHOOK_URL_ENV
    url = (url_req or "").strip()
    if not url:
        if obrigatorio:
            raise HTTPException(status_code=400, detail="Informe a URL do Apps Script (ou configure WEBHOOK_URL no servidor).")
        return None
    return validar_webhook(url)


def chamar_webhook(metodo: str, url: str, payload: Optional[dict] = None):
    try:
        if metodo == "POST":
            corpo = dict(payload or {})
            if WEBHOOK_SECRET:
                corpo["segredo"] = WEBHOOK_SECRET
            resp = requests.post(url, json=corpo, timeout=60)
        else:
            resp = requests.get(url, params={"segredo": WEBHOOK_SECRET} if WEBHOOK_SECRET else None, timeout=60)
        resp.raise_for_status()
        dados = resp.json()
    except requests.RequestException as e:
        raise HTTPException(status_code=502, detail=f"Falha ao falar com o Google Apps Script: {e}")
    except ValueError:
        raise HTTPException(status_code=502, detail="O Apps Script não retornou JSON válido (confira a implantação).")

    if isinstance(dados, dict) and dados.get("sucesso") is False:
        status = 409 if dados.get("duplicada") else 400
        raise HTTPException(status_code=status, detail=dados.get("erro") or "Operação recusada pelo Apps Script.")
    return dados


def _get_sefaz_com_retentativa(sessao: requests.Session, url: str) -> requests.Response:
    """Executa GET na SEFAZ/RS com retentativas para contornar ConnectionResetError(104) e quedas pontuais."""
    ultimo_erro: Optional[Exception] = None
    for tentativa in range(1, SEFAZ_MAX_TENTATIVAS + 1):
        try:
            resp = sessao.get(
                url,
                headers=HEADERS_HTTP,
                timeout=SEFAZ_TIMEOUT_S,
                allow_redirects=False,
            )
            if resp.status_code in SEFAZ_STATUS_RETENTAR and tentativa < SEFAZ_MAX_TENTATIVAS:
                log.warning("SEFAZ retornou HTTP %s (tentativa %d/%d); tentando novamente.", resp.status_code, tentativa, SEFAZ_MAX_TENTATIVAS)
                time.sleep(0.8 * tentativa)
                continue
            return resp
        except (requests.exceptions.ConnectionError, requests.exceptions.Timeout, requests.exceptions.ChunkedEncodingError) as e:
            ultimo_erro = e
            log.warning("Queda de conexão com a SEFAZ (tentativa %d/%d): %s", tentativa, SEFAZ_MAX_TENTATIVAS, e)
            if tentativa < SEFAZ_MAX_TENTATIVAS:
                time.sleep(0.8 * tentativa)
        except requests.RequestException as e:
            raise HTTPException(status_code=502, detail=f"Falha ao acessar a SEFAZ: {e}")

    raise HTTPException(
        status_code=502,
        detail=(
            f"A SEFAZ/RS encerrou a conexão após {SEFAZ_MAX_TENTATIVAS} tentativas. "
            f"Tente consultar novamente em alguns segundos. ({ultimo_erro})"
        ),
    )


def baixar_soup(sessao: requests.Session, url: str) -> Tuple[BeautifulSoup, str]:
    """Segue redirecionamentos manualmente, validando CADA destino antes de acessá-lo."""
    atual = (url or "").strip()
    for _ in range(5):
        if not url_sefaz_valida(atual):
            raise HTTPException(status_code=400, detail="URL inválida ou fora dos domínios oficiais da SEFAZ/RS (https).")
        resp = _get_sefaz_com_retentativa(sessao, atual)
        if resp.is_redirect:
            destino = resp.headers.get("Location")
            if not destino:
                raise HTTPException(status_code=502, detail="Redirecionamento inválido da SEFAZ.")
            atual = urljoin(atual, destino)
            continue
        try:
            resp.raise_for_status()
        except requests.RequestException as e:
            raise HTTPException(status_code=502, detail=f"Falha ao acessar a SEFAZ: {e}")
        return BeautifulSoup(resp.content, "html.parser"), atual
    raise HTTPException(status_code=502, detail="Redirecionamentos demais ao acessar a SEFAZ.")


# --------------------------------------------------------------------------- #
# Extração
# --------------------------------------------------------------------------- #
_NUMERO = re.compile(r"\d[\d.,]*")
_BRL = r"(\d{1,3}(?:\.\d{3})+,\d{2}|\d+,\d{2})"


def _numero(el, padrao: str) -> str:
    if el is None:
        return padrao
    m = _NUMERO.search(el.get_text(" ", strip=True))
    return m.group(0) if m else padrao


def _extrair_produtos(soup: BeautifulSoup, estabelecimento: str, memoria: Dict[str, str]) -> List[dict]:
    produtos: List[dict] = []

    def adicionar(codigo, descricao, quantidade, unidade, valor_unitario, valor_total):
        categoria, origem = classificar(descricao, estabelecimento, memoria)
        produtos.append({
            "codigo": codigo, "descricao": descricao,
            "categoria": categoria, "categoria_origem": origem,
            "quantidade": quantidade, "unidade": unidade,
            "valor_unitario": valor_unitario, "valor_total": valor_total,
        })

    for tr in soup.select('tr[id^="Item"]'):
        nome = tr.select_one("span.txtTit, span.txtTit2")
        if not nome:
            continue
        cod = tr.select_one(".RCod")
        m_cod = re.search(r"\d+", cod.get_text(" ", strip=True)) if cod else None
        un = tr.select_one(".RUN")
        unidade = (un.get_text(" ", strip=True).replace("UN:", "").strip() if un else "") or "UN"
        valor_unitario = _numero(tr.select_one(".RvlUnit"), "0,00")
        vtot = tr.select_one("span.valor")
        adicionar(
            m_cod.group(0) if m_cod else "",
            nome.get_text(" ", strip=True),
            _numero(tr.select_one(".Rqtd"), "1"),
            unidade,
            valor_unitario,
            vtot.get_text(" ", strip=True) if vtot else valor_unitario,
        )

    if not produtos:
        for tr in soup.select('tr[class*="NFCDetalhe_Item"]'):
            c = [td.get_text(strip=True) for td in tr.find_all("td")]
            if len(c) >= 6:
                adicionar(c[0], c[1], c[2], c[3], c[4], c[5])
    return produtos


def extrair_total_nota(soup: BeautifulSoup, texto: str, soma_itens: Decimal) -> Tuple[str, str]:
    """Retorna (valor, origem). Prioriza o RÓTULO, nunca a posição do elemento."""
    for origem, rotulo in (("valor_a_pagar", r"Valor\s+a\s+pagar"), ("valor_total", r"Valor\s+total")):
        m = re.search(rotulo + r"\s*(?:\(?\s*R\$\s*\)?)?\s*:?\s*" + _BRL, texto, re.IGNORECASE)
        if m and (brl_para_decimal(m.group(1)) or Decimal(0)) > 0:
            return m.group(1), origem

    el = soup.select_one("span.totalNumb.txtMax")
    if el:
        m = re.search(_BRL, el.get_text(" ", strip=True))
        if m and (brl_para_decimal(m.group(1)) or Decimal(0)) > 0:
            return m.group(1), "css_txtMax"

    for inp in soup.select("input[value]"):
        nome = f"{inp.get('id', '')} {inp.get('name', '')}".lower()
        if "pagar" in nome or "total" in nome:
            m = re.fullmatch(_BRL, (inp.get("value") or "").strip())
            if m and (brl_para_decimal(m.group(1)) or Decimal(0)) > 0:
                return m.group(1), "input_value"

    return formatar_brl(soma_itens), "soma_itens"


def _extrair_cnpj(texto: str) -> str:
    m = re.search(r"CNPJ\s*[:.]?\s*((?:\d[\s.\-/]?){14})", texto, re.IGNORECASE)
    if m:
        d = re.sub(r"\D", "", m.group(1))
        if len(d) == 14:
            return f"{d[:2]}.{d[2:5]}.{d[5:8]}/{d[8:12]}-{d[12:]}"
    m = re.search(r"(\d{2}\.\d{3}\.\d{3}/\d{4}-\d{2})", texto[:1500])
    return m.group(1) if m else "Não identificado"


def parsear_nfce(soup: BeautifulSoup, url_original: str, memoria: Dict[str, str]) -> dict:
    texto = soup.get_text("\n", strip=True)

    estab_el = soup.select_one("#u20, .txtTopo, .NFCCabecalho_SubTitulo")
    estabelecimento = estab_el.get_text(" ", strip=True) if estab_el else "Estabelecimento"
    cnpj = _extrair_cnpj(texto)

    m_data = (re.search(r"Emiss[aã]o\s*:?\s*(\d{2}/\d{2}/\d{4}(?:\s+\d{2}:\d{2}(?::\d{2})?)?)", texto, re.IGNORECASE)
              or re.search(r"(\d{2}/\d{2}/\d{4}\s+\d{2}:\d{2}(?::\d{2})?)", texto))
    data_emissao = m_data.group(1) if m_data else "Não identificada"

    chave = ""
    m_p = re.search(r"[?&]p=(\d{44})", url_original) or re.search(r"(\d{44})", url_original)
    if m_p:
        chave = m_p.group(1)
    else:
        chave_el = soup.select_one(".chave")
        if chave_el:
            chave = re.sub(r"\D", "", chave_el.get_text())

    produtos = _extrair_produtos(soup, estabelecimento, memoria)
    if not produtos:
        raise HTTPException(status_code=422, detail="Nenhum item encontrado na nota (layout da SEFAZ pode ter mudado).")

    soma = sum((brl_para_decimal(p["valor_total"]) or Decimal(0) for p in produtos), Decimal(0))
    total_str, total_origem = extrair_total_nota(soup, texto, soma)
    total = brl_para_decimal(total_str) or Decimal(0)

    resumo: Dict[str, Decimal] = {}
    for p in produtos:
        v = brl_para_decimal(p["valor_total"]) or Decimal(0)
        resumo[p["categoria"]] = resumo.get(p["categoria"], Decimal(0)) + v

    return {
        "chave_acesso": chave,
        "compra": {
            "estabelecimento": estabelecimento,
            "cnpj": cnpj,
            "data_emissao": data_emissao,
            "quantidade_itens": len(produtos),
            "valor_total_nota": total_str,
            "valor_total_nota_num": float(total),
            "total_origem": total_origem,
            "soma_itens": float(soma),
            "total_confere": abs(total - soma) <= Decimal("0.05"),
            "itens_sem_categoria": sum(1 for p in produtos if p["categoria"] == "Outros"),
            "resumo_por_categoria": {
                k: float(v.quantize(Decimal("0.01"))) for k, v in sorted(resumo.items(), key=lambda kv: -kv[1])
            },
            "produtos": produtos,
        },
    }


# --------------------------------------------------------------------------- #
# Modelos e validações
# --------------------------------------------------------------------------- #
class ProcessarRequest(BaseModel):
    url: str
    webhook_url: Optional[str] = ""


class CorrigirRequest(BaseModel):
    descricao: str
    categoria: str
    webhook_url: Optional[str] = ""


class SalvarSheetsRequest(BaseModel):
    webhook_url: Optional[str] = ""
    chave_acesso: str = ""
    estabelecimento: str = ""
    cnpj: str = ""
    data_emissao: str = ""
    valor_total_nota: str = "0,00"
    forma_pagamento: str = "À vista"
    parcelas: int = Field(1, ge=1, le=MAX_PARCELAS)
    produtos: List[dict] = Field(default_factory=list)
    origem: str = "NFC-e"
    dia_virada: Optional[int] = Field(default=None, ge=1, le=31)
    dia_vencimento: Optional[int] = Field(default=None, ge=1, le=31)


class CompraOnlineRequest(BaseModel):
    webhook_url: Optional[str] = ""
    id_compra: Optional[str] = ""
    descricao: str
    data_emissao: str = ""
    categoria: str = "Outros"
    valor_total_nota: str = "0,00"
    forma_pagamento: str = "Crédito"
    parcelas: int = Field(1, ge=1, le=MAX_PARCELAS)
    dia_virada: Optional[int] = Field(default=None, ge=1, le=31)
    dia_vencimento: Optional[int] = Field(default=None, ge=1, le=31)


class DashboardRequest(BaseModel):
    webhook_url: Optional[str] = ""


class ExcluirRequest(BaseModel):
    webhook_url: Optional[str] = ""
    identificador: str


class AtualizarCategoriaFaturaRequest(BaseModel):
    webhook_url: Optional[str] = ""
    identificador: str
    categoria: str


class SalvarConfiguracoesRequest(BaseModel):
    webhook_url: Optional[str] = ""
    configuracoes: Dict[str, Any]


def validar_lancamento(valor_total: str, data_br: str, forma: str) -> None:
    d = brl_para_decimal(valor_total)
    if d is None or d <= 0:
        raise HTTPException(status_code=400, detail="Valor total inválido (R$ 0,00). Verifique antes de salvar.")
    m = re.search(r"(\d{2})/(\d{2})/(\d{4})", data_br or "")
    try:
        if not m:
            raise ValueError
        datetime(int(m.group(3)), int(m.group(2)), int(m.group(1)))
    except ValueError:
        raise HTTPException(status_code=400, detail="Data inválida ou não identificada. Informe a data da compra.")
    if forma not in FORMAS_PAGAMENTO:
        raise HTTPException(status_code=400, detail="Forma de pagamento inválida.")


CAMPOS_ITEM = ("codigo", "descricao", "quantidade", "unidade", "valor_unitario", "valor_total", "categoria")


# --------------------------------------------------------------------------- #
# Rotas
# --------------------------------------------------------------------------- #
@app.api_route("/", methods=["GET", "HEAD"])
def health_check():
    return {"status": "Servidor rodando com sucesso!", "versao": VERSAO}


@app.get("/api/categorias")
def listar_categorias():
    return {"categorias": CATEGORIAS}


@app.post("/api/processar-nfce", dependencies=[Depends(exigir_token)])
def processar_nfce(req: ProcessarRequest):
    with requests.Session() as sessao:
        soup, url_final = baixar_soup(sessao, req.url)
        memoria = memoria_completa(resolver_webhook(req.webhook_url, obrigatorio=False))

        if not soup.select('tr[id^="Item"], tr[class*="NFCDetalhe_Item"]'):
            iframe = soup.find("iframe", id="iframeConteudo") or soup.find("iframe")
            if iframe and iframe.get("src"):
                soup, _ = baixar_soup(sessao, urljoin(url_final, iframe["src"]))

    return {"sucesso": True, "dados_extraidos": parsear_nfce(soup, req.url, memoria)}


def _gravar_memoria_na_planilha(webhook: str, chave: str, categoria: str) -> None:
    """Roda em segundo plano: o usuário não espera o Apps Script."""
    try:
        chamar_webhook("POST", webhook, {"tipo": "memoria", "chave": chave, "categoria": categoria})
        _invalidar_cache_planilha()
    except HTTPException as e:
        log.warning("Falha ao gravar memória na planilha: %s", e.detail)


@app.post("/api/corrigir-categoria", dependencies=[Depends(exigir_token)])
def corrigir_categoria(req: CorrigirRequest, tarefas: BackgroundTasks):
    categoria = req.categoria.strip()
    if not categoria or len(categoria) > 60:
        raise HTTPException(status_code=400, detail="Categoria inválida.")
    chave = chave_memoria(req.descricao)
    if not chave:
        raise HTTPException(status_code=400, detail="Descrição vazia: não há o que aprender.")

    salvo_em: List[str] = []
    try:
        salvar_memoria(chave, categoria)
        salvo_em.append("sqlite")
    except sqlite3.Error as e:
        log.warning("Falha ao gravar no SQLite: %s", e)

    webhook = resolver_webhook(req.webhook_url, obrigatorio=False)
    if webhook:
        if salvo_em:
            tarefas.add_task(_gravar_memoria_na_planilha, webhook, chave, categoria)
            salvo_em.append("planilha (segundo plano)")
        else:
            chamar_webhook("POST", webhook, {"tipo": "memoria", "chave": chave, "categoria": categoria})
            _invalidar_cache_planilha()
            salvo_em.append("planilha")

    if not salvo_em:
        raise HTTPException(status_code=500, detail="Não foi possível salvar a correção (SQLite e planilha indisponíveis).")
    return {"sucesso": True, "chave": chave, "categoria": categoria, "salvo_em": salvo_em}


@app.post("/api/salvar-sheets", dependencies=[Depends(exigir_token)])
def salvar_sheets(req: SalvarSheetsRequest):
    url = resolver_webhook(req.webhook_url)
    forma = req.forma_pagamento
    if len(req.produtos) > MAX_ITENS_NOTA:
        raise HTTPException(status_code=400, detail=f"Nota com itens demais (máximo {MAX_ITENS_NOTA}).")
    validar_lancamento(req.valor_total_nota, req.data_emissao, forma)
    if req.origem not in ORIGENS_VALIDAS:
        raise HTTPException(status_code=400, detail="Origem inválida.")
    if req.origem == "Sem Nota" and req.chave_acesso and not _ID_SEMNOTA.fullmatch(req.chave_acesso):
        raise HTTPException(status_code=400, detail="ID da compra sem nota inválido.")
    payload = {
        "origem": req.origem,
        "tipo": "nfce",
        "chave_acesso": req.chave_acesso,
        "estabelecimento": req.estabelecimento,
        "cnpj": req.cnpj,
        "data_emissao": req.data_emissao,
        "valor_total_nota": req.valor_total_nota,
        "forma_pagamento": forma,
        "parcelas": 1 if forma == "À vista" else req.parcelas,
        "produtos": [{k: item.get(k, "") for k in CAMPOS_ITEM} for item in req.produtos],
    }
    if req.dia_virada is not None:
        payload["dia_virada"] = req.dia_virada
    if req.dia_vencimento is not None:
        payload["dia_vencimento"] = req.dia_vencimento
    return chamar_webhook("POST", url, payload)


@app.post("/api/salvar-compra-online", dependencies=[Depends(exigir_token)])
def salvar_compra_online(req: CompraOnlineRequest):
    url = resolver_webhook(req.webhook_url)
    if not req.descricao.strip():
        raise HTTPException(status_code=400, detail="Informe a descrição da compra.")
    validar_lancamento(req.valor_total_nota, req.data_emissao, req.forma_pagamento)
    id_compra = (req.id_compra or "").strip()
    if id_compra and not _ID_COMPRA.fullmatch(id_compra):
        raise HTTPException(status_code=400, detail="ID da compra inválido.")
    payload = {
        "tipo": "online",
        "descricao": req.descricao.strip(),
        "data_emissao": req.data_emissao,
        "categoria": req.categoria,
        "valor_total_nota": req.valor_total_nota,
        "forma_pagamento": req.forma_pagamento,
        "parcelas": 1 if req.forma_pagamento == "À vista" else req.parcelas,
    }
    if id_compra:
        payload["id_compra"] = id_compra
    if req.dia_virada is not None:
        payload["dia_virada"] = req.dia_virada
    if req.dia_vencimento is not None:
        payload["dia_vencimento"] = req.dia_vencimento
    return chamar_webhook("POST", url, payload)


@app.post("/api/dados-dashboard", dependencies=[Depends(exigir_token)])
def dados_dashboard(req: DashboardRequest):
    return chamar_webhook("GET", resolver_webhook(req.webhook_url))


@app.post("/api/salvar-configuracoes", dependencies=[Depends(exigir_token)])
def salvar_configuracoes(req: SalvarConfiguracoesRequest):
    url = resolver_webhook(req.webhook_url)
    if not req.configuracoes:
        raise HTTPException(status_code=400, detail="Nenhuma configuração informada.")
    if len(req.configuracoes) > 50:
        raise HTTPException(status_code=400, detail="Limite de chaves de configuração excedido.")
    for k, v in req.configuracoes.items():
        if not isinstance(k, str) or not k.strip() or len(k.strip()) > 60:
            raise HTTPException(status_code=400, detail="Chave de configuração inválida.")
        tamanho = len(json.dumps(v, ensure_ascii=False)) if isinstance(v, (dict, list)) else len(str(v or ""))
        if tamanho > 2000:
            raise HTTPException(status_code=400, detail=f"Valor muito grande para a configuração '{k}'.")
    return chamar_webhook("POST", url, {
        "tipo": "salvar_configuracoes",
        "configuracoes": req.configuracoes,
    })


@app.post("/api/excluir-lancamento", dependencies=[Depends(exigir_token)])
def excluir_lancamento(req: ExcluirRequest):
    url = resolver_webhook(req.webhook_url)
    if not req.identificador.strip():
        raise HTTPException(status_code=400, detail="Identificador não informado.")
    return chamar_webhook("POST", url, {"tipo": "excluir", "identificador": req.identificador.strip()})


@app.post("/api/atualizar-categoria-fatura", dependencies=[Depends(exigir_token)])
def atualizar_categoria_fatura(req: AtualizarCategoriaFaturaRequest):
    url = resolver_webhook(req.webhook_url)
    id_limpo = req.identificador.strip()
    cat = req.categoria.strip()
    if not (_ID_COMPRA.fullmatch(id_limpo) or _ID_FIXA.fullmatch(id_limpo)):
        raise HTTPException(
            status_code=400,
            detail="Só compras online e contas fixas têm a categoria editada aqui. Em NFC-e a categoria é guardada por item.",
        )
    if not cat or len(cat) > 60:
        raise HTTPException(status_code=400, detail="Categoria inválida.")
    return chamar_webhook("POST", url, {
        "tipo": "atualizar_categoria_fatura",
        "identificador": id_limpo,
        "categoria": cat,
    })


# --------------------------------------------------------------------------- #
# Contas fixas (recorrências)
# --------------------------------------------------------------------------- #
class SalvarRecorrenciaRequest(BaseModel):
    webhook_url: Optional[str] = ""
    descricao: str
    subcategoria: str = "Outras Contas Fixas"
    valor: str
    dia_vencimento: int = Field(10, ge=1, le=31)
    forma_pagamento: str = "À vista"
    frequencia: str = "Mensal"
    mes_anual: int = Field(0, ge=0, le=12)


class ExcluirRecorrenciaRequest(BaseModel):
    webhook_url: Optional[str] = ""
    id: str


class LancarRecorrenciaRequest(BaseModel):
    webhook_url: Optional[str] = ""
    id: str
    mes_referencia: str
    valor: Optional[str] = ""
    dia_virada: Optional[int] = Field(default=None, ge=1, le=31)
    dia_vencimento: Optional[int] = Field(default=None, ge=1, le=31)


@app.post("/api/salvar-recorrencia", dependencies=[Depends(exigir_token)])
def salvar_recorrencia(req: SalvarRecorrenciaRequest):
    url = resolver_webhook(req.webhook_url)
    descricao = req.descricao.strip()
    if not descricao or len(descricao) > 120:
        raise HTTPException(status_code=400, detail="Informe a descrição da conta fixa (até 120 caracteres).")
    d = brl_para_decimal(req.valor)
    if d is None or d <= 0:
        raise HTTPException(status_code=400, detail="Informe um valor estimado maior que zero.")
    if req.forma_pagamento not in FORMAS_PAGAMENTO:
        raise HTTPException(status_code=400, detail="Forma de pagamento inválida.")
    if req.frequencia not in FREQUENCIAS:
        raise HTTPException(status_code=400, detail="Frequência inválida (Mensal ou Anual).")
    if req.frequencia == "Anual" and not (1 <= req.mes_anual <= 12):
        raise HTTPException(status_code=400, detail="Selecione o mês de cobrança das despesas anuais (IPTU, IPVA...).")
    return chamar_webhook("POST", url, {
        "tipo": "salvar_recorrencia",
        "descricao": descricao,
        "subcategoria": (req.subcategoria or "Outras Contas Fixas").strip()[:60],
        "valor": req.valor,
        "dia_vencimento": req.dia_vencimento,
        "forma_pagamento": req.forma_pagamento,
        "frequencia": req.frequencia,
        "mes_anual": req.mes_anual if req.frequencia == "Anual" else 0,
    })


@app.post("/api/excluir-recorrencia", dependencies=[Depends(exigir_token)])
def excluir_recorrencia(req: ExcluirRecorrenciaRequest):
    url = resolver_webhook(req.webhook_url)
    if not _ID_REC.fullmatch(req.id.strip()):
        raise HTTPException(status_code=400, detail="ID da conta fixa inválido.")
    return chamar_webhook("POST", url, {"tipo": "excluir_recorrencia", "id": req.id.strip()})


@app.post("/api/lancar-recorrencia", dependencies=[Depends(exigir_token)])
def lancar_recorrencia(req: LancarRecorrenciaRequest):
    url = resolver_webhook(req.webhook_url)
    if not _ID_REC.fullmatch(req.id.strip()):
        raise HTTPException(status_code=400, detail="ID da conta fixa inválido.")
    if not _MES_REF.fullmatch(req.mes_referencia.strip()):
        raise HTTPException(status_code=400, detail="Mês de referência inválido (use MM/AAAA).")
    payload = {"tipo": "lancar_recorrencia", "id": req.id.strip(), "mes_referencia": req.mes_referencia.strip()}
    if (req.valor or "").strip():
        d = brl_para_decimal(req.valor)
        if d is None or d <= 0:
            raise HTTPException(status_code=400, detail="Valor inválido.")
        payload["valor"] = req.valor.strip()
    if req.dia_virada is not None:
        payload["dia_virada"] = req.dia_virada
    if req.dia_vencimento is not None:
        payload["dia_vencimento"] = req.dia_vencimento
    return chamar_webhook("POST", url, payload)
