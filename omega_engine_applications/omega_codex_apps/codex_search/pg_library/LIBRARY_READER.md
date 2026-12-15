# Library reader: read-only, token-budgeted search over `omega_library`

`library_reader.py` and `library_mcp.py` let an agent search the local paper
library in PostgreSQL (`omega_codex` database, schema `omega_library`) and get
back a small JSON packet of passages with provenance, instead of opening
whole papers.

- **Read-only.** Every session sets `default_transaction_read_only = on`. The
  reader does not embed documents, queue embed jobs, build indexes, or write rows.
- **Same model as the stored vectors.** Query vectors come from FastEmbed
  `BAAI/bge-small-en-v1.5` (the quantized ONNX build in the FastEmbed cache), the
  model named in `omega_library.model`. The reader refuses semantic search if the
  catalog names another model. On 5 stored spans, re-embedding the stored text
  gave cosine 1.00000 against the stored `halfvec(384)`.
- **Hybrid ranking.** Semantic lane: HNSW cosine search (`hnsw.ef_search` set
  per query). Lexical lane: the existing `omega_library.search_lexical`
  (`plainto_tsquery`, so every non-stopword must occur in one span; it is often
  empty for long questions). The lanes are fused by reciprocal rank (k = 60).
- **Token budget.** The packet is filled in rank order until its serialized
  size reaches `--token-budget` (default 3,000; range 400–32,000), measured with
  the atlas estimator `max(words*1.35, utf8_bytes/4)`. A passage that does not
  fit whole is cut to the longest word prefix that fits (at least 40 words).
  `omitted_count` counts every skipped hit; `omitted` names those that fit.
- **AuthorityEffect: None.** A passage is a pointer. It holds only on the terms
  stated in its own source. Read the span (and the paper) before citing it.

## Requirements

`py -3.12` with `psycopg`, `python-dotenv`, `fastembed` (CPU), and `mcp` for the
server. The connection string comes from `--postgres-uri`, `LOCAL_POSTGRES_URI`
in the environment, `OMEGA_CODEX_ENV` (path to a `.env`), the checkout's
`.env`, or, in a git worktree, the main checkout's `.env`. Values are never
printed.

## CLI

Run from the repository root.

```powershell
# Packet of passages for a question (start here)
py -3.12 -m omega_engine_applications.omega_codex_apps.codex_search.pg_library.library_reader packet "sheaf cohomology as the obstruction to gluing local sections" --token-budget 3000

# Restrict to library floors (repeatable), e.g. 02 higher category theory, 04 sheaf theory
py -3.12 -m omega_engine_applications.omega_codex_apps.codex_search.pg_library.library_reader packet "Segal conditions for operads" --floor 02

# Ranked cards without text
py -3.12 -m omega_engine_applications.omega_codex_apps.codex_search.pg_library.library_reader search "Page Wootters clock" --limit 8

# Exact stored text of a span plus one neighbouring span on each side
py -3.12 -m omega_engine_applications.omega_codex_apps.codex_search.pg_library.library_reader read 17537:174 --neighbors 1

# Nearest spans in other works, from the span's stored vector (no query embedding)
py -3.12 -m omega_engine_applications.omega_codex_apps.codex_search.pg_library.library_reader related 17537:174

# Catalog card by book number, LIB id, arXiv id, or filename; corpus census
py -3.12 -m omega_engine_applications.omega_codex_apps.codex_search.pg_library.library_reader work LIB-000002
py -3.12 -m omega_engine_applications.omega_codex_apps.codex_search.pg_library.library_reader census
```

A refused input prints `{"status": "REFUSED", "reason": ...}` and exits 2.

## MCP server

`library_mcp.py` exposes the same operations as MCP tools over stdio:
`library_packet`, `library_search`, `library_read_span`, `library_related`,
`library_work`, `library_census`.

```json
{
  "mcpServers": {
    "omega-library": {
      "command": "py",
      "args": ["-3.12", "-m", "omega_engine_applications.omega_codex_apps.codex_search.pg_library.library_mcp"],
      "cwd": "C:/Users/a343o/source/repos/omega_codex_1"
    }
  }
}
```

The server loads the embedding model before it starts serving (about 5–15 s on
this machine). Without that warm-up, the first `library_packet` call hung inside
the numpy import on Windows while the stdio reader thread was blocked on stdin
(faulthandler dump, 2026-12-08). `OMEGA_LIBRARY_MCP_LAZY=1` skips the warm-up.

## Token-cost measurement

`token_cost_benchmark.py` writes a JSON receipt to the path given by `--out`.
It makes no database writes. Receipts from 2026-12-08 at git `605af36fd5` are in
[benchmarks/](benchmarks/).

```powershell
py -3.12 -m omega_engine_applications.omega_codex_apps.codex_search.pg_library.token_cost_benchmark --out omega_engine_applications/omega_codex_apps/codex_search/pg_library/benchmarks/token_cost_receipt.json
py -3.12 -m omega_engine_applications.omega_codex_apps.codex_search.pg_library.token_cost_benchmark --skip-library --chunk-words 96 --overlap-words 16 --k 8 --out omega_engine_applications/omega_codex_apps/codex_search/pg_library/benchmarks/token_cost_receipt_code_w96_k8.json
```

Cost measure for both parts: input tokens of the text handed to a model,
reported with the atlas estimator and with tiktoken `o200k_base`. Neither is the
tokenizer of every model, and they disagree on packets: the six library packets
filled to a 3,000 estimated-token budget measured 2,798–4,178 `o200k_base`
tokens, and on code packets the estimator ran 10–32 % below `o200k_base`. The
budget therefore bounds estimated tokens, not tokens of a particular model.

### Library papers (live `omega_library`, 11,493 works, 547,378 spans)

Task: give a model passages for one research question. Comparison: a
3,000-token packet against the full text of every work that packet cites (read
from the library files on disk). Six questions.

| | packet (est.) | cited works, full text (est.) | packet / full |
|---|---:|---:|---:|
| min | 2,997 | 61,632 | 0.0072 |
| median | 2,999.5 | 128,620 | 0.0233 |
| max | 3,000 | 415,377 | 0.0487 |

Query time per packet: 0.55–1.77 s. What this does not measure: whether the
passages answer the question. Relevance was not judged, and reading every cited
paper in full is an upper baseline rather than what a careful reader does.

### DDC and operad Rust sources (in memory, not stored in the database)

Corpus: 199 `.rs` files under `code/rust/wdp/ddc`,
`code/rust/protocol/operads`, `code/rust/protocol/operad_canon`, and
`code/rust/protocol/pfp_operads` (2,574,899 bytes; 643,775 estimated tokens;
690,290 `o200k_base` tokens). They were windowed and embedded with the library's
model, and the windows stayed in memory. Fourteen questions, each with a target
file and a marker declaration fixed in advance. A question counts as hit when a
retrieved window contains the marker.

| windows | k | windows embedded | hit@k | target file in top k | packet / target file (median) | packets larger than the file | packet / whole corpus (median) |
|---|---:|---:|---:|---:|---:|---:|---:|
| 320 words, 24 overlap | 4 | 867 | 5 / 14 | 7 / 14 | 1.65 | 10 / 14 | 0.0056 |
| 96 words, 16 overlap | 8 | 2,973 | 5 / 14 | 10 / 14 | 1.21 | 8 / 14 | 0.0041 |

Narrowest reading of these numbers:

- A packet costs about 0.4–0.6 % of pasting the whole DDC/operad corpus.
- A packet does **not** cost less than reading the one right file when the
  reader already knows that file: the median packet is 1.2–1.65 times the target
  file, and for small files (for example `motif.rs`, 433 estimated tokens) it is
  up to 8 times larger.
- Plain word windows over Rust found the marker declaration in the top k for 5
  of 14 questions in both settings. On this set they are not a dependable way to
  locate a specific declaration. The questions were written by the same author
  who chose the markers, so this recall may also be optimistic.
- Indexing cost: 801 s of CPU embedding for 2,973 windows (230 s for 867) on
  this machine, with other jobs running at the same time.

These results do not show that storing operads or DDC moves in pgvector is
cheaper than the current file layout. A next test would index declarations
(one row per `pub fn` / `struct` / `enum` with its doc comment, or one row per
recorded DDC move) instead of word windows, add the lexical lane over
identifiers, and repeat the 14 questions plus held-out questions written by
someone who did not pick the markers. Storing code rows in `omega_library`
also needs a schema decision: `work.kind` currently admits only `paper`, `lean`,
and `derivation`.

## Tests

```powershell
py -3.12 -m pytest omega_engine_applications/omega_codex_apps/codex_search/pg_library/test_library_reader.py -q -p no:cacheprovider
```

The pure tests (RRF fusion, budget filling, truncation, omissions, input
validation, worktree `.env` discovery) need no database. Four live tests use
`LOCAL_POSTGRES_URI`, check that writes are refused, and check that a packet
passage reads back byte-for-byte through `read`. They are skipped, with the
reason printed under `-rs`, when no URI or no psycopg is available.
