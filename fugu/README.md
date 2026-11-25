# Symbol-Game & Responses Runner (`fugu/`)

Python workspace for running **Proposal Fidelity Protocol (PFP) / Symbol-Game** structured packets and direct `/v1/responses` calls against OpenAI (`gpt-6.2-sol`, `gpt-6.2-astra`, `gpt-5.3-codex`), Sakana AI Fugu (`fugu-max`, `fugu-ultra`), and cheap antibody-mining providers (`nvidia`, `groq`, `openrouter`), paired with independent host verifiers.

Install the runner dependencies with `python -m pip install openai python-dotenv PyYAML jsonschema`. The numerical replay uses NumPy. Choose a fresh run name for each dispatch so its receipt and response stay together.

## Default Heavy Engine: OpenAI (`gpt-6.2-sol`)

Both `symbol_game.py` and `ask_fugu.py` default to `--provider openai --model gpt-6.2-sol` (`OPENAI_API_KEY` from `.env`) with `max_retries=0` and `timeout=3600.0` so long calls never trigger unrequested retry billing.

### 1. Staged Symbol-Game Runner (`symbol_game.py`)

Runs a YAML packet (`SPK-001` base template or 3-layer coloured operad wireframe) with strict `json_schema` output validation and records `rendered_prompt.json`, `raw_output.txt`, `response.json`, and `receipt.json` under `fugu/runs/<name>/`.

```powershell
# Heavy synthesis / derivation stage on OpenAI 6.2 (default)
py -3.12 fugu/symbol_game.py --packet fugu/packets/seed_03_operad_all_seven_sectors.yaml --name seed_03_replay_001

# Alternative OpenAI Codex / 6.2 models on OPENAI_API_KEY
py -3.12 fugu/symbol_game.py --packet fugu/packets/owe200_seed_02_diaconescu_fork_soundness.yaml --model gpt-5.3-codex --name owe200_codex

# Cheap antibody-mining run on NVIDIA or OpenAI mini
py -3.12 fugu/symbol_game.py --packet fugu/packets/owe200_seed_01_fork_defeq_soundness.yaml --provider nvidia --model minimaxai/minimax-m3.1-flash --effort none --name miner_minimax
```

### 2. Direct Responses Runner (`ask_fugu.py`)

Sends a Markdown or inline prompt via `/v1/responses` and writes `<name>_response.md` and `<name>_receipt.json` under `fugu/responses/`.

```powershell
# OpenAI default (gpt-6.2-sol, effort=xhigh)
py -3.12 fugu/ask_fugu.py --prompt-file fugu/prompts/prompt_3a.md --name prompt_3a_openai

# Sakana Fugu nudged for bounded turnaround (effort=high or model=fugu-max)
py -3.12 fugu/ask_fugu.py --provider sakana --model fugu-max --effort high --prompt-file fugu/prompts/prompt_1a.md --name prompt_1a_fugu_max
```

### 3. Combined PFP Markdown Records (`experiments/pfp/pfp_data/`)

Both `symbol_game.py` and `ask_fugu.py` also emit a single combined Markdown file under `experiments/pfp/pfp_data/<name>.md` containing `generation_id`, `prompt_id`, declared/executed `operads`, prompt, response, and the complete embedded JSON payload. To rebuild all historical records from `fugu/runs/`, `fugu/prompts/`, and `fugu/responses/`:

```powershell
py -3.12 fugu/pfp_record_builder.py
```

## Independent Host Verifiers

Model self-grades are treated as unverified claims until checked by an independent host script:

- `py -3.12 fugu/exact_qsqrt2i_verifier.py` — zero-float exact symbolic verifier over $\mathbb{Q}(\sqrt{2}, i)$ (`fractions.Fraction`) for the 12-qubit ($\mathbb{C}^{4096}$) 2-copy triangle POVM (`seed_03_openai_gpt62_sol`).
- `py -3.12 fugu/verify_lean4331.py <run_dir> --lean <lean-executable> --receipt-out <fresh-receipt.json>` — invokes pinned Lean `v4.33.1` (`import Init` only) and queries each name in the response’s `expected_theorems` from a separate host module. Exports may depend on `propext` and `Quot.sound`. Review the candidate before compiling it and isolate untrusted Lean code from credentials and writable project files. The receipt records the candidate hash and the dependencies Lean reports for each submitted name.

## Sakana Fugu Orchestration Notes & Nudges

`fugu-ultra` (v2.0) is a learned multi-agent orchestration router (`https://api.sakana.ai/v1`) rather than a single-pass model: it plans an internal sub-task graph, delegates across backend models, cross-checks outputs, and synthesizes before emitting the first token.

- **Effort tiers on `api.sakana.ai`:**
  - `fugu-ultra` accepts `reasoning={"effort": "high" | "xhigh" | "max"}` and defaults to `xhigh`. On open multi-constraint search (`prompt_1`, `prompt_3`, `seed_03`), `xhigh` triggers deep multi-round sub-agent deliberation that can exceed `3600s` and consume rolling-window quota.
  - `fugu-max` and `fugu` default to `high` and route along a faster latency/cost frontier (`max` is normalized to `xhigh` on `fugu-max`).
- **How to nudge Fugu when using `--provider sakana`:**
  1. Pass `--effort high` (instead of `xhigh`) on `fugu-ultra`, or use `--model fugu-max --effort high`.
  2. Scope each packet to **one bounded obligation** with explicit output granularity (for example, `retry_1` finished in `149s`, `prompt_3a` in `195s`, `prompt_1a` in `313s`, and `seed_01` in `365s`, whereas open 19-sector synthesis timed out at `3600s`).
  3. Place definitions and invariants *before* the directive, use explicit `Step 1 / Step 2 / Constraints` blocks, and state the host acceptance check rather than naming internal sub-models in prose.
