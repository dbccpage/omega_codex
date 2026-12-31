# First local LLM factory

Plan: `omega_engine/alephir/docs/plans/first_llm_24h_plan.md`. Task: given a Lean
theorem statement, suggest up to 8 earlier lemmas. **AuthorityEffect: None** (Lean decides).

## Run a model on the laptop (PowerShell, offline)

Needs Python 3.11+ and CPU PyTorch (`pip install torch`). Download `model_trained.pt`
and a demo shard from the project files (`first_llm/gen1/`).

```powershell
cd omega_engine\alephir
python -m experiments.first_llm suggest --model C:\models\model_trained.pt `
  --shard C:\models\demo.jsonl --name <theorem-name-in-shard>
```

## Run the factory (PowerShell)

```powershell
cd fm\lean;       lake build aleph-export-ir
cd ..\..\src\alephir; cargo build --release
cd ..\..\omega_engine\alephir
# in configs\gen1_smoke.json: set "existing_export" (or delete the line) and tools paths if needed
python -m experiments.first_llm run --config experiments\first_llm\configs\gen1_smoke.json --work C:\flm\work
python -m experiments.first_llm run --config experiments\first_llm\configs\gen2.json --work C:\flm\work
```

On Windows set in the config:
`"tools": {"exporter": "<repo>\\fm\\lean\\.lake\\build\\bin\\aleph-export-ir.exe"}`.
`--until <stage>` stops early. A rerun reuses every stage whose config and inputs are
unchanged; an interrupted `train` resumes from its last epoch.
F1 (about 12M parameters) is `configs\gen1_f1.json`; it needs about 7 GB of free RAM.

Stages: preflight, extract, build, validate, tokenize, train, export, infer, baselines,
eval-retrieval, eval-lean. Each writes `WORK/cache/<stage>/<key>/manifest.json`;
`WORK/generations/<name>.json` lists what a generation used.

## Next generation

Copy a config, change `generation`, then change the evidence: add modules, point
`evidence.revocations` at a file of pair ids, or `evidence.relationships` at
`aleph-ir acquire` output. `continue_from_generation` continues training from the older
weights (this does **not** remove what revoked pairs taught; omit it to retrain fresh).

## F2 (Qwen3-0.6B LoRA, free T4)

```powershell
python -m experiments.first_llm.f2_export --dataset <dataset.jsonl.gz> --out f2_pairs.jsonl.gz
```
Upload that file with `notebooks/f2_qwen_lora.ipynb` to Kaggle or Colab. **Not yet run.**

## Tests

```powershell
python -m unittest experiments.first_llm.tests.test_factory
```

The Windows paths above have **not** been run; everything was run on Linux.
