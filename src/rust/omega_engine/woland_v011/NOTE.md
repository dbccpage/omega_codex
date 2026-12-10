# Woland v011 · Template-aware mining

Run `cargo run --offline --locked --manifest-path src/rust/omega_engine/woland_v011/Cargo.toml` and send one UTF-8 JSON object on stdin. This example mines an empty batch and returns the declared template reference and an empty operad list.

```json
{"cmd":"mine-operads","body":{"prompt_template_id":"operad_compressed","traces":[]}}
```

A caller can declare any of the twelve filenames under `prompts/templates/` by removing `template_` and `.yaml`. The thirteenth ID is `omega.pfp.finite-qm.prompt-template.v2`, taken from the finite-QM header. The source reference records the repository, commit, path and Git blob ID. It identifies the declaration supplied to this mine. It cannot establish which prompt produced an input trace. [Pinned prompt catalog](https://github.com/dbccpage/anomalon/tree/9bd9ef0881e2b54fc9e1cd63a1c93159479fa78e/omega_engine_pfp/infrastructure/yaml/prompts)

The gate checks the two body keys and template ID before calling the v001 miner. Each distinct composition gets the v001 ID, `op_` followed by SHA-256 of the UTF-8 JSON object with exactly `arity`, `input_colours`, `output_colour` and `stage_sequence` in sorted key order, compact separators, no trailing newline. Trace IDs retain input order within each group. Only a literal true check contributes to the outcome count. The source reference sits outside that digest.

Run `python anomalon/omega_engine/woland_v011/runs/NEXT-W-1/connect.py` from the repo root for an offline executable replay. The runner tests every allowed ID, rebuilds the group membership and digest from a fresh three-trace fixture, and checks the old commands on v001 and v010. A refusal exits 1 and emits a null row on v011.

**Supports** — Capturing a caller-declared, revision-bound template reference on a new mine.

**Does not support** — Attributing historical traces, rendering a prompt, or comparing rewrite quality.

**Narrowest defensible claim** — The listed fixtures distinguish a valid declaration, a rejected declaration and an invalid mine.

**Next test** — Resolve the PFP stage and mode references independently of Woland trace labels.
