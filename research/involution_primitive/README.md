# Involution primitive and WIR primitive: research record

Copied on 2026-11-11 from the project Library folder `involution_primitive`, byte for byte,
at Jeremy's request, so that the education wiki can link to files in this repository.
This folder is a research record. It is not a registered slice: nothing here is in
`lakefile.toml`, has a receipt under `docs/`, or has a node in `dag/derivation_dag.json`.

| File | What it is |
|---|---|
| `WIR_PRIMITIVE_PROMPT.md` | The question: what is primitive in the pointed witnessed irreflexive relation. Defines K1 to K6 and cites E1 to E12. |
| `WIR_PRIMITIVE_ANSWER_fable.md` | The referee answer of 2026-11-11, written against omega_codex `f74d69d`. |
| `WirPrimitiveChecks.lean` | Lean check file for that answer. Imports `WitnessedDifference.NineReadings` (DER-103) and `WitnessedDifference.PointedInitiality` (DER-102). |
| `WirPrimitiveChecks.axioms.txt` | The axiom report recorded with the answer. |
| `FINDINGS.md` | Earlier findings: the involution is derived, not primitive. |
| `EXISTING_WORK_AUDIT.md` | What the repositories already held on the involution. |
| `InvolutionPrimitiveTrial.lean` | Trial Lean file for the findings. No imports. |
| `GEMINI_PROMPT_round3.md` | A review prompt used in that discussion. |
| `sign_slice/sign_register.py` | Registration script for a planned node, DER-330, the exchange sign character. The module it registers, `WitnessedDifference.ExchangeSignCharacter`, is not in this repository, so the script is a record of the plan and should not be run here. |

## Check run on 2026-11-11

On main `ac02099`, Lean 4.33.0, after `lake build WitnessedDifference.NineReadings WitnessedDifference.PointedInitiality`:

```text
lake env lean research/involution_primitive/WirPrimitiveChecks.lean      exit 0
lake env lean research/involution_primitive/InvolutionPrimitiveTrial.lean exit 0
```

`WirPrimitiveChecks.lean` printed 85 axiom lines: 49 with no axioms, 35 with `propext`,
1 with `Quot.sound`, and no other axiom. This is one local compile on a Windows checkout.
It is not a receipt, and no mutation test was run.

## What is owed before any of this is a derived node

The answer lists its own open items in its sections 5 and 6 (among them OWE-44, a tenth
reading for DER-103, and the Genesis S9.2 morphism classes). Registering any statement
from this folder needs an agreed slice under `AGENTS.md`.
