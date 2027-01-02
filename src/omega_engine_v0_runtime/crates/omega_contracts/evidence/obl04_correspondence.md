# OBL-04: Rust-to-Lean correspondence for the observation-cost pilot

AuthorityEffect: None. This note states what `obl04_correspondence` checks, on what
domain, and how it was shown to fail. It is evaluation evidence for one finite family. It
proves nothing outside that family and authorizes nothing.

## Sources

- Lean: omega_codex `0f545f28` (merged on main as `a376bad`), `lean4/PricedObservation.lean`,
  Codex slice C (OBL-03). A byte-identical copy is in
  [`priced_observation_lean/`](../../../evidence/priced_observation_lean/), with its pin in
  [`priced_observation.lean_pin.json`](../../../evidence/priced_observation_lean/priced_observation.lean_pin.json)
  (git blob `ecdb573f`, SHA-256 `5be31df8…`). The program refuses with
  `VENDORED_SOURCE_CHANGED` if the copy and the pin disagree.
- Rust: `omega_wdp::observation_cost` (`solve`, `verify_certificate_json`) at this commit.
- Evaluator: [`priced_observation_lean/Obl04Eval.lean`](../../../evidence/priced_observation_lean/Obl04Eval.lean),
  compiled as `lake build obl04_eval`.
- Comparator: `omega_engine/crates_rs/omega_wdp/src/bin/obl04_correspondence.rs`.

## Relation

No functor or other categorical claim is made. The relation is a refinement map.

| Lean | Rust |
|---|---|
| state `x : Fin n` | state `x`, label `s<x>` |
| instrument `i : Fin k` | instrument `i`, name `i<i>` |
| report, question and outcome values (natural numbers) | their decimal strings; both sides use only label equality (A4) |
| `price i` over `den` | `BigRational price i / den` |
| a value `Cost.fin v` | a `BigRational r` with `r · den = v` |
| `Cost.inf` | `None` |
| a subset `C` or suite `S` (a filtered list) | the mask with bit `x` for state `x`, bit `i` for instrument `i` |

## Method

1. `obl04_eval` evaluates the model's own definitions on every member of each family:
   `fixedOpt`, `cost` and `sufficientB` for every suite, `V` and `pick` for every state
   subset, `adaptiveOpt`, and the bad pairs (unresolved pairs with `separators = []`). The
   module's theorems tie these definitions to the specification: `fixedOpt_spec`,
   `sufficientB_iff`, `fixedTable_complete`, T3 to T5 with `bellmanTable_complete` and
   `pick_spec`, T6, and T2 through `badPair_iff_separators_nil`.
2. `obl04_correspondence` enumerates the same families itself, in Rust, and checks the
   instance encoding of each Lean line against its own. A shorter, longer or reordered Lean
   enumeration fails.
3. For each instance it runs `solve` and compares, under the relation:
   - the fixed value and every fixed-table row (cost and sufficiency);
   - the adaptive value and every Bellman row: value and chosen measurement. Rust takes the
     least index among minimizers; Lean `pick` takes the first minimizing instrument in shelf
     order; resolved and infeasible rows have no action on either side;
   - Rust's fixed suite against the Lean rows. It must be the least mask among the cheapest
     sufficient rows. That tie rule is Rust's own: Lean claims no fixed tie-break;
   - Rust's infeasible pair against the first Lean bad pair, or absent when there is none;
   - `verify_certificate_json` on a certificate built from the Lean rows alone. It must
     return `VERIFIED`.
4. It writes [`observation_cost_pilot.obl04_record.json`](../../../evidence/observation_cost_pilot.obl04_record.json),
   deterministic, with no timestamps, and exits 0 only when every instance agrees.

## Families (fixed here)

| family | domain | count |
|---|---|---|
| F | `n ≤ 3` states, `k ≤ 3` instruments, binary outcomes (each instrument ranges over all `2^n` rows), prices in `{1, 2, 3}`, `den = 1`; report and question range over all equality patterns on the states (restricted growth strings) | 368,464 |
| H | as F with `n ≤ 2` and `den = 2` (prices `1/2, 1, 3/2`), which exercises the T0 scaling map | 7,839 |
| W.fourState | the section 14.6 four-state instance, full tables (fixed 7, adaptive 4, first ask `A`) | 1 |
| W.submittedInfeasible | the COST-E01 submitted table, full tables (both optima infeasible; bad pairs `0-4`, `0-5`) | 1 |
| W.fano | the COST-P03 Fano instance, fixed table only (optimum 3). Its 256-row Bellman table is not evaluated, so its adaptive value is not compared. | 1 |

Restricting the report and the question to equality patterns loses nothing on either side:
both use only equality of labels. The witnesses are transcribed in Rust from the source
documents, not read back from the Lean output, and the encoding check compares them with
the Lean `Witness` definitions.

## Result (2026-11-10, Linux cloud session)

`obl04_correspondence: PASSED (376306 instances, 0 disagree)`. Every family agrees in full.
Toolchain: Lean 4.33.0 (commit `d8b18978`), rustc 1.97.0. Time: about 16 s for the Lean
evaluator and 19 s for the comparison.

## Mutations (each inside F; each failed by name and passed when reverted)

Each run edited `omega_wdp/src/observation_cost.rs`, rebuilt, and ran against the saved
Lean stream (`--lean-stream`, for local runs only; the evidence gate always reruns Lean).

| # | mutation | result | first reported difference |
|---|---|---|---|
| 1 | tie-break: greatest index among minimizers | FAILED, 153,938 disagree | `bellman_table` at `F;2;2;1;0,0;0,1;1.0/1.0;1,1`: Lean pick `0`, Rust `1` |
| 2a | worst child: `max` swapped for `min` in `options` | FAILED, 139,322 disagree | `adaptive_value` Lean `2`, Rust `1`; the verifier refuses the Lean rows |
| 2b | global value: `max` swapped for `min` | FAILED, 158,143 disagree | `adaptive_value` Lean `1`, Rust `0` |
| 3 | off-by-one pair: `(x + 2)..n` in `unresolved_pairs` | FAILED, 134,305 disagree | `fixed_value` Lean `inf`, Rust `0`; `infeasible_pair` missing |
| — | all reverted | PASSED, 0 disagree | |

Mutation 1 is not caught by the verifier check: `verify_certificate_json` accepts any
minimizing choice, so it accepts both tie rules. The Bellman-row comparison against `pick`
catches it.

## Claim limits

- Rust agrees with the proved model on F, H and the witnesses only. Outside them the
  existing Rust tests are bounded evidence, not proof.
- Evaluating the model trusts the Lean compiler as well as the kernel.
- The verifier check shows that the verifier accepts the proved model's rows. It does not
  show that the verifier rejects every wrong certificate.
- The Lean model has no caps (A5), and the family is far inside them. Behaviour at the caps
  is not covered.
- Whether the Lean statements say what the Codex means is a human review (OBL-03), not this
  check.

## Where the files live

The vendored Lean package and the record sit in `omega_engine/evidence/`, outside every
crate. The `omega_contracts` build script watches each crate's whole directory (EC-12
binding audit), so a record or a `.lake` build written inside a crate rebuilt
`omega_contracts` and everything above it on each of the nine correspondence runs: one
bind took 22 minutes. The spec, the manifest and this note stay in
`omega_contracts/evidence/`; the manifest is written once, at the end of a bind.

## Reproduce

From the repository root, with `lake` for Lean 4.33.0 on `PATH`:

```text
cargo run --release --locked --manifest-path omega_engine/crates_rs/Cargo.toml -p omega_wdp \
  --bin obl04_correspondence -- \
  --lean-package omega_engine/evidence/priced_observation_lean \
  --pin omega_engine/evidence/priced_observation_lean/priced_observation.lean_pin.json \
  --record omega_engine/evidence/observation_cost_pilot.obl04_record.json
```

`evidence_gate bind` runs this command for every pilot obligation (it is each obligation's
`correspondence.command` in the evidence spec).
