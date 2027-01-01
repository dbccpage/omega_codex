# Unrecoverable Register (As-Is)

Definition used:
- "Unrecoverable as-is" means current refactored code cannot reproduce textbook-equivalent behavior without at least Tier B recovery or Tier C redesign.

## True missing capabilities

| capability_id | capability | status | required tier | reason not recoverable as-is | reconstruction target layers |
|---|---|---|---|---|---|
| CAP-007 | `rs_out_prompt_verbose` | Missing | Tier C | Imported by `solve.py`, no symbol in current `omega_engine_os` | `adapters/`, `engine/runtime`, `contracts/` |
| CAP-011 | `tower_projection` | Missing | Tier B | No current symbol; textbook references removed `ascent` path | `adapters/`, `engine/search`, `types/` |
| CAP-013 | `lefschetz_from_sign_field` | Missing | Tier B | No current symbol; only conceptual references remain | `engine/search`, `adapters/`, `contracts/` |
| CAP-014 | `everett_branch_and_heal` | Missing | Tier C | No callable bridge function despite related search modules | `engine/search`, `adapters/`, `trace/`, `contracts/` |
| CAP-035 | Curator verdict contract (typed, deterministic mapping) | Missing | Tier C | Current logic is ad-hoc Python+LLM JSON parse; no typed Rust contract | `contracts/`, `types/`, `validation/`, `adapters/` |
| CAP-038 | `rs_out_prompt` | Missing | Tier C | Textbook claims API; no current symbol observed | `adapters/`, `engine/runtime`, `contracts/` |

## Non-recoverable textbook path claims (obsoleted by architecture)

| capability_id | textbook claim | status | reason |
|---|---|---|---|
| CAP-025 | Broad Appendix-A lib.rs registration block | Deprecated/Obsoleted | Active `src/lib.rs` exports only `hello` under module `omega_core` |
| CAP-026 | `oe_domain/oe_application/oe_adapters/oe_infrastructure` | Deprecated/Obsoleted | Current code organized under `omega_engine_os/*` |
| CAP-027 | `ascent/*` runtime references as active code path | Deprecated/Obsoleted | `src/ascent` absent in current tree |
| CAP-037 | Appendix E section-to-file map | Deprecated/Obsoleted | File map no longer matches refactored paths |
| CAP-040 | Module name parity (`anomalon_core`) | Deprecated/Obsoleted | Active module symbol is `omega_core` |

## Evidence anchors

- `anomalon_kernel/courage/application/solve.py` imports missing symbols directly in multiple acts.
- `anomalon_kernel/omega_core/src/lib.rs` active `#[pymodule]` exports only `hello`.
- `anomalon_kernel/omega_core/.textbooks/textbook_omega_engine/textbook.md:1740-1789` claims legacy registration shape that is no longer true.
