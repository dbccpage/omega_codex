# woland v003 note

**AuthorityEffect:** None
**authorized_by:** null

One capability is in this crate. A mined letter fixture may carry `{E, R, C, I, Λ, D, M, T}`. The digest of that fixture is a `tape_id`. The string `CP` is refused before that id is made. An `attach` call keeps a caller-supplied source `operad_id`, that `tape_id`, and the caller-supplied evidence. `leave_recorded` still returns the three NEXT-W-1 rows with `tape` null. This note follows the four-role shape of `experiments/anomalon/omega_engine_moscow/woland_v0001/documentation/00_index.md`. It does not copy that set and does not edit it. Opponent items stay open. Counts inherited from v001 and v002 are not re-measured.

## researchers

- Roadmap v003 in `roadmap_v002_v010.md` asks for the closed tape and for a `CP` refusal before mining.
- `woland_swarm/paper.md` lines 86–90 name the alphabet and record `operand_ddc_motif: "CP"` as drift. `P` is not a letter. `OBS-04` stays OPEN there.
- `documentation/05_load_bearing.md` keeps the README glyph `Λ` and the Python token `Lambda` both visible.
- `documentation/06_opponent_open.md` keeps four stage lists and three identities unmerged. `RQ-WOL-04` stays OPEN.
- `documentation/03_team_woland_v0001.md` says `contracts.py` `ACTS` is `I` through `VII` and is not this tape, and that this v0001 tree has no Lean file for the tape.

## dev python

`machine.py` binds `CLOSED_TAPE` as `E`, `R`, `C`, `I`, `Lambda`, `D`, `M`, `T`. `normalize_letter` returns `Lambda` for `Λ` and for `Lambda`. Any other string raises `Refusal("closed_alphabet")`. v003 accepts the same two lambda inputs and stores the glyph `Λ`. The Python token is recorded on the letter row and the file is not edited. No swarm test module was run or changed.

## dev lean

v003 adds no Lean file. The v0001 tree's review found no Lean definition of this tape. `wolandswarmcore.lean` has `AuthorityEffect` constructor `none`. `wolandswarmmachine.lean` also has `kernelCertified`. That split stays unmatched. This crate's record uses the string `None` and refuses `kernelCertified` as a tape letter.

## opponent

The load-bearing tape check does not close the opponent file. These stay separate from the alphabet:

- Seven-act retinue, including `Act I`. The single character `I` remains a legal tape letter.
- OEARS count and Teamwork count. No stage name from those counts is imported. The labels `OEARS` and `Teamwork` are refused.
- Seven-stage perimeter: Intake through Close. The port ids `intake` through `terminal_gate` are a further list and are refused under their own code. v001 stage names `INTAKE` and `CHECK` are refused under another code.
- Literary cast and energies such as `E_terminal`. PFP gate ids such as `PFP-01-HELLA`. Protocol seats such as `Construct` and `Check`.

`OBS-04` stays OPEN. `live_motif_edited` is false. README `DispatchedInFlight` and ledger `Reserved` stay unmatched and are not tape letters.

## Claim boundary

Supports: the fixture mine, the `tape_id` field, an explicit attachment record, and the refusals named in `LESSONS.md`.

Does not support: editing the live motif, closing `OBS-04`, writing a tape onto the three `leave_recorded` rows, or a mathematical result about those operads.

Narrowest defensible claim: a legal letter fixture receives one `tape_id`, a caller can store that id beside a source operad id only by supplying both and the evidence, and `CP` or a foreign token receives none.

Next test: v004 after review. Not started here.
