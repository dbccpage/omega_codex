# Lessons carried into woland v003

**AuthorityEffect:** None
**authorized_by:** null

v003 adds one capability: a mined pattern may carry a letter sequence from `{E, R, C, I, Λ, D, M, T}` only. That digest is stored as `tape_id`. The string `CP` is refused before a tape id is made. An attachment record is a separate call: the caller supplies the source operad id, the letters, and the evidence. Unknown body fields are refused. v004 through v010 stay unbuilt. This file is not a V1.0RC.

## Carried

- A post-send timeout stays `OutcomeUnknown` in `woland_v002`. A refund of that row is refused there. This crate does not reclassify the NEXT-W-1 panel and does not re-measure those counts.
- Spend stays an integer in v002. `Settled` spend there must be integer 0. Paid dispatch stays off. v003 does not add a budget state.
- `authority_effect` stays `None`. `authorized_by` stays null.
- v001 validate, canon, mine, screen, and receipt stay in `woland_v001`. v002 budget commands stay in `woland_v002`.
- The eight-letter tape stores the glyph `Λ`. `machine.py` stores the word `Lambda` and accepts `Λ` as an alias. Both spellings stay visible. This crate does not edit `machine.py`.
- The character `I` is a tape letter. `contracts.py` `ACTS` `I` through `VII` is a different list. `Act I` is not accepted as a letter.
- Four stage lists stay unmerged: the seven-act retinue, the OEARS count, the Teamwork count, and the seven-stage perimeter. Three identities stay unmerged: the literary cast, the PFP gates, and the five protocol seats. A token from those lists is refused as a letter. No OEARS stage name is imported, because that count was not selected in the compressed set.
- `OBS-04` stays OPEN. The live motif string is not edited. Refusing `CP` here does not close that row.
- `RQ-WOL-04`, `DX1`, `OBS-03`, `OBS-11`, and `CHAL-12` stay OPEN.
- README `DispatchedInFlight` and the ledger name `Reserved` stay unmatched. `kernelCertified` stays on the machine Lean file and off this record. Those names are refused as tape letters. This crate does not pick one of them.
- Inherited counts are not re-measured. Records are LF text when committed.

## Left where they were

- The v001 receipt command still requires `input_sha256` to be a string and still refuses `refusal_reason` and `unchecked_candidate_sha256`. v003 does not edit that command.
- The v001 screen still matches the clean panel before the failing witness. v003 does not edit that screen.
- The three validated NEXT-W-1 operads store stage names `PROPOSE` and `CHECK`. They carry no tape. `NEXT-W-1` stays OPEN. This version does not state `N(6) = 3`.
- Signal-2-alone lockdown, `HOLD_OR_REPAIR` when the match is absent, the scheduler merge, and production signing stay unassigned.

## Claim boundary

Supports: a v003 `tape_id` for a fixture whose tokens are in the eight-letter tape, with `Λ` and `Lambda` stored as the glyph `Λ`, an attachment record that keeps the caller-supplied source operad id beside that tape id, and a refusal that emits no id for `CP`, for a ninth letter, for an unknown body field, or for a token from a list the compressed notes kept separate.

Does not support: a change to the live motif string, a repair of the `Lambda` spelling in `machine.py`, a tape written onto the three `leave_recorded` rows, a closed `OBS-04`, a new model call, or a sealed v001 receipt.

Narrowest defensible claim: v003 emits a `tape_id` only after every token is one of the eight letters, refuses `CP` and unknown body fields before that id is returned, and leaves the recorded stage-name rows with `tape` null unless a separate `attach` call supplies the source id, the letters, and the evidence.

Next test: v004, the two-signal quarantine record, after this tape has been reviewed. That version is not started here.
