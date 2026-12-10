# Lessons carried into woland v002

**AuthorityEffect:** None
**authorized_by:** null

v002 adds one capability to v001: the three budget states at integer spend 0. v003 through v010 stay unbuilt. This file is not a V1.0RC.

## Carried

- A post-send timeout stays `OutcomeUnknown`. A refund of that row is refused. Completion order and submission order do not pair a blank row with a request. An exact provider and model are kept only when the stored row already has them, or when one unrecovered request remains. The historical NEXT-W-1 blanks stay `provider` `unknown` with both candidates listed.
- Spend is an integer. A float is refused. `Settled` spend must be integer 0. Paid dispatch stays off.
- `authority_effect` stays `None`. `authorized_by` stays null.
- v001 validate, canon, mine, screen, and receipt stay in `woland_v001`. This crate does not replace that binary.

## Left where they were

- The v001 receipt command still requires `input_sha256` to be a string and still refuses `refusal_reason` and `unchecked_candidate_sha256`. v002 does not edit that command.
- The v001 screen still matches the clean panel before the failing witness. v002 does not edit that screen.
- `NEXT-W-1` stays OPEN. This version does not state `N(6) = 3`.
- `RQ-WOL-04`, `DX1`, `OBS-03`, `OBS-11`, and `CHAL-12` stay OPEN.
- Signal-2-alone lockdown, `HOLD_OR_REPAIR` when the match is absent, the scheduler merge, and production signing stay unassigned.

## Claim boundary

Supports: a v002 record of `PreflightRefused`, `OutcomeUnknown`, and `Settled` at integer spend 0, and a classification of the recorded NEXT-W-1 panel rows by those rules.

Does not support: a new model call, a sealed v001 receipt for the earlier calls, a solution of the indexed gap, or a live release.

Narrowest defensible claim: v002 records the three budget states, refuses a refund of `OutcomeUnknown`, refuses a non-zero or float `Settled` spend, and leaves the two historical timeout rows unassigned.

Next test: v003, the closed eight-letter tape, after this budget record has been reviewed. That version is not started here.
