"""Distinctions bounded context: finite quotient solving and marked reports.

AuthorityEffect: None.

Pure Python (no I/O, no subprocess): `quotient` solves coarsest stable
quotients of finite systems, `quotient_checker` independently re-derives
and checks quotient receipts (its independence from `quotient` is its
purpose — do not merge them), `marked` owns marked partition reports,
`adapter` adapts tuple-observation fixtures to the solver's JSON systems.
Drivers and replays live in `entrypoints`/`experiments`, not here.
"""
