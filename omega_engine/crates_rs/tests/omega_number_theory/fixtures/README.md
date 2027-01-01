# omega_number_theory test fixtures

AuthorityEffect: None.

`dyadic_source_oracle.json` is a byte copy of
`atlas/finite_obstruction_calculus/witnessed_difference_programme/evidence/dyadic_source_oracle.json`
in `dbccpage/omega_codex` at `2deba4b` (last changed there in `a3bf192`, the
WDP atlas migration). SHA-256:
`2160ca745b6993cb99a52132b128ed7cb8cd7b0aa3b69ab4f3ef2673446cec24`.

The test used to `include_str!` it from `omega_engine_atlas/coda_atlas/...`,
which left this repository with the atlas migration, so the whole
`dyadic_presentation` target stopped compiling. The copy restores the test
against the same bytes. It certifies nothing beyond the 63 inclusions and 378
turns the test replays.
