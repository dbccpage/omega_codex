# omega_wdp::primitives test fixtures

AuthorityEffect: None.

`po000_mechanization_run.json` is a byte copy of
`atlas/projection_obstruction/projection_obstruction_paper/build/verification/current_run.json`
in `dbccpage/omega_codex` at `2deba4b`. SHA-256:
`e9e92cbedc2a7847dfd60db0dc605e3a1b51eb54e1c08bd1650f2beabbb30926`.

`mechanization_cross_check.rs` compares the Rust replication with the Python
mechanization receipt of the projection-obstruction paper. It used to read
`000_mechanization_run.json` from `omega_engine_atlas/...` or `coda_atlas/...`,
both of which left this repository with the atlas migration. That exact file
is not in `omega_codex` under its old name, so this is the paper's current
Python replay receipt from its new home, not a recovered copy of the old
bytes. It carries every key the cross-check reads.

It certifies only what the cross-check compares: the listed claim values agree
between the Python receipt and the Rust replication.
