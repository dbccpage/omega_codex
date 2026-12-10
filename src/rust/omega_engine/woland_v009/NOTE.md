# Woland v009 four tower moves

Send `tower` with `op`, `move`, `change`, `s`, `d`, and `b`. The `move` operation accepts discharge, build, enlarge, and refuse. Each quantity is a JSON integer or a rational object with integer `n` and nonzero integer `d`. A written step uses arbitrary-precision arithmetic. With all integers the result is an integer. A rational operand produces a reduced rational object with a positive denominator. A held step preserves the exact input representation of `s`.

The [archived tower reference](../../../../experiments/anomalon/omega_engine_moscow/woland_v0000/woland_swarm/0_asi/code/zero_asi/witness_tower.py) is at the relocated v0000 path. Its demand account checks set cardinalities. The v009 runner independently computes the signed scalar contract with Python `Fraction`.

The replay observation binds compact UTF-8 stdin with SHA-256. The reply id hashes the ASCII prefix `woland-connect-reply\n`, sorted-key compact UTF-8 JSON for the full reply, and a final LF. The source digest covers repository-relative Cargo.toml, Cargo.lock, then sorted src/**/*.rs. Each path is followed by NUL, LF-normalized content, and NUL.

**Supports** computing the written step and preserving the prior demand on the other routes.

**Does not support** a witnessed discharge of a real task or permission to execute a next demand.

**Narrowest defensible claim** For the tested integer and rational inputs, only discharge and build with `change` equal to `none` write `s - d + b`.

**Next test** check adjacent label collapse and replay the three historical v001 ids in v010.
