# Woland v006 one Lean snippet

The command is `lean`. Its body has `op` equal to `check` and a `snippet` string. A blank snippet, a foreign import, or a repeated import returns a null row before process creation. The host sends the exact UTF-8 snippet to an installed Lean 4.33.0 executable on stdin and captures its exit and two stream flags. It never launches an installer or toolchain proxy.

The runner uses one profile for a real pinned compiler and one for its absence. It verifies recorded observations against their original profile and checks local execution against the installed profile. Use `--require-profile lean-4.33.0` to require compiler execution. The host uses its executable search path to locate Lean. The inherited `env_read` field records access to a `.env` file. Lean executes trusted local input with the caller’s OS permissions.

The replay observation binds compact UTF-8 stdin with SHA-256. The reply id hashes the ASCII prefix `woland-connect-reply\n`, sorted-key compact UTF-8 JSON for the full reply, and a final LF. The source digest covers repository-relative Cargo.toml, Cargo.lock, then sorted src/**/*.rs. Each path is followed by NUL, LF-normalized content, and NUL.

**Supports** replaying one local compiler invocation on a supplied fixture.

**Does not support** a solver verdict or an isolated service for hostile Lean programs.

**Narrowest defensible claim** The host can record a quiet exit zero and distinguish it from a type error, a missing process, or an absent exit.

**Next test** exercise the local Symbol Game refusal and replay id in v007.
