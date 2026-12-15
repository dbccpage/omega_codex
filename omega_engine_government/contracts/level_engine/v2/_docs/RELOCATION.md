# Level Engine relocation ruling v2

AuthorityEffect: None.

This ruling supersedes the filesystem placement in the original RULINGS.md.
The original ruling remains unchanged in historical/RULINGS.md. Its mathematical
claims, sealed-source restrictions, and recorded pins are not rewritten.

Baseline B is 0f39f69a19777766aff39d639a9a1d5c6fa24563, protected by
refs/tags/level-engine-pre-split-20260925. Python 3.14 is required for baseline
comparisons. The exhaustive inventory is migration/disposition.json.

Research implementations belong to Symbol Game's fenced
infrastructure/tower_research/level_engine adapter. Its domain exports contain
ports and value objects only. Python calculations remain research-grade and
carry no production verification authority. Rust-port work remains in the backlog.

Operations own gate, build, pin verification, replay, preflight, injections,
and Lean orchestration. The public interface is symbol-game level-engine;
the installed level-engine alias is retained for version 0.1.x only.
No filesystem wrapper remains at the legacy location after cutover.

The v1 resolver reads only the full recorded Git revision and path.
Unavailable objects yield HISTORICAL_BYTES_UNAVAILABLE. Archived bytes and
current resources are never substituted for missing Git objects. Original
reach-receipt/1 bytes and encoding remain unchanged. The v1 archive preserves
every source artifact as data and is excluded from runtime package discovery.

Active bindings and generated records belong to v2 package resources and
authenticate the relocated checker registry. Mutation is directed to an
explicit empty output directory, never the installed package or v1 archive.
Workspace and vendor context is supplied explicitly. Lean payloads use Lean
4.34 and the existing shared ExactRat library.

Cutover requires exhaustive ledger coverage, unchanged-byte validation,
historical receipt replay, fixture parity, refusals and injection checks,
focused tests and type checks, Lean axiom checks, and installed-wheel commands
executed outside the repository. Reports distinguish baseline failures from
migration regressions.
