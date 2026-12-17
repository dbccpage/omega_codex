# R5 — Corpus architecture

Central question: what is a cheap architecture that does not lie about the mathematics, for the corpus described in the packet?

Baseline, not to be re-run in this campaign: 544 exported Aleph modules, 45,527 declarations, 18,180 theorem bodies, about 1.48 GB JSONL, 190,773 Math files not processed, 0 verified mathematical equivalences.

`detect.py` line 631 walks combinations inside a bucket. The emission cap is not a bound on that loop. A type bucket of n declarations has n(n-1)/2 potential pairs. Propose indexed or bounded retrieval that does not pretend to be exhaustive search. Use dependency fingerprints and the existing package identity. Do not recommend a replacement for inventory, index, or Ball unless you name a measured obstruction. Raw JSONL is the current export, not a permanent mathematical store.

Do not launch S0–S4. Design them. Stages of about 100, 1,000, 10,000, 50,000, and 200,000 source files. For each, give peak memory, disk, compilation, extraction, retrieval, verification, failure recovery, a discovery metric, an acceptance criterion, and a stop condition. Numbers you do not derive must be labeled as budgets a later run would have to measure, not as measurements.

Package-aware module identity and toolchain isolation are already required by the production repair. Interrupted runs must not resume a torn checkpoint or a shard whose digest changed.
