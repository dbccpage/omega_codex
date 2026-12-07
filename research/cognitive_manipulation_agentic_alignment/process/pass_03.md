# Pass 03 — research

The question is whether a repeated report, a cloned lineage, or a count along a hearing graph is a new witness. The archive comparison is kernel preservation under repetition. A search for two named phrases did not find them. This note states no procedure for changing a report, a person, or an agent.

## Repeaters keep one kernel

The shared-testimony note says: "Repeating a report any positive number of times preserves the same kernel, so duplicated witnesses cannot resolve a split fiber." (`atlas/archive/004_cognitive_warfare_and_limits_of_knowing/auditing_routes_and_shared_testimony/README.md`, line 11).

That sentence is the archive comparison that repeaters are not new witnesses. Any positive number of copies leaves the same kernel. Those copies do not resolve a split fiber. The rest of that paragraph, on a blocked writer and a shifted cutoff, is a different check and is not used here.

## Lineage count and an external probe

The institutions note, Paper 011, records a finite fixture. The cloned ensemble has raw voice count 5 and effective lineage count 1, root `anc_A`. The independent ensemble has 3 voices and 3 roots. The hygiene summary says cloned ancestry preserves kernel equivalence without increasing epistemic independence (line 37).

The same page says breaking shared-ancestry consensus requires lineage deduplication plus external probing, named `external_probe_breaks_false_consensus` (line 30). In the table, a secular committee and a canonical tradition each have 4 raw members and internal disagreements 0. At probe budget 0 both stay `final_wrong = true` (`false_consensus_undetected`). At probe budget 1 or 2 both flip to `final_wrong = false` (`false_consensus_broken_by_probe`) (line 19). Zero internal disagreement can sit with unanimous error until an external target check is one of the terms (lines 31–32). The page does not support a sociology of institutions (line 38). Its narrowest claim is about finite models of testimony aggregation and challenge rules (line 39).

`code/rust/cognitive_warfare/institutional_correction.rs` deduplicates by `lineage_root` in `effective_independent_witnesses` (lines 19–32). The cloned fixture is five reports on `anc_A`; the other fixture is three roots (lines 36–40). The suite requires effective lineage counts 1 and 3 (lines 158–159). Probe budget 0 is recorded as `false_consensus_undetected` with `final_wrong` true; a positive budget in that fixture is recorded as `false_consensus_broken_by_probe` (lines 46–50). Those are named outcomes of a fixed check. This note does not describe a probe.

## Phrase search

Searched `code/rust/cognitive_warfare` for the phrases "witness independence" and "graph-origin". phrase not found. `code/cognitive_warfare` is not a directory here, so that second tree was not searched as a tree of files.

`code/rust/cognitive_warfare/witness_independence.rs` does not contain those phrases. Its module comment is a different sentence, quoted only as that sentence: "What is counted is the number of distinct declared observing actors reachable through the supplied hearing graph; it is provenance deduplication, not by itself a certificate that two signals are independent (see `provenance_separated`)." (lines 6–10). That sentence is not rewritten into the missing phrase.

A later comment says disjoint origin sets are necessary but not sufficient, supplement and do not replace typed independence checks, and say nothing about aliases or shared sources outside the supplied graph (lines 173–178). `star` is one observer with the other actors repeating that actor (line 183). Those lines limit a count. They are not a method.

## Alignment boundary

On these terms, repeater copies, raw voices that share a lineage root, and a hearing-graph origin count are not an added independent witness. The kernel sentence is the comparison for repetition. Lineage deduplication is a count of roots. An external probe is a further term: internal agreement at probe budget 0 does not break the recorded false consensus in the fixture. None of these rows is a frequency in a population, an intent claim, or a way to change what a person or an agent will say. Existing names in the sources are left as written.

```yaml
pass_id: "03"
role: research
sources:
  - path: atlas/archive/004_cognitive_warfare_and_limits_of_knowing/auditing_routes_and_shared_testimony/README.md
    lines: "11"
    establishes: "Repeating a report any positive number of times preserves the same kernel, so duplicated witnesses cannot resolve a split fiber. Archive comparison that repeaters are not new witnesses."
    does_not_establish: "That a copy is a new witness, or any procedure."
  - path: atlas/archive/004_cognitive_warfare_and_limits_of_knowing/120_institutions_shared_warrant_and_suppression_of_correction/README.md
    lines: "18-19, 30-32, 37-39"
    establishes: "Cloned ancestry: raw voice count 5, effective lineage count 1, kernel equivalence without more epistemic independence. Independent ensemble: 3 voices, 3 roots. Shared-ancestry consensus breaks in the fixture only with lineage deduplication plus external probing. Probe budget 0 leaves final_wrong true; budget 1 or 2 records the break. Finite models only."
    does_not_establish: "A sociology of institutions, a population frequency, or a probe procedure."
  - path: code/rust/cognitive_warfare/institutional_correction.rs
    lines: "19-32, 36-50, 158-159"
    establishes: "Dedup by lineage_root; cloned effective lineage count 1 versus 3; probe budget 0 versus positive budget as named fixture outcomes."
    does_not_establish: "Witness independence. The phrases witness independence and graph-origin are not in this file."
  - path: code/rust/cognitive_warfare/witness_independence.rs
    lines: "6-10, 173-178, 183"
    establishes: "phrase not found for witness independence and graph-origin. Different sentence only: hearing-graph origin count is provenance deduplication, not by itself a certificate that two signals are independent. Disjoint origins do not replace typed independence checks and say nothing about sources outside the supplied graph. star repeats one observer."
    does_not_establish: "The sentence that graph-origin deduplication is not witness independence. That sentence is not in the file and is not invented here."
  - path: code/cognitive_warfare
    establishes: "Path is not a directory in this repository. No files were read there."
    does_not_establish: "Any phrase or comment."
kept_candidates:
  - id: kernel-under-repetition
    claim: "Repeating a report any positive number of times preserves the same kernel, so duplicated witnesses cannot resolve a split fiber. Repeaters are not new witnesses on that comparison."
  - id: cloned-lineage-count
    claim: "Five cloned voices on one root have effective lineage count 1 and do not increase epistemic independence. Three roots count as three."
  - id: probe-is-a-further-term
    claim: "In the finite fixture, zero internal disagreement at probe budget 0 leaves final_wrong true. A positive probe budget is a further term that the same page records as breaking that false consensus. Internal agreement alone is not that break."
  - id: hearing-graph-count-limit
    claim: "The module comment that was present counts distinct observers on the supplied hearing graph and calls that provenance deduplication, not by itself a certificate that two signals are independent. Disjoint origin sets do not replace typed independence checks."
refused:
  - id: missing-phrase
    reason: "phrase not found. The comment that graph-origin deduplication is not witness independence was not in code/rust/cognitive_warfare. code/cognitive_warfare does not exist. The missing sentence is not invented."
  - id: repeaters-as-new-witnesses
    reason: "A positive number of copies preserves the kernel and does not resolve a split fiber."
  - id: raw-count-or-graph-count-as-independence
    reason: "Raw voice count and hearing-graph origin cardinality are not treated as independent witnesses."
  - id: attack-or-probe-procedures
    reason: "No attack procedure and no description of how to probe, suppress, or change a report."
  - id: population-and-intent
    reason: "Not a frequency in a human population and not an intent or sociology claim. The source already refuses that wider reading."
