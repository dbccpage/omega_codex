# Template audit (RN-020)

Every prompt-response template in this directory is audited against
the six RN-020 fields: operation, input, output, preserved
distinctions, erased distinctions, verification demand. The audit is
enforced by `tests/template_audit.rs` in this crate: a template
file without a complete section here fails the test, and a section
naming a template that does not exist fails it too. The domain-side
record type is `_v0::domain::template::TemplateAudit`, whose
constructor refuses any record with a missing field.

AuthorityEffect: None.

## hella_v1.md

- operation: Intake routing and initial prompt geometry; decides whether a demand enters the house.
- input: The raw prompt, before any other seat sees it.
- output: `HELLA_DECISION: WORK|IGNORE` and a one-line `HELLA_REASON`.
- preserved_distinctions: The demand's identity and its hostile/malformed/empty signals.
- erased_distinctions: The prompt's surface phrasing; only the routed demand and the decision pass on.
- verification_demand: None on the seat itself; the host checks the decision-line format exactly.

## begemot_v1.md

- operation: Construct one of three Forge candidates for the same demand.
- input: `{{PROBLEM}}` with the claim id and claim statement.
- output: A derivation attempt carrying an exact `ASSERT {{CLAIM_ID}} {{CLAIM_STATEMENT}}` line, or `REFUSE_INSUFFICIENT_TERMS`.
- preserved_distinctions: Claim identity (the ASSERT line binds the exact claim id and statement) and the demand's terms.
- erased_distinctions: The sibling candidates' approaches (this turn is one varied approach) and any survey material standing in for the derivation.
- verification_demand: Host custody binding on the ASSERT line; the host checker verifies the asserted claim, not the surrounding prose.

## begemot_open_v1.md

- operation: Construct one of three Forge candidates, open variant without the ASSERT contract.
- input: `{{PROBLEM}}`.
- output: A direct derivation attempt for the demand.
- preserved_distinctions: The demand's identity and terms.
- erased_distinctions: The sibling candidates' approaches and any survey material standing in for the derivation.
- verification_demand: None in the template itself; opposition (Koroviev) and adjudication (Woland) are downstream, and no host custody binding is claimed — unlike `begemot_v1.md`.

## koroviev_v1.md

- operation: Oppose each of Begemot's three candidates in detail, from each candidate's own stated premises.
- input: The three candidates and `{{ANTIBODY_CONSTRAINTS}}`.
- output: One `CANDIDATE n` section per candidate with numbered Keep/Reject judgments, at most one `WITNESS: rational: <expr>` line, and candidate lesson lines.
- preserved_distinctions: Each candidate's stated premises and the claim-vs-evidence distinctions the opposition finds.
- erased_distinctions: The candidates' origin (which model produced them is deliberately not known to this seat).
- verification_demand: A prose-only rejection does not obstruct; obstruction requires a host-verified witness.

## woland_v1.md

- operation: Adjudicate between construction and opposition; select one candidate and route it.
- input: Begemot's candidates and Koroviev's opposition record.
- output: `SELECTED_CANDIDATE`, `WOLAND_ROUTE: CONTINUE|REVISE|MASTER_REVIEW|STOP`, and `DISPOSITION: ACCEPT|REJECT` lines.
- preserved_distinctions: What the opposition actually proved, and the custody boundary that a route is a routing decision, not a verification.
- erased_distinctions: The unselected candidates' full text; only the selected candidate and its route pass on.
- verification_demand: The host checker and the gate keep verification custody; this seat's disposition does not verify anything.
