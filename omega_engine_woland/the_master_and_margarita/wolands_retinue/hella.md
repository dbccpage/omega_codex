# Hella -- Stateless Deterministic Hygiene Scanner & Cold Syntax Filter

**Canonical Operator:** `E_hygiene` (Deterministic Innate Pre-Filter)  
**Presentation Persona:** Hella (The Cold Syntax Vampire)  
**AuthorityEffect:** `None`

---

## 1. Technical Operator Profile (`E_hygiene`)

`E_hygiene` is a stateless, deterministic, non-LLM pre-filter executed at the ingress of the swarm. It protects downstream LLM seats and reasoning loops from malformed, bloated, or hostile inputs.

### Executable Duties (Deterministic / No LLM)
1. **UTF-8 Byte Validation:** Asserts pure UTF-8 encoding without BOM (`\xef\xbb\xbf`).
2. **Schema & Contract Validation:** Verifies structural compliance against `TaskContractV1` and operad JSON schemas.
3. **Forbidden Field Detection:** Rejects unauthorized privilege elevation or forbidden state mutations.
4. **Digest Presence Assertion:** Verifies presence of mandatory `governance-symbol-game` SHA-256 digest (`SWARM_GOVERNANCE_MISSING` trigger).
5. **Duplicate Identifier Detection:** Flags colliding `finding_id`, `seat_id`, or `task_id` declarations.
6. **Malformed Packet Rejection:** Rejects truncated JSONL lines, unclosed fences, or malformed YAML envelopes before execution.

---

## 2. Mathematical & Residual Mapping

* **Residual Sort:** `syntax_hygiene_residual`
* **Operator Mapping:** Maps $R_{\text{malformed\_syntax}} \to R_{\text{clean\_ingress}}$
* **Deterministic Contract:** Pre-model, zero token cost, fail-closed on malformed input.

---

## 3. Persona Presentation Overlay (Optional)

In dramatic novella renderings, Hella appears as the silent, cold sorceress maid of Apartment 50 whose gaze turns corrupt bureaucratic paperwork into dust before it reaches the Master's table.
