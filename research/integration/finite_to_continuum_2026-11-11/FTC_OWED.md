# Finite to continuum: OWED items

Four open obligations found while carrying `atlas/finite_to_continuum` into the DAG. Each is an
OWED node with its own admission. Ids: see `ids.json` beside this file.

| Slice | Admission | What is owed | Carried neighbours | Discharge |
|---|---|---|---|---|
| G1 | `dyadic_integer_thread_selection_admission` | Selecting the integer threads among the dual threads (the 2-adic integers) of the dyadic tower, or a topology on Z[1/2]/Z whose continuous dual is Z. Only then is the dual Z and its dual the circle. | F4 (inverse-of-three thread is no integer's; prefixes are natural), DER-67, OWE-10 | Lean statement with the selection or topology as a hypothesis, plus a countermodel showing it is needed. |
| G2 | `circle_haar_integral_admission` | The circle U(1), its characters `e_k`, normalized Haar measure, and the integral of `e_k` equal to `[k = 0]`, identified with the normalized sums of F3. | F2, F3; legacy Mathlib `atlas/finite_to_continuum/lean4/circle_haar.lean` | Statement over a declared analysis host, plus the identification with F3. |
| G3 | `primitive_dyadic_root_tower_admission` | One scalar ring without zero divisors with a compatible primitive 2^n-th root for every n. | F3 (hypothesis of every statement); fixture: Int has no primitive 2^n-th root for n >= 2 | Core-only construction, e.g. `Z[x]/(x^(2^(n-1)) + 1)` and its direct limit, meeting `PrimitiveRoot` at every n. |
| G4 | `declared_regularity_constant_admission` | A true bound on the defect (e.g. `M2 >= |f''|`) or on the finite-size remainder of a named observable. | F7 (understated constant misses), F8 (proxy label) | For a named observable, its regularity bound or a finite certificate of the constant. |

Written arguments already in the repository for G1:
`atlas/finite_obstruction_calculus/witnessed_difference_programme/docs/01_substantiated/cs_q_presentation_completion.md`
(sections 3 and 4) and `lane_e_character_duality_completion.md` in the same folder.
