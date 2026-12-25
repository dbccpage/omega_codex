{
  "derived_under_policy": "SPK-006-UAWD",
  "summary": {
    "narrowest_defensible_thesis": "In the relational re-admission regime R, with the declared class of finite presentations (X,Y,f), finite demands, and the declared order (total carrier size |X|+|Y|, tie-break |D|), the least exhibited situation of demonstrated inadequacy exists at size 3 and is UNDERDETERMINED: exactly two non-isomorphic situations attain it, the separation-collapse S_sep = ({a,b},{*},const; D=sep{a,b}; w=(a,b)) and the recovery-failure S_rec = ({a,b},{*},const; l(*)=a; D=rec{b}; w=b). Minimality is proved, not asserted: |X|>=2 (a witness needs two distinct protected points), Y nonempty (totality), |D|>=1 (clause-free demands are vacuously discharged). The word 'indeficiency' is REJECTED AS REDUNDANT: every reading that gives it precise content collapses compositionally onto 'exhibited non-discharge relative to a stated demand'; the demand-free reading is not definable without admitting a canonical demand. The result is regime-relative (in V the target predicate is not well-formed) and order-relative (under refinement/inclusion order there is no least, only two minimal incomparable situations).",
    "evidence_scope": "Finite hand proofs plus one UNCOMPILED Lean 4 core file (no compiler output supplied; no CHECKED claim made). Scope covers: the size-3 minimality argument, the two-least-situation underdetermination, the R0-R7 ladder rulings, rulings on T1-T10, eight neighbor separations with finite models, and the redundancy proof for the coined word. Out of scope and not claimed: any general calculus, any operad, any repair theory, any transfer of v003-v004 validations, and any audit of antibodies A1-A30 beyond those named in the prompt (the inventory text is not supplied).",
    "next_concrete_test": "Two tests, in order. (1) Host runs `lake env lean UAWD006L1.lean` and reports exit code plus `#print axioms` for both theorems; until then the Lean artifact stays UNCOMPILED and the minimality/uniqueness half stays UNFORMALIZED. (2) Decide whether the positive-token witness restriction is forced, by testing the empty-presentation-vs-nonemptiness-demand situation (size 0) for non-degeneracy: if a negative witness is admissible without trivializing the notion, the size-3 minimality theorem loses its premise and the least situation drops."
  },
  "sections": [
    {
      "name": "S1_regime_declaration",
      "rows": [
        {
          "regime": "R (relational re-admission)",
          "statement": "Carriers X,Y; total maps f : X -> Y; lifts l : Y -> X; demands D; the discharge relation; and a comparison/equivalence on situations are re-admitted as data of the investigation, beyond the v005 void prohibitions.",
          "price": "Every object-level claim below is conditional on this re-admission. It is listed in the ledger (section S13, list 2). Nothing here is derived from the void regime.",
          "regime_relative": true,
          "v_complement": "In V, object-level carriers, relations, functions, observers, time and permanence remain forbidden. A witness token requires (i) two distinguishable items and (ii) an identification between them. Both are object-level relations. Therefore the predicate 'P is demonstrably inadequate w.r.t. D' is NOT WELL-FORMED in V, not false and not undecided. The substantive V result is negative: V cannot host the target question. The engine acknowledges that its own prose and this serialization are relational at metalevel (consistent with P4)."
        },
        {
          "regime_switch_check": "No silent switch. Every rung, testbed item and separation model below is evaluated in R unless explicitly tagged V.",
          "note_on_P4": "P4 says the void prohibitions are a negative admission policy, not a generating foundation. That is respected: V is not used to evade the question, it is answered with a definite (negative, well-formedness) verdict."
        }
      ]
    },
    {
      "name": "S2_word_indeficiency",
      "rows": [
        {
          "step": "1_ambiguity_recorded",
          "reading_a": "'in-deficiency': the status of being inside a deficient condition. Connotes a location/state attributed to the presentation.",
          "reading_b": "'in deficiency': a state of deficiency / a deficit. Connotes a quantity or shortfall magnitude.",
          "adopted": "Reading (a) only, and only in the demand-indexed form. Reading (b) is refused outright: no measure is forced (see S9), so a deficit-magnitude reading would import an unadmitted measure.",
          "equivocation_guard": "No sentence below uses the word in sense (b). Where a magnitude is discussed it is named 'violation count' or 'edit distance', never 'indeficiency'."
        },
        {
          "step": "2_define_before_use",
          "candidate_definitions_tested": [
            {
              "kind": "status/verdict of a presentation",
              "verdict": "NOT DEFINABLE DEMAND-FREE",
              "proof_sketch": "Attempt to define inadequacy without a demand. Every candidate reduces to a hidden demand: 'f is not injective' hides the separation demand; 'l o f != id' hides the recovery demand; 'f is not an isomorphism' hides both; 'the image is not closed' hides a closure demand plus an admitted ambient operation. There is no presentation-only invariant that all reasonable speakers of 'inadequate' agree on. Hence a demand-free reading is not definable; adopting one would require ADMITTING a canonical demand, which is a separate act, not a derivation."
            },
            {
              "kind": "event/witness token",
              "verdict": "DEFINABLE but already named",
              "note": "The token is naturally called the witness; calling the token 'indeficiency' conflates evidence with status."
            },
            {
              "kind": "degree/graded measure",
              "verdict": "REFUSED",
              "note": "No measure is forced (S9). Importing one would make 'least' measure-dependent without warrant."
            },
            {
              "kind": "relation between presentation and demand",
              "verdict": "DEFINABLE, and this is the only reading with content",
              "definition_offered": "END(P,D) holds iff there exists a token t in the presented data such that t certifies failure of D at P. This imports object-level relationality, which is priced by the R declaration."
            },
            {
              "kind": "parasitic on undefined neighbors",
              "verdict": "APPLIES to readings (a)-demand-free and (b)",
              "note": "Those readings are parasitic on 'deficiency', 'deficit', 'shortfall', none of which are separately defined here."
            }
          ]
        },
        {
          "step": "3_neighbor_collapse_test",
          "table": [
            {"neighbor": "obstruction", "collapse": "partial", "residual": "Obstruction is class-universal (no member of K discharges D); END is instance-local. PROVED: obstruction(K,D) and P in K imply END(P,D). So obstruction is strictly stronger; it does not suffice as a name for the instance-local status, but END does not suffice to name obstruction either."},
            {"neighbor": "refusal", "collapse": "no", "residual": "Refusal = END + an admitted halt-policy act (P5). Not interchangeable."},
            {"neighbor": "unmet demand", "collapse": "yes, semantically", "residual": "Unmet demand is the semantic condition; END adds only that a certificate token is present in the situation. In the finite decidable class with exhaustive evaluation admitted, this residual is empty."},
            {"neighbor": "non-discharge", "collapse": "YES - decisive", "residual": "None. 'Exhibited non-discharge' is the fully compositional paraphrase of END. This is the collapse that decides the word."},
            {"neighbor": "inadequacy", "collapse": "yes", "residual": "'Inadequate relative to D' is END minus the certificate slot. The prompt's own usage already supplies it."},
            {"neighbor": "defect / deficit / shortfall", "collapse": "no", "residual": "These carry graded or structural connotations (corank, kernel size) that END does not. They are not synonyms; they are also not needed."},
            {"neighbor": "insufficient supply", "collapse": "no", "residual": "Orthogonal (P6). Supply is about available containers/codes; END is about a stated demand failing at an instance."},
            {"neighbor": "failure", "collapse": "ambiguous", "residual": "'Failure' straddles states 1 and 3 of the four-way distinction. END pins state 3, but so does 'witnessed non-discharge'."},
            {"neighbor": "incompatibility", "collapse": "no", "residual": "Symmetric, arity-2 relation between structures. END is arity-2 but asymmetric and demand-indexed."},
            {"neighbor": "residual", "collapse": "no", "residual": "About leftover codes after a split (P2 branch). Different subject matter."},
            {"neighbor": "loss", "collapse": "no", "residual": "Loss = information destroyed by f (its kernel). Loss can occur with no demand at all, hence without END."},
            {"neighbor": "boundary", "collapse": "no", "residual": "Metalevel admission limit. Different level."}
          ],
          "finding": "Exactly one neighbor collapses completely: non-discharge. Exactly one other (inadequacy) collapses modulo the certificate slot. Since the certificate slot is itself an existing term ('witness'), the compound 'exhibited non-discharge relative to a stated demand' is available from existing vocabulary at zero cost."
        },
        {
          "step": "4_vacuity_test",
          "admitting_witness": "S_sep: X={a,b}, Y={*}, f(a)=f(b)=*, D={sep(a,b)}, token w=(a,b). END holds.",
          "non_witness": "S_id: X={a,b}, Y={a,b}, f=id, D={sep(a,b)}. Exhaustive check of the single clause: f(a)=a != f(b)=b. END fails; adequacy is PROVED (four-way state 2).",
          "second_non_witness": "S_empty_demand: X={a,b}, Y={*}, f=const, D={} (no clauses). Vacuously discharged; END fails. Shows the demand, not the map, is doing work.",
          "verdict": "Not vacuous. The class splits."
        },
        {
          "step": "5_well_definedness_test",
          "under_isomorphism": "INVARIANT. An isomorphism of situations (u:X->X', v:Y->Y', w:X-lift-preserving) with u bijective, v o f = f' o u, u(D)=D', u(token)=token' preserves END in both directions. Alpha-renaming of carriers is a special case.",
          "under_simulation": "NOT INVARIANT. If (u,v) is a mere simulation (u,v not injective, u(D) not assumed onto D'), then END(P) does not imply END(P') and END(P') does not imply END(P): u need not hit the witnessing pair, and D' need not contain the image of the witnessing pair. Consequence: the 'least' question must be posed modulo ISOMORPHISM only, or the order must be re-declared as simulation-refinement, in which case 'least' changes meaning (see S7, order B).",
          "under_carrier_extension": "DEPENDENT ON THE DEMAND LANGUAGE. With a selective demand (only listed pairs protected), adding unprotected points to X preserves END. With a universal demand (all pairs protected), adding a point creates new violations and can turn non-END into END. Indeficiency is therefore not monotone in general; monotonicity is a property of the demand language, not of the notion."
        },
        {
          "step": "6_boundary_of_definition",
          "smuggled_items_checked": [
            {"item": "mandate to repair", "required_by_END": false},
            {"item": "requirement to continue", "required_by_END": false, "evidence": "S10 model M-NC: a singleton class containing an END situation has no continuation at all, yet END holds."},
            {"item": "unique continuation", "required_by_END": false},
            {"item": "preference for presentation continuation over demand revision", "required_by_END": false},
            {"item": "observer's verdict", "required_by_END": false, "how_internalized": "See S4. The token is part of the presented data; no evaluator outside the tuple is quantified over."},
            {"item": "chronology", "required_by_END": false, "restatement_without_time": "END is a structural property of a tuple. 'Persisting indeficiency' is restated as: the same tuple continues to satisfy the defining condition, with no temporal quantifier."},
            {"item": "authority to substitute", "required_by_END": false},
            {"item": "demand-formation rule", "required_by_END": false, "note": "END takes D as input. It never generates one."}
          ],
          "extra_admissions_needed": "None for END itself. The positive-token restriction (S13 list 2) is the only non-compositional ingredient."
        },
        {
          "step": "7_final_status",
          "status": "REJECTED AS REDUNDANT",
          "proof_of_rejection": "Three-case exhaustion over the five candidate kinds in step 2. (i) Demand-free status: not definable without admitting a canonical demand (proof sketch given). (ii) Graded measure: refused, no measure forced. (iii) Parasitic condition: refused. (iv) Witness token: already named 'witness'. (v) Presentation-demand relation: definable, and definitionally identical to the compound 'exhibited non-discharge relative to a stated demand', which is built from existing terms. In no case does the coinage supply content absent from the compound.",
          "nearest_precise_substitute": "END(P,D) -- 'exhibited non-discharge of P relative to D'. Verdict token in the four-way scheme: WITNESSED(P,D).",
          "what_was_lost": "Only the one-word noun for the demand-relative status. What is gained is the removal of the temptation to read deficiency as a property of a presentation simpliciter, which the ambiguity analysis showed to be undefinable. Nothing structural is lost; no theorem below changes statement if END is substituted for 'indeficiency' throughout."
        }
      ]
    },
    {
      "name": "S3_class_and_order",
      "rows": [
        {
          "class_K": "Finite presentations. A presentation is a tuple P = (X, Y, f) with X, Y finite types (sets) and f : X -> Y total. A demand is D in a declared finite demand language L over P. A situation is a tuple S = (P, D, tau) where tau is either a certificate token or one of the verdict markers NO_WITNESS / ADEQUACY_PROVED / UNDECIDED.",
          "demand_language_L": [
            "SEP(A): A is a finite set of unordered pairs {x1,x2} of distinct points of X. Discharged iff for every {x1,x2} in A, f(x1) != f(x2). Token: a pair with f(x1)=f(x2).",
            "REC(A, l): A subset of X and a lift l : Y -> X. Discharged iff for every x in A, l(f(x)) = x. Token: a point x in A with l(f(x)) != x.",
            "CLOSE(op): an ambient binary operation op on Y. Discharged iff f(X) is closed under op. Token: a pair (u,v) in f(X)x f(X) with op(u,v) not in f(X)."
          ],
          "admissions_required_by_L": "SEP needs no extra structure. REC admits a lift l (justified only by the fact that the initial data names 'Lift'; see S7). CLOSE admits an ambient operation on Y. Each is listed in the ledger."
        },
        {
          "order_A_primary": "Carrier-size order. S <= S' iff |X| + |Y| <= |X'| + |Y'|, with tie-break |D| <= |D'|. This is the order used for the headline theorem.",
          "why_not_others": [
            "Number of admitted primitive acts: rejected as primary because it counts symbols, and constructor/symbol count alone is not minimality (P7). Reported only as a secondary sanity check.",
            "Number of demand clauses: rejected as primary because a one-clause demand can sit on a huge carrier; used only as tie-break.",
            "Certificate length: rejected as primary because minimal certificate is not minimal support (P7). Reported separately in S13 list 4.",
            "Inclusion/refinement: retained as ORDER B, reported in S7 as producing a different (negative) answer."
          ]
        },
        {
          "order_B_secondary": "Simulation-refinement. S <= S' iff there exist u : X -> X', v : Y -> Y' (and l-compatible map if lifts are present) with v o f = f' o u, u maps D-clauses into D'-clauses, and u maps the certificate token to the D' certificate token. No injectivity assumed.",
          "equivalence_declared": "Isomorphism of situations: a simulation (u,v,l-map) with u bijective, u(D)=D', u(token)=token'. FORGETS: the internal labeling of carriers, the multiplicity of clauses beyond those matched, and any structure not mentioned by L (ambient operations, chronology, observer)."
        },
        {
          "least_means": "Existence of an element of the class that is (i) END-satisfying and (ii) <= every other END-satisfying element under the declared order. Existence must be proved, not merely 'small'. Both orders are treated; order A yields existence with two witnesses, order B yields non-existence."
        }
      ]
    },
    {
      "name": "S4_demonstrably_and_existing",
      "rows": [
        {
          "term": "existing presentation",
          "reading": "'the presentation at issue' -- the tuple P in the situation. No permanence, duration, or time is quantified (P4 honored).",
          "rejected_reading": "'an enduring object that persists'. Explicitly not used. 'Persisting indeficiency' is restated timelessly as 'the same tuple satisfies the defining condition'."
        },
        {
          "term": "demonstrably",
          "internalization": "A demonstration is a TOKEN THAT IS PART OF THE PRESENTED DATA. For SEP it is a pair (x1,x2) with x1 != x2 and f(x1)=f(x2); for REC it is a point x with l(f(x)) != x; for CLOSE it is a pair (u,v) in the image whose op-sum is off-image. Each token is a finite object computable from the tuple alone.",
          "no_outside_observer": "The defining condition is 'exists t in data such that Certify(t)'. No quantifier ranges over evaluators, viewers, or agents. The exhaustive-check variant is also internal: it is a finite enumeration over the clauses of D, again a computation on the tuple. An unspecified outside verdict is inadmissible and is not used anywhere below.",
          "admitted_extra": "Admission E1: exhaustive finite evaluation over the clause set of D counts as a demonstration. Without E1, 'demonstrably' would require an explicit token even when the clause set is tiny and enumerable. E1 is listed in the ledger and is the ONLY place where a computation-by-enumeration is licensed."
        },
        {
          "term": "inadequate",
          "relativity": "Always relative to a stated D. The engine could not prove a demand-free notion (S2 step 2), so 'inadequate' without a demand is reported as INCOMPLETE, not silently filled in.",
          "proof_mode_used": "Primarily an UNSATISFIED-DEMAND WITNESS with an explicit token. Secondary modes present in the testbed: FAILED DECODER WITNESS (T2, exact readback), FORBIDDEN IDENTIFICATION (T7), EXHAUSTIVE FINITE CHECK (the control case R3 and the adequacy side of T1). NOT used: non-discharge pulse (that is V-regime vocabulary and is not well-formed in R), and explicit contradiction in a declared class (used only for T5/T6, where it is reported as impossibility, not ordinary inadequacy)."
        },
        {
          "four_way_instances": [
            {"state": 1, "label": "NO INDEFICIENCY WITNESS SUPPLIED", "instance": "P=({a,b},{*},const), D={sep(a,b)}, tau = NO_WITNESS. Semantically END holds; no token emitted."},
            {"state": 2, "label": "ADEQUACY PROVED", "instance": "P=({a,b},{a,b},id), D={sep(a,b)}, tau = ADEQUACY_PROVED with the single-clause enumeration."},
            {"state": 3, "label": "WITNESSED", "instance": "P=({a,b},{*},const), D={sep(a,b)}, tau = CERT((a,b))."},
            {"state": 4, "label": "UNDECIDED", "instance": "P over X={0..9}, Y={0..9}, D with 45 clauses, tau = UNDECIDED (evaluation budget not admitted). Distinct from state 1: state 1 is silence, state 4 is an explicit recorded non-resolution."}
          ],
          "P6_honored": "State 1 is strictly weaker than states 2 and 3. No sentence below infers adequacy from absence of a token, and no sentence below infers 'no adequate presentation exists in K' from a witnessed END."
        }
      ]
    },
    {
      "name": "S5_descent_ladder",
      "rows": [
        {
          "rung": "R0",
          "content": "Nothing admitted: no act, no presentation, no demand.",
          "verdict": "NOT WELL-FORMED for the target predicate",
          "proof": "END(P,D) is defined only on tuples (P,D,tau). At R0 the domain of that predicate is empty. Empty-domain is not falsity: 'no situation at R0 is demonstrably inadequate' is true only in the degenerate sense that the predicate has no argument. Recorded as not-well-formed, deliberately distinguished from false.",
          "demonstrated_inside": "n/a"
        },
        {
          "rung": "R1",
          "content": "One undifferentiated pulse or act, no articulation, no demand.",
          "verdict": "NOT WELL-FORMED",
          "proof": "Two independent failures. (i) No demand, so 'inadequate' is incomplete (S4). (ii) No articulation, so no token can exist: a token requires two items and a relation between them, and R1 admits neither. Even granting a demand, no witness is possible.",
          "demonstrated_inside": "n/a"
        },
        {
          "rung": "R2",
          "content": "One split-act with two non-coalescing incidences, no demand.",
          "verdict": "WELL-FORMED BUT NOT END-SATISFYING",
          "proof": "Grant the weakest separation demand 'the two incidences stay distinct'. It is DISCHARGED by hypothesis (non-coalescing). Exhaustive check over one clause. So this rung is a control, not an instance. Note the dependency: the verdict flips if the demand is instead 'the two incidences coalesce', which is a different demand, not a different rung.",
          "demonstrated_inside": "Yes, by one-clause enumeration."
        },
        {
          "rung": "R3",
          "content": "Presentation plus a demand that it discharges (control case).",
          "verdict": "CLASSIFIED NOT END-SATISFYING (required by the prompt)",
          "instance": "S_id = ({a,b},{a,b},id), D={sep(a,b)}.",
          "proof": "f(a)=a, f(b)=b, a != b, so the unique clause is separated. Adequacy proved; four-way state 2. This is the non-witness of the vacuity test.",
          "demonstrated_inside": "Yes."
        },
        {
          "rung": "R4",
          "content": "Presentation plus demand plus witness of non-discharge.",
          "verdict": "IN -- FIRST SATISFIABLE RUNG",
          "instance": "S_sep = ({a,b},{*},const), D={sep(a,b)}, tau=CERT((a,b)).",
          "proof": "f(a)=*=f(b) and a != b. Token is a sub-object of the tuple. No external evaluator.",
          "minimality_note": "R4 is the rung at which the target predicate first has a model. R0-R2 have none; R3 has a model of the class but not of the predicate."
        },
        {
          "rung": "R5",
          "content": "Presentation, two competing demands, one discharged and one not.",
          "verdict": "IN, NOT MINIMAL",
          "instance": "T3 below.",
          "proof": "END holds for the undischarged demand, so the rung is END-satisfying. It is strictly larger than R4 (two clauses instead of one, same carrier), so it cannot be least under order A. Its value is diagnostic: it proves END is a property of the PAIR (P,D), not of P.",
          "demonstrated_inside": "Yes, for the undischarged clause."
        },
        {
          "rung": "R6",
          "content": "Presentation with a demand that no admitted continuation can satisfy.",
          "verdict": "IN, NOT MINIMAL, AND SEPARATED FROM R4",
          "separation_proof": "R6 asserts a UNIVERSAL claim over a continuation class K'; R4 asserts an EXISTENTIAL claim about one tuple. PROVED IMPLICATION: if the presented P is in K' and no member of K' discharges D, then END(P,D) (instantiation). CONVERSE FAILS: S_sep with K' = all presentations has END but is not obstructed, since the separating map discharges D. Hence R4 is strictly weaker and is the correct minimal rung.",
          "extra_admission": "R6 requires admitting the continuation class K' as data. That admission is not needed for R4 and is therefore excluded from the minimality claim."
        },
        {
          "rung": "R7",
          "content": "Two individually harmless situations whose joint situation is END-satisfying.",
          "verdict": "IN, NOT MINIMAL",
          "instance": "Realized version of T7 (see S6). X={a,b,c}, contrasts C1=(a,b), C2=(c,d) with d outside; i1 = identify(a,c), i2 = identify(b,c). Each alone preserves both contrasts; jointly {a,b,c} collapse and C1 dies.",
          "proof_of_realizability": "Alone i1: classes {a,c},{b},{d} -- a!~b and c!~d, both contrasts survive. Alone i2: classes {b,c},{a},{d} -- both survive. Joint: classes {a,b,c},{d} -- a~b, C1 destroyed. Witness token: the pair (a,b) inside the joint equivalence closure.",
          "why_not_minimal": "The joint situation strictly contains both components under order A (carrier grows or clause count grows).",
          "caveat": "Requires the reading 'individually safe = safe in isolation from the base'. Under the sequential reading the rung is ILL-POSED with two identifications (see S6 T7)."
        }
      ]
    },
    {
      "name": "S6_testbed_rulings",
      "rows": [
        {
          "id": "T1",
          "ruling": "IN. Rung R4 (collapse side) / R3 (split side).",
          "detail": "Collapse: ({0,1},{*},const) with D=sep{0,1}, token (0,1). Split: ({0,1},{0,1},id) with the same D, discharged.",
          "status": "This is a LEAST SITUATION under order A in the lift-free fragment.",
          "counterexample_challenge": "Challenged three ways. (i) Negative-witness admission: the empty presentation against a nonemptiness demand has size 0 and would beat it -- blocked only by the admitted positive-token restriction. (ii) Lift admission: S_rec also has size 3 and is non-isomorphic -- this defeats uniqueness, not existence. (iii) Order change: under order B, T1-collapse is minimal but incomparable with the closure failure, so it is not least. The collapse survives all three challenges as A MINIMAL situation; it does not survive as THE unique least."
        },
        {
          "id": "T2",
          "ruling": "IN. Rung R4. Proof mode: FAILED DECODER WITNESS.",
          "detail": "Roles r1,r2; one public token t; exact-readback demand REC({r1,r2}, l). Since l is a function of t alone, l(t) is a single element and cannot equal both r1 and r2. Witness: whichever role x has l(t) != x.",
          "isomorphism": "Isomorphic to S_rec under the identification X={r1,r2}, Y={*}, l(t)=r1, A={r2}. Hence T2 is the recovery-flavored least situation and is the second member of the underdeterminating pair.",
          "P2_discipline": "P2's lower bound (0 or 1 residual codes insufficient, 2 suffice) is a statement about REPAIR supply in the public-collapse branch. It is NOT a statement about least-indeficiency. Conflating them would violate P7. T2 supplies the witness; P2 supplies nothing about minimality of the witness."
        },
        {
          "id": "T3",
          "ruling": "IN. Rung R5. Used as the demand-relativity witness, NOT as a least situation.",
          "detail": "X={0,1,2}, f(0)=0, f(1)=1, f(2)=1. D1=sep{(0,1)}: f(0)=0 != f(1)=1, discharged. D2=sep{(1,2)}: f(1)=f(2)=1, violated, token (1,2). Same presentation, same witnessed distinctions, opposite verdicts.",
          "conclusion": "END is a property of (P,D). Any definition of END as a property of P alone is refuted by this finite model.",
          "counterexample_challenge": "Does T3 make END arbitrary? No. The token (1,2) is still internal and demand-indexed; relativity of the verdict is not arbitrariness of the evidence. Does T3 defeat minimality? No: |X|+|Y| = 3+3 = 6 > 3."
        },
        {
          "id": "T4",
          "ruling": "IN. Rung R4. Non-separation (closure) indeficiency.",
          "detail": "Z/4. f(x)=2x: injective, image {0,2}, closed under + (2+2=0 in image). g(x)=2x+1: injective, image {1,3}, NOT closed (1+1=2 not in image). Both have zero collisions. Witness for g: the pair (1,1) with op(1,1)=2 off-image.",
          "significance": "END does not require a collision. A fully injective, full-rank presentation can be END-satisfying. This kills any definition of END as 'f is not injective' or 'the kernel is nontrivial'.",
          "counterexample_challenge": "Is 'image closed' a demand or a property? It is a demand clause plus an ADMITTED ambient operation on Y. Without that admission T4 is not expressible. Also challenged: is the witness unique? (1,1) is the only offending pair up to order; 3+3=2 is also off-image, so there are two tokens. Multiplicity does not affect minimality."
        },
        {
          "id": "T5",
          "ruling": "IN, classified as IMPOSSIBILITY (rung R6) with an R4 consequence, NOT as ordinary inadequacy.",
          "detail": "Bundle {W,C,P}: two sides (2 distinct payloads), one public token (1 channel), deterministic residual-free readback (readback map must be injective on roles). Pigeonhole: an injection from a 2-element set into a 1-element set does not exist. Hence EVERY member of the class fails.",
          "why_impossibility_not_ordinary": "The failure is certified by a cardinality argument over the whole class, not by an exhibited collision in one tuple. The universal claim requires admitting the class; ordinary END does not.",
          "honest_complication": "T5 ALSO yields an R4 witness: pick either role, its readback collapses. So T5 is simultaneously R6 and R4-consequencing. Classification as R6 is about the FORM OF THE BEST AVAILABLE CERTIFICATE, not about exclusivity. Stated explicitly rather than hidden.",
          "counterexample_challenge": "Could the pigeonhole argument itself be the token? Only after choosing a role; the choice is forced but still a choice. If the positive-token restriction is relaxed to allow cardinality certificates, T5 becomes an R4 instance of size 3 and would tie with S_sep. This is a real sensitivity and is recorded."
        },
        {
          "id": "T6",
          "ruling": "OUT of the least-situation question. Retained only as a blocking example.",
          "reason": "T6 concerns MAXIMAL SAFE QUOTIENTS with no greatest one -- a 'least repair' question. Least-indeficiency and least-repair are different extremal notions (P7). Admitting T6 into the derivation would smuggle the repair question into the minimality claim.",
          "blocking_use": "It proves the two notions are independent: order A gives a least indeficiency (S_sep), while T6 shows a repair order can have maximal-but-no-greatest elements. Therefore 'least situation for indeficiency' must not be read as 'least repair'."
        },
        {
          "id": "T7",
          "ruling": "IN under the isolation reading; ILL-POSED under the sequential reading. Rung R7.",
          "realization": "X={a,b,c,d}; contrasts (a,b) and (c,d); identifications i1=(a~c), i2=(b~c). Isolation-safe individually; joint closure merges a,b,c and destroys (a,b).",
          "ill_posedness_proof": "Under the sequential reading (each identification judged safe given the previous ones), two identifications cannot destroy a contrast without one of them destroying it alone: destroying a contrast requires a path between its endpoints, and a path of length 2 through a middle point c requires both (a~c) and (c~b), of which the second alone already creates the path a~c~b. Hence the sequential reading admits no two-identification model. The prompt's T7 is therefore realizable only under the isolation reading, which must be stated.",
          "counterexample_challenge": "Does R7 threaten minimality? No: the joint situation is strictly larger under order A."
        },
        {
          "id": "T8",
          "ruling": "OUT. Not applicable to the least-situation question.",
          "reason": "Presupposes an admitted lattice P/Q, a meet-diagonal demand and a universal-join demand, plus an alternative supplement S. None of the lattice structure or the supplement demand is forced by the initial data (P1, P3). Including it would import an unadmitted algebraic setting into a minimality claim.",
          "retained_as": "Operational warning only: the existence of an alternative supplement S illustrates that demand choice is not canonical, which supports the S2 finding that no demand-free inadequacy is definable. Warning, not evidence."
        },
        {
          "id": "T9",
          "ruling": "OUT. Relational re-admissions that bear on NOTHING about the least situation.",
          "reason": "K2 vs C4 distinguishes bipartiteness/odd cycles; C6 vs 2K3 distinguishes connectivity. Neither exhibits a presentation failing a stated demand with an internal token at size below 3, and neither interacts with order A or order B as declared. They are graph-theoretic analogies, not derivations.",
          "explicit_disclaimer": "The C6 vs 2K3 example is tempting as an analogy for 'minimal but incomparable'. Analogy is not proof. The order-B non-existence result in S7 is proved independently and does not cite T9."
        },
        {
          "id": "T10",
          "ruling": "NOT WELL-FORMED IN R; classified in V as non-answerable.",
          "detail": "The monistic one-pulse pattern and the two-echo pattern (P4) have no carrier, no map, no demand. In R they are not presentations, so END is undefined on them. In V they satisfy the void prohibitions and differ in recovery, but V forbids the object-level relations a token requires.",
          "contribution": "They supply the V-regime negative result (S1) and nothing else. They do NOT supply a least situation in either regime."
        },
        {
          "testbed_health": "The testbed is NOT ill-posed in R overall. Eight of ten items are evaluable (T1,T2,T3,T4,T5,T7 in; T6,T8,T9 out with reasons; T10 regime-mismatched). No replacement catalog is needed. The two items that required repair (T7 reading, T5 classification) are repaired in place with proofs."
        }
      ]
    },
    {
      "name": "S7_least_situation_decision",
      "rows": [
        {
          "decision": "(b) UNDERDETERMINATION -- for the full admitted vocabulary under order A.",
          "statement": "Under class K, order A (carrier size, tie-break clause count), equivalence = isomorphism of situations, and the admitted vocabulary {SEP, REC, CLOSE}, there are EXACTLY TWO non-isomorphic END-satisfying situations of minimal size, namely S_sep and S_rec (equivalently T1-collapse and T2/T10-recovery). They differ in witness structure (arity-2 collapsed pair vs arity-1 mis-recovered point), in demand structure (SEP vs REC), and in comparison behavior (S_sep is preserved under carrier extension with selective demands; S_rec is not, since adding a point can enlarge A).",
          "fragility_warning": "Drop REC from the demand language and the answer becomes (a) DETERMINATION with S_sep as the unique least. Add negative witnesses and the answer becomes a size-0 situation. Switch to order B and the answer becomes (c) NO LEAST. The underdetermination is therefore real but narrow: it lives exactly in the choice of demand language and order, both of which are admissions, not derivations."
        },
        {
          "minimality_proof_order_A": [
            "Lemma 1 (two source points needed). An SEP token is a pair (x1,x2) with x1 != x2 in X. Hence |X| >= 2. Premise: positive-token witnesses (admission A2).",
            "Lemma 2 (nonempty codomain). f is total, so for any x in X, f(x) in Y. X nonempty (Lemma 1) implies Y nonempty, so |Y| >= 1.",
            "Lemma 3 (nonempty demand). A demand with zero clauses is vacuously discharged: the discharge condition is a universal quantification over the empty clause set. Hence |D| >= 1 for any END-satisfying situation. Same lemma covers REC (empty A) and CLOSE (no admitted op).",
            "Lemma 4 (recovery needs two source points). If |X| = 1 then any l : Y -> X satisfies l o f = id_X, so every REC demand is discharged. Hence a REC token requires |X| >= 2.",
            "Bound. |X| + |Y| >= 2 + 1 = 3 for every END-satisfying situation in the SEP and REC fragments.",
            "Attainment. S_sep and S_rec both realize 3. Hence 3 is the minimum and it is attained.",
            "Classification at size 3. |X|+|Y| = 3 with |X| >= 2 forces {|X|,|Y|} = {2,1}. Case |X|=2,|Y|=1: f is the unique constant map. SEP fragment: D must contain at least one of the unique pair {a,b}; up to isomorphism D = {sep(a,b)} and the token is forced. REC fragment: l(*) is a or b, A is the complementary singleton; up to isomorphism l(*)=a, A={b}. Case |X|=1: excluded by Lemmas 1 and 4. Hence exactly two isomorphism classes."
          ],
          "non_isomorphism_proof": "An isomorphism of situations is a permutation u of {a,b} with v o f = f o u (automatic, f constant), l-map compatibility, u(D)=D', u(token)=token'. Identity: preserves f and l but D_sep != D_rec. Swap a<->b: preserves f but sends l(*)=a to a point mapped to b, contradicting l'(*)=a. Hence no isomorphism. The two least situations are non-equivalent."
        },
        {
          "order_B_result": "NO LEAST SITUATION under simulation-refinement.",
          "argument": [
            "S_sep is minimal: a simulation INTO S_sep must hit the witnessing pair (a,b) with u(a) != u(b), forcing |X'| >= 2 and hence |X'|+|Y'| >= 3; combined with the size bound, the only simulations into S_sep come from size-3 situations isomorphic to it.",
            "S_close (the Z/4 closure failure, g(x)=2x+1) is minimal: any simulation into it must preserve the ambient operation and the off-image sum, which S_sep cannot supply (S_sep has no admitted op).",
            "S_sep and S_close are INCOMPARABLE: a simulation S_sep -> S_close would need v(*) = g(u(a)) = g(u(b)), forcing u(a),u(b) in {0,2}, so u cannot hit a pair whose op-sum is off-image; a simulation S_close -> S_sep would need the witnessing pair (1,1) to map to a collapsed pair of distinct points, impossible since u(1)=u(1).",
            "Hence the class of END-satisfying situations under order B has minimal elements but no least one. Reported as (c), not as a choice among the minimal ones."
          ],
          "status": "Hand proof. The incomparability claims are finite checks that are NOT formalized (see S11)."
        },
        {
          "negative_witness_branch": "If witnesses may be negative (absence tokens), the situation (empty X, empty Y, empty f) against the demand 'X is nonempty' has size 0 and beats everything. It is BLOCKED by admission A2 (positive-token witnesses only). The engine flags this as the single most load-bearing admission in the whole derivation and nominates it as the next boundary (S14). Degeneracy argument for the block: with negative witnesses admitted, every demand containing a positive existential clause is unmet by the empty presentation, so the 'least' situation would carry zero information about mapping behavior and the notion would cease to discriminate."
        },
        {
          "what_is_NOT_claimed": "Not claimed: a universal least situation; a canonical indeficiency; that the least situation grounds a calculus; that a least repair exists; that the two least situations can be ranked by any admitted measure (they tie under carrier size, clause count, and violation count -- see S9)."
        }
      ]
    },
    {
      "name": "S8_neighbor_separations",
      "rows": [
        {
          "pair": "END vs obstruction",
          "model_A": "S_sep with K = all presentations: END holds; obstruction fails (the separating map discharges D).",
          "model_B": "n/a -- no model of obstruction-without-END exists when the presented instance lies in K.",
          "result": "PROVED ONE-DIRECTIONAL IMPLICATION: obstruction(K,D) and P in K imply END(P,D), by instantiation. Converse refuted by model_A. Separation is achieved by INDEX, not by mutual independence: obstruction is class-universal, END is instance-local. Reported as an implication with its premise rather than as a symmetric separation."
        },
        {
          "pair": "END vs refusal",
          "model_A": "S_sep with no policy token: END holds, refusal absent.",
          "model_B": "S_id (adequate) plus an admitted halt-policy token: refusal present, END absent.",
          "result": "Separated both ways. Consistent with P5: refusal = END + admitted policy act, and adds nothing object-level."
        },
        {
          "pair": "END vs unmet demand (undemonstrated)",
          "model_A": "Same tuple ({a,b},{*},const) with D={sep(a,b)}; tau = NO_WITNESS in one case, tau = CERT((a,b)) in the other.",
          "result": "Separated by the certificate slot alone. IMPORTANT COLLAPSE CONDITION: in the finite decidable class WITH admission E1 (exhaustive evaluation), the two coincide extensionally, because the enumeration always produces the token. The separation is therefore real only when E1 is withheld or the clause set exceeds the admitted budget. Stated rather than glossed."
        },
        {
          "pair": "END vs impossibility of any continuation in the class",
          "model_A": "S_sep with K = all presentations: END holds, continuations exist.",
          "model_B": "T5: impossibility holds; END also holds (as a consequence).",
          "model_C": "Singleton class K = {S_sep}: END holds and NO continuation exists in K.",
          "result": "Implies END under the membership premise (same proof as obstruction). Converse refuted by model_A. Model_C additionally proves that END is compatible with the total absence of continuations."
        },
        {
          "pair": "END vs defect / rank",
          "model_A": "S_sep has rank 0 (defect maximal) and END holds -- but only relative to D. The same map with D = {} has maximal defect and NO END. Defect without END.",
          "model_B": "g(x)=2x+1 on Z/4 is injective, full rank, zero defect, yet END holds via closure. END without defect.",
          "result": "Separated both ways. Rank/defect presuppose a graded structural measure that END does not."
        },
        {
          "pair": "END vs insufficient supply",
          "model_A": "S_sep: supply is ample (the class contains an adequate presentation, indeed the separating map), yet END holds.",
          "model_B": "S_id with D discharged but no residual-code container supplied: supply insufficient, END absent.",
          "result": "Separated both ways. This is P6 instantiated: 'no container supplied' is strictly weaker than 'the demand fails'."
        },
        {
          "pair": "END vs boundary of authority",
          "model_A": "S_sep with no authority admitted: END holds.",
          "model_B": "S_id with a decree token: authority admitted, END absent.",
          "result": "Separated. Authority is metalevel; END is object-level. No authority is used anywhere in S7."
        },
        {
          "pair": "END vs loss",
          "model_A": "S_sep loses information (kernel = all of X) and END holds.",
          "model_B": "Any non-injective f with D = {}: loss occurs, END absent.",
          "result": "Loss does not imply END; END does not imply loss (T4 closure failure is injective, zero loss, END holds). Separated both ways."
        }
      ]
    },
    {
      "name": "S9_gradedness_and_conservation",
      "rows": [
        {
          "gradedness": "BINARY in the declared regime.",
          "witness_token": "For SEP: a pair (x1,x2) with x1 != x2 and f(x1)=f(x2). For REC: a point x with l(f(x)) != x. For CLOSE: a pair (u,v) in the image with op(u,v) off-image. The token is the atomic evidence; there is no intermediate value.",
          "not_forced": "Neither binary nor graded is FORCED by the data. Binary is a consequence of the definition chosen (existence/nonexistence of a token), not a discovery about the world. A graded reading would require importing a measure, which is a separate admission."
        },
        {
          "measures_considered_and_not_admitted": [
            "violation density |violated clauses| / |D|: admitted only as a reporting convenience; it does NOT separate S_sep from S_rec (both have 1 clause, 1 violation, density 1).",
            "edit distance to the nearest adequate presentation: requires admitting a class of adequate presentations and an edit notion. Under it, S_sep is at distance 1 (re-split one point) and S_rec is at distance 1 (re-point the lift). They TIE. So this measure also fails to break the underdetermination.",
            "kernel size / rank defect: separates nothing here and presupposes an additive structure."
          ],
          "effect_on_least": "Because the two least situations tie under every measure considered, no admitted measure rescues uniqueness. If a future measure DID separate them, 'least' would become measure-relative and the current theorem would have to be restated per measure. Recorded as a standing sensitivity."
        },
        {
          "aggregation": "UNION is ADMITTED and DERIVED. If END(P,D1) with token w1 and END(P,D2) with token w2, then END(P, D1 u D2) with tokens {w1,w2}, because discharge is universally quantified over clauses and a violation of either clause violates the disjunction. ADDITION is DECLINED: there is no admitted operation summing evidential statuses, and inventing one would import a measure.",
          "conservation_note": "END is not conserved under carrier extension in general (S2 step 5): with selective demands it is preserved, with universal demands it can be created. Any 'defect propagates' intuition is therefore demand-language-dependent and must not be assumed."
        }
      ]
    },
    {
      "name": "S10_antibody_audit",
      "rows": [
        {
          "scope_disclosure": "The A1-A30 inventory text (D4) is NOT supplied in this context. The engine refuses to fabricate identifiers. Only the antibodies NAMED IN THE PROMPT are audited, plus the general classes they belong to. Everything else is marked NOT AUDITABLE rather than assigned a verdict.",
          "classification_key": "(i) applies to the least-situation question; (ii) applies only after re-admission of relational structure; (iii) inapplicable in the declared regime; (iv) survives only as an operational warning."
        },
        {
          "