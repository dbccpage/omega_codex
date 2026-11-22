import WitnessedDifference.EvaluatorGluingDefect

/- Type-checked uses of existing proofs, in Omega's declared types. These are
   explicit reusable interfaces, not a transport of the legacy quotient types. -/
open WitnessedDifference.EvaluatorGluingDefect

-- B1
example : delta ⟨true, true, false⟩ = -1 := lggr_triple_delta
-- D1
example (t : EvalTriple) : delta t = -1 ∨ delta t = 0 ∨ delta t = 1 := delta_trichotomy t
-- D4: a unit-weight cancellation witness, not a zero-defect inference.
example : sumDelta cancelSample = 0 ∧ (∀ t, t ∈ cancelSample → delta t ≠ 0) ∧ egd cancelSample = 2 :=
  cancellation_countermodel
-- E2
example (s : List EvalTriple) : (cnt gpass s : Int) - cnt loc s = sumDelta s :=
  global_minus_local_eq_sumDelta s
-- E6
example (s : List EvalTriple) : egd s = 0 ↔ ∀ t, t ∈ s → zdr t = true := egd_zero_iff_all_zdr s
-- E7: both components are carried, retaining Nat subtraction's exact statement.
example (s : List EvalTriple) : egd s = cnt ngd s + cnt pgd s := egd_eq_ngd_add_pgd s
example (s : List EvalTriple) : cnt zdr s + cnt ngd s + cnt pgd s = s.length := defect_kinds_partition_length s
-- E8
example (s : List EvalTriple) : sumDelta s = (cnt pgd s : Int) - cnt ngd s := sumDelta_eq_pgd_minus_ngd s
-- E10
example (s : List EvalTriple) : (egd s : Int) + sumDelta s = 2 * cnt pgd s := egd_add_sumDelta s
example (s : List EvalTriple) : (egd s : Int) - sumDelta s = 2 * cnt ngd s := egd_sub_sumDelta s
-- E11
example (s : List EvalTriple) : cnt ngd s ≤ cnt loc s := ngd_le_local_passes s
-- E16 FORMAL source reading: this keys the FOUR verdict-pair classes.
-- It must not be silently relabeled as a theorem about the three defect kinds.
example : ¬ ∃ key : EvalTriple → Bool, ∀ x y, (key x = key y ↔ diagClass x = diagClass y) :=
  no_bool_key_exact
-- E18 / H2b count partition
example (s : List EvalTriple) : cnt gfail s = cnt ngd s + cnt lrgr s := failures_eq_ngd_add_lrgr s
-- H2a's relevant numerical premise, not the source's entire deployment guard.
example (s : List EvalTriple) : cnt ngd s < cnt gfail s ↔ ∃ t, t ∈ s ∧ lrgr t = true :=
  ngd_lt_failures_iff_lrgr s
-- I6 is a direct use of core equality congruence, for arbitrary carrier maps.
example {X P R : Type} (p : X → P) (f : P → R) {x y : X} (h : p x = p y) :
    f (p x) = f (p y) := congrArg f h
