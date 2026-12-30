/-
Repair action, circulation invariance, report insufficiency of the scalar mean,
the (SUM, COUNT) extension and the return routes, retired from the pinned source
lean4/SimplexNf/ExternalBqnf.lean. Arrows, d0, residual (the source repair_op),
V3 (the source Cycle3Vertex) and circulation come from BqnfSlice.
Lean core only. No Mathlib.
-/
import SnfRetirement.BqnfSlice

namespace SnfRetirement.ExternalBqnf

open SnfRetirement.BqnfSlice

/-! ## Repairs on a filled triangle -/

structure Triangle (V : Type) where
  v0 : V
  v1 : V
  v2 : V

/-- Alternating boundary of a filled triangle, as in the source. -/
def d1t {V : Type} (g : Arrow V → Int) (t : Triangle V) : Int :=
  g ⟨t.v1, t.v2⟩ - g ⟨t.v0, t.v2⟩ + g ⟨t.v0, t.v1⟩

theorem d1t_d0_cancellation {V : Type} (f : V → Int) (t : Triangle V) :
    d1t (d0 f) t = 0 := by
  unfold d1t d0
  dsimp
  omega

theorem repair_composition {V : Type} (α β : V → Int) (ω : Arrow V → Int) (e : Arrow V) :
    residual α (residual β ω) e = residual (fun v => α v + β v) ω e := by
  unfold residual d0
  dsimp
  omega

theorem repair_identity {V : Type} (ω : Arrow V → Int) (e : Arrow V) :
    residual (fun _ => 0) ω e = ω e := by
  unfold residual d0
  dsimp
  omega

theorem repair_preserves_d1t {V : Type} (α : V → Int) (ω : Arrow V → Int) (t : Triangle V) :
    d1t (residual α ω) t = d1t ω t := by
  unfold d1t residual d0
  dsimp
  omega

/-! ## Circulation is a repair invariant on the 3-cycle -/

theorem circulation_invariant_under_repairs (α : V3 → Int) (ω : Arrow V3 → Int) :
    circulation (residual α ω) = circulation ω := by
  unfold circulation residual d0
  dsimp
  omega

/-! ## The scalar mean is not a sufficient report under insertion -/

structure MeanRatio where
  num : Int
  den : Nat
  den_pos : den > 0

def MeanRatio.eqv (a b : MeanRatio) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

/-- History {1, 5} after inserting 9: sum 15, count 3. -/
def mean_hist_a_updated : MeanRatio := ⟨15, 3, by decide⟩
/-- History {2, 3, 4} after inserting 9: sum 18, count 4. -/
def mean_hist_b_updated : MeanRatio := ⟨18, 4, by decide⟩

/-- Both histories have mean 3: 1 + 5 = 3 * 2 and 2 + 3 + 4 = 3 * 3. -/
theorem histories_share_mean_three :
    (1 + 5 : Int) = 3 * 2 ∧ (2 + 3 + 4 : Int) = 3 * 3 := by
  decide

theorem updated_means_distinct : ¬ MeanRatio.eqv mean_hist_a_updated mean_hist_b_updated := by
  intro h
  unfold MeanRatio.eqv mean_hist_a_updated mean_hist_b_updated at h
  dsimp at h
  omega

/-- No update rule that reads only the old mean 3 and the inserted value 9 agrees with both
histories. -/
theorem report_insufficiency_scalar_mean
    (update_mean : Int → Int → MeanRatio)
    (hA : MeanRatio.eqv (update_mean 3 9) mean_hist_a_updated)
    (hB : MeanRatio.eqv (update_mean 3 9) mean_hist_b_updated) :
    False := by
  unfold MeanRatio.eqv mean_hist_a_updated at hA
  unfold MeanRatio.eqv mean_hist_b_updated at hB
  dsimp at hA hB
  have h_pos : ((update_mean 3 9).den : Int) > 0 := by
    have := (update_mean 3 9).den_pos
    omega
  omega

/-! ## The (SUM, COUNT) extension -/

structure SumCountState where
  sum : Int
  count : Nat

def listSum : List Int → Int
  | [] => 0
  | x :: xs => x + listSum xs

/-- The (SUM, COUNT) report of a history. -/
def report (xs : List Int) : SumCountState := ⟨listSum xs, xs.length⟩

theorem listSum_append (xs ys : List Int) : listSum (xs ++ ys) = listSum xs + listSum ys := by
  induction xs with
  | nil => simp [listSum]
  | cons x xs ih =>
      simp only [List.cons_append, listSum, ih]
      omega

def apply_insert (st : SumCountState) (v : Int) : SumCountState :=
  ⟨st.sum + v, st.count + 1⟩

inductive SumCountDelete where
  | deleted (state : SumCountState)
  | refusedEmpty

def apply_delete (st : SumCountState) (v : Int) : SumCountDelete :=
  if st.count = 0 then
    SumCountDelete.refusedEmpty
  else
    SumCountDelete.deleted ⟨st.sum - v, st.count - 1⟩

def apply_update (st : SumCountState) (v_old v_new : Int) : SumCountState :=
  ⟨st.sum + (v_new - v_old), st.count⟩

/-- The two histories that share mean 3 have different (SUM, COUNT) reports. -/
theorem extended_representation_separates_fibers :
    report [1, 5] ≠ report [2, 3, 4] := by
  intro h
  have := congrArg SumCountState.sum h
  simp [report, listSum] at this

/-- Insertion on the report agrees with the report of the extended history. -/
theorem extended_insert_sound (xs : List Int) (v : Int) :
    apply_insert (report xs) v = report (xs ++ [v]) := by
  simp only [apply_insert, report, listSum_append, listSum, List.length_append, List.length_cons,
    List.length_nil]
  congr 1
  omega

/-- Replacing one value of a history agrees with updating the report. -/
theorem extended_update_sound (xs ys : List Int) (v_old v_new : Int) :
    apply_update (report (xs ++ v_old :: ys)) v_old v_new = report (xs ++ v_new :: ys) := by
  simp only [apply_update, report, listSum_append, listSum, List.length_append, List.length_cons]
  congr 1
  omega

/-- Deleting one value of a nonempty history agrees with the report of the remaining history. -/
theorem extended_delete_sound (xs ys : List Int) (v : Int) :
    apply_delete (report (xs ++ v :: ys)) v = SumCountDelete.deleted (report (xs ++ ys)) := by
  simp only [apply_delete, report, listSum_append, listSum, List.length_append, List.length_cons]
  rw [if_neg (by omega)]
  congr 2
  · omega

theorem empty_sum_count_delete_is_refused (v : Int) :
    apply_delete (report []) v = SumCountDelete.refusedEmpty := rfl

/-! ## Return routes -/

inductive BQNFReturnRoute where
  | Preserve
  | RepairExact (alpha : V3 → Int)
  | RetainRemainder (circ : Int)
  | ExtendedRegime
  | UnresolvedResidual

def route_transition (hasDefect : Bool) (circ : Int) (hasExtension : Bool) : BQNFReturnRoute :=
  if !hasDefect then
    .Preserve
  else if circ = 0 then
    .UnresolvedResidual
  else if hasExtension then
    .ExtendedRegime
  else
    .RetainRemainder circ

/-- With the defect flag off the route is Preserve, whatever the circulation and extension. -/
theorem zero_defect_preserves (circ : Int) (hasExtension : Bool) :
    route_transition false circ hasExtension = BQNFReturnRoute.Preserve := rfl

/-- Zero circulation on a defect is routed to the unresolved residual, not to a repair. -/
theorem exact_zero_circulation_is_not_the_zero_potential (hasExtension : Bool) :
    route_transition true 0 hasExtension = BQNFReturnRoute.UnresolvedResidual := rfl

theorem obstruction_routes_to_extension (circ : Int) (h : circ ≠ 0) :
    route_transition true circ true = BQNFReturnRoute.ExtendedRegime := by
  unfold route_transition
  simp [h]

theorem unextended_obstruction_retains_remainder (circ : Int) (h : circ ≠ 0) :
    route_transition true circ false = BQNFReturnRoute.RetainRemainder circ := by
  unfold route_transition
  simp [h]

/-! ## A balanced defect -/

/-- Value 1 on a→b, -1 on b→c, 0 elsewhere. -/
def balanced_defect (e : Arrow V3) : Int :=
  match e.src, e.tgt with
  | .a, .b => 1
  | .b, .c => -1
  | _, _ => 0

/-- The three cycle weights of the balanced defect. -/
theorem balanced_defect_values :
    balanced_defect ⟨.a, .b⟩ = 1 ∧ balanced_defect ⟨.b, .c⟩ = -1 ∧
      balanced_defect ⟨.c, .a⟩ = 0 := by
  decide

theorem balanced_defect_has_zero_circulation : circulation balanced_defect = 0 := by
  decide

/-- The zero potential leaves the balanced defect at 1 on a→b, so zero circulation does not
mean the zero potential repairs it. -/
theorem zero_potential_does_not_cancel_balanced_defect :
    residual (fun _ => 0) balanced_defect ⟨.a, .b⟩ = 1 := by
  decide

def balanced_potential : V3 → Int
  | .a => 0
  | .b => 1
  | .c => 0

/-- The potential 0, 1, 0 on a, b, c repairs the balanced defect on the three cycle arrows. -/
theorem balanced_defect_is_exact :
    residual balanced_potential balanced_defect ⟨.a, .b⟩ = 0 ∧
      residual balanced_potential balanced_defect ⟨.b, .c⟩ = 0 ∧
      residual balanced_potential balanced_defect ⟨.c, .a⟩ = 0 := by
  decide

end SnfRetirement.ExternalBqnf
