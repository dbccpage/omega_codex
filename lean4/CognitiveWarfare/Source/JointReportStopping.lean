import Init.Data.List.Perm

namespace JointReportStopping

def reportPrefix {R : Type} (report : Nat → R) : Nat → List R
  | 0 => []
  | n + 1 => report n :: reportPrefix report n

private theorem prefix_length {R : Type} (report : Nat → R) (n : Nat) :
    (reportPrefix report n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [reportPrefix, ih]

private theorem prefix_mem {R : Type} (report : Nat → R) {n : Nat} {r : R}
    (member : r ∈ reportPrefix report n) : ∃ i < n, report i = r := by
  induction n with
  | zero => simp [reportPrefix] at member
  | succ n ih =>
    rcases List.mem_cons.mp member with same | earlier
    · exact ⟨n, Nat.lt_succ_self n, same.symm⟩
    · obtain ⟨i, bound, same⟩ := ih earlier
      exact ⟨i, Nat.lt_trans bound (Nat.lt_succ_self n), same⟩

private theorem prefix_nodup {R : Type} (report : Nat → R) (n : Nat)
    (fresh : ∀ i j, i < j → j < n → report i ≠ report j) :
    (reportPrefix report n).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ n ih =>
    apply List.nodup_cons.mpr
    refine ⟨?_, ih (fun i j lt bound => fresh i j lt (by omega))⟩
    intro already
    obtain ⟨i, earlier, same⟩ := prefix_mem report already
    exact fresh i n earlier (Nat.lt_succ_self n) same

-- A finite list splits a pointwise disjunction: either some member meets the
-- first alternative, or every member meets the second.
private theorem split_members {R : Type} (x : R) (rest : List R) :
    ∀ ys : List R, (∀ y ∈ ys, y = x ∨ y ∈ rest) → x ∈ ys ∨ ∀ y ∈ ys, y ∈ rest
  | [], _ => Or.inr (fun _ h => nomatch h)
  | y :: ys, h => by
    rcases h y (List.mem_cons_self) with same | inRest
    · exact Or.inl (same ▸ List.mem_cons_self)
    · rcases split_members x rest ys (fun z hz => h z (List.mem_cons_of_mem _ hz)) with
        found | all
      · exact Or.inl (List.mem_cons_of_mem _ found)
      · refine Or.inr (fun z hz => ?_)
        rcases List.mem_cons.mp hz with rfl | later
        · exact inRest
        · exact all z later

-- Pigeonhole on lists, stated without decidable equality.
private theorem list_pigeonhole {R : Type} :
    ∀ (xs carrier : List R), carrier.length < xs.length → (∀ x ∈ xs, x ∈ carrier) →
      ∃ a, [a, a].Sublist xs
  | [], _, long, _ => by simp at long
  | x :: xs, carrier, long, covered => by
    obtain ⟨l₁, l₂, split⟩ := List.append_of_mem (covered x List.mem_cons_self)
    have inside : ∀ y ∈ xs, y = x ∨ y ∈ l₁ ++ l₂ := by
      intro y hy
      have h := covered y (List.mem_cons_of_mem _ hy)
      rw [split] at h
      rcases List.mem_append.mp h with h | h
      · exact Or.inr (List.mem_append.mpr (Or.inl h))
      · rcases List.mem_cons.mp h with h | h
        · exact Or.inl h
        · exact Or.inr (List.mem_append.mpr (Or.inr h))
    rcases split_members x (l₁ ++ l₂) xs inside with again | all
    · exact ⟨x, List.Sublist.cons_cons x (List.singleton_sublist.mpr again)⟩
    · have shorter : (l₁ ++ l₂).length < xs.length := by
        have := congrArg List.length split
        simp only [List.length_append, List.length_cons] at this long
        simp only [List.length_append]
        omega
      obtain ⟨a, sub⟩ := list_pigeonhole xs (l₁ ++ l₂) shorter all
      exact ⟨a, List.Sublist.cons x sub⟩

private theorem prefix_pair {R : Type} (report : Nat → R) (a : R) :
    ∀ n, [a, a].Sublist (reportPrefix report n) →
      ∃ i j, i < j ∧ j < n ∧ report i = report j
  | 0, sub => by cases sub
  | n + 1, sub => by
    cases sub with
    | cons _ sub =>
      obtain ⟨i, j, lt, bound, same⟩ := prefix_pair report a n sub
      exact ⟨i, j, lt, by omega, same⟩
    | cons_cons _ sub =>
      obtain ⟨i, bound, same⟩ := prefix_mem report (List.singleton_sublist.mp sub)
      exact ⟨i, n, bound, Nat.lt_succ_self n, same⟩

theorem carrier_forces_repeat {R : Type} (carrier : List R) (report : Nat → R)
    (covered : ∀ i, report i ∈ carrier) :
    ∃ i j, i < j ∧ j ≤ carrier.length ∧ report i = report j := by
  have included : ∀ r ∈ reportPrefix report (carrier.length + 1), r ∈ carrier := by
    intro r member
    obtain ⟨i, _, rfl⟩ := prefix_mem report member
    exact covered i
  obtain ⟨a, sub⟩ := list_pigeonhole _ carrier
    (by rw [prefix_length]; exact Nat.lt_succ_self _) included
  obtain ⟨i, j, lt, bound, same⟩ := prefix_pair report a _ sub
  exact ⟨i, j, lt, by omega, same⟩

def jointCarrier {A B : Type} (left : List A) (right : List B) : List (A × B) :=
  left.flatMap (fun a => right.map (fun b => (a, b)))

theorem joint_carrier_length {A B : Type} (left : List A) (right : List B) :
    (jointCarrier left right).length = left.length * right.length := by
  induction left with
  | nil => simp [jointCarrier]
  | cons a rest ih =>
    simp [jointCarrier] at ih ⊢
    rw [ih, Nat.succ_mul, Nat.add_comm]

theorem joint_reports_repeat {A B : Type} (left : List A) (right : List B)
    (a : Nat → A) (b : Nat → B) (inLeft : ∀ i, a i ∈ left) (inRight : ∀ i, b i ∈ right) :
    ∃ i j, i < j ∧ j ≤ left.length * right.length ∧ (a i, b i) = (a j, b j) := by
  have found := carrier_forces_repeat (jointCarrier left right) (fun i => (a i, b i))
    (fun i => List.mem_flatMap.mpr ⟨a i, inLeft i, List.mem_map.mpr ⟨b i, inRight i, rfl⟩⟩)
  rwa [joint_carrier_length] at found

def Trigger {R : Type} (report : Nat → R) (refused : Nat → Prop) (tick : Nat) : Prop :=
  refused tick ∨ ∃ i < tick, report i = report tick

def FirstTrigger {R : Type} (report : Nat → R) (refused : Nat → Prop) (tick : Nat) : Prop :=
  Trigger report refused tick ∧ ∀ i < tick, ¬ Trigger report refused i

instance triggerDecidable {R : Type} [DecidableEq R] (report : Nat → R)
    (refused : Nat → Prop) [DecidablePred refused] (tick : Nat) :
    Decidable (Trigger report refused tick) := by
  unfold Trigger
  infer_instance

theorem earliest_trigger_bounded {R : Type} [DecidableEq R] (report : Nat → R)
    (refused : Nat → Prop) [DecidablePred refused]
    (ceiling : Nat) (found : Trigger report refused ceiling) :
    ∃ tick ≤ ceiling, FirstTrigger report refused tick := by
  induction ceiling using Nat.strongRecOn with
  | ind ceiling ih =>
    by_cases earlier : ∃ i < ceiling, Trigger report refused i
    · obtain ⟨i, before, event⟩ := earlier
      obtain ⟨tick, bound, first⟩ := ih i before event
      exact ⟨tick, by omega, first⟩
    · exact ⟨ceiling, Nat.le_refl _, found, fun i before event => earlier ⟨i, before, event⟩⟩

theorem joint_stopping_exists {A B : Type} [DecidableEq A] [DecidableEq B] (left : List A) (right : List B)
    (a : Nat → A) (b : Nat → B) (inLeft : ∀ i, a i ∈ left) (inRight : ∀ i, b i ∈ right)
    (refused : Nat → Prop) [DecidablePred refused] :
    ∃ stop ≤ left.length * right.length, FirstTrigger (fun i => (a i, b i)) refused stop := by
  obtain ⟨i, j, earlier, bound, same⟩ := joint_reports_repeat left right a b inLeft inRight
  obtain ⟨stop, within, first⟩ :=
    earliest_trigger_bounded (fun i => (a i, b i)) refused j (Or.inr ⟨i, earlier, same⟩)
  exact ⟨stop, Nat.le_trans within bound, first⟩

def StopOnObservedTrigger {R : Type} (report : Nat → R) (refused : Nat → Prop)
    (proposed : Nat) : Prop :=
  ∀ tick < proposed, ¬ Trigger report refused tick

theorem no_continuation_past_joint_bound {A B : Type} (left : List A) (right : List B)
    (a : Nat → A) (b : Nat → B) (inLeft : ∀ i, a i ∈ left) (inRight : ∀ i, b i ∈ right)
    (refused : Nat → Prop) (proposed : Nat)
    (rule : StopOnObservedTrigger (fun i => (a i, b i)) refused proposed) :
    proposed ≤ left.length * right.length := by
  obtain ⟨i, j, i_lt, bound, same⟩ := joint_reports_repeat left right a b inLeft inRight
  apply Nat.le_of_not_gt
  intro late
  exact rule j (by omega) (Or.inr ⟨i, i_lt, same⟩)

theorem joint_stopping_bound {A B : Type} (left : List A) (right : List B)
    (a : Nat → A) (b : Nat → B) (inLeft : ∀ i, a i ∈ left) (inRight : ∀ i, b i ∈ right)
    (refused : Nat → Prop) {stop : Nat}
    (rule : FirstTrigger (fun i => (a i, b i)) refused stop) :
    stop ≤ left.length * right.length :=
  no_continuation_past_joint_bound left right a b inLeft inRight refused stop rule.2

def mixedRadixReport (width height tick : Nat) : Nat × Nat :=
  (tick % width, (tick / width) % height)

theorem joint_stopping_bound_attained (width height : Nat)
    (positiveWidth : 0 < width) (positiveHeight : 0 < height) :
    FirstTrigger (mixedRadixReport width height) (fun _ => False) (width * height) := by
  have positive := Nat.mul_pos positiveWidth positiveHeight
  refine ⟨Or.inr ⟨0, positive, ?_⟩, ?_⟩
  · simp [mixedRadixReport, Nat.mul_comm width height, Nat.mul_div_cancel _ positiveWidth]
  · intro j before trigger
    rcases trigger with impossible | ⟨i, earlier, same⟩
    · exact impossible
    · have quotLt (tick : Nat) (bound : tick < width * height) : tick / width < height :=
        (Nat.div_lt_iff_lt_mul positiveWidth).mpr (by simpa [Nat.mul_comm] using bound)
      have remEq := congrArg Prod.fst same
      have quotEq := congrArg Prod.snd same
      simp [mixedRadixReport, Nat.mod_eq_of_lt (quotLt i (by omega)),
        Nat.mod_eq_of_lt (quotLt j before)] at quotEq
      change i % width = j % width at remEq
      have left := Nat.mod_add_div i width
      have right := Nat.mod_add_div j width
      rw [remEq, quotEq] at left
      omega

#print axioms carrier_forces_repeat
#print axioms joint_carrier_length
#print axioms joint_reports_repeat
#print axioms earliest_trigger_bounded
#print axioms joint_stopping_exists
#print axioms joint_stopping_bound
#print axioms no_continuation_past_joint_bound
#print axioms joint_stopping_bound_attained

end JointReportStopping
