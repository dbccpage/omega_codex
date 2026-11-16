/-!
`LGGR-P003-C4`, `LGGR-P003-C5`, and `LGGR-P003-C6` on `Int`.

The source rows are rational. These theorems prove the same cancellation,
existence, and triangle bound after clearing one positive common denominator.
They do not by themselves close a statement whose type is `Rat`.
-/

namespace WitnessedDifference.LggrRecovery.Batch01.Holonomy

def absInt (a : Int) : Int :=
  if a ≥ 0 then a else -a

def sumInt : List Int → Int
  | [] => 0
  | a :: as => a + sumInt as

def coboundary (f : Nat → Int) : List Nat → List Int
  | [] => []
  | [_] => []
  | a :: b :: rest => (f b - f a) :: coboundary f (b :: rest)

theorem sumInt_replicate_zero (n : Nat) : sumInt (List.replicate n 0) = 0 := by
  induction n with
  | zero => simp [sumInt]
  | succ n ih => simp [List.replicate_succ, sumInt, ih]

theorem sum_coboundary (f : Nat → Int) (a : Nat) (rest : List Nat) :
    sumInt (coboundary f (a :: rest)) =
      match rest.getLast? with
      | none => 0
      | some z => f z - f a := by
  induction rest generalizing a with
  | nil => simp [coboundary, sumInt]
  | cons b bs ih =>
    rw [show coboundary f (a :: b :: bs) = (f b - f a) :: coboundary f (b :: bs) from rfl]
    rw [sumInt, ih]
    cases bs with
    | nil =>
      simp [List.getLast?_singleton]
    | cons c cs =>
      rw [List.getLast?_cons_cons]
      have hsome : (c :: cs).getLast? = some ((c :: cs).getLast (by simp)) :=
        List.getLast?_eq_some_getLast (by simp)
      simp [hsome]
      omega

/-- `LGGR-P003-C4`, integer form of a rational coboundary on a closed walk. -/
theorem closed_walk_coboundary_zero (f : Nat → Int) (a : Nat) (mid : List Nat) :
    sumInt (coboundary f (a :: (mid ++ [a]))) = 0 := by
  have h := sum_coboundary f a (mid ++ [a])
  have hlast : (mid ++ [a]).getLast? = some a := List.getLast?_concat
  simp [h, hlast]

theorem absInt_of_nonneg {a : Int} (h : 0 ≤ a) : absInt a = a := by
  unfold absInt
  split
  · rfl
  · omega

theorem zip_zero_pad (xs : List Int) (hnn : ∀ u, u ∈ xs → 0 ≤ u) :
    ∀ p, p ∈ List.zip (List.replicate xs.length 0) xs → absInt p.1 ≤ p.2 := by
  induction xs with
  | nil =>
    intro p hp
    simp at hp
  | cons b bs ih =>
    intro p hp
    simp [List.zip_cons_cons, List.replicate_succ] at hp
    cases hp with
    | inl heq =>
      rw [heq]
      rw [absInt_of_nonneg (by decide : (0 : Int) ≥ 0)]
      exact hnn b List.mem_cons_self
    | inr htail =>
      exact ih (fun u hu => hnn u (List.mem_cons_of_mem _ hu)) p htail

/-- `LGGR-P003-C5`: one positive tolerance and zeros elsewhere, on `Int`. -/
theorem positive_tolerances_admit_nonzero_field (t : List Int)
    (hlen : 3 ≤ t.length) (hpos : ∀ u, u ∈ t → 0 < u) :
    ∃ w : List Int, w.length = t.length ∧
      (∀ p, p ∈ List.zip w t → absInt p.1 ≤ p.2) ∧
      sumInt w ≠ 0 := by
  cases t with
  | nil => simp at hlen
  | cons a as =>
    have ha : 0 < a := hpos a List.mem_cons_self
    let w := a :: List.replicate as.length 0
    refine ⟨w, ?_, ?_, ?_⟩
    · simp [w]
    · intro p hp
      simp [w, List.zip_cons_cons] at hp
      cases hp with
      | inl heq =>
        have hfst : p.1 = a := by rw [heq]
        have hsnd : p.2 = a := by rw [heq]
        have hnn : 0 ≤ p.1 := by rw [hfst]; exact Int.le_of_lt ha
        rw [absInt_of_nonneg hnn, hfst, hsnd]
        exact Int.le_refl a
      | inr htail =>
        exact zip_zero_pad as
          (fun u hu => Int.le_of_lt (hpos u (List.mem_cons_of_mem _ hu))) p htail
    · have hsum : sumInt w = a := by
        simp [w, sumInt, sumInt_replicate_zero]
      rw [hsum]
      intro hz
      omega

theorem absInt_nonneg (a : Int) : 0 ≤ absInt a := by
  unfold absInt
  split <;> omega

theorem abs_add (a b : Int) : absInt (a + b) ≤ absInt a + absInt b := by
  unfold absInt
  split <;> split <;> split <;> omega

theorem abs_sum_le (xs : List Int) : absInt (sumInt xs) ≤ sumInt (xs.map absInt) := by
  induction xs with
  | nil =>
    simp [sumInt, absInt]
  | cons a as ih =>
    simp [sumInt]
    exact Int.le_trans (abs_add a (sumInt as)) (by omega)

/-- `LGGR-P003-C6`, the inequality, on `Int`. -/
theorem tolerance_sum_bound (w t : List Int) (hlen : w.length = t.length)
    (hb : ∀ p, p ∈ List.zip w t → absInt p.1 ≤ p.2) :
    absInt (sumInt w) ≤ sumInt t := by
  have hmap : sumInt (w.map absInt) ≤ sumInt t := by
    induction w generalizing t with
    | nil =>
      cases t with
      | nil =>
        simp only [sumInt, List.map_nil]
        omega
      | cons _ _ =>
        simp only [List.length_nil, List.length_cons] at hlen
        omega
    | cons a as ih =>
      cases t with
      | nil =>
        simp only [List.length_cons, List.length_nil] at hlen
        omega
      | cons b bs =>
        have hlen' : as.length = bs.length := by
          simp only [List.length_cons] at hlen
          omega
        have ha : absInt a ≤ b := hb (a, b) <| by
          rw [List.zip_cons_cons]
          exact List.mem_cons_self
        have hrest : ∀ p, p ∈ List.zip as bs → absInt p.1 ≤ p.2 := by
          intro p hp
          exact hb p (List.mem_cons_of_mem _ hp)
        have ih' := ih bs hlen' hrest
        simp only [sumInt, List.map_cons]
        omega
  exact Int.le_trans (abs_sum_le w) hmap

theorem sumInt_nonneg (xs : List Int) (h : ∀ u, u ∈ xs → 0 ≤ u) : 0 ≤ sumInt xs := by
  induction xs with
  | nil => simp [sumInt]
  | cons a as ih =>
    have ha : 0 ≤ a := h a List.mem_cons_self
    have ih' := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
    simp [sumInt]
    omega

/-- `LGGR-P003-C6`, sharpness on nonnegative tolerances, including zeros. -/
theorem tolerance_bound_sharp (t : List Int) (ht : ∀ u, u ∈ t → 0 ≤ u) :
    absInt (sumInt t) = sumInt t := by
  have hnn := sumInt_nonneg t ht
  rw [absInt_of_nonneg hnn]

end WitnessedDifference.LggrRecovery.Batch01.Holonomy
