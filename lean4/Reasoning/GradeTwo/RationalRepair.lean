import WitnessedDifference.DiscreteSchrodingerRefinement

namespace Reasoning.GradeTwo.RationalRepair

open Lean.Grind Std WitnessedDifference.FiniteHermitianization
open WitnessedDifference.ConstructiveRationalHost

private theorem rat_le_refl {a : Q} : a ≤ a := Std.le_refl a

private theorem neg_le_neg {a b : Q} (h : a ≤ b) : -b ≤ -a := by
  apply (OrderedAdd.add_le_left_iff (a + b)).mpr
  have ha : -b + (a + b) = a := by cring
  have hb : -a + (a + b) = b := by cring
  rwa [ha, hb]

private theorem sub_add_cancel_q (a b : Q) : (a - b) + b = a := by cring

def magnitude (x : Q) : Q := if 0 ≤ x then x else -x

@[simp] theorem magnitude_zero : magnitude 0 = 0 := by
  rw [magnitude, if_pos rat_le_refl]

theorem magnitude_nonneg (x : Q) : 0 ≤ magnitude x := by
  unfold magnitude
  split
  · assumption
  · rename_i h
    have hn := Std.le_of_lt (Std.not_le.mp h)
    simpa only [Q.neg_zero, Q.neg_neg] using neg_le_neg hn

theorem le_magnitude (x : Q) : x ≤ magnitude x := by
  unfold magnitude
  split
  · exact rat_le_refl
  · rename_i h
    have hn := Std.le_of_lt (Std.not_le.mp h)
    exact Std.le_trans hn (by simpa only [Q.neg_zero, Q.neg_neg] using neg_le_neg hn)

theorem neg_le_magnitude (x : Q) : -x ≤ magnitude x := by
  unfold magnitude
  split
  · rename_i h
    exact Std.le_trans (by simpa only [Q.neg_zero, Q.neg_neg] using neg_le_neg h) h
  · exact rat_le_refl

theorem add_le_add {a b c d : Q} (h₁ : a ≤ b) (h₂ : c ≤ d) : a + c ≤ b + d :=
  OrderedAdd.add_le_add h₁ h₂

private theorem mul_le_mul_of_nonneg_left {a b c : Q} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  apply (Q.le_iff_sub_nonneg _ _).mpr
  rw [← Q.mul_sub]
  exact Q.mul_nonneg hc ((Q.le_iff_sub_nonneg _ _).mp h)

private theorem mul_le_mul_of_nonneg_right {a b c : Q} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  rw [Q.mul_comm a c, Q.mul_comm b c]
  exact mul_le_mul_of_nonneg_left h hc

theorem magnitude_add (a b : Q) : magnitude (a + b) ≤ magnitude a + magnitude b := by
  unfold magnitude at ⊢
  split
  · exact add_le_add (le_magnitude a) (le_magnitude b)
  · rw [Q.neg_add]
    exact add_le_add (neg_le_magnitude a) (neg_le_magnitude b)

def sum {ι : Type} (xs : List ι) (f : ι → Q) : Q :=
  (xs.map f).foldr (· + ·) 0

@[simp] theorem sum_nil {ι : Type} (f : ι → Q) : sum [] f = 0 := rfl

@[simp] theorem sum_cons {ι : Type} (x : ι) (xs : List ι) (f : ι → Q) :
    sum (x :: xs) f = f x + sum xs f := rfl

theorem sum_add {ι : Type} (xs : List ι) (f g : ι → Q) :
    sum xs (fun i => f i + g i) = sum xs f + sum xs g := by
  induction xs with
  | nil => simp only [sum_nil, Q.zero_add]
  | cons x xs ih => simp only [sum_cons, ih]; cring

theorem sum_congr {ι : Type} (xs : List ι) (f g : ι → Q)
    (h : ∀ i ∈ xs, f i = g i) : sum xs f = sum xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [sum_cons, h x (by simp), ih (fun i hi => h i (by simp [hi]))]

theorem sum_le_sum {ι : Type} (xs : List ι) (f g : ι → Q)
    (h : ∀ i ∈ xs, f i ≤ g i) : sum xs f ≤ sum xs g := by
  induction xs with
  | nil => exact rat_le_refl
  | cons x xs ih =>
    exact add_le_add (h x (by simp)) (ih (fun i hi => h i (by simp [hi])))

theorem sum_mul_left {ι : Type} (xs : List ι) (a : Q) (f : ι → Q) :
    sum xs (fun i => a * f i) = a * sum xs f := by
  induction xs with
  | nil => simp only [sum_nil, Q.mul_zero]
  | cons x xs ih => simp only [sum_cons, ih, Q.mul_add]

def applyMatrix (A : Nat → Nat → Q) (cols : Nat) (a : Nat → Q) (i : Nat) : Q :=
  sum (List.range cols) fun j => A i j * a j

theorem apply_add (A : Nat → Nat → Q) (cols : Nat) (a b : Nat → Q) (i : Nat) :
    applyMatrix A cols (fun j => a j + b j) i = applyMatrix A cols a i + applyMatrix A cols b i := by
  unfold applyMatrix
  rw [← sum_add]
  exact sum_congr _ _ _ (fun j _ => Q.mul_add (A i j) (a j) (b j))

def repairCost (rows cols : Nat) (A : Nat → Nat → Q) (weights x a : Nat → Q) : Q :=
  sum (List.range rows) fun i => weights i * magnitude (x i - applyMatrix A cols a i)

theorem image_shift_costs (rows cols : Nat) (A : Nat → Nat → Q) (weights x b : Nat → Q)
    (cost : Q) :
    (∃ a, repairCost rows cols A weights (fun i => x i + applyMatrix A cols b i) a = cost) ↔
    ∃ a, repairCost rows cols A weights x a = cost := by
  have translate (a : Nat → Q) :
      repairCost rows cols A weights (fun i => x i + applyMatrix A cols b i)
          (fun j => a j + b j) = repairCost rows cols A weights x a := by
    apply sum_congr
    intro i _
    simp only [apply_add]
    have residual : x i + applyMatrix A cols b i -
        (applyMatrix A cols a i + applyMatrix A cols b i) = x i - applyMatrix A cols a i := by cring
    rw [residual]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨fun j => a j - b j, ?_⟩
    rw [← translate]
    simpa only [sub_add_cancel_q] using ha
  · rintro ⟨a, ha⟩
    exact ⟨fun j => a j + b j, (translate a).trans ha⟩

abbrev Vector3 := Q × Q × Q

def linePotential (a : Q) : Vector3 := (a, -a, 0)

def planePotential (a : Q × Q) : Vector3 := (a.1, a.2, 0)

def lineReadout (x : Vector3) : Q × Q := (x.1 + x.2.1, x.2.2)

def planeReadout (x : Vector3) : Q := x.2.2

theorem line_quotient_coordinates (x y : Vector3) : lineReadout x = lineReadout y ↔
    ∃ a, x = (y.1 + (linePotential a).1, y.2.1 + (linePotential a).2.1, y.2.2) := by
  constructor
  · intro h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    change x.1 + x.2.1 = y.1 + y.2.1 at h₁
    refine ⟨x.1 - y.1, Prod.ext (by change x.1 = y.1 + (x.1 - y.1); cring) (Prod.ext ?_ h₂)⟩
    change x.2.1 = y.2.1 + -(x.1 - y.1)
    calc
      x.2.1 = (x.1 + x.2.1) - x.1 := by cring
      _ = (y.1 + y.2.1) - x.1 := by rw [h₁]
      _ = y.2.1 + -(x.1 - y.1) := by cring
  · rintro ⟨a, rfl⟩
    apply Prod.ext
    · simp only [lineReadout, linePotential]; cring
    · rfl

theorem plane_quotient_coordinates (x y : Vector3) : planeReadout x = planeReadout y ↔
    ∃ a, x = (y.1 + (planePotential a).1, y.2.1 + (planePotential a).2.1, y.2.2) := by
  constructor
  · intro h
    refine ⟨(x.1 - y.1, x.2.1 - y.2.1), Prod.ext ?_ (Prod.ext ?_ h)⟩
    · change x.1 = y.1 + (x.1 - y.1); cring
    · change x.2.1 = y.2.1 + (x.2.1 - y.2.1); cring
  · rintro ⟨_, rfl⟩
    rfl

theorem line_readout_section (a b : Q) : lineReadout (a, 0, b) = (a, b) := by
  simp only [lineReadout, Q.add_zero]

theorem plane_readout_section (b : Q) : planeReadout (0, 0, b) = b := rfl

def weightedDefectCost (u v : Q) : Q := magnitude u + 2 * magnitude v + 6

theorem packet_cost_lower (u v : Q) : 6 ≤ weightedDefectCost u v := by
  have h := Q.add_nonneg (magnitude_nonneg u)
    (Q.mul_nonneg (by decide : (0 : Q) ≤ 2) (magnitude_nonneg v))
  simpa only [Q.zero_add, weightedDefectCost] using (OrderedAdd.add_le_left_iff (6 : Q)).mp h

theorem packet_minima (shift : Q) :
    (∀ a : Q, 6 ≤ weightedDefectCost (shift - a) (-shift + a)) ∧
    weightedDefectCost (shift - shift) (-shift + shift) = 6 ∧
    (∀ a b : Q, 6 ≤ weightedDefectCost (shift - a) (-shift - b)) ∧
    weightedDefectCost (shift - shift) (-shift - -shift) = 6 := by
  constructor
  · intro a; exact packet_cost_lower _ _
  constructor
  · have h₁ : shift - shift = 0 := by cring
    have h₂ : -shift + shift = 0 := by cring
    simp only [h₁, h₂, weightedDefectCost, magnitude_zero, Q.mul_zero, Q.zero_add]
  constructor
  · intro a b; exact packet_cost_lower _ _
  · have h₁ : shift - shift = 0 := by cring
    have h₂ : -shift - -shift = 0 := by cring
    simp only [h₁, h₂, weightedDefectCost, magnitude_zero, Q.mul_zero, Q.zero_add]

@[simp] theorem sum_zero {ι : Type} (xs : List ι) : sum xs (fun _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [sum_cons, ih, Q.zero_add]

theorem sum_swap {ι κ : Type} (xs : List ι) (ys : List κ) (f : ι → κ → Q) :
    sum xs (fun i => sum ys (f i)) = sum ys (fun j => sum xs (fun i => f i j)) := by
  induction xs with
  | nil => simp only [sum_nil, sum_zero]
  | cons x xs ih => simp only [sum_cons, ih, sum_add]

theorem sum_sub {ι : Type} (xs : List ι) (f g : ι → Q) :
    sum xs (fun i => f i - g i) = sum xs f - sum xs g := by
  induction xs with
  | nil => simp only [sum_nil]; cring
  | cons x xs ih => simp only [sum_cons, ih]; cring

theorem magnitude_sum {ι : Type} (xs : List ι) (f : ι → Q) :
    magnitude (sum xs f) ≤ sum xs (fun i => magnitude (f i)) := by
  induction xs with
  | nil => simp only [sum_nil, magnitude_zero]; exact rat_le_refl
  | cons x xs ih =>
    simp only [sum_cons]
    exact Std.le_trans (magnitude_add _ _) (add_le_add rat_le_refl ih)

def sumRange (f : Nat → Q) (n : Nat) : Q := sum (List.range n) f

theorem sum_append {ι : Type} (xs ys : List ι) (f : ι → Q) :
    sum (xs ++ ys) f = sum xs f + sum ys f := by
  induction xs with
  | nil => simp only [List.nil_append, sum_nil, Q.zero_add]
  | cons x xs ih => simp only [List.cons_append, sum_cons, ih, Q.add_assoc]

theorem prefix_step (f : Nat → Q) (n : Nat) : sumRange f (n + 1) = sumRange f n + f n := by
  simp only [sumRange, List.range_succ, sum_append, sum_cons, sum_nil, Q.add_zero]

theorem prefix_indicator (j n : Nat) (a : Q) (h : j < n) :
    sumRange (fun e => if e = j then a else 0) n = a := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [prefix_step]
    by_cases hn : j < n
    · rw [ih hn, if_neg (by omega : n ≠ j), Q.add_zero]
    · have eq : n = j := by omega
      have hz : sumRange (fun e => if e = j then a else 0) n = 0 := by
        unfold sumRange
        rw [sum_congr _ _ (fun _ => 0) (fun e he => by
          have ht := List.mem_range.mp he
          simp only [if_neg (by omega : e ≠ j)])]
        exact sum_zero _
      rw [hz, if_pos eq, Q.zero_add]

theorem prefix_telescope (p : Nat → Q) (n : Nat) :
    sumRange (fun e => p (e + 1) - p e) n = p n - p 0 := by
  induction n with
  | zero => change 0 = p 0 - p 0; cring
  | succ n ih => rw [prefix_step, ih]; cring

def cyclicCoboundary (n : Nat) (p : Nat → Q) (e : Nat) : Q :=
  p ((e + 1) % n) - p (e % n)

theorem circulation_unchanged (n : Nat) (c p : Nat → Q) :
    sumRange (fun e => c e - cyclicCoboundary n p e) n = sumRange c n := by
  by_cases hn : n = 0
  · subst n; rfl
  · unfold sumRange at ⊢
    rw [sum_sub]
    have telescope := prefix_telescope (fun e => p (e % n)) n
    change sum (List.range n) (cyclicCoboundary n p) = p (n % n) - p (0 % n) at telescope
    rw [telescope, Nat.mod_self, Nat.zero_mod]
    cring

def cycleCost (n : Nat) (w c p : Nat → Q) : Q :=
  sumRange (fun e => w e * magnitude (c e - cyclicCoboundary n p e)) n

theorem scalar_cycle_lower (n : Nat) (w c p : Nat → Q) (least : Q)
    (hn : 0 ≤ least) (hw : ∀ e < n, least ≤ w e) :
    least * magnitude (sumRange c n) ≤ cycleCost n w c p := by
  let r := fun e => c e - cyclicCoboundary n p e
  rw [← circulation_unchanged n c p]
  apply Std.le_trans (mul_le_mul_of_nonneg_left (magnitude_sum (List.range n) r) hn)
  rw [← sum_mul_left]
  exact sum_le_sum _ _ _ (fun e he =>
    mul_le_mul_of_nonneg_right (hw e (List.mem_range.mp he)) (magnitude_nonneg (r e)))

def concentratedPotential (n j : Nat) (c : Nat → Q) : Nat → Q :=
  sumRange (fun e => c e - if e = j then sumRange c n else 0)

theorem concentrated_residual (n j : Nat) (c : Nat → Q) (hj : j < n)
    (e : Nat) (he : e < n) :
    c e - cyclicCoboundary n (concentratedPotential n j c) e =
      if e = j then sumRange c n else 0 := by
  have hEnd : concentratedPotential n j c n = 0 := by
    unfold concentratedPotential sumRange
    rw [sum_sub, show sum (List.range n) (fun e => if e = j then sum (List.range n) c else 0) =
      sum (List.range n) c from prefix_indicator j n (sumRange c n) hj]
    cring
  have hNext : concentratedPotential n j c ((e + 1) % n) = concentratedPotential n j c (e + 1) := by
    by_cases hlt : e + 1 < n
    · rw [Nat.mod_eq_of_lt hlt]
    · have heq : e + 1 = n := by omega
      rw [heq, Nat.mod_self, hEnd]
      rfl
  rw [cyclicCoboundary, hNext, Nat.mod_eq_of_lt he]
  unfold concentratedPotential
  rw [prefix_step]
  cring

theorem scalar_cycle_attains (n j : Nat) (w c : Nat → Q) (hj : j < n) :
    cycleCost n w c (concentratedPotential n j c) = w j * magnitude (sumRange c n) := by
  unfold cycleCost sumRange
  rw [sum_congr _ _ (fun e => if e = j then w j * magnitude (sumRange c n) else 0)]
  · exact prefix_indicator j n _ hj
  · intro e he
    rw [concentrated_residual n j c hj e (List.mem_range.mp he)]
    by_cases h : e = j
    · subst e; simp only [if_true, sumRange]
    · simp only [if_neg h, magnitude_zero, Q.mul_zero]

def vectorCycleCost (n dimensions : Nat) (w : Nat → Q) (c p : Nat → Nat → Q) : Q :=
  sumRange (fun e => w e * sumRange (fun i => magnitude (c i e - cyclicCoboundary n (p i) e)) dimensions) n

theorem vector_cost_by_coordinate (n dimensions : Nat) (w : Nat → Q)
    (c p : Nat → Nat → Q) :
    vectorCycleCost n dimensions w c p = sumRange (fun i => cycleCost n w (c i) (p i)) dimensions := by
  unfold vectorCycleCost cycleCost sumRange
  rw [← sum_swap (List.range n) (List.range dimensions)]
  exact sum_congr _ _ _ (fun e _ => (sum_mul_left _ _ _).symm)

theorem vector_cycle_minimum (n dimensions j : Nat) (w : Nat → Q) (c : Nat → Nat → Q)
    (hj : j < n) (hn : 0 ≤ w j) (hw : ∀ e < n, w j ≤ w e) :
    let optimum := w j * sumRange (fun i => magnitude (sumRange (c i) n)) dimensions
    (∀ p, optimum ≤ vectorCycleCost n dimensions w c p) ∧
    vectorCycleCost n dimensions w c (fun i => concentratedPotential n j (c i)) = optimum := by
  dsimp only
  constructor
  · intro p
    rw [vector_cost_by_coordinate]; unfold sumRange; rw [← sum_mul_left]
    exact sum_le_sum _ _ _ (fun i _ => scalar_cycle_lower n w (c i) (p i) (w j) hn hw)
  · rw [vector_cost_by_coordinate]; unfold sumRange; rw [← sum_mul_left]
    exact sum_congr _ _ _ (fun i _ => scalar_cycle_attains n j w (c i) hj)

theorem magnitude_of_nonpos {a : Q} (h : a ≤ 0) : magnitude a = -a := by
  unfold magnitude
  split
  · rename_i h'
    have he := Std.le_antisymm h h'
    simp only [he, Q.neg_zero]
  · rfl

theorem magnitude_mul (a b : Q) : magnitude (a * b) = magnitude a * magnitude b := by
  by_cases ha : 0 ≤ a
  · by_cases hb : 0 ≤ b
    · simp only [magnitude, if_pos ha, if_pos hb, if_pos (Q.mul_nonneg ha hb)]
    · have hn := Std.le_of_lt (Std.not_le.mp hb)
      have h' : 0 ≤ -(a * b) := by
        rw [← Q.mul_neg]
        exact Q.mul_nonneg ha (by simpa only [Q.neg_zero, Q.neg_neg] using neg_le_neg hn)
      have hp : a * b ≤ 0 := by simpa only [Q.neg_zero, Q.neg_neg] using neg_le_neg h'
      rw [magnitude_of_nonpos hp, magnitude_of_nonpos hn, magnitude, if_pos ha, Q.mul_neg]
  · have hn := Std.le_of_lt (Std.not_le.mp ha)
    by_cases hb : 0 ≤ b
    · have h' : 0 ≤ -(a * b) := by
        rw [← Q.neg_mul]
        exact Q.mul_nonneg (by simpa only [Q.neg_zero, Q.neg_neg] using neg_le_neg hn) hb
      have hp : a * b ≤ 0 := by simpa only [Q.neg_zero, Q.neg_neg] using neg_le_neg h'
      rw [magnitude_of_nonpos hp, magnitude_of_nonpos hn, magnitude, if_pos hb, Q.neg_mul]
    · have hm := Std.le_of_lt (Std.not_le.mp hb)
      have he : -a * -b = a * b := by cring
      have hp : 0 ≤ a * b := by
        rw [← he]
        exact Q.mul_nonneg (by simpa only [Q.neg_zero, Q.neg_neg] using neg_le_neg hn) (by simpa only [Q.neg_zero, Q.neg_neg] using neg_le_neg hm)
      rw [magnitude_of_nonpos hn, magnitude_of_nonpos hm, magnitude, if_pos hp, he]

def weightedL1 (n : Nat) (w x : Nat → Q) : Q :=
  sumRange (fun i => w i * magnitude (x i)) n

def columnMass (m : Nat) (A : Nat → Nat → Q) (outW : Nat → Q) (j : Nat) : Q :=
  sumRange (fun i => outW i * magnitude (A i j)) m

theorem weighted_matrix_column_bound (m n : Nat) (A : Nat → Nat → Q) (outW inW : Nat → Q)
    (bound : Q) (hout : ∀ i < m, 0 ≤ outW i)
    (hcol : ∀ j < n, columnMass m A outW j ≤ bound * inW j) (x : Nat → Q) :
    weightedL1 m outW (applyMatrix A n x) ≤ bound * weightedL1 n inW x := by
  have expand :
      sum (List.range m) (fun i => sum (List.range n) fun j => outW i * magnitude (A i j * x j)) =
        sum (List.range n) (fun j => columnMass m A outW j * magnitude (x j)) := by
    rw [sum_swap]
    apply sum_congr
    intro j _
    unfold columnMass sumRange
    rw [Q.mul_comm, ← sum_mul_left]
    apply sum_congr
    intro i _
    rw [magnitude_mul]
    cring
  calc
    weightedL1 m outW (applyMatrix A n x)
        ≤ sum (List.range m) (fun i => sum (List.range n) fun j => outW i * magnitude (A i j * x j)) := by
      apply sum_le_sum
      intro i hi
      rw [sum_mul_left]
      exact mul_le_mul_of_nonneg_left (magnitude_sum _ _) (hout i (List.mem_range.mp hi))
    _ = sum (List.range n) (fun j => columnMass m A outW j * magnitude (x j)) := expand
    _ ≤ sum (List.range n) (fun j => (bound * inW j) * magnitude (x j)) :=
      sum_le_sum _ _ _ (fun j hj => mul_le_mul_of_nonneg_right
        (hcol j (List.mem_range.mp hj)) (magnitude_nonneg _))
    _ = bound * weightedL1 n inW x := by
      unfold weightedL1 sumRange
      rw [← sum_mul_left]
      exact sum_congr _ _ _ (fun j _ => Q.mul_assoc _ _ _)

def basis (j k : Nat) : Q := if k = j then 1 else 0

theorem apply_basis (m : Nat) (A : Nat → Nat → Q) (i j : Nat) (hj : j < m) :
    applyMatrix A m (basis j) i = A i j := by
  unfold applyMatrix
  rw [sum_congr _ _ (fun k => if k = j then A i j else 0)]
  · exact prefix_indicator j m _ hj
  · intro k _
    by_cases h : k = j
    · subst k; simp [basis, Q.mul_one]
    · simp [basis, h, Q.mul_zero]

theorem basis_mass (n : Nat) (w : Nat → Q) (j : Nat) (hj : j < n) :
    weightedL1 n w (basis j) = w j := by
  unfold weightedL1 sumRange
  rw [sum_congr _ _ (fun k => if k = j then w j else 0)]
  · exact prefix_indicator j n _ hj
  · intro k _
    by_cases h : k = j
    · subst k
      have h₁ : magnitude 1 = 1 := by rw [magnitude, if_pos (by decide : (0 : Q) ≤ 1)]
      simp [basis, h₁, Q.mul_one]
    · simp [basis, h, magnitude_zero, Q.mul_zero]

theorem weighted_operator_norm (m n : Nat) (A : Nat → Nat → Q) (outW inW : Nat → Q)
    (bound : Q) (hout : ∀ i < m, 0 ≤ outW i) :
    (∀ x, weightedL1 m outW (applyMatrix A n x) ≤ bound * weightedL1 n inW x) ↔
      ∀ j < n, columnMass m A outW j ≤ bound * inW j := by
  constructor
  · intro h j hj
    have hcol := h (basis j)
    rw [basis_mass n inW j hj] at hcol
    simpa only [weightedL1, columnMass, apply_basis n A _ j hj] using hcol
  · intro h x
    exact weighted_matrix_column_bound m n A outW inW bound hout h x

private def triangleWeights (e : Nat) : Q := if e = 1 then 3 else 2

private def triangleClaims (i e : Nat) : Q := if i = e then 1 else 0

theorem vector_triangle_minimum :
    (∀ p, 4 ≤ vectorCycleCost 3 2 triangleWeights triangleClaims p) ∧
    vectorCycleCost 3 2 triangleWeights triangleClaims
      (fun i => concentratedPotential 3 0 (triangleClaims i)) = 4 := by
  have h : ∀ e < 3, triangleWeights 0 ≤ triangleWeights e := by
    intro e _
    by_cases he : e = 1
    · subst e; decide
    · unfold triangleWeights
      rw [if_neg he]
      decide
  have hmin := vector_cycle_minimum 3 2 0 triangleWeights triangleClaims (by decide) (by decide) h
  dsimp only at hmin
  have he : triangleWeights 0 * sumRange (fun i => magnitude (sumRange (triangleClaims i) 3)) 2 = 4 := by
    decide +kernel
  rwa [he] at hmin

private def incidence (i j : Nat) : Q :=
  if i = j then 1 else if j = i + 1 then -1 else 0

theorem two_by_three_operator_norm :
    (∀ x, weightedL1 2 (fun _ => 1) (applyMatrix incidence 3 x) ≤ 2 * weightedL1 3 (fun _ => 1) x) ∧
    weightedL1 2 (fun _ => 1) (applyMatrix incidence 3 (basis 1)) = 2 ∧
    weightedL1 3 (fun _ => 1) (basis 1) = 1 := by
  refine ⟨(weighted_operator_norm 2 3 incidence _ _ 2 (fun _ _ => by decide)).mpr ?_, ?_, ?_⟩
  · intro j hj
    have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hj' with h | h | h <;> subst j <;> decide +kernel
  · decide +kernel
  · exact basis_mass 3 _ 1 (by decide)

end Reasoning.GradeTwo.RationalRepair
