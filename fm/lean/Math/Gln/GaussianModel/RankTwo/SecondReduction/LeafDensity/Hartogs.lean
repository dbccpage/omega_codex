import Gln.GaussianModel.RankTwo.SecondReduction.LeafDensity.MaximumPrinciple

noncomputable section
namespace RankTwoForms.Integers.Dense
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Finset

variable {K : Lin} [Tensor K] [ValuedField K] {α β : Type}

variable (K α β) in
structure Quadric where
  X : Line K α
  Y : Line K β
  A : α → β → K.Sub Unit
  Θ : ℝ
  disjoint : Disjoint X.sites Y.sites
  off_X (x y) : On X.sitesᶜ (A x y)
  off_Y (x y) : On Y.sitesᶜ (A x y)

namespace Quadric
variable (Q : Quadric K α β) (n v : ℕ) (C C' C₀ : Finset α) (R R' R₀ : Finset β) (x : α) (y : β)

@[reducible] def swap : Quadric K β α := ⟨Q.Y, Q.X, fun y x => Q.A x y, Q.Θ, Q.disjoint.symm, fun y x => Q.off_Y x y, fun y x => Q.off_X x y⟩

def Z : K.Mod Unit := modulo Q.Θ (Q.X.E x ⊔ (Q.Y.E y ⊔ Q.A x y))
def V : K.Mod Unit := C.inf fun x => R.inf (Q.Z x)
def F : K.Mod Unit := lat (Q.X.P n ⊓ Q.Y.P v)
def unit : ℝ := Q.X.ε * Q.Y.ε

abbrev row : ℝ := Q.X.extra Q.Θ (Q.A · y) n C C'
abbrev column : ℝ := Q.Y.extra Q.Θ (Q.A x) v R R'

@[simp] theorem Z_swap : Q.swap.Z y x = Q.Z x y := by simp only [Z, sup_left_comm]
@[simp] theorem V_swap : Q.swap.V R C = Q.V C R := by rw [V, Finset.inf_comm]; simp only [Z_swap, V]
@[simp] theorem F_swap : Q.swap.F v n = Q.F n v := by simp only [F, _root_.inf_comm]
@[simp] theorem unit_swap : Q.swap.unit = Q.unit := mul_comm ..
theorem unit_pos : 0 < Q.unit := mul_pos Q.X.pos Q.Y.pos
theorem F_le : Q.F n v ≤ ball 0 := lat_le_ball _
theorem le_Z : ball Q.Θ ≤ Q.Z x y := le_sup_left
theorem le_V : ball Q.Θ ≤ Q.V C R := by simp [V, le_Z]

variable {n v}

theorem len_row (l : 1 ≤ v) : len (Q.F n v) (Q.V C {y}) = Q.unit * Q.X.size Q.Θ (Q.A · y) n C := by
  have := Q.disjoint; have := Q.off_Y; have := Q.X.on_E; have := Q.X.on_P n
  have o (x) : Lies Q.Y.sitesᶜ (modulo Q.Θ (Q.X.E x ⊔ Q.A x y)) := by unfold modulo; sites
  have e : Q.V C {y} = Q.X.van Q.Θ (Q.A · y) C ⊔ sub (Q.Y.E y) := by
    rw [Line.van, ← Q.Y.inf_sup_E y C o fun _ => ball_within le_sup_left _]
    exact inf_congr rfl fun x _ => by simp only [inf_singleton, Z, modulo, Hom.map_sup]; ac_rfl
  have f : Q.F n v = sub (Q.Y.P v) ⊓ lat (Q.X.P n) := by rw [F, ← lat_inf_sub, _root_.inf_comm]
  rw [e, f, Q.Y.len_jets y l (by sites) (by unfold Line.van; sites) (by within) (ball_within (Q.X.ball_le_van ..) _), unit, Line.size]
  field_simp [Q.X.pos.ne']

theorem len_row_extra (l : 1 ≤ v) : len (Q.F n v ⊓ Q.V C {y}) (Q.V C' {y}) = Q.unit * Q.row n C C' y := by
  classical
  have := Q.len_row (n := n) (C ∪ C') y l
  rw [V, inf_union, ← V, ← V, len_inf_eq _ _ _ (by within [Q.F_le, Q.le_V]), Q.len_row C y l, Line.size_union] at this
  linarith

theorem inf_le_row {Γ} (l : 1 ≤ v) (h : Γ ≤ Q.F n v) : len (Γ ⊓ Q.V C {y}) (Q.V C' {y}) ≤ Q.unit * Q.row n C C' y :=
  (len_mono_left (inf_le_inf_right _ h) _ (by within [Q.F_le, Q.le_V])).trans (Q.len_row_extra C C' y l).le

theorem le_row {Γ} (l : 1 ≤ v) (h : Γ ≤ Q.F n v) : len Γ (Q.V C' {y}) ≤ len Γ (Q.V C {y}) + Q.unit * Q.row n C C' y := by
  have := Q.F_le; have := Q.le_V
  grw [← Q.inf_le_row C C' y l h, ← len_inf_eq ..]
  exact len_mono_right _ inf_le_right

theorem inf_le_column {Γ} (l : 1 ≤ n) (h : Γ ≤ Q.F n v) : len (Γ ⊓ Q.V {x} R) (Q.V {x} R') ≤ Q.unit * Q.column v R R' x := by
  simpa using Q.swap.inf_le_row (n := v) (Γ := Γ) R R' x l (by simpa)

theorem le_column {Γ} (l : 1 ≤ n) (h : Γ ≤ Q.F n v) : len Γ (Q.V {x} R') ≤ len Γ (Q.V {x} R) + Q.unit * Q.column v R R' x := by
  simpa using Q.swap.le_row (n := v) (Γ := Γ) R R' x l (by simpa)

theorem V_le {C C' : Finset α} {R R' : Finset β} (c : C' ⊆ C) (r : R' ⊆ R) : Q.V C R ≤ Q.V C' R' :=
  (inf_mono c).trans (inf_mono_fun fun _ _ => inf_mono r)

theorem le_sum_rows {Γ} (h : Γ ≤ Q.F n v) : len Γ (Q.V C R) ≤ ∑ y ∈ R, len Γ (Q.V C {y}) := by
  rw [show Q.V C R = R.inf fun y => Q.V C {y} by simp only [V, inf_singleton]; exact Finset.inf_comm ..]
  exact len_finsetInf_le _ _ _ (by within [Q.F_le, Q.le_V])

variable (v) in
theorem graded : Graded Q.X.apart Q.X.N (fun n => Q.F n v ⊓ Q.V C₀ R₀) fun x => Q.V {x} R := by
  have := Q.disjoint; have := Q.off_X; have := Q.Y.on_E; have := Q.Y.on_P v
  have := Q.X.graded (Q := Q.Y.P v) Q.Θ (C₀ ×ˢ R₀) (·.1) (fun z => Q.Y.E z.2 ⊔ Q.A z.1 z.2) R (fun x y => Q.Y.E y ⊔ Q.A x y)
    (by sites) (by sites) (by sites)
  simp only [inf_product_left, V, inf_singleton] at this ⊢
  exact this

theorem inf_V : (C.inf fun x => Q.V {x} R) = Q.V C R := by simp only [V, inf_singleton]

variable {w : ℕ}

theorem len_le {a} (d : (C : Set α).Pairwise Q.X.apart) (le : n + #C ≤ Q.X.N) (h : ∀ y ∈ R₀, Q.Y.apart a y) (hn : 1 ≤ n) (hw : 1 ≤ w) (l : v + w ≤ Q.Y.N) :
    len (Q.F n v ⊓ Q.V C₀ R₀) (Q.V C {a}) ≤ Q.unit * ((∑ y ∈ R₀, Q.row (n + #C) C₀ C y) / w + ∑ x ∈ C, Q.column (v + w) R₀ {a} x) := by
  have := Q.F_le; have := Q.le_V
  have two (y) (m : y ∈ R₀) : ∑ x ∈ C, len (Q.F n (v + w) ⊓ Q.V C₀ R₀) (Q.V {x} {y}) ≤ Q.unit * Q.row (n + #C) C₀ C y := by
    have g := Q.graded (v + w) C₀ {y} R₀
    refine (sum_le_sum fun x _ => len_mono_left (g.mono n.le_succ) _).trans ((g.sum_le d le).trans ?_)
    grw [inf_V, Q.le_row C₀ C y (by omega) inf_le_left, len_of_le (inf_le_of_right_le (Q.V_le subset_rfl (by simpa))), zero_add]
  have three (x) (_ : x ∈ C) : w * len (Q.F n v ⊓ Q.V C₀ R₀) (Q.V {x} {a}) ≤ ∑ y ∈ R₀, len (Q.F n (v + w) ⊓ Q.V C₀ R₀) (Q.V {x} {y}) +
      w * (Q.unit * Q.column (v + w) R₀ {a} x) := by
    have := (Q.swap.graded n R₀ {x} C₀).mul_le h l
    rw [inf_V] at this
    simp only [V_swap, F_swap] at this
    grw [this, Q.inf_le_column _ _ x hn inf_le_left, Q.le_sum_rows {x} R₀ inf_le_left]
  have s := Q.swap.le_sum_rows (n := v) (v := n) (Γ := Q.F n v ⊓ Q.V C₀ R₀) {a} C (by simp)
  simp only [V_swap] at s
  have p : (0 : ℝ) < w := by positivity
  refine le_of_mul_le_mul_left ?_ p
  grw [s, mul_sum, sum_le_sum three, sum_add_distrib, sum_comm, sum_le_sum two]
  simp only [← mul_sum]
  field_simp; rfl

theorem sum_size_le [DecidableEq β] {γ : Type} (C'' : Finset α) (T : Finset γ) (a : γ → β) (C : γ → Finset α)
    (h : ∀ g ∈ T, (C g : Set α).Pairwise Q.X.apart ∧ #C' + #(C g) ≤ Q.X.N ∧ ∀ y ∈ R₀, Q.Y.apart (a g) y)
    (c : C' ⊆ C₀) (d : (C' : Set α).Pairwise Q.X.apart) (hn : 1 ≤ #C') (le : #C' ≤ Q.X.N) (hv : 1 ≤ v) (hw : 1 ≤ w) (l : v + w ≤ Q.Y.N) :
    ∑ x ∈ C', Q.Y.size Q.Θ (Q.A x) v (R₀ ∪ T.image a) ≤ ∑ x ∈ C'', Q.Y.size Q.Θ (Q.A x) v R₀ + ∑ y ∈ R₀, Q.row #C' C'' C₀ y +
      ∑ g ∈ T, ((∑ y ∈ R₀, Q.row (#C' + #(C g)) C₀ (C g) y) / w + ∑ x ∈ C g, Q.column (v + w) R₀ {a g} x + Q.row #C' (C g) C' (a g)) := by
  set R := T.image a
  have := Q.F_le; have := Q.le_V
  have col (n) (l : 1 ≤ n) (x R) : len (Q.F n v) (Q.V {x} R) = Q.unit * Q.Y.size Q.Θ (Q.A x) v R := by simpa using Q.swap.len_row (n := v) R x l
  have k := (Q.graded v ∅ (R₀ ∪ R) ∅).sum_le (n := 0) d (by simpa)
  rw [inf_V] at k
  simp only [show Q.V ∅ ∅ = ⊤ from rfl, inf_top_eq, zero_add, col 1 le_rfl] at k
  have e : Q.V C₀ R₀ ⊓ Q.V C' R ≤ Q.V C' (R₀ ∪ R) := by
    grw [Q.V_le c subset_rfl, ← Q.V_swap, ← Q.V_swap, ← Q.V_swap]; exact (inf_union ..).ge
  have one : len (Q.F #C' v) (Q.V C₀ R₀) ≤ ∑ x ∈ C'', Q.unit * Q.Y.size Q.Θ (Q.A x) v R₀ + ∑ y ∈ R₀, Q.unit * Q.row #C' C'' C₀ y := by
    refine (len_mono_right _ (inf_le_right (a := Q.V C'' R₀))).trans ?_
    rw [len_inf_eq ..]
    refine add_le_add (by simpa [col _ hn] using Q.swap.le_sum_rows (n := v) (v := #C') R₀ C'' le_rfl) ?_
    refine (Q.le_sum_rows _ _ inf_le_left).trans (sum_le_sum fun y m => ?_)
    grw [Q.le_row C'' C₀ y hv inf_le_left, len_of_le (inf_le_of_right_le (Q.V_le subset_rfl (by simpa))), zero_add]
  refine le_of_mul_le_mul_left ?_ Q.unit_pos
  rw [mul_add, mul_add, mul_sum, mul_sum, mul_sum, mul_sum]
  grw [k, len_mono_right _ e, len_inf_eq .., one, Q.le_sum_rows C' R inf_le_left]
  refine add_le_add_right ((sum_image_le_of_nonneg fun _ _ => len_nonneg ..).trans (sum_le_sum fun g m => ?_)) _
  grw [Q.le_row (C g) C' (a g) hv inf_le_left, Q.len_le (C g) C₀ R₀ (h g m).1 (h g m).2.1 (h g m).2.2 hn hw l, ← mul_add]

end Quadric
end RankTwoForms.Integers.Dense
