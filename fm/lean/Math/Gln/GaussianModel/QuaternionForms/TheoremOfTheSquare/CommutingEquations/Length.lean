import Gln.GaussianModel.QuaternionForms.TheoremOfTheSquare.CommutingEquations.GaussSchwarz

noncomputable section
namespace QuaternionForms.Square
open Finset
open scoped Pointwise ENNReal

variable {R : Type} [CommMonoid R] [Stage R] {A L T : Sub R} {f r w X Z V : R} {a b c j k l m n K : ℕ} {δ : ℝ≥0∞}

abbrev gap (R : Type) [CommMonoid R] [Stage R] := Stage.gauge (R := R)

def cl (L : Sub R) : ℝ≥0∞ := gap R ⊤ L

scoped macro "reorder " t:term : tactic => `(tactic| simpa only [pow_one, sup_comm, sup_left_comm, sup_assoc] using $t)

theorem gap_smul : gap R (r • A) L = gap R A (col L r) := Gauge.map_left ..
theorem gap_im : gap R ⟪r⟫ L = cl (col L r) := gap_smul
@[gcongr] theorem cl_anti (l : A ≤ L) : cl L ≤ cl A := Gauge.anti_right _ l
@[simp] theorem cl_top : cl (⊤ : Sub R) = 0 := Gauge.self ..

theorem cl_sup_add (L A : Sub R) : cl (L ⊔ A) + gap R A L = cl L := by
  rw [← Gauge.self_sup]; exact Gauge.add_of_le _ le_top le_sup_left

theorem cl_add_col (L : Sub R) (r : R) : cl (L ⊔ ⟪r⟫) + cl (col L r) = cl L := by rw [← gap_im, cl_sup_add]

theorem col_sup_smul : col (L ⊔ r • A) r = col L r ⊔ A := by
  refine le_antisymm (fun u q => ?_) (sup_le (col_mono le_sup_left) (smul_le_iff.1 le_sup_right))
  obtain ⟨x, m, q⟩ := mem_sup_smul.1 (mem_col.1 q)
  simpa using Submodule.add_mem_sup (show u - x ∈ col L r by simpa [smul_sub]) m

def layer (L : Sub R) (r : R) (j : ℕ) : Sub R := col L (r ^ j) ⊔ ⟪r⟫

@[gcongr] theorem layer_mono (l : A ≤ L) : layer A r j ≤ layer L r j := sup_le_sup_right (col_mono l) _
theorem le_layer : L ⊔ ⟪r⟫ ≤ layer L r j := sup_le_sup_right le_col _
theorem layer_le_layer (l : j ≤ k) : layer L r j ≤ layer L r k := sup_le_sup_right (by rw [← Nat.add_sub_cancel' l, pow_add, ← col_col]; exact le_col) _

theorem Reg.layer_le (p : Reg L r) (l : A ≤ L ⊔ ⟪r ^ (j + 1)⟫) : layer A r j ≤ L ⊔ ⟪r⟫ := by grw [l, layer, p.col_pow]; simp

theorem cl_eq_sum : cl (L ⊔ ⟪r ^ n⟫) = ∑ j ∈ range n, cl (layer L r j) := by
  induction n with
  | zero => simp
  | succ n q =>
    rw [sum_range_succ, ← q, ← cl_add_col _ (r ^ n), sup_assoc, sup_of_le_right (im_pow_le (r := r) n.le_succ), pow_succ, ← smul_im, col_sup_smul, layer]

theorem cl_pow_le : cl (L ⊔ ⟪r ^ n⟫) ≤ n * cl (L ⊔ ⟪r⟫) := by
  simpa [cl_eq_sum] using sum_le_card_nsmul (range n) _ _ fun j _ => cl_anti (le_layer (L := L) (r := r) (j := j))

theorem Reg.cl_pow (p : Reg L r) (n : ℕ) : cl (L ⊔ ⟪r ^ n⟫) = n * cl (L ⊔ ⟪r⟫) := by
  simp [cl_eq_sum, fun j => le_antisymm (p.layer_le (j := j) le_sup_left) le_layer]

theorem cl_concave (l : m ≤ n) : m * cl (L ⊔ ⟪r ^ n⟫) ≤ n * cl (L ⊔ ⟪r ^ m⟫) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le l
  rw [cl_eq_sum, cl_eq_sum, sum_range_add, Nat.cast_add, mul_add, add_mul]; gcongr 1
  have : ∑ i ∈ range m, ∑ j ∈ range k, cl (layer L r (m + j)) ≤ ∑ i ∈ range m, ∑ j ∈ range k, cl (layer L r i) :=
    sum_le_sum fun i _ => sum_le_sum fun j _ => cl_anti (layer_le_layer (by grind))
  simpa [mul_sum] using this

def Flat (L : Sub R) (w : R) (c : ℕ) (δ : ℝ≥0∞) : Prop := c * cl (L ⊔ ⟪w⟫) ≤ cl (L ⊔ ⟪w ^ c⟫) + c * δ

theorem Flat.mono (p : Flat L w n δ) (l : m ≤ n) : Flat L w m δ := by
  obtain rfl | z := eq_or_ne n 0
  · rwa [Nat.le_zero.1 l]
  rw [Flat, ← ENNReal.mul_le_mul_iff_right (a := n) (by simpa) (by simp), mul_left_comm]
  rw [Flat] at p; grw [p, mul_add, mul_add, cl_concave l, mul_left_comm]

theorem Flat.gap_le (p : Flat L w c δ) (fin : cl (L ⊔ ⟪w⟫) ≠ ∞) (l : a ≤ c) : gap R (L ⊓ ⟪w ^ a⟫) (w ^ a • L ⊔ ⟪w ^ c⟫) ≤ c * δ := by
  have f : cl (L ⊔ ⟪w ^ c⟫) ≠ ∞ := ne_top_of_le_ne_top (by finiteness) cl_pow_le
  refine (ENNReal.add_le_add_iff_left f).1 (le_trans ?_ p)
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le l
  have e := cl_sup_add (L ⊔ ⟪w ^ b⟫) (col L (w ^ a))
  rw [sup_right_comm, sup_of_le_right (le_col (L := L))] at e
  rw [← cl_add_col _ (w ^ a), sup_assoc, sup_of_le_right (im_pow_le (r := w) l), inf_im, gap_smul, pow_add, ← smul_im, col_sup_smul, col_sup_smul]
  grw [← smul_le_iff.1 (le_refl (w ^ a • L)), add_assoc, e, cl_pow_le, cl_pow_le, Nat.cast_add, add_mul]

def tri (n : ℕ) : ℕ := ∑ j ∈ range n, (n - j)

theorem two_mul_tri (n : ℕ) : 2 * tri n = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ n q => rw [tri, sum_range_succ']; simp only [Nat.add_sub_add_right, mul_add]; rw [← tri, q]; grind

theorem cl_sup_weightedPow (p : ∀ m, Reg (L ⊔ ⟪w ^ m⟫) f) (q : Reg (L ⊔ ⟪f⟫) w) (n : ℕ) : cl (L ⊔ pw f w 1 n) = tri n * cl (L ⊔ ⟪f⟫ ⊔ ⟪w⟫) := by
  have e (j) : layer (L ⊔ pw f w 1 n) f j = L ⊔ ⟪f⟫ ⊔ ⟪w ^ (n - j)⟫ := by
    refine le_antisymm (((p (n - j)).layer_le (by grw [pw_le_pow_sup_pow j]; sups)).trans (by sups)) (sup_le (le_trans (by sups) le_layer) ?_)
    exact le_sup_of_le_left (im_le_col.2 (le_sup_of_le_right (monomial_le_weightedPow (by omega))))
  rw [← sup_of_le_left (le_sup_of_le_right (le_weightedPow_left (by omega)) : ⟪f ^ n⟫ ≤ L ⊔ pw f w 1 n), cl_eq_sum, tri, Nat.cast_sum, sum_mul]
  simp only [e, q.cl_pow]

def mult (w X Z V : R) : ℝ≥0∞ := cl (⟪w⟫ ⊔ ⟪X⟫ ⊔ ⟪Z⟫ ⊔ ⟪V⟫)

structure Seq (w X Z V : R) : Prop where
  lat (a j b : ℕ) : Lat (⟪X ^ a⟫ ⊔ ⟪Z ^ j⟫ ⊔ ⟪V ^ b⟫) w
  x (m j b : ℕ) : Reg (⟪w ^ m⟫ ⊔ ⟪Z ^ j⟫ ⊔ ⟪V ^ b⟫) X
  z (m a b : ℕ) : Reg (⟪w ^ m⟫ ⊔ ⟪X ^ a⟫ ⊔ ⟪V ^ b⟫) Z
  v (m a j : ℕ) : Reg (⟪w ^ m⟫ ⊔ ⟪X ^ a⟫ ⊔ ⟪Z ^ j⟫) V
  fin : mult w X Z V ≠ ∞

theorem Seq.mult_pow (p : Seq w X Z V) (m a j b : ℕ) : mult (w ^ m) (X ^ a) (Z ^ j) (V ^ b) = m * a * j * b * mult w X Z V := by
  have h₁ := (p.lat a j b).reg.cl_pow m
  have h₂ := (p.x 1 j b).cl_pow a
  have h₃ := (p.z 1 1 b).cl_pow j
  have h₄ := (p.v 1 1 1).cl_pow b
  simp only [mult, pow_one, sup_comm, sup_left_comm, sup_assoc] at *
  rw [h₁, h₂, h₃, h₄]; ring

theorem Seq.cl_sup_weightedPow_eq_mult (p : Seq w X Z V) (n : ℕ) : cl (⟪Z⟫ ⊔ ⟪V⟫ ⊔ pw X w 1 n) = tri n * mult w X Z V := by
  rw [Square.cl_sup_weightedPow (fun m => by reorder p.x m 1 1) (by reorder (p.lat 1 1 1).reg), mult]; ac_rfl

def lead (T : Sub R) (Z V : R) (j b : ℕ) : Sub R := layer (layer T Z j) V b

theorem sup_le_lead : ⟪Z⟫ ⊔ ⟪V⟫ ≤ lead T Z V j b := le_trans (sup_le_sup_right le_sup_right _) le_layer

theorem le_lead (p : ⟪V ^ b * r⟫ ≤ T ⊔ ⟪Z⟫) : ⟪r⟫ ≤ lead T Z V j b := le_sup_of_le_left (im_le_col.2 (p.trans le_layer))

theorem cl_eq_sum_lead (p : pw Z V 1 l ≤ T) (o : l ≤ K) : cl T = ∑ b ∈ range K, ∑ j ∈ range (l - b), cl (lead T Z V j b) := by
  have z : ⟪Z ^ K⟫ ≤ T := (le_weightedPow_left (by omega)).trans p
  have v (j) : ⟪V ^ K⟫ ≤ layer T Z j := (le_weightedPow_right o).trans (p.trans (le_sup_left.trans le_layer))
  have e (j) : cl (layer T Z j) = ∑ b ∈ range K, cl (lead T Z V j b) := by rw [← sup_of_le_left (v j), cl_eq_sum]; rfl
  conv_lhs => rw [← sup_of_le_left z, cl_eq_sum]; simp only [e]; rw [sum_comm]
  refine sum_congr rfl fun b _ => (sum_subset (by grind) fun j _ n => ?_).symm
  have : col (layer T Z j) (V ^ b) = ⊤ := col_eq_top.2 (le_sup_of_le_left (im_le_col.2 ((monomial_le_weightedPow (by grind)).trans p)))
  rw [lead, layer, this]; simp

end QuaternionForms.Square
