import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Normed

noncomputable section

namespace SteinbergRankThree.Pads
open Finset Filter Topology Polynomial BigOperators

variable {M : Type*} [CommMonoid M] {e : M → ℝ} {A B A' B' : M} {δ δ' η : ℝ} {c c' : ℕ}

def Mild (e : M → ℝ) (c : ℕ) (A : M) : Prop := ∀ (m : ℕ) (Y), e (A ^ m * Y) ≤ e Y + c * √m

theorem Mild.mul (a : Mild e c A) (b : Mild e c' B) : Mild e (c + c') (A * B) := fun m Y => by
  rw [mul_pow, mul_assoc]; push_cast; linarith [a m (B ^ m * Y), b m Y]

theorem Mild.pow (a : Mild e c A) : ∀ n : ℕ, Mild e (c * n) (A ^ n)
  | 0 => by simp [Mild]
  | n + 1 => pow_succ A n ▸ (a.pow n).mul a

def Absorbs (e : M → ℝ) (δ : ℝ) (B A : M) : Prop := ∃ (ι : Type) (s : Finset ι) (P : ι → M), s.Nonempty ∧ (∀ i ∈ s, P i ∣ B) ∧
  ∀ Y, 𝔼 i ∈ s, (e (A * P i * Y) - e (P i * Y)) ≤ δ

theorem Absorbs.one (d : 0 ≤ δ) : Absorbs e δ B 1 := ⟨Unit, univ, 1, by simpa⟩

theorem Absorbs.mul : Absorbs e δ B A → Absorbs e δ' B' A' → Absorbs e (δ + δ') (B * B') (A * A') := by
  rintro ⟨ι, s, P, n, p, h⟩ ⟨κ, t, Q, m, q, k⟩
  refine ⟨_, s ×ˢ t, fun i => P i.1 * Q i.2, n.product m,
    fun i a => mul_dvd_mul (p _ (mem_product.1 a).1) (q _ (mem_product.1 a).2), fun Y => ?_⟩
  refine le_of_eq_of_le ?_ (add_le_add (expect_le m fun j _ => h (A' * Q j * Y)) (expect_le n fun i _ => k (P i * Y)))
  rw [expect_comm t, expect_product]
  simp only [← expect_add_distrib, mul_comm, mul_left_comm, mul_assoc, sub_add_sub_cancel]

theorem Absorbs.prod {ι : Type*} {δ : ι → ℝ} {A B : ι → M} (h : ∀ i, Absorbs e (δ i) (B i) (A i)) (s : Finset ι) :
    Absorbs e (∑ i ∈ s, δ i) (∏ i ∈ s, B i) (∏ i ∈ s, A i) := by
  induction s using Finset.cons_induction with
  | empty => exact .one le_rfl
  | cons i s _ ih => simpa only [sum_cons, prod_cons] using (h i).mul ih

theorem Absorbs.exists_dvd (h : Absorbs e δ B A) (l : δ ≤ δ') : ∃ P, P ∣ B ∧ e (A * P) ≤ e P + δ' := by
  obtain ⟨ι, s, P, n, p, h⟩ := h
  obtain ⟨i, m, h⟩ := exists_le_of_expect_le n ((h 1).trans l)
  exact ⟨_, p i m, by simpa [add_comm] using h⟩

theorem Mild.absorbs (a : Mild e c A) (m : ℕ) {n : ℕ} (p : 0 < n) : Absorbs e (c / n) (A ^ (m * n) ^ 2) (A ^ m) := by
  obtain rfl | q := m.eq_zero_or_pos
  · exact pow_zero A ▸ .one (by positivity)
  have r : (m * n) ^ 2 = m * (m * n ^ 2) := by ring
  refine ⟨_, range (m * n ^ 2), fun i => A ^ (m * i), nonempty_range_iff.2 (by positivity),
    fun i l => pow_dvd_pow _ (r ▸ Nat.mul_le_mul_left _ (mem_range.1 l).le), fun Y => ?_⟩
  simp only [← pow_add, add_comm m, ← mul_add_one]
  rw [expect_eq_sum_div_card, sum_range_sub fun i => e (A ^ (m * i) * Y), ← r]
  grw [a _ Y]
  simp [Real.sqrt_sq (show (0 : ℝ) ≤ m * n by positivity)]
  exact le_of_eq (by field_simp)

def tower (Z : ℝ → M) (w : ℝ) (I : Finset ℕ) (f : ℕ[X]) : M := ∏ i ∈ I, Z (w / 2 ^ i) ^ f.eval i

def bulk (I : Finset ℕ) (f : ℕ[X]) : ℝ := ∑ i ∈ I, (f.eval i : ℕ) / 2 ^ i

theorem summable_bulk (f : ℕ[X]) : Summable fun i : ℕ => ((f.eval i : ℕ) / 2 ^ i : ℝ) := by
  induction f using Polynomial.induction_on' with
  | add f g a b => simpa [add_div] using a.add b
  | monomial n a =>
    simpa [div_eq_mul_inv, mul_assoc] using (summable_pow_mul_geometric_of_norm_lt_one n (r := (2⁻¹ : ℝ)) (by norm_num)).mul_left (a : ℝ)

variable (M) in
theorem exists_absorbs (c : ℕ) (f : ℕ[X]) (d : 0 < δ) : ∃ g, ∀ {e : M → ℝ} {Z : ℝ → M} {F c'}, (∀ w, Mild e c (Z w)) → Mild e c' F →
    ∃ L : ℕ, ∀ w I, ∃ P, P ∣ tower Z w I g * F ^ L ∧ e (tower Z w I f * F * P) ≤ e P + δ := by
  have large (a : ℝ) : ∃ n : ℕ, 0 < n ∧ a / n ≤ δ / 2 :=
    ((eventually_gt_atTop 0).and ((tendsto_const_div_atTop_nhds_zero_nat a).eventually_le_const (half_pos d))).exists
  have s := ((summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.2 one_lt_two)).mul_left (c : ℝ)
  obtain ⟨n, p, l⟩ := large (∑' i : ℕ, c * (((i + 1 : ℕ) : ℝ) ^ 2)⁻¹)
  refine ⟨(f * (C n * (X + 1) ^ 2)) ^ 2, fun {e Z F c'} z a => ?_⟩
  obtain ⟨m, q, k⟩ := large c'
  refine ⟨m ^ 2, fun w I => ?_⟩
  have h := (Absorbs.prod (fun i => (z (w / 2 ^ i)).absorbs (f.eval i) (n := n * (i + 1) ^ 2) (by positivity)) I).mul (a.absorbs 1 q)
  simpa [tower] using h.exists_dvd (δ' := δ / 2 + δ / 2) (add_le_add (by
    grw [← l, ← s.sum_le_tsum I fun _ _ => by positivity, sum_div]
    exact sum_le_sum fun i _ => le_of_eq (by push_cast; field_simp)) k)

variable (M) in
theorem exists_pad (c : ℕ) (f : ℕ[X]) (d : 0 < δ) (n : 0 < η) : ∃ θ > 0, ∀ {e e' : M → ℝ} {Z : ℝ → M} {F c'}, (∀ A B, A ∣ B → e' A ≤ e' B) →
    (∀ w, Mild e c (Z w)) → (∀ w, Mild e' c (Z w)) → Mild e c' F → Mild e' c' F → (∀ᶠ w in atTop, ∀ Y, e' (Z w * Y) ≤ e' Y + θ) →
      ∃ L : ℕ, ∀ᶠ w in atTop, ∀ I, ∃ V P J g, bulk J g ≤ η ∧ P ∣ tower Z w J g * F ^ L ∧
        e (tower Z w I f * F * V) ≤ e V + δ ∧ e' (tower Z w I f * F * V * P) ≤ e' P + δ := by
  obtain ⟨g, G⟩ := exists_absorbs M c f d
  obtain ⟨h, H⟩ := exists_absorbs M c (f + g) (half_pos d)
  obtain ⟨T, tail⟩ := (summable_bulk h).vanishing (Iic_mem_nhds n)
  obtain ⟨θ, p, small⟩ := exists_pos_mul_lt (half_pos d) (∑ i ∈ T, (((f + g).eval i : ℕ) : ℝ))
  refine ⟨θ, p, fun {e e' Z F c'} mono z z' a a' still => ?_⟩
  obtain ⟨K, G⟩ := G z a
  obtain ⟨L, H⟩ := H z' (a'.pow (K + 1))
  use (K + 1) * L
  filter_upwards [(eventually_all_finset T).2 fun i _ => (tendsto_id.atTop_div_const (pow_pos two_pos i)).eventually still] with w still I
  have top : ∀ Y, e' (tower Z w T (f + g) * Y) ≤ e' Y + (∑ i ∈ T, (((f + g).eval i : ℕ) : ℝ)) * θ := by
    clear tail small
    intro Y
    induction T using Finset.cons_induction with
    | empty => simp [tower]
    | cons i T _ ih =>
      rw [forall_mem_cons] at still
      rw [tower, prod_cons, sum_cons]
      induction (f + g).eval i with
      | zero => simpa [tower] using ih still.2
      | succ m ih => rw [pow_succ', mul_assoc, mul_assoc]; grw [show e' (Z (w / 2 ^ i) * _) ≤ _ from still.1 _, ← mul_assoc, ih]; push_cast; linarith
  obtain ⟨V, v, G⟩ := G w I
  obtain ⟨P, q, H⟩ := H w (I \ T)
  refine ⟨V, P, I \ T, h, tail _ sdiff_disjoint, by rwa [pow_mul], G, ?_⟩
  refine (mono _ _ ?_).trans ((top (tower Z w (I \ T) (f + g) * F ^ (K + 1) * P)).trans (by linarith))
  calc _ ∣ tower Z w I f * F * (tower Z w I g * F ^ K) * P := by gcongr
    _ = tower Z w I (f + g) * F ^ (K + 1) * P := by simp only [tower, eval_add, pow_add, prod_mul_distrib, pow_one]; ac_rfl
    _ ∣ tower Z w (T ∪ I \ T) (f + g) * F ^ (K + 1) * P := by gcongr; exact prod_dvd_prod_of_subset _ _ _ (by simp)
    _ = _ := by simp only [tower, prod_union disjoint_sdiff, mul_assoc]

end SteinbergRankThree.Pads
