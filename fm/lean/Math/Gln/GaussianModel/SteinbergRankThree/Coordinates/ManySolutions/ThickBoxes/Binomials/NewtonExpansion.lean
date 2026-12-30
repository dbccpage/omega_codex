import Gln.GaussianModel.SteinbergRankThree.Coordinates.ManySolutions.ThinJets.BoxPolynomials
import Gln.GaussianModel.SteinbergRankThree.Coordinates.ManySolutions.ThinJets.MonicNumerators
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Interpolation.GaussSeminorm
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Interpolation.Newton

noncomputable section

namespace SteinbergRankThree.Coordinates.Many.Thick.Binomials
open MvPolynomial Half Thin

variable [Datum] {𝕜 : Coef} {Z : Fin 3 → Pol Cl} {m n : ℕ} {r B : ℝ} {M : Matrix (Fin 3) (Fin 3) Cl} {g : Pol (Pol Cl)}

def linear (M : Matrix (Fin 3) (Fin 3) Cl) (j : Fin 3) : Pol (Pol Cl) := ∑ l, C (C (M j l)) * X l

theorem X_mul_monic (Z : Fin 3 → Pol Cl) (m k l) :
    X l * monic Z m 0 k = monic Z m 0 (Function.update k l (k l + 1)) + C (∑ i, node m (k l) i • Z i) * monic Z m 0 k := by
  have : monic Z m 0 (Function.update k l (k l + 1)) = (X l - C (∑ i, node m (k l) i • Z i)) * monic Z m 0 k := by
    rw [monic, monic, Fintype.prod_eq_mul_prod_compl l, Fintype.prod_eq_mul_prod_compl l, ← mul_assoc]
    congr 1
    · simp [Finset.prod_range_succ_comm, sub_eq_add_neg]
    · exact Finset.prod_congr rfl fun j h => by rw [Function.update_of_ne (by simpa using h)]
  rw [this]; ring

def spanned (𝕜 : Coef) (Z : Fin 3 → Pol Cl) (m n : ℕ) (r : ℝ) : AddSubmonoid (Pol (Pol Cl)) :=
  .closure {g | ∃ c ∈ polys 𝕜, ∃ k : Fin 3 → ℕ, gauss 1 c ≤ r ∧ (∀ j, k j ≤ n) ∧ C c * monic Z m 0 k = g}

theorem exists_step (hZ : ∀ l, Z l ∈ polys 𝕜) (hM : ∀ i j, M i j ∈ 𝕜) (m) :
    ∃ B ≥ 1, ∀ j n r, ∀ g ∈ spanned 𝕜 Z m n r, linear M j * g ∈ spanned 𝕜 Z m (n + 1) (B * r) := by
  obtain ⟨a, a1, ha⟩ : ∃ a ≥ 1, ∀ i j, ‖M i j‖ ≤ a := by
    obtain ⟨a, h⟩ := Finite.exists_le fun p : Fin 3 × Fin 3 => ‖M p.1 p.2‖
    exact ⟨max 1 a, le_max_left .., fun i j => le_max_of_le_right (h (i, j))⟩
  obtain ⟨b, b1, hb⟩ : ∃ b ≥ 1, ∀ t, gauss 1 (∑ i, node m t i • Z i) ≤ b := by
    obtain ⟨b, h⟩ := Finite.exists_le fun i => ℓ ^ m * gauss 1 (Z i)
    refine ⟨max 1 b, le_max_left .., fun t => gauss_sum_le (by positivity) fun i _ => le_max_of_le_right (.trans ?_ (h i))⟩
    rw [← algebraMap_smul Cl, gauss_smul, norm_algebraMap']
    exact mul_le_mul_of_nonneg_right ((norm_le_pi_norm ..).trans (node_mem m t)) (gauss_nonneg ..)
  refine ⟨b * a, one_le_mul_of_one_le_of_one_le b1 a1, fun j n r g h => ?_⟩
  induction h using AddSubmonoid.closure_induction with
  | zero => simp
  | add _ _ _ _ p q => rw [mul_add]; exact add_mem p q
  | mem g h =>
    obtain ⟨c, hc, k, l, d, rfl⟩ := h
    rw [linear, Finset.sum_mul]; refine sum_mem fun i _ => ?_
    have p := mul_mem (C_mem_polys (hM j i)) hc
    have r0 := (gauss_nonneg ..).trans l
    have q : gauss 1 (C (M j i) * c) ≤ a * r := by grw [gauss_mul_le, gauss_C, l, ha]
    rw [mul_mul_mul_comm, X_mul_monic, ← C_mul, mul_add, mul_left_comm _ (C _), ← mul_assoc, ← C_mul, mul_assoc b]
    refine add_mem (AddSubmonoid.subset_closure ⟨_, p, _, q.trans (le_mul_of_one_le_left (by positivity) b1), fun j => ?_, rfl⟩)
      (AddSubmonoid.subset_closure ⟨_, mul_mem (sum_mem fun _ _ => Subalgebra.smul_mem _ (hZ _) _) p, _, ?_, fun j => (d j).trans n.le_succ, rfl⟩)
    · have := d j; grind
    · exact (gauss_mul_le ..).trans (mul_le_mul (hb _) q (gauss_nonneg ..) (by positivity))

theorem exists_of_spanned (h : g ∈ spanned 𝕜 Z m n r) (p : 0 ≤ r) {d : ℕ} (l : n < d) :
    ∃ t : (Fin 3 → Fin d) → Pol Cl, (∀ k, t k ∈ polys 𝕜 ∧ gauss 1 (t k) ≤ r) ∧ ∑ k, C (t k) * monic Z m 0 (k ·) = g := by
  induction h using AddSubmonoid.closure_induction with
  | zero => exact ⟨0, by simp [p]⟩
  | add _ _ _ _ a b =>
    obtain ⟨s, a, rfl⟩ := a
    obtain ⟨t, b, rfl⟩ := b
    exact ⟨s + t, fun k => ⟨add_mem (a k).1 (b k).1, (gauss_add_le ..).trans (max_le (a k).2 (b k).2)⟩, by simp [add_mul, Finset.sum_add_distrib]⟩
  | mem g h =>
    obtain ⟨c, hc, k, b, e, rfl⟩ := h
    refine ⟨fun u => if u = fun j => ⟨k j, (e j).trans_lt l⟩ then c else 0, fun u => ?_, by simp [apply_ite C]⟩
    dsimp only; split <;> simp [*]

theorem exists_expansion (hZ : ∀ l, Z l ∈ polys 𝕜) (hM : ∀ i j, M i j ∈ 𝕜) {z : Fin 3 → Cl} (hz : ∀ j, z j ∈ 𝕜) (h : HasBoundedDistortion z B) (m) :
    ∃ b ≥ (1 : ℝ), ∀ d e : ℕ, ∃ t : Matrix (Fin 3 → Fin e) (Fin 3 → Fin d) (Pol Cl), (∀ k u, t k u ∈ polys 𝕜 ∧ gauss 1 (t k u) ≤ b ^ e) ∧
      (3 * d ≤ e → ∀ u, ∑ k, C (t k u * C (denominatorInv z m (k ·))) * monic Z m 0 (k ·) = ∏ j, linear M j ^ (u j).1) := by
  obtain ⟨a, a1, step⟩ := exists_step hZ hM m
  have B1 : 1 ≤ B * ℓ ^ m := one_le_mul_of_one_le_of_one_le h.one_le (one_le_pow₀ (mod_cast one_lt_ell.le))
  have all (u : Fin 3 → ℕ) (s : Finset (Fin 3)) : ∏ j ∈ s, linear M j ^ u j ∈ spanned 𝕜 Z m (∑ j ∈ s, u j) (a ^ ∑ j ∈ s, u j) := by
    induction s using Finset.cons_induction with
    | empty => exact AddSubmonoid.subset_closure ⟨1, one_mem _, 0, by simp [monic]⟩
    | cons j s _ k =>
      rw [Finset.prod_cons, Finset.sum_cons]
      induction u j with
      | zero => simpa
      | succ n k => rw [add_right_comm, pow_succ', pow_succ', mul_assoc]; exact step _ _ _ _ k
  refine ⟨(B * ℓ ^ m) ^ 3 * a, one_le_mul_of_one_le_of_one_le (one_le_pow₀ B1) a1, fun d e => ?_⟩
  by_cases l : 3 * d ≤ e
  swap; · exact ⟨0, fun _ _ => ⟨zero_mem _, (gauss_zero _).trans_le (by positivity)⟩, (absurd · l)⟩
  have lt (u : Fin 3 → Fin d) : ∑ j, (u j).1 < e := by rw [Fin.sum_univ_three]; omega
  choose t p q using fun u : Fin 3 → Fin d => exists_of_spanned (all (u ·) .univ) (by positivity) (lt u)
  have inv (k) : (denominatorInv z m k)⁻¹ = ∏ j, ∏ t ∈ Finset.range (k j), dot z (node m (k j) - node m t) := by simp [denominatorInv]
  refine ⟨fun k u => C (denominatorInv z m (k ·))⁻¹ * t u k, fun k u => ⟨mul_mem (C_mem_polys ?_) (p u k).1, (gauss_mul_le ..).trans ?_⟩, fun _ u => ?_⟩
  · rw [inv]
    exact prod_mem fun _ _ => prod_mem fun _ _ => dot_apply z _ ▸ sum_mem fun j _ => Coef.mem_field.1 (𝕜.field.smul_mem (hz j))
  · rw [gauss_C, inv, mul_pow _ a]
    refine mul_le_mul ?_ ((p u k).2.trans (pow_le_pow_right₀ a1 (lt u).le)) (gauss_nonneg ..) (by positivity)
    have b (s t) : ‖dot z (node m s - node m t)‖ ≤ B * ℓ ^ m :=
      (h _).1.trans (mul_le_mul_of_nonneg_left (mem_rowBall_iff_norm_le.1 (sub_mem (node_mem m s) (node_mem m t))) h.pos.le)
    calc _ ≤ ∏ j, ∏ _ ∈ Finset.range (k j), B * ℓ ^ m := by simp only [norm_prod]; gcongr with j _ t; apply b
      _ ≤ ∏ _ : Fin 3, (B * ℓ ^ m) ^ e := by gcongr with j; simpa using pow_le_pow_right₀ B1 (k j).2.le
      _ = _ := by simp [pow_right_comm]
  · rw [← q u]; congr! 3 with k
    have : denominatorInv z m (k ·) ≠ 0 := by rw [Ne, ← inv_eq_zero, inv]; exact Finset.prod_ne_zero_iff.2 fun _ _ => h.prod_node_ne_zero _ _
    rw [mul_right_comm, ← C_mul, inv_mul_cancel₀ this, C_1, one_mul]

end SteinbergRankThree.Coordinates.Many.Thick.Binomials
