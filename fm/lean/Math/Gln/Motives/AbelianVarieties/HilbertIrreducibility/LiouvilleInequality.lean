import Gln.Motives.AbelianVarieties.Shtukas.Abelian.ReferenceVariety.Approximation.Bertini
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.ReferenceVariety.Approximation.Defs

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ShtukaTheory.Abelian.Reference.Approx.OneParameter
open Polynomial Filter Finset

variable {ι : Type} {w w' : ι → ℝ} {f g : ι → Qbar}

def Tame (w : ι → ℝ) (f : ι → Qbar) : Prop :=
  ∃ (D : ℤ) (c : ℝ), D ≠ 0 ∧ 0 ≤ c ∧ ∀ i, IsIntegral ℤ (D * f i) ∧ ∀ φ : Qbar →+* ℂ, ‖φ (f i)‖ ≤ c * w i

theorem isIntegral_cast (n : ℤ) : IsIntegral ℤ (n : Qbar) := isIntegral_algebraMap (R := ℤ) (x := n)

theorem norm_root_le {p : ℂ[X]} (mo : p.Monic) {a : ℂ} (h : p.eval a = 0) {b : ℝ} (b0 : 0 ≤ b)
    (hb : ∀ i < p.natDegree, ‖p.coeff i‖ ≤ b) : ‖a‖ ≤ b + 1 := by
  lift b to NNReal using b0
  have h1 := (IsRoot.norm_lt_cauchyBound mo.ne_zero h).le
  have h2 : cauchyBound p ≤ b + 1 := by
    rw [cauchyBound, mo.leadingCoeff, nnnorm_one, div_one]
    gcongr
    exact Finset.sup_le fun i m => hb i (mem_range.1 m)
  exact_mod_cast h1.trans h2

theorem Tame.const (a : Qbar) : Tame (fun _ : ι => 1) fun _ => a := by
  obtain ⟨n, h, i⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ Qbar).2 (Algebra.IsAlgebraic.isAlgebraic a)).exists_integral_multiple
  refine ⟨n, cauchyBound ((minpoly ℚ a).map (algebraMap ℚ ℂ)), h, by positivity, fun _ => ⟨by simpa using i, fun φ => ?_⟩⟩
  rw [mul_one]
  refine mod_cast (IsRoot.norm_lt_cauchyBound ((minpoly.monic (Algebra.IsIntegral.isIntegral a)).map _).ne_zero ?_).le
  rw [IsRoot.def, eval_map, Subsingleton.elim (algebraMap ℚ ℂ) (φ.comp (algebraMap ℚ Qbar)), ← hom_eval₂, ← aeval_def,
    minpoly.aeval, map_zero]

theorem Tame.mono (h : Tame w f) {c : ℝ} (c0 : 0 ≤ c) (le : ∀ i, w i ≤ c * w' i) : Tame w' f := by
  obtain ⟨D, b, D0, b0, h⟩ := h
  refine ⟨D, b * c, D0, by positivity, fun i => ⟨(h i).1, fun φ => ((h i).2 φ).trans ?_⟩⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (le i) b0

theorem Tame.comp {κ : Type} (h : Tame w f) (u : κ → ι) : Tame (fun k => w (u k)) fun k => f (u k) :=
  let ⟨D, b, D0, b0, h⟩ := h; ⟨D, b, D0, b0, fun _ => h _⟩

theorem Tame.mul_const (h : Tame w f) (a : Qbar) : Tame w fun i => f i * a := by
  obtain ⟨D, b, D0, b0, h⟩ := h
  obtain ⟨E, c, E0, c0, k⟩ := Tame.const (ι := ι) a
  refine ⟨D * E, b * c, mul_ne_zero D0 E0, by positivity, fun i => ⟨?_, fun φ => ?_⟩⟩
  · convert (h i).1.mul (k i).1 using 1
    push_cast; ring
  · rw [map_mul, norm_mul]
    refine (mul_le_mul ((h i).2 φ) ((k i).2 φ) (norm_nonneg _) ((norm_nonneg _).trans ((h i).2 φ))).trans_eq (by ring)

theorem Tame.add (h : Tame w f) (k : Tame w g) : Tame w fun i => f i + g i := by
  obtain ⟨D, b, D0, b0, h⟩ := h
  obtain ⟨E, c, E0, c0, k⟩ := k
  refine ⟨D * E, b + c, mul_ne_zero D0 E0, by positivity, fun i => ⟨?_, fun φ => ?_⟩⟩
  · convert ((h i).1.mul (isIntegral_cast E)).add ((k i).1.mul (isIntegral_cast D)) using 1
    push_cast; ring
  · rw [map_add, add_mul]
    exact (norm_add_le _ _).trans (add_le_add ((h i).2 φ) ((k i).2 φ))

theorem Tame.sub (h : Tame w f) (k : Tame w g) : Tame w fun i => f i - g i := by
  simpa [sub_eq_add_neg] using h.add (k.mul_const (-1))

theorem Tame.sum {κ : Type} {s : Finset κ} {F : κ → ι → Qbar} (h : ∀ k ∈ s, Tame w (F k)) : Tame w fun i => ∑ k ∈ s, F k i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, 0, one_ne_zero, le_rfl, fun i => ⟨by simpa using isIntegral_zero, by simp⟩⟩
  | insert k s n ih =>
    simp only [sum_insert n]
    exact (h k (mem_insert_self _ _)).add (ih fun j m => h j (mem_insert_of_mem m))

theorem Tame.uniform {κ : Type} {s : Finset κ} {F : κ → ι → Qbar} (w0 : ∀ i, 0 ≤ w i) (h : ∀ k ∈ s, Tame w (F k)) :
    ∃ (D : ℤ) (c : ℝ), D ≠ 0 ∧ 0 ≤ c ∧ ∀ k ∈ s, ∀ i, IsIntegral ℤ (D * F k i) ∧ ∀ φ : Qbar →+* ℂ, ‖φ (F k i)‖ ≤ c * w i := by
  choose! D c D0 c0 h using h
  refine ⟨∏ k ∈ s, D k, ∑ k ∈ s, c k, prod_ne_zero_iff.2 D0, sum_nonneg c0, fun k m i => ⟨?_, fun φ => ?_⟩⟩
  · obtain ⟨E, e⟩ := dvd_prod_of_mem D m
    convert (h k m i).1.mul (isIntegral_cast E) using 1
    rw [e]; push_cast; ring
  · exact ((h k m i).2 φ).trans (mul_le_mul_of_nonneg_right (single_le_sum c0 m) (w0 i))

theorem Tame.large_le (h : Tame w f) : ∀ᶠ v in large, ∀ i, v.abs (f i) ≤ 1 := by
  obtain ⟨D, _, D0, -, h⟩ := h
  filter_upwards [large_prime, large_abs_eq (a := D) (by simpa)] with v p e i
  simpa [e] using AlgebraicPrime.abs_le_one p (h i).1

theorem tame_eval (c : Qbar[X]) {e : ℕ} (le : c.natDegree ≤ e) : Tame (fun s : ℤ => (1 + |(s : ℝ)|) ^ e) fun s => c.eval (s : Qbar) := by
  simp only [eval_eq_sum_range, mul_comm (c.coeff _)]
  refine Tame.sum fun k m => Tame.mul_const ⟨1, 1, one_ne_zero, zero_le_one, fun s => ⟨?_, fun φ => ?_⟩⟩ _
  · simpa using (isIntegral_cast s).pow k
  · rw [mem_range] at m
    have := abs_nonneg (s : ℝ)
    rw [map_pow, map_intCast, norm_pow, Complex.norm_intCast, one_mul]
    exact (pow_le_pow_left₀ this (by linarith) k).trans (pow_le_pow_right₀ (by linarith) (by omega))

theorem tame_root {h : Qbar[X][X]} (mo : h.Monic) {a : ℤ → Qbar} (z : ∀ s : ℤ, h.evalEval (s : Qbar) (a s) = 0) :
    ∃ e : ℕ, Tame (fun s : ℤ => (1 + |(s : ℝ)|) ^ e) a := by
  let e := (range h.natDegree).sup fun k => (h.coeff k).natDegree
  obtain ⟨D, c, D0, c0, H⟩ := Tame.uniform (s := range h.natDegree) (fun s : ℤ => by positivity)
    fun k m => tame_eval (h.coeff k) (e := e) (le_sup (f := fun k => (h.coeff k).natDegree) m)
  refine ⟨e, D, c + 1, D0, by positivity, fun s => ?_⟩
  have m := mo.map (evalRingHom (s : Qbar))
  have d := mo.natDegree_map (evalRingHom (s : Qbar))
  have z : (h.map (evalRingHom (s : Qbar))).eval (a s) = 0 := by rw [eval_map, eval₂_evalRingHom, z]
  have H (k) (l : k < h.natDegree) := H k (mem_range.2 l) s
  refine ⟨?_, fun φ => ?_⟩
  · refine IsIntegral.of_aeval_monic_of_isIntegral_coeff ((monic_scaleRoots_iff (D : Qbar)).2 m) ?_ ?_ fun k => ?_
    · rw [natDegree_scaleRoots]
      intro e
      rw [m.natDegree_eq_zero.1 e] at z
      simp at z
    · rw [scaleRoots_eval_mul, z, mul_zero]
      exact isIntegral_zero
    · rw [coeff_scaleRoots, d, coeff_map]
      rcases lt_trichotomy k h.natDegree with l | rfl | l
      · obtain ⟨n, e⟩ : ∃ n, h.natDegree - k = n + 1 := ⟨h.natDegree - k - 1, by omega⟩
        convert (H k l).1.mul ((isIntegral_cast D).pow n) using 1
        rw [e, coe_evalRingHom]; ring
      · simpa [mo.coeff_natDegree] using isIntegral_one
      · simpa [coeff_eq_zero_of_natDegree_lt l] using isIntegral_zero
  · have one : 1 ≤ (1 + |(s : ℝ)|) ^ e := one_le_pow₀ (by simp)
    refine (norm_root_le (m.map φ) (by rw [eval_map_apply, z, map_zero]) (b := c * (1 + |(s : ℝ)|) ^ e) (by positivity)
      fun k l => ?_).trans (by linarith)
    rw [m.natDegree_map, d] at l
    rw [coeff_map, coeff_map]
    exact (H k l).2 φ

theorem liouville (K : IntermediateField ℚ Qbar) [FiniteDimensional ℚ K] {e : ℕ} {f : ℕ → Qbar} (mem : ∀ p, f p ∈ K)
    (h : Tame (fun p : ℕ => (1 + (p : ℝ)) ^ e) f) :
    ∀ᶠ v in large, v.abs (f v.p) ≤ v.abs v.p ^ (e * Module.finrank ℚ K + 1) → f v.p = 0 := by
  classical
  obtain ⟨D, c, D0, c0, h⟩ := h
  obtain ⟨b, hb⟩ := exists_nat_gt ((|(D : ℝ)| * c * 2 ^ e) ^ Module.finrank ℚ K)
  filter_upwards [large_prime, large_le b] with v p l small
  have := Fact.mk p
  let x : K := ⟨D * f v.p, mul_mem (intCast_mem K D) (mem _)⟩
  have int : IsIntegral ℤ x := (isIntegral_algHom_iff (K.val.restrictScalars ℤ) K.val.injective).1 (h v.p).1
  obtain ⟨N, hN⟩ := IsIntegrallyClosed.isIntegral_iff.1 (Algebra.isIntegral_norm ℚ int)
  have p1 : (1 : ℝ) ≤ v.p := mod_cast p.one_le
  have A : |(N : ℝ)| < (v.p : ℝ) ^ (e * Module.finrank ℚ K + 1) := by
    have := congrArg norm (Algebra.norm_eq_prod_embeddings ℚ ℂ x)
    rw [← hN, eq_intCast, map_intCast, Complex.norm_intCast, norm_prod] at this
    rw [this]
    refine (Finset.prod_le_prod₀ (g := fun _ => |(D : ℝ)| * c * 2 ^ e * (v.p : ℝ) ^ e) (fun _ _ => norm_nonneg _) fun σ _ => ?_).trans_lt ?_
    · obtain ⟨φ, hφ⟩ := Bertini.exists_extend (S := Qbar) (σ : K →+* ℂ)
      have : σ x = φ (D * f v.p) := (RingHom.congr_fun hφ x).symm
      rw [this, map_mul, map_intCast, norm_mul, Complex.norm_intCast, mul_assoc, mul_assoc, ← mul_pow]
      refine mul_le_mul_of_nonneg_left (((h _).2 φ).trans ?_) (abs_nonneg _)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) e) c0
    · rw [prod_const, card_univ, AlgHom.card, mul_pow, ← pow_mul, pow_succ']
      gcongr
      exact hb.trans_le (mod_cast l)
  have B : v.abs N ≤ v.abs v.p ^ (e * Module.finrank ℚ K + 1) := by
    have := congrArg v.abs (Algebra.norm_eq_prod_embeddings ℚ Qbar x)
    rw [← hN, eq_intCast, map_intCast, map_prod, ← mul_prod_erase _ _ (mem_univ K.val)] at this
    rw [this]
    refine (mul_le_of_le_one_right (v.abs.nonneg _) (Finset.prod_le_one₀ (fun _ _ => v.abs.nonneg _) fun σ _ =>
      AlgebraicPrime.abs_le_one p (map_isIntegral_int σ int))).trans (le_trans ?_ small)
    exact (v.abs.map_mul _ _).trans_le (mul_le_of_le_one_left (v.abs.nonneg _) (AlgebraicPrime.abs_intCast_le p D))
  rw [AlgebraicPrime.abs_p p, ← Rat.cast_intCast, AlgebraicPrime.abs_ratCast p, inv_pow, ← zpow_natCast, ← zpow_neg] at B
  have dv := padicNorm.dvd_iff_norm_le.2 ((Rat.cast_le (K := ℝ)).1 (by rwa [Rat.cast_zpow, Rat.cast_natCast]) :
    padicNorm v.p N ≤ (v.p : ℚ) ^ (-(e * Module.finrank ℚ K + 1 : ℕ) : ℤ))
  have N0 : N = 0 := Int.eq_zero_of_abs_lt_dvd dv (mod_cast A)
  rw [N0, map_zero, eq_comm, Algebra.norm_eq_zero_iff] at hN
  simpa [x, D0] using congrArg Subtype.val hN

end ShtukaTheory.Abelian.Reference.Approx.OneParameter
