import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.AppellHumbert.AnalyticStatements

noncomputable section
namespace AbelianMotives.ClassicalResults₂.AppellHumbert₂
open ShtukaTheory.Abelian Complex
open scoped Real ComplexConjugate

namespace Normal

variable {g : ℕ}

theorem lat_add (Ω : Period g) (a b : HomologyBasisIndex g → ℤ) : lat Ω (a + b) = lat Ω a + lat Ω b := by
  simp only [lat, ← map_add]
  congr 1
  ext i
  simp

theorem lat_single (Ω : Period g) (i : HomologyBasisIndex g) : lat Ω (Pi.single i 1) = Ω (Pi.single i 1) := by
  simp only [lat]
  congr 1
  ext j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

theorem exists_extend {M : Type} [AddCommGroup M] [Module ℝ M] (Ω : Period g) (f : (HomologyBasisIndex g → ℤ) → M)
    (hf : ∀ a b, f (a + b) = f a + f b) : ∃ F : E g →ₗ[ℝ] M, ∀ a, F (lat Ω a) = f a := by
  refine ⟨((Pi.basisFun ℝ (HomologyBasisIndex g)).constr ℝ fun i => f (Pi.single i 1)) ∘ₗ Ω.symm.toLinearMap, fun a => ?_⟩
  have ha : a = ∑ i, a i • (Pi.single i 1 : HomologyBasisIndex g → ℤ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  have h2 : f a = ∑ i, a i • f (Pi.single i 1) := by
    have h3 : (AddMonoidHom.mk' f hf) a = ∑ i, a i • (AddMonoidHom.mk' f hf) (Pi.single i 1) := by
      conv_lhs => rw [ha]
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => map_zsmul _ _ _
    exact h3
  rw [h2, LinearMap.comp_apply, lat, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
    Module.Basis.constr_apply_fintype]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.basisFun_equivFun]
  exact Int.cast_smul_eq_zsmul ℝ _ _

theorem ext_lat {M : Type} [AddCommGroup M] [Module ℝ M] (Ω : Period g) (F G : E g →ₗ[ℝ] M)
    (h : ∀ a, F (lat Ω a) = G (lat Ω a)) : F = G := by
  refine ((Pi.basisFun ℝ (HomologyBasisIndex g)).map Ω).ext fun i => ?_
  rw [Module.Basis.map_apply, Pi.basisFun_apply, ← lat_single]
  exact h _

theorem re_eq_of_exp {z w : ℂ} (h : exp z = exp w) : z.re = w.re := by
  have := congrArg (‖·‖) h
  simp only [Complex.norm_exp] at this
  exact Real.exp_injective this

theorem re_I_smul (l : E g →L[ℂ] ℂ) (v : E g) : (l (I • v)).re = -(l v).im := by
  simp

theorem ext_re (l m : E g →L[ℂ] ℂ) (h : ∀ v, (l v).re = (m v).re) : l = m := by
  refine ContinuousLinearMap.ext fun v => Complex.ext (h v) ?_
  have := h (I • v)
  rw [re_I_smul, re_I_smul] at this
  exact neg_injective this

theorem exists_herm (H : E g → E g →L[ℂ] ℂ) (hH : ∀ x y, H x y = conj (H y x)) :
    ∃ T : E g →L[ℂ] E g, Herm T ∧ ∀ w z, inner ℂ w (T z) = H w z := by
  have key : ∀ w z : E g, inner ℂ w ((InnerProductSpace.toDual ℂ (E g)).symm (H z)) = H w z := by
    intro w z
    rw [← inner_conj_symm, InnerProductSpace.toDual_symm_apply, ← hH]
  let T : E g →ₗ[ℂ] E g :=
    { toFun := fun z => (InnerProductSpace.toDual ℂ (E g)).symm (H z)
      map_add' := fun x y => ext_inner_left ℂ fun w => by
        rw [inner_add_right, key, key, key, map_add]
      map_smul' := fun c x => ext_inner_left ℂ fun w => by
        rw [inner_smul_right, key, key, map_smul]; rfl }
  have k2 : ∀ w z : E g, inner ℂ w (LinearMap.toContinuousLinearMap T z) = H w z := key
  refine ⟨LinearMap.toContinuousLinearMap T, fun x y => ?_, k2⟩
  rw [← inner_conj_symm, k2, k2, ← hH]

theorem diff_symm (S : E g → E g →L[ℂ] ℂ) (hS : ∀ x y, S x y = S y x) : Differentiable ℂ fun v => S v v := by
  let T : E g →ₗ[ℂ] (E g →L[ℂ] ℂ) :=
    { toFun := S
      map_add' := fun x y => ContinuousLinearMap.ext fun w => by
        rw [_root_.add_apply, hS, map_add, hS w, hS w]
      map_smul' := fun c x => ContinuousLinearMap.ext fun w => by
        rw [_root_.smul_apply, hS, map_smul, hS w]; rfl }
  have h : Differentiable ℂ S := (LinearMap.toContinuousLinearMap T).differentiable
  exact h.clm_apply differentiable_id

theorem split (B : E g → E g →L[ℂ] ℂ) (hB : ∀ x y, (B x y).re = (B y x).re) :
    ∃ S H : E g → E g →L[ℂ] ℂ, (∀ x y, S x y = S y x) ∧ (∀ x y, H x y = conj (H y x)) ∧
      ∀ x y, B x y = S x y + π * H x y := by
  have h1 : ∀ x y, (B (I • x) y).re = -(B y x).im := fun x y => by rw [hB, re_I_smul]
  have h2 : ∀ x y, (B (I • x) y).im = (B (I • y) x).im := fun x y => by
    have := hB (I • x) (I • y)
    rw [re_I_smul, re_I_smul] at this
    exact neg_injective this
  refine ⟨fun x => ((2⁻¹ : ℝ) : ℂ) • (B x - I • B (I • x)), fun x => (((2 * π)⁻¹ : ℝ) : ℂ) • (B x + I • B (I • x)),
    fun x y => ?_, fun x y => ?_, fun x y => ?_⟩
  · simp only [_root_.smul_apply, _root_.sub_apply, smul_eq_mul]
    congr 1
    apply Complex.ext
    · simp only [sub_re, mul_re, I_re, I_im, h1]
      rw [hB x y, h2 x y]; ring
    · simp only [sub_im, mul_im, I_re, I_im, h1]
      ring
  · simp only [_root_.smul_apply, _root_.add_apply, smul_eq_mul]
    rw [map_mul, conj_ofReal]
    congr 1
    apply Complex.ext
    · simp only [conj_re, add_re, mul_re, I_re, I_im, h1]
      rw [hB x y, h2 x y]; ring
    · simp only [conj_im, add_im, mul_im, I_re, I_im, h1]
      ring
  · simp only [_root_.smul_apply, _root_.add_apply, _root_.sub_apply,
      smul_eq_mul]
    have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast
    field_simp
    ring

end Normal

open _root_.AbelianMotives.ClassicalResults₂.AppellHumbert₂.Normal in
theorem normal : StNormal := by
  intro g Ω e he h
  choose c l hcl using h
  have hc : ∀ a, c a ≠ 0 := fun a h0 => he.ne a 0 (by rw [hcl, h0, zero_mul])
  have hadd : ∀ a b, c (a + b) = c a * c b * exp (l a (lat Ω b)) := by
    intro a b
    have := he.add a b 0
    simp only [hcl, map_zero, Complex.exp_zero, mul_one, zero_add] at this
    rw [this]; ring
  have hl : ∀ a b, l (a + b) = l a + l b := by
    intro a b
    refine ext_re _ _ fun v => re_eq_of_exp ?_
    have := he.add a b v
    simp only [hcl, map_add, Complex.exp_add] at this
    apply mul_left_cancel₀ (hc (a + b))
    rw [this, hadd, _root_.add_apply, Complex.exp_add]; ring
  have hsym : ∀ a b, (l a (lat Ω b)).re = (l b (lat Ω a)).re := by
    intro a b
    apply re_eq_of_exp
    apply mul_left_cancel₀ (mul_ne_zero (hc a) (hc b))
    rw [← hadd, add_comm, hadd]; ring
  obtain ⟨B, hB⟩ := exists_extend Ω l hl
  let R : E g →ₗ[ℝ] E g →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ (fun x y => (B x y).re)
    (fun x x' y => by simp) (fun r x y => by simp) (fun x y y' => by simp)
    (fun r x y => by rw [ContinuousLinearMap.map_smul_of_tower]; simp)
  have hR : R = R.flip := by
    refine ext_lat Ω _ _ fun a => ext_lat Ω _ _ fun b => ?_
    change (B (lat Ω a) (lat Ω b)).re = (B (lat Ω b) (lat Ω a)).re
    rw [hB, hB, hsym]
  have hBs : ∀ x y, (B x y).re = (B y x).re := fun x y => LinearMap.congr_fun (LinearMap.congr_fun hR x) y
  obtain ⟨S, H, hS, hH, hSH⟩ := split B hBs
  obtain ⟨T, hT, hTH⟩ := exists_herm H hH
  obtain ⟨r, hr⟩ := exists_extend Ω (fun a => Real.log ‖c a‖ - (l a (lat Ω a)).re / 2) (by
    intro a b
    have n1 := norm_ne_zero_iff.mpr (hc a)
    have n2 := norm_ne_zero_iff.mpr (hc b)
    rw [hadd, hl, lat_add, norm_mul, norm_mul, Complex.norm_exp,
      Real.log_mul (mul_ne_zero n1 n2) (Real.exp_ne_zero _), Real.log_mul n1 n2, Real.log_exp]
    simp only [_root_.add_apply, map_add, add_re]
    rw [hsym b a]; ring)
  obtain ⟨m, hm⟩ : ∃ m : E g →L[ℂ] ℂ, ∀ v, (m v).re = r v :=
    ⟨LinearMap.toContinuousLinearMap (Module.Dual.extendRCLike (𝕜 := ℂ) r),
      fun v => Module.Dual.re_extendRCLike_apply (𝕜 := ℂ) r v⟩
  refine ⟨T, fun a => c a * exp (-(l a (lat Ω a) / 2) - m (lat Ω a)), fun v => -(S v v / 2) - m v, hT, fun a => ?_,
    ?_, fun a v => ?_⟩
  · have n1 := norm_pos_iff.mpr (hc a)
    rw [norm_mul, Complex.norm_exp, sub_re, neg_re, hm, hr, Complex.div_ofNat_re]
    have : -((l a (lat Ω a)).re / 2) - (Real.log ‖c a‖ - (l a (lat Ω a)).re / 2) = -Real.log ‖c a‖ := by ring
    rw [this, Real.exp_neg, Real.exp_log n1, mul_inv_cancel₀ n1.ne']
  · simp only [div_eq_mul_inv]
    exact ((diff_symm S hS).mul_const _).neg.sub m.differentiable
  · simp only [hcl, fac, hTH, mul_assoc, ← Complex.exp_add]
    congr 2
    have hq : S (v + lat Ω a) (v + lat Ω a) = S v v + 2 * S (lat Ω a) v + S (lat Ω a) (lat Ω a) := by
      rw [map_add, hS _ v, hS (v + lat Ω a) (lat Ω a), map_add, map_add, hS v (lat Ω a)]; ring
    rw [← hB, hSH, hSH, hq, map_add]; ring

end AbelianMotives.ClassicalResults₂.AppellHumbert₂
