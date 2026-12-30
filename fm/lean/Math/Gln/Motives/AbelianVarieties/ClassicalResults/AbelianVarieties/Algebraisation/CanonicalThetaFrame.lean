import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamily.ParameterExistence

noncomputable section
namespace AbelianMotives.ClassicalResults₂.SiegelFamily.ClassicalToCanonicalTheta
open ShtukaTheory.Abelian Matrix Complex
open AppellHumbert₂ (E Period lat Theta fac)
open TorusParameterExistence
open scoped Real MatrixOrder

variable {g n d : ℕ}

theorem exists_root {τ : sym g} (hτ : τ ∈ siegel g) :
    ∃ C : Matrix (Fin g) (Fin g) ℝ, Cᵀ * C * (of fun i j => (τ.1 i j).im) = 1 := by
  have h : (of fun i j => (τ.1 i j).im : Matrix (Fin g) (Fin g) ℝ).PosDef := by
    refine .of_dotProduct_mulVec_pos ?_ fun a ha => ?_
    · ext i j
      simp [τ.2 i j]
    · simpa [dotProduct, mulVec, Finset.mul_sum, mul_assoc] using hτ a ha
  obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.inv.posSemidef.nonneg
  refine ⟨C, ?_⟩
  rw [← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose, ← hC]
  exact nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 h.isUnit)

theorem exists_coord {τ : sym g} (hτ : τ ∈ siegel g) : ∃ L : (Fin g → ℂ) ≃L[ℂ] E g,
    ∀ (z : Fin g → ℂ) (j), inner ℂ (L fun i => (τ.1 i j).im) (L z) = z j := by
  obtain ⟨C, hC⟩ := exists_root hτ
  let f : (Fin g → ℂ) →ₗ[ℂ] E g := (WithLp.linearEquiv 2 ℂ (Fin g → ℂ)).symm.toLinearMap ∘ₗ (C.map (↑)).mulVecLin
  have key (z : Fin g → ℂ) (j) : inner ℂ (f fun i => (τ.1 i j).im) (f z) = z j := by
    have h (k) : ∑ i, ∑ l, (C i k : ℂ) * (C i l * (τ.1 l j).im) = if k = j then 1 else 0 := by
      have := congrArg ((↑) : ℝ → ℂ) (congrFun (congrFun hC k) j)
      rw [Matrix.mul_assoc] at this
      simpa [mul_apply, one_apply, Finset.mul_sum, apply_ite ((↑) : ℝ → ℂ)] using this
    calc inner ℂ (f fun i => (τ.1 i j).im) (f z) = ∑ i, (∑ k, (C i k : ℂ) * z k) * ∑ l, (C i l : ℂ) * (τ.1 l j).im := by
          simp [f, PiLp.inner_apply, mulVec, dotProduct]
      _ = ∑ k, z k * ∑ i, ∑ l, (C i k : ℂ) * (C i l * (τ.1 l j).im) := by
          simp only [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.mul_sum]
          ring
      _ = z j := by simp [h]
  have inj : Function.Injective f := (injective_iff_map_eq_zero f).2 fun z hz => funext fun j => by
    rw [← key z j, hz, inner_zero_right, Pi.zero_apply]
  exact ⟨(f.linearEquivOfInjective inj (by simp)).toContinuousLinearEquiv, key⟩

theorem fac_add (d : ℕ) (w w' : E g) : ∃ κ : ℂ, ‖κ‖ = 1 ∧
    ∀ v, fac ((d : ℂ) • 1) w (v + w') * fac ((d : ℂ) • 1) w' v = κ * fac ((d : ℂ) • 1) (w + w') v := by
  refine ⟨exp ((π * d * (inner ℂ w w').im : ℝ) * I), norm_exp_ofReal_mul_I _, fun v => ?_⟩
  have h := Complex.sub_conj (inner ℂ w w')
  rw [inner_conj_symm] at h
  simp only [AppellHumbert₂.CountAux.fac_eq, ← Complex.exp_add, inner_add_left, inner_add_right]
  congr 1
  push_cast at h ⊢
  linear_combination (π * d / 2 : ℂ) * h

def shifts (d : ℕ) {ι : Type} (θ : E g → ι → ℂ) : AddSubgroup (E g) where
  carrier := {w | ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ v i, θ (v + w) i = c * fac ((d : ℂ) • 1) w v * θ v i}
  zero_mem' := ⟨1, norm_one, fun v i => by simp [AppellHumbert₂.CountAux.fac_eq]⟩
  add_mem' := by
    rintro w w' ⟨c, hc, h⟩ ⟨c', hc', h'⟩
    obtain ⟨κ, hκ, e⟩ := fac_add d w w'
    refine ⟨c * c' * κ, by simp [hc, hc', hκ], fun v i => ?_⟩
    rw [show v + (w + w') = v + w' + w by abel, h, h']
    linear_combination c * c' * θ v i * e v
  neg_mem' := by
    rintro w ⟨c, hc, h⟩
    obtain ⟨κ, hκ, e⟩ := fac_add d w (-w)
    have ne : c * κ ≠ 0 := norm_ne_zero_iff.1 (by simp [hc, hκ])
    refine ⟨(c * κ)⁻¹, by simp [hc, hκ], fun v i => ?_⟩
    have h1 := h (v + -w) i
    have h2 := e v
    have h3 : fac ((d : ℂ) • 1) (0 : E g) v = 1 := by simp [AppellHumbert₂.CountAux.fac_eq]
    rw [neg_add_cancel_right] at h1
    rw [add_neg_cancel, h3] at h2
    rw [mul_assoc, eq_inv_mul_iff_mul_eq₀ ne, h1]
    linear_combination -(c * θ (v + -w) i) * h2

def periodPointLinearMap (τ : sym g) : (HomologyBasisIndex g → ℝ) →ₗ[ℝ] Fin g → ℂ where
  toFun := pos τ
  map_add' a b := by
    funext i
    simp only [pos, Pi.add_apply, ofReal_add, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' c a := by
    funext i
    simp only [pos, Pi.smul_apply, smul_eq_mul, ofReal_mul, RingHom.id_apply, real_smul, mul_add, Finset.mul_sum,
      mul_left_comm]

theorem isClassicalThetaFunction_Pz {m : Par g n d} (h : ∀ c, IsClassicalThetaFunction d m.1 m.2.1 fun z => classicalThetaSeries d c m.1 (z + m.2.1)) (i) :
    IsClassicalThetaFunction d m.1 m.2.1 fun z => ProjectiveMapComplex m z i := by
  refine ⟨?_, fun j z => ?_, fun j z => ?_⟩
  · exact Differentiable.fun_sum fun c _ => (h c).diff.const_mul _
  · exact Finset.sum_congr rfl fun c _ => congrArg _ ((h c).one j z)
  · simp only [ProjectiveMapComplex, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    linear_combination m.2.2 i c * (h c).tau j z

theorem exists_frame (hS : StSeries) (hB : StBasis) (hP : StPeriod) (hd : 0 < d) {m : Par g n d} (hm : Good m)
    (hi : ∀ z w, Same (ProjectiveMapComplex m z) (ProjectiveMapComplex m w) ↔ ∃ a : HomologyBasisIndex g → ℤ, z = w + pos m.1 fun i => a i)
    (ht : ∀ z v (c : ℂ), fderiv ℂ (ProjectiveMapComplex m) z v = c • ProjectiveMapComplex m z → v = 0) : ∃ F : Frame g n d, F.Realises m 1 := by
  obtain ⟨L, hL⟩ := exists_coord hm.1
  have std : Std fun a => L (pos m.1 a) := ((hP g).2 m.1 L hm.1).2 hL
  have bij : Function.Bijective (periodPointLinearMap m.1) := (((hS g).2.2 d (fun _ => ⟨0, hd⟩) hd).2 m.1 hm.1).1
  have cl := isClassicalThetaFunction_Pz fun c => (((hS g).2.2 d c hd).2 m.1 hm.1).2 m.2.1
  obtain ⟨b, hb⟩ : ∃ b, pos m.1 b = m.2.1 := bij.2 _
  let Ω : Period g := (LinearEquiv.ofBijective _ bij).trans (L.toLinearEquiv.restrictScalars ℝ)
  have hΩ (a) : Ω a = L (pos m.1 a) := rfl
  have hchg : chg Ω 1 = fun a => L (pos m.1 a) := funext fun a => by
    rw [chg, intMat, Matrix.map_one _ Int.cast_zero Int.cast_one, one_mulVec, hΩ]
  have φd := factor_diff L d b
  have φn := factor_ne L d b
  have fr := fac_factor_inr (d := d) std b
  have fl := fac_factor_inl (d := d) std b
  generalize factor L d b = φ at φd φn fr fl
  have Pd : Differentiable ℂ (ProjectiveMapComplex m) := differentiable_pi.2 fun i => (cl i).diff
  have Pn (z) : ProjectiveMapComplex m z ≠ 0 := ((hi z z).2 ⟨0, by funext i; simp [pos]⟩).1
  obtain ⟨θ, θd, hθ⟩ : ∃ θ : E g → Fin (n + 1) → ℂ, Differentiable ℂ θ ∧ ∀ z, ProjectiveMapComplex m z = φ z • θ (L z) :=
    ⟨(fun z => (φ z)⁻¹ • ProjectiveMapComplex m z) ∘ L.symm, ((φd.inv φn).smul Pd).comp L.symm.differentiable, fun z => by
      simp [smul_smul, φn z]⟩
  have hθ' (z i) : ProjectiveMapComplex m z i = φ z * θ (L z) i := congrFun (hθ z) i
  have gen (s : HomologyBasisIndex g) : Ω (Pi.single s 1) ∈ shifts d θ := by
    rw [hΩ]
    rcases s with k | k
    · refine ⟨exp (-(2 * π * I * d * b (.inr k))), by simp [norm_exp], fun v i => ?_⟩
      obtain ⟨z, rfl⟩ := L.surjective v
      have h := (cl i).tau k z
      rw [hθ', hθ', ← hb] at h
      rw [pos_inl, ← map_add]
      apply mul_right_cancel₀ (φn (z + m.1.1 k))
      linear_combination h - θ (L z) i * fl k z
    · refine ⟨exp (2 * π * I * d * b (.inl k)), by simp [norm_exp], fun v i => ?_⟩
      obtain ⟨z, rfl⟩ := L.surjective v
      have h := (cl i).one k z
      rw [hθ', hθ'] at h
      rw [pos_inr, ← map_add]
      apply mul_right_cancel₀ (φn (z + Pi.single k 1))
      linear_combination h - θ (L z) i * fr k z
  have all (a : HomologyBasisIndex g → ℤ) : lat Ω a ∈ shifts d θ := by
    have : lat Ω a = ∑ s, a s • Ω (Pi.single s 1) := by
      simp only [← map_zsmul, ← map_sum, lat]
      congr 1
      funext i
      rw [Finset.sum_apply]
      simp [Pi.single_apply]
    rw [this]
    exact sum_mem fun s _ => zsmul_mem (gen s) _
  choose χ hχ sh using all
  have θn (v) : θ v ≠ 0 := fun h => by
    obtain ⟨z, rfl⟩ := L.surjective v
    exact Pn z (by rw [hθ, h, smul_zero])
  refine ⟨⟨Ω, χ, θ, ⟨J (Fin g) ℤ, SymplecticGroup.det_eq_one (SymplecticGroup.J_mem _ _), fun a a' => ?_⟩, hχ,
    fun i => ⟨differentiable_pi.1 θd i, fun a v => sh a v i⟩, θn, ?_, fun a a' h => ?_, fun v w c h => ?_⟩,
    hm, isUnit_one, ⟨hchg ▸ std, L, congrFun hchg⟩, fun a => ⟨Pn _, φ (pos m.1 a), ?_⟩⟩
  · rw [show intMat ℝ (J (Fin g) ℤ) = J (Fin g) ℝ from map_J _ (Int.castRingHom ℝ)]
    exact std a a'
  · have h1 := hm.2
    have h2 := (hB g d m.1 m.2.1 hd hm.1).1
    rw [Fintype.linearIndependent_iff] at h1 h2 ⊢
    refine fun c hc => h1 c (funext (h2 _ (funext fun z => ?_)))
    have h3 : ∑ i, c i * ProjectiveMapComplex m z i = 0 := by
      have := congrFun hc (L z)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
      simp only [hθ', mul_left_comm (c _), ← Finset.mul_sum, this, mul_zero]
    simp only [ProjectiveMapComplex, Finset.mul_sum] at h3
    rw [Finset.sum_comm] at h3
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Finset.sum_mul, mul_assoc] using h3
  · obtain ⟨-, c, hc⟩ := h
    obtain ⟨k, hk⟩ := (hi (pos m.1 a) (pos m.1 a')).1 ⟨Pn _, φ (pos m.1 a) * c * (φ (pos m.1 a'))⁻¹, by
      rw [hθ, hθ, ← hΩ, ← hΩ, hc, smul_smul, smul_smul, inv_mul_cancel_right₀ (φn _)]⟩
    have : a = a' + fun i => (k i : ℝ) := bij.1 (by rw [map_add]; exact hk)
    exact fun i => ⟨k i, by rw [this]; simp⟩
  · obtain ⟨z, rfl⟩ := L.surjective v
    obtain ⟨y, rfl⟩ := L.surjective w
    have h1 := ((φd z).hasFDerivAt.smul ((θd (L z)).hasFDerivAt.comp z L.hasFDerivAt)).fderiv
    rw [show φ • θ ∘ L = ProjectiveMapComplex m from funext fun z => (hθ z).symm] at h1
    rw [ht z y (c + fderiv ℂ φ z y * (φ z)⁻¹) ?_, map_zero]
    rw [h1, hθ, smul_smul, add_mul, inv_mul_cancel_right₀ (φn z), add_smul]
    simp [h, smul_smul, mul_comm]
  · change ProjectiveMapComplex m _ = _ • θ (chg Ω 1 a)
    rw [hchg, hθ]

end AbelianMotives.ClassicalResults₂.SiegelFamily.ClassicalToCanonicalTheta
