import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamily.ThetaTransformationLemmas

noncomputable section
namespace AbelianMotives.ClassicalResults₂.SiegelFamily
open ShtukaTheory.Abelian Matrix Complex Filter Topology TransportA
open scoped Real

namespace Transport

variable {g n d : ℕ}

theorem blocks (s : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ)
    (h : ∀ a b : HomologyBasisIndex g → ℝ, intMat ℝ s *ᵥ a ⬝ᵥ J (Fin g) ℝ *ᵥ intMat ℝ s *ᵥ b = a ⬝ᵥ J (Fin g) ℝ *ᵥ b) :
    ∃ A B C D, Symp A B C D ∧ ∀ (τ : sym g) a,
      pos τ (intMat ℝ s *ᵥ a) = (mat τ * A + C) *ᵥ lo a + (mat τ * B + D) *ᵥ hi a := by
  have hR : (intMat ℝ s)ᵀ * J (Fin g) ℝ * intMat ℝ s = J (Fin g) ℝ := by
    have e (a b : HomologyBasisIndex g → ℝ) : a ⬝ᵥ ((intMat ℝ s)ᵀ * J (Fin g) ℝ * intMat ℝ s) *ᵥ b = a ⬝ᵥ J (Fin g) ℝ *ᵥ b := by
      rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, h]
    ext x y
    simpa using e (Pi.single x 1) (Pi.single y 1)
  have hS : (intMat ℝ s).map ofRealHom = intMat ℂ s := by
    ext x y
    simp
  have hC : (intMat ℂ s)ᵀ * J (Fin g) ℂ * intMat ℂ s = J (Fin g) ℂ := by
    have e := congrArg (fun M => M.map ofRealHom) hR
    simpa only [Matrix.map_mul, transpose_map, hS, map_J] using e
  have e (a b : HomologyBasisIndex g → ℂ) : intMat ℂ s *ᵥ a ⬝ᵥ J (Fin g) ℂ *ᵥ intMat ℂ s *ᵥ b = a ⬝ᵥ J (Fin g) ℂ *ᵥ b := by
    conv_rhs => rw [← hC, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  rw [← fromBlocks_toBlocks (intMat ℂ s), J] at e
  refine ⟨(intMat ℂ s).toBlocks₁₁, (intMat ℂ s).toBlocks₁₂, (intMat ℂ s).toBlocks₂₁, (intMat ℂ s).toBlocks₂₂,
    ⟨fun j i => ⟨s (.inl i) (.inl j), by rw [mulVec_single_one]; rfl⟩,
      fun j i => ⟨s (.inl i) (.inr j), by rw [mulVec_single_one]; rfl⟩,
      fun j i => ⟨s (.inr i) (.inl j), by rw [mulVec_single_one]; rfl⟩,
      fun j i => ⟨s (.inr i) (.inr j), by rw [mulVec_single_one]; rfl⟩, fun v w => ?_, fun v w => ?_, fun v w => ?_⟩,
    fun τ a => ?_⟩
  · have e1 := e (Sum.elim v 0) (Sum.elim w 0)
    simp only [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, mulVec_zero, zero_mulVec, neg_mulVec, one_mulVec,
      add_zero, zero_add, sumElim_dotProduct_sumElim, dotProduct_neg, dotProduct_zero, zero_dotProduct] at e1
    linear_combination -e1 + dotProduct_comm ((intMat ℂ s).toBlocks₂₁ *ᵥ v) ((intMat ℂ s).toBlocks₁₁ *ᵥ w)
  · have e1 := e (Sum.elim 0 v) (Sum.elim 0 w)
    simp only [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, mulVec_zero, zero_mulVec, neg_mulVec, one_mulVec,
      add_zero, zero_add, sumElim_dotProduct_sumElim, dotProduct_neg, dotProduct_zero, zero_dotProduct, neg_zero] at e1
    linear_combination -e1 + dotProduct_comm ((intMat ℂ s).toBlocks₂₂ *ᵥ v) ((intMat ℂ s).toBlocks₁₂ *ᵥ w)
  · have e1 := e (Sum.elim v 0) (Sum.elim 0 w)
    simp only [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, mulVec_zero, zero_mulVec, neg_mulVec, one_mulVec,
      add_zero, zero_add, sumElim_dotProduct_sumElim, dotProduct_neg, dotProduct_zero] at e1
    linear_combination -e1 + dotProduct_comm ((intMat ℂ s).toBlocks₂₁ *ᵥ v) ((intMat ℂ s).toBlocks₁₂ *ᵥ w)
  · have e1 : lo (intMat ℝ s *ᵥ a) = (intMat ℂ s).toBlocks₁₁ *ᵥ lo a + (intMat ℂ s).toBlocks₁₂ *ᵥ hi a := by
      ext i
      simp [lo, hi, mulVec, dotProduct, toBlocks₁₁, toBlocks₁₂]
    have e2 : hi (intMat ℝ s *ᵥ a) = (intMat ℂ s).toBlocks₂₁ *ᵥ lo a + (intMat ℂ s).toBlocks₂₂ *ᵥ hi a := by
      ext i
      simp [lo, hi, mulVec, dotProduct, toBlocks₂₁, toBlocks₂₂]
    rw [pos_eq, e1, e2]
    simp only [mulVec_add, add_mulVec, mulVec_mulVec]
    abel

theorem matrix_of {τ : sym g} {N M : Matrix (Fin g) (Fin g) ℂ} (K : (Fin g → ℂ) ≃L[ℂ] (Fin g → ℂ))
    (h : ∀ a, N *ᵥ lo a + M *ᵥ hi a = K (pos τ a)) : M.det ≠ 0 ∧ M * mat τ = N := by
  have l1 (j : Fin g) : lo (Pi.single (.inl j) 1) = Pi.single j 1 := by
    ext i
    simp [lo, Pi.single_apply, apply_ite]
  have l2 (j : Fin g) : lo (Pi.single (.inr j) 1) = 0 := by
    ext i
    simp [lo]
  have l3 (j : Fin g) : hi (Pi.single (.inl j) 1) = 0 := by
    ext i
    simp [hi]
  have l4 (j : Fin g) : hi (Pi.single (.inr j) 1) = Pi.single j 1 := by
    ext i
    simp [hi, Pi.single_apply, apply_ite]
  have hK : M.mulVecLin = K.toLinearEquiv.toLinearMap := by
    refine (Pi.basisFun ℂ (Fin g)).ext fun j => ?_
    have e := h (Pi.single (.inr j) 1)
    rw [pos_eq, l2, l4, mulVec_zero, mulVec_zero, zero_add, zero_add] at e
    rw [Pi.basisFun_apply]
    exact e
  replace hK (z) : M *ᵥ z = K z := LinearMap.congr_fun hK z
  refine ⟨((isUnit_iff_isUnit_det _).1 (mulVec_injective_iff_isUnit.1 fun z w hzw => K.injective ?_)).ne_zero, ?_⟩
  · rw [← hK, ← hK, hzw]
  · ext i j
    have e := h (Pi.single (.inl j) 1)
    rw [pos_eq, l1, l3, mulVec_zero, add_zero, add_zero, ← hK, mulVec_mulVec, mulVec_single_one, mulVec_single_one] at e
    exact (congrFun e i).symm

def symPart (X : Matrix (Fin g) (Fin g) ℂ) : sym g :=
  ⟨fun i j => (X i j + X j i) / 2, fun _ _ => congrArg (· / 2) (add_comm _ _)⟩

theorem continuous_symPart : Continuous (symPart : Matrix (Fin g) (Fin g) ℂ → _) :=
  Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun j =>
    ((continuous_id.matrix_elem i j).add (continuous_id.matrix_elem j i)).div_const _) _

theorem mat_symPart {X : Matrix (Fin g) (Fin g) ℂ} (h : ∀ i j, X i j = X j i) : mat (symPart X) = X := by
  ext i j
  change (X i j + X j i) / 2 = _
  rw [h j i, add_self_div_two]

theorem continuous_thetaTransformation (A B D : Matrix (Fin g) (Fin g) ℂ) {X : Type} [TopologicalSpace X]
    {t : X → Matrix (Fin g) (Fin g) ℂ} {u : X → Fin g → ℂ} {r : X → Fin g → Fin g → ℂ} (ht : Continuous t)
    (hu : Continuous u) (hr : Continuous r) : Continuous fun x => transformedTranslation A B D (t x) (u x) (r x) := by
  refine continuous_pi fun j => ?_
  obtain ⟨ρ, hρ, e⟩ : ∃ ρ : X → Fin g → ℂ, Continuous ρ ∧ ∀ x, r x j = ρ x := ⟨_, (continuous_apply j).comp hr, fun _ => rfl⟩
  simp only [transformedTranslation, e]
  fun_prop

theorem isClassicalThetaFunction_Pz_apply (hS : StSeries) (hd : 0 < d) (m : Par g n d) (hm : m.1 ∈ siegel g) (i) : IsClassicalThetaFunction d m.1 m.2.1 fun z => ProjectiveMapComplex m z i := by
  have h (c) := (((hS g).2.2 d c hd).2 _ hm).2 m.2.1
  refine ⟨Differentiable.fun_sum fun c _ => (h c).diff.const_mul _, fun j z => ?_, fun j z => ?_⟩
  · exact Finset.sum_congr rfl fun c _ => congrArg _ ((h c).one j z)
  · simp only [ProjectiveMapComplex, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => (congrArg _ ((h c).tau j z)).trans (mul_left_comm _ _ _)

theorem continuousAt_thetaSeries (hS : StSeries) (hd : 0 < d) {X : Type} [TopologicalSpace X] {x : X} {τ : X → sym g}
    {z : X → Fin g → ℂ} (hτ : ContinuousAt τ x) (hz : ContinuousAt z x) (hx : τ x ∈ siegel g) (c) :
    ContinuousAt (fun y => classicalThetaSeries d c (τ y) (z y)) x :=
  ContinuousAt.comp (f := fun y => (τ y, z y)) (((hS g).2.2 d c hd).1 (τ x, z x) hx).continuousAt (hτ.prodMk hz)

end Transport

open Transport in
theorem transport : AppellHumbertInputs → StSeries → StBasis → StNoBase → StPeriod → StTransport := by
  rintro - hS hB hN - g n d F m m' T T' hd2 hn ⟨hm, -, ⟨hT, L, hL⟩, hP⟩ ⟨hm', ⟨U, rfl⟩, ⟨hT', L', hL'⟩, hP'⟩
  classical
  have hd : 0 < d := by omega
  obtain ⟨s, hs⟩ : ∃ s : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ, ∀ a, chg F.Ω U (intMat ℝ s *ᵥ a) = chg F.Ω T a := by
    refine ⟨U.inv * T, fun a => ?_⟩
    have e : intMat ℝ (U : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ) * intMat ℝ (U.inv * T) = intMat ℝ T := by
      refine (Matrix.map_mul (f := Int.castRingHom ℝ)).symm.trans ?_
      rw [← Matrix.mul_assoc, U.val_inv, Matrix.one_mul]
      rfl
    rw [chg, chg, mulVec_mulVec, e]
  obtain ⟨A, B, C, D, hsp, hpos⟩ := blocks s fun a b => by rw [← hT', hs, hs, hT]
  obtain ⟨hdet, hX⟩ := matrix_of (τ := m.1) (N := mat m'.1 * A + C) (M := mat m'.1 * B + D) (L.trans L'.symm) fun a => by
    rw [← hpos, ContinuousLinearEquiv.trans_apply, ← hL, ← hs, hL', ContinuousLinearEquiv.symm_apply_apply]
  replace hpos (τ' τ : sym g) (h : (mat τ' * B + D) * mat τ = mat τ' * A + C) (a) :
      pos τ' (intMat ℝ s *ᵥ a) = (mat τ' * B + D) *ᵥ pos τ a := by
    rw [hpos, pos_eq, mulVec_add, mulVec_mulVec, h]
  have hsurj := (((hS g).2.2 d (fun _ => ⟨0, hd⟩) hd).2 _ hm.1).1.2
  obtain ⟨b, c, hb, hu, hc⟩ := ratio (P := ProjectiveMapComplex m)
    (R := fun z i => exp (quad B D d (mat m'.1) m'.2.1 z) * ProjectiveMapComplex m' ((mat m'.1 * B + D) *ᵥ z) i) hd hsurj
    (isClassicalThetaFunction_Pz_apply hS hd m hm.1) (fun i => hsp.cl hX (isClassicalThetaFunction_Pz_apply hS hd m' hm'.1 i)) fun z => by
      obtain ⟨a, rfl⟩ := hsurj z
      obtain ⟨h0, k, hk⟩ := hP a
      obtain ⟨h0', k', hk'⟩ := hP' (intMat ℝ s *ᵥ a)
      have hk0 : k' ≠ 0 := by
        rintro rfl
        exact h0' (hk'.trans (zero_smul _ _))
      rw [hs, Pt, hpos _ _ hX] at hk'
      refine ⟨h0, k / (exp (quad B D d (mat m'.1) m'.2.1 (pos m.1 a)) * k'), hk.trans (funext fun i => ?_)⟩
      have := exp_ne_zero (quad B D d (mat m'.1) m'.2.1 (pos m.1 a))
      simp only [hk', Pi.smul_apply, smul_eq_mul]
      field_simp
  have hmat : Continuous fun μ : Par g n d => mat μ.1 := continuous_mat.comp continuous_fst
  have hM : Continuous fun μ : Par g n d => mat μ.1 * B + D := by fun_prop
  have hNc : Continuous fun μ : Par g n d => mat μ.1 * A + C := by fun_prop
  let τ : Par g n d → sym g := fun μ => symPart ((mat μ.1 * B + D)⁻¹ * (mat μ.1 * A + C))
  have hτc : ContinuousAt τ m' := continuous_symPart.continuousAt.comp
    ((continuous_fst.matrix_mul continuous_snd).continuousAt.comp₂
      (ContinuousAt.comp (f := fun μ : Par g n d => mat μ.1 * B + D) (continuousAt_inv hdet) hM.continuousAt)
      hNc.continuousAt)
  have hτ (μ : Par g n d) (h : (mat μ.1 * B + D).det ≠ 0) : (mat μ.1 * B + D) * mat (τ μ) = mat μ.1 * A + C := by
    have e := mul_nonsing_inv_cancel_left _ (mat μ.1 * A + C) (Ne.isUnit h)
    rw [mat_symPart (hsp.symm _ e), e]
  have hτ0 : τ m' = m.1 := by
    have e : mat (τ m') = mat m.1 := by
      rw [← nonsing_inv_mul_cancel_left _ (mat (τ m')) (Ne.isUnit hdet), hτ _ hdet, ← hX,
        nonsing_inv_mul_cancel_left _ _ (Ne.isUnit hdet)]
    exact Subtype.ext e
  let u : Par g n d → Fin g → ℂ := fun μ => transformedTranslation A B D (mat μ.1) μ.2.1 (τ μ).1 + (d : ℂ)⁻¹ • pos (τ μ) b
  have huc : ContinuousAt u m' := by
    have e : Continuous fun p : Par g n d × sym g => transformedTranslation A B D (mat p.1.1) p.1.2.1 p.2.1 + (d : ℂ)⁻¹ • pos p.2 b := by
      have e1 : Continuous fun p : Par g n d × sym g => mat p.1.1 := hmat.comp continuous_fst
      have e2 : Continuous fun p : Par g n d × sym g => mat p.2 := continuous_mat.comp continuous_snd
      exact (continuous_thetaTransformation A B D e1 (by fun_prop) e2).add
        (((e2.matrix_mulVec continuous_const).add continuous_const).const_smul (d : ℂ)⁻¹)
    exact e.continuousAt.comp₂ continuousAt_id hτc
  have hu0 : u m' = m.2.1 := by
    simp only [u, hτ0, hu]
  let G : Par g n d → Fin (n + 1) → (Fin g → ℂ) → ℂ := fun μ i z =>
    c * exp (-(2 * π * I * (lo b ⬝ᵥ z))) * (exp (quad B D d (mat μ.1) μ.2.1 z) * ProjectiveMapComplex μ ((mat μ.1 * B + D) *ᵥ z) i)
  have hGc (i z) : ContinuousAt (fun μ => G μ i z) m' := by
    refine ContinuousAt.const_mul (ContinuousAt.mul (Continuous.continuousAt ?_) ?_) _
    · simp only [quad]
      fun_prop
    · refine tendsto_finsetSum _ fun k _ => ContinuousAt.mul (f := fun μ : Par g n d => μ.2.2 i k) (by fun_prop) ?_
      exact continuousAt_thetaSeries hS hd (z := fun μ : Par g n d => (mat μ.1 * B + D) *ᵥ z + μ.2.1) continuousAt_fst
        (Continuous.continuousAt (by fun_prop)) hm'.1 k
  have hγ (μ : Par g n d) (i) : ∃ k : (Fin g → Fin d) → ℂ, μ.1 ∈ siegel g → τ μ ∈ siegel g → (mat μ.1 * B + D).det ≠ 0 →
      ∀ z, G μ i z = ∑ x, k x * classicalThetaSeries d x (τ μ) (z + u μ) := by
    by_cases h : μ.1 ∈ siegel g ∧ τ μ ∈ siegel g ∧ (mat μ.1 * B + D).det ≠ 0
    · obtain ⟨k, hk⟩ := (hB g d (τ μ) (u μ) hd h.2.1).2 _
        (shift (hsp.cl (hτ μ h.2.2) (isClassicalThetaFunction_Pz_apply hS hd μ h.1 i)) hd hb c)
      exact ⟨k, fun _ _ _ => hk⟩
    · exact ⟨0, fun h1 h2 h3 => (h ⟨h1, h2, h3⟩).elim⟩
  choose γ hγ using hγ
  have hτs : τ m' ∈ siegel g := hτ0 ▸ hm.1
  have ev1 : ∀ᶠ μ in 𝓝 m', μ.1 ∈ siegel g := continuousAt_fst.eventually ((hS g).1.mem_nhds hm'.1)
  have ev2 : ∀ᶠ μ in 𝓝 m', τ μ ∈ siegel g := hτc.eventually ((hS g).1.mem_nhds hτs)
  have ev3 : ∀ᶠ μ in 𝓝 m', (mat μ.1 * B + D).det ≠ 0 := hM.matrix_det.continuousAt.eventually_ne hdet
  have hind := (hB g d (τ m') (u m') hd hτs).1
  have hγc : ContinuousAt γ m' := continuousAt_pi.2 fun i => by
    refine coeff (v := fun μ x z => classicalThetaSeries d x (τ μ) (z + u μ)) (G := fun μ => G μ i) hind
      (fun x z => continuousAt_thetaSeries hS hd hτc (continuousAt_const.add huc) hτs x) (hGc i) ?_
    filter_upwards [ev1, ev2, ev3] with μ h1 h2 h3 using hγ μ i h1 h2 h3
  have hγ0 : γ m' = m.2.2 := by
    funext i x
    refine sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hind (fun x => γ m' i x - m.2.2 i x) (funext fun z => ?_) x)
    have e := (hγ m' i hm'.1 hτs hdet z).symm.trans (hc z i)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib, e, Pi.zero_apply]
    rw [hτ0, hu0, ProjectiveMapComplex, sub_self]
  refine ⟨fun μ => (τ μ, u μ, γ μ), s, hτc.prodMk (huc.prodMk hγc), Prod.ext hτ0 (Prod.ext hu0 hγ0), ?_⟩
  filter_upwards [ev1, ev2, ev3, hγc.eventually (hγ0 ▸ hm.2 : LinearIndependent ℂ (γ m')).eventually] with μ h1 h2 h3 h4
  have hg : Good (τ μ, u μ, γ μ) := ⟨h2, h4⟩
  refine ⟨hg, fun a => ⟨hN g n d _ hd2 hn hg _, c * exp (-(2 * π * I * (lo b ⬝ᵥ pos (τ μ) a))) *
    exp (quad B D d (mat μ.1) μ.2.1 (pos (τ μ) a)), funext fun i => ?_⟩⟩
  rw [Pt, Pt, hpos _ _ (hτ μ h3), Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact (hγ μ i h1 h2 h3 _).symm

end AbelianMotives.ClassicalResults₂.SiegelFamily
