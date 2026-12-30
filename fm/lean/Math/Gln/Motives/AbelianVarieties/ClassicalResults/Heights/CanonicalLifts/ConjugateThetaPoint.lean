import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalLifts.ConjugateThetaPointDefs
import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalThetaHeight.AutomorphismAction
import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalThetaHeight.ThetaTuplesWeilPairing
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.ComplexMultiplication.TorusTorsion
import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamily.ParameterOfTorus

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.CanonicalLiftHeight
open ShtukaTheory.Abelian Matrix
open AppellHumbert₂ (E Period lat fac)
open ComplexMultiplication (Mx Tor cls act Carries)
open SiegelFamily (sym siegel pos classicalThetaSeries IsClassicalThetaFunction Pt ProjectiveMapComplex Frame Frames Pts Equations HasPeriod chg spec)
open SiegelFamily.EmbeddedTorusParameter (periodRealLinearMap)
open CanonicalThetaHeight.FrameAux (translate auto same_translate fac_ne)
open CanonicalThetaHeight.AutActionOnTori (cl cl_eq same_cl)

namespace ConjugateThetaPoint
variable {g n d : ℕ}

def moved (F : Frame g n d) (y : E g) : Frame g n d where
  Ω := F.Ω
  χ := _
  θ := translate d y F.θ
  principal := F.principal
  norm := ((auto F).translate y).norm
  theta := ((auto F).translate y).theta
  ne z := (same_translate F y z).1
  indep := CanonicalThetaHeight.FrameAux.Indep.translate F.indep y
  inj a b h := by
    have k := (same_cl F).1 (((same_translate F y _).symm.trans h).trans (same_translate F y _))
    rw [map_add, map_add, add_left_inj] at k
    exact F.inj a b ((same_cl F).2 k)
  projectiveImmersion₂ z v c h := by
    have h1 : Differentiable ℂ fun z => (fac ((d : ℂ) • 1) y z)⁻¹ := by
      have h0 : Differentiable ℂ fun z => fac ((d : ℂ) • 1) y z := by
        simp only [AppellHumbert₂.CountAux.fac_eq]
        exact (((innerSL ℂ y).differentiable.const_mul _).add_const _).cexp
      exact h0.inv (fac_ne y)
    have h2 : Differentiable ℂ F.θ := differentiable_pi.2 fun i => (F.theta i).diff
    have h3 : HasFDerivAt (fun z => F.θ (z + y)) (fderiv ℂ F.θ (z + y)) z :=
      (hasFDerivAt_comp_add_right y).2 (h2 _).hasFDerivAt
    have h4 : HasFDerivAt (translate d y F.θ) _ z := (h1 z).hasFDerivAt.smul h3
    rw [h4.fderiv, CanonicalThetaHeight.FrameAux.translate] at h
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply] at h
    have ne := fac_ne (d := d) y z
    refine F.projectiveImmersion₂ (z + y) v (c - fac ((d : ℂ) • 1) y z * fderiv ℂ (fun z => (fac ((d : ℂ) • 1) y z)⁻¹) z v) ?_
    rw [sub_smul, eq_sub_iff_add_eq, ← smul_inv_smul₀ ne (c • _), smul_comm _ c, ← h, smul_add, smul_inv_smul₀ ne, mul_smul]

theorem period_unique (pe : SiegelFamily.StPeriod) {Ω : Period g} {T : Mx g ℤ} {τ τ' : sym g} (h : HasPeriod (chg Ω T) τ)
    (h' : HasPeriod (chg Ω T) τ') : τ = τ' := by
  obtain ⟨per, hp⟩ := (pe g).1
  have := (hp (LinearMap.toContinuousLinearMap (Ω.toLinearMap ∘ₗ (intMat ℝ T).mulVecLin)) h.1).2.2.2
  exact (this τ h).trans (this τ' h').symm

theorem exists_frac (a : HomologyBasisIndex g → ℚ) : ∃ N y, 0 < N ∧ a = frac N y := by
  refine ⟨∏ i, (a i).den, fun i => (a i).num * ∏ j ∈ Finset.univ.erase i, ((a j).den : ℤ),
    Finset.prod_pos fun i _ => (a i).den_pos, funext fun i => ?_⟩
  have : (∏ j ∈ Finset.univ.erase i, ((a j).den : ℚ)) ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => by simp
  rw [frac, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  push_cast
  rw [mul_div_mul_right _ _ this, Rat.num_div_den]

theorem eval_of_same {D : ℕ} {F : Frame g n d} {p} (hp : p ∈ F.van D) {P w} (h : Same P (F.θ w)) : MvPolynomial.eval P p = 0 := by
  obtain ⟨-, c, rfl⟩ := h
  have h0 : MvPolynomial.eval (F.θ w) p = 0 := hp.2 _ ⟨w, rfl⟩
  have h1 : p.IsHomogeneous D := hp.1
  rw [MvPolynomial.eval_eq'] at h0 ⊢
  rw [← mul_zero (c ^ D), ← h0, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have : ∑ i, s i = D := by
    rw [← h1 (MvPolynomial.mem_support_iff.1 hs), ← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
    rfl
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, this]
  ring

theorem chg_frac (Ω : Period g) (T : Mx g ℤ) (N : ℕ) (y : HomologyBasisIndex g → ℤ) :
    chg Ω T (toR (frac N y)) = Ω fun i => (frac N (T *ᵥ y) i : ℝ) := by
  rw [chg]
  congr 1
  exact (ComplexMultiplication.HConjTor.cast_mulVec T _).symm.trans
    (congrArg (fun (a : HomologyBasisIndex g → ℚ) i => (a i : ℝ)) (ComplexMultiplication.HConjTor.mulVec_div ℚ T y N))
end ConjugateThetaPoint
open ConjugateThetaPoint

theorem canonicalLiftHeightComparison_of_conjugate (se : SiegelFamily.StSeries) (nb : SiegelFamily.StNoBase) (pe : SiegelFamily.StPeriod) (re : SiegelFamily.StRealise) (ho : SiegelFamily.StHom) (ca : LCarry) (on : ConjugationMatrixInvertibleMod) :
    CanonicalLiftComparisonStatement := by
  intro g X Φ Q A z σ κ T τ τ' u hz car per mk
  have hz' : X.IsPointOfBase (σ ∘ z) := fun f hf => by
    have := congrArg (fun φ => φ f) (MvPolynomial.comp_aeval z σ.toRingHom.toRatAlgHom)
    simp only [AlgHom.comp_apply, hz f hf, map_zero] at this
    exact this.symm
  obtain ⟨t, ht, add, -⟩ := A.1 σ ⟨z, hz⟩ ⟨σ ∘ z, hz'⟩ rfl
  have e := Φ.period ⟨z, hz⟩
  have e' := Φ.period ⟨σ ∘ z, hz'⟩
  have th := Φ.theta ⟨z, hz⟩
  have th' := Φ.theta ⟨σ ∘ z, hz'⟩
  have sp := Q.span ⟨σ ∘ z, hz'⟩
  have pts := Q.points ⟨σ ∘ z, hz'⟩
  generalize Φ.fr ⟨z, hz⟩ = F at ht e th
  generalize Φ.fr ⟨σ ∘ z, hz'⟩ = F' at ht add e' th' sp pts
  dsimp only at e e' th th' sp pts
  have hp : HasPeriod (chg F.Ω T) τ := e ▸ per.2
  obtain ⟨⟨τ₀, u₀, γ⟩, b, ⟨good, -, hp₀, pt⟩, -, hb, -⟩ := re g _ 3 F T (by norm_num) per.1 hp.1
  obtain rfl : τ = τ₀ := period_unique pe hp hp₀
  obtain rfl : u₀ = pos τ b := hb
  obtain ⟨γ', ind, carry⟩ := ca g _ 3 σ τ τ' u γ Φ.two Φ.card mk good.2
  have good' : SiegelFamily.Good ((τ', 0, γ') : SiegelFamily.Par g X.n 3) := ⟨mk.tgt, ind⟩
  have k1 (a) : Same (Pt (τ, 0, γ) a) (F.θ (chg F.Ω T a + chg F.Ω T (-b))) := by
    have h1 : chg F.Ω T a + chg F.Ω T (-b) = chg F.Ω T (a - b) := by
      rw [chg, chg, chg, ← map_add, ← mulVec_add, sub_eq_add_neg]
    have h2 : pos τ a + 0 = pos τ (a - b) + pos τ b := by
      change periodRealLinearMap τ a + 0 = periodRealLinearMap τ (a - b) + periodRealLinearMap τ b
      rw [← map_add, sub_add_cancel, add_zero]
    have h3 : Pt (τ, 0, γ) a = Pt (τ, pos τ b, γ) (a - b) := funext fun i => by simp only [Pt, ProjectiveMapComplex, h2]
    rw [h1, h3]
    exact pt _
  generalize chg F.Ω T (-b) = y₀ at k1
  have k2 (N y) (hN : 0 < N) : Same (Pt (τ', 0, γ') (toR (frac N (u N *ᵥ y)))) (F'.θ (t (chg F.Ω T (toR (frac N y))) + t y₀)) :=
    (((carry N y hN).symm.trans ((k1 _).map σ.toRingHom)).trans (ht _)).trans ((same_cl F').2 (cl_eq.2 (add _ _)))
  have hcl (c) : IsClassicalThetaFunction 3 τ' 0 fun z => classicalThetaSeries 3 c τ' (z + 0) := (((se g).2.2 3 c (by norm_num)).2 τ' mk.tgt).2 _
  have hne := nb g _ 3 (τ', 0, γ') Φ.two Φ.card good'
  have int (a) (w : HomologyBasisIndex g → ℤ) : Same (Pt (τ', 0, γ') (a + fun i => (w i : ℝ))) (Pt (τ', 0, γ') a) := by
    choose p hp using SiegelFamily.EmbeddedTorusParameter.Pz_add_gen (m := (τ', 0, γ')) hcl
    have : pos τ' (fun i => w i) ∈ SiegelFamily.EmbeddedTorusParameter.periods (ProjectiveMapComplex (τ', 0, γ')) hne := by
      rw [SiegelFamily.EmbeddedTorusParameter.pos_int]
      exact sum_mem fun k _ => zsmul_mem (show SiegelFamily.EmbeddedTorusParameter.gen τ' k ∈ SiegelFamily.EmbeddedTorusParameter.periods _ hne from fun z => ⟨_, hp k z⟩) _
    refine ⟨hne _, ?_⟩
    change ∃ c : ℂ, ProjectiveMapComplex _ (periodRealLinearMap τ' _) = _
    rw [map_add]
    exact this _
  have k3 (a) : ∃ w, Same (Pt (τ', 0, γ') a) (F'.θ w) := by
    refine pts _ (hne _) fun j => ?_
    have mem : spec (σ ∘ z) (Q.eqs j) ∈ F'.van Q.D := sp ▸ Submodule.subset_span ⟨j, rfl⟩
    have cont : Continuous (Pt (τ', 0, γ')) :=
      (SiegelFamily.EmbeddedTorusParameter.differentiable_Pz (m := (τ', 0, γ')) hcl).continuous.comp (periodRealLinearMap τ').continuous_of_finiteDimensional
    refine (DenseRange.piMap fun _ : HomologyBasisIndex g => Rat.denseRange_cast (𝕜 := ℝ)).induction_on a
      (isClosed_eq ((MvPolynomial.continuous_eval _).comp cont) continuous_const) fun a => ?_
    obtain ⟨N, y', hN, rfl⟩ := exists_frac a
    obtain ⟨y, w, rfl⟩ := on g σ τ τ' u N y' mk hN
    have : Pi.map (fun _ => Rat.cast) (frac N (u N *ᵥ y + N • w)) = toR (frac N (u N *ᵥ y)) + fun i => (w i : ℝ) := by
      funext i
      have : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
      simp only [Pi.map_apply, frac, toR, Pi.add_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
      push_cast
      field_simp
    rw [this]
    exact eval_of_same mem ((int _ w).trans (k2 N y hN))
  have t0 : cl F'.Ω (t 0) = 0 := by
    have := cl_eq.2 (add 0 0)
    rwa [add_zero, map_add, left_eq_add] at this
  have z0 : toR (frac 1 (0 : HomologyBasisIndex g → ℤ)) = 0 := funext fun i => by simp [toR, frac]
  obtain ⟨T', -, unit, hp', pt'⟩ := ho g _ 3 (moved F' (t y₀)) (τ', 0, γ') (by norm_num) good'
    (fun a => (k3 a).elim fun w h => ⟨w - t y₀, h.trans (by
      have := (same_translate F' (t y₀) (w - t y₀)).symm
      rwa [sub_add_cancel] at this)⟩) (by
      have := k2 1 0 one_pos
      rw [mulVec_zero, z0, chg, mulVec_zero, map_zero] at this
      refine this.trans (Same.trans ((same_cl F').2 ?_) (same_translate F' (t y₀) 0).symm)
      rw [map_add, t0, zero_add, zero_add])
  refine ⟨T', ⟨unit, e' ▸ hp'⟩, fun N s hN hs => ?_⟩
  obtain ⟨y, rfl⟩ := ComplexMultiplication.HConjTor.exists_fr hN hs
  rw [ComplexMultiplication.HConjTor.act_fr, ComplexMultiplication.HConjTor.act_fr]
  obtain ⟨c, hc⟩ := ComplexMultiplication.HConjTor.cls_surjective (κ (cls (frac N (T *ᵥ y))))
  have h1 := (same_cl F').1 (((k2 N y hN).symm.trans (pt' _)).trans (same_translate F' (t y₀) _))
  rw [map_add, map_add, add_left_inj, chg_frac] at h1
  change _ = cl F'.Ω (chg F'.Ω T' _) at h1
  rw [chg_frac, mulVec_mulVec] at h1
  have h2 : Same (F'.θ (F'.Ω fun i => c i)) (F'.θ (t (F.Ω fun i => (frac N (T *ᵥ y) i : ℝ)))) := by
    rw [e, e']
    exact (((th' _).symm.trans (car _ _ hc.symm).symm).trans ((th _).map σ.toRingHom)).trans (ht _)
  exact hc.symm.trans ((ComplexMultiplication.HConjTor.cls_eq_iff_real _ _).2 (F'.inj _ _ (h2.trans ((same_cl F').2 h1))))

end AbelianMotives.ClassicalResults₂.CanonicalLiftHeight
