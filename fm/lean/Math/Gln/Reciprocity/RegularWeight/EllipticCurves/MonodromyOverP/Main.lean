import Gln.Reciprocity.RegularWeight.EllipticCurves.MonodromyOverP.BlockTriangularSenPolynomials
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CrystallinePotentialAutomorphy.StrongIrreducibility
import Gln.Reciprocity.RegularWeight.EllipticCurves.MonodromyOverP.CurveProperties
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CrystallinePotentialAutomorphy.StrongIrreducibilityReduction
import Gln.Reciprocity.RegularWeight.FieldTheory.AuxiliaryFields.PadicComplexIsomorphism
import Gln.Reciprocity.RegularWeight.AutomorphicForms.Transfer.AttachedForms
import Gln.Reciprocity.RegularWeight.Assembly.Reciprocity.TotallyRealCharacters
import Gln.Reciprocity.RegularWeight.AutomorphicForms.Transfer.SymmetricPowerStatements
import Gln.Reciprocity.RegularWeight.EllipticCurves.MonodromyOverP.Statements
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.WeightChangeAtP.CrystallineRankTwo
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableFamilies.SymmetricPowerPurity
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Nonpolarised.ModularityTheorems
import Gln.Reciprocity.RegularWeight.EllipticCurves.CMBase.BoundedMatrixGroups
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedPair.SortedMultisets
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Nonpolarised.FrobeniusElement
import Gln.Reciprocity.RegularWeight.EllipticCurves.CMBase.CrystallineLine
import Gln.Reciprocity.RegularWeight.LinearAlgebra.Matrices.UltrametricPerturbation
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.Main
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.ConjugatePlacesInclusion
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistablePeriods.FiniteFieldOfDefinition
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.Filtrations
import Gln.Reciprocity.RegularWeight.EllipticCurves.MonodromyOverP.LocalPairs
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableFamilies.TraceForm
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField

noncomputable section
namespace SemistableCompatibility.I
namespace MultiplicativePlaceElement
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.N DeRhamReciprocity.F StableLineCharacter TateModuleNonzeroMonodromy EllipticBigImage ComplexConjugationCharacter

theorem conj_involution_pow {c g : G} (hc : c * c = 1) (t : ℕ) : (c * g * c) ^ t = c * g ^ t * c := by
  induction t with
  | zero => simp [hc]
  | succ t ih =>
    rw [pow_succ, ih, pow_succ]
    simp only [mul_assoc]
    rw [← mul_assoc c c, hc, one_mul]

theorem existsMultiplicativePlaceElement_of (tX : EllipticTateModule.T.TateModuleExistence) (mZ : TotallyRealModularity.TateModuleNonIntegralJ) (eI : EzI) (hNz : T.CurveMonodromyAwayFromP) : ExistsMultiplicativePlaceElement := by
  intro hPur p _ M _ U W e ρ v χ hL ι N hN hMN
  have ovr := hL.curveCondition.ovr
  have fM := ovr.fd
  obtain ⟨P₀, hP₀U, hp₀⟩ := hL.ne
  have hP₀ := (hL.plc.max P₀ hP₀U)
  obtain ⟨c, hc⟩ := RegularReciprocity.QuadraticExtensionGalois.cc_ex
  have hcc : c * c = 1 := cc_sq hc
  have hcinv : c⁻¹ = c := inv_eq_of_mul_eq_one_right hcc
  have hcK : c ∈ Gal (kp M) := PolarisedDeformation.hu.conj_mem (cc_conj hc)
  have hcM : ∀ g ∈ Gal M, c * g * c ∈ Gal M := by
    intro g hg
    by_cases hcG : c ∈ Gal M
    · exact (Gal M).mul_mem ((Gal M).mul_mem hcG hg) hcG
    · have := PolarisedDeformation.df1.conj_mem hL.fd.1 hcK hcG hg
      rwa [hcinv] at this
  obtain ⟨-, hrep, -, -⟩ := ((tX M W ovr).2.2.2.2 p).2 e ρ hL.tate
  have hom : IsHom (Gal M) (gen (EllipticTateModule.du ρ)) := gen_hom hrep.1 le_rfl
  have chim : ∀ a ∈ Gal M, ∀ b ∈ Gal M, (χ (a * b) : Ql p) = χ a * χ b := by
    intro a ha b hb
    apply smul_left_injective _ hL.nz
    show (χ (a * b) : Ql p) • v = ((χ a : Ql p) * χ b) • v
    rw [← hL.eig _ ((Gal M).mul_mem ha hb), hom a ha b hb, Units.val_mul, ← Matrix.mulVec_mulVec, hL.eig b hb,
      Matrix.mulVec_smul, hL.eig a ha, smul_smul, mul_comm]
  have chipow : ∀ a ∈ Gal M, ∀ t : ℕ, (χ (a ^ t) : Ql p) = (χ a : Ql p) ^ t := by
    intro a ha t
    induction t with
    | zero =>
      have h1 := chim 1 (one_mem _) 1 (one_mem _)
      rw [mul_one] at h1
      rw [pow_zero, pow_zero]
      exact (mul_eq_left₀ (Units.ne_zero _)).1 h1.symm
    | succ t ih => rw [pow_succ, chim _ ((Gal M).pow_mem ha t) _ ha, ih, pow_succ]
  set P₁ := c • P₀ with hP₁def
  have hP₁ : P₁.IsMaximal := LocalLiftingRing.smul_max c hP₀
  have hp₁ : (p : Zb) ∉ P₁ := nat_ne c hp₀
  have hP₀P : c • P₁ = P₀ := by rw [hP₁def, ← mul_smul, hcc, one_smul]
  have j₀ : ¬ TotallyRealModularity.IsJIntegralAt W P₀ := (hL.curveCondition.mul P₀ hP₀).2 hP₀U
  have cU₀ := LineCharacterMultiplicative.lineChar_eq_one_or_neg_one_on_decomposition mZ eI hL hP₀ hp₀ j₀
  by_cases hU1 : P₁ ∈ U
  · have cU₁ := LineCharacterMultiplicative.lineChar_eq_one_or_neg_one_on_decomposition mZ eI hL hP₁ hp₁ ((hL.curveCondition.mul P₁ hP₁).2 hU1)
    haveI : NumberField N := @NumberField.mk _ _ inferInstance hN
    haveI := hP₀
    obtain ⟨φ, hφ⟩ := CharactersWithLocalConditions.exists_frob N P₀
    have φM : φ ∈ Gal M := gal_anti hMN hφ.1
    have φD := EtaleCohomologyTheory.Frob.frob_mem_dec hφ
    have q2 := GaloisComparison.two_le_residueCard₄ hN hP₀
    refine ⟨c, hc, φ, hφ.1, (GaloisComparison.qq N P₀ : ℝ), by exact_mod_cast q2, ?_, ?_, Or.inl ?_⟩
    · rw [LocalLiftingRing.B.eps_frob hP₀ hp₀ hφ]; simp
    · exact norm_sq_eq_one_of_eq_one_or_neg_one (cU₀ φ (Subgroup.mem_inf.2 ⟨φD, φM⟩))
    · exact norm_sq_eq_one_of_eq_one_or_neg_one (cU₁ _ (Subgroup.mem_inf.2 ⟨dec_cc' hcc φD, hcM φ φM⟩))
  · have hnz : ¬ DeRhamReciprocity.F.InertiaImageInfinite M P₁ (EllipticTateModule.du ρ) := fun h =>
      hU1 ((hNz p M U W e ρ hL.fd hL.plc hL.curveCondition hL.tate P₁ hP₁ hp₁).1 h)
    obtain ⟨N', hMN', fN', hpur⟩ := hPur p ι M U W e ρ hL.fd hL.plc hL.curveCondition hL.tate P₁ hP₁ hp₁
    haveI : NumberField N' := @NumberField.mk _ _ inferInstance fN'
    haveI := hP₁
    obtain ⟨φ, hφ⟩ := CharactersWithLocalConditions.exists_frob N' P₁
    have φM : φ ∈ Gal M := gal_anti hMN' hφ.1
    have φD := EtaleCohomologyTheory.Frob.frob_mem_dec hφ
    have q2 := GaloisComparison.two_le_residueCard₄ fN' hP₁
    obtain ⟨i, -, hi, hi0⟩ := hpur φ hφ _ (eig_root (hL.eig φ φM) hL.nz)
    rw [hi0 hnz] at hi
    obtain ⟨t, ht0, ht⟩ := TotallyRealModularity.EllipticConductor.WeilDeligneConductor.WeilDeligneTrivialLFactor.pow_mem_gal hN (c * φ * c)
    have hq1 : (1 : ℝ) < GaloisComparison.qq N' P₁ := by exact_mod_cast q2
    have cφM : c * φ * c ∈ Gal M := hcM φ φM
    refine ⟨c, hc, (c * φ * c) ^ t, ht, (GaloisComparison.qq N' P₁ : ℝ) ^ t, one_lt_pow₀ hq1 ht0, ?_, ?_, Or.inr ?_⟩
    · rw [eps_pow, eps_cc hcc, LocalLiftingRing.B.eps_frob hP₁ hp₁ hφ]; simp
    · refine norm_sq_eq_one_of_eq_one_or_neg_one (cU₀ _ (Subgroup.mem_inf.2 ⟨(Dec P₀).pow_mem ?_ t, (Gal M).pow_mem cφM t⟩))
      exact dec_cc hcc φD
    · have e : c * (c * φ * c) ^ t * c = φ ^ t := by
        rw [conj_involution_pow hcc]; simp only [← mul_assoc, hcc, one_mul]; rw [mul_assoc, hcc, mul_one]
      rw [e, chipow φ φM t, map_pow, norm_pow, ← pow_mul, mul_comm, pow_mul, hi]
      rw [show ((((0 : ℤ) - 1 : ℤ)) : ℝ) = -1 by norm_num, Real.rpow_neg_one, inv_pow]


end MultiplicativePlaceElement
end SemistableCompatibility.I
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField

noncomputable section
namespace SemistableCompatibility.I
namespace EllipticIrreducibility
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.N DeRhamReciprocity.F StableLineCharacter TateModuleNonzeroMonodromy EllipticBigImage

theorem psiEpsS (p : ℕ) [Fact p.Prime] (M : Fld) [NumberField M] (U : Set (Ideal Zb))
    (W : WeierstrassCurve Qb) (e : ℕ → Fin 2 → EllipticTateModule.Pt W) (ρ : Rep 2 ℤ_[p]) (v : Fin 2 → Ql p) (χ : G → (Ql p)ˣ)
    (L : StableLineInCohomology p M U W e ρ v χ) (hdR : ∃ μ : RegularReciprocity.HTw p, RegularReciprocity.Geo .dR M μ (RegularReciprocity.chRep χ)) :
    ∃ (a : ℤ) (N : Fld), FiniteDimensional ℚ N ∧ M ≤ N ∧
      ∀ c, RegularReciprocity.St.IsComplexConjugationElement c → ∀ g ∈ Gal N, (χ g : Ql p) * χ (c * g * c) = eps p g ^ a := by
  obtain ⟨μ, h⟩ := hdR
  exact CharacterComplexConjugation.core RegularReciprocity.basic RegularReciprocity.hodge galoisNotionsComparison_holds M L.fd μ χ h

theorem false_of_char_mul_conj_eq_cyclotomic_zpow (hG : ExistsGoodPlaceElement) (hU : ExistsMultiplicativePlaceElement) (hP : T.EllipticPureOffP) (p : ℕ) [Fact p.Prime] (M : Fld) [NumberField M]
    (U : Set (Ideal Zb)) (W : WeierstrassCurve Qb) (e : ℕ → Fin 2 → EllipticTateModule.Pt W) (ρ : Rep 2 ℤ_[p])
    (v : Fin 2 → Ql p) (χ : G → (Ql p)ˣ) (hL : StableLineInCohomology p M U W e ρ v χ) (a : ℤ) (N : Fld)
    (hN : FiniteDimensional ℚ N) (hMN : M ≤ N)
    (hrel : ∀ c, RegularReciprocity.St.IsComplexConjugationElement c → ∀ g ∈ Gal N, (χ g : Ql p) * χ (c * g * c) = eps p g ^ a) : False := by
  obtain ⟨ι⟩ := PadicComplexIso.io p
  obtain ⟨c, hc, g, hg, Q, hQ, he, h1, h2⟩ := hG hP p M U W e ρ v χ hL ι N hN hMN
  have r1 := IrreducibilityOverBaseField.sq_rel ι _ _ _ a (hrel c hc g hg)
  rw [h1, h2, he] at r1
  have hQ0 : 0 < Q := by linarith
  have ha : a = -1 := by
    have e1 : (Q ^ 2) ^ a = (Q ^ 2) ^ (-1 : ℤ) := by
      rw [← r1, zpow_neg_one, sq, mul_inv]
    exact zpow_right_injective₀ (by positivity) (by nlinarith) e1
  obtain ⟨c', hc', g', hg', Q', hQ', he', h1', h2'⟩ := hU hP p M U W e ρ v χ hL ι N hN hMN
  have r2 := IrreducibilityOverBaseField.sq_rel ι _ _ _ a (hrel c' hc' g' hg')
  rw [h1', he', ha, one_mul, zpow_neg_one] at r2
  have hQ1 : 1 < Q' ^ 2 := by nlinarith
  rcases h2' with h | h
  · rw [h] at r2
    have : (Q' ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hQ1
    linarith
  · rw [h] at r2
    have e2 : Q' = Q' ^ 2 := by
      have hq : Q' ≠ 0 := by positivity
      have := congrArg (·⁻¹) r2; simpa using this
    nlinarith

theorem ellipticBigImage_ezI_holds : EllipticBigImage.EzI := fun p _ _ hP hp _ hg => TotallyRealModularity.FrobeniusRootsBaseChange.cyclotomicCharacter_inertia_eq_one (l := p) hP hp hg

theorem exists_nontrivial_unipotent_dual (p : ℕ) [Fact p.Prime] (M : Fld) [NumberField M] (U : Set (Ideal Zb)) (W : WeierstrassCurve Qb)
    (e : ℕ → Fin 2 → EllipticTateModule.Pt W) (ρ : Rep 2 ℤ_[p]) (hU : IsStableFinitePlaceSet M U) (hne : ∃ P ∈ U, (p : Zb) ∉ P)
    (hW : IsMultiplicativeOrdinaryCurve p M U W) (hρ : EllipticTateModule.Tate M W e ρ) (K' : Fld) (hK' : M ≤ K') (hfd : FiniteDimensional ℚ K') :
    ∃ u ∈ Gal K', (gen (EllipticTateModule.du ρ) u).val ≠ 1 ∧ ((gen (EllipticTateModule.du ρ) u).val - 1) ^ 2 = 0 := by
  obtain ⟨P, hPU, hp⟩ := hne
  have hP := hU.max P hPU
  exact uni TotallyRealModularity.mulZ ellipticBigImage_ezI_holds hW.ovr hρ hP hp (fun t => ((hW.mul P hP).2 hPU) t) K' hK' hfd

theorem irreducible_dual_tateModule (hA : StableLineCharacterIsDeRham) (hG : ExistsGoodPlaceElement) (p : ℕ) [Fact p.Prime] (M : Fld) [NumberField M]
    (U : Set (Ideal Zb)) (W : WeierstrassCurve Qb) (e : ℕ → Fin 2 → EllipticTateModule.Pt W) (ρ : Rep 2 ℤ_[p]) (hM : Fd M)
    (hU : IsStableFinitePlaceSet M U) (hne : ∃ P ∈ U, (p : Zb) ∉ P) (hW : IsMultiplicativeOrdinaryCurve p M U W) (hρ : EllipticTateModule.Tate M W e ρ) :
    Irr (Gal M) (gen (EllipticTateModule.du ρ)) := by
  intro V hV
  by_contra hc
  rw [not_or] at hc
  obtain ⟨u, hu, hu1, hu2⟩ := exists_nontrivial_unipotent_dual p M U W e ρ hU hne hW hρ M le_rfl (DeRhamReciprocity.FieldAndWeightBounds.fd_of hM)
  obtain ⟨P, Q, hPQ, hQP, hQ⟩ := EigenvectorDecomposition.uniq ((gen (EllipticTateModule.du ρ) u).val - 1) (sub_ne_zero.2 hu1) (by rw [← sq]; exact hu2)
  have hVc := hQ V hc.1 hc.2 (fun w hw => by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]; exact V.sub_mem (hV u hu w hw) hw)
  set v : Fin 2 → Ql p := P *ᵥ ![1, 0] with hv
  have hQv : Q *ᵥ v = ![1, 0] := by rw [hv, Matrix.mulVec_mulVec, hQP, Matrix.one_mulVec]
  have vmem : v ∈ V := (hVc v).2 (by rw [hQv]; simp)
  have hline : ∀ w ∈ V, w = (Q *ᵥ w) 0 • v := by
    intro w hw
    have h1 := (hVc w).1 hw
    calc w = P *ᵥ (Q *ᵥ w) := by rw [Matrix.mulVec_mulVec, hPQ, Matrix.one_mulVec]
      _ = P *ᵥ ((Q *ᵥ w) 0 • ![1, 0]) := by
        congr 1; ext i; fin_cases i <;> simp [h1]
      _ = _ := by rw [Matrix.mulVec_smul]
  have vnz : v ≠ 0 := by
    intro h; have h' := congrFun hQv 0; rw [h, Matrix.mulVec_zero] at h'; simp at h'
  let χ : G → (Ql p)ˣ := fun g =>
    if h : (Q *ᵥ ((gen (EllipticTateModule.du ρ) g).val *ᵥ v)) 0 = 0 then 1 else Units.mk0 _ h
  have heig : ∀ g ∈ Gal M, (gen (EllipticTateModule.du ρ) g).val *ᵥ v = (χ g : Ql p) • v := by
    intro g hg
    have hm := hV g hg v vmem
    have h0 : (Q *ᵥ ((gen (EllipticTateModule.du ρ) g).val *ᵥ v)) 0 ≠ 0 := by
      intro h
      have h' := hline _ hm
      rw [h, zero_smul] at h'
      apply vnz
      have h'' := congrArg ((gen (EllipticTateModule.du ρ) g)⁻¹.val *ᵥ ·) h'
      rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec, Matrix.mulVec_zero] at h''
      exact h''
    simp only [χ, dif_neg h0, Units.val_mk0]
    exact hline _ hm
  have hL : StableLineInCohomology p M U W e ρ v χ := ⟨hM, hU, hne, hW, hρ, vnz, heig⟩
  obtain ⟨a, N, hN, hMN, hrel⟩ := psiEpsS p M U W e ρ v χ hL (hA p M U W e ρ v χ hL)
  exact false_of_char_mul_conj_eq_cyclotomic_zpow hG (MultiplicativePlaceElement.existsMultiplicativePlaceElement_of EllipticTateModule.L.existenceProperty TotallyRealModularity.mulZ ellipticBigImage_ezI_holds curveMonodromyAwayFromP_holds) ellipticPureOffP_of p M U W e ρ v χ hL a N hN hMN hrel

end EllipticIrreducibility

open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.N DeRhamReciprocity.F TateModuleNonzeroMonodromy EllipticBigImage EllipticIrreducibility

theorem curveStrongIrreducibility_holds (hA : StableLineCharacter.StableLineCharacterIsDeRham) (hG : StableLineCharacter.ExistsGoodPlaceElement) : EllipticCurveProperties.CurveStrongIrreducibility := by
  intro p _ M _ U W e ρ hM hU' hne hW hρ K' hK' hfd
  obtain ⟨-, hrep, -, -⟩ := ((EllipticTateModule.L.existenceProperty M W hW.ovr).2.2.2.2 p).2 e ρ hρ
  have hom : IsHom (Gal M) (gen (EllipticTateModule.du ρ)) := gen_hom hrep.1 le_rfl
  have hIM := irreducible_dual_tateModule hA hG p M U W e ρ hM hU' hne hW hρ
  set r := gen (EllipticTateModule.du ρ) with hr
  intro V hV
  by_contra hc
  rw [not_or] at hc
  obtain ⟨K'', h1, h2, hgal⟩ := StrongIrreducibilityAssembly.nrm_holds M K' hK' hfd
  obtain ⟨u, hu, hu1, hu2⟩ := exists_nontrivial_unipotent_dual p M U W e ρ hU' hne hW hρ K'' (le_trans hK' h1) h2
  obtain ⟨-, Q, -, -, hQ⟩ := EigenvectorDecomposition.uniq ((r u).val - 1) (sub_ne_zero.2 hu1) (by rw [← sq]; exact hu2)
  have hsub : Gal K'' ≤ Gal K' := gal_anti h1
  have hsubM : Gal K'' ≤ Gal M := gal_anti (le_trans hK' h1)
  have hVc := hQ V hc.1 hc.2 (fun v hv => by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]; exact V.sub_mem (hV u (hsub hu) v hv) hv)
  refine (not_or.2 hc) (hIM V ?_)
  intro g hg v hv
  have rinv : r g⁻¹ = (r g)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← hom _ (inv_mem hg) _ hg, inv_mul_cancel, StrongIrreducibilityAssembly.one_of hom])
  have ginv : ∀ w, (r g)⁻¹.val *ᵥ ((r g).val *ᵥ w) = w := fun w => by
    rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
  let Vg : Submodule (Ql p) (Fin 2 → Ql p) := V.comap (Matrix.mulVecLin (r g)⁻¹.val)
  have mem : ∀ w, w ∈ Vg ↔ (r g)⁻¹.val *ᵥ w ∈ V := fun w => Iff.rfl
  have hb : Vg ≠ ⊥ := by
    obtain ⟨y, hy, hy0⟩ := (Submodule.ne_bot_iff V).1 hc.1
    intro h
    have hm : (r g).val *ᵥ y ∈ Vg := by rw [mem, ginv]; exact hy
    rw [h, Submodule.mem_bot] at hm
    apply hy0; rw [← ginv y, hm, Matrix.mulVec_zero]
  have ht : Vg ≠ ⊤ := by
    intro h; apply hc.2; rw [eq_top_iff]; intro y _
    have hm : (r g).val *ᵥ y ∈ Vg := h ▸ Submodule.mem_top
    rwa [mem, ginv] at hm
  have hs : ∀ w ∈ Vg, ((r u).val - 1) *ᵥ w ∈ Vg := by
    intro w hw; rw [mem] at hw ⊢
    have hc' : g⁻¹ * u * g ∈ Gal K'' := by
      have := hgal.2 g⁻¹ (inv_mem hg) u hu; rwa [inv_inv] at this
    have e : (r g)⁻¹.val * ((r u).val - 1) = ((r (g⁻¹ * u * g)).val - 1) * (r g)⁻¹.val := by
      rw [hom _ (mul_mem (inv_mem hg) (hsubM hu)) _ hg, hom _ (inv_mem hg) _ (hsubM hu), rinv]
      simp only [Units.val_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc,
        Units.mul_inv]
    rw [Matrix.mulVec_mulVec, e, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec]
    exact V.sub_mem (hV _ (hsub hc') _ hw) hw
  have hVg := hQ Vg hb ht hs
  have hm : (r g).val *ᵥ v ∈ Vg := by rw [mem, ginv]; exact hv
  rwa [hVg, ← hVc] at hm

end SemistableCompatibility.I

end
end
section

namespace SemistableCompatibility.I
theorem ellipticBlockGeneral_of_tateCurveMonodromy (gal : RegularReciprocity.W0.GaloisRepOfForms False) (hM : T.TateCurveMonodromyLargeJ) (hA : StableLineCharacter.StableLineCharacterIsDeRham) (hG : StableLineCharacter.ExistsGoodPlaceElement) :
    T.EllipticBlockGeneral :=
  have hI : EllipticCurveProperties.CurveStrongIrreducibility := curveStrongIrreducibility_holds hA hG
  have hB : T.CurveBigImage := curveBigImage_of_strongIrreducibility hI
  ellipticBlockOfLargeJ_holds hM existsCurveLargeJ_holds (curveModularity_of_strongIrreducibility RegularReciprocity.w0Laws RegularReciprocity.w0Red.cusp gal hI) hB curveMonodromyAwayFromP_holds ellipticPureOffP_of
    (ellipticPureOverPLargeJ_of hM hB EllipticTateModule.L.existenceProperty EllipticTateModule.L.tateDeterminantCyclotomic_holds EllipticTateModule.L.ordinaryUnramifiedQuotient_holds EllipticTateModule.L.goodReductionBasics₂ DeRhamReciprocity.N.CrystallinePotDiagonalizableInputs.goodReductionCrystalline_holds DeRhamReciprocity.jd0 DeRhamReciprocity.jointDensityByDimension_holds)
    (ellipticCrystallineGoodPlaces_of DeRhamReciprocity.N.CrystallinePotDiagonalizableInputs.goodReductionCrystalline_holds EllipticTateModule.L.tateDeterminantCyclotomic_holds EllipticTateModule.L.existenceProperty hB DeRhamReciprocity.jd0 DeRhamReciprocity.jointDensityByDimension_holds)
    (fun p _ => A.weilDeligneLaws_holds p) (fun p _ => A.lawN p) fun p _ => Main0.purityLaws_holds p
end SemistableCompatibility.I
end
section

namespace SemistableCompatibility.I
theorem adSubQ (p : ℕ) [Fact p.Prime] : SemistableCompatibility.AdjointSubquotientSpread.AdSubQ p := adSubQ_holds (PadicHodge.local_admissibility_laws p)
theorem stDens (h : SemistableCompatibility.T.StF) : T.StDens :=
  stDens_of h DeRhamReciprocity.jd0 (fun p _ => PadicHodge.local_admissibility_laws p) (fun p _ => PadicHodge.trans p) fun p _ => adSubQ p
end SemistableCompatibility.I
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField

noncomputable section
namespace SemistableCompatibility
namespace GoodPlaceElement
open DeRhamReciprocity DeRhamReciprocity.N DeRhamReciprocity.F DeRhamReciprocity.N.CharacterEigenvalueUnitRoot DeRhamReciprocity.N.CharacterPurity DeRhamReciprocity.N.CharacterTwistEigenvalue DeRhamReciprocity.N.ConjugateGoodPlaces
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials

variable {p : ℕ} [Fact p.Prime]

theorem good_core (bas : RegularReciprocity.Basic) (existenceProperty : EllipticTateModule.T.TateModuleExistence) (enz : I.T.CurveMonodromyAwayFromP) (epur : I.T.EllipticPureOffP)
    (M : Fld) [NumberField M] (U : Set (Ideal Zb)) (W : WeierstrassCurve Qb) (e : ℕ → Fin 2 → EllipticTateModule.Pt W)
    (ρ : Rep 2 ℤ_[p]) (v : Fin 2 → Ql p) (χ : G → (Ql p)ˣ) (L : I.StableLineCharacter.StableLineInCohomology p M U W e ρ v χ)
    (ι : Ql p ≃+* ℂ) (N : Fld) (hN : FiniteDimensional ℚ N) (_hMN : M ≤ N) :
    ∃ c, RegularReciprocity.St.IsComplexConjugationElement c ∧ ∃ g ∈ Gal N, ∃ Q : ℝ, 1 < Q ∧ ‖ι (eps p g)‖ = Q ∧
      ‖ι (χ g : Ql p)‖ ^ 2 = Q⁻¹ ∧ ‖ι (χ (c * g * c) : Ql p)‖ ^ 2 = Q⁻¹ := by
  have hrep := (((existenceProperty M W L.curveCondition.ovr).2.2.2.2 p).2 e ρ L.tate).2.1
  have hχ := chi_mul_eig hrep.1 L.nz L.eig
  obtain ⟨c, hc⟩ := bas.cm.1
  have hi : c⁻¹ = c := inv_eq_of_mul_eq_one_right (bas.cm.2.1 c hc).1
  obtain ⟨P, hP, hpP, hPU, hP', hpP', hPU'⟩ := good_place (p := p) L.plc.fin c
  have nz1 : ¬ InertiaImageInfinite M P (EllipticTateModule.du ρ) := fun h =>
    hPU ((enz p M U W e ρ L.fd L.plc L.curveCondition L.tate P hP hpP).mp h)
  have nz2 : ¬ InertiaImageInfinite M (c • P) (EllipticTateModule.du ρ) := fun h =>
    hPU' ((enz p M U W e ρ L.fd L.plc L.curveCondition L.tate _ hP' hpP').mp h)
  obtain ⟨N1, -, hN1, h1⟩ := pure_chi bas ι hP L.nz hχ L.eig nz1
    (epur p ι M U W e ρ L.fd L.plc L.curveCondition L.tate P hP hpP)
  obtain ⟨N2, -, hN2, h2⟩ := pure_chi bas ι hP' L.nz hχ L.eig nz2
    (epur p ι M U W e ρ L.fd L.plc L.curveCondition L.tate _ hP' hpP')
  have hX : RegularReciprocity.IsFiniteOverRat (N ⊔ N1 ⊔ N2) := (bas.gal.1 _ _).2.2.1 ((bas.gal.1 _ _).2.2.1 hN hN1) hN2
  obtain ⟨K, hK, hXK, hst⟩ := ((bas.gal.1 ⊥ _).2.2.2 hX bot_le).2.2.2
  have hcb : c ∈ DworkFamily.St.Gal ⊥ := by
    rw [DworkFamily.St.Gal, IntermediateField.fixingSubgroup_bot]; exact Subgroup.mem_top c
  have hmv : RegularReciprocity.Moves c K K := ((bas.gal.1 ⊥ K).2.2.2 hK bot_le).2.2.1.mp hst c hcb
  have hNK : N ≤ K := le_sup_left.trans (le_sup_left.trans hXK)
  have hN1K : N1 ≤ K := le_sup_right.trans (le_sup_left.trans hXK)
  have hN2K : N2 ≤ K := le_sup_right.trans hXK
  have FF := (bas.frob K hK).1 P hP
  obtain ⟨g, hg⟩ := FF.2.2.2.1
  have hmF := FF.2.2.2.2.2.1 c K hmv
  have hg' : IsFrob K (c • P) (c * g * c) := by have := hmF.2.2.2.1 g hg; rwa [hi] at this
  have heps : eps p g = (DworkFamily.St.qN K P : Ql p) := (FF.2.2.2.2.2.2 p hpP).1 g hg
  refine ⟨c, hc, g, ((bas.gal.1 N K).1.mpr hNK) hg.1, (DworkFamily.St.qN K P : ℝ), ?_, ?_, ?_, ?_⟩
  · rw [FF.2.1]; push_cast
    exact one_lt_pow₀ (by exact_mod_cast FF.1) FF.2.2.1.ne'
  · rw [heps, map_natCast, Complex.norm_natCast]
  · exact h1 K hK hN1K g hg
  · rw [h2 K hK hN2K _ hg']
    show ((DworkFamily.St.qN K (c • P) : ℕ) : ℝ)⁻¹ = _
    rw [hmF.2.1]

end GoodPlaceElement

namespace I

theorem existsGoodPlaceElement_holds : StableLineCharacter.ExistsGoodPlaceElement := by
  intro epur p _ M _ U W e ρ v χ L ι N hN hMN
  exact GoodPlaceElement.good_core RegularReciprocity.basic EllipticTateModule.L.existenceProperty curveMonodromyAwayFromP_holds epur M U W e ρ v χ L ι N hN hMN

end I
end SemistableCompatibility

end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField

noncomputable section
namespace SemistableCompatibility.I
open DeRhamReciprocity DeRhamReciprocity.N SemistableCompatibility.LineCharacterIntegralDeRham SemistableCompatibility.LineCharacterCrystalline SemistableCompatibility.TateCurveLocalLift

theorem stableLineCharacterIsDeRham_of' (hT : DeRhamReciprocity.N.TateModuleIsKummerExtension) (hH : RegularReciprocity.Hodge) (h : LineCharacterProperties.CrystallineCaseHypotheses) : StableLineCharacter.StableLineCharacterIsDeRham := by
  intro p _ M _ U W e ρ v χ hl
  by_cases h1 : ∀ g ∈ Gal M, (χ g : Ql p) = 1
  · exact deRham_of_trivial_or_det hH h.existenceProperty h.determinantCondition hl (Or.inl h1)
  by_cases h2 : ∀ g ∈ Gal M, (χ g : Ql p) = (gen (EllipticTateModule.du ρ) g).val.det
  · exact deRham_of_trivial_or_det hH h.existenceProperty h.determinantCondition hl (Or.inr h2)
  push Not at h1 h2
  obtain ⟨r, hr, er⟩ := exists_integral_model_lineChar h.existenceProperty hl
  refine deRham_char_of_local h.existenceProperty h.tateModuleGoodReduction₂ h.goodReductionBasics₂ hl r hr er fun P hP hp j hj => ?_
  by_cases hPU : P ∈ U
  · obtain ⟨hd, m, hm, hc⟩ := tateLoc hT hl r hr er P hp hPU j hj
    exact ⟨hd, m, P, hP, hp, hj, hm, hc⟩
  · obtain ⟨Mw, hd, -⟩ := (crisBox_line_of_not_mem h p M U W e ρ v χ hl h1 h2 r hr er P hP hp hPU).2
    have h3 := hd.2 j hj
    exact ⟨h3.1, Mw j, P, hP, hp, hj, h3.2, PadicHodge.HasHT.card h3.2 ((PadicHodge.local_admissibility_laws p).hodgeTateOfDeRham _ _ _ h3.1)⟩

theorem stableLineCharacterIsDeRham_of (hT : DeRhamReciprocity.N.TateModuleIsKummerExtension) : StableLineCharacter.StableLineCharacterIsDeRham := stableLineCharacterIsDeRham_of' hT RegularReciprocity.hodge CurveIrreducibleBig.crH

end SemistableCompatibility.I

end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace DeRhamReciprocity.N.IteratedPthRoots
namespace EllipticCurveTorsionCard

theorem tors (K : Type) [Field K] [IsAlgClosed K] [CharZero K] (W : WeierstrassCurve K) (m : ℕ)
    (hW : W.Δ ≠ 0) (hm : m ≠ 0) :
    Finite {P : EllipticTateModule.Pt W // m • P = 0} ∧ Nat.card {P : EllipticTateModule.Pt W // m • P = 0} = m ^ 2 := by
  obtain ⟨-, hf, hc⟩ := EllipticTateModule.L.n1 K W m hW hm
  exact ⟨hf, hc (Nat.cast_ne_zero.2 hm)⟩

end EllipticCurveTorsionCard

theorem monodromyOverP_sur_holds (p : ℕ) [Fact p.Prime] : InjectiveOntoPrimePowerTorsion p := by
  intro W Y ψ hW hY hψ n Q hQ
  have hpn : p ^ n ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  obtain ⟨-, hWc⟩ := EllipticCurveTorsionCard.tors Qb W (p ^ n) hW hpn
  obtain ⟨hYf, hYc⟩ := EllipticCurveTorsionCard.tors ℂ_[p] Y (p ^ n) hY hpn
  let g : {P : EllipticTateModule.Pt W // p ^ n • P = 0} → {P : EllipticTateModule.Pt Y // p ^ n • P = 0} :=
    fun P => ⟨ψ P.1, by rw [← map_nsmul, P.2, map_zero]⟩
  have hg : Function.Injective g := fun P P' h => Subtype.ext (hψ (congrArg Subtype.val h))
  have hb := hg.bijective_of_nat_card_le (by rw [hWc, hYc])
  obtain ⟨P, hP⟩ := hb.2 ⟨Q, hQ⟩
  exact ⟨P.1, P.2, congrArg Subtype.val hP⟩

end DeRhamReciprocity.N.IteratedPthRoots
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace DeRhamReciprocity.N.IteratedPthRoots
namespace TateTorsionKernel
variable {p : ℕ} [Fact p.Prime]

theorem swp (x : ℂ_[p]ˣ) (a N : ℤ) : (x ^ a) ^ N = (x ^ N) ^ a := by
  rw [← zpow_mul, mul_comm, zpow_mul]

theorem zpow_injective_of_norm_lt_one (q : ℂ_[p]ˣ) (hq : ‖(q : ℂ_[p])‖ < 1) (k l : ℤ) (h : q ^ k = q ^ l) : k = l := by
  have h0 : 0 < ‖(q : ℂ_[p])‖ := norm_pos_iff.2 q.ne_zero
  have e := congrArg (fun u : ℂ_[p]ˣ => ‖(u : ℂ_[p])‖) h
  simp only [Units.val_zpow_eq_zpow_val, norm_zpow] at e
  exact zpow_right_injective₀ h0 hq.ne e

theorem pow_all (q : ℂ_[p]ˣ) (qs : ℕ → ℂ_[p]ˣ) (h0 : qs 0 = q) (hq : ∀ n, qs (n + 1) ^ p = qs n) :
    ∀ n, qs n ^ (p ^ n) = q := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih => rw [pow_succ', pow_mul, hq n, ih]

def phi (q : ℂ_[p]ˣ) (hadd : ∀ u v : ℂ_[p]ˣ, TateCurveTheta.tpt (q : ℂ_[p]) (u * v) = TateCurveTheta.tpt (q : ℂ_[p]) u + TateCurveTheta.tpt (q : ℂ_[p]) v) :
    Additive ℂ_[p]ˣ →+ EllipticTateModule.Pt (TateCurveTheta.curveCondition (q : ℂ_[p])) :=
  AddMonoidHom.mk' (fun u => TateCurveTheta.tpt (q : ℂ_[p]) u.toMul) (fun _ _ => hadd _ _)

theorem tatePoint_zpow (q : ℂ_[p]ˣ) (hadd : ∀ u v : ℂ_[p]ˣ, TateCurveTheta.tpt (q : ℂ_[p]) (u * v) = TateCurveTheta.tpt (q : ℂ_[p]) u + TateCurveTheta.tpt (q : ℂ_[p]) v)
    (u : ℂ_[p]ˣ) (k : ℤ) : TateCurveTheta.tpt (q : ℂ_[p]) (u ^ k) = k • TateCurveTheta.tpt (q : ℂ_[p]) u := by
  have e := map_zsmul (phi q hadd) k (Additive.ofMul u)
  simpa [phi] using e

theorem tatePoint_pow₂ (q : ℂ_[p]ˣ) (hadd : ∀ u v : ℂ_[p]ˣ, TateCurveTheta.tpt (q : ℂ_[p]) (u * v) = TateCurveTheta.tpt (q : ℂ_[p]) u + TateCurveTheta.tpt (q : ℂ_[p]) v)
    (u : ℂ_[p]ˣ) (k : ℕ) : TateCurveTheta.tpt (q : ℂ_[p]) (u ^ k) = k • TateCurveTheta.tpt (q : ℂ_[p]) u := by
  have e := map_nsmul (phi q hadd) k (Additive.ofMul u)
  simpa [phi] using e

theorem rootOfUnity_zpow_mul_root_zpow_pow (q qs ζ : ℂ_[p]ˣ) (N : ℕ) (hz : ζ ^ N = 1) (hs : qs ^ N = q) (a b : ℤ) :
    (ζ ^ a * qs ^ b) ^ (N : ℤ) = q ^ b := by
  have hz1 : ζ ^ (N : ℤ) = 1 := by rw [zpow_natCast, hz]
  have hs1 : qs ^ (N : ℤ) = q := by rw [zpow_natCast, hs]
  rw [mul_zpow, swp ζ a, swp qs b, hz1, hs1, one_zpow, one_mul]

theorem dvd_of_tatePoint_eq_zero (q qs ζ : ℂ_[p]ˣ) (N : ℕ) (hq : ‖(q : ℂ_[p])‖ < 1)
    (hker : ∀ u : ℂ_[p]ˣ, TateCurveTheta.tpt (q : ℂ_[p]) u = 0 ↔ ∃ m : ℤ, u = q ^ m)
    (hz : IsPrimitiveRoot ζ N) (hs : qs ^ N = q) (a b : ℤ)
    (h : TateCurveTheta.tpt (q : ℂ_[p]) (ζ ^ a * qs ^ b) = 0) : (N : ℤ) ∣ a ∧ (N : ℤ) ∣ b := by
  obtain ⟨m, hm⟩ := (hker _).1 h
  have e : (ζ ^ a * qs ^ b) ^ (N : ℤ) = (q ^ m) ^ (N : ℤ) := by rw [hm]
  rw [rootOfUnity_zpow_mul_root_zpow_pow q qs ζ N hz.pow_eq_one hs, ← zpow_mul] at e
  have hb : b = m * N := zpow_injective_of_norm_lt_one q hq _ _ e
  refine ⟨?_, ⟨m, by rw [hb, mul_comm]⟩⟩
  rw [← hz.zpow_eq_one_iff_dvd]
  have hs1 : qs ^ (N : ℤ) = q := by rw [zpow_natCast, hs]
  have e2 : qs ^ b = q ^ m := by rw [hb, mul_comm, zpow_mul, hs1]
  rw [e2] at hm
  exact mul_right_cancel (hm.trans (one_mul _).symm)

theorem bd (N : ℕ) (x y : Fin N) (h : (N : ℤ) ∣ ((x : ℕ) : ℤ) - (y : ℕ)) : x = y := by
  have hx : ((x : ℕ) : ℤ) < N := by exact_mod_cast x.2
  have hy : ((y : ℕ) : ℤ) < N := by exact_mod_cast y.2
  have e := Int.eq_zero_of_abs_lt_dvd h (by rw [abs_lt]; constructor <;> omega)
  exact Fin.ext (by omega)

end TateTorsionKernel

theorem tor_holds (p : ℕ) [Fact p.Prime] : Tor p := by
  intro hH q qs ζ hq hΔ h0 hqs hz n
  obtain ⟨hadd, hker⟩ := hH q hq hΔ
  have hs := TateTorsionKernel.pow_all q qs h0 hqs n
  have hpn : p ^ n ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have key : ∀ a b : ℤ, a • TateCurveTheta.tpt (q : ℂ_[p]) (ζ n) + b • TateCurveTheta.tpt (q : ℂ_[p]) (qs n) =
      TateCurveTheta.tpt (q : ℂ_[p]) (ζ n ^ a * qs n ^ b) := by
    intro a b; rw [hadd, TateTorsionKernel.tatePoint_zpow q hadd, TateTorsionKernel.tatePoint_zpow q hadd]
  have part2 : ∀ a b : ℤ, a • TateCurveTheta.tpt (q : ℂ_[p]) (ζ n) + b • TateCurveTheta.tpt (q : ℂ_[p]) (qs n) = 0 →
      (p : ℤ) ^ n ∣ a ∧ (p : ℤ) ^ n ∣ b := by
    intro a b h
    rw [key] at h
    have e := TateTorsionKernel.dvd_of_tatePoint_eq_zero q (qs n) (ζ n) (p ^ n) hq hker (hz n) hs a b h
    simpa using e
  refine ⟨fun P hP => ?_, part2⟩
  obtain ⟨hf, hc⟩ := EllipticCurveTorsionCard.tors ℂ_[p] (TateCurveTheta.curveCondition (q : ℂ_[p])) (p ^ n) hΔ hpn
  let g : Fin (p ^ n) × Fin (p ^ n) → {P : EllipticTateModule.Pt (TateCurveTheta.curveCondition (q : ℂ_[p])) // p ^ n • P = 0} :=
    fun x => ⟨((x.1 : ℕ) : ℤ) • TateCurveTheta.tpt (q : ℂ_[p]) (ζ n) + ((x.2 : ℕ) : ℤ) • TateCurveTheta.tpt (q : ℂ_[p]) (qs n), by
      rw [key, ← TateTorsionKernel.tatePoint_pow₂ q hadd, hker]
      exact ⟨((x.2 : ℕ) : ℤ), by
        rw [← zpow_natCast, TateTorsionKernel.rootOfUnity_zpow_mul_root_zpow_pow q (qs n) (ζ n) (p ^ n) (hz n).pow_eq_one hs]⟩⟩
  have hg : Function.Injective g := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ h
    have h' := congrArg Subtype.val h
    simp only [g] at h'
    have hd := part2 (((i : ℕ) : ℤ) - (i' : ℕ)) (((j : ℕ) : ℤ) - (j' : ℕ))
      (by rw [sub_zsmul, sub_zsmul, ← sub_eq_zero.2 h']; abel)
    have e1 : ((p ^ n : ℕ) : ℤ) = (p : ℤ) ^ n := by push_cast; rfl
    rw [← e1] at hd
    rw [TateTorsionKernel.bd _ i i' hd.1, TateTorsionKernel.bd _ j j' hd.2]
  have hb := hg.bijective_of_nat_card_le (by rw [hc, Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_fin, sq])
  obtain ⟨⟨i, j⟩, hx⟩ := hb.2 ⟨P, hP⟩
  exact ⟨(i : ℕ), (j : ℕ), (congrArg Subtype.val hx).symm⟩
end DeRhamReciprocity.N.IteratedPthRoots
end
end
section

namespace DeRhamReciprocity.N.IteratedPthRoots
end DeRhamReciprocity.N.IteratedPthRoots
end
section

namespace DeRhamReciprocity.N

theorem tateUOf_holds : TateUOf :=
  TateUniformizationAssembly.tateUOf_of_all fun p _ => ⟨IteratedPthRoots.tateModelExists_holds (p := p), IteratedPthRoots.openStabiliserSubgroupExists_holds (p := p),
    IteratedPthRoots.roots_property_holds (p := p), IteratedPthRoots.tor_holds (p := p), IteratedPthRoots.tatePointEquivariance_holds (p := p),
    IteratedPthRoots.cyc_holds (p := p), IteratedPthRoots.kum_of_prime (p := p), IteratedPthRoots.monodromyOverP_sur_holds (p := p)⟩

end DeRhamReciprocity.N

end
section

open scoped Classical
noncomputable section
namespace DeRhamReciprocity.TateCurveTheta
namespace TateThetaZeroShift
open ThetaCoefficientNorm ThetaDerivativeInversion TateNumeratorIdentities ThetaNonvanishing
variable {p : ℕ} [Fact p.Prime]

theorem pair_eq (q : ℂ_[p]) (u : ℂ_[p]ˣ) (n : ℕ) :
    tF q u ((n : ℤ) + 1) + tF q u (-((n : ℤ) + 1) + 1) =
      co q ((n : ℤ) + 1) * ((u : ℂ_[p]) ^ (2 * n + 1) - 1) * (u : ℂ_[p]) ^ (-(n : ℤ)) := by
  have hu0 : (u : ℂ_[p]) ≠ 0 := u.ne_zero
  have e1 : -((n : ℤ) + 1) + 1 = 1 - ((n : ℤ) + 1) := by ring
  have e2 : (1 : ℤ) - ((n : ℤ) + 1) = -(n : ℤ) := by ring
  have eu : (u : ℂ_[p]) ^ ((n : ℤ) + 1) =
      (u : ℂ_[p]) ^ (-(n : ℤ)) * (u : ℂ_[p]) ^ (2 * n + 1) := by
    have : (n : ℤ) + 1 = -(n : ℤ) + ((2 * n + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [← zpow_natCast, ← zpow_add₀ hu0, ← this]
  rw [tF, tF, e1, co_refl, e2, eu]
  ring

theorem pair_zero (q : ℂ_[p]) (u : ℂ_[p]ˣ) :
    tF q u (((0 : ℕ) : ℤ) + 1) + tF q u (-(((0 : ℕ) : ℤ) + 1) + 1) = 1 - u := by
  have hc : co q 1 = -1 := by
    rw [co, show ((1 : ℤ) * (1 - 1) / 2).toNat = 0 by norm_num, pow_zero, zpow_one, mul_one]
  rw [pair_eq, Nat.cast_zero, zero_add, hc, mul_zero, zero_add, pow_one, neg_zero, zpow_zero]
  ring

theorem ne_unit (q : ℂ_[p]ˣ) (hq : ‖(q : ℂ_[p])‖ < 1) (u : ℂ_[p]ˣ)
    (hs : ‖(u : ℂ_[p])‖ = 1) (hu1 : u ≠ 1) : thetaLogDerivIterate 0 (q : ℂ_[p]) u ≠ 0 := by
  have hu0 : (u : ℂ_[p]) ≠ 0 := u.ne_zero
  have hF' := (Equiv.addRight (1 : ℤ)).hasSum_iff.2 (hasSum_theta_terms q hq u)
  simp only [Function.comp_def, Equiv.coe_addRight] at hF'
  have hG := hF'.nat_add_neg_add_one
  have hG2 := hG.update 0 0
  have hd : 0 < ‖(u : ℂ_[p]) - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 (fun h => hu1 (Units.ext h)))
  have hb := norm_le_of_hasSum (C := ‖(q : ℂ_[p])‖ * ‖(u : ℂ_[p]) - 1‖)
    (mul_nonneg (norm_nonneg _) hd.le) hG2 (fun n => by
    by_cases hn : n = 0
    · subst hn; simp only [Function.update_self, norm_zero]; positivity
    rw [Function.update_of_ne hn]
    rw [pair_eq, norm_mul, norm_mul, norm_co, norm_zpow, hs, one_zpow, mul_one]
    have t1 : 1 ≤ (((n : ℤ) + 1) * ((n : ℤ) + 1 - 1) / 2).toNat :=
      one_le_triangular_toNat _ (by omega) (by omega)
    exact mul_le_mul (pow_le_of_le_one (norm_nonneg _) hq.le (by omega))
      (pow_sub_one_le _ hs.le _) (norm_nonneg _) (norm_nonneg _))
  intro h0
  rw [h0] at hb
  have e := pair_zero (q : ℂ_[p]) u
  have e' : (0 : ℂ_[p]) - (1 - (u : ℂ_[p])) + 0 = (u : ℂ_[p]) - 1 := by ring
  rw [e, e'] at hb
  nlinarith

theorem zero_shift (q : ℂ_[p]ˣ) (hq : ‖(q : ℂ_[p])‖ < 1) (u : ℂ_[p]ˣ) :
    thetaLogDerivIterate 0 (q : ℂ_[p]) (q * u) = 0 ↔ thetaLogDerivIterate 0 (q : ℂ_[p]) u = 0 := by
  have h := fe0 q hq u
  have hu : (u : ℂ_[p]) ≠ 0 := u.ne_zero
  constructor
  · intro h1; rw [h1, zero_mul] at h; exact neg_eq_zero.1 h.symm
  · intro h1; rw [h1, neg_zero] at h; exact (mul_eq_zero.1 h).resolve_right hu

theorem zero_zpow (q : ℂ_[p]ˣ) (hq : ‖(q : ℂ_[p])‖ < 1) (u : ℂ_[p]ˣ) (m : ℤ) :
    thetaLogDerivIterate 0 (q : ℂ_[p]) (q ^ m * u) = 0 ↔ thetaLogDerivIterate 0 (q : ℂ_[p]) u = 0 := by
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih => rw [zpow_add_one, mul_comm (q ^ (k : ℤ)) q, mul_assoc, zero_shift q hq, ih]
  | pred k ih =>
    rw [← ih, ← zero_shift q hq, ← mul_assoc, ← zpow_one_add,
      show (1 : ℤ) + (-(k : ℤ) - 1) = -(k : ℤ) by ring]

end TateThetaZeroShift
end DeRhamReciprocity.TateCurveTheta
end
end
section

open scoped Classical
noncomputable section
namespace DeRhamReciprocity.TateCurveTheta
namespace TateThetaZeros
open ThetaCoefficientNorm ThetaDerivativeInversion TateNumeratorIdentities ThetaNonvanishing TateThetaZeroShift
variable {p : ℕ} [Fact p.Prime]

theorem exists_ann (q : ℂ_[p]ˣ) (hq : ‖(q : ℂ_[p])‖ < 1) (u : ℂ_[p]ˣ) : ∃ m : ℤ,
    ‖(q : ℂ_[p])‖ < ‖((q ^ m * u : ℂ_[p]ˣ) : ℂ_[p])‖ ∧ ‖((q ^ m * u : ℂ_[p]ˣ) : ℂ_[p])‖ ≤ 1 := by
  have r0 : 0 < ‖(q : ℂ_[p])‖ := norm_pos_iff.2 q.ne_zero
  have s0 : 0 < ‖(u : ℂ_[p])‖ := norm_pos_iff.2 u.ne_zero
  have hy : 1 < ‖(q : ℂ_[p])‖⁻¹ := (one_lt_inv₀ r0).2 hq
  obtain ⟨n, h1, h2⟩ := exists_mem_Ioc_zpow s0 hy
  have hinv : ‖(q : ℂ_[p])‖ ^ (n + 1) * ‖(q : ℂ_[p])‖⁻¹ ^ (n + 1) = 1 := by
    rw [← mul_zpow, mul_inv_cancel₀ r0.ne', one_zpow]
  have hr : ‖(q : ℂ_[p])‖ ^ (n + 1) * ‖(q : ℂ_[p])‖⁻¹ ^ n = ‖(q : ℂ_[p])‖ := by
    rw [inv_zpow', ← zpow_add₀ r0.ne', show n + 1 + -n = 1 by ring, zpow_one]
  refine ⟨n + 1, ?_, ?_⟩ <;> rw [Units.val_mul, Units.val_zpow_eq_zpow_val, norm_mul, norm_zpow]
  · calc ‖(q : ℂ_[p])‖ = ‖(q : ℂ_[p])‖ ^ (n + 1) * ‖(q : ℂ_[p])‖⁻¹ ^ n := hr.symm
      _ < ‖(q : ℂ_[p])‖ ^ (n + 1) * ‖(u : ℂ_[p])‖ := mul_lt_mul_of_pos_left h1 (zpow_pos r0 _)
  · calc ‖(q : ℂ_[p])‖ ^ (n + 1) * ‖(u : ℂ_[p])‖ ≤ ‖(q : ℂ_[p])‖ ^ (n + 1) * ‖(q : ℂ_[p])‖⁻¹ ^ (n + 1) :=
          mul_le_mul_of_nonneg_left h2 (zpow_nonneg r0.le _)
      _ = 1 := hinv

theorem zeros (q : ℂ_[p]ˣ) (hq : ‖(q : ℂ_[p])‖ < 1) (u : ℂ_[p]ˣ) :
    thetaLogDerivIterate 0 (q : ℂ_[p]) u = 0 ↔ ∃ m : ℤ, u = q ^ m := by
  constructor
  · intro h
    obtain ⟨m, h1, h2⟩ := exists_ann q hq u
    have hz : thetaLogDerivIterate 0 (q : ℂ_[p]) (q ^ m * u) = 0 := (zero_zpow q hq u m).2 h
    have hv : q ^ m * u = 1 := by
      by_contra hne
      rcases h2.lt_or_eq with h3 | h3
      · exact ne_small q hq (q ^ m * u) h1 h3 hz
      · exact ne_unit q hq (q ^ m * u) h3 hne hz
    exact ⟨-m, by rw [zpow_neg]; exact eq_inv_of_mul_eq_one_right hv⟩
  · rintro ⟨m, rfl⟩
    have h := (zero_zpow q hq 1 m).2 (th_one q hq)
    rwa [mul_one] at h

theorem ssk_one_ne_zero_of_norm_lt_one (q : ℂ_[p]ˣ) (hq : ‖(q : ℂ_[p])‖ < 1) : ssk 1 (q : ℂ_[p]) ≠ 0 := by
  rw [thetaMoment_eq q hq]
  have hq0 : 0 < ‖(q : ℂ_[p])‖ := norm_pos_iff.2 q.ne_zero
  have h : HasSum (fun n : ℤ => (n : ℂ_[p]) ^ 1 * co (q : ℂ_[p]) n * ((1 ^ n : ℂ_[p]ˣ) : ℂ_[p]))
      (thetaLogDerivIterate 1 (q : ℂ_[p]) 1) :=
    (summable_weighted_theta (fun n => (n : ℂ_[p]) ^ 1) (fun n => norm_pow_cast n 1) q hq0 hq 1).hasSum
  have h2 := h.update 1 0
  have hb := norm_le_of_hasSum (C := ‖(q : ℂ_[p])‖) (norm_nonneg _) h2 (fun n => by
    by_cases hn : n = 1
    · subst hn; simp only [Function.update_self, norm_zero]; exact hq0.le
    rw [Function.update_of_ne hn]
    by_cases h0 : n = 0
    · subst h0; simp
    rw [one_zpow, Units.val_one, mul_one, norm_mul, norm_co]
    calc ‖(n : ℂ_[p]) ^ 1‖ * ‖(q : ℂ_[p])‖ ^ (n * (n - 1) / 2).toNat ≤ 1 * ‖(q : ℂ_[p])‖ :=
          mul_le_mul (norm_pow_cast n 1) (pow_le_of_le_one (norm_nonneg _) hq.le
            (by have := one_le_triangular_toNat n h0 hn; omega)) (by positivity) zero_le_one
      _ = ‖(q : ℂ_[p])‖ := one_mul _)
  intro h0
  have e : ((1 : ℤ) : ℂ_[p]) ^ 1 * co (q : ℂ_[p]) 1 * ((1 ^ (1 : ℤ) : ℂ_[p]ˣ) : ℂ_[p]) = -1 := by
    simp only [one_zpow, Units.val_one, mul_one, Int.cast_one, one_pow, one_mul]
    rw [co, show ((1 : ℤ) * (1 - 1) / 2).toNat = 0 by norm_num, pow_zero, zpow_one, mul_one]
  rw [e, h0] at hb
  norm_num at hb
  linarith

end TateThetaZeros
end DeRhamReciprocity.TateCurveTheta
end
end
section

open scoped Classical
noncomputable section
namespace DeRhamReciprocity.TateCurveTheta
open ThetaCoefficientNorm ThetaDerivativeInversion TateNumeratorIdentities ThetaLaurentExpansion ThetaNonvanishing TateThetaZeroShift TateThetaZeros

theorem thetaFunctionProperties_of_laurentSeriesProperties (p : ℕ) [Fact p.Prime] (hL : LaurentSeriesProperties p) : ThetaFunctionProperties p := by
  intro q hq
  refine ⟨jet_th q hq, inv_th q hq, zeros q hq, (thetaMoment_eq q hq).symm, ssk_one_ne_zero_of_norm_lt_one q hq,
    ⟨hasLaurentExpansion_tateXNumerator hL q hq, tateXNumerator_functional_equation q hq⟩, ⟨hasLaurentExpansion_tateYNumerator hL q hq, tateYNumerator_functional_equation q hq⟩, ?_, ?_,
    fun u => ⟨par_x q hq u, par_y q hq u⟩, fun u => ⟨per_x q hq u, per_y q hq u⟩⟩
  · rw [xnum_one_eq_ssk_sq q hq]; exact pow_ne_zero _ (ssk_one_ne_zero_of_norm_lt_one q hq)
  · rw [ynum_one_eq_neg_ssk_cube q hq]; exact neg_ne_zero.2 (pow_ne_zero _ (ssk_one_ne_zero_of_norm_lt_one q hq))

end DeRhamReciprocity.TateCurveTheta

end
end
section

namespace DeRhamReciprocity.TateCurveTheta

theorem eqv_holds (p : ℕ) [Fact p.Prime] : Eqv p := by
  intro s q u hs hq hsq
  exact ⟨fun k => PadicThetaEquivariance.map_thk_of_continuous_of_fixed s hs q hq hsq u k, PadicThetaEquivariance.map_tateXCoordinate s hs q hq hsq u,
    PadicThetaEquivariance.map_tateYCoordinate s hs q hq hsq u⟩

theorem jInvariantExpansion_of_thetaSeriesFirstOrder (p : ℕ) [Fact p.Prime] (h : ThetaMomentBound.ThetaSeriesFirstOrder p) : Jsl p := TateParameterOfJ.jsl_of_thetaSeriesFirstOrder h

theorem jInvariantExpansion_holds (p : ℕ) [Fact p.Prime] : Jsl p := jInvariantExpansion_of_thetaSeriesFirstOrder p (ThetaMomentBound.thetaSeriesFirstOrder_holds p)

end DeRhamReciprocity.TateCurveTheta

end
section

namespace DeRhamReciprocity.N

theorem tateUniformization_holds : TateModuleIsKummerExtension :=
  tateUOf_holds EllipticTateModule.L.existenceProperty fun p _ =>
    have hL := TateCurveTheta.lau_of_prime p
    have hT := TateCurveTheta.thetaFunctionProperties_of_laurentSeriesProperties p hL
    have hD := TateCurveTheta.div_of p hL hT
    have hO := TateCurveTheta.differentialEquation_of_laurent_theta_div p hL hT hD
    ⟨hT, TateCurveTheta.hom_of p hL hT hD hO, TateCurveTheta.TateParameterOfJ.jsl_of_thetaSeriesFirstOrder (TateCurveTheta.ThetaMomentBound.thetaSeriesFirstOrder_holds p), TateCurveTheta.eqv_holds p⟩

end DeRhamReciprocity.N

end
section

open Ideal
open PadicHodge PadicHodge.Z PadicHodge.G BreuilKisin

attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
namespace SemistableCompatibility
noncomputable section
namespace TiltRootOfUnitySystem
open PeriodRingLogarithm TeichmullerPowerCongruence TeichmullerLogExistence
variable {p : ℕ} [Fact p.Prime]

theorem ex_ab {q0 : Qp p} (h0 : q0 ≠ 0) (h1 : ‖q0‖ < 1) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ ‖q0‖ ^ b = ‖((p : ℕ) : Qp p)‖ ^ a := by
  let K : PadicCoeffField p := IntermediateField.adjoin ℚ_[p] {q0}
  have : FiniteDimensional ℚ_[p] K :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral q0)
  obtain ⟨π, hπ⟩ := PadicHodge.ex_unif K
  obtain ⟨e, he, he'⟩ := ex_e hπ
  obtain ⟨n, hn⟩ := BreuilKisin.PowerSeriesFiltrations.unif_pow hπ (IntermediateField.mem_adjoin_simple_self ℚ_[p] q0) h0 h1.le
  refine ⟨n, e, Nat.pos_of_ne_zero fun h => ?_, he, ?_⟩
  · rw [h, pow_zero] at hn; linarith
  · rw [hn, ← pow_mul, mul_comm, pow_mul, he']

theorem norm_le {q : ℕ → Qp p} (h1 : ‖q 0‖ ≤ 1) (hq : ∀ n, q (n + 1) ^ p = q n) (n : ℕ) :
    ‖q n‖ ≤ 1 := by
  induction n with
  | zero => exact h1
  | succ n ih =>
    have := congrArg norm (hq n)
    rw [norm_pow] at this
    exact (pow_le_one_iff_of_nonneg (norm_nonneg _) (Fact.out : p.Prime).ne_zero).1 (this ▸ ih)

theorem ne_zero {q : ℕ → Qp p} (h0 : q 0 ≠ 0) (hq : ∀ n, q (n + 1) ^ p = q n) (n : ℕ) : q n ≠ 0 := by
  induction n with
  | zero => exact h0
  | succ n ih => exact fun h => ih (by rw [← hq n, h, zero_pow (Fact.out : p.Prime).ne_zero])

theorem exists_tilt_untilt_eq_compatible_roots {q : ℕ → Qp p} (h1 : ‖q 0‖ ≤ 1) (hq : ∀ n, q (n + 1) ^ p = q n) :
    ∃ x : Fl p, ∀ n, ((rt n x).untilt : ℂ_[p]) = q n := by
  have hn := norm_le h1 hq
  obtain ⟨x, hx⟩ := ex_seq (p := p) (fun n => ⟨(q n : ℂ_[p]), (mem_padicComplexInt_iff_norm_le_one₃ _).2 (by
    rw [PadicComplex.norm_extends]; exact hn n)⟩) fun n => Subtype.ext (by
      change ((q (n + 1) : Qp p) : ℂ_[p]) ^ p = ((q n : Qp p) : ℂ_[p])
      rw [← hq n]; exact (map_pow (algebraMap (Qp p) ℂ_[p]) _ _).symm)
  exact ⟨x, fun n => by rw [hx n]⟩

theorem act_q {Q Z : Fl p} {q ζ : ℕ → Qp p} (hQ : ∀ n, ((rt n Q).untilt : ℂ_[p]) = q n)
    (hZ : ∀ n, ((rt n Z).untilt : ℂ_[p]) = ζ n) (h0 : ∀ n, q n ≠ 0) (g : Γ p) (c : ℤ_[p])
    (hg : ∀ n, g (q n) = ζ n ^ c.appr n * q n) :
    ∃ k : Fl p, σF g Q = k * Q ∧ ∀ n, (rt n k).untilt = (rt n Z).untilt ^ c.appr n := by
  obtain ⟨k, hk⟩ := (tilt_dvd_iff_nF_le Q (σF g Q)).2 (tiltNorm_galois₃ g Q).le
  refine ⟨k, by rw [hk, mul_comm], fun n => Subtype.ext ?_⟩
  have e1 := congrArg (fun x : Fl p => ((rt n x).untilt : ℂ_[p])) hk
  simp only [map_mul, rt_galois_comm, untilt_σF, MulMemClass.coe_mul] at e1
  change σC g ((rt n Q).untilt : ℂ_[p]) = _ at e1
  rw [hQ n, σC_coe, hg n] at e1
  have e2 : ((ζ n ^ c.appr n : Qp p) : ℂ_[p]) = (ζ n : ℂ_[p]) ^ c.appr n :=
    map_pow (algebraMap (Qp p) ℂ_[p]) _ _
  have e3 : ((ζ n ^ c.appr n * q n : Qp p) : ℂ_[p]) = (ζ n : ℂ_[p]) ^ c.appr n * (q n : ℂ_[p]) := by
    rw [← e2]; exact map_mul (algebraMap (Qp p) ℂ_[p]) _ _
  rw [e3] at e1
  have hq : ((q n : Qp p) : ℂ_[p]) ≠ 0 := by simpa using h0 n
  rw [SubmonoidClass.coe_pow, hZ n]
  exact mul_left_cancel₀ hq (e1.symm.trans (mul_comm _ _))

theorem log_eq_mul_cyclotomicPeriod {k Z : Fl p} {s c : ℤ_[p]}
    (hZ : ∀ n, (rt n Z).untilt = (rt n ((ep p ^ p) ^ (PadicInt.toZModPow n s).val)).untilt)
    (hk : ∀ n, (rt n k).untilt = (rt n Z).untilt ^ c.appr n) :
    logT k = algebraMap (Ainf p) _ (algebraMap _ _ (s * c)) * tC p := by
  refine logTeichmuller_eq_padicInt_mul_t (s * c) fun n => ?_
  have hp := (Fact.out : p.Prime)
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have h0 := isPrimitiveRoot_untilt_rt_ep_pow (p := p) n
  have e1 : ∀ v : ℕ, (rt n ((ep p ^ p) ^ v)).untilt = (rt n (ep p ^ p)).untilt ^ v := fun v => by
    rw [map_pow (rt n) (ep p ^ p) v, map_pow PreTilt.untilt]
  rw [hk, hZ, e1, e1, ← pow_mul]
  rw [(isOfFinOrder_iff_pow_eq_one.2 ⟨_, pow_pos hp.pos n, h0.pow_eq_one⟩).pow_eq_pow_iff_modEq,
    ← h0.eq_orderOf]
  refine (ZMod.natCast_eq_natCast_iff _ _ _).1 ?_
  rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, map_mul]
  rfl

theorem z_one {Z : Fl p} {ζ : ℕ → Qp p} (hZ : ∀ n, ((rt n Z).untilt : ℂ_[p]) = ζ n)
    (hζ : ∀ n, IsPrimitiveRoot (ζ n) (p ^ n)) : Z.untilt = 1 := by
  have h := hZ 0
  have h1 : ζ 0 = 1 := IsPrimitiveRoot.one_right_iff.1 (by simpa using hζ 0)
  rw [h1, tiltRoot_zero] at h
  exact Subtype.ext (by rw [h, OneMemClass.coe_one]; exact map_one (algebraMap (Qp p) ℂ_[p]))

theorem s_ne {Z : Fl p} {ζ : ℕ → Qp p} (hZ : ∀ n, ((rt n Z).untilt : ℂ_[p]) = ζ n)
    (hζ : ∀ n, IsPrimitiveRoot (ζ n) (p ^ n)) {s : ℤ_[p]}
    (hs : ∀ n, (rt n Z).untilt = (rt n ((ep p ^ p) ^ (PadicInt.toZModPow n s).val)).untilt) : s ≠ 0 := by
  rintro rfl
  have h := hs 1
  rw [map_zero, ZMod.val_zero, pow_zero, map_one, map_one] at h
  have h2 := hZ 1
  rw [h] at h2
  have h3 : ζ 1 = 1 := coe_inj (by rw [← h2, OneMemClass.coe_one]; exact (map_one (algebraMap (Qp p) ℂ_[p])).symm)
  exact (hζ 1).ne_one (by simpa using (Fact.out : p.Prime).one_lt) h3

end TiltRootOfUnitySystem
end
end SemistableCompatibility
end
section

open Ideal
open PadicHodge PadicHodge.Z PadicHodge.G BreuilKisin

namespace SemistableCompatibility
noncomputable section
namespace TateParameterPeriod
open PeriodRingLogarithm TeichmullerPowerCongruence TeichmullerLogExistence
variable {p : ℕ} [Fact p.Prime]

theorem exists_period_galois_eq_add_log_sub_log_kummer {Q : Fl p} {a b : ℕ} (hQ : nF Q ^ b = nF (pb p) ^ a) :
    ∃ (m : ℕ) (y : AmaxWithCoefficients p ℤ_[p]), 0 < m ∧ ∀ (g : Γ p) (k : Fl p), σF g Q = k * Q → k.untilt = 1 →
      (mσ ℤ_[p] g).M y = y + (b * m : ℕ) * cM p ℤ_[p] (logT k) -
        (a * m : ℕ) * cM p ℤ_[p] (logT (kummerCocycle₃ g)) := by
  have h3 : nF (Q ^ b) = nF (pb p ^ a) := by rw [tiltNorm_pow₃, tiltNorm_pow₃, hQ]
  obtain ⟨w, hw⟩ := (tilt_dvd_iff_nF_le (pb p ^ a) (Q ^ b)).2 h3.le
  have h4 : 0 < nF (pb p ^ a) := by rw [tiltNorm_pow₃, tiltNorm_pFlat₄]; exact pow_pos norm_p_padicComplex_pos a
  have hw1 : nF w = 1 := by
    have := congrArg nF hw
    rw [tiltNorm_mul₂, h3] at this
    exact (mul_eq_left₀ h4.ne').1 this.symm
  have hpa : pb p ^ a ≠ 0 := pow_ne_zero _ pFlat_ne_zero₇
  obtain ⟨n, hn, hJ⟩ := exists_tm_pow_sub_one_mem_J0 hw1
  set m := n * p with hm
  have hm0 : 0 < m := Nat.mul_pos hn (Fact.out : p.Prime).pos
  have hd : (p : AmaxWithCoefficients p ℤ_[p]) ^ 2 ∣ tmM (w ^ m) - 1 := by
    have := p2_dvd hJ 1
    rw [← pow_mul, one_mul, amax_map_teichmuller_sub_one] at this; exact this
  obtain ⟨X, hX⟩ := hd
  obtain ⟨y, hy⟩ := ex_lm hX
  have hd : (p : AmaxWithCoefficients p ℤ_[p]) ^ 2 ∣ tmM (w ^ m) - 1 := ⟨X, hX⟩
  refine ⟨m, y, hm0, fun g k hk hk1 => ?_⟩
  have e1 : k ^ b * w = kummerCocycle₃ g ^ a * σF g w := by
    have h5 : σF g (Q ^ b) = σF g (pb p ^ a * w) := congrArg _ hw
    simp only [map_pow, map_mul, hk, (galois_pb_eq_kum_mul_and_untilt_kum g).1, mul_pow] at h5
    rw [hw] at h5
    refine mul_left_cancel₀ hpa ?_
    linear_combination h5
  have e2 : tmM ((k ^ b) ^ m) * tmM (w ^ m) = tmM ((kummerCocycle₃ g ^ a) ^ m) * tmM (σF g (w ^ m)) := by
    have : (k ^ b) ^ m * w ^ m = (kummerCocycle₃ g ^ a) ^ m * σF g (w ^ m) := by
      rw [map_pow, ← mul_pow, ← mul_pow, e1]
    simp only [tmM, ← map_mul, this]
  have h1 := lm_map (mσ ℤ_[p] g).M hy
  rw [map_sub, map_one, mapAmax_apply_ainf, show (mσ ℤ_[p] g).f (tm (w ^ m)) = tm (σF g (w ^ m)) from galois_teichmuller_ainf g _] at h1
  have hkb : (k ^ b).untilt = 1 := by simp [hk1]
  have hga : (kummerCocycle₃ g ^ a).untilt = 1 := by simp [(galois_pb_eq_kum_mul_and_untilt_kum g).2]
  have hk' : ((k ^ b) ^ m).untilt = 1 := by simp [hk1]
  have hg' : ((kummerCocycle₃ g ^ a) ^ m).untilt = 1 := by simp [(galois_pb_eq_kum_mul_and_untilt_kum g).2]
  have d1 : (p : AmaxWithCoefficients p ℤ_[p]) ^ 2 ∣ tmM ((k ^ b) ^ m) - 1 := by
    have := p2_dvd (J_one hkb) n
    rwa [amax_map_teichmuller_sub_one] at this
  have d2 : (p : AmaxWithCoefficients p ℤ_[p]) ^ 2 ∣ tmM ((kummerCocycle₃ g ^ a) ^ m) - 1 := by
    have := p2_dvd (J_one hga) n
    rwa [amax_map_teichmuller_sub_one] at this
  have d3 : (p : AmaxWithCoefficients p ℤ_[p]) ^ 2 ∣ tmM (σF g (w ^ m)) - 1 := by
    have := map_dvd (mσ ℤ_[p] g).M hd
    rwa [map_pow, map_natCast, map_sub, map_one, mapAmax_apply_ainf,
      show (mσ ℤ_[p] g).f (tm (w ^ m)) = tm (σF g (w ^ m)) from galois_teichmuller_ainf g _] at this
  have A1 := lm_add (isLogOnePlusAmax_teichmuller_sub_one hk') hy d1 hd
  have A2 := lm_add (isLogOnePlusAmax_teichmuller_sub_one hg') h1 d2 d3
  have E : tmM ((k ^ b) ^ m) - 1 + (tmM (w ^ m) - 1) + (tmM ((k ^ b) ^ m) - 1) * (tmM (w ^ m) - 1) =
      tmM ((kummerCocycle₃ g ^ a) ^ m) - 1 + (tmM (σF g (w ^ m)) - 1) +
        (tmM ((kummerCocycle₃ g ^ a) ^ m) - 1) * (tmM (σF g (w ^ m)) - 1) := by
    linear_combination e2
  rw [E] at A1
  have := lm_uniq A1 A2
  rw [logTeichmuller_pow hkb, logTeichmuller_pow hk1, logTeichmuller_pow hga, logTeichmuller_pow (galois_pb_eq_kum_mul_and_untilt_kum g).2] at this
  simp only [map_mul, map_natCast] at this
  push_cast
  linear_combination -this

end TateParameterPeriod
end
end SemistableCompatibility
end
section

open Ideal
open PadicHodge PadicHodge.Z PadicHodge.G BreuilKisin

namespace SemistableCompatibility
noncomputable section
namespace PeriodRingScalarIdentities
open PeriodRingLogarithm TeichmullerPowerCongruence TeichmullerLogExistence
variable {p : ℕ} [Fact p.Prime]

theorem q_one {m b : ℕ} {s : ℤ_[p]} (hm : 0 < m) (hb : 0 < b) (hs : s ≠ 0) :
    BreuilKisin.GaloisInvariantsOfPeriods.qA ℤ_[p] (((m : ℚ_[p]) * (b : ℚ_[p]) * (s : ℚ_[p]))⁻¹) * ((b * m : ℕ) : BmaxPlusWithCoefficients p ℤ_[p]) * W.zB p ℤ_[p] s = 1 := by
  have hs' : (s : ℚ_[p]) ≠ 0 := by rwa [Ne, PadicInt.coe_eq_zero]
  have hm' : (m : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  have hb' : (b : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hb.ne'
  rw [← BreuilKisin.GaloisInvariantsOfPeriods.qA_coe_padicInt_eq_zB, ← map_natCast (BreuilKisin.GaloisInvariantsOfPeriods.qA ℤ_[p]), ← map_mul, ← map_mul, ← map_one (BreuilKisin.GaloisInvariantsOfPeriods.qA ℤ_[p])]
  congr 1
  push_cast
  field_simp

theorem q_two {m a b : ℕ} {s : ℤ_[p]} (hm : 0 < m) (hb : 0 < b) (hs : s ≠ 0) :
    BreuilKisin.GaloisInvariantsOfPeriods.qA ℤ_[p] (((m : ℚ_[p]) * (b : ℚ_[p]) * (s : ℚ_[p]))⁻¹) * ((a * m : ℕ) : BmaxPlusWithCoefficients p ℤ_[p]) =
      BreuilKisin.GaloisInvariantsOfPeriods.qA ℤ_[p] ((a : ℚ_[p]) / ((b : ℚ_[p]) * (s : ℚ_[p]))) := by
  have hs' : (s : ℚ_[p]) ≠ 0 := by rwa [Ne, PadicInt.coe_eq_zero]
  have hm' : (m : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  have hb' : (b : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hb.ne'
  rw [← map_natCast (BreuilKisin.GaloisInvariantsOfPeriods.qA ℤ_[p]), ← map_mul]
  congr 1
  push_cast
  field_simp

end PeriodRingScalarIdentities

namespace I
open PeriodRingLogarithm TeichmullerPowerCongruence TeichmullerLogExistence PeriodRingScalarIdentities

theorem kummerPeriodExists_holds : KummerPeriodExists := by
  intro p _ H q ζ c _ h0 h1 _ hq hζ hact
  obtain ⟨a, b, ha, hb, hab⟩ := TiltRootOfUnitySystem.ex_ab h0 h1
  obtain ⟨Q, hQ⟩ := TiltRootOfUnitySystem.exists_tilt_untilt_eq_compatible_roots h1.le hq
  have hζ0 : ζ 0 = 1 := IsPrimitiveRoot.one_right_iff.1 (by simpa using (hζ 0).1)
  obtain ⟨Z, hZ⟩ := TiltRootOfUnitySystem.exists_tilt_untilt_eq_compatible_roots (q := ζ) (by rw [hζ0, norm_one]) fun n => (hζ n).2
  have hZ1 := TiltRootOfUnitySystem.z_one hZ fun n => (hζ n).1
  obtain ⟨s, hs⟩ := exists_padicInt_untilt_rt_eq_ep_pow Z hZ1
  have hs0 := TiltRootOfUnitySystem.s_ne hZ (fun n => (hζ n).1) hs
  have hnQ : nF Q ^ b = nF (pb p) ^ a := by
    have h := hQ 0
    rw [tiltRoot_zero] at h
    rw [tiltNorm_pFlat₄, nF, h, PadicComplex.norm_extends, hab, norm_p_eq_norm_p_padicComplex]
  obtain ⟨m, y, hm, hy⟩ := TateParameterPeriod.exists_period_galois_eq_add_log_sub_log_kummer hnQ
  have hq0 := TiltRootOfUnitySystem.ne_zero h0 hq
  refine ⟨(a : ℚ_[p]) / ((b : ℚ_[p]) * (s : ℚ_[p])),
    BreuilKisin.GaloisInvariantsOfPeriods.qA ℤ_[p] (((m : ℚ_[p]) * (b : ℚ_[p]) * (s : ℚ_[p]))⁻¹) * mB p ℤ_[p] y, ?_, fun g hg => ?_⟩
  · have hs' : (s : ℚ_[p]) ≠ 0 := by rwa [Ne, PadicInt.coe_eq_zero]
    exact div_ne_zero (Nat.cast_ne_zero.2 ha.ne') (mul_ne_zero (Nat.cast_ne_zero.2 hb.ne') hs')
  obtain ⟨k, hk, hkn⟩ := TiltRootOfUnitySystem.act_q hQ hZ hq0 g (c g) (hact g hg)
  have hk1 : k.untilt = 1 := by
    have h := hkn 0
    rwa [tiltRoot_zero, tiltRoot_zero, hZ1, one_pow] at h
  have hT : mB p ℤ_[p] (cM p ℤ_[p] (logT k)) = W.zB p ℤ_[p] (s * c g) * tB p ℤ_[p] := by
    rw [TiltRootOfUnitySystem.log_eq_mul_cyclotomicPeriod hs hkn, map_mul, map_mul, cM_alg, tB]; rfl
  have eB : gB ℤ_[p] g (mB p ℤ_[p] y) = mB p ℤ_[p] y +
      ((b * m : ℕ) : BmaxPlusWithCoefficients p ℤ_[p]) * (W.zB p ℤ_[p] (s * c g) * tB p ℤ_[p]) -
        ((a * m : ℕ) : BmaxPlusWithCoefficients p ℤ_[p]) * logKummerCocycle ℤ_[p] g := by
    rw [show gB ℤ_[p] g (mB p ℤ_[p] y) = mB p ℤ_[p] ((mσ ℤ_[p] g).M y) from Mor.B_alg _ _,
      hy g k hk hk1]
    simp only [map_add, map_sub, map_mul, map_natCast, hT]
    rfl
  have q1 := q_one (p := p) hm hb hs0
  have q2 := q_two (p := p) (a := a) hm hb hs0
  rw [map_mul, BreuilKisin.GaloisInvariantsOfPeriods.gB_qA_eq, eB, map_mul]
  linear_combination (W.zB p ℤ_[p] (c g) * tB p ℤ_[p]) * q1 - logKummerCocycle ℤ_[p] g * q2

end I
end
end SemistableCompatibility
end
section

namespace SemistableCompatibility.I
theorem tateCurveMonodromyLargeJ_of_kummerExtensionSemistable (hK : T.KummerExtensionSemistable) : T.TateCurveMonodromyLargeJ :=
  mulZpC_of DeRhamReciprocity.N.tateUniformization_holds hK (fun p _ => PadicHodge.local_admissibility_laws p) (fun p _ => A.lawN p) fun p _ => A.weilDeligneLaws_holds p
theorem ellipticBlockGeneral_of_kummerExtensionSemistable (gal : RegularReciprocity.W0.GaloisRepOfForms False) (hK : T.KummerExtensionSemistable) : T.EllipticBlockGeneral :=
  ellipticBlockGeneral_of_tateCurveMonodromy gal (tateCurveMonodromyLargeJ_of_kummerExtensionSemistable hK) (stableLineCharacterIsDeRham_of DeRhamReciprocity.N.tateUniformization_holds) existsGoodPlaceElement_holds
end SemistableCompatibility.I
end
section

namespace SemistableCompatibility.I
theorem kummerExtensionSemistable_holds : T.KummerExtensionSemistable := kummerExtensionSemistable_of_kummerPeriodExists kummerPeriodExists_holds fun p _ => A.weilDeligneOfPeriodMatrix_holds p
theorem mulZpC : T.TateCurveMonodromyLargeJ := tateCurveMonodromyLargeJ_of_kummerExtensionSemistable kummerExtensionSemistable_holds
theorem ellipticBlockGeneral_of_galM (gal : RegularReciprocity.W0.GaloisRepOfForms False) : T.EllipticBlockGeneral := ellipticBlockGeneral_of_kummerExtensionSemistable gal kummerExtensionSemistable_holds
end SemistableCompatibility.I
end
