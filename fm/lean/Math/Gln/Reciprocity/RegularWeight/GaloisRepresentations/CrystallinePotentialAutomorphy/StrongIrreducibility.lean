import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CrystallinePotentialAutomorphy.StrongIrreducibilityReduction
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Polarisations.SymmetricPairing
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.AnalyticCurves
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.TypeAndThorneRelation
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.ArithmeticFrobenius
import Gln.Functoriality.SmallRank.EllipticCurves.Conductor.WeilDeligneTrivialLFactor
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Gln.Functoriality.SmallRank.Assembly.GaloisComparison.SteinbergCondition
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.PolarisedDeformations.TaylorWilesTransport
import Gln.Reciprocity.RegularWeight.FieldTheory.AuxiliaryFields.PadicComplexIsomorphism
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField

noncomputable section
namespace DeRhamReciprocity.N
namespace ComplexConjugationCharacter
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open LineCharacterDeRham TateModuleNonzeroMonodromy EllipticBigImage

theorem cc_sq {c : G} (hc : RegularReciprocity.St.IsComplexConjugationElement c) : c * c = 1 := by
  obtain ⟨φ, hφ⟩ := hc
  ext x
  apply φ.injective
  show φ (c (c x)) = φ x
  rw [hφ, hφ, star_star]

theorem cc_conj {c : G} (hc : RegularReciprocity.St.IsComplexConjugationElement c) : GreenbergWilesCohomology.Conj c := by
  obtain ⟨φ, hφ⟩ := hc
  exact ⟨φ, fun x => by rw [starRingEnd_apply]; exact hφ x⟩

theorem eig_root {K : Type*} [Field K] {A : Matrix (Fin 2) (Fin 2) K} {v : Fin 2 → K} {x : K} (h : A *ᵥ v = x • v)
    (hv : v ≠ 0) : A.charpoly.IsRoot x := by
  rw [Polynomial.IsRoot, Matrix.eval_charpoly]
  refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨v, hv, ?_⟩
  rw [Matrix.sub_mulVec, h, Matrix.scalar_apply]
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Matrix.diagonal, Fin.sum_univ_two]

variable {p : ℕ} [Fact p.Prime]

theorem eps_one : eps p (1 : G) = 1 := by
  have := LocalLiftingRing.B.eps_mul (l := p) 1 1
  rw [mul_one] at this
  have h0 : eps p (1 : G) ≠ 0 := by
    unfold AutomorphyLiftingStatement.eps
    rw [map_ne_zero_iff _ (algebraMap ℚ_[p] (Ql p)).injective, Ne, PadicInt.coe_eq_zero]
    exact Units.ne_zero _
  exact (mul_eq_left₀ h0).1 this.symm

theorem eps_pow (g : G) (t : ℕ) : eps p (g ^ t) = eps p g ^ t := by
  induction t with
  | zero => rw [pow_zero, pow_zero, eps_one]
  | succ t ih => rw [pow_succ, LocalLiftingRing.B.eps_mul, ih, pow_succ]

theorem eps_cc {c : G} (hc : c * c = 1) (g : G) : eps p (c * g * c) = eps p g := by
  rw [LocalLiftingRing.B.eps_mul, LocalLiftingRing.B.eps_mul, mul_comm (eps p c), mul_assoc, ← LocalLiftingRing.B.eps_mul, hc, eps_one, mul_one]

omit [Fact p.Prime] in
theorem nat_ne {P : Ideal Zb} (s : G) (hp : (p : Zb) ∉ P) : (p : Zb) ∉ s • P := by
  intro h
  apply hp
  have := Ideal.mem_pointwise_smul_iff_inv_smul_mem.1 h
  have e : s⁻¹ • (p : Zb) = p := map_natCast (MulSemiringAction.toRingHom G Zb s⁻¹) p
  rwa [e] at this

theorem dec_cc {c : G} (hc : c * c = 1) {P : Ideal Zb} {g : G} (hg : g ∈ Dec (c • P)) : c * g * c ∈ Dec P := by
  have hg' : g • c • P = c • P := hg
  show (c * g * c) • P = P
  rw [mul_smul, mul_smul, hg', ← mul_smul, hc, one_smul]

theorem dec_cc' {c : G} (hc : c * c = 1) {P : Ideal Zb} {g : G} (hg : g ∈ Dec P) : c * g * c ∈ Dec (c • P) := by
  have hg' : g • P = P := hg
  show (c * g * c) • c • P = c • P
  rw [← mul_smul, mul_assoc, hc, mul_one, mul_smul, hg']

theorem norm_sq_eq_one_of_eq_one_or_neg_one {ι : Ql p ≃+* ℂ} {x : Ql p} (h : x = 1 ∨ x = -1) : ‖ι x‖ ^ 2 = 1 := by
  rcases h with h | h <;> simp [h]

end ComplexConjugationCharacter
end DeRhamReciprocity.N
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField

noncomputable section
namespace DeRhamReciprocity.N
namespace ElementWeightZero
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open LineCharacterDeRham TateModuleNonzeroMonodromy EllipticBigImage ComplexConjugationCharacter

theorem cpow {c g : G} (hc : c * c = 1) (t : ℕ) : (c * g * c) ^ t = c * g ^ t * c := by
  induction t with
  | zero => simp [hc]
  | succ t ih =>
    rw [pow_succ, ih, pow_succ]
    simp only [mul_assoc]
    rw [← mul_assoc c c, hc, one_mul]

theorem uEl_of (tX : EllipticTateModule.T.TateModuleExistence) (mZ : TotallyRealModularity.TateModuleNonIntegralJ) (eI : EzI) (hNz : CurveWithPrescribedPoles.ENz) : UEl := by
  intro hPur p _ M _ U W e ρ v χ hL ι N hN hMN
  have ovr := hL.curveCondition.ovr
  have fM := ovr.fd
  obtain ⟨P₀, hP₀U⟩ := hL.ne
  obtain ⟨hP₀, hp₀⟩ := hL.plc.max P₀ hP₀U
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
  have j₀ : ¬ TotallyRealModularity.IsJIntegralAt W P₀ := (hL.curveCondition.mul P₀ hP₀ hp₀).2 hP₀U
  have cU₀ := InvariantLineCharacter.chi_U mZ eI hL hP₀ hp₀ j₀
  by_cases hU1 : P₁ ∈ U
  · have cU₁ := InvariantLineCharacter.chi_U mZ eI hL hP₁ hp₁ ((hL.curveCondition.mul P₁ hP₁ hp₁).2 hU1)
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
      hU1 ((hNz p M U W e ρ hL.fd hL.plc ⟨P₀, hP₀U⟩ hL.curveCondition hL.tate P₁ hP₁ hp₁).1 h)
    obtain ⟨N', hMN', fN', hpur⟩ := hPur p ι M U W e ρ hL.fd hL.plc ⟨P₀, hP₀U⟩ hL.curveCondition hL.tate P₁ hP₁ hp₁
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
        rw [cpow hcc]; simp only [← mul_assoc, hcc, one_mul]; rw [mul_assoc, hcc, mul_one]
      rw [e, chipow φ φM t, map_pow, norm_pow, ← pow_mul, mul_comm, pow_mul, hi]
      rw [show ((((0 : ℤ) - 1 : ℤ)) : ℝ) = -1 by norm_num, Real.rpow_neg_one, inv_pow]

end ElementWeightZero
end DeRhamReciprocity.N
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.N
namespace AdjointUnipotentIrreducibility

theorem adjointUnipotentIrreducible_holds : AdU := AdjointUnipotentConjugation.adjointUnipotentIrreducible_aux

theorem eIrr_of (tX : EllipticTateModule.T.TateModuleExistence) (mZ : TotallyRealModularity.TateModuleNonIntegralJ) (eI : EllipticBigImage.EzI) (hNz : CurveWithPrescribedPoles.ENz) (hP : CurveWithPrescribedPoles.EllipticPurityWeightOne)
    (hA : LineCharacterDeRham.LineCharacterIsDeRham) (hB : LineCharacterDeRham.PsiEps) (hG : LineCharacterDeRham.ExistsElementWeightHalf) : EllipticStronglyIrreducible :=
  StrongIrreducibilityAssembly.eIrr_of tX StrongIrreducibilityAssembly.nrm_holds (StrongIrreducibilityAssembly.eUni_of mZ eI)
    (IrreducibilityOverBaseField.ellipticCohomologyIrreducible_of_line_character mZ eI hA hB
      (IrreducibilityOverBaseField.noCyclotomicPowerLocal_of_exists_elements (fun p _ => PadicComplexIso.io p) hG (ElementWeightZero.uEl_of tX mZ eI hNz)) hP)

end AdjointUnipotentIrreducibility
end DeRhamReciprocity.N

end
end
