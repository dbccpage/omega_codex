import Gln.Reciprocity.RegularWeight.GaloisRepresentations.AutomorphyLifting.HeckeCongruenceSubgroup
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.GramDeterminantReducible
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.AutomorphyLifting.GramSpanning
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.AutomorphyLifting.MultiplierConjugation
import Gln.Reciprocity.RegularWeight.Algebra.Polynomials.IntegralExtensionHomomorphism
import Gln.Reciprocity.RegularWeight.Algebra.Patching.LimitOfModels
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.GaloisPoints.TorsionToGalois
import Gln.Reciprocity.RegularWeight.Algebra.Patching.FirstOrderDeterminant
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.AutomorphyLifting.RepresentationFromTraces
section

open scoped Matrix Classical TensorProduct IsMulCommutative
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res

noncomputable section
namespace FramedDeformation.HeckePolynomialCongruenceModPrimePow
open FramedDeformation.DefiniteSystemTruncation FramedDeformation.UnramifiedSmoothConstituents
variable {l : ℕ} [Fact l.Prime] {m : ℕ} {E : Cf l} {D : GlobalLiftingData l E m} {q : ℕ} {Q : TaylorWilesPrimes q} {C : LocalRepCondition l m}
  {I : Type} {φ : I → G}

def tS (H : DefiniteHeckeModuleLevel E D Q C I φ) : Set (Module.End (OE E) H.M) := Set.range fun g : Gal D.L => H.t g

theorem mul_comm_of_mem_tS (H : DefiniteHeckeModuleLevel E D Q C I φ) : ∀ a ∈ tS H, ∀ c ∈ tS H, a * c = c * a := by
  rintro _ ⟨g, rfl⟩ _ ⟨h, rfl⟩
  exact FramedDeformation.HeckeAlgebraCommutative.tComm H g h g.2 h.2

def heckePolynomialEval (H : DefiniteHeckeModuleLevel E D Q C I φ) : MvPolynomial (Gal D.L) (OE E) →ₐ[OE E] Module.End (OE E) H.M :=
  haveI := CompatibilityTheory.Algebra.isMulCommutative_adjoin (OE E) (mul_comm_of_mem_tS H)
  (Algebra.adjoin (OE E) (tS H)).val.comp
    (MvPolynomial.aeval fun g : Gal D.L => (⟨H.t g, Algebra.subset_adjoin ⟨g, rfl⟩⟩ : Algebra.adjoin (OE E) (tS H)))

theorem tEv_X (H : DefiniteHeckeModuleLevel E D Q C I φ) (g : Gal D.L) : heckePolynomialEval H (X g) = H.t g := by
  simp [heckePolynomialEval]

def IsZeroModPrimePow (H : DefiniteHeckeModuleLevel E D Q C I φ) (b : ℕ) (f : Module.End (OE E) H.M) : Prop := ∀ v, ∃ v', f v = (l : OE E) ^ b • v'

theorem cg_zero (H : DefiniteHeckeModuleLevel E D Q C I φ) (b : ℕ) : IsZeroModPrimePow H b 0 := fun _ => ⟨0, by simp⟩

theorem cg_add (H : DefiniteHeckeModuleLevel E D Q C I φ) (b : ℕ) {f g : Module.End (OE E) H.M} (hf : IsZeroModPrimePow H b f) (hg : IsZeroModPrimePow H b g) :
    IsZeroModPrimePow H b (f + g) := by
  intro v
  obtain ⟨a, ha⟩ := hf v
  obtain ⟨c, hc⟩ := hg v
  exact ⟨a + c, by simp [ha, hc, smul_add]⟩

theorem cg_mulL (H : DefiniteHeckeModuleLevel E D Q C I φ) (b : ℕ) (f : Module.End (OE E) H.M) {g : Module.End (OE E) H.M}
    (hg : IsZeroModPrimePow H b g) : IsZeroModPrimePow H b (f * g) := by
  intro v
  obtain ⟨c, hc⟩ := hg v
  exact ⟨f c, by simp [hc]⟩

theorem cg_mulR (H : DefiniteHeckeModuleLevel E D Q C I φ) (b : ℕ) {f : Module.End (OE E) H.M} (g : Module.End (OE E) H.M)
    (hf : IsZeroModPrimePow H b f) : IsZeroModPrimePow H b (f * g) := fun v => hf (g v)

end FramedDeformation.HeckePolynomialCongruenceModPrimePow
end
end
section

open scoped Matrix Classical TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res

noncomputable section
namespace FramedDeformation.HeckePolynomialScalars
open FramedDeformation.DefiniteSystemTruncation FramedDeformation.UnramifiedSmoothConstituents FramedDeformation.HeckePolynomialCongruenceModPrimePow
variable {l : ℕ} [Fact l.Prime] {m : ℕ} {E : Cf l} {D : GlobalLiftingData l E m} {q : ℕ} {Q : TaylorWilesPrimes q} {C : LocalRepCondition l m}
  {I : Type} {φ : I → G}

def pg (H : DefiniteHeckeModuleLevel E D Q C I φ) (b : ℕ) (g : Gal D.L) : THk E I q m :=
  Classical.choose (FramedDeformation.NewtonHeckeAlgebra.den_holds l E m D Q C I φ H b g g.2)

theorem exists_t_sub_act_pg_eq_pow_smul (H : DefiniteHeckeModuleLevel E D Q C I φ) (b : ℕ) (g : Gal D.L) :
    ∀ v : H.M, ∃ v', H.t g v - H.act (pg H b g) v = (l : OE E) ^ b • v' :=
  Classical.choose_spec (FramedDeformation.NewtonHeckeAlgebra.den_holds l E m D Q C I φ H b g g.2)

theorem cgP (H : DefiniteHeckeModuleLevel E D Q C I φ) (b : ℕ) (P : MvPolynomial (Gal D.L) (OE E)) :
    IsZeroModPrimePow H b (heckePolynomialEval H P - H.act (MvPolynomial.aeval (pg H b) P)) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes, AlgHom.commutes, sub_self]
    exact cg_zero H b
  | add p r hp hr =>
    rw [map_add, map_add, map_add, add_sub_add_comm]
    exact cg_add H b hp hr
  | mul_X p g hp =>
    rw [map_mul, map_mul, map_mul, tEv_X, MvPolynomial.aeval_X]
    have : heckePolynomialEval H p * H.t g - H.act (aeval (pg H b) p) * H.act (pg H b g) =
        heckePolynomialEval H p * (H.t g - H.act (pg H b g)) + (heckePolynomialEval H p - H.act (aeval (pg H b) p)) * H.act (pg H b g) := by
      noncomm_ring
    rw [this]
    refine cg_add H b (cg_mulL H b _ fun v => ?_) (cg_mulR H b _ hp)
    obtain ⟨v', hv⟩ := exists_t_sub_act_pg_eq_pow_smul H b g v
    exact ⟨v', by simpa using hv⟩

theorem scP (H : DefiniteHeckeModuleLevel E D Q C I φ) (x : H.Xc) (P : MvPolynomial (Gal D.L) (OE E)) :
    ∀ w ∈ H.W x, (heckePolynomialEval H P).baseChange (Ql l) w =
      (MvPolynomial.aeval (fun g : Gal D.L => fun j => (rl H j g).trace) P : H.Xc → Ql l) x • w := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    intro w _
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
      LinearMap.baseChange_smul, LinearMap.baseChange_one]
    simp [Algebra.algebraMap_eq_smul_one]
  | add p r hp hr =>
    intro w hw
    rw [map_add, map_add, LinearMap.baseChange_add, LinearMap.add_apply, hp w hw, hr w hw, Pi.add_apply, add_smul]
  | mul_X p g hp =>
    intro w hw
    rw [map_mul, map_mul, tEv_X, MvPolynomial.aeval_X, LinearMap.baseChange_mul, Module.End.mul_apply,
      H.tr g g.2 x w hw, LinearMap.map_smul, hp w hw, Pi.mul_apply, smul_smul, mul_comm]
    rfl

end FramedDeformation.HeckePolynomialScalars
end
end
section

open scoped Matrix Classical TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res

noncomputable section
namespace FramedDeformation.NewtonHeckeAlgebra
open FramedDeformation.DefiniteSystemTruncation FramedDeformation.UnramifiedSmoothConstituents FramedDeformation.HeckePolynomialCongruenceModPrimePow FramedDeformation.HeckePolynomialScalars

theorem tAlg_holds : FramedDeformation.NewtonHeckeAlgebra.T.TraceAlgebraOperators := by
  intro l _ E m D q Q C I φ H δ b
  have hδ : (δ : H.Xc → Ql l) ∈
      (MvPolynomial.aeval (R := OE E) fun g : Gal D.L => fun j => (rl H j g).trace).range := by
    rw [← Algebra.adjoin_range_eq_range_aeval]
    exact δ.2
  obtain ⟨P, hP⟩ := hδ
  have hPδ : MvPolynomial.aeval (trE E _ (rl H)) P = δ := by
    apply Subtype.ext
    have := congrArg (fun F => F P) (MvPolynomial.comp_aeval (R := OE E) (trE E (Gal D.L) (rl H)) (trA E (Gal D.L) (rl H)).val)
    simp only [AlgHom.comp_apply] at this
    rw [← hP]
    exact this
  refine ⟨heckePolynomialEval H P, MvPolynomial.aeval (pg H b) P, ?_, ?_, ?_⟩
  · intro x w hw
    rw [scP H x P w hw]
    congr 1
    rw [← hP]
    rfl
  · intro v
    obtain ⟨v', hv⟩ := cgP H b P v
    exact ⟨v', by simpa using hv⟩
  · intro E' hE k x θ hx hθ hg
    rw [← hPδ]
    have key : x.comp (MvPolynomial.aeval (pg H b) : MvPolynomial (Gal D.L) (OE E) →ₐ[OE E] THk E I q m).toRingHom =
        θ.comp (MvPolynomial.aeval (trE E _ (rl H))).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro o
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C]
        rw [MvPolynomial.algebraMap_eq, hx, Algebra.algebraMap_eq_smul_one, hθ, map_one, mul_one]
      · intro g
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X]
        exact (hg g (pg H b g) (exists_t_sub_act_pg_eq_pow_smul H b g)).symm
    exact congrArg (fun F => F P) key

end FramedDeformation.NewtonHeckeAlgebra
end
end
section

theorem FramedDeformation.UnramifiedSmoothConstituents.twId_holds (hGr : FramedDeformation.TruncationLift.T.Gram) : FramedDeformation.UnramifiedSmoothConstituents.T.TwId :=
  FramedDeformation.TruncationReduction.twId_of FramedDeformation.MembershipDivisibility.mem_holds
    (FramedDeformation.TruncationReduction.keyC_of FramedDeformation.MembershipDivisibility.mem_holds FramedDeformation.NewtonHeckeAlgebra.newtonHecke_statement_holds FramedDeformation.NewtonHeckeAlgebra.den_holds FramedDeformation.HeckeOperatorIdentities.gramOperatorIdentities_holds FramedDeformation.NewtonHeckeAlgebra.tAlg_holds
      FramedDeformation.MembershipDivisibility.div_holds (FramedDeformation.NewtonHeckeAlgebra.xiN_holds FramedDeformation.NewtonHeckeAlgebra.newtonHecke_statement_holds))
    FramedDeformation.NewtonHeckeAlgebra.newton_identities_with_loss hGr

end
section

open scoped Matrix Classical TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res

noncomputable section
namespace FramedDeformation.CoefficientHomScaling
open FramedDeformation.DefiniteSystemTruncation FramedDeformation.UnramifiedSmoothConstituents FramedDeformation.TruncationLift
variable {l : ℕ} [Fact l.Prime] {m : ℕ}

theorem hom_one {S : Subgroup G} {ρ : Rep m (Ol l)} (h : IsHom S ρ) : ρ 1 = 1 := by
  have h1 := h 1 S.one_mem 1 S.one_mem
  simpa using h1

def SubgroupRepMonoidHom {S : Subgroup G} (ρ : Rep m (Ol l)) (h : IsHom S ρ) : S →* Matrix (Fin m) (Fin m) (Ql l) where
  toFun g := (gen ρ g).val
  map_one' := by simp [gen, hom_one h]
  map_mul' a b := by
    show (gen ρ ((a : G) * b)).val = (gen ρ a).val * (gen ρ b).val
    simp [gen, h a a.2 b b.2]

theorem blk {A : Type} [CommRing A] {pol : Prop} {L : Fld} {S : Subgroup G} {a : G → A} {ρ : G → BlockMatrix₃ m A}
    (hρ : IsBlockInducedHom pol L S a ρ) {g h : G} (hgS : g ∈ S) (hhS : h ∈ S) (hgL : g ∈ Gal L) :
    (ρ (g * h)).toBlocks₁₁ = (ρ g).toBlocks₁₁ * (ρ h).toBlocks₁₁ := by
  have z : ∀ i k, ρ g (Sum.inl i) (Sum.inr k) = 0 := fun i k => by
    simpa [Matrix.toBlocks₁₂] using congrFun (congrFun (hρ.ev g hgS hgL).1 i) k
  rw [hρ.hom g hgS h hhS]
  ext i j
  simp [Matrix.toBlocks₁₁, Matrix.mul_apply, Fintype.sum_sum_type, z]

theorem blk_map {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (M : BlockMatrix₃ m A) :
    (M.map f).toBlocks₁₁ = M.toBlocks₁₁.map f := by
  ext i j; rfl

theorem tr_map {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (M : Matrix (Fin m) (Fin m) A) :
    (M.map f).trace = f M.trace := by
  simp [Matrix.trace, map_sum]

theorem truncReduce_truncReduce {E' : Cf l} {k K₁ K : ℕ} (h₁ : K ≤ K₁) (h₂ : K₁ ≤ k) (z : Trc E' k) :
    rdc E' h₁ (rdc E' h₂ z) = rdc E' (h₁.trans h₂) z := by
  obtain ⟨o, rfl⟩ := Ideal.Quotient.mk_surjective z
  simp [rdc, Ideal.Quotient.factor_mk]

theorem truncReduce_mk {E' : Cf l} {k K : ℕ} (h : K ≤ k) (o : OE E') : rdc E' h (mkT E' k o) = mkT E' K o := by
  simp [rdc, Ideal.Quotient.factor_mk]

theorem l_le_one : ‖(l : Ql l)‖ ≤ 1 := by
  simpa using LocalLiftingRing.nle ((l : OE (⊥ : Cf l)))

def padicIntToIntegers₇ (E' : Cf l) (z : ℤ_[l]) : OE E' :=
  ⟨algebraMap ℤ_[l] (Ql l) z, LocalLiftingRing.mem_coefficientRing_iff.2 ⟨by
    rw [IsScalarTower.algebraMap_apply ℤ_[l] ℚ_[l] (Ql l)]; exact E'.algebraMap_mem _, by
    rw [IsScalarTower.algebraMap_apply ℤ_[l] ℚ_[l] (Ql l)]
    erw [PadicAlgCl.norm_extends]; exact PadicInt.norm_le_one z⟩⟩

theorem padicInt_smul_eq_oc_mul (E' : Cf l) (z : ℤ_[l]) (u : Ql l) : z • u = ((padicIntToIntegers₇ E' z : OE E') : Ql l) * u :=
  Algebra.smul_def _ _

end FramedDeformation.CoefficientHomScaling
end
end
section

open scoped Matrix Classical TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res

noncomputable section
namespace FramedDeformation.TraceSumNormBound
open FramedDeformation.DefiniteSystemTruncation FramedDeformation.UnramifiedSmoothConstituents FramedDeformation.TruncationLift FramedDeformation.TruncationLiftBounds FramedDeformation.CoefficientHomScaling
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ}

theorem norm_trace_combination_lift_le {D : GlobalLiftingData l E m} {q : ℕ} {Q : TaylorWilesPrimes q} {C : LocalRepCondition l m} {I : Type} {φ : I → G} (H : DefiniteHeckeModuleLevel E D Q C I φ)
    {E' : Cf l} {k K : ℕ} (hKk : K ≤ k) {hE : E ≤ E'} (θ : trA E (Gal D.L) (rl H) →+* Trc E' k)
    (hθo : ∀ (o : OE E) y, θ (o • y) = mkT E' k ⟨o, hE o.2.1, o.2.2⟩ * θ y) (δ : trA E (Gal D.L) (rl H))
    (hδ : ∀ j, ¬ Irr (Gal D.L) (gen (H.r j)) → (δ : H.Xc → Ql l) j = 0) (w : OE E') (a₀ : ℕ)
    (hw : θ δ * mkT E' k w = mkT E' k ((l : OE E') ^ a₀))
    (A : Gal D.L → Matrix (Fin m) (Fin m) (Trc E' K)) (hA : ∀ g, (A g).trace = rdc E' hKk (θ (trE E _ (rl H) g)))
    (c : Gal D.L →₀ ℤ_[l])
    (hc : ∀ j : {j : H.Xc // Irr (Gal D.L) (gen (H.r j))},
      (c.sum fun x β => β • (SubgroupRepMonoidHom (H.r j.1) (H.cont j.1).1 x).trace) = 0) :
    ‖((l : Ql l) ^ a₀) * c.sum fun x β => β • (lf (A x)).trace‖ ≤ ‖(l : Ql l)‖ ^ K := by
  set y : trA E (Gal D.L) (rl H) := c.sum fun x β => padicIntToIntegers₇ E β • trE E _ (rl H) x with hy
  have hy0 : δ * y = 0 := by
    apply Subtype.ext
    funext j
    by_cases hj : Irr (Gal D.L) (gen (H.r j))
    · have h1 := hc ⟨j, hj⟩
      have h2 : (y : H.Xc → Ql l) j = 0 := by
        rw [← h1, hy, Finsupp.sum, Finsupp.sum]
        simp [trE, rl, SubgroupRepMonoidHom, padicInt_smul_eq_oc_mul E, Algebra.smul_def]
        rfl
      simp [h2]
    · simp [hδ j hj]
  have h3 : mkT E' k ((l : OE E') ^ a₀) * θ y = 0 := by
    rw [← hw, mul_comm (θ δ), mul_assoc, ← map_mul, hy0, map_zero, mul_zero]
  have h4 : θ y = c.sum fun x β => mkT E' k (padicIntToIntegers₇ E' β) * θ (trE E _ (rl H) x) := by
    rw [hy, Finsupp.sum, map_sum]; simp only [hθo]; rfl
  set s : OE E' := c.sum fun x β => padicIntToIntegers₇ E' β * ∑ i, truncationLift₂ (A x i i) with hs
  have h5 : (c.sum fun x β => β • (lf (A x)).trace) = ((s : OE E') : Ql l) := by
    rw [hs, Finsupp.sum, Finsupp.sum]
    simp [padicInt_smul_eq_oc_mul E', lf, Matrix.trace]
  have h6 : mkT E' K ((l : OE E') ^ a₀ * s) = mkT E' K 0 := by
    have h7 := congrArg (rdc E' hKk) h3
    rw [map_mul, truncReduce_mk, h4, Finsupp.sum, map_sum, map_zero] at h7
    rw [map_zero, map_mul, hs, Finsupp.sum, map_sum]
    rw [← h7]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_mul, map_mul, truncReduce_mk, ← hA, map_sum]
    simp [mk_truncationLift, Matrix.trace]
  have h8 := nr_mk h6
  rw [h5]
  push_cast at h8
  simpa using h8

end FramedDeformation.TraceSumNormBound
end
end
section

open scoped Matrix Classical TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res

noncomputable section
namespace FramedDeformation.WeightBoxConclusion
open FramedDeformation.DefiniteSystemTruncation FramedDeformation.UnramifiedSmoothConstituents FramedDeformation.TruncationLift FramedDeformation.TruncationLiftBounds FramedDeformation.CoefficientHomScaling FramedDeformation.TraceSumNormBound

theorem torsionBoxCondition_of (hG : FramedDeformation.TruncationLift.T.Gram) (hS : FramedDeformation.TruncationLift.T.Span) : FramedDeformation.UnramifiedSmoothConstituents.T.TorsionBoxCondition := by
  intro l _ E m D C hOk polarization_condition _
  obtain ⟨aG, εG, hεG, hG'⟩ := hG l E m D C hOk polarization_condition
  obtain ⟨aS, εS, hεS, eS, hS'⟩ := hS l E m D C hOk polarization_condition
  refine ⟨aG + aS, min εG εS, lt_min hεG hεS, eS, ?_⟩
  intro a q d Q n I φ H E' hE k b K x t η ε' e' r hε he hHy hB P hP hlP
  have hB0 := hB
  obtain ⟨θ, K₁, hK, hk, ρB, hKd, hθo, hθx, hθi, hgh, htr, hr⟩ := hB0
  obtain ⟨δ, hδ, w, hw⟩ := hG' a q Q n I φ H E' hE k b K x t η ε' e' (hε.trans (min_le_left _ _)) hHy θ hθo hθx hθi
  have hLF : Gal D.L ≤ Gal D.F := CharactersWithLocalConditions.Gal_anti hOk.cm.le
  have hrb : ∀ g, (r g).toBlocks₁₁ = (ρB g).toBlocks₁₁.map (rdc E' hK) := fun g => by
    rw [hr g]; exact blk_map _ _
  have hmul : ∀ g h : Gal D.L, (r ((g : G) * h)).toBlocks₁₁ = (r g).toBlocks₁₁ * (r h).toBlocks₁₁ := by
    intro g h
    rw [hrb, hrb, hrb, blk hgh (hLF g.2) (hLF h.2) g.2, Matrix.map_mul]
  have hP' : loc D.L P ≤ Gal D.L := inf_le_right
  have hPm : P.IsMaximal := hOk.reps.1 P hP
  have hl1 : ‖(l : Ql l)‖ ≤ 1 := l_le_one
  refine ⟨Gal D.L, inferInstance, {j : H.Xc // Irr (Gal D.L) (gen (H.r j))}, Fintype.ofFinite _,
    fun j => SubgroupRepMonoidHom (H.r j.1) (H.cont j.1).1, fun g => lf (r g).toBlocks₁₁, fun j => H.r j.1,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    exact ⟨⟨fun u hu v hv => (H.cont j.1).1 u (hP' hu) v (hP' hv), (H.cont j.1).2.mono fun _ h => hP' h⟩,
      H.loc j.1 j.2 P hPm hlP⟩
  · intro g hg
    exact ⟨⟨g, hP' hg⟩, fun j => rfl, fun i i' o ho => norm_sub_matrixLift_le _ i i' o ho⟩
  · intro g; exact matrixLift_small _
  · intro g h
    show CrystallineBox.Small K (lf (r ((g : G) * h)).toBlocks₁₁ - lf (r g).toBlocks₁₁ * lf (r h).toBlocks₁₁)
    rw [hmul]; exact matrixLift_mul_sub_small _ _
  · intro Y hY
    have hY' : CrystallineBox.Small 0 (((l : Ql l) ^ aG) • Y) := fun i j => by
      rw [Matrix.smul_apply, smul_eq_mul, norm_mul, norm_pow]
      exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) hl1) (norm_nonneg _) (by simpa using hY i j)
    obtain ⟨c, hc1, hc2⟩ := hS' a q d Q n I φ H E' hE k b K x t η ε' e' r (hε.trans (min_le_right _ _)) he hHy hB _ hY'
    refine ⟨c, hc1, ?_⟩
    rwa [pow_add, mul_comm, ← smul_smul]
  · intro c hc
    have hA : ∀ g : Gal D.L, (r g).toBlocks₁₁.trace = rdc E' (hK.trans hk) (θ (trE E _ (rl H) g)) := fun g => by
      rw [hrb, tr_map, htr, truncReduce_truncReduce]
    have h1 := norm_trace_combination_lift_le H (hK.trans hk) (hE := hE) θ hθo δ hδ w aG hw (fun g => (r g).toBlocks₁₁) hA c hc
    rw [pow_add, mul_comm ((l : Ql l) ^ aG), mul_assoc, norm_mul, norm_pow]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hl1)).trans h1

end FramedDeformation.WeightBoxConclusion
end
end
section

open scoped Matrix Classical TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res

noncomputable section
namespace FramedDeformation.TraceDifferenceNearness
open FramedDeformation.DefiniteSystemTruncation FramedDeformation.UnramifiedSmoothConstituents FramedDeformation.TruncationLift FramedDeformation.CoefficientHomScaling
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ}

theorem tr_diff {R : Type} [CommRing R] (A B : Matrix (Fin m) (Fin m) R) :
    (A * B).trace - A.trace = ∑ i, ∑ j, A i j * (B - 1) j i := by
  rw [← Matrix.trace_sub, show A * B - A = A * (B - 1) by rw [mul_sub, mul_one]]
  simp [Matrix.trace, Matrix.mul_apply]

theorem near {D : GlobalLiftingData l E m} {C : LocalRepCondition l m} {q : ℕ} {Q : TaylorWilesPrimes q} {n : ℕ} {I : Type} {φ : I → G}
    {H : DefiniteHeckeModuleLevel E D Q C I φ} {E' : Cf l} {hE : E ≤ E'} {k b K : ℕ} {x : THk E I q m →+* Trc E' k}
    {t : Fin q × Fin m → (OE E')ˣ} {η : Fin q → OE E'} {ε' : ℝ} {a e' : ℕ}
    (hOk : D.Ok) (hHy : ApproxLocalGlobalHypotheses D C Q n H hE k b K x t η ε' a e') (θ : trA E (Gal D.L) (rl H) →+* Trc E' k)
    (hθi : ∀ (g : Gal D.L) (N₀ : Fld), FiniteDimensional ℚ N₀ →
      ∃ i, θ (trE E _ (rl H) g) = x (X (Sum.inl i)) ∧ φ i * g ∈ Gal N₀)
    (g : Gal D.L) {ε : ℝ} (hε : 0 < ε) :
    HasRepresentativeNear (max ε' ε) (θ (trE E _ (rl H) g)) ((D.R' g).toBlocks₁₁.trace : Ql l) := by
  obtain ⟨N, hN, hc⟩ := hOk.lift.cont ε hε
  obtain ⟨i, hi, hφ⟩ := hθi g N hN
  obtain ⟨o, ho, hno⟩ := hHy.2.2.2.2.2.2.2.2.2.1 i
  refine ⟨o, ho.trans hi.symm, ?_⟩
  have hφL : φ i ∈ Gal D.L := (H.frob i).1
  have hhL : φ i * (g : G) ∈ Gal D.L := mul_mem hφL g.2
  have hgeq : (g : G) = (φ i)⁻¹ * (φ i * g) := by group
  have hLF : Gal D.L ≤ Gal D.F := CharactersWithLocalConditions.Gal_anti hOk.cm.le
  have hb := blk hOk.lift.gh (hLF (inv_mem hφL)) (hLF hhL) (inv_mem hφL)
  set A := (D.R' (φ i)⁻¹).toBlocks₁₁ with hA
  set B := (D.R' (φ i * g)).toBlocks₁₁ with hB
  have hB1 : ∀ u v, ‖(((B - 1) u v : OE E) : Ql l)‖ ≤ ε := by
    intro u v
    have := hc _ (hLF hhL) hφ (Sum.inl u) (Sum.inl v)
    simpa [hB, Matrix.toBlocks₁₁, Matrix.one_apply] using this
  have hd : (((D.R' g).toBlocks₁₁.trace - A.trace : OE E) : Ql l) =
      ∑ u, ∑ v, ((A u v : OE E) : Ql l) * (((B - 1) v u : OE E) : Ql l) := by
    rw [hgeq, hb, tr_diff]; push_cast; rfl
  have hdn : ‖(((D.R' g).toBlocks₁₁.trace - A.trace : OE E) : Ql l)‖ ≤ ε := by
    rw [hd]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hε.le fun u _ => ?_
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hε.le fun v _ => ?_
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (LocalLiftingRing.nle _)).trans (hB1 v u)
  have hsplit : (o : Ql l) - ((D.R' g).toBlocks₁₁.trace : Ql l) =
      ((o : Ql l) - (A.trace : Ql l)) + -(((D.R' g).toBlocks₁₁.trace - A.trace : OE E) : Ql l) := by
    push_cast; ring
  rw [hsplit]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans ?_
  rw [norm_neg]
  exact max_le_max hno hdn

end FramedDeformation.TraceDifferenceNearness
end
end
section

open scoped Matrix Classical TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res

noncomputable section
namespace FramedDeformation.BaseGramDeterminantNonvanishing
open FramedDeformation.DefiniteSystemTruncation FramedDeformation.UnramifiedSmoothConstituents FramedDeformation.TruncationLift FramedDeformation.CoefficientHomScaling
variable {l : ℕ} [Fact l.Prime] {m : ℕ}

theorem gen_hom {S : Subgroup G} {ρ : Rep m (Ol l)} (h : IsHom S ρ) : IsHom S (gen ρ) := fun a ha b hb => by
  simp [gen, h a ha b hb]

theorem l_lt_one : ‖(l : Ql l)‖ < 1 := by
  have h : ((l : ℚ_[l]) : Ql l) = (l : Ql l) := map_natCast _ l
  rw [← h, PadicAlgCl.norm_extends]
  exact Padic.norm_p_lt_one

theorem seed_ne {E : Cf l} {D : GlobalLiftingData l E m} (hOk : D.Ok) {ι : Type} [Fintype ι] (gs : ι → Gal D.L)
    (hcard : Fintype.card ι = m * m)
    (hli : LinearIndependent (Ql l) fun i => (D.R' (gs i)).toBlocks₁₁.map ((↑) : OE E → Ql l)) :
    (Matrix.of fun i j => (((D.R' ((gs i : G) * gs j)).toBlocks₁₁.trace : OE E) : Ql l)).det ≠ 0 := by
  have hLF : Gal D.L ≤ Gal D.F := CharactersWithLocalConditions.Gal_anti hOk.cm.le
  have he : (Matrix.of fun i j => (((D.R' ((gs i : G) * gs j)).toBlocks₁₁.trace : OE E) : Ql l)) =
      Matrix.of fun i j => ((D.R' (gs i)).toBlocks₁₁.map ((↑) : OE E → Ql l) *
        (D.R' (gs j)).toBlocks₁₁.map ((↑) : OE E → Ql l)).trace := by
    ext i j
    rw [Matrix.of_apply, Matrix.of_apply, blk hOk.lift.gh (hLF (gs i).2) (hLF (gs j).2) (gs i).2]
    have h2 := tr_map (OE E).subtype ((D.R' (gs i)).toBlocks₁₁ * (D.R' (gs j)).toBlocks₁₁)
    rw [Matrix.map_mul] at h2
    exact h2.symm
  rw [he]
  exact TraceGramBasis.gram_ne _ hli hcard

end FramedDeformation.BaseGramDeterminantNonvanishing
end
end
section

open scoped Matrix Classical TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res

noncomputable section
namespace FramedDeformation.GramDeterminantLowerBound₂
open FramedDeformation.DefiniteSystemTruncation FramedDeformation.UnramifiedSmoothConstituents FramedDeformation.TruncationLift FramedDeformation.CoefficientHomScaling FramedDeformation.BaseGramDeterminantNonvanishing

theorem gram_holds : FramedDeformation.TruncationLift.T.Gram := by
  intro l _ E m D C hOk polarization_condition
  obtain ⟨ι, _, gs, hcard, hli⟩ := TraceGramBasis.basis_of (S := Gal D.L)
    (fun g => (D.R' g).toBlocks₁₁.map ((↑) : OE E → Ql l)) hOk.irr
  set s : Matrix ι ι (Ql l) := Matrix.of fun i j => (((D.R' ((gs i : G) * gs j)).toBlocks₁₁.trace : OE E) : Ql l)
    with hs
  have hs0 : s.det ≠ 0 := seed_ne hOk gs hcard hli
  have hd₀ : 0 < ‖s.det‖ / 2 := by positivity
  obtain ⟨a₀, ha₀⟩ := exists_pow_lt_of_lt_one hd₀ (l_lt_one (l := l))
  refine ⟨a₀, ‖s.det‖ / 2, hd₀, ?_⟩
  intro a q Q n I φ H E' hE k b K x t η ε' e' hε hHy θ hθo hθx hθi
  let T : Matrix ι ι (trA E (Gal D.L) (rl H)) := Matrix.of fun i j => trE E _ (rl H) (gs i * gs j)
  refine ⟨T.det, ?_, ?_⟩
  · intro j hj
    have h1 : ((T.det : H.Xc → Ql l) j) =
        (T.map ((Pi.evalRingHom (fun _ : H.Xc => Ql l) j).comp (trA E (Gal D.L) (rl H)).val.toRingHom)).det :=
      RingHom.map_det ((Pi.evalRingHom (fun _ : H.Xc => Ql l) j).comp (trA E (Gal D.L) (rl H)).val.toRingHom) T
    rw [h1]
    have h2 := ReducibleTraceGramZero.det_zero (gen (H.r j)) (gen_hom (H.cont j).1) hj hcard gs
    have h3 : T.map ((Pi.evalRingHom (fun _ : H.Xc => Ql l) j).comp (trA E (Gal D.L) (rl H)).val.toRingHom) =
        Matrix.of fun i j' => (gen (H.r j) ((gs i : G) * gs j')).val.trace := by
      ext; rfl
    rw [h3]; exact h2
  · choose o ho hno using fun i j => TraceDifferenceNearness.near hOk hHy θ hθi (gs i * gs j) hd₀
    set Mo : Matrix ι ι (OE E') := Matrix.of o with hMo
    have hmk : mkT E' k Mo.det = θ T.det := by
      rw [RingHom.map_det, RingHom.map_det]
      congr 1
      ext i j
      exact (ho i j).trans rfl
    have hcoe : ((Mo.det : OE E') : Ql l) = (Mo.map ((↑) : OE E' → Ql l)).det := RingHom.map_det (OE E').subtype Mo
    have hnear : ‖((Mo.det : OE E') : Ql l) - s.det‖ ≤ ‖s.det‖ / 2 := by
      rw [hcoe]
      refine DeterminantNearness₂.det_near _ _ hd₀.le (fun i j => LocalLiftingRing.nle _) (fun i j => LocalLiftingRing.nle _) fun i j => ?_
      exact (hno i j).trans (max_le (hε) le_rfl)
    have hu : ‖s.det‖ / 2 ≤ ‖((Mo.det : OE E') : Ql l)‖ := by
      have := norm_sub_norm_le (s.det) ((Mo.det : OE E') : Ql l)
      rw [norm_sub_rev] at this
      linarith
    have hu0 : ((Mo.det : OE E') : Ql l) ≠ 0 := fun h => by rw [h, norm_zero] at hu; linarith
    have hw : (l : Ql l) ^ a₀ / ((Mo.det : OE E') : Ql l) ∈ OE E' := by
      refine LocalLiftingRing.mem_coefficientRing_iff.2 ⟨E'.div_mem (pow_mem (E'.natCast_mem l) a₀) (LocalLiftingRing.mem_coefficientRing_iff.1 Mo.det.2).1, ?_⟩
      rw [norm_div, norm_pow, div_le_one (lt_of_lt_of_le hd₀ hu)]
      exact ha₀.le.trans hu
    refine ⟨⟨_, hw⟩, ?_⟩
    rw [← hmk, ← map_mul]
    congr 1
    apply Subtype.ext
    push_cast
    field_simp

end FramedDeformation.GramDeterminantLowerBound₂
end
end
section

open scoped Matrix Classical TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res

noncomputable section
namespace FramedDeformation.TraceSpanProof
open FramedDeformation.DefiniteSystemTruncation FramedDeformation.UnramifiedSmoothConstituents FramedDeformation.TruncationLift FramedDeformation.TruncationLiftBounds FramedDeformation.CoefficientHomScaling FramedDeformation.BaseGramDeterminantNonvanishing FramedDeformation.IntegralTraceSolve

theorem span_holds : FramedDeformation.TruncationLift.T.Span := by
  intro l _ E m D C hOk polarization_condition
  obtain ⟨ι, _, gs, hcard, hli⟩ := TraceGramBasis.basis_of (S := Gal D.L)
    (fun g => (D.R' g).toBlocks₁₁.map ((↑) : OE E → Ql l)) hOk.irr
  set s : Matrix ι ι (Ql l) := Matrix.of fun i j => (((D.R' ((gs i : G) * gs j)).toBlocks₁₁.trace : OE E) : Ql l)
    with hs
  have hs0 : s.det ≠ 0 := seed_ne hOk gs hcard hli
  have hd₀ : 0 < ‖s.det‖ / 2 := by positivity
  obtain ⟨a₀, ha₀⟩ := exists_pow_lt_of_lt_one hd₀ (l_lt_one (l := l))
  refine ⟨a₀, ‖s.det‖ / 2, hd₀, a₀, ?_⟩
  intro a q d Q n I φ H E' hE k b K x t η ε' e' r hε he hHy hB Y hY
  obtain ⟨θ, K₁, hK, hk, ρB, hKd, hθo, hθx, hθi, hgh, htr, hr⟩ := hB
  have hLF : Gal D.L ≤ Gal D.F := CharactersWithLocalConditions.Gal_anti hOk.cm.le
  have hl1 : ‖(l : Ql l)‖ ≤ 1 := l_le_one
  set A : ι → Matrix (Fin m) (Fin m) (Trc E' K₁) := fun i => (ρB (gs i)).toBlocks₁₁ with hA
  set X' : ι → Matrix (Fin m) (Fin m) (Ql l) := fun i => lf (A i) with hX'
  have hX1 : ∀ i u v, ‖X' i u v‖ ≤ 1 := fun i u v => by simpa using matrixLift_small (A i) u v
  choose o ho hno using fun i j => TraceDifferenceNearness.near hOk hHy θ hθi (gs i * gs j) hd₀
  have hK₁ : ‖(l : Ql l)‖ ^ K₁ ≤ ‖s.det‖ / 2 :=
    (pow_le_pow_of_le_one (norm_nonneg _) hl1 (by omega : a₀ ≤ K₁)).trans ha₀.le
  have hΓ : ∀ i j, ‖(X' i * X' j).trace - s i j‖ ≤ ‖s.det‖ / 2 := by
    intro i j
    have hq : (X' i * X' j).trace = ((∑ u, ∑ v, truncationLift₂ (A i u v) * truncationLift₂ (A j v u) : OE E') : Ql l) := by
      simp [hX', lf, Matrix.trace, Matrix.mul_apply]
    have hmk : mkT E' K₁ (∑ u, ∑ v, truncationLift₂ (A i u v) * truncationLift₂ (A j v u)) = mkT E' K₁ (o i j) := by
      have h1 : (A i * A j).trace = mkT E' K₁ (o i j) := by
        rw [hA, ← blk hgh (hLF (gs i).2) (hLF (gs j).2) (gs i).2]
        refine (htr (gs i * gs j)).trans ?_
        rw [← ho i j]
        exact truncReduce_mk hk _
      rw [← h1]
      simp [mk_truncationLift, Matrix.trace, Matrix.mul_apply]
    have h2 := nr_mk hmk
    rw [hq]
    have hsplit : ((∑ u, ∑ v, truncationLift₂ (A i u v) * truncationLift₂ (A j v u) : OE E') : Ql l) - s i j =
        (((∑ u, ∑ v, truncationLift₂ (A i u v) * truncationLift₂ (A j v u) : OE E') : Ql l) - (o i j : Ql l)) + ((o i j : Ql l) - s i j) := by
      ring
    rw [hsplit]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h2.trans hK₁) ?_)
    exact (hno i j).trans (max_le hε le_rfl)
  have hs1 : ∀ i j, ‖s i j‖ ≤ 1 := fun i j => LocalLiftingRing.nle _
  have hΓ1 : ∀ i j, ‖(Matrix.of fun i j => (X' i * X' j).trace) i j‖ ≤ 1 := fun i j =>
    tr_le1 _ _ (hX1 i) (hX1 j)
  have hdn := DeterminantNearness₂.det_near _ s hd₀.le hΓ1 hs1 hΓ
  have hdet : ‖s.det‖ / 2 ≤ ‖(Matrix.of fun i j => (X' i * X' j).trace).det‖ := by
    have := norm_sub_norm_le s.det (Matrix.of fun i j => (X' i * X' j).trace).det
    rw [norm_sub_rev] at this
    linarith
  have hdet0 : (Matrix.of fun i j => (X' i * X' j).trace).det ≠ 0 := fun h => by
    rw [h, norm_zero] at hdet; linarith
  obtain ⟨y, hyY, hyb⟩ := solve X' hX1 hcard hdet0 Y (fun u v => by simpa using hY u v)
  have hdinv : ‖(Matrix.of fun i j => (X' i * X' j).trace).det‖⁻¹ ≤ (‖s.det‖ / 2)⁻¹ := inv_anti₀ hd₀ hdet
  set c : ι → Ql l := fun i => (l : Ql l) ^ a₀ * y i with hc
  have hc1 : ∀ i, ‖c i‖ ≤ 1 := fun i => by
    rw [hc, norm_mul, norm_pow]
    calc ‖(l : Ql l)‖ ^ a₀ * ‖y i‖ ≤ (‖s.det‖ / 2) * (‖s.det‖ / 2)⁻¹ :=
          mul_le_mul ha₀.le ((hyb i).trans hdinv) (norm_nonneg _) hd₀.le
      _ = 1 := mul_inv_cancel₀ hd₀.ne'
  refine ⟨∑ i, Finsupp.single (gs i) (c i), ?_, ?_⟩
  · intro g
    rw [Finsupp.finsetSum_apply]
    refine sum_le1 _ _ fun i _ => ?_
    rw [Finsupp.single_apply]
    split_ifs
    · exact hc1 i
    · simp
  · have hsum : ((∑ i, Finsupp.single (gs i) (c i)).sum fun g β => β • lf (r g).toBlocks₁₁) =
        ∑ i, c i • lf (r (gs i)).toBlocks₁₁ := by
      rw [← Finsupp.sum_finsetSum_index (h := fun (g : Gal D.L) (β : Ql l) => β • lf (r g).toBlocks₁₁)
        (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact Finsupp.sum_single_index (h := fun (g : Gal D.L) (β : Ql l) => β • lf (r g).toBlocks₁₁) (zero_smul _ _)
    have hYs : ((l : Ql l) ^ a₀) • Y = ∑ i, c i • X' i := by
      rw [← hyY, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul]
    rw [hsum, hYs, ← Finset.sum_sub_distrib]
    intro u v
    rw [Matrix.sum_apply]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ => ?_
    rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_sub, norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hc1 i)).trans ?_
    have hrv : (r (gs i)).toBlocks₁₁ u v = rdc E' hK (A i u v) := by rw [hr]; rfl
    exact norm_sub_matrixLift_le (r (gs i)).toBlocks₁₁ u v (truncationLift₂ (A i u v)) (by rw [hrv, ← truncReduce_mk hK, mk_truncationLift])

end FramedDeformation.TraceSpanProof
end
end
section

theorem FramedDeformation.UnramifiedSmoothConstituents.torsionBoxCondition_holds : FramedDeformation.UnramifiedSmoothConstituents.T.TorsionBoxCondition :=
  FramedDeformation.WeightBoxConclusion.torsionBoxCondition_of FramedDeformation.GramDeterminantLowerBound₂.gram_holds FramedDeformation.TraceSpanProof.span_holds

end
section

theorem FramedDeformation.UnramifiedSmoothConstituents.cons_holds (h : FramedDeformation.DefiniteSystemTruncation.T.RepresentationFromTraces) : FramedDeformation.UnramifiedSmoothConstituents.T.Cons :=
  FramedDeformation.ReducedHomConstruction.cons_of h FramedDeformation.GradedNearnessStatements.thNear_holds FramedDeformation.GradedNearnessStatements.thPol_holds FramedDeformation.GradedNearnessStatements.grdNear_holds

theorem FramedDeformation.DefiniteSystemTruncation.lg0_of_representationFromTraces (h : FramedDeformation.DefiniteSystemTruncation.T.RepresentationFromTraces) : FramedDeformation.DefiniteSystemTruncation.T.LG0 :=
  FramedDeformation.LocalGlobalAssembly.lg0_of (FramedDeformation.UnramifiedSmoothConstituents.cons_holds h) FramedDeformation.UnramifiedSmoothConstituents.unramifiedSmooth_holds (FramedDeformation.UnramifiedSmoothConstituents.twId_holds FramedDeformation.GramDeterminantLowerBound₂.gram_holds)
    FramedDeformation.UnramifiedSmoothConstituents.torsionBoxCondition_holds

end
section

theorem FramedDeformation.DefiniteSystemTruncation.pZeroC_main (hG : FramedDeformation.T.GTop) (hDS : FramedDeformation.DefiniteSystemTruncation.T.DefSys) (hLG : FramedDeformation.DefiniteSystemTruncation.T.LG0) (hAt : AutomorphyLifting.E.At)
    (hUp : PolarisedDeformation.K.Up) (hDe : AutomorphyLifting.E.TowerDescentEveryRank) : FramedDeformation.T.PZeroC :=
  FramedDeformation.DefiniteSystemTruncation.pZeroC_of hG FramedDeformation.DefiniteSystemTruncation.conv_holds FramedDeformation.DefiniteSystemTruncation.InvUp_holds
    (FramedDeformation.DefiniteSystemTruncation.autEnd_of hDS NormFunctor.C.midA_holds (NormFunctor.C.galOfM NormFunctor.C.tame_commutation_holds NormFunctor.C.twLinM) hLG FramedDeformation.DefiniteSystemTruncation.torsionConditionClosed_holds NormFunctor.C.complete_noetherian_local_of_finite_domain) FramedDeformation.DefiniteSystemTruncation.bfAscendsTower_holds hAt hUp hDe

theorem FramedDeformation.DefiniteSystemTruncation.pZeroC_main2 (hG : FramedDeformation.T.GTop) (hDS : FramedDeformation.DefiniteSystemTruncation.T.DefSys) (hAt : AutomorphyLifting.E.At) (hUp : PolarisedDeformation.K.Up)
    (hDe : AutomorphyLifting.E.TowerDescentEveryRank) : FramedDeformation.T.PZeroC :=
  FramedDeformation.DefiniteSystemTruncation.pZeroC_main hG hDS (FramedDeformation.DefiniteSystemTruncation.lg0_of_representationFromTraces FramedDeformation.DefiniteSystemTruncation.representationFromTraces_holds) hAt hUp hDe

end
