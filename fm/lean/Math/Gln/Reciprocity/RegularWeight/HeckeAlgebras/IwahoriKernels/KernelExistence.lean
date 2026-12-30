import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriKernels.Statements
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriKernels.IwahoriSplitting
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.KernelOperators.CommutationModuloIdeal
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.KernelOperators.ApproximatePoints
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.KernelOperators.KernelWeights
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriKernels.ClearingDenominators
section

open NumberField
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ql)
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace NearbyCycles.IntegralTensorKernelExistence
open Classicality Classicality.InteriorCohomologyKernel PhiModuleTheory.WeightedKernelStatements

section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {F : UnitaryHeckeFrame l E L q U} (D : ClassicalWeightData F)

def integralTensorCoeffMatrix (c : Ql l) (z : MonoidAlgebra ℚ (LocalGeneralLinearGroup₂ F))
    (h : ∀ u ∈ z.coeff.support, ∀ a b, c * (z.coeff u : Ql l) * D.LocalWeightRep u a b ∈ OE E) (u : LocalGeneralLinearGroup₂ F) :
    Matrix (Fin D.d) (Fin D.d) (OE E) :=
  fun a b => if hu : u ∈ z.coeff.support then ⟨_, h u hu a b⟩ else 0

theorem exists_isKernelOfTensorOperator (hinj : Function.Injective D.inV) (c : Ql l) (z : MonoidAlgebra ℚ (LocalGeneralLinearGroup₂ F)) (i : ℕ)
    (h : ∀ u ∈ z.coeff.support, ∀ a b, c * (z.coeff u : Ql l) * D.LocalWeightRep u a b ∈ OE E) : ∃ K, IsKernelOfTensorOperator D c z i K := by
  refine ⟨∑ u ∈ z.coeff.support, Finsupp.single (D.inV u) (opK D i (integralTensorCoeffMatrix D c z h u) 1), integralTensorCoeffMatrix D c z h, ?_, ?_, ?_⟩
  · intro u hu
    ext a b
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, integralTensorCoeffMatrix, dif_pos hu]
  · intro g hg
    rw [Finsupp.finsetSum_apply]
    exact Finset.sum_eq_zero fun u hu => by simp [hg u hu]
  · intro u hu x
    rw [Finsupp.finsetSum_apply, Finset.sum_eq_single u]
    · rw [Finsupp.single_eq_same]
      show Submodule.Quotient.mk (matL D (integralTensorCoeffMatrix D c z h u) 1 x) = _
      refine congrArg _ (funext fun a => ?_)
      refine (matL_apply_eq_sum D _ 1 x a).trans ?_
      simp only [map_one, Module.End.one_apply]
    · intro u' _ hne
      rw [Finsupp.single_apply, if_neg fun e => hne (hinj e)]
    · intro hn; exact absurd hu hn
end

theorem tensorKernelExists_body : ForAllAdmissibleData₂ fun l _ E L _ _ q U _ F D μ => ∀ (c : Ql l) (z : MonoidAlgebra ℚ (LocalGeneralLinearGroup₂ F)) (i : ℕ),
    (∀ u ∈ z.coeff.support, ∀ a b, c * (z.coeff u : Ql l) * D.LocalWeightRep u a b ∈ OE E) → ∃ K, IsKernelOfTensorOperator D c z i K := by
  intro _ l _ E L _ _ q U _ _ F D μ _ hD c z i h
  exact exists_isKernelOfTensorOperator D (PhiModuleTheory.LocalFactorProjections.localInclusion_injective₂ hD.inv) c z i h
end NearbyCycles.IntegralTensorKernelExistence

theorem NearbyCycles.tensorKernelExists_holds : PhiModuleTheory.TensorKernelExistenceStatement.TensorKernelExists := NearbyCycles.IntegralTensorKernelExistence.tensorKernelExists_body
end
end
section

open NumberField
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ql)
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open IwahoriModel (Rank)
open scoped Classical

noncomputable section
namespace PeriodModule
open Classicality Classicality.InteriorCohomologyKernel PhiModuleTheory.WeightedKernelStatements

theorem tensorKernelHecke_of (h : PhiModuleTheory.WeightedKernelStatements.KernelWeightConvolution) : PhiModuleTheory.TensorKernelHeckeStatement.TensorKernelHecke := by
  intro _ l _ E L _ _ q U _ _ F D μ hF hD c z i K hz hc hK
  have dcp := PhiModuleTheory.LocalSplittingAtPlace.isSplitting_localGroup_at_place hF.kt.1 hF.loc hD.inv
  have hw : IsKernelOfWeight D i (c • PhiModuleTheory.RightInvariantOperatorEquivalence.localGroupAlgebraMap (S := Ql l) D.inV z) K := NearbyCycles.wkZ_holds l E L q U F D μ hF hD i c z K hK
  have hp : PhiModuleTheory.RightInvariantOperatorEquivalence.Pres F.Pt.K (c • PhiModuleTheory.RightInvariantOperatorEquivalence.localGroupAlgebraMap (S := Ql l) D.inV z) := PhiModuleTheory.RightInvariantOperatorEquivalence.pres_smul c (PhiModuleTheory.GroupSplittingDoubleCoset.pres_localGroupAlgebraMap dcp hz)
  refine ⟨fun k hk => ?_, fun a => ?_⟩
  · have h1 := NearbyCycles.kernelWeightSingle_holds l E L q U F D μ hF hD i k hk
    have h2 := h l E L q U F D μ hF hD i _ _ _ _ h1 hw
    refine NearbyCycles.kernelWeightCosetInvariance_holds l E L q U F D μ hF hD i _ _ _ _ h2 hw fun C => PhiModuleTheory.RightInvariantOperatorEquivalence.cosetTotalWeight_eq_of_equiv ?_
    have e := PhiModuleTheory.RightInvariantOperatorEquivalence.eqv_single_mul hk hp
    rw [hF.kt.1] at e
    exact e
  · have hu := NearbyCycles.kernel_weight_U_operator l E L q U F D μ hF hD i a
    have h2 := h l E L q U F D μ hF hD i _ _ _ _ hu hw
    have h3 := h l E L q U F D μ hF hD i _ _ _ _ hw hu
    refine NearbyCycles.kernelWeightCosetInvariance_holds l E L q U F D μ hF hD i _ _ _ _ h2 h3 fun C => PhiModuleTheory.RightInvariantOperatorEquivalence.cosetTotalWeight_eq_of_equiv ?_
    rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm c]
    have e := PhiModuleTheory.RightInvariantOperatorEquivalence.eqv_smul ((∏ e ∈ Finset.univ.filter (F.Lc.pl · = F.v₀), piE F.Lc e ^ ∑ j, μ e j * exU F.v₀ a F.v₀ j)⁻¹ * c)
      (PhiModuleTheory.RepresentativeSumTranslation.eqv_comm (S := Ql l) F.Pt a dcp hz (hc a))
    rw [hF.kt.1] at e
    exact e
end PeriodModule
end
end
section

open NumberField CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ql)
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace PhiModuleTheory.CentralElementKernel
open ChangeOfWeight Classicality Classicality.InteriorCohomologyKernel PhiModuleTheory.LocalFactorProjections PhiModuleTheory.RightInvariantOperatorEquivalence PhiModuleTheory.GroupSplittingDoubleCoset PhiModuleTheory.RepresentativeSumTranslation PhiModuleTheory.GroupAlgebraOperator PhiModuleTheory.LocalSplittingAtPlace PhiModuleTheory.PolynomialHeckeOperator PhiModuleTheory.WeightedKernelStatements

def tEl (N : ℕ) (q : ℚ) (e : ℕ) : Option ℕ → MvPolynomial (Fin N ⊕ Fin N) ℚ
  | some k => cfT N k
  | none => offDiagonalThetaProduct N q ^ e

section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {F : UnitaryHeckeFrame l E L q U}
  (a : (ArithmeticGroupCohomology.Level.triv ℚ (AutomorphicRepresentationsGL.Iw (F.pv F.v₀) (2 * Rank.r))).Act (MvPolynomial (Fin (2 * Rank.r) ⊕ Fin (2 * Rank.r)) ℚ))

theorem zEl_eq (e : ℕ) (x : Option ℕ) :
    coeffDiscriminantHeckeElement (F := F) a e x = a.op (tEl (2 * Rank.r) (Ideal.absNorm (F.pv F.v₀).asIdeal) e x) := by
  cases x <;> rfl

theorem tEl_cen (e : ℕ) (hes : ∀ i ≤ 2 * Rank.r, ∀ y ∈ (ArithmeticGroupCohomology.Level.triv ℚ (AutomorphicRepresentationsGL.Iw (F.pv F.v₀) (2 * Rank.r))).hecke,
      a.op (MvPolynomial.rename Sum.inl (MvPolynomial.esymm (Fin (2 * Rank.r)) ℚ i)) * y -
        y * a.op (MvPolynomial.rename Sum.inl (MvPolynomial.esymm (Fin (2 * Rank.r)) ℚ i)) ∈
          (ArithmeticGroupCohomology.Level.triv ℚ (AutomorphicRepresentationsGL.Iw (F.pv F.v₀) (2 * Rank.r))).ideal)
    (x : Option ℕ) (y : MonoidAlgebra ℚ (GLv (Fin (2 * Rank.r)) (F.pv F.v₀)))
    (hy : y ∈ (ArithmeticGroupCohomology.Level.triv ℚ (AutomorphicRepresentationsGL.Iw (F.pv F.v₀) (2 * Rank.r))).hecke) :
    a.op (tEl (2 * Rank.r) (Ideal.absNorm (F.pv F.v₀).asIdeal) e x) * y -
      y * a.op (tEl (2 * Rank.r) (Ideal.absNorm (F.pv F.v₀).asIdeal) e x) ∈ (ArithmeticGroupCohomology.Level.triv ℚ (AutomorphicRepresentationsGL.Iw (F.pv F.v₀) (2 * Rank.r))).ideal := by
  cases x with
  | none => exact NearbyCycles.idealizerCommutation_holds _ _ _ _ _ a hes y hy
  | some k =>
    show cfT (2 * Rank.r) k ∈ NearbyCycles.HeckeCentralizerOffDiagonalProduct.commutantModuloIdeal _ a hy
    unfold cfT
    split_ifs with hk
    · refine Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (Subalgebra.neg_mem _ (Subalgebra.one_mem _)) _) ?_
      exact hes _ (Nat.sub_le _ _) y hy
    · exact Subalgebra.zero_mem _

variable [IsLocalRing (PS E 2)] (D : ClassicalWeightData F) (μ : F.Lc.Emb → Fin (2 * Rank.r) → ℤ) (hCn : KernelWeightConvolution)
  [IsDiscreteValuationRing (OE E)] (hF : F.Ok) (hDk : D.Ok μ)
include hCn hF hDk

theorem ker_ex (e : ℕ) (hes : ∀ i ≤ 2 * Rank.r, ∀ y ∈ (ArithmeticGroupCohomology.Level.triv ℚ (AutomorphicRepresentationsGL.Iw (F.pv F.v₀) (2 * Rank.r))).hecke,
      a.op (MvPolynomial.rename Sum.inl (MvPolynomial.esymm (Fin (2 * Rank.r)) ℚ i)) * y -
        y * a.op (MvPolynomial.rename Sum.inl (MvPolynomial.esymm (Fin (2 * Rank.r)) ℚ i)) ∈
          (ArithmeticGroupCohomology.Level.triv ℚ (AutomorphicRepresentationsGL.Iw (F.pv F.v₀) (2 * Rank.r))).ideal)
    (x : Option ℕ) (c : Ql l) (i : ℕ)
    (hint : ∀ u ∈ (coeffDiscriminantHeckeElement (F := F) a e x).coeff.support, ∀ a' b, c * ((coeffDiscriminantHeckeElement (F := F) a e x).coeff u : Ql l) * D.LocalWeightRep u a' b ∈ OE E) :
    ∃ K, IsKernelOfTensorOperator D c (coeffDiscriminantHeckeElement a e x) i K ∧ IsCommutingHeckeKernel F.Pt (D.V.q i) K := by
  obtain ⟨K, hK⟩ := NearbyCycles.tensorKernelExists_holds l E L q U F D μ hF hDk c _ i hint
  rw [zEl_eq] at hK ⊢
  refine ⟨K, hK, PeriodModule.tensorKernelHecke_of hCn l E L q U F D μ hF hDk c _ i K (a.mem _) (fun b => ?_) hK⟩
  have := tEl_cen a e hes x (ArithmeticGroupCohomology.dbl ℚ (MonoidHom.id _) (AutomorphicRepresentationsGL.Iw (F.pv F.v₀) (2 * Rank.r)) (prV F (F.Pt.t b : F.Lc.G (2 * Rank.r))))
    (NearbyCycles.heckeDoubleCosetInIdealizer_holds _ _ _)
  rw [← neg_sub]
  exact neg_mem this
end
end PhiModuleTheory.CentralElementKernel
end
end
section

open NumberField CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ql)
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace PhiModuleTheory.HeckePowerIntegrality
open ChangeOfWeight Classicality Classicality.InteriorCohomologyKernel PhiModuleTheory.LocalFactorProjections PhiModuleTheory.RightInvariantOperatorEquivalence PhiModuleTheory.GroupSplittingDoubleCoset PhiModuleTheory.RepresentativeSumTranslation PhiModuleTheory.GroupAlgebraOperator PhiModuleTheory.LocalSplittingAtPlace PhiModuleTheory.PolynomialHeckeOperator PhiModuleTheory.WeightedKernelStatements

section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  (F : UnitaryHeckeFrame l E L q U) (μ : F.Lc.Emb → Fin (2 * Rank.r) → ℤ)
def psi (i : ℕ) : Ql l := (((Ideal.absNorm (F.pv F.v₀).asIdeal : ℚ) ^ (i * (i - 1) / 2) : ℚ) : Ql l) *
  ∏ e ∈ Finset.univ.filter (F.Lc.pl · = F.v₀), piE F.Lc e ^ PeriodModule.partialWeightSum (μ e) i
variable {F μ}
theorem sU_eq_prod_uniformizer_pow (k : Fin (2 * Rank.r + 1)) :
    sU μ k = ∏ e ∈ Finset.univ.filter (F.Lc.pl · = F.v₀), piE F.Lc e ^ PeriodModule.partialWeightSum (μ e) k.val := by
  unfold sU; exact Finset.prod_congr rfl fun e _ => by rw [exU_sum]
theorem prod_ne (i : ℕ) : (∏ e ∈ Finset.univ.filter (F.Lc.pl · = F.v₀), piE F.Lc e ^ PeriodModule.partialWeightSum (μ e) i) ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun e _ => zpow_ne_zero _ (NearbyCycles.UOperatorKernelWeights.embeddedUniformizer_ne_zero₂ F.Lc e)
theorem sU_ne_zero (k : Fin (2 * Rank.r + 1)) : sU μ k ≠ 0 := by rw [sU_eq_prod_uniformizer_pow]; exact prod_ne _
theorem psi_ne (hq : (Ideal.absNorm (F.pv F.v₀).asIdeal : ℚ) ≠ 0) (i : ℕ) : psi F μ i ≠ 0 :=
  mul_ne_zero (by rw [Rat.cast_ne_zero]; exact pow_ne_zero _ hq) (prod_ne i)
theorem psi_in (i : ℕ) : psi F μ i ∈ E := by
  unfold psi
  refine E.mul_mem ?_ (E.toSubfield.prod_mem fun e _ => E.toSubfield.zpow_mem ?_ _)
  · rw [← map_ratCast (algebraMap ℚ_[l] (Ql l))]; exact E.algebraMap_mem _
  · exact ((F.Lc.τ e (F.Lc.ϖ (F.Lc.pl e) : F.Lc.K (F.Lc.pl e)) : E)).2
theorem prdA_eq_psi_mul (f : ℕ) (hf : Ideal.absNorm (F.pv F.v₀).asIdeal = l ^ f) (u : ℕ → Ql l) (i : ℕ) :
    normalisedUpEigenvalue F.v₀ (l ^ f) μ u i = psi F μ i * u i := by
  unfold normalisedUpEigenvalue psi; rw [hf]; push_cast; ring

theorem eqv_inv_smul_representativeSum (hK : F.Pt.K = F.Lc.SemilocalIwahoriSubgroup (2 * Rank.r)) (hL : IsLoc F.Lc F.pv F.κ) {inV : LocalGeneralLinearGroup₂ F →* F.Lc.G (2 * Rank.r)}
    (hI : IsIn F inV) (htt : ∀ a, (F.Pt.t a : F.Lc.G (2 * Rank.r)) = F.Lc.tor (exU F.v₀ a))
    (a : (ArithmeticGroupCohomology.Level.triv ℚ (AutomorphicRepresentationsGL.Iw (F.pv F.v₀) (2 * Rank.r))).Act (MvPolynomial (Fin (2 * Rank.r) ⊕ Fin (2 * Rank.r)) ℚ))
    (h2 : ∀ i ≤ 2 * Rank.r, a.op (∏ b : Fin (2 * Rank.r), if b.val < i then (MvPolynomial.X (Sum.inl b) : MvPolynomial (Fin (2 * Rank.r) ⊕ Fin (2 * Rank.r)) ℚ) else 1) -
      ((Ideal.absNorm (F.pv F.v₀).asIdeal : ℚ) ^ (i * (i - 1) / 2)) • ArithmeticGroupCohomology.dbl ℚ (MonoidHom.id _) (AutomorphicRepresentationsGL.Iw (F.pv F.v₀) (2 * Rank.r))
        (UnitaryTraceFormula.tk (F.pv F.v₀) (2 * Rank.r) i) ∈ (ArithmeticGroupCohomology.Level.triv ℚ (AutomorphicRepresentationsGL.Iw (F.pv F.v₀) (2 * Rank.r))).ideal)
    (hq : (Ideal.absNorm (F.pv F.v₀).asIdeal : ℚ) ≠ 0) (k : Fin (2 * Rank.r + 1)) :
    Eqv F.Pt.K ((sU μ k)⁻¹ • representativeSum (S := Ql l) F.Pt (Sum.inr k : IxU Rank.r))
      ((psi F μ k.val)⁻¹ • opA a inV (PhiModuleTheory.PartialProductPolynomials.thP (2 * Rank.r) k.val)) := by
  have := heckeU_equiv_on_rightInvariant hK hL hI htt a h2 hq (sU μ k) (sU_ne_zero k) k
  have e : psi F μ k.val = (((Ideal.absNorm (F.pv F.v₀).asIdeal : ℚ) ^ (k.val * (k.val - 1) / 2) : ℚ) : Ql l) * sU μ k := by
    rw [sU_eq_prod_uniformizer_pow]; rfl
  rw [e]; exact this

theorem int_pow [IsLocalRing (PS E 2)] (D : ClassicalWeightData F) (hDk : D.Ok μ) (s : Finset (MonoidAlgebra ℚ (LocalGeneralLinearGroup₂ F))) :
    ∃ A : ℕ, ∀ z ∈ s, ∀ u ∈ z.coeff.support, ∀ a b, (l : Ql l) ^ A * ((z.coeff u : Ql l) * D.LocalWeightRep u a b) ∈ OE E := by
  obtain ⟨A, hA⟩ := NearbyCycles.lPow_holds l E (s.biUnion fun z => z.coeff.support.biUnion fun u =>
    Finset.univ.image fun ab : Fin D.d × Fin D.d => (z.coeff u : Ql l) * D.LocalWeightRep u ab.1 ab.2) (fun x hx => by
      simp only [Finset.mem_biUnion, Finset.mem_image] at hx
      obtain ⟨z, -, u, -, ab, -, rfl⟩ := hx
      refine E.mul_mem ?_ (hDk.rat u _ _)
      rw [← map_ratCast (algebraMap ℚ_[l] (Ql l))]; exact E.algebraMap_mem _)
  exact ⟨A, fun z hz u hu a b => hA _ (Finset.mem_biUnion.2 ⟨z, hz, Finset.mem_biUnion.2 ⟨u, hu,
    Finset.mem_image.2 ⟨(a, b), Finset.mem_univ _, rfl⟩⟩⟩)⟩
end
end PhiModuleTheory.HeckePowerIntegrality
end
end
