import Gln.Reciprocity.RegularWeight.NumberFields.Places.CongruenceUnits
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriKernels.PolynomialImage
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.KernelOperators.ApproximatePoints
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.KernelOperators.CommutationModuloIdeal
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.KernelOperators.KernelWeights
section

open NumberField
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
namespace PhiModuleTheory.LocalSplittingAtPlace
open Classicality Classicality.InteriorCohomologyKernel PhiModuleTheory.LocalFactorProjections PhiModuleTheory.RightInvariantOperatorEquivalence PhiModuleTheory.GroupSplittingDoubleCoset PhiModuleTheory.RepresentativeSumTranslation PhiModuleTheory.GroupAlgebraOperator

section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {F : UnitaryHeckeFrame l E L q U}

theorem isSplitting_localGroup_at_place (hK : F.Pt.K = F.Lc.SemilocalIwahoriSubgroup (2 * Rank.r)) (hL : IsLoc F.Lc F.pv F.κ) {inV : LocalGeneralLinearGroup₂ F →* F.Lc.G (2 * Rank.r)}
    (hI : IsIn F inV) : CommutingFactorDecomposition F.Pt.K (AutomorphicRepresentationsGL.Iw (F.pv F.v₀) (2 * Rank.r)) inV (prV F) (pjR F.Lc F.v₀ _) where
  split g := by rw [localInclusion_localProjection hI, projAtPlace_mul_projAwayPlace]
  comm u g := by
    have := projAtPlace_mul_projAwayPlace_comm (v₀ := F.v₀) (inV u) g
    rwa [projAtPlace_localInclusion hI] at this
  memK g := by rw [hK, mem_iwahori_iff_proj_mem (v₀ := F.v₀) g, ← localInclusion_localProjection hI, localInclusion_mem_iwahori_iff hI hL]
  prI u := localProjection_localInclusion hI u
  pRI u := projAwayPlace_localInclusion hI u
  prR g := by apply Units.ext; simp [prV]
  pRR g := projAwayPlace_idem g

theorem localGroupAlgebraMap_smul {S 𝒢 H : Type} [Field S] [CharZero S] [Group 𝒢] [Group H] (ι' : H →* 𝒢) (c : ℚ) (x : MonoidAlgebra ℚ H) :
    localGroupAlgebraMap (S := S) ι' (c • x) = (c : S) • localGroupAlgebraMap ι' x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [smul_add, map_add, hx, map_add, hy, smul_add]
  | single u d => rw [MonoidAlgebra.smul_single, localGroupAlgebraMap_single, localGroupAlgebraMap_single, MonoidAlgebra.smul_single, smul_eq_mul,
      smul_eq_mul, Rat.cast_mul]

theorem exU_sum (μ : F.Lc.Emb → Fin (2 * Rank.r) → ℤ) (e : F.Lc.Emb) (k : Fin (2 * Rank.r + 1)) :
    ∑ j, μ e j * exU F.v₀ (Sum.inr k : IxU Rank.r) F.v₀ j = PeriodModule.partialWeightSum (μ e) k.val := by
  simp [exU, PeriodModule.partialWeightSum, mul_ite]

theorem projAwayPlace_t_inr (htt : ∀ a, (F.Pt.t a : F.Lc.G (2 * Rank.r)) = F.Lc.tor (exU F.v₀ a)) (k : Fin (2 * Rank.r + 1)) :
    pjR F.Lc F.v₀ _ (F.Pt.t (Sum.inr k) : F.Lc.G (2 * Rank.r)) = 1 := by
  rw [htt, projAwayPlace_torus]
  funext w
  refine tor_one _ w fun j => ?_
  by_cases e : w = F.v₀
  · subst e; simp
  · simp [Function.update_of_ne e, exU, e]

theorem heckeU_equiv_on_rightInvariant (hK : F.Pt.K = F.Lc.SemilocalIwahoriSubgroup (2 * Rank.r)) (hL : IsLoc F.Lc F.pv F.κ) {inV : LocalGeneralLinearGroup₂ F →* F.Lc.G (2 * Rank.r)}
    (hI : IsIn F inV) (htt : ∀ a, (F.Pt.t a : F.Lc.G (2 * Rank.r)) = F.Lc.tor (exU F.v₀ a))
    (a : (ArithmeticGroupCohomology.Level.triv ℚ (AutomorphicRepresentationsGL.Iw (F.pv F.v₀) (2 * Rank.r))).Act (MvPolynomial (Fin (2 * Rank.r) ⊕ Fin (2 * Rank.r)) ℚ))
    (h2 : ∀ i ≤ 2 * Rank.r, a.op (∏ b : Fin (2 * Rank.r), if b.val < i then (MvPolynomial.X (Sum.inl b) : MvPolynomial (Fin (2 * Rank.r) ⊕ Fin (2 * Rank.r)) ℚ) else 1) -
      ((Ideal.absNorm (F.pv F.v₀).asIdeal : ℚ) ^ (i * (i - 1) / 2)) • ArithmeticGroupCohomology.dbl ℚ (MonoidHom.id _) (AutomorphicRepresentationsGL.Iw (F.pv F.v₀) (2 * Rank.r))
        (UnitaryTraceFormula.tk (F.pv F.v₀) (2 * Rank.r) i) ∈ (ArithmeticGroupCohomology.Level.triv ℚ (AutomorphicRepresentationsGL.Iw (F.pv F.v₀) (2 * Rank.r))).ideal)
    (hq : (Ideal.absNorm (F.pv F.v₀).asIdeal : ℚ) ≠ 0) (s : Ql l) (hs : s ≠ 0) (k : Fin (2 * Rank.r + 1)) :
    Eqv F.Pt.K (s⁻¹ • representativeSum (S := Ql l) F.Pt (Sum.inr k : IxU Rank.r))
      ((((Ideal.absNorm (F.pv F.v₀).asIdeal : ℚ) ^ (k.val * (k.val - 1) / 2) : ℚ) * s : Ql l)⁻¹ •
        opA a inV (PhiModuleTheory.PartialProductPolynomials.thP (2 * Rank.r) k.val)) := by
  have hD := isSplitting_localGroup_at_place hK hL hI
  set qk : ℚ := (Ideal.absNorm (F.pv F.v₀).asIdeal : ℚ) ^ (k.val * (k.val - 1) / 2)
  have hqk : (qk : Ql l) ≠ 0 := by rw [Rat.cast_ne_zero]; exact pow_ne_zero _ hq
  have e1 := eqv_U (S := Ql l) F.Pt (Sum.inr k : IxU Rank.r) hD (projAwayPlace_t_inr htt k)
  have e2 : ArithmeticGroupCohomology.dbl ℚ (MonoidHom.id _) (AutomorphicRepresentationsGL.Iw (F.pv F.v₀) (2 * Rank.r)) (prV F (F.Pt.t (Sum.inr k) : F.Lc.G (2 * Rank.r))) =
      ArithmeticGroupCohomology.dbl ℚ (MonoidHom.id _) (AutomorphicRepresentationsGL.Iw (F.pv F.v₀) (2 * Rank.r)) (UnitaryTraceFormula.tk (F.pv F.v₀) (2 * Rank.r) k.val) := by
    have h := NearbyCycles.torusElementSameCoset_holds l E L q U F hL k
    rw [← htt] at h
    have e : ((prV F (F.Pt.t (Sum.inr k) : F.Lc.G (2 * Rank.r)) : GLv (Fin (2 * Rank.r)) (F.pv F.v₀)) :
        GLv (Fin (2 * Rank.r)) (F.pv F.v₀) ⧸ AutomorphicRepresentationsGL.Iw (F.pv F.v₀) (2 * Rank.r)) =
        ((UnitaryTraceFormula.tk (F.pv F.v₀) (2 * Rank.r) k.val : GLv (Fin (2 * Rank.r)) (F.pv F.v₀)) : _ ⧸ AutomorphicRepresentationsGL.Iw (F.pv F.v₀) (2 * Rank.r)) :=
      (QuotientGroup.eq.2 h).symm
    unfold ArithmeticGroupCohomology.dbl; rw [e]
  rw [e2] at e1
  have e3 := eqv_of_ideal (S := Ql l) hD (h2 k.val (by omega))
  rw [localGroupAlgebraMap_smul] at e3
  have e4 := equiv_polynomialOperator_map (S := Ql l) a hD (∏ b : Fin (2 * Rank.r), if b.val < k.val then (MvPolynomial.X (Sum.inl b) : MvPolynomial (Fin (2 * Rank.r) ⊕ Fin (2 * Rank.r)) ℚ) else 1)
  have e5 : MvPolynomial.map (algebraMap ℚ (Ql l)) (∏ b : Fin (2 * Rank.r), if b.val < k.val then (MvPolynomial.X (Sum.inl b) : MvPolynomial (Fin (2 * Rank.r) ⊕ Fin (2 * Rank.r)) ℚ) else 1) =
      PhiModuleTheory.PartialProductPolynomials.thP (2 * Rank.r) k.val := by
    simp [PhiModuleTheory.PartialProductPolynomials.thP, map_prod, apply_ite]
  rw [e5] at e4
  refine eqv_trans (eqv_smul _ e1) ?_
  have e6 : s⁻¹ • localGroupAlgebraMap (S := Ql l) inV (ArithmeticGroupCohomology.dbl ℚ (MonoidHom.id _) (AutomorphicRepresentationsGL.Iw (F.pv F.v₀) (2 * Rank.r)) (UnitaryTraceFormula.tk (F.pv F.v₀) (2 * Rank.r) k.val)) =
      ((qk : Ql l) * s)⁻¹ • ((qk : Ql l) • localGroupAlgebraMap (S := Ql l) inV (ArithmeticGroupCohomology.dbl ℚ (MonoidHom.id _) (AutomorphicRepresentationsGL.Iw (F.pv F.v₀) (2 * Rank.r)) (UnitaryTraceFormula.tk (F.pv F.v₀) (2 * Rank.r) k.val))) := by
    rw [smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hqk, mul_one]
  rw [e6]
  refine eqv_smul _ (eqv_trans (eqv_symm e3) ?_)
  exact eqv_symm e4
end
end PhiModuleTheory.LocalSplittingAtPlace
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
open IwahoriModel.VH (UUq)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace PhiModuleTheory.PolynomialHeckeOperator
open ChangeOfWeight Classicality Classicality.InteriorCohomologyKernel PhiModuleTheory.LocalFactorProjections PhiModuleTheory.RightInvariantOperatorEquivalence PhiModuleTheory.GroupSplittingDoubleCoset PhiModuleTheory.RepresentativeSumTranslation PhiModuleTheory.GroupAlgebraOperator PhiModuleTheory.LocalSplittingAtPlace PhiModuleTheory.WeightedKernelStatements

theorem smul_C_ind {A R Γ 𝒢 σ : Type} [CommRing A] [CommRing R] [Group Γ] [Group 𝒢] (P : HeckeMonoidDatum Γ 𝒢 σ)
    (G : ModuleCat.{0} A ⥤ Rep.{0} R Γ) (M : FiniteCoefficientModule A P.Δ) (r : R) (f : Ind P G M) (g : 𝒢) :
    (show IndS P G M from (MvPolynomial.C r : MvPolynomial σ R) • f).1 g = r • (show IndS P G M from f).1 g := by
  show (indA P G M (MvPolynomial.C r) f).1 g = _
  rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
  rfl
theorem scalarKernel_hom {A R Γ 𝒢 σ : Type} [CommRing A] [CommRing R] [Group Γ] [Group 𝒢] (P : HeckeMonoidDatum Γ 𝒢 σ)
    (G : ModuleCat.{0} A ⥤ Rep.{0} R Γ) [G.Additive] (M : FiniteCoefficientModule A P.Δ) (s : A →+* R)
    (hs : ∀ (a : A) v, fm G (a • LinearMap.id : M.X →ₗ[A] M.X) v = s a • v) (a : A)
    (β : indRep P G M ⟶ indRep P G M) (hβ : IsKer P G M (Finsupp.single 1 (a • LinearMap.id)) β) (f : Ind P G M) :
    β.hom f = (MvPolynomial.C (s a) : MvPolynomial σ R) • f := by
  apply Subtype.ext; funext g
  rw [hβ f]
  show kernelConvolution P G M _ _ g = (show IndS P G M from (MvPolynomial.C (s a) : MvPolynomial σ R) • f).1 g
  rw [smul_C_ind]
  unfold kernelConvolution
  rw [Finsupp.sum_single_index (by unfold fm; simp), mul_one]
  exact hs a _
theorem single_one {G : Type} [Group G] {S : Type} [Field S] (c : S) : MonoidAlgebra.single (1 : G) c = c • 1 := by
  rw [MonoidAlgebra.one_def, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]

section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  [IsLocalRing (PS E 2)] {F : UnitaryHeckeFrame l E L q U} (D : ClassicalWeightData F) {Z : TwistedFamilyData F} {o : F.Lc.V → Bool} (Φ : PowerSeriesCellFamily Z o)

theorem polU_add_eq (p p' : MvPolynomial (Fin (2 * Rank.r + 1)) (OE E)) : heckePolynomialElement Φ (p + p') = heckePolynomialElement Φ p + heckePolynomialElement Φ p' := by
  funext n; simp only [heckePolynomialElement, MvPolynomial.eval₂_add, Pi.add_apply]
theorem polU_mul_X (p : MvPolynomial (Fin (2 * Rank.r + 1)) (OE E)) (k : Fin (2 * Rank.r + 1)) :
    heckePolynomialElement Φ (p * MvPolynomial.X k) = heckePolynomialElement Φ p * fun _ => MvPolynomial.X (Sum.inr k) := by
  funext n; simp only [heckePolynomialElement, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, Pi.mul_apply]
theorem polU_C (o' : OE E) (n : ℕ) :
    heckePolynomialElement Φ (MvPolynomial.C o') n = MvPolynomial.C (Φ.𝒳t.s n (algebraMap (OE E) (PS E 2) o')) := by
  simp only [heckePolynomialElement, MvPolynomial.eval₂_C, RingHom.comp_apply]

def sU (μ : F.Lc.Emb → Fin (2 * Rank.r) → ℤ) (k : Fin (2 * Rank.r + 1)) : Ql l :=
  ∏ e ∈ Finset.univ.filter (F.Lc.pl · = F.v₀), piE F.Lc e ^ ∑ j, μ e j * exU F.v₀ (Sum.inr k : IxU Rank.r) F.v₀ j


variable (μ : F.Lc.Emb → Fin (2 * Rank.r) → ℤ)
  (a : (ArithmeticGroupCohomology.Level.triv ℚ (AutomorphicRepresentationsGL.Iw (F.pv F.v₀) (2 * Rank.r))).Act (MvPolynomial (Fin (2 * Rank.r) ⊕ Fin (2 * Rank.r)) ℚ))
  (ψ : ℕ → Ql l) (hKL : T.KerLaw) (hCn : KernelWeightConvolution) (hA : KernelWeightAdd) [IsDiscreteValuationRing (OE E)]
  (hF : F.Ok) (hDk : D.Ok μ)
  (hψ : ∀ k : Fin (2 * Rank.r + 1), Eqv F.Pt.K ((sU μ k)⁻¹ • representativeSum (S := Ql l) F.Pt (Sum.inr k : IxU Rank.r))
    ((ψ k.val)⁻¹ • opA a D.inV (PhiModuleTheory.PartialProductPolynomials.thP (2 * Rank.r) k.val)))
include hKL hCn hA hF hDk hψ

def PolInv (n i : ℕ) (p : MvPolynomial (Fin (2 * Rank.r + 1)) (OE E)) : Prop :=
  ∃ (w : MonoidAlgebra (Ql l) (F.Lc.G (2 * Rank.r))) (K : F.Lc.G (2 * Rank.r) →₀ Module.End (PS E 2) (D.V.q i).X)
    (β : indRep F.Pt (Φ.𝒳t.F n) (D.V.q i) ⟶ indRep F.Pt (Φ.𝒳t.F n) (D.V.q i)), IsKernelOfWeight D i w K ∧
    IsKer F.Pt (Φ.𝒳t.F n) (D.V.q i) K β ∧ (∀ f : Ind F.Pt (Φ.𝒳t.F n) (D.V.q i), β.hom f = heckePolynomialElement Φ p n • f) ∧
    Eqv F.Pt.K w (opA a D.inV (PhiModuleTheory.PartialProductPolynomials.hP E (2 * Rank.r) ψ p))

theorem isHecke_scalar (i : ℕ) (o' : OE E) :
    IsCommutingHeckeKernel F.Pt (D.V.q i) (Finsupp.single 1 (algebraMap (OE E) (PS E 2) o' • LinearMap.id)) := by
  have hw := NearbyCycles.kernel_weight_scalar l E L q U F D μ hF hDk i o'
  have hp : Pres F.Pt.K (MonoidAlgebra.single (1 : F.Lc.G (2 * Rank.r)) (o' : Ql l)) := by
    rw [single_one]
    exact pres_smul _ pres_one
  refine ⟨fun k hk => ?_, fun b => ?_⟩
  · refine NearbyCycles.kernelWeightCosetInvariance_holds l E L q U F D μ hF hDk i _ _ _ _ (hCn l E L q U F D μ hF hDk i _ _ _ _
      (NearbyCycles.kernelWeightSingle_holds l E L q U F D μ hF hDk i k hk) hw) hw fun C => ?_
    have e := eqv_single_mul hk hp
    rw [hF.kt.1] at e
    exact cosetTotalWeight_eq_of_equiv e
  · have hu := NearbyCycles.kernel_weight_U_operator l E L q U F D μ hF hDk i b
    refine NearbyCycles.kernelWeightCosetInvariance_holds l E L q U F D μ hF hDk i _ _ _ _ (hCn l E L q U F D μ hF hDk i _ _ _ _ hu hw)
      (hCn l E L q U F D μ hF hDk i _ _ _ _ hw hu) fun C => ?_
    congr 1
    have e : MonoidAlgebra.single (1 : F.Lc.G (2 * Rank.r)) (o' : Ql l) = algebraMap (Ql l) _ (o' : Ql l) := by
      simp [MonoidAlgebra.coe_algebraMap]
    rw [e]; exact (Algebra.commutes _ _).symm

theorem polInv_C (n i : ℕ) (o' : OE E) : PolInv D Φ a ψ n i (MvPolynomial.C o') := by
  have hD := isSplitting_localGroup_at_place hF.kt.1 hF.loc hDk.inv
  haveI := Φ.𝒳t.add n
  obtain ⟨β, hβ⟩ := (hKL _ _ _ _ _ F.Pt (Φ.𝒳t.F n) (D.V.q i)).1 _ (isHecke_scalar (D := D) (μ := μ) (a := a) (ψ := ψ) (hKL := hKL) (hCn := hCn) (hA := hA) (hF := hF) (hDk := hDk) (hψ := hψ) i o')
  refine ⟨MonoidAlgebra.single 1 (o' : Ql l), _, β, NearbyCycles.kernel_weight_scalar l E L q U F D μ hF hDk i o', hβ, fun f => ?_, ?_⟩
  · exact (scalarKernel_hom F.Pt (Φ.𝒳t.F n) (D.V.q i) (Φ.𝒳t.s n) (fun a v => Φ.𝒳t.smul n _ a v) _ β hβ f).trans
      (congrArg (· • f) (polU_C Φ o' n).symm)
  · have e1 : PhiModuleTheory.PartialProductPolynomials.hP E (2 * Rank.r) ψ (MvPolynomial.C o') = MvPolynomial.monomial 0 ((o' : Ql l)) := by
      simp only [PhiModuleTheory.PartialProductPolynomials.hP, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C, RingHom.comp_apply]; rfl
    rw [e1, polynomialOperator_monomial, single_one]
    refine eqv_smul _ (eqv_symm ?_)
    have h1 : a.op 1 - 1 ∈ (ArithmeticGroupCohomology.Level.triv ℚ (AutomorphicRepresentationsGL.Iw (F.pv F.v₀) (2 * Rank.r))).ideal := by
      simpa [MonoidAlgebra.one_def] using a.alg 1
    have := eqv_of_ideal (S := Ql l) hD h1
    rw [map_one] at this
    rwa [← MvPolynomial.C_apply, MvPolynomial.C_1]

theorem polInv_add (n i : ℕ) (p p' : MvPolynomial (Fin (2 * Rank.r + 1)) (OE E)) (hp : PolInv D Φ a ψ n i p)
    (hp' : PolInv D Φ a ψ n i p') : PolInv D Φ a ψ n i (p + p') := by
  haveI := Φ.𝒳t.add n
  obtain ⟨w, K, β, hw, hβ, hf, he⟩ := hp
  obtain ⟨w', K', β', hw', hβ', hf', he'⟩ := hp'
  refine ⟨w + w', K + K', β + β', hA l E L q U F D μ hF hDk i _ _ _ _ hw hw',
    ((hKL _ _ _ _ _ F.Pt (Φ.𝒳t.F n) (D.V.q i)).2.1 _ _ _ _ hβ hβ').2.2, fun f => ?_, ?_⟩
  · have h1 : (β + β').hom f = β.hom f + β'.hom f := rfl
    exact h1.trans ((congrArg₂ (· + ·) (hf f) (hf' f)).trans ((add_smul _ _ f).symm.trans
      (congrArg (· • f) (congrFun (polU_add_eq Φ p p') n).symm)))
  · rw [map_add, polynomialOperator_add]; exact eqv_add he he'

theorem polInv_mul (n i : ℕ) (p : MvPolynomial (Fin (2 * Rank.r + 1)) (OE E)) (k : Fin (2 * Rank.r + 1))
    (hp : PolInv D Φ a ψ n i p) : PolInv D Φ a ψ n i (p * MvPolynomial.X k) := by
  have hD := isSplitting_localGroup_at_place hF.kt.1 hF.loc hDk.inv
  haveI := Φ.𝒳t.add n
  obtain ⟨w, K, β, hw, hβ, hf, he⟩ := hp
  have KL := hKL _ _ _ _ _ F.Pt (Φ.𝒳t.F n) (D.V.q i)
  obtain ⟨hkU, hXU⟩ := KL.2.2 (Sum.inr k)
  obtain ⟨βU, hβU⟩ := KL.1 _ hkU
  have hu := NearbyCycles.kernel_weight_U_operator l E L q U F D μ hF hDk i (Sum.inr k)
  refine ⟨w * ((sU μ k)⁻¹ • representativeSum (S := Ql l) F.Pt (Sum.inr k : IxU Rank.r)), _, βU ≫ β,
    hCn l E L q U F D μ hF hDk i _ _ _ _ hw hu, (KL.2.1 _ _ _ _ hβ hβU).2.1, fun f => ?_, ?_⟩
  · have h1 : (βU ≫ β).hom f = β.hom (βU.hom f) := rfl
    exact h1.trans ((hf _).trans ((congrArg (heckePolynomialElement Φ p n • ·) (hXU βU hβU f)).trans ((mul_smul _ _ f).symm.trans
      (congrArg (· • f) (congrFun (polU_mul_X Φ p k) n).symm))))
  · refine eqv_trans (eqv_mul he (hψ k) (pres_smul _ (polynomialOperator_preserves a hD _))) ?_
    rw [mul_smul_comm]
    refine eqv_trans (eqv_smul _ (equiv_polynomialOperator_mul a hD _ _)) ?_
    rw [← polynomialOperator_smul]
    have e : PhiModuleTheory.PartialProductPolynomials.hP E (2 * Rank.r) ψ (p * MvPolynomial.X k) =
        (ψ k.val)⁻¹ • (PhiModuleTheory.PartialProductPolynomials.hP E (2 * Rank.r) ψ p * PhiModuleTheory.PartialProductPolynomials.thP (2 * Rank.r) k.val) := by
      rw [map_mul, PhiModuleTheory.PartialProductPolynomials.hP, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X, ← MvPolynomial.coe_eval₂Hom,
        ← PhiModuleTheory.PartialProductPolynomials.hP, MvPolynomial.C_mul', mul_smul_comm]
    rw [e]; exact eqv_refl _

theorem polOp (n i : ℕ) (p : MvPolynomial (Fin (2 * Rank.r + 1)) (OE E)) : PolInv D Φ a ψ n i p := by
  induction p using MvPolynomial.induction_on with
  | C o' => exact polInv_C D Φ μ a ψ hKL hCn hA hF hDk hψ n i o'
  | add p p' hp hp' => exact polInv_add D Φ μ a ψ hKL hCn hA hF hDk hψ n i p p' hp hp'
  | mul_X p k hp => exact polInv_mul D Φ μ a ψ hKL hCn hA hF hDk hψ n i p k hp
end
end PhiModuleTheory.PolynomialHeckeOperator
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
namespace PhiModuleTheory.PolynomialCommutationRelation
open ChangeOfWeight Classicality Classicality.InteriorCohomologyKernel PhiModuleTheory.LocalFactorProjections PhiModuleTheory.RightInvariantOperatorEquivalence PhiModuleTheory.GroupSplittingDoubleCoset PhiModuleTheory.RepresentativeSumTranslation PhiModuleTheory.GroupAlgebraOperator PhiModuleTheory.LocalSplittingAtPlace PhiModuleTheory.PolynomialHeckeOperator PhiModuleTheory.WeightedKernelStatements

section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  [IsLocalRing (PS E 2)] {F : UnitaryHeckeFrame l E L q U} (D : ClassicalWeightData F) {Z : TwistedFamilyData F} {o : F.Lc.V → Bool} (Φ : PowerSeriesCellFamily Z o)
  (μ : F.Lc.Emb → Fin (2 * Rank.r) → ℤ)
  (a : (ArithmeticGroupCohomology.Level.triv ℚ (AutomorphicRepresentationsGL.Iw (F.pv F.v₀) (2 * Rank.r))).Act (MvPolynomial (Fin (2 * Rank.r) ⊕ Fin (2 * Rank.r)) ℚ))
  (hKL : T.KerLaw) (hCn : KernelWeightConvolution) [IsDiscreteValuationRing (OE E)] (hF : F.Ok) (hDk : D.Ok μ)
include hKL hCn hF hDk

theorem comm_rel (n i : ℕ) (c c' : Ql l) (t t' : MvPolynomial (Fin (2 * Rank.r) ⊕ Fin (2 * Rank.r)) ℚ)
    (K K' : F.Lc.G (2 * Rank.r) →₀ Module.End (PS E 2) (D.V.q i).X)
    (β β' : indRep F.Pt (Φ.𝒳t.F n) (D.V.q i) ⟶ indRep F.Pt (Φ.𝒳t.F n) (D.V.q i))
    (hK : IsKernelOfTensorOperator D c (a.op t) i K) (hK' : IsKernelOfTensorOperator D c' (a.op t') i K')
    (hβ : IsKer F.Pt (Φ.𝒳t.F n) (D.V.q i) K β) (hβ' : IsKer F.Pt (Φ.𝒳t.F n) (D.V.q i) K' β') : β ≫ β' = β' ≫ β := by
  have hD := isSplitting_localGroup_at_place hF.kt.1 hF.loc hDk.inv
  haveI := Φ.𝒳t.add n
  have KL := hKL _ _ _ _ _ F.Pt (Φ.𝒳t.F n) (D.V.q i)
  have hw := NearbyCycles.wkZ_holds l E L q U F D μ hF hDk i c (a.op t) K hK
  have hw' := NearbyCycles.wkZ_holds l E L q U F D μ hF hDk i c' (a.op t') K' hK'
  have h1 := (KL.2.1 _ _ _ _ hβ' hβ).2.1
  have h2 := (KL.2.1 _ _ _ _ hβ hβ').2.1
  refine (KL.2.1 _ _ _ _ h1 h2).1 (NearbyCycles.kernelWeightCosetInvariance_holds l E L q U F D μ hF hDk i _ _ _ _ (hCn l E L q U F D μ hF hDk i _ _ _ _ hw' hw)
    (hCn l E L q U F D μ hF hDk i _ _ _ _ hw hw') fun C => ?_)
  have hz : a.op t' * a.op t - a.op t * a.op t' ∈ (ArithmeticGroupCohomology.Level.triv ℚ (AutomorphicRepresentationsGL.Iw (F.pv F.v₀) (2 * Rank.r))).ideal := by
    have e : a.op t' * a.op t - a.op t * a.op t' = (a.op (t * t') - a.op t * a.op t') - (a.op (t' * t) - a.op t' * a.op t) := by
      rw [mul_comm t t']; abel
    rw [e]; exact sub_mem (a.mul t t') (a.mul t' t)
  have e1 := eqv_of_ideal (S := Ql l) hD hz
  rw [map_mul, map_mul] at e1
  have e2 : Eqv F.Pt.K ((c' • localGroupAlgebraMap (S := Ql l) D.inV (a.op t')) * (c • localGroupAlgebraMap D.inV (a.op t)))
      ((c • localGroupAlgebraMap (S := Ql l) D.inV (a.op t)) * (c' • localGroupAlgebraMap D.inV (a.op t'))) := by
    rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm c' c]
    exact eqv_smul _ e1
  rw [hF.kt.1] at e2
  exact cosetTotalWeight_eq_of_equiv e2

variable (ψ : ℕ → Ql l) (hA : KernelWeightAdd)
  (hψ : ∀ k : Fin (2 * Rank.r + 1), Eqv F.Pt.K ((sU μ k)⁻¹ • representativeSum (S := Ql l) F.Pt (Sum.inr k : IxU Rank.r))
    ((ψ k.val)⁻¹ • opA a D.inV (PhiModuleTheory.PartialProductPolynomials.thP (2 * Rank.r) k.val)))
include hA hψ

theorem pol_rel (n i : ℕ) (c : Ql l) (t : MvPolynomial (Fin (2 * Rank.r) ⊕ Fin (2 * Rank.r)) ℚ)
    (K : F.Lc.G (2 * Rank.r) →₀ Module.End (PS E 2) (D.V.q i).X)
    (β : indRep F.Pt (Φ.𝒳t.F n) (D.V.q i) ⟶ indRep F.Pt (Φ.𝒳t.F n) (D.V.q i))
    (hK : IsKernelOfTensorOperator D c (a.op t) i K) (hβ : IsKer F.Pt (Φ.𝒳t.F n) (D.V.q i) K β)
    (p p' : MvPolynomial (Fin (2 * Rank.r + 1)) (OE E))
    (hpp : PhiModuleTheory.PartialProductPolynomials.hP E (2 * Rank.r) ψ p * MvPolynomial.C c * MvPolynomial.map (algebraMap ℚ (Ql l)) t =
      PhiModuleTheory.PartialProductPolynomials.hP E (2 * Rank.r) ψ p') (f : Ind F.Pt (Φ.𝒳t.F n) (D.V.q i)) :
    heckePolynomialElement Φ p n • β.hom f = heckePolynomialElement Φ p' n • f := by
  have hD := isSplitting_localGroup_at_place hF.kt.1 hF.loc hDk.inv
  have hp1 : PolInv D Φ a ψ n i p := polOp (D := D) (Φ := Φ) (μ := μ) (a := a) (ψ := ψ) (hKL := hKL) (hCn := hCn) (hA := hA)
    (hF := hF) (hDk := hDk) (hψ := hψ) n i p
  have hp2 : PolInv D Φ a ψ n i p' := polOp (D := D) (Φ := Φ) (μ := μ) (a := a) (ψ := ψ) (hKL := hKL) (hCn := hCn) (hA := hA)
    (hF := hF) (hDk := hDk) (hψ := hψ) n i p'
  unfold PolInv at hp1 hp2
  obtain ⟨wp, Kp, βp, hwp, hβp, hfp, hep⟩ := hp1
  obtain ⟨wp', Kp', βp', hwp', hβp', hfp', hep'⟩ := hp2
  have hwz := NearbyCycles.wkZ_holds l E L q U F D μ hF hDk i c (a.op t) K hK
  haveI := Φ.𝒳t.add n
  have KL := hKL _ _ _ _ _ F.Pt (Φ.𝒳t.F n) (D.V.q i)
  have h1 := (KL.2.1 _ _ _ _ hβp hβ).2.1
  have hEq : KerEq F.Pt (D.V.q i) (endConvolution F.Pt (D.V.q i) Kp K) Kp' := by
    refine NearbyCycles.kernelWeightCosetInvariance_holds l E L q U F D μ hF hDk i _ _ _ _ (hCn l E L q U F D μ hF hDk i _ _ _ _ hwp hwz) hwp' fun C => ?_
    have e : Eqv F.Pt.K (wp * (c • localGroupAlgebraMap (S := Ql l) D.inV (a.op t))) wp' := by
      refine eqv_trans (eqv_mul hep (eqv_refl _) (pres_smul c (pres_op a hD t))) ?_
      refine eqv_trans (eqv_mul (eqv_refl _) (eqv_smul c (eqv_symm (equiv_polynomialOperator_map a hD t)))
        (pres_smul c (polynomialOperator_preserves a hD _))) ?_
      rw [← polynomialOperator_smul, ← MvPolynomial.C_mul']
      refine eqv_trans (equiv_polynomialOperator_mul a hD _ _) ?_
      rw [← mul_assoc, hpp]
      exact eqv_symm hep'
    rw [hF.kt.1] at e
    exact cosetTotalWeight_eq_of_equiv e
  have h2 : β ≫ βp = βp' := (KL.2.1 _ _ _ _ h1 hβp').1 hEq
  have h3 : (β ≫ βp).hom f = βp.hom (β.hom f) := rfl
  exact (hfp (β.hom f)).symm.trans (h3.symm.trans ((congrArg (fun γ => γ.hom f) h2).trans (hfp' f)))
end
end PhiModuleTheory.PolynomialCommutationRelation
end
end
