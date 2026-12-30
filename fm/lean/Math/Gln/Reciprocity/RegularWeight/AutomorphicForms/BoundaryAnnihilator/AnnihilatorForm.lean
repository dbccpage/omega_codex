import Gln.Reciprocity.RegularWeight.AutomorphicForms.CharacteristicZeroLift.Substatements
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.GroupCohomology.MapAdditivity
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BoundaryAnnihilator.SphericalExtension
import Gln.Reciprocity.RegularWeight.Assembly.Cohomology.LiftsFromVanishing
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.UnitaryOperators.GenericElement
section
open scoped NumberField Matrix Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol Ql)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂)
open ArithmeticGroupCohomology (IsLev Level IsTorsionFreeLevel)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace AnnihilatorToDeterminant
theorem coeff_complexTransport {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) {G : Type} (z : MonoidAlgebra (Ql p) G) :
    (complexGroupAlgebraImage ι z).coeff = Finsupp.mapRange ι (map_zero ι) z.coeff := by
  ext g
  simp only [complexGroupAlgebraImage, MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_single, Finsupp.finsetSum_apply, Finsupp.single_apply,
    Finsupp.mapRange_apply]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Finsupp.notMem_support_iff.1 h, map_zero]
theorem zQ_sub_single_one {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) {G : Type} [Monoid G] (z : MonoidAlgebra (Ql p) G) (a : Ql p) :
    complexGroupAlgebraImage ι (z - MonoidAlgebra.single 1 a) = complexGroupAlgebraImage ι z - MonoidAlgebra.single 1 (ι a) := by
  apply MonoidAlgebra.coeff_injective
  ext g
  have h1 := congrArg (fun y => y g) (coeff_complexTransport ι (z - MonoidAlgebra.single 1 a))
  have h2 := congrArg (fun y => y g) (coeff_complexTransport ι z)
  simp only [Finsupp.mapRange_apply] at h1 h2
  have e1 : (complexGroupAlgebraImage ι z - MonoidAlgebra.single 1 (ι a)).coeff g = (complexGroupAlgebraImage ι z).coeff g - (MonoidAlgebra.single 1 (ι a)).coeff g := by
    rw [← Finsupp.sub_apply]; rfl
  have e2 : (z - MonoidAlgebra.single 1 a).coeff g = z.coeff g - (MonoidAlgebra.single 1 a).coeff g := by
    rw [← Finsupp.sub_apply]; rfl
  rw [h1, e1, h2, e2, map_sub, MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single, Finsupp.single_apply,
    Finsupp.single_apply]
  split_ifs <;> simp
theorem mapDomain_sub_single {G H : Type} [Monoid G] [Monoid H] {K : Type} [CommRing K] (j : G →* H)
    (z : MonoidAlgebra K G) (a : K) :
    MonoidAlgebra.mapDomain j (z - MonoidAlgebra.single 1 a) = MonoidAlgebra.mapDomain j z - MonoidAlgebra.single 1 a := by
  have h := MonoidAlgebra.mapDomain_add j (z - MonoidAlgebra.single 1 a) (MonoidAlgebra.single 1 a)
  rw [sub_add_cancel, MonoidAlgebra.mapDomain_single, map_one] at h
  exact eq_sub_of_add_eq h.symm
end AnnihilatorToDeterminant
open AnnihilatorToDeterminant in
theorem galoisDeterminant_of_annihilatorForm [Rank] (h : MaximalLevelAnnihilatorForm) : MaximalLevelStatement := by
  intro d₀
  obtain ⟨N₁, h₁⟩ := h d₀
  refine ⟨N₁, fun E _ _ p _ S J₀ hd hq hb => ?_⟩
  obtain ⟨bad, h₂⟩ := h₁ E p S J₀ hd hq hb
  refine ⟨bad, fun ℓ hℓ hbad hs S₀ J hshp hJ => ?_⟩
  have hA := h₂ ℓ hℓ hbad hs S₀ J hshp hJ
  intro hS ι v w₀ l d k W Λ M' T _ _ _ _ _ _ W₀ κ' κ 𝓜 ev g X s pl z h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  obtain ⟨m, Pi, hP, hQ⟩ :=
    hA hS ι v w₀ l d k W Λ M' T W₀ κ' κ 𝓜 ev g X s pl z h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  refine ⟨m, Pi, hP, fun c Q hc hQ0 => ?_⟩
  choose jx hjx using fun x => (h14 x).2.2
  refine hQ jx Q (fun x => (hjx x).1) fun j => ?_
  let c' : X → Ql p := fun x => ι.symm (c j x)
  have hev : MvPolynomial.eval c' (MvPolynomial.map ((algebraMap (Ol p) (Ql p)).comp (algebraMap Λ (Ol p))) Q) = 0 := by
    rw [MvPolynomial.eval_map]
    apply ι.injective
    rw [map_zero, ← hQ0 j]
    show (ι : Ql p →+* ℂ) _ = _
    rw [MvPolynomial.eval₂_comp_left]
    congr 1
    funext x
    simp [c']
  refine Ideal.span_mono ?_ (PolynomialEvaluationIdeal.mem_span_of_eval c' _ hev)
  rintro _ ⟨x, rfl⟩
  refine ⟨pl x, jx x, z x - MonoidAlgebra.single 1 (c' x), ?_, (h14 x).2.1, (hjx x).1, ?_, ?_⟩
  · have h0 := (h14 x).1
    rw [← hS] at h0
    simpa using h0
  · have e : algebraMap (Ql p) (MonoidAlgebra (Ql p) (UUa E)) (c' x) = MonoidAlgebra.single 1 (c' x) := rfl
    rw [PolynomialEvaluationIdeal.polyOp_X_sub_C, mapDomain_sub_single]
    simp only [e, sub_self]
    exact zero_mem _
  · intro y hy
    rw [zQ_sub_single_one, map_sub, LinearMap.sub_apply, hc j x (jx x) y (hjx x).1 hy, Representation.asAlgebraHom_single,
      map_one]
    simp [c']
end AutomorphicCohomology
end
end
section
namespace AutomorphicCohomology
variable [IwahoriModel.Rank]
theorem of_van (hV : UnitaryVanishing.Van) : MaximalLevelAnnihilatorForm :=
  annihilatorForm_of_inputs_holds (torsionCoefficientVanishingStatement_of hV) (latticeCoefficientVanishingStatement_of hV IntegralDuality.finTop_holds IntegralDuality.finPres_holds) chrS_holds fSEx_holds shK_holds IntegralDuality.baseCh_holds IntegralDuality.shP
    IntegralDuality.unitarySPartExists_holds IntegralDuality.unitary_geometricData IntegralDuality.pullS IntegralDuality.relativeLongExactSequence_holds IntegralDuality.coefficientLongExactSequence_holds IntegralDuality.mapLaw IntegralDuality.intN1 IntegralDuality.semi IntegralDuality.elem IntegralDuality.cmp IwahoriModel.VC.localUnitaryEmbedding_exists cohIso_holds
theorem galoisDeterminant_of_vanishing (hV : UnitaryVanishing.Van) : MaximalLevelStatement := galoisDeterminant_of_annihilatorForm (of_van hV)
end AutomorphicCohomology
end
