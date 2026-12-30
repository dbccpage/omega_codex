import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SatakeValues.GeneratorSmallness
import Gln.Functoriality.SmallRank.NumberFields.QuadraticCMExtensions.GaloisGroups
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.UnramifiedCMExtension
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.AutomorphicInduction
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.WeilDelignePurity
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.InductionMackey
import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.DecompositionGroups
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BoundaryCohomology.SiegelTowerCone
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SatakeValues.CyclotomicSquareCharacter
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Gln.Reciprocity.RegularWeight.Adeles.UnitaryGroup.TraceDual
section

open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace PointAtConstants
open T PointCharacterEigenvalues
theorem chain {O A R₀ R₁ : Type} [CommRing O] [CommRing A] [Algebra O A] [CommRing R₀] [Algebra O R₀] [CommRing R₁]
    [Algebra O R₁] {σ σ' : Type} (f : R₀ →ₐ[O] R₁) (ε : A →ₐ[O] O) (h : MvPolynomial σ' (TensorExtensionRing O A R₁) →+* MvPolynomial σ (TensorExtensionRing O A R₁))
    (hh : ∀ c, h (MvPolynomial.C c) = MvPolynomial.C c) (z : R₀) :
    MvPolynomial.map (TensorExtensionRing.aug R₁ ε) (h (MvPolynomial.map (Algebra.TensorProduct.map f (AlgHom.id O A)).toRingHom
      (MvPolynomial.C (TensorExtensionRing.inl O A R₀ z)))) = MvPolynomial.C (f z) := by
  have e1 : MvPolynomial.map (Algebra.TensorProduct.map f (AlgHom.id O A)).toRingHom (MvPolynomial.C (TensorExtensionRing.inl O A R₀ z)) =
      (MvPolynomial.C (TensorExtensionRing.inl O A R₁ (f z)) : MvPolynomial σ' (TensorExtensionRing O A R₁)) := by
    refine (MvPolynomial.map_C _ _).trans ?_
    congr 1
  rw [e1, hh, MvPolynomial.map_C]
  congr 1
  show (Algebra.TensorProduct.lift (AlgHom.id O R₁) ((Algebra.ofId O R₁).comp ε) fun _ _ => Commute.all _ _) (f z ⊗ₜ[O] (1 : A)) = f z
  rw [Algebra.TensorProduct.lift_tmul]
  simp
theorem zCh_holds : ZCh := by
  intro Rk l _ E L _ _ q U _ _ F Z hFo hZ hB 𝒢 h𝒢 o Φ hΦ x
  simp only [PowerSeriesCellFamily.pointOnThirdRing, PowerSeriesCellFamily.pointOnSecondRing, PowerSeriesCellFamily.pointOnFirstRing, RingHom.comp_apply]
  congr 1
  funext n
  simp only [piPolynomialAugmentation, PowerSeriesCellFamily.ρ₀, piMvPolynomialMap, UnitaryHeckeFrame.tU, RingHom.pi_apply, RingHom.comp_apply, Pi.evalRingHom_apply, MvPolynomial.map_C,
    monomialSubstitution₂, MvPolynomial.eval₂Hom_C]
  exact chain (Z.ρW n) Φ.aug _ (fun c => MvPolynomial.eval₂Hom_C _ _ _) _
end PointAtConstants
end Classicality
end
end
section

open NumberField
open AdelicSymplecticBasics (Pl)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld G Gal)
open IwahoriModel (Rank)
open scoped Classical Pointwise

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace FrobeniusConjugacy
open T PointCharacterEigenvalues
theorem galIff {c : G} (hc : AutomorphicRepresentationsGL.IsCx c) (L : Fld) [NumberField L] [IsCMField L] (g : G) :
    g ∈ Gal L ↔ c * g * c⁻¹ ∈ Gal L := by
  rw [← Subgroup.smul_mem_pointwise_smul_iff (a := MulAut.conj c), CMBaseChange.conj_smul_gal_of_isCx hc L]
  rfl
theorem frC_holds : FrC := by
  intro Rk l _ E L _ _ q U _ _ F Z hFo hZ hB 𝒢 h𝒢 w φ ⟨P, hOv, hFr⟩
  have hc := h𝒢.base.2.2.2
  refine ⟨𝒢.cx • P, ⟨WeilDeligneTheory.max_smul _ hOv.1, ?_⟩, AutomorphicRepresentationsGL.frob_conj AutomorphicRepresentationsGL.GaloisRepresentationBasics.satRes' inferInstance (galIff hc L) hOv.1 hFr⟩
  rw [show cP w = AutomorphyLiftingStatement.conjPlace L w from rfl, ← UnitarySimilitudeShimura.ImaginaryQuadraticFields₂.cv_eq_cPl_apply]
  exact (BaseChangeAndInduction.Q.conjPlace_asIdeal_eq_under_smul hc w hOv.2).symm
end FrobeniusConjugacy
end Classicality
end
end
section

namespace Classicality
namespace PointReducibility
theorem limitRepFrobeniusTraces_holds (hU : BoundaryPointStatements.PointFactorsThroughUltrafilter) : LimitRepFrobeniusTraces :=
  PointTraceAssembly.limitRepFrobeniusTraces_of hU PointAtConstants.zCh_holds ComparisonPlaceInclusion.plF_holds FrobeniusConjugacy.frC_holds BlockTraceEigenvalues.eigenvalueSumsEqTrace_holds
end PointReducibility
namespace PointCharacterEigenvalues
theorem frobeniusTracesOfZeta_holds : FrobeniusTracesOfZeta := PointReducibility.limitRepFrobeniusTraces_holds
end PointCharacterEigenvalues
end Classicality

end
section

open NumberField
open AdelicSymplecticBasics (Pl)
open CharactersWithLocalConditions (Fld G Gal Qb Zb IsFrob)
open scoped Pointwise

noncomputable section
namespace Classicality
namespace FrobeniusComplexConjugation
variable {L : Fld} [NumberField L] [IsCMField L] {cx : G}
theorem isCx_apply_eq_complexConj (hcx : AutomorphicRepresentationsGL.IsCx cx) (x : L) : cx (x : Qb) = ((IsCMField.complexConj L x : L) : Qb) := by
  obtain ⟨ι, hι⟩ := hcx
  apply ι.injective
  rw [hι]
  have := IsCMField.complexEmbedding_complexConj (K := L) (ι.comp (algebraMap L Qb)) x
  simp only [RingHom.comp_apply] at this
  exact this.symm
theorem isCx_inv_apply_eq_complexConj (hcx : AutomorphicRepresentationsGL.IsCx cx) (x : L) : cx⁻¹ (x : Qb) = ((IsCMField.complexConj L x : L) : Qb) := by
  have h := isCx_apply_eq_complexConj hcx (IsCMField.complexConj L x)
  rw [IsCMField.complexConj_apply_apply] at h
  rw [← h]
  exact cx.symm_apply_apply _
theorem under_complexConj_smul (hcx : AutomorphicRepresentationsGL.IsCx cx) (P : Ideal Zb) :
    (cx • P).under (𝓞 L) = (P.under (𝓞 L)).comap (IsCMField.ringOfIntegersComplexConj L) := by
  ext x
  simp only [Ideal.under, Ideal.mem_comap, Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  have e : cx⁻¹ • algebraMap (𝓞 L) Zb x = algebraMap (𝓞 L) Zb (IsCMField.ringOfIntegersComplexConj L x) :=
    NumberField.RingOfIntegers.ext (FrobeniusComplexConjugation.isCx_inv_apply_eq_complexConj hcx (x : L))
  rw [e]
end FrobeniusComplexConjugation
theorem FrobeniusComplexConjugation.frConj_holds : GenericElementEnumeration.FrConj := by
  intro L _ _ cx hcx w φ ⟨P, ⟨hP, hu⟩, hφ⟩
  have hU : (cx • P).under (𝓞 L) = (AutomorphyLiftingStatement.conjPlace L w).asIdeal := by
    rw [FrobeniusComplexConjugation.under_complexConj_smul hcx, hu]
    rfl
  refine ⟨cx • P, ⟨Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv G Zb cx), hU⟩, ?_, fun y => ?_⟩
  · rw [CharactersWithLocalConditions.mem_Gal]
    intro x hx
    have h1 := FrobeniusComplexConjugation.isCx_inv_apply_eq_complexConj hcx ⟨x, hx⟩
    simp only [AlgEquiv.mul_apply]
    rw [show cx⁻¹ x = cx⁻¹ ((⟨x, hx⟩ : L) : Qb) from rfl, h1, CharactersWithLocalConditions.mem_Gal.1 hφ.1 _ (SetLike.coe_mem _),
      FrobeniusComplexConjugation.isCx_apply_eq_complexConj hcx, IsCMField.complexConj_apply_apply]
  · have hN : Nat.card (𝓞 L ⧸ (cx • P).under (𝓞 L)) = Nat.card (𝓞 L ⧸ P.under (𝓞 L)) := by
      rw [hU, hu]
      exact Nat.card_congr (Ideal.quotientEquiv _ _ (IsCMField.ringOfIntegersComplexConj L).toRingEquiv
        (Ideal.map_comap_of_surjective _ (IsCMField.ringOfIntegersComplexConj L).surjective _).symm).toEquiv
    rw [hN, Ideal.mem_pointwise_smul_iff_inv_smul_mem]
    simpa [smul_sub, mul_smul, smul_pow'] using hφ.2 (cx⁻¹ • y)
end Classicality
end
end
section

open Finset

noncomputable section
namespace Classicality
namespace SatakeEsymmCombination
variable {K : Type} [Field K]
theorem esymm_cons (a : K) (s : Multiset K) (k : ℕ) : (a ::ₘ s).esymm (k + 1) = s.esymm (k + 1) + a * s.esymm k := by
  simp only [Multiset.esymm, Multiset.powersetCard_cons, Multiset.map_add, Multiset.sum_add, Multiset.map_map,
    Function.comp_def, Multiset.prod_cons, Multiset.sum_map_mul_left]
theorem esymm_nil (j : ℕ) : (0 : Multiset K).esymm j = if j = 0 then 1 else 0 := by
  cases j with
  | zero => simp [Multiset.esymm]
  | succ j => simp [Multiset.esymm, Multiset.powersetCard_eq_empty _ (by simp : Multiset.card (0 : Multiset K) < j + 1)]
theorem esymm_add (s t : Multiset K) : ∀ k, (s + t).esymm k = ∑ p ∈ antidiagonal k, s.esymm p.1 * t.esymm p.2 := by
  induction t using Multiset.induction_on with
  | empty =>
    intro k
    rw [add_zero, Finset.sum_eq_single (k, 0)]
    · simp [esymm_nil]
    · rintro ⟨i, j⟩ hp hne
      have : j ≠ 0 := by
        rintro rfl
        apply hne
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
        simp only [add_zero] at hp
        rw [hp]
      simp [esymm_nil, this]
    · intro h; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (add_zero k)) h
  | cons a t ih =>
    intro k
    rw [Multiset.add_cons]
    cases k with
    | zero => simp [Multiset.esymm]
    | succ k =>
      rw [esymm_cons, ih, ih, Nat.sum_antidiagonal_succ', Nat.sum_antidiagonal_succ']
      simp only [esymm_cons, mul_add, Finset.sum_add_distrib]
      have e0 : (a ::ₘ t).esymm 0 = t.esymm 0 := by simp [Multiset.esymm]
      rw [e0, Finset.mul_sum]
      have : ∑ i ∈ antidiagonal k, s.esymm i.1 * (a * t.esymm i.2) = ∑ i ∈ antidiagonal k, a * (s.esymm i.1 * t.esymm i.2) :=
        Finset.sum_congr rfl fun i _ => by ring
      rw [this]
      ring
theorem esymm_map_mul (s : Multiset K) (c : K) (j : ℕ) : (s.map (c * ·)).esymm j = c ^ j * s.esymm j := by
  simp only [Multiset.esymm, Multiset.powersetCard_map, Multiset.map_map]
  rw [← Multiset.sum_map_mul_left]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun u hu => ?_)
  rw [Function.comp_apply, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, (Multiset.mem_powersetCard.1 hu).2,
    Multiset.map_id']
theorem esymm_big (s : Multiset K) {j : ℕ} (h : Multiset.card s < j) : s.esymm j = 0 := by
  simp [Multiset.esymm, Multiset.powersetCard_eq_empty _ h]
theorem triSum (a b : ℕ) : (a + b) * (a + b - 1) / 2 = a * (a - 1) / 2 + b * (b - 1) / 2 + a * b := by
  induction b with
  | zero => simp
  | succ b ih =>
    have h1 := Nat.triangle_succ (a + b)
    have h2 := Nat.triangle_succ b
    rw [show a + (b + 1) = a + b + 1 by ring, h1, ih, h2]
    ring
theorem double_sum_eq_antidiagonal_sum (r k : ℕ) (g : ℕ → ℕ → K) : ∑ a ∈ range (r + 1), ∑ b ∈ range (r + 1), (if a + b = k then g a b else 0) =
    ∑ p ∈ antidiagonal k, (if p.1 ≤ r ∧ p.2 ≤ r then g p.1 p.2 else 0) := by
  rw [← Finset.sum_product' (f := fun a b => if a + b = k then g a b else 0), ← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_congr (Finset.ext fun p => ?_) fun _ _ => rfl
  simp only [mem_filter, mem_product, mem_range, Finset.HasAntidiagonal.mem_antidiagonal]
  omega
theorem comb (r : ℕ) (c : K) (α β : Multiset K) (hα : Multiset.card α = r) (hβ : Multiset.card β = r) (Xv Yv : ℕ → K)
    (hX : ∀ a ≤ r, c ^ (a * (a - 1) / 2) * Xv a = α.esymm a) (hY : ∀ b ≤ r, c ^ (b * (b - 1) / 2) * Yv b = β.esymm b)
    (k : ℕ) : c ^ (k * (k - 1) / 2) * ∑ a ∈ range (r + 1), ∑ b ∈ range (r + 1),
      (if a + b = k then c ^ (a * (r - b)) * Xv a * Yv b else 0) = (α.map (c ^ r * ·) + β).esymm k := by
  rw [double_sum_eq_antidiagonal_sum, esymm_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hk : p.1 + p.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
  rw [esymm_map_mul]
  split_ifs with h
  · rw [← hX _ h.1, ← hY _ h.2, ← hk, triSum]
    have e : p.1 * p.2 + p.1 * (r - p.2) = r * p.1 := by
      rw [← Nat.mul_add, Nat.add_sub_cancel' h.2, Nat.mul_comm]
    rw [show (c ^ r) ^ p.1 = c ^ (p.1 * p.2) * c ^ (p.1 * (r - p.2)) by rw [← pow_add, e, ← pow_mul]]
    ring
  · rw [mul_zero]
    rcases not_and_or.1 h with h1 | h1
    · rw [esymm_big α (by omega), mul_zero, zero_mul]
    · rw [esymm_big β (by omega), mul_zero]
end SatakeEsymmCombination
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField
open AdelicSymplecticBasics (Pl)
open CharactersWithLocalConditions (Fld G Gal)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open IwahoriModel (Rank)
open UnitaryLift (cP)
open scoped Classical

set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace HeckeLiftAtPlace
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  [IsDiscreteValuationRing (OE E)] [IsLocalRing (PS E 2)] {F : UnitaryHeckeFrame l E L q U} {Z : TwistedFamilyData F} {𝒢 : PointGaloisData Z}
theorem notMem_and_conj_ne_and_ne_taylorWiles_place (hF : F.Ok) {n : ℕ} {v : Pl L} (hv : v ∈ 𝒢.W n) :
    v ∉ F.S ∧ cP v ≠ v ∧ v ∉ UnitaryTraceFormula.ovP L l ∧ ∀ a, v ≠ F.Λ₂.w n a := by
  obtain ⟨h1, h2, -⟩ : v ∉ F.PlacesWithAuxiliary n ∧ cP v ≠ v ∧ _ := hv
  have hS : v ∉ F.S := fun h => h1 (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  refine ⟨hS, h2, fun ho => ?_, fun a => ?_⟩
  · obtain ⟨S₀, hS₀, hsh⟩ := hF.lev.shp
    exact hS (hsh.sub (Finset.mem_coe.1 (hS₀ ▸ ho)))
  · induction a using Fin.addCases with
    | left i =>
      obtain ⟨h, -⟩ := hF.dbl.fst n i
      rw [← h]
      intro e
      exact h1 (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, e.symm⟩)))
    | right i =>
      obtain ⟨h, -⟩ := hF.dbl.snd n i
      rw [← h]
      intro e
      exact h1 (Finset.mem_union_right _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, e.symm⟩))
theorem absNorm_eq {ℓ : ℕ} (hs : MiddleDegreeVanishing.SplitsCompletelyIn L ℓ) {v : Pl L} (hv : ((ℓ : ℕ) : 𝓞 L) ∈ v.asIdeal) :
    Ideal.absNorm v.asIdeal = ℓ := by
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  exact (hs v hv).1
theorem frob_gal {v : Pl L} {φ : G} (h : FrAt v φ) : φ ∈ Gal L := by
  obtain ⟨P, -, hP⟩ := h
  exact hP.1
theorem tend (hF : F.Ok) (h𝒢 : 𝒢.Ok) (ℓ : ℕ → ℕ) (v : ℕ → Pl L) (φ : ℕ → G)
    (h : ∀ n, MiddleDegreeVanishing.SplitsCompletelyIn L (ℓ n) ∧ ((ℓ n : ℕ) : 𝓞 L) ∈ (v n).asIdeal ∧ v n ∈ 𝒢.W n ∧ FrAt (v n) (φ n)) :
    Tendsto (fun n => ((ℓ n : ℕ) : Ql l)) (U : Filter ℕ) (nhds (𝒢.χU fun n => (φ n)⁻¹ : Ql l)) := by
  have hG : IsGaloisSequence L fun n => (φ n)⁻¹ := fun n => inv_mem (frob_gal (h n).2.2.2)
  refine (h𝒢.chU _ hG).congr fun n => ?_
  have e := h𝒢.chi.2.2 (v n) (φ n) (notMem_and_conj_ne_and_ne_taylorWiles_place hF (h n).2.2.1).2.2.1 (h n).2.2.2
  rw [e, absNorm_eq (h n).1 (h n).2.1]
  rfl
theorem zeta_or (hU : ∀ b : ∀ n, MvPolynomial (IxG F.Lc.V Rank.r) (F.𝒬₂.WeylInvariantLevelRing F.I n), (∀ᶠ n in (U : Filter ℕ), b n = 0) → Z.ζ b = 0)
    (b b₂ : ∀ n, MvPolynomial (IxG F.Lc.V Rank.r) (F.𝒬₂.WeylInvariantLevelRing F.I n)) (h : ∀ n, b n = b₂ n ∨ b n = 1) (h₂ : Z.ζ b₂ = 1) :
    Z.ζ b = 1 := by
  by_cases hB : {n | b n = b₂ n} ∈ U
  · have := hU (b - b₂) (Filter.mem_of_superset hB fun n hn => by simp only [Set.mem_setOf_eq] at hn ⊢; rw [Pi.sub_apply, hn, sub_self])
    rw [map_sub, h₂, sub_eq_zero] at this
    exact this
  · have hC := Ultrafilter.compl_mem_iff_notMem.2 hB
    have := hU (b - 1) (Filter.mem_of_superset hC fun n hn => by
      simp only [Set.mem_compl_iff, Set.mem_setOf_eq] at hn ⊢
      rw [Pi.sub_apply, (h n).resolve_left hn, Pi.one_apply, sub_self])
    rw [map_sub, map_one, sub_eq_zero] at this
    exact this
theorem exists_invariant_heckeOperator (hF : F.Ok) {n : ℕ} {v : Pl L} (hv : v ∈ 𝒢.W n) (a : ℕ) (b : Bool) (x : F.𝒬₂.R F.I n)
    (hT : a ≤ Rank.r → IsHeckeOperatorElement F.𝒬₂ F.ix₂ F.I n v a b x) : ∃ X : F.𝒬₂.WeylInvariantLevelRing F.I n, a ≤ Rank.r →
      InvariantRing.val _ _ X = x ∧ ∃ j, F.ix₂ n j = (v, a, b) ∧ (X = F.𝒬₂.tW F.I n (MvPolynomial.X j) ∨ (a = 0 ∧ X = 1)) := by
  by_cases ha : a ≤ Rank.r
  · have hs := notMem_and_conj_ne_and_ne_taylorWiles_place hF hv
    rcases hT ha with ⟨rfl, rfl⟩ | ⟨j, hj, rfl⟩
    · obtain ⟨j, hj⟩ := hF.all₂ n v 0 b hs.1 hs.2.1 hs.2.2.2 (Nat.zero_le _)
      exact ⟨1, fun _ => ⟨map_one _, j, hj, Or.inr ⟨rfl, rfl⟩⟩⟩
    · exact ⟨F.𝒬₂.tW F.I n (MvPolynomial.X j), fun _ => ⟨rfl, j, hj, Or.inl rfl⟩⟩
  · exact ⟨1, fun h => absurd h ha⟩
end HeckeLiftAtPlace
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField
open AdelicSymplecticBasics (Pl)
open CharactersWithLocalConditions (Fld G)
open AutomorphyLiftingStatement (Ql)
open LocalLiftingRing (Cf OE)
open IwahoriModel (Rank)
open UnitaryLift (cP)

noncomputable section
namespace Classicality
namespace LocalEigenvalueNonvanishing
theorem eig_card {l : ℕ} [Fact l.Prime] {m : ℕ} (M : Matrix (Fin m) (Fin m) (Ql l)) : (eig M).card = m := by
  unfold eig
  rw [IsAlgClosed.card_roots_eq_natDegree, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
theorem eig_ne {l : ℕ} [Fact l.Prime] {m : ℕ} (M : Matrix.GeneralLinearGroup (Fin m) (Ql l)) {x : Ql l}
    (hx : x ∈ eig M.val) : x ≠ 0 := by
  rintro rfl
  have h0 : M.val.charpoly.IsRoot 0 := (Polynomial.mem_roots'.1 hx).2
  have hd := Matrix.det_eq_sign_charpoly_coeff M.val
  rw [Polynomial.coeff_zero_eq_eval_zero, h0.eq_zero, mul_zero] at hd
  exact ((Matrix.isUnit_iff_isUnit_det _).1 M.isUnit).ne_zero hd
theorem case1 {K : Type} [Field K] {c x x' : K} {s : ℕ} (hc : c ≠ 0) (h : c * (c ^ (s + 1) * x) = c ^ (s + 1) * x') :
    x' = c * x := by
  have := mul_left_cancel₀ (pow_ne_zero (s + 1) hc) (show c ^ (s + 1) * (c * x) = c ^ (s + 1) * x' by rw [← h]; ring)
  exact this.symm
theorem case2 {K : Type} [Field K] {c x y : K} {s : ℕ} (hc : c ≠ 0) (hy : y ≠ 0) (h : c * (c ^ (s + 1) * x) = c ^ s / y) :
    x * y = (c ^ 2)⁻¹ := by
  have hs : c ^ s ≠ 0 := pow_ne_zero s hc
  rw [eq_div_iff hy] at h
  refine eq_inv_of_mul_eq_one_left (mul_left_cancel₀ hs ?_)
  linear_combination h
theorem case3 {K : Type} [Field K] {c x y : K} {s : ℕ} (hc : c ≠ 0) (hy : y ≠ 0) (h : c * (c ^ s / y) = c ^ (s + 1) * x) :
    x * y = 1 := by
  have hs : c ^ (s + 1) ≠ 0 := pow_ne_zero _ hc
  rw [mul_div_assoc', div_eq_iff hy] at h
  refine mul_left_cancel₀ hs ?_
  linear_combination -h
theorem case4 {K : Type} [Field K] {c y y' : K} {s : ℕ} (hc : c ≠ 0) (hy : y ≠ 0) (hy' : y' ≠ 0)
    (h : c * (c ^ s / y) = c ^ s / y') : y = c * y' := by
  have hs : c ^ s ≠ 0 := pow_ne_zero _ hc
  rw [mul_div_assoc', div_eq_div_iff hy hy'] at h
  refine mul_left_cancel₀ hs ?_
  linear_combination -h
end LocalEigenvalueNonvanishing
open GenericElementEnumeration in
theorem LocalEigenvalueNonvanishing.locNz_of (hU : BoundaryPointStatements.PointFactorsThroughUltrafilter) (hZ : ZetaLim) (hC : FrConj) (hH : HeckeValueEqSatakeEsymmOf) (hR : ResNz) (hG : GenNVal) : LocNz := by
  intro Rk l _ E L _ _ q U _ _ F Z hF hZo hB 𝒢 h𝒢 ℓ w φ t hL hE
  have hc : ∀ n, FrAt (cP (w n)) (𝒢.cx * φ n * 𝒢.cx⁻¹) := fun n =>
    hC L 𝒢.cx h𝒢.base.2.2.2 (w n) (φ n) (hL n).2.2.2.2.1
  obtain ⟨hχ, hlam, hk⟩ := hH hU hZ l E L q U F Z hF hZo hB 𝒢 h𝒢 ℓ w φ t hL hc
  rw [hG l E L q U F Z hF hZo hB 𝒢 h𝒢 ℓ t (limitCharacterInvFrobenius 𝒢 φ) hlam]
  obtain ⟨hp1, h1⟩ := hE w φ fun n => ⟨(hL n).2.2.2.1, (hL n).2.2.2.2.1⟩
  obtain ⟨-, h2⟩ := hE (fun n => cP (w n)) (fun n => 𝒢.cx * φ n * 𝒢.cx⁻¹) fun n =>
    ⟨IwahoriModel.PlacesOverCount.natCast_mem_conjPlace _ (hL n).2.2.2.1, hc n⟩
  have e2 : ∀ n, (𝒢.cx * φ n * 𝒢.cx⁻¹)⁻¹ = 𝒢.cx * (φ n)⁻¹ * 𝒢.cx⁻¹ := fun n => by group
  simp only [e2] at h2 hχ
  have hcu : ((𝒢.χU fun n => (φ n)⁻¹ : (Ql l)ˣ) : Ql l) = limitCharacterInvFrobenius 𝒢 φ := rfl
  simp only [hcu, hχ] at h1 h2
  have hc0 : limitCharacterInvFrobenius 𝒢 φ ≠ 0 := Units.ne_zero _
  obtain ⟨s, hs⟩ : ∃ s, Rank.r = s + 1 := ⟨Rank.r - 1, by have := Rk.pos; omega⟩
  refine hR (Ql l) (2 * Rank.r) (limitCharacterInvFrobenius 𝒢 φ) (heckeSequenceValue Z t) (rootsM 𝒢 φ) ?_ hk ?_ ?_
  · simp only [rootsM, Multiset.card_add, Multiset.card_map, LocalEigenvalueNonvanishing.eig_card]
    ring
  · intro i hi1 hi2 h
    refine hp1 i hi1 hi2 (Units.val_eq_one.1 ?_)
    rw [Units.val_pow_eq_pow_val]
    exact h
  · intro a ha b hb hab
    simp only [rootsM, Multiset.mem_add, Multiset.mem_map, hs, Nat.add_sub_cancel] at ha hb hab
    rcases ha with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩ <;> rcases hb with ⟨x', hx', rfl⟩ | ⟨y', hy', rfl⟩
    · exact (h1 x' hx').1 x hx (LocalEigenvalueNonvanishing.case1 hc0 hab)
    · refine (h1 x hx).2 y' hy' (-2) ?_
      rw [LocalEigenvalueNonvanishing.case2 hc0 (LocalEigenvalueNonvanishing.eig_ne _ hy') hab, Units.val_zpow_eq_zpow_val, hcu, zpow_neg, zpow_ofNat]
    · refine (h1 x' hx').2 y hy 0 ?_
      rw [LocalEigenvalueNonvanishing.case3 hc0 (LocalEigenvalueNonvanishing.eig_ne _ hy) hab, zpow_zero, Units.val_one]
    · exact (h2 y hy).1 y' hy' (LocalEigenvalueNonvanishing.case4 hc0 (LocalEigenvalueNonvanishing.eig_ne _ hy) (LocalEigenvalueNonvanishing.eig_ne _ hy') hab)
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField Finset
open AdelicSymplecticBasics (Pl)
open CharactersWithLocalConditions (Fld G Gal)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open IwahoriModel (Rank)
open UnitaryLift (cP)
open scoped Classical

noncomputable section
namespace Classicality
open GenericElementEnumeration in
theorem HeckeValuesAtPlace.heckeValueEqSatakeEsymmOf_holds : HeckeValueEqSatakeEsymmOf := by
  intro hU hZL Rk l _ E L _ _ q U _ _ F Z hF hZo hB 𝒢 h𝒢 ℓ w φ t hL hc
  have hW : ∀ n, w n ∈ 𝒢.W n := fun n => (hL n).2.2.1 _ (hL n).2.2.2.1
  have hmc : ∀ n, ((ℓ n : ℕ) : 𝓞 L) ∈ (cP (w n)).asIdeal := fun n => IwahoriModel.PlacesOverCount.natCast_mem_conjPlace _ (hL n).2.2.2.1
  have hWc : ∀ n, cP (w n) ∈ 𝒢.W n := fun n => (hL n).2.2.1 _ (hmc n)
  have t1 := HeckeLiftAtPlace.tend hF h𝒢 ℓ w φ fun n => ⟨(hL n).2.1, (hL n).2.2.2.1, hW n, (hL n).2.2.2.2.1⟩
  have t2 := HeckeLiftAtPlace.tend hF h𝒢 ℓ (fun n => cP (w n)) (fun n => 𝒢.cx * φ n * 𝒢.cx⁻¹)
    fun n => ⟨(hL n).2.1, hmc n, hWc n, hc n⟩
  have hχ : (𝒢.χU (fun n => (𝒢.cx * φ n * 𝒢.cx⁻¹)⁻¹) : Ql l) = limitCharacterInvFrobenius 𝒢 φ := tendsto_nhds_unique t2 t1
  have hlam : Z.ζ (fun n => ((ℓ n : ℕ) : MvPolynomial (IxG F.Lc.V Rank.r) (F.𝒬₂.WeylInvariantLevelRing F.I n))) = limitCharacterInvFrobenius 𝒢 φ := by
    refine hZL l E L q U F Z hF hZo hB 𝒢 h𝒢 ℓ _ fun K => ?_
    have hp : (0 : ℝ) < ‖(l : Ql l)‖ ^ K :=
      pow_pos (norm_pos_iff.2 (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)) K
    exact (Metric.tendsto_nhds.1 t1 _ hp).mono fun n h => by rw [← dist_eq_norm]; exact h.le
  refine ⟨hχ, hlam, fun k hk => ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · have e : (cR (IxG F.Lc.V Rank.r) fun n => Z.ρW n (F.𝒬t.tW F.I n (t n 0))) = 1 := funext fun n => by
      simp [cR, (hL n).2.2.2.2.2.1]
    simp [heckeSequenceValue, e, Multiset.esymm]
  choose i hi using fun n => (hL n).2.2.2.2.2.2 k hk1 hk
  choose xs ys hxy hρ using fun n => hZo.rho.op n (i n)
  have hxy' : ∀ n a, a ≤ Rank.r → IsHeckeOperatorElement F.𝒬₂ F.ix₂ F.I n (w n) a true (xs n a) ∧
      IsHeckeOperatorElement F.𝒬₂ F.ix₂ F.I n (cP (w n)) a false (ys n a) := fun n a ha => by
    have := hxy n a ha
    rwa [(hi n).1] at this
  choose XW hXW using fun n a => HeckeLiftAtPlace.exists_invariant_heckeOperator hF (hW n) a true (xs n a) fun ha => (hxy' n a ha).1
  choose YW hYW using fun n a => HeckeLiftAtPlace.exists_invariant_heckeOperator hF (hWc n) a false (ys n a) fun ha => (hxy' n a ha).2
  have hkey : ∀ n, Z.ρW n (F.𝒬t.tW F.I n (t n k)) = ∑ a ∈ range (Rank.r + 1), ∑ b ∈ range (Rank.r + 1),
      if a + b = k then ((ℓ n : ℕ) : F.𝒬₂.WeylInvariantLevelRing F.I n) ^ (a * (Rank.r - b)) * XW n a * YW n b else 0 := fun n => by
    apply Subtype.val_injective
    change InvariantRing.val _ _ _ = InvariantRing.val _ _ _
    rw [hZo.rhoW n, (hi n).2]
    change Z.ρ n (F.𝒬t.op F.I n (i n)) = _
    rw [hρ n, (hi n).1, map_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    have ha' : a ≤ Rank.r := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
    have hb' : b ≤ Rank.r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hb)
    split_ifs
    · rw [map_mul, map_mul, map_pow, map_natCast, (hXW n a ha').1, (hYW n b hb').1,
        HeckeLiftAtPlace.absNorm_eq (hL n).2.1 (hL n).2.2.2.1]
    · rw [map_zero]
  have htv : heckeSequenceValue Z t k = ∑ a ∈ range (Rank.r + 1), ∑ b ∈ range (Rank.r + 1), if a + b = k then
      limitCharacterInvFrobenius 𝒢 φ ^ (a * (Rank.r - b)) * Z.ζ (fun n => MvPolynomial.C (XW n a)) * Z.ζ (fun n => MvPolynomial.C (YW n b))
      else 0 := by
    have e : (cR (IxG F.Lc.V Rank.r) fun n => Z.ρW n (F.𝒬t.tW F.I n (t n k))) = ∑ a ∈ range (Rank.r + 1),
        ∑ b ∈ range (Rank.r + 1), if a + b = k then
          (fun n => ((ℓ n : ℕ) : MvPolynomial (IxG F.Lc.V Rank.r) (F.𝒬₂.WeylInvariantLevelRing F.I n))) ^ (a * (Rank.r - b)) *
            (fun n => MvPolynomial.C (XW n a)) * (fun n => MvPolynomial.C (YW n b)) else 0 := funext fun n => by
      simp only [cR, hkey n, map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      split_ifs
      · simp only [map_mul, map_pow, map_natCast, Pi.mul_apply, Pi.pow_apply]
      · rw [map_zero, Pi.zero_apply]
    unfold heckeSequenceValue
    rw [e, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs
    · rw [map_mul, map_mul, map_pow, hlam]
    · rw [map_zero]
  have hU' := hU l E L q U F Z hF hZo hB 𝒢 h𝒢
  have hX : ∀ a ≤ Rank.r, limitCharacterInvFrobenius 𝒢 φ ^ (a * (a - 1) / 2) * Z.ζ (fun n => MvPolynomial.C (XW n a)) =
      (eig (𝒢.ρ fun n => (φ n)⁻¹).val).esymm a := by
    intro a ha
    choose j hj using fun n => ((hXW n a) ha).2
    have hk' := h𝒢.hk w φ a true j fun n => ⟨hW n, (hL n).2.2.2.2.1, (hj n).1⟩
    simp only [↓reduceIte, Multiset.map_id'] at hk'
    rcases Nat.eq_zero_or_pos a with rfl | ha1
    · have h1 : Z.ζ (fun n => F.tG n (MvPolynomial.X (j n))) = 1 := by simpa [Multiset.esymm] using hk'
      have h2 := HeckeLiftAtPlace.zeta_or hU' (fun n => MvPolynomial.C (XW n 0)) (fun n => F.tG n (MvPolynomial.X (j n)))
        (fun n => by
          rcases (hj n).2 with h | ⟨-, h⟩
          · left; rw [h]; rfl
          · right; rw [h, map_one]) h1
      simp [h2, Multiset.esymm]
    · have e : (fun n => MvPolynomial.C (XW n a)) = fun n => F.tG n (MvPolynomial.X (j n)) := funext fun n => by
        rcases (hj n).2 with h | ⟨h0, -⟩
        · rw [h]; rfl
        · omega
      rw [e]
      exact hk'
  have e2 : ∀ n, (𝒢.cx * φ n * 𝒢.cx⁻¹)⁻¹ = 𝒢.cx * (φ n)⁻¹ * 𝒢.cx⁻¹ := fun n => by group
  have hχ' : (𝒢.χU (fun n => 𝒢.cx * (φ n)⁻¹ * 𝒢.cx⁻¹) : Ql l) = limitCharacterInvFrobenius 𝒢 φ := by simpa only [e2] using hχ
  have hY : ∀ b ≤ Rank.r, limitCharacterInvFrobenius 𝒢 φ ^ (b * (b - 1) / 2) * Z.ζ (fun n => MvPolynomial.C (YW n b)) =
      ((eig (𝒢.ρ fun n => 𝒢.cx * (φ n)⁻¹ * 𝒢.cx⁻¹).val).map fun y => limitCharacterInvFrobenius 𝒢 φ ^ (Rank.r - 1) / y).esymm b := by
    intro b hb
    choose j hj using fun n => ((hYW n b) hb).2
    have hk' := h𝒢.hk (fun n => cP (w n)) (fun n => 𝒢.cx * φ n * 𝒢.cx⁻¹) b false j fun n => ⟨hWc n, hc n, (hj n).1⟩
    simp only [e2, Bool.false_eq_true, ↓reduceIte, hχ'] at hk'
    rcases Nat.eq_zero_or_pos b with rfl | hb1
    · have h1 : Z.ζ (fun n => F.tG n (MvPolynomial.X (j n))) = 1 := by simpa [Multiset.esymm] using hk'
      have h2 := HeckeLiftAtPlace.zeta_or hU' (fun n => MvPolynomial.C (YW n 0)) (fun n => F.tG n (MvPolynomial.X (j n)))
        (fun n => by
          rcases (hj n).2 with h | ⟨-, h⟩
          · left; rw [h]; rfl
          · right; rw [h, map_one]) h1
      simp [h2, Multiset.esymm]
    · have e : (fun n => MvPolynomial.C (YW n b)) = fun n => F.tG n (MvPolynomial.X (j n)) := funext fun n => by
        rcases (hj n).2 with h | ⟨h0, -⟩
        · rw [h]; rfl
        · omega
      rw [e]
      exact hk'
  rw [htv]
  exact SatakeEsymmCombination.comb Rank.r (limitCharacterInvFrobenius 𝒢 φ) _ _ (LocalEigenvalueNonvanishing.eig_card _) (by rw [Multiset.card_map, LocalEigenvalueNonvanishing.eig_card]) _ _ hX hY k
end Classicality
end
end
