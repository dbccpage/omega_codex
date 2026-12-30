import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.ComplexMultiplication.HomomorphismDescent
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.NeronModel

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.ComplexMultiplication
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonObj NeronModelInfra GoodReductionJacobian
open ShtukaTheory.Abelian (Qbar)
open MainClauses.AbelianCuspForms (AbelianScheme IsBaseChange law homAsPoint)
open VersalFamily (Fibre Univ sp toAbelianScheme)

namespace Reduce
open NumberField IsDedekindDomain

theorem isDiscreteValuationRing {K : Type} [Field K] [NumberField K] (A : ValuationSubring K) (hA : A ≠ ⊤) : IsDiscreteValuationRing A := by
  have h₁ : ∀ x : 𝓞 K, algebraMap (𝓞 K) K x ∈ A := fun x => by
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (R := A) (K := K) (RingOfIntegers.isIntegral_coe x).tower_top
    rw [← hy]
    exact y.2
  let c : 𝓞 K →+* A := (algebraMap (𝓞 K) K).codRestrict A h₁
  have h₂ : ∀ s : 𝓞 K, s ∉ (IsLocalRing.maximalIdeal A).comap c → (algebraMap (𝓞 K) K s)⁻¹ ∈ A := fun s hs => by
    obtain ⟨b, hb⟩ := (IsLocalRing.notMem_maximalIdeal.1 hs).exists_right_inv
    rw [inv_eq_of_mul_eq_one_right (show algebraMap (𝓞 K) K s * b = 1 from congrArg Subtype.val hb)]
    exact b.2
  have h₃ : (IsLocalRing.maximalIdeal A).comap c ≠ ⊥ := fun h => hA <| top_unique fun x _ => by
    obtain ⟨a, s, hs, rfl⟩ := IsFractionRing.div_surjective (𝓞 K) x
    rw [div_eq_mul_inv]
    exact mul_mem (h₁ a) (h₂ s (h ▸ nonZeroDivisors.ne_zero hs))
  let v : HeightOneSpectrum (𝓞 K) := ⟨_, inferInstance, h₃⟩
  have h₄ : HeightOneSpectrum.valuationSubringAtPrime K v = A := ValuationSubring.eq_of_le_of_ne_top _ (by
    rintro x ⟨a, s, hs, rfl⟩
    exact mul_mem (h₁ a) (h₂ s hs)) hA
  rw [← h₄, HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring]
  exact Valuation.valuationSubring_isDiscreteValuationRing _

theorem extension_transport {R S : Type} [CommRing R] [CommRing S] {f : R →+* S} {X X' : Over (Spec (.of R))} [GrpObj X] [GrpObj X']
    {Y Y' Z Z' : Over (Spec (.of S))} [GrpObj Y] [GrpObj Y'] [GrpObj Z] [GrpObj Z'] {p : Y.left ⟶ X.left} {p' : Y'.left ⟶ X'.left}
    {q : Z.left ⟶ X.left} {q' : Z'.left ⟶ X'.left} (hp : IsBaseChange f X Y p) (hp' : IsBaseChange f X' Y' p') (hq : IsBaseChange f X Z q)
    (hq' : IsBaseChange f X' Z' q') (H : ∀ ψ : Y ⟶ Y', IsMonHom ψ → ∃ Φ : X ⟶ X', IsMonHom Φ ∧ ψ.left ≫ p' = p ≫ Φ.left) (φ : Z ⟶ Z')
    (hφ : IsMonHom φ) : ∃ Φ : X ⟶ X', IsMonHom Φ ∧ φ.left ≫ q' = q ≫ Φ.left := by
  obtain ⟨a, ha⟩ := hq.exists_up Y p hp.isPullback.w
  obtain ⟨b, hb⟩ := hp.exists_up Z q hq.isPullback.w
  obtain ⟨c, hc⟩ := hp'.exists_up Z' q' hq'.isPullback.w
  have := hp.isMonHom hq (𝟙 X) a (ha.trans (Category.comp_id _).symm)
  have := hq'.isMonHom hp' (𝟙 X') c (hc.trans (Category.comp_id _).symm)
  have hba : b.left ≫ a.left = 𝟙 _ :=
    hq.isPullback.hom_ext (by rw [Category.assoc, ha, hb, Category.id_comp]) (by rw [Category.assoc, Over.w, Over.w, Category.id_comp])
  obtain ⟨Φ, hΦ, e⟩ := H (a ≫ φ ≫ c) inferInstance
  refine ⟨Φ, hΦ, ?_⟩
  have e' : (a.left ≫ φ.left ≫ c.left) ≫ p' = p ≫ Φ.left := e
  rw [← hb, Category.assoc, ← e', Category.assoc, Category.assoc, hc, reassoc_of% hba]

open MainClauses.AbelianCuspForms in
theorem exists_extension {R K : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (𝒜 ℬ : AbelianScheme R) {Z Z' : Over (Spec (.of K))} [GrpObj Z] [GrpObj Z'] {q : Z.left ⟶ 𝒜.X.left} {q' : Z'.left ⟶ ℬ.X.left}
    (hq : IsBaseChange (algebraMap R K) 𝒜.X Z q) (hq' : IsBaseChange (algebraMap R K) ℬ.X Z' q') (φ : Z ⟶ Z') (hφ : IsMonHom φ) :
    ∃ Φ : 𝒜.X ⟶ ℬ.X, IsMonHom Φ ∧ φ.left ≫ q' = q ≫ Φ.left := by
  let _ := ((law 𝒜.X).baseChange (sp (algebraMap R K))).grpObjOverMk
  let _ := ((law ℬ.X).baseChange (sp (algebraMap R K))).grpObjOverMk
  refine extension_transport (PModel.isBaseChange_law (algebraMap R K) 𝒜.X) (PModel.isBaseChange_law (algebraMap R K) ℬ.X) hq hq'
    (fun ψ hψ => ?_) φ hφ
  have hψ' : Additive' (law _) (law _) (homAsPoint ψ) := ((law_spec K _).2.2 _ ψ).1 hψ
  have hl := law_grpObjOverMk ((law 𝒜.X).baseChange (sp (algebraMap R K)))
  have hl' := law_grpObjOverMk ((law ℬ.X).baseChange (sp (algebraMap R K)))
  have hψ'' : Additive' ((law 𝒜.X).baseChange (sp (algebraMap R K))) ((law ℬ.X).baseChange (sp (algebraMap R K))) (homAsPoint ψ) := by
    rw [← hl, ← hl']
    exact hψ'
  obtain ⟨Φ, ⟨h1, h2⟩, -⟩ := (bundle_of ℬ.X).existsUnique_extension_hom_of_genericFibre R K (law ℬ.X) (law 𝒜.X) (homAsPoint ψ) fun s x y => hψ'' s x y
  obtain ⟨Φ, rfl⟩ := toPt_surjective Φ
  exact ⟨Φ, ((law_spec R _).2.2 _ Φ).2 fun s x y => h2 s x y,
    (congrArg (fun z => z.1 ≫ pullback.fst ℬ.X.hom (specGenericFibreInclusion R K)) h1).symm.trans (genericFibreRestrict_coe_comp_fst _ _ (homAsPoint Φ))⟩

end Reduce

open Descend Reduce in
theorem lReduce (hM : LModel) (hD : LDescend) : LReduce := by
  intro g d U O φ φ' χ χ' e F F' Φ M M' hχ hχ' hΦ
  obtain ⟨K, ψ, ψ', N, N', Ψ, hK, hψ, hψ', mΨ, hl⟩ := hD g d U χ χ' e F F' Φ hΦ
  have h₀ : ∀ r, (φ r : Qbar) = algebraMap K Qbar (ψ r) := RingHom.congr_fun (hχ.symm.trans hψ)
  have h₀' : ∀ r, (φ' r : Qbar) = algebraMap K Qbar (ψ' r) := RingHom.congr_fun (hχ'.symm.trans hψ')
  obtain ⟨A, hA⟩ : ∃ A : ValuationSubring K, ∀ x, x ∈ A ↔ algebraMap K Qbar x ∈ O := ⟨O.comap (algebraMap K Qbar), fun _ => Iff.rfl⟩
  by_cases h : A = ⊤
  · let i : K →+* O := (algebraMap K Qbar).codRestrict O fun x => (hA x).1 (h ▸ ValuationSubring.mem_top x)
    obtain ⟨Ψ₁, m₁, l₁⟩ := (((hM _ K (toAbelianScheme U.𝒜) _ _).2 N N').2 Ψ mΨ).2.2 O i _ _ M M' (RingHom.ext fun r => Subtype.ext (h₀ r))
      (RingHom.ext fun r => Subtype.ext (h₀' r))
    have hi : e.comp (algebraMap K Qbar) = (e.comp O.subtype).comp i := RingHom.ext fun _ => rfl
    exact ⟨Ψ₁, m₁, l₁ ℂ _ _ _ F F' Φ (hi ▸ hl)⟩
  have : NumberField K := {}
  have := isDiscreteValuationRing A h
  let ω : U.R →+* A := ψ.codRestrict A fun r => (hA _).2 (h₀ r ▸ (φ r).2)
  let ω' : U.R →+* A := ψ'.codRestrict A fun r => (hA _).2 (h₀' r ▸ (φ' r).2)
  let i : A →+* O := ((algebraMap K Qbar).comp A.subtype).codRestrict O fun x => (hA x).1 x.2
  obtain ⟨L⟩ := (hM _ A (toAbelianScheme U.𝒜) ω ω).1
  obtain ⟨L'⟩ := (hM _ A (toAbelianScheme U.𝒜) ω' ω').1
  obtain ⟨p, hp, bp⟩ := exists_proj hM L (algebraMap A K) ⟨{ X := N.A.X }, N.pr, N.isBase⟩ (RingHom.ext fun _ => rfl)
  obtain ⟨p', hp', bp'⟩ := exists_proj hM L' (algebraMap A K) ⟨{ X := N'.A.X }, N'.pr, N'.isBase⟩ (RingHom.ext fun _ => rfl)
  obtain ⟨Ψ₀, m₀, e₀⟩ := exists_extension L.A L'.A (Z := N.A.X) (Z' := N'.A.X) bp bp' Ψ mΨ
  obtain ⟨Ψ₁, m₁, l₁⟩ := (((hM _ A (toAbelianScheme U.𝒜) _ _).2 L L').2 Ψ₀ m₀).2.2 O i _ _ M M' (RingHom.ext fun r => Subtype.ext (h₀ r))
    (RingHom.ext fun r => Subtype.ext (h₀' r))
  refine ⟨Ψ₁, m₁, l₁ ℂ _ _ _ F F' Φ ?_⟩
  have hi : (e.comp O.subtype).comp i = (e.comp (algebraMap K Qbar)).comp (algebraMap A K) := RingHom.ext fun _ => rfl
  obtain ⟨q, q', hq, hq', e₁⟩ := hl
  have a₁ : p ≫ L.pr = N.pr := hp.1
  have a₂ : p ≫ L.A.X.hom = N.A.X.hom ≫ sp (algebraMap A K) := hp.2
  have a₁' : p' ≫ L'.pr = N'.pr := hp'.1
  have a₂' : p' ≫ L'.A.X.hom = N'.A.X.hom ≫ sp (algebraMap A K) := hp'.2
  refine ⟨q ≫ p, q' ≫ p', ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · rw [Category.assoc, a₁, hq.1]
  · rw [Category.assoc, a₂, hi, sp_comp (algebraMap A K) (e.comp (algebraMap K Qbar)), ← Category.assoc, hq.2, Category.assoc]
  · rw [Category.assoc, a₁', hq'.1]
  · rw [Category.assoc, a₂', hi, sp_comp (algebraMap A K) (e.comp (algebraMap K Qbar)), ← Category.assoc, hq'.2, Category.assoc]
  · rw [← Category.assoc, e₁, Category.assoc, e₀, Category.assoc]

end AbelianMotives.ClassicalResults₂.ComplexMultiplication
