import Gln.Results.AllFields.AbelianVarieties.Steps
import Gln.Results.AllFields.AbelianVarieties.FiniteOverProjectiveSpace
import Gln.Reciprocity.AllWeights.Schemes.Bertini.ProjectiveSpace
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.NeronModel
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.NeronOggShafarevich.AmpleLineBundle
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.NeronOggShafarevich.AmplenessSpecialisation
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.NeronOggShafarevich.GlobalGeneration
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.NeronOggShafarevich.FiniteMapOfSections

set_option autoImplicit false

open NumberField AlgebraicGeometry CategoryTheory Limits ReciprocityAllWeights.EtaleCohomologyOfVarieties IsDedekindDomain

namespace MainClauses.ArithmeticGeometry.AbelGeometry
open MainClauses.AbelianCuspForms (AbelianVariety AbelianScheme IsBaseChange ringAt)
open AbelianMotives.ClassicalResults₂.NeronOggShafarevich₂

namespace Projective

theorem of_geomAmple {R : Type} [CommRing R] [IsNoetherianRing R] (𝒜 : AbelianScheme R) (𝓝 : 𝒜.X.left.Modules) (i : 𝓝.IsInvertible) (a : GeomAmple 𝒜.X.hom 𝓝)
    {g : ℕ} (h : SmoothOfRelativeDimension g 𝒜.X.hom) : IsVariety g 𝒜.X.hom := by
  obtain ⟨N, ⟨𝔓⟩⟩ := generate R 𝒜 𝓝 i a
  have := AbelianMotives.ClassicalResults₂.NeronOggShafarevich₂.finite R _ _ 𝓝 N 𝔓 i a
  exact isVariety 𝔓.toProj 𝔓.toProj_π h

theorem variety {K : Type} [Field K] (A : AbelianVariety K) {g : ℕ} (h : SmoothOfRelativeDimension g A.X.hom) : IsVariety g A.X.hom := by
  obtain ⟨𝓛, i, a⟩ := ample K A
  have : Smooth A.X.hom := SmoothOfRelativeDimension.smooth g _
  exact of_geomAmple ⟨A.X⟩ 𝓛 i a h

theorem model {R K : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K] (A : AbelianVariety K)
    (𝒜 : AbelianScheme R) (p : A.X.left ⟶ 𝒜.X.left) (hp : IsBaseChange (algebraMap R K) 𝒜.X A.X p) {g : ℕ} (h : SmoothOfRelativeDimension g A.X.hom) :
    IsVariety g 𝒜.X.hom := by
  obtain ⟨𝓛, i, a⟩ := ample K A
  obtain ⟨𝓝, i', a', -⟩ := special R K A 𝒜 p 𝓛 hp i a
  obtain ⟨d, hd⟩ := (MainClauses.AbelianCuspForms.law 𝒜.X).exists_smoothOfRelativeDimension_of_smooth_of_isLocalRing
  obtain ⟨e, -, -, he⟩ := MainClauses.AbelianCuspForms.dimension K A
  have hd' : SmoothOfRelativeDimension d A.X.hom := (smoothOfRelativeDimension_isStableUnderBaseChange d).of_isPullback hp.isPullback hd
  rw [(he g h).trans (he d hd').symm]
  exact of_geomAmple 𝒜 𝓝 i' a' hd

theorem exists_hom {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (S : ValuationSubring F) (h : v.valuationSubringAtPrime F = S) :
    ∃ (ψ : S →+* Localization.AtPrime v.asIdeal) (φ : Localization.AtPrime v.asIdeal →ₐ[𝓞 F] F), φ.toRingHom.comp ψ = S.subtype := by
  subst h
  let e := IsLocalization.algEquiv v.asIdeal.primeCompl (Localization.AtPrime v.asIdeal) (v.valuationSubringAtPrime F)
  refine ⟨e.symm.toRingEquiv.toRingHom, (IsScalarTower.toAlgHom (𝓞 F) (v.valuationSubringAtPrime F) F).comp e.toAlgHom, RingHom.ext fun x => ?_⟩
  exact congrArg Subtype.val (e.apply_symm_apply x)

end Projective

theorem st_projective : St_projective := by
  intro F _ _ A g hg
  refine ⟨Projective.variety A hg, fun v ⟨𝒜, p, hp⟩ => ?_⟩
  have := MainClauses.AbelianCuspForms.PModel.isDiscreteValuationRing v
  have h := Projective.model (R := ringAt v) A 𝒜 p hp hg
  obtain ⟨ψ, φ, e⟩ := Projective.exists_hom v (ringAt v) (HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring v)
  have t := IsPullback.of_hasPullback 𝒜.X.hom (Spec.map (CommRingCat.ofHom ψ))
  have s := hp.isPullback
  rw [← e, CommRingCat.ofHom_comp, Spec.map_comp] at s
  exact ⟨_, _, h.baseChange t, φ, _, s.of_right' t⟩

end MainClauses.ArithmeticGeometry.AbelGeometry
