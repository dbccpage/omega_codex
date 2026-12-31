import Gln.Reciprocity.FontaineMazur.Automorphy.CMFields.Hypotheses
import Gln.Reciprocity.FontaineMazur.Automorphy.FunctionalEquations.Local

open NumberField Filter

namespace FontaineMazurTheory.Automorphy

variable [Transfers]

private theorem tempered_of_sat {F : CharactersWithLocalConditions.Fld} [NumberField F] (hF : IsTotallyReal F ∨ IsCMField F) {π : AutomorphicRepresentationsGL.UC F}
    (h : ∀ᶠ v in cofinite, (π.1.2.loc v).Sph ∧ ∀ z ∈ AutomorphicTensorProduct.sat (π.1.2.loc v), ‖z‖ = 1) : TotallyRealAndCMFunctoriality.Tempered π :=
  Transfers.tempered F hF π <| h.mono fun v k => by
    simp only [CMBaseChange.Tp, AutomorphicTensorProduct.SphI, AutomorphicTensorProduct.satI, Multiset.singleton_bind, Multiset.mem_singleton, forall_eq]
    exact k

theorem tempered_of_hasSatake {F : CharactersWithLocalConditions.Fld} [NumberField F] (hF : IsTotallyReal F ∨ IsCMField F) {π : AutomorphicRepresentationsGL.UC F} {Z : RamanujanSelberg.Pl F → Multiset ℂ}
    (sat : ∀ᶠ v in cofinite, Completion.Equations.HasSatake v π.1.2 (Z v)) (unit : ∀ᶠ v in cofinite, ∀ z ∈ Z v, ‖z‖ = 1) : TotallyRealAndCMFunctoriality.Tempered π :=
  tempered_of_sat hF <| (sat.and unit).mono fun v ⟨⟨α, hecke, eq⟩, unit⟩ =>
    ⟨hecke.1, by rwa [show AutomorphicTensorProduct.sat (π.1.2.loc v) = Z v from ((RamanujanSelberg.satakeLocalComponentProperties_holds F _ π.1.2 v).2.2.2 α hecke).trans eq]⟩

theorem tempered_of_temperedAE {F : Type} [Field F] [NumberField F] (hF : IsTotallyReal F ∨ IsCMField F) {f : RamanujanSelberg.Form F} (h : f.IsTemperedAtAlmostAllPlaces) :
    f.Tempered := by
  obtain ⟨K, _, e, place, hK, -, -, all⟩ := Transfers.model F hF
  obtain ⟨π, model⟩ := all f
  refine model.tmp (tempered_of_sat hK ((place.symm.injective.tendsto_cofinite.eventually h).mono fun v ⟨a, sat, unit⟩ => ?_))
  obtain ⟨v, rfl⟩ := place.surjective v
  obtain ⟨spherical, rfl⟩ := model.sat v a (by simpa using sat)
  exact ⟨spherical, unit⟩

end FontaineMazurTheory.Automorphy
