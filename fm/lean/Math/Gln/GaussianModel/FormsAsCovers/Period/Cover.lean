import Gln.GaussianModel.FormsAsCovers.Period.PeriodFunction
import Gln.GaussianModel.FormsAsCovers.Period.Places.Main
import Gln.GaussianModel.FormsAsCovers.Correspondence.Hermite.Main

namespace FormsAsCovers.Period

open GaussianFoundations GaussianFoundations.Integers FormsAsCovers.Close LanglandsGroupTheory Filter Topology Hermite
open GaussianFoundations.Ideles (Place pnorm DegOne)

variable {F : Type} [Field F] [NumberField F] {L D : Lin} [World L] [World D] [Sheaves D] [Places D] {Θ : Integers.Theta L} {Z : Flow}
  {N : Cover Θ Z} {Λ : Labels N F} {div : Place F → L.Div} {Fr : DegOne F → flow Λ}

structure IsSolution (R : Recurrence F) (Fr : DegOne F → flow Λ) (S : Finset (Place F)) (f : flow Λ → ℝ) : Prop where
  holds : R.Holds Fr f
  unramified : ∀ 𝔭 ∉ S, Hermite.Unramified 𝔭 (kernel f)

variable [Sheaves L] [Places L] [Integers.Large L]

theorem exists_solution (h : Fast.IsOrdinary Λ div) (frob : AreFrobenius Λ Fr) (C : Realisation N D) : ∀ᶠ S : Finset (Place F) in atTop,
    ∀ ⦃Y : Flow⦄ (q : (flow Λ).Hom Y) (R : Recurrence F) ⦃A 𝒯 r t⦄, Y.Lie → ((Fast.boxes Λ C div).map q).IsLocal S A 𝒯 r t →
      (∀ᶠ v : DegOne F in cofinite, ((Fast.boxes Λ C div).map q).SatisfiesHeckeRecurrence A 𝒯 r t v.1 (R.h v)) → ∃ f, HasDensity A 𝒯 r t f ∧ IsSolution R Fr S (f ∘ q) := by
  filter_upwards [eventually_ge_atTop (eventually_cofinite.1 (h.eventually_unramified C)).toFinset] with S le Y q R A 𝒯 r t lie loc hecke
  obtain ⟨f, d, k⟩ := loc.exists_density R (frob.isChebotarev.map q) lie (h.eventually_isPeriod_map frob C q lie) hecke
  refine ⟨f, d, (Recurrence.holds_comp q (.of_forall fun _ => .refl _)).2 k, fun 𝔭 n => ?_⟩
  convert ((not_not.1 fun m => n (le (Set.Finite.mem_toFinset _ |>.2 m))) q).2 (kernel f) fun w z p a b => by
    simpa [mul_assoc] using loc.inertia d n (p _ (isConj_iff.2 ⟨a, rfl⟩)) (by simpa) (a * b)
  ext w
  simp [mem_kernel, q.surjective.forall]; rfl

end FormsAsCovers.Period
