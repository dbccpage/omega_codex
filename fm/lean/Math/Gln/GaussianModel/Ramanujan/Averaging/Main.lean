import Gln.GaussianModel.Ramanujan.Averaging.LiftClasses
import Gln.GaussianModel.Ramanujan.Averaging.GenericFibre
import Gln.GaussianModel.Ramanujan.Laminations.Product.Main
import Gln.GaussianModel.Ramanujan.HardFields.Main

namespace RamanujanBound.Variety.Covering

variable {k : Type} [Field k] [IsAlgClosed k] [Countable k] (p : ℕ) [Fact p.Prime] [CharP k p] {X : Variety k} {Γ : Type} [Group Γ]
  (C : X.Covering Γ) {Ω : Type} [MeasurableSpace Ω] (𝒞 : Colours Ω) [MulAction Γ Ω] [𝒞.Invariant Γ]

include p in
theorem averages [L : C.IsLamination 𝒞] : C.Averages (𝒞.rep Γ) {f | ∀ g, 𝒞.mean (f * g) = 0} := by
  intro P _ _ π sm f _ B dom reg z hz lci ζ zero
  have := L.projective
  have := L.integral
  have := dom.good L.weakLef
  obtain ⟨-, -, lef, _, _, out⟩ := IsLamination.of_hom (𝒞 := 𝒞) f dom.surjective
  obtain ⟨𝔽, _⟩ := exists_isHard p
  obtain ⟨𝔽', ⟨j⟩, out⟩ := out 𝔽
  obtain ⟨Λ⟩ := out 𝔽' le_rfl
  have := IsHard.map j.toEmb
  obtain ⟨F, -⟩ := exists_frames p sm.out.regular (Projective.exists_polarises (X := P)).choose_spec
  obtain ⟨R⟩ := Average.nonempty_roots B
  obtain ⟨_, _, std, near⟩ := Average.exists_nearFibre Λ R F lef reg hz lci
  exact Average.remove Λ lef F hz std R.e near zero

end RamanujanBound.Variety.Covering
