import Gln.GaussianModel.RankTwo.SignComparison.Places.ValuesAtLegs
import Gln.GaussianModel.RankTwo.SignComparison.Places.NearlyTrivialFrobenius

namespace RankTwoForms.Same.Algebraic
open GaussianFoundations GaussianFoundations.Integers Maass Planes Points Same.Places Filter Topology

variable {L Ω : Lin} [World L] [Sheaves L] [GaussianFoundations.Places L] [Large L] {Θ : Integers.Theta L} [Nonempty Θ.Over] (Q : Square Θ) [Q.Crossings] [Q.Taylor] [Q.Reciprocity]
  {τ : Scale} {W : AllFields τ L} [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {Y : Coordinate W} {R : S.Realises Y} [Q.HasMembers Y] (𝔈 : Algebraic R Θ)

theorem exists_opposes (same : ∀ p, Θ.primes.div p = W.primes.div p) {b : RayPrime → ℝ} {θ : AddChar LogLeg Circle} (phase : Continuous θ)
    (h : Arithmetic.Opposite Θ fun p => b p * θ p.leg.log) :
    ∀ᶠ F in typicalFar W, F.IsFine → ∀ f (good : F.IsGood R f), ∃ ρ : 𝔈.Reference good, ρ.Opposes Q b ∧ Same.Homogeneous Q (ρ.hom 0) := by
  have eq : most W.primes = most Θ.primes := by unfold most window placesOver; simp only [same]
  filter_upwards [typical_hasUnit Q same] with F ⟨_, u⟩ fine f good
  refine (exists_reference 𝔈 u (fine.mono_right eq.le) good).imp fun ρ ⟨half, alike⟩ => ⟨?_, half⟩
  have returns {T U V} (c : IsClosed U) (l : U ⊆ V) (k : Set.MapsTo (frob 𝔈.toClosure) T U) : ρ.CancelsFrobeniusAt Q T V := by
    filter_upwards [typical_hasUnit Q same]
    rintro _ ⟨_, u⟩ fine P B rfl m
    exact (exists_cancels 𝔈.toClosure (fine.mono_right eq.le)).imp fun g t => ⟨l (c.mem_of_tendsto t.out (m.mono fun _ m => k m)), alike P B _ g u t⟩
  refine ⟨returns isClosed_univ le_rfl (Set.mapsTo_univ ..), fun V v ε e => ?_⟩
  obtain ⟨U, n, c, l⟩ := exists_mem_nhds_isClosed_subset v
  exact ⟨_, frequent_opposite _ phase h U n ε e, fun _ => And.right, returns c l fun _ => And.left⟩

end RankTwoForms.Same.Algebraic
