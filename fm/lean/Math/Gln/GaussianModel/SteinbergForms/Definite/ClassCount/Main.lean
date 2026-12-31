import Gln.GaussianModel.SteinbergForms.Definite.ClassCount.RankBound

namespace SteinbergForms.Definite
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass RankTwoForms Filter MeasureTheory Minors
variable [Datum] {e : LeafGroup → ℝ} {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] [Legs.Claims O.W] {C : TrueCover O} [C.Large] {E : Lin} [Tensor E] [Complete E] [IsRich E]
  {𝔰 : Scope C E} {S : O.Stretch} {𝒱 : Ultrafilter ℕ} {𝓜 : Model 𝔰} {𝔊 : GroundField S 𝒱} {X : SteinbergForms.Variety 𝔊.K 𝔾 Lam.Point} (τ : Model.IsLimitOfLamination 𝓜 𝔊 X)

theorem flatRankLe (apt : IsApt C X) (fin : IsFinite e) (symm : ∀ u, e u⁻¹ = e u) (zero : ∫ u, e u = 0) (T : Legs.Tower C.N) :
    Cyc.FlatRankLe (Descent.atLegs 𝓜 T.legs) (e ∘ realFactor.extend τ.α) (n ^ 2 * Module.finrank ℝ (steinberg e)) := by
  obtain ⟨r, pos, c, acts, rel⟩ := Count.exists_relation fin symm zero
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  obtain ⟨_, _, _, _, _, k⟩ := Count.exists_obeysOver τ apt fin.1 rel T
  have := SteinbergForms.Variety.Smooth.of_scalars apt.scalars
  have := τ.like.smooth
  exact acts.flatRankLe k (integrable_twist τ fin.1)

end SteinbergForms.Definite
