import Gln.GaussianModel.FormsAsCovers.NearClass.Lift.TowerRegularity

namespace FormsAsCovers.Near.Lift

open GaussianFoundations.Laurent Tests Tests.Sec

variable {K P : Type} [OpField K] [Algebra ℚ K] {d : ℕ} (T : Tower K d P) (H : T.space.Convex)

theorem frame_nef : ∀ g ∈ (T.whole.cox H).nef, g ∈ (frame T H).nef := fun _ => id

theorem frame_unit (g) (p : 0 ≤ (T.whole.cox H).ord g) : IsUnit ((frame T H).val ((T.whole.cox H).eqn g)) :=
  ⟨1, (toFun_of (T := T) (g := g) (a := 1) (T.whole.one p)).symm⟩

end FormsAsCovers.Near.Lift
