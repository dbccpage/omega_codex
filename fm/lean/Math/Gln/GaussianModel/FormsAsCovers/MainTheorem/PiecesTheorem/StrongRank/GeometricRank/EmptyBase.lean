import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.GeometricRank.RayChoiceExistence
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.GeometricRank.PositiveUnits

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Strong
open Filter Transport Model Model.Over Yoneda

open Grand.Variety in
theorem monomial_one {P F : Type} [Grand.Limit.Divisors P] [GaussianFoundations.Laurent.OpField F] {d n} {X : Summit.Model P d} {Y : X.Over} [Consts Y.C F] [Serves Y.C F] {S : Exchange Y.C F} {H}
    (T : NearSectionPair H S) : T.IsMonomial (0 : X.E n) 1 := by
  refine ⟨isUnit_one, ?_, by simpa using! Y.wide.one (D := 0) le_rfl⟩
  rw [(QuaternionForms.exists_move_eq T.free (1 : Up F)).choose_spec.trans (smul_one _)]
  exact fun ρ pos => ⟨0, 1, by rw [mul_one]; exact ⟨.one, .one, fun _ _ _ => (one_smul ..).symm⟩, by simpa using pos.le⟩

open Grand.Variety in
theorem _root_.FormsAsCovers.Summit.Prime.Term.RegularPieceModule.isLean_bot {P F : Type} [Grand.Limit.Divisors P] [GaussianFoundations.Laurent.OpField F] {d} [NeZero d] {X : Summit.Model P d} {Y : X.Over} [Consts Y.C F]
    [Serves Y.C F] {S : Exchange Y.C F} {H} {T : NearSectionPair H S} {B : Ground} {A : B.Tame tripleUltrafilter} {N : Sites T A} {M : Y.Mod H} {Z : Products.GradedSubmodules M} {ω o h s} {V : Term.Piece N Z ω o h s} {j}
    (Λ : Term.RegularPieceModule V j) : (Sites.inner Λ.R).IsLean ⊥ := Λ.isLean fun _ _ m => ⟨1, (Submodule.mem_bot ℚ).1 m ▸ monomial_one _⟩

end FormsAsCovers.Summit.Prime.Strong
