import Gln.GaussianModel.RankTwo.SignComparison.Contradiction
import Gln.GaussianModel.RankTwo.SignComparison.FarClasses.Main
import Gln.GaussianModel.RankTwo.SignComparison.AlgebraicClasses.NonOrthogonality
import Gln.GaussianModel.RankTwo.SignComparison.Places.Main
import Gln.GaussianModel.RankTwo.SignComparison.Legs.Main
import Gln.GaussianModel.RankTwo.SignComparison.Cuts.NearClassProjection

namespace RankTwoForms.Same
open GaussianFoundations Maass Points Descent Filter
open scoped RealInnerProductSpace

theorem not_opposite (X : Stage) (hard : HardSubspace₂.HardSubspaces (Integers.constants X.L))
    (φ : Lattices.Form) {θ : AddChar LogLeg Circle} (phase : Continuous θ) : ¬Arithmetic.Opposite X.Θ fun p => φ.a p * θ p.leg.log := fun opposite => by
  have diagonals := X.S.hasDiagonals X.hasMass (Points.Main.hasColength X.R X.Q X.same X.moves)
  have := X.Q.hasMembers X.same X.Y
  obtain ⟨C, lip⟩ := φ.lipschitz
  have type : IsType φ.f := ⟨lip.continuous.measurable, ⟨C, lip.abs_le⟩, φ.mean⟩
  obtain ⟨d, depths, ⟨old⟩⟩ := X.far (classes diagonals) φ _ tendsto_natCast_atTop_atTop
  obtain ⟨𝔈⟩ : Nonempty (Algebraic X.R X.Θ) := (Arithmetic.Closures.nonempty X.Θ).map (.of (Q := X.Q) X.R)
  obtain ⟨F, ⟨fine, f, good, far⟩, both, places⟩ :=
    ((frequently_hasFar X diagonals φ).and_eventually ((X.both diagonals _ type).and (𝔈.exists_opposes X.Q X.same phase opposite))).exists
  obtain ⟨η, r, cuttingBlockFilter⟩ := both fine f good
  obtain ⟨ρ, opposes, half⟩ := places fine f good
  have visits {ν m} (h : 𝔈.HasFar X.Q φ.f φ.a ν m) := h.hasVisits (X.hasNear diagonals type) φ.mean_sq (Points.Main.hasQuadrics X.R X.Q X.same X.moves) X.same
  exact r.not_opposes φ.mean_sq ⟨_, 𝔈.conj_surjective X.Q, 𝔈.tendsto_conj X.Q, fun _ _ _ _ _ h k => h.prim_eq X.Q k⟩
    (X.meets hard diagonals type φ.mean_sq depths (X.hasSeries depths) old (fun ε p => (opposes.often _ univ_mem ε p).imp fun _ => .imp_right And.left) 𝔈)
    (fun v => cuttingBlockFilter _ _ v half) (visits (far 𝔈).1) (fun ν m k l => visits ((far 𝔈).2 ρ η r.near ν m k l)) opposes

end RankTwoForms.Same
