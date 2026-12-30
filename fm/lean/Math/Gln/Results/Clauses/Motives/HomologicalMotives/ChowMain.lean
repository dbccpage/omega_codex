import Gln.Results.Clauses.Motives.CorrespondenceRing.ChowMain
import Gln.Results.Clauses.Motives.HomologicalMotives.ChowGysinMap
import Gln.Results.Clauses.Motives.ChowCorrespondences.GradedComposition
import Gln.Results.Clauses.Motives.ChowCorrespondences.GradedGaloisOrbit
import Gln.Results.Clauses.Motives.ChowCorrespondences.GradedCompositionOverBase
import Gln.Results.Clauses.Motives.Chow.HomologicalMotives

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

namespace MainClauses.ArithmeticGeometry.Chow

open Leaves

theorem Leaves.push : St_push := st_push st_cup duality

theorem Leaves.twist : St_twist := st_twist st_cup st_maps space natural

theorem laws : Laws := by
  refine ⟨fun ℓ _ X => ⟨fun _ _ _ _ _ _ => (st_cup ℓ).assoc, fun _ _ _ => (st_cup ℓ).comm, fun _ f => ⟨(st_cup ℓ).pull_one f, fun _ _ _ => (st_cup ℓ).pull_cup f⟩⟩,
    fun k X Y Z ι e _ _ dim => isPure_of_dimension k e Z _ ?_ dim⟩
  obtain ⟨n, m, _, hm⟩ := Model.product st_maps (y := X.f) (z := Y.f) X.variety.2 Y.variety.2
  exact ⟨n, ι ≫ m, inferInstance, by rw [Category.assoc, hm, Limits.pullback.condition]⟩

theorem pushforward : Pushforward := fun ℓ prime =>
  ⟨fun _ _ => (st_cup ℓ).one_cup, hyper _ ℓ (Nat.cast_ne_zero.2 prime.out.ne_zero), fun h => ⟨(Leaves.twist ℓ h).1, Leaves.push ℓ h⟩⟩

theorem roofs : Roofs := roofs_of st_sheets (st_composeM st_cup st_sheets hyper prime natural duality split Leaves.product Leaves.cap Leaves.push)
  (st_descentM st_cup st_sheets prime duality Leaves.push Leaves.twist (st_orbitM st_maps st_sheets st_dimension))

theorem motiveResult : MotiveResult :=
  ⟨ringResult, laws, pushforward, roofs, homologicalMotiveRealisations_of st_cup Leaves.push roofs, automorphy_of result hyper Leaves.push⟩

end MainClauses.ArithmeticGeometry.Chow
