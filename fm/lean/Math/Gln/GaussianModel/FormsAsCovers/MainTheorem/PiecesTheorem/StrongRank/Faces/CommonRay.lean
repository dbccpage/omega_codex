import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Faces.PowerCellTest
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.GeometricRank.RayChoiceProperties

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Main.Choices
open Filter
open GaussianFoundations (Site)
variable {G : Given} (C : Choices G) [C.HasGrids] (s : ℝ) (a : Fin 2 → signs)

set_option maxHeartbeats 3200000 in
theorem eventually_termValueCondition : ∀ᶠ H : (Summit.convex C.Top).Convex in Fibres.polars C.Top, (∃ δ > (0 : ℝ), δ • Grand.Limit.majorant ≤ H.1) → ∀ {A : C.base.counted.Atlas}
    {f : A.model.Lower C.top (C.base.pull · ∘ C.place 0)} {Y : C.top.Over} {i} {home : Prime.Yoneda.ClosureSquareData i} {Φ : Prime.Term.Floor (Y := Y.flat) H f home C.surface.F} {p : Prime.Weight C.Λ}
    {rows shared : Set Site} {count : (rows ∪ shared).Countable} {apart : Disjoint rows shared} {inf : rows.Infinite} {M : Y.flat.Mod H} {Z : Products.GradedSubmodules M} {ω} {c h : Deg H} {r N : ℕ}
    {V : Prime.Term.Piece (Φ.sites p.zone count apart inf) Z ω c h r} {j} {Λ : Prime.Term.RegularPieceModule V j} {aim : Λ.AdaptedRay N} {g o l}, Fibres.Finer.IsAimed C s a 1 Φ p aim g o l →
    Generic.reach C.dim ≤ N → (∀ x, j x ∈ (home.ground p.zone count apart).consts) → letI x := Real.exp Φ.guest.s * Real.log 2; letI y := Real.exp Φ.guest.t * Real.log 2
    ∃ u v : Deg H, (u.1 = x • C.fast ∘ C.place 0 ∧ v.1 = y • C.slow ∘ C.place 0) ∧ (Fibres.Finer.FibreRefinement.IsLeg C.top u.1 ∧ Fibres.Finer.FibreRefinement.IsLeg C.top v.1) ∧
      Fibres.Finer.FibreRefinement.AreLegs u v Φ.baseComparison₃ ∧ ∀ cell : (home.ground p.zone count apart).Cell tripleUltrafilter, cell.IsPower →
        aim.TermValueCondition (fun k t => Fibres.Finer.IsGroundTest C s a aim.Θ.z t k) (C.powerCellTest s a H p (fun m => (home.hosts.banded p.zone).length (cell.slow m)) x y) cell u v := by
  refine (Fibres.Finer.eventually_lent C s a).mono ?_
  intro H lent big A f Y i home Φ p rows shared count apart inf M Z ω c h r N V j Λ aim g o l aimed long consts
  obtain ⟨u, v, _, _, ⟨-, -, steps⟩, tie, -, ⟨rfl, rfl⟩, clears, ray, -, owns⟩ := aimed.tied
  obtain ⟨_, slant, -⟩ := ray.slant
  exact ⟨u, v, steps, ⟨slant.legs _ (.head _), slant.legs _ (.tail _ (.head _))⟩, tie, fun cell power => ⟨_, fun k t o g l τ ground am strict vol pos norm eq =>
    lent big aim aimed.unit aimed.supportCondition clears ray (owns _ le_rfl a k) aim.suit consts ground am strict vol pos long norm cell power eq⟩⟩

end FormsAsCovers.Summit.Main.Choices
