import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Tests.SingleDivisorNorm
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Rays.BandOfSlope

namespace FormsAsCovers.Summit.Main.Choices

variable {G : Given} (C : Choices G) [C.HasGrids] (s : ℝ)

theorem exists_isConvex_isUnder_comp_place (i) (x : ℂ) : ∃ (Φ : Generic.PullbackFormula (C.bandData.B s ∘ C.place 0)⁺ (C.pr <| C.place i ·) (Fibres.weightOf C.N (x • G.φ) (Fibres.cutoffAt G.n C.bandData.ρ s)) (-s)) (D : C.T.P → ℝ),
    Grand.Limit.IsConvex D ∧ Φ.IsUnder (D ∘ C.place i) := by
  obtain ⟨⟨f⟩, ⟨Φ⟩⟩ := And.intro (Summit.Near.Top.lifting C i).hom ((C.isConcaveBand_slopeBand_posPart s).nonempty_pullbackFormula (C.family.nonempty_charts G.two_le).some
    ((C.bandData.suits.cutoff.cutoffAt (n := G.n) s).isShort (Fibres.tame_smul C.bandData.suits.tame x)).isRapid)
  obtain ⟨D, under⟩ := Φ.exists_under
  have family := C.family_top i
  rw [← C.slopeBand_posPart_comp_place s i]
  exact ⟨_, D, under.1, under.pull (ρ := C.place i) (fun _ => f.isPull.convex) ⟨family.chains.2, family.chains.3⟩⟩

end FormsAsCovers.Summit.Main.Choices
