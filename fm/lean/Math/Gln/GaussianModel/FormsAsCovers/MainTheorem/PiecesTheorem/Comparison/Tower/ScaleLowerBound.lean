import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.FinerBases.Towers
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.FinerCovers.Depth

set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Main
open GaussianFoundations.Laurent FormsAsCovers.Summit.Prime FormsAsCovers.Summit.Prime.Yoneda

variable {G : Given} {X : Scene G} {S : Finset (GaussianFoundations.Ideles.Place (Grand.Fld G.n))} {tower : Tower X S} (p : Weight X.Λ) {C : LieCover X.Λ}

theorem _root_.FormsAsCovers.Summit.Prime.Weight.level_above {Ψ} (level : p.ψ = Ψ ∘ C.q) {D : LieCover X.Λ} (l : C ≤ D) : ∃ Ψ, p.ψ = Ψ ∘ D.q :=
  (Function.factorsThrough_iff _).1 fun x y e => level ▸ congrArg Ψ (by rw [← mul_inv_eq_one, ← map_inv, ← map_mul] at e ⊢; exact l _ e)

theorem Tower.Obeys.eventually_storey {Q} (h : tower.Obeys Q) (u : Upper X) (i) : ∀ᶠ j in Filter.atTop, tower.towerLevels.C i ≤ u.D j :=
  u.exhausts.eventually ((h.exhausts.le i).trans u.hom.surface.le)

theorem Tower.Obeys.exists_least (h : tower.Obeys (IsTied X.L G.n)) {i Ψ} (level : p.ψ = Ψ ∘ (tower.towerLevels.C i).q) {P P' : Type} {d d'} [FormsAsCovers.Graph.Meets d P] [Grand.Limit.Divisors P']
    {𝕏 : Model P' d'} {Y : 𝕏.Over} {F : Powers.CoverField X.L} {W : Counted P} {H : Marked F W} {A : W.Atlas} {pull} {f : A.model.Lower 𝕏 pull}
    (M : ClosureSquareData ((UltraPower.diag Grand.Variety.late).comp ((UltraPower.diag Grand.Variety.late).comp (baseConstsEmbedding Y.flat H f)))) :
    ∃ s > 0, ∀ u : Upper X, ∃ c ∈ Set.Icc s 6, ∀ j, M.hosts.BandEquationsMatch p.zone u.B (u.D j).labels (u.s j) c := by
  obtain ⟨le, s, ⟨_, _, _, -, ties⟩, near, -⟩ := h.storey i
  obtain ⟨c, k⟩ := ties M.R
  refine ⟨c, (k M.hosts).1, fun u => ?_⟩
  obtain ⟨⟨t, all⟩, j, l⟩ := And.intro (u.ties M.R) (h.eventually_storey u i).exists
  obtain ⟨pos, all⟩ := all M.hosts
  exact ⟨t, ⟨Total.scale_le u.T u.full p level (p.level_above level l).choose_spec u.hom (le.trans u.hom.surface.le) le_rfl M u.fixes (k M.hosts).1 pos ((k M.hosts).2 p.zone)
    (all p.zone j) near, (all p.zone j).le⟩, all p.zone⟩

end FormsAsCovers.Summit.Main
