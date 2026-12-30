import Gln.GaussianModel.RankTwo.Points.Grid.RandomGrids
import Gln.GaussianModel.RankTwo.Points.Grid.Action.Main
import Gln.GaussianModel.RankTwo.Points.Grid.Cone.Diagonal
import Gln.GaussianModel.RankTwo.Points.Grid.Multiplication.Main

namespace RankTwoForms.Points.Far
open GaussianFoundations Maass Planes Filter Topology Grid

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} (F : Far W)

instance : HasModels F := ⟨fun {Λ Λ' M n} d p q => by
  obtain ⟨E⟩ := nonempty_frames F p d
  have this (ω : Draw F) : ∃ ω' : Draw F, ω'.Good n ∧ (ω.Good n → ω' = ω) := by
    by_cases h : ω.Good n
    exacts [⟨ω, h, fun _ => rfl⟩, (ae_good F n).exists.imp fun _ g => ⟨g, (h · |>.elim)⟩]
  choose s good same using this
  have P (ω) : E.Plot ((s ω).rows n · ·.1) ((s ω).cols n · ·.1) := Nonempty.some <| E.nonempty_plot q <| (good ω).eventually.mono fun i h =>
    univ_mem' (f := (τ.𝒰 : Filter τ)) fun _ a b e => h (by cases a <;> cases b <;> exact e)
  exact ⟨E, by positivity, fun ω => (P ω).cone E.both, fun ω => (P ω).hasDiagonal _ E.level_snd,
    fun ω => ⟨(s ω).rows n, (s ω).cols n, fun g => by simp [same ω g], P ω, rfl⟩⟩⟩

theorem grids_plane : ∀ᶠ C in F.grids.filter, ∀ ω r c, F.plane (C.pt ω r c) = limUnder F.𝒰 ω.1.1 := eventually_grid_all fun _ _ _ _ _ _ _ _ => plane_point ..

theorem grids_diagonal : ∀ᶠ C in F.grids.filter, ∀ ω, (C.cone ω).HasDiagonal := eventually_grid_all fun _ _ _ _ E => E.diagonal

theorem grids_multiplies : ∀ᶠ η in 𝓝[>] 0, ∀ᶠ C in F.grids.filter, ∀ ω c, (C.cone ω).Multiplies c η := by
  filter_upwards [Ioo_mem_nhdsGT one_pos] with η ⟨p, l⟩
  refine (F.grids.fine (η := η / 10) (by positivity)).mp (eventually_grid_all fun _ _ M n E h ω c => ?_)
  obtain ⟨y, x, -, P, e⟩ := E.plot ω
  exact P.multiplies E.hasSquare E.grid.countable _ (congrFun₂ e) ((le_div_iff₀' (by simp)).1 h.1) l c

end RankTwoForms.Points.Far
