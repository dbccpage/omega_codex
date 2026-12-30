import Gln.GaussianModel.FormsAsCovers.MainTheorem.MainTheorem.CommonData
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Labels.PowerCellComparison
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Labels.ToleranceMonotone

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
noncomputable section
namespace FormsAsCovers.Summit.Main
open Filter Topology Choices GaussianFoundations.Laurent
open GaussianFoundations (Lin Site)
open Grand.Limit (IsConvex majorant)
open Fibres (polars)
open UltraPower (diag)
open Prime.Term (TestConstants Densities Stand Query groundConsts)

attribute [local instance] Prime.Settled.field

theorem fixes_of_flows {G : Given} {C : Choices G} {𝔸 : C.base.counted.Atlas} {B : Prime.Term.Footing C.toScene 𝔸 C.surface.F} {f : 𝔸.model.Lower C.top (C.base.pull · ∘ C.place 0)} {H}
    {Y : C.top.Over} {i times} {home : Prime.Yoneda.ClosureSquareData i} {Φ : Prime.Term.Floor (Y := Y.flat) H f home C.surface.F} (flows : B.Flows times Φ) : ∀ s, Prime.Yoneda.Fixes Φ.B s := by
  obtain ⟨_, _, _, _, _, _, _, rfl, -⟩ := flows; exact B.fixes

set_option maxHeartbeats 2400000 in
theorem Choices.tied {G : Given} (C : Choices G) [C.HasGrids] {𝔸 : C.base.counted.Atlas} (g : 𝔸.model.Hom C.total C.base.pull) (S : C.Shared 𝔸) (A : C.FilterPositions) (a) :
    ∀ᶠ δ in dials, ∀ m ≥ 0, ∀ h ∈ Set.Ioc (0 : ℚ≥0) 1, ∀ᶠ k in 𝓝[>] 0, ∀ q > C.dim, ∀ Q : Fin 2 → C.T.P → ℝ,
    (∃ U, Fibres.Polytope.Exceeds C.total (C.fast + ∑ j, ![C.slow] j) majorant U (Q 1)) → ∀ {𝓛} (_ : A.FarTestFamily a 𝓛), ∀ᶠ H in polars C.Top,
    ∀ {F : C.Frame Q H} {κ π size letters K ε cost η} {𝔅 : AssembledFrameData F g κ a π size letters (|A.y₁| + 1) K ε cost η} (P : 𝔅.Placing δ m), F.frame.IsFull →
      𝔅.𝒬.M.q = q ∧ π.k = k ∧ ((2 ^ π.Δ.i : ℕ) / π.q : ℚ≥0) = h → π.Reads K cost cost ε →
      ∀ (s : ℚ) u, 0 < Fibres.cutoffAt G.n C.bandData.ρ s u → C.Nearby (|A.y₁| + 1) s u (P.IsRelatedToLabels S s) := by
  refine eventually_dials.2 ((eventually_ge_atTop (Generic.reach C.dim)).mono fun K wide => ?_)
  filter_upwards [C.eventually_isRead a A K (by omega) (c := 18 * K ^ 2 + 1) (by positivity), eventually_ne_atTop 0] with N main N0
  have : NeZero N := ⟨N0⟩
  refine main.mono fun W main => main.mono fun E main m m0 h mem => (main m m0 h mem).mono fun k main q lt Q exceeds 𝓛 flights =>
    (main q lt).elim fun D main => (main.2 Q exceeds flights).mono fun H key => ?_
  have D0 := main.1
  clear * - key D0
  rintro F κ π size letters K₁ ε cost η 𝔅 P - ⟨mesh, rfl, step⟩ nums s u pos
  replace nums : π.Reads 𝔅.𝒬.M.C cost cost 𝔅.𝒬.M.ε := by rwa [𝔅.margins.1, 𝔅.margins.2]
  obtain ⟨τ, τ0, flat⟩ := exists_pos_mul_lt π.pos.2.2.1 (32 * π.k * (2 * π.Λ) * (3 + (D * π.bulk 𝔅.𝒬.M.C cost + 1)))
  refine (eventually_ge_atTop (D * π.bulk 𝔅.𝒬.M.C cost + 1)).mono fun B big =>
    ((Prime.Weight.eventually_flat C.Λ (C.bandData.suits.cutoff.cutoffAt (n := G.n) s).lipschitz.continuous pos τ0).and self_mem_nhdsWithin).mono fun r near =>
      near.1.imp fun U => And.imp_right fun narrow w sub => ?_
  intro rows shared count apart _ _ inf _ x below κ κ0 μ R D₀ b j carries
  have places := P.places x.toSpot
  obtain ⟨⟨k₀, k₁, _, row, offset, tiny, twist⟩, _, γ0, round⟩ := And.intro places.twist places.round
  refine (key F (x.job 𝔅.stand.late) μ (2 * π.rows) b tiny twist mesh (x.given.1.add _) step row offset places.room places.start γ0 round κ0 τ0 (ground g) w (pos.trans near.2)
    (fun z m => abs_le.2 (sub ⟨z, m, rfl⟩).2) (narrow w (sub.trans Set.inter_subset_left)) count apart inf letters 𝔅.θ 𝔅.γ D₀).mono fun n ties => ?_
  clear key
  rintro t fixed c0 ⟨rfl, rfl, rfl⟩ ⟨flows, fits, exact, degrees, _, aim, _, l, _, aimed, ours, -⟩ V whole
  obtain ⟨u, v, _, _, ⟨-, -, legs⟩, -, -, ⟨rfl, rfl⟩, -, ray, tied, -⟩ := aimed.tied
  have fine := 𝔅.stand.size_fine nums x
  have read := ties t.T aim (t.test c0) ⟨(𝔅.𝕊.Z t.n).base, rfl⟩ (fixes_of_flows flows) (fun k => congrFun degrees k ▸ fits.divides k) fits.clears legs exact ray tied ours fine.1 aimed.pos
    t.mass_mem.2 carries whole.1 whole.2
  exact t.ties_and_tops_mono_gap big (t.ties_of_first_eq_continuous fixed c0 j nums below D0 fine.2 ⟨τ0.le, flat.le⟩ read rfl fun _ => (F.holds ..).1)

end FormsAsCovers.Summit.Main
