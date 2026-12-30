import Gln.GaussianModel.FormsAsCovers.MainTheorem.MainTheorem.CommonData
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Terms.ReductionToSingleCases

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

variable {G : Given} {C : Choices G}

variable (C) in
theorem Choices.exists_cutoff {w : ℝ} (pos : 0 < w) : ∃ e > (0 : ℝ), ∃ c > 0, ∀ s u : ℝ, |u - s| ≤ e → |u - s| < w ∧ c ≤ Fibres.cutoffAt G.n C.bandData.ρ s u := by
  have bell := C.classes.cutoff
  have cont : Continuous (Fibres.cutoffAt G.n C.classes.ρ 0) := by have := bell.smooth.continuous; unfold Fibres.cutoffAt; fun_prop
  have high : 0 < Fibres.cutoffAt G.n C.classes.ρ 0 0 := by simpa [Fibres.cutoffAt] using bell.pos
  obtain ⟨e, e0, h⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 ((eventually_abs_sub_lt 0 pos).and ((cont.tendsto 0).eventually_const_le (half_lt_self high)))
  refine ⟨e, e0, _, half_pos high, fun s u le => (h (x := u - s) (by simpa using le)).imp (by simp) fun k => k.trans_eq ?_⟩
  rw [Choices.bandData, C.classes.class_params_eq.2.2.1]; simp [Fibres.cutoffAt]

theorem AssembledFrameData.Placing.serves [C.HasGrids] {Q H} {F : C.Frame Q H} {𝔸 : C.base.counted.Atlas} {g : 𝔸.model.Hom C.total C.base.pull} {κ a π size letters y K ε cost η δ m}
    {𝔅 : AssembledFrameData F g κ a π size letters y K ε cost η} (P : 𝔅.Placing δ m) (S : C.Shared 𝔸) (risen : C.IsTiedTower)
    (h : ∀ u ∈ Set.Icc (-y) y, ∃ s : ℚ, |u - s| < S.w ∧ C.Nearby y s u (P.IsRelatedToLabels S s) ∧ C.Nearby y s u (P.Lifts S s) ∧ ∀ c ≥ Fibres.cutoffAt G.n C.bandData.ρ s u, ∀ w : Prime.Weight C.Λ,
      𝔅.stand.Fixed w → (∃ j, (C.tower.towerLevels.C j).Carries w.ψ) → (∀ v, w.ψ v ≠ 0 → |(FormsAsCovers.Close.flow C.Λ).pos v - s| ≤ S.w) → P.Decides S s c w) : 𝔅.stand.Serves P.place := by
  refine 𝔅.stand.serves_of P.place risen.1 rfl fun u => ?_
  by_cases mem : u ∈ Set.Icc (-y) y; swap
  · refine ⟨_, isClosed_Icc.isOpen_compl.mem_nhds mem, fun w narrow _ _ => False.elim ?_⟩
    obtain ⟨v, ne⟩ : ∃ v, w.ψ v ≠ 0 := not_forall.1 fun k => by simpa [k] using w.total
    have k := narrow ⟨v, subset_tsupport _ ne, rfl⟩
    exact k.1 k.2
  obtain ⟨s, near, ties, lifts, decides⟩ := h u mem
  obtain ⟨B, ties, lifts⟩ := (Eventually.and ties lifts).exists
  obtain ⟨r, above, ⟨U, u₁, ties⟩, U', u₂, lifts⟩ := (eventually_mem_nhdsWithin.and (ties.and lifts)).exists
  refine ⟨U ∩ U' ∩ Metric.closedBall (s : ℝ) S.w, inter_mem (inter_mem u₁ u₂) (Metric.closedBall_mem_nhds_of_mem near), fun w narrow fixed carried => ?_⟩
  obtain ⟨rows, shared, count, apart, inf, many, _, _, Ours, some, decide⟩ := decides r (le_of_lt above) w fixed carried fun v ne => (narrow ⟨v, subset_tsupport _ ne, rfl⟩).1.2
  refine ⟨rows, shared, count, apart, Ours, 𝔅.stand.gap w B, fun c => ⟨fun _ => Stand.gap_nonneg .., Stand.tendsto_gap (𝒮 := 𝔅.stand) (j := id) C.tower.nested B (fun _ => le_rfl) c⟩,
    fun x level R j carried κ₁ p₁ κ₂ p₂ μ₁ μ₂ => (some x level R).elim fun D => .imp fun b some => ?_, decide⟩
  have ties := ties w (fun _ k => (narrow k).imp_left (·.1.1)) count apart inf many x level κ₁ p₁ μ₁ R D b j carried
  have lifts := lifts w (fun _ k => (narrow k).imp_left (·.1.2)) count apart inf many x level κ₂ p₂ μ₂ R D b j carried
  exact some.mp ((ties.and lifts).mono fun n k => .imp fun t h => ⟨⟨h.1.1, h.1.2.2⟩, h.2.1, fun fixed pos => ⟨h.2.2.2 pos, k.1 t fixed pos h.1 h.2.2.1, k.2 t fixed pos h.1 h.2.2.1⟩⟩)

end FormsAsCovers.Summit.Main
