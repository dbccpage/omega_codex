import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Labels.Constants

noncomputable section

namespace FormsAsCovers.Summit.Prime

open QuaternionForms hiding len img
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Variety Filter Topology Powers Closed
open FormsAsCovers.Close (flow)

variable {𝕃 : Lin} [World 𝕃] [Arith 𝕃] {n₀ : ℕ} [HasField n₀] [NeZero n₀] [IsPrincipalIdealRing (NumberField.RingOfIntegers (Fld n₀))] [FormsAsCovers.Graph.IsGauss (Fld n₀)] {Z : GaussianFoundations.Flow}
  {𝓦 : Integers.Cover (thetaCode 𝕃) Z} {Λ : LanglandsGroupTheory.Labels 𝓦 (Fld n₀)}

variable (Λ) in
theorem Weight.eventually_flat {ψ : ℝ → ℝ} (cont : Continuous ψ) {u τ : ℝ} (pos : 0 < ψ u) (τ0 : 0 < τ) : ∀ᶠ r in 𝓝[>] ψ u, ∃ U ∈ 𝓝 u, ∀ w : Weight Λ,
    (flow Λ).pos '' tsupport w.ψ ⊆ U → ∃ ρ : C(w.zone.Space, ℝ), (∀ v, ψ (GaussianFoundations.Flow.pos _ (w.graph v)) = r * ρ v) ∧ ∀ v, |ρ v| ≤ 1 ∧ |ρ v - 1| ≤ τ := by
  filter_upwards [Ioo_mem_nhdsGT (lt_add_of_pos_right (ψ u) (lt_min pos (half_pos (mul_pos τ0 pos))))] with r ⟨e0, lt⟩
  obtain ⟨e, rfl⟩ : ∃ e, ψ u + e = r := add_left_surjective (ψ u) r
  rw [add_lt_add_iff_left, lt_min_iff] at lt; rw [lt_add_iff_pos_right] at e0
  have r0 := add_pos pos e0
  refine ⟨_, (cont.tendsto u).eventually (eventually_abs_sub_lt _ e0), fun w sub =>
    ⟨⟨_, (cont.comp ((show Continuous (flow Λ).pos by fun_prop).comp w.graph.2)).div_const (ψ u + e)⟩, fun v => (mul_div_cancel₀ _ r0.ne').symm, fun v => ?_⟩⟩
  have near := abs_lt.1 (show |ψ ((flow Λ).pos (w.graph v)) - ψ u| < e from sub ⟨_, w.graph_mem (isClosed_tsupport w.ψ) (fun _ h => subset_tsupport _ h) v, rfl⟩)
  change |ψ ((flow Λ).pos (w.graph v)) / _| ≤ 1 ∧ |ψ ((flow Λ).pos (w.graph v)) / _ - 1| ≤ τ
  simp only [div_sub_one r0.ne', abs_div, abs_of_pos r0, div_le_iff₀ r0, abs_le]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith only [near, lt, e0, mul_pos τ0 e0]

namespace Term.Stand

attribute [local instance] Settled.field

variable {P ι : Type} [Limit.Divisors P] {d : ℕ} [NeZero d] {X : Model P d} {H : (convex P).Convex} {F : Products.Lat.Frame ι X H} {E : Products.Lat.Stage F}
  {P₀ : Type} [FormsAsCovers.Graph.Meets 1 P₀] {W : Counted P₀} {𝔸 : W.Atlas} {pull : (P₀ → ℝ) → P → ℝ} {towerLevels : ℕ → LieCover Λ} {i₀ : Op (Far.Const 𝕃) →ₒ X.k} {κ₀} {S : Settled i₀ κ₀ E}
  {𝒮 : Stand 𝔸 pull towerLevels S} {place : ∀ x : 𝒮.𝒬.Spot, x.Place 𝒮.π} {w : Weight Λ} {rows shared : Set Site} {count : (rows ∪ shared).Countable} {apart : Disjoint rows shared}

variable (𝒮) in
theorem size_fine {A} (nums : 𝒮.π.Reads 𝒮.𝒬.M.C A 𝒮.C 𝒮.𝒬.M.ε) (x : Query.Task place) : letI e := (𝒮.size + 2 : ℝ)⁻¹; e ∈ Set.Ioc 0 1 ∧ 128 * quotientValueConstCost d * e ≤ 𝒮.π.α := by
  obtain ⟨a0, low, high⟩ := (place x.toSpot).unit
  have m0 := x.pos; have Λ0 := 𝒮.π.pos.2.1; have c0 : 0 ≤ quotientValueConstCost d := by have := roundingConstCost_nonneg (d := d); unfold quotientValueConstCost; positivity
  have mid := low.trans ((div_le_div₀ (by positivity) (le_mul_of_one_le_left m0.le one_le_two) a0 (le_mul_of_one_le_left a0.le one_le_two)).trans high)
  have le := (𝒮.late.small _ mid).2.2.trans (whole_le (K := (x.job 𝒮.late).K) (u := 2 * 𝒮.π.Λ)
    (by linarith only [(x.job 𝒮.late).le_K, (x.job 𝒮.late).margins.1]) nums.pos.1 (𝒮.late.margins.2.1.1.trans_le 𝒮.late.margins.2.1.2).le ⟨by positivity, le_rfl⟩ le_rfl le_rfl).2
  exact ⟨⟨by positivity, inv_le_one_of_one_le₀ (by norm_cast; omega)⟩, le_trans (mul_le_mul (by linarith only [c0]) le (by positivity) (by positivity)) nums.small.2⟩

set_option maxHeartbeats 1600000 in
theorem TestedTerm.ties_and_tops_mono_gap {x : Query.Task place} {r} (t : 𝒮.TestedTerm w count apart x r) {fixed pos j V A B} (le : A ≤ B)
    (h : t.QuotientRoundingBound fixed pos j (𝒮.gap w A j) V ∧ t.WholeQuotientBound pos j (𝒮.gap w A j) V) : t.QuotientRoundingBound fixed pos j (𝒮.gap w B j) V ∧ t.WholeQuotientBound pos j (𝒮.gap w B j) V := by
  obtain ⟨_, _, -⟩ := 𝒮.π.pos
  have more N : 𝒮.gap w A j N ≤ 𝒮.gap w B j N := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (𝒮.gapAt_mem w le j N).2 (by positivity)) zero_le_two
  exact ⟨fun within power Y => (h.1 within power Y).imp fun _ h g Q sub rounds => (h g Q sub rounds).trans (add_le_add le_rfl (more _)),
    fun _ within power => (h.2 within power).trans (add_le_add le_rfl (more _))⟩

end Term.Stand

end FormsAsCovers.Summit.Prime
