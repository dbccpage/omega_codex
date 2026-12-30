import Gln.Reciprocity.FontaineMazur.Local.Fibres.MarkingBarycentre
import Gln.Reciprocity.FontaineMazur.Fibres.IntersectionOfConditions

noncomputable section

open MeasureTheory Set Real Filter Topology MetricLattice RealFiltration

namespace FontaineMazurTheory.Local.BasePoints

open FontaineMazurTheory.Fibres

variable {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace} {G : Ground Λ} {g : Gauge K} (T : Sites K Λ)
  (z : Marking G g) (y : RealFiltration G.Sub) (c : ℝ)

theorem above_eq_integral : weightAbove y c = ∫ s in Ioi c, val (y.step s) := by
  have := mean_sub_mean_eq_integral (y ⊔ const c) (const c)
  rw [mean_const_of G.dim_eq] at this
  rw [weightAbove, this, ← integral_indicator measurableSet_Ioi]
  congr 1; ext s
  by_cases h : s ≤ c <;> simp [step_sup, step_const, h, indicator_apply, ← not_le]

theorem above_eq_sub : weightAbove y c = y.mean - (y ⊓ const c).mean := by
  have : (y ⊔ const c).mean + (y ⊓ const c).mean = y.mean + (const c : RealFiltration G.Sub).mean :=
    val_sup_add_val_inf y (const c)
  rw [mean_const_of G.dim_eq] at this
  rw [weightAbove]; linarith

theorem above_nonneg : 0 ≤ weightAbove y c := by
  rw [above_eq_integral]; exact integral_nonneg fun _ => CompleteMetricLattice.val_nonneg _

variable {y} in
theorem above_le_add {y' : RealFiltration G.Sub} {s : ℝ} (hs : 0 ≤ s) (le : y ≤ y'.translate s) :
    weightAbove y c ≤ weightAbove y' c + s := by
  have : (y ⊔ const c).mean ≤ ((y' ⊔ const c).translate s).mean :=
    val_mono (L := RealFiltration G.Sub) fun a => by
      simp only [step_sup, step_translate]
      exact sup_le_sup (le a) (antitone_step _ (by linarith))
  rw [mean_translate_of G.dim_eq] at this
  simp only [weightAbove]; linarith

theorem slopeExcess_lat (X : Pt K) :
    slopeExcess (z.lat T X).deg ⊥ ⊤ (X.freq * c) = X.freq * weightAbove (z.eta T X) c := by
  simp only [slopeExcess_eq_integral _ .bot_top, above_eq_integral, z.step_eta]
  rw [integral_comp_mul_left_Ioi (fun s => val ((z.lat T X).hn.step s)) _ X.frequency_pos₂]
  simp [X.frequency_pos₂.ne', Bundle.Lat.step_harderNarasimhan]

theorem limit_nonneg : 0 ≤ z.limitAbove T c := ge_of_tendsto' (z.tendsto_limitAbove T c) fun _ => above_nonneg ..

variable {z} in
theorem above_le_limit {τ A : ℝ} (h : z.HasOrder τ A) (hs : 0 ≤ τ * z.span) (X : Pt K) :
    weightAbove (z.eta T X) c ≤ z.limitAbove T c + τ * z.span :=
  ge_of_tendsto' ((z.tendsto_limitAbove T c).add_const _) fun n => above_le_add c hs <|
    (z.eta_le_zero T X).trans <| const_le_iff.2 fun a ha =>
      const_le_iff.1 (h.const_le_eta T _) (a - τ * z.span) (by linarith)

theorem exists_level {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω) : ∃ c' ∈ Icc (c - ω / 4) (c + ω / 4), ∃ m ∈ Icc (0 : ℝ) 1,
    ∀ s, |s| ≤ a → z.limitAbove T (c' - s) ≤ z.limitAbove T c' + m * s + 4 * a ^ 2 / ω := by
  have lim (c : ℝ) : ∃ m ∈ Icc (0 : ℝ) 1,
      Tendsto (fun n : ℕ => val ((z.eta T (.central n)).step c)) (hyperfilter ℕ) (𝓝 m) :=
    isCompact_Icc.ultrafilter_le_nhds' ((hyperfilter ℕ).map _) <| Ultrafilter.mem_map.2 <| univ_mem' fun _ =>
      ⟨CompleteMetricLattice.val_nonneg _, (val_mono le_top).trans_eq G.dim_eq⟩
  choose m mem lim using lim
  have anti : Antitone m := fun _ _ le => le_of_tendsto_of_tendsto' (lim _) (lim _) fun _ => val_mono (antitone_step _ le)
  have tangent (b s : ℝ) : z.limitAbove T (b - s) ≤ z.limitAbove T b + m (b - s) * s :=
    le_of_tendsto_of_tendsto' (z.tendsto_limitAbove T _) ((z.tendsto_limitAbove T _).add ((lim _).mul_const _))
      fun n => by
        simp only [above_eq_sub]
        obtain h | h := le_total (b - s) b
        · linarith [mean_inf_const_sub_le (z.eta T (.central n)) h]
        · linarith [le_mean_inf_const_sub (z.eta T (.central n)) h]
  let b (j : ℕ) := c - ω / 4 + 2 * a * j
  obtain ⟨j, hj, small⟩ : ∃ j ∈ Finset.range (⌊ω / (4 * a)⌋₊ + 1), m (b j - a) - m (b (j + 1) - a) ≤ 4 * a / ω := by
    refine Finset.exists_le_of_sum_le (by simp) ?_
    rw [Finset.sum_range_sub' fun j => m (b j - a)]
    grw [(mem _).2, ← (mem _).1]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_succ]
    grw [← Nat.lt_floor_add_one]
    field_simp; simp
  rw [Finset.mem_range_succ_iff, Nat.le_floor_iff (by positivity), le_div_iff₀ (by positivity)] at hj
  rw [show b (j + 1) - a = b j + a by simp only [b]; push_cast; ring] at small
  refine ⟨b j, ⟨le_add_of_nonneg_right (by positivity), by simp only [b]; linarith⟩, m (b j), mem _, fun s hs => ?_⟩
  have mid {s} (hs : |s| ≤ a) : m (b j - s) ∈ Icc (m (b j + a)) (m (b j - a)) :=
    ⟨anti (by linarith [neg_abs_le s]), anti (by linarith [le_abs_self s])⟩
  have : |m (b j - s) - m (b j - 0)| ≤ 4 * a / ω :=
    (Real.dist_le_of_mem_Icc (mid hs) (mid (by simpa using ha.le))).trans small
  have := (le_abs_self _).trans ((abs_mul ..).trans_le (mul_le_mul this hs (abs_nonneg _) (by positivity)))
  rw [sub_zero] at this
  linear_combination tangent (b j) s + this

end FontaineMazurTheory.Local.BasePoints
