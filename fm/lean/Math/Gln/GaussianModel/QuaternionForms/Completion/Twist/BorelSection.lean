import Gln.GaussianModel.QuaternionForms.Completion.Basic
import Gln.GaussianModel.QuaternionForms.Completion.OrbitVolume.Theorems
import Gln.GaussianModel.QuaternionForms.GlobalCurve.Basic.Theorems
import Mathlib.Topology.MetricSpace.HausdorffAlexandroff

noncomputable section
namespace QuaternionForms.Twist
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory Translations Global
open GaussianFoundations (Flow)

theorem exists_section {K Y : Type} [MetricSpace K] [CompactSpace K] [Nonempty K] [MeasurableSpace K] [BorelSpace K] [TopologicalSpace Y]
    [T2Space Y] [MeasurableSpace Y] [BorelSpace Y] {π : K → Y} (c : Continuous π) : ∃ s : Y → K, Measurable s ∧ ∀ x, π (s (π x)) = π x := by
  have : CompactSpace cantorSet := isCompact_iff_compactSpace.1 isCompact_cantorSet
  obtain ⟨φ, d, o⟩ : ∃ φ : cantorSet → K, Continuous φ ∧ Surjective φ :=
    let ⟨f, d, o⟩ := exists_nat_bool_continuous_surjective_of_compact K
    ⟨_, d.comp cantorSetHomeomorphNatToBool.continuous, o.comp cantorSetHomeomorphNatToBool.surjective⟩
  have (y : Y) : ∃ t : cantorSet, (y ∈ range π → IsLeast {t | π (φ t) = y} t) ∧ (y ∉ range π → t = ⟨0, zero_mem_cantorSet⟩) := by
    by_cases m : y ∈ range π
    · obtain ⟨t, h⟩ := (isClosed_eq (c.comp d) (continuous_const (y := y))).isCompact.exists_isLeast (o.exists.1 m)
      exact ⟨t, fun _ => h, absurd m⟩
    · exact ⟨_, fun h => (m h).elim, fun _ => rfl⟩
  choose t h k using this
  refine ⟨φ ∘ t, d.measurable.comp (Measurable.subtype_mk (h := fun y => (t y).2) <| measurable_of_Iic fun r => ?_), fun x => (h _ ⟨x, rfl⟩).1⟩
  convert ((isClosed_le continuous_subtype_val (continuous_const (y := r))).isCompact.image (c.comp d)).measurableSet.union
    ((isCompact_range c).measurableSet.compl.inter (.const (0 ≤ r))) using 1
  refine Set.ext fun y => ⟨fun l => ?_, ?_⟩
  · by_cases m : y ∈ range π
    exacts [.inl ⟨_, l, (h y m).1⟩, .inr ⟨m, by simpa [k y m] using l⟩]
  · rintro (⟨u, l, e⟩ | ⟨m, l⟩)
    exacts [le_trans (α := ℝ) ((h y ⟨_, e⟩).2 e) l, by simpa [k y m]]

theorem exists_simple {Y : Type} [MetricSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] [Nonempty Y] {K : Set Y}
    (h : IsCompact K) {ε : ℝ} (p : 0 < ε) : ∃ f : SimpleFunc Y Y, ∀ x ∈ K, dist (f x) x < ε := by
  refine h.induction_on ⟨.const _ (Classical.arbitrary _), by simp⟩ (fun _ _ l ⟨f, h⟩ => ⟨f, fun x m => h x (l m)⟩) ?_
    fun x _ => ⟨Metric.ball x ε, nhdsWithin_le_nhds (Metric.ball_mem_nhds x p), .const _ x, fun _ => Metric.mem_ball'.1⟩
  rintro U V ⟨f, h⟩ ⟨g, k⟩
  refine ⟨.piecewise {x | dist (f x) x < ε} (measurableSet_lt (f.measurable.dist measurable_id) measurable_const) f g, fun x m => ?_⟩
  rw [SimpleFunc.piecewise_apply]; grind

variable {L : Type} [CField L] {Z : Flow} {α : Translations L Z} (o : α.Place) {σ τ : Z}

abbrev spot (σ : Z) : RankType (Entire L) := α.tp σ o.z.tp

theorem continuous_spot : Continuous (spot o) := (continuous_type_action (α := α)).comp (continuous_id.prodMk continuous_const)

theorem spot_eq_iff : spot o σ = spot o τ ↔ σ⁻¹ * τ ∈ o.D := by
  refine ⟨fun e => ?_, fun m => RankType.ext (funext fun a => by simpa [mul_apply] using congrArg norm (m (α σ a)).symm)⟩
  have : (τ • o).z = (σ • o).z := Special.ext_entire fun a m => by
    have := congrArg (·.rank (.mk a m - (entire L).ofConst (o.z (α σ a)))) e
    simp only [RankType.rank_comap, Special.tp, RankType.rank_type_hom, map_sub] at this
    simpa [sub_eq_zero] using this.symm
  exact fun a => by simpa [mul_apply] using congrArg (· (α σ⁻¹ a)) this

theorem spot_mul (m : τ ∈ o.D) : spot o (σ * τ) = spot o σ := ((spot_eq_iff o).2 (by simpa)).symm

theorem isCompact_orbit : IsCompact o.orbit := by
  obtain ⟨K, c, h⟩ := Cocompact.exists_compact o.D
  convert c.image (continuous_spot o)
  exact (image_subset_range ..).antisymm' (range_subset_iff.2 fun σ => let ⟨_, d, m⟩ := h σ; ⟨_, m, spot_mul o d⟩)

theorem measurableSet_orbit : MeasurableSet o.orbit := (isCompact_orbit o).measurableSet

structure Return where
  t : RankType (Entire L) → Z
  measurable : Measurable t
  bounded : ∃ M, ∀ z, expo (t z) ≤ M
  mem (σ : Z) : t (spot o σ) * σ ∈ o.D
  step : ℕ → SimpleFunc (RankType (Entire L)) Z
  near (a : L) {ε : ℝ} : 0 < ε → ∀ᶠ n in atTop, ∀ z, ‖α (step n z) a - α (t z) a‖ ≤ ε

theorem exists_return (m : ℝ) : ∃ R : Return o, ∀ z, m ≤ expo (R.t z) := by
  obtain ⟨K, c, h⟩ := Cocompact.exists_compact o.D
  have := isCompact_iff_compactSpace.1 c
  have : Nonempty K := let ⟨_, _, m⟩ := h 1; ⟨_, m⟩
  obtain ⟨s, ms, e⟩ := exists_section ((continuous_spot o).comp (continuous_subtype_val (p := (· ∈ K))))
  obtain ⟨r, l⟩ := c.bddAbove_image (continuous_pos (D := Z)).continuousOn
  obtain ⟨θ, big⟩ := exists_lt_pos (D := o.D) (m + r)
  have cc : Continuous fun σ : Z => θ * σ⁻¹ := by fun_prop
  have mt : Measurable fun z => θ * (s z : Z)⁻¹ := cc.measurable.comp (measurable_subtype_coe.comp ms)
  choose f near using fun n : ℕ => exists_simple (c.image cc) (Nat.one_div_pos_of_nat (n := n))
  obtain ⟨M, bound⟩ := (c.image cc).bddAbove_image (continuous_expMap₂ (D := Z)).continuousOn
  refine ⟨⟨_, mt, ⟨M, fun z => bound ⟨_, ⟨_, (s z).2, rfl⟩, rfl⟩⟩, fun σ => ?_, fun n => (f n).comp _ mt, fun a ε p => ?_⟩, fun z => ?_⟩
  · obtain ⟨δ, d, k⟩ := h σ
    have := e ⟨_, k⟩
    simp only [comp_apply, spot_mul o d] at this
    exact mul_assoc (θ : Z) .. ▸ mul_mem θ.2 ((spot_eq_iff o).1 this)
  · obtain ⟨δ, q, k⟩ := Metric.continuous_iff.1 (α.continuous a) 1 ε p
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const q] with n small z
    have (σ τ : Z) (h : dist σ τ < δ) : ‖α σ a - α τ a‖ ≤ ε := by
      have := (k (σ * τ⁻¹) (by rw [← dist_mul_right _ _ τ]; simpa)).le
      rw [dist_eq_norm, ← (α τ).rank_map, map_sub] at this
      simpa [mul_apply] using this
    exact this _ _ ((near n _ ⟨_, (s z).2, rfl⟩).trans small)
  · have := l ⟨_, (s z).2, rfl⟩
    refine le_trans ?_ (Real.add_one_le_exp _)
    simp only [pos_mul, pos_inv, Cocompact.pos_coe]; linarith

end QuaternionForms.Twist
