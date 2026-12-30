import Gln.Reciprocity.FontaineMazur.Heights.OneStep

open Finset Filter Topology NumberField Discrete CatZeroCone EuclideanCone ModP FiltrationCone
open scoped NNReal RealInnerProductSpace Matrix
noncomputable section
namespace FontaineMazurTheory.Heights

variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F} {ι κ Γ Δ : Type} [Fintype ι]
  [Fintype κ] [Finite Γ] [Nonempty Γ] [Finite Δ] [Nonempty Δ]

variable (X) in
structure Follows (C c : ℝ) (L N : ℕ) (f : ℝ → ℝ) (q e : ℝ) (a : ι → ℝ → ℕ) : Prop where
  isList : IsList C L N a
  le : c ≠ 0 → ∀ i, ∀ μ > 0, (a i μ : ℝ) ≤ C * N * μ
  variance : ∀ μ > Real.exp (-L), ∑ i, (a i μ - N * f μ) ^ 2 ≤ Fintype.card ι * N ^ 2 * e
  cheap : netExcess X c L N a ≤ Fintype.card ι * N ^ 2 * (q + e)

variable (X) in
def Reaches (C c : ℝ) (L : ℕ) (f : ℝ → ℝ) (q e : ℝ) : Prop :=
  ∀ᶠ N : ℕ in atTop, ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (a : ι → ℝ → ℕ), Follows X C c L N f q e a

variable {C C' c q e e' r σ : ℝ} {L : ℕ} {f : ℝ → ℝ} {I : 𝓞 F}

theorem Reaches.mono (h : Reaches X C c L f q e) (le : e ≤ e') : Reaches X C c L f q e' :=
  Eventually.mono h fun _ ⟨ι, _, ne, a, h⟩ => ⟨ι, _, ne, a, h.1, h.2,
    fun μ lt => (h.variance μ lt).trans (by gcongr), h.cheap.trans (by gcongr)⟩

theorem ExcessLE.reaches (h : ExcessLE X f q) (hf : IsDivisor C f) (le : ∀ μ, f μ ≤ C) (hc : 0 ≤ c) (pos : 0 < e) :
    ∀ᶠ L in atTop, Reaches X C c L f (q - c * deg f) e := by
  obtain ⟨ε, hε, small⟩ := exists_pos_mul_lt pos (1 + c)
  filter_upwards [h ε hε, hf.eventually_read' hε] with L h near
  filter_upwards [h, near, eventually_le_cast (1 / e), eventually_le_cast 1] with N h near large one
  refine ⟨Unit, inferInstance, inferInstance, fun _ => read L N f, hf.isList_read le L N,
    fun _ _ => hf.read_le_mul L N, fun μ lt => ?_, ?_⟩
  · rw [div_le_iff₀ pos] at large
    have := (sq_le_one_iff_abs_le_one _).2 (hf.abs_sub_read_le N lt)
    simp only [Fintype.sum_unique, Fintype.card_unique, Nat.cast_one]
    linear_combination this + large + N * e * one
  · have := (abs_sub_le_iff.1 (((hf.tame_read L N).deg_sub_le (hf.tame.mul N)).trans near)).2
    rw [Tame.deg_mul] at this
    simp only [netExcess, listExcess, Fintype.sum_unique, Fintype.card_unique, Nat.cast_one]
    linear_combination h + c * N * this + (N ^ 2 : ℝ) * small.le

theorem excessLE_of_reaches (hf : IsDivisor C' f) (hc : 0 ≤ c) (h : ∀ e > 0, ∀ᶠ L in atTop, Reaches X C c L f q e) :
    ExcessLE X f (q + c * deg f) := by
  obtain ⟨D, ⟨hf, -⟩, hD, CD⟩ := (hf.eventually.and ((eventually_ge_atTop 1).and (eventually_ge_atTop C))).exists
  refine excessLE_of_lists (C := D) hf fun ε pos => Eventually.frequently ?_
  obtain ⟨η, hη, small⟩ := exists_pos_mul_lt pos (1 + c)
  obtain ⟨δ, hδ, key⟩ := Tame.exists_deg_le hD (2 * D) hη
  filter_upwards [h (min η (δ ^ 2)) (by positivity),
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop).eventually_le_const hδ] with L h low
  filter_upwards [h] with N ⟨ι, _, ne, a, h⟩
  have ha := h.isList.weaken CD
  have tame (i) := ((ha.count i).tame.sub (hf.tame.mul N)).abs
  have near : ∑ i, deg (fun μ => |a i μ - N * f μ|) ≤ Fintype.card ι * N * η := by
    rw [← Tame.deg_sum tame]
    refine key _ (by positivity) _ (.sum tame) (fun μ hμ => ?_) (fun μ lt => ?_)
      fun μ lt => by simp [hf.eq_zero_above μ lt, (ha.count _).eq_zero_above μ lt]
    · refine (sum_le_sum fun i _ => abs_sub ..).trans ?_
      simp only [abs_mul, Nat.abs_cast, abs_of_nonneg (hf.nonneg μ), sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
      linear_combination ha.mean μ hμ + (Fintype.card ι * N : ℝ) * hf.le μ hμ
    · refine le_of_sq_le_sq (sq_sum_le_card_mul_sum_sq.trans ?_) (by positivity)
      simp only [sq_abs, card_univ]
      linear_combination (Fintype.card ι : ℝ) * h.variance μ (low.trans_lt lt) +
        (Fintype.card ι ^ 2 * N ^ 2 : ℝ) * min_le_right η (δ ^ 2)
  refine ⟨ι, _, ne, a, ha, near.trans (by gcongr; nlinarith), ?_⟩
  have h1 := sum_le_sum (s := univ) fun i _ => (abs_sub_le_iff.1 ((ha.count i).tame.deg_sub_le (hf.tame.mul N))).1
  simp only [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, Tame.deg_mul] at h1
  have h2 := h.cheap
  rw [netExcess] at h2
  linear_combination h2 + c * N * (h1 + near) + (Fintype.card ι * N ^ 2 : ℝ) * (min_le_left η (δ ^ 2) + small.le)

theorem eventually_variance (hr : 0 < r) (hC : 0 ≤ C) : ∀ᶠ L : ℕ in atTop, ∀ k ∈ Set.Ioc (0 : ℝ) 1,
    ∀ᶠ N : ℕ in atTop, ∀ K, K = ⌊k * N⌋₊ →
    ∀ (ι : Type) [Fintype ι] (x : ι → ℝ) (y : ι × Fin (K + 1) × Fin (levels L) → ℝ) (μ e c : ℝ), 0 ≤ c →
    (∀ i, |x i| ≤ C * N) → ∑ i, x i ^ 2 ≤ Fintype.card ι * N ^ 2 * e →
    (∀ s, y s ≤ (x s.1 + (rise r s.2 K μ - k * N * nullUnit r μ)) ^ 2 + (k * N) ^ 2) →
    ∑ s, y s ≤ Fintype.card (ι × Fin (K + 1) × Fin (levels L)) * N ^ 2 * (e + (c + (2 + 4 * C)) * stepLoss L k) := by
  filter_upwards [eventually_stepLoss, eventually_gt_atTop 0] with L loss Lpos k hk
  filter_upwards [eventually_floor hk, eventually_le_cast L] with N floor large K hK ι _ x y μ e c hc hx var hy
  have h1 := sum_le_sum (s := univ) fun i _ => sum_sq_rise_le hr (floor K hK).1 (levels_pos L) hK (hx i) μ
  have h2 : k / levels L ≤ 1 / L := by
    gcongr ?_ / ?_; exacts [hk.2, by linarith [exp_le_levels L, Real.add_one_le_exp L]]
  have h3 : (1 : ℝ) ≤ N / L := (one_le_div (by positivity)).2 large
  refine (sum_le_sum fun s _ => hy s).trans ?_
  rw [Fintype.sum_prod_type]
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, Fintype.card_prod, Fintype.card_fin,
    Nat.cast_mul, Nat.cast_succ] at h1 ⊢
  linear_combination h1 + ((K + 1) * levels L : ℝ) * (var + (Fintype.card ι * N : ℝ) * (2 * C * h3 +
    (N : ℝ) * (2 * C * h2 + (2 + c) * (loss k).1 + 4 * C * (loss k).2 + c * sq_nonneg k)))

theorem exists_isDivisor_nullUnit (hr : 0 < r) (hσ : 0 ≤ σ) : ∃ C, IsDivisor C fun μ => σ * nullUnit r μ :=
  ⟨max (σ * (r⁻¹ / 12)) (2 * r), by fun_prop, fun μ => mul_nonneg hσ (nullUnit_nonneg hr μ),
    fun μ pos => by linear_combination σ * nullUnit_le_mul hr pos.le + μ * le_max_left (σ * (r⁻¹ / 12)) (2 * r),
    fun _ ne => (nullUnit_support hr (right_ne_zero_of_mul ne)).imp_right le_max_of_le_right⟩

theorem eventually_mem_range (hr : 0 < r) : ∀ᶠ C : ℝ in atTop, 1 ≤ C ∧ r ∈ Set.Icc C⁻¹ (C / 2) := by
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop r⁻¹, eventually_ge_atTop (2 * r)] with C h1 h2 h3
  exact ⟨h1, inv_le_of_inv_le₀ hr h2, by linarith⟩

theorem ExcessLE.add_nullUnit (h : ExcessLE X f q) (sq : (I : F) ^ 2 = -1) (hf : IsDivisor C f) (hr : 0 < r)
    (hσ : 0 ≤ σ) : ExcessLE X (fun μ => f μ + σ * nullUnit r μ) q := by
  obtain ⟨C, ⟨hf, le⟩, hC, range⟩ := (hf.eventually.and (eventually_mem_range hr)).exists
  obtain ⟨D, CD, hD, range'⟩ := ((eventually_ge_atTop (C + σ * C)).and (eventually_mem_range hr)).exists
  obtain ⟨c, hc, step⟩ := listExcess_advance X sq hD range'
  obtain ⟨_, hν⟩ := exists_isDivisor_nullUnit hr hσ
  suffices ∀ e > 0, ∀ᶠ L in atTop, Reaches X (C + σ * C) 0 L (fun μ => f μ + σ * nullUnit r μ) q e by
    simpa [Pi.add_def] using excessLE_of_reaches (hf.add hν) le_rfl this
  refine eventually_of_unequal_steps (P := fun L t e => Reaches X (C + t * C) 0 L (fun μ => f μ + t * nullUnit r μ) q e)
    (c := c + (2 + 4 * D)) hσ (by positivity) (fun _ _ _ _ => Reaches.mono)
    (fun e pos => by simpa using h.reaches hf le le_rfl pos) ?_
  filter_upwards [step, eventually_variance hr (zero_le_one.trans hD), eventually_low hr]
    with L step variance low t ht k hk short e h
  filter_upwards [h, step k hk, variance k hk, eventually_floor hk] with N ⟨ι, _, _, a, h⟩ step variance floor
  obtain ⟨K, hK⟩ : ∃ K, K = ⌊k * N⌋₊ := ⟨_, rfl⟩
  have tD : C + t * C ≤ D := by nlinarith [hk.1]
  have ha := h.isList.weaken tD
  refine ⟨_, inferInstance, inferInstance, fun s => trunc L (advance r K (levels L) a s), ?_, by simp,
    fun μ lt => ?_, ?_⟩
  · rw [add_mul, ← add_assoc]
    exact (h.isList.advance hr (by nlinarith [range.2]) hC (inv_le_of_inv_le₀ (by positivity) range.1) hk.1.le
      (floor K hK).1 (floor K hK).2.1 low).trunc L
  · refine variance K hK ι _ _ μ e c hc.le (fun i => ?_) (h.variance μ ((exp_neg_anti (by omega)).trans_lt lt))
      fun s => le_add_of_le_of_nonneg (le_of_eq ?_) (sq_nonneg _)
    · have := hf.nonneg μ
      have := nullUnit_nonneg hr μ
      refine abs_sub_le_of_nonneg_of_le (Nat.cast_nonneg _) ((ha.count i).le μ) (by positivity) ?_
      rw [mul_comm]; gcongr; nlinarith [le μ, nullUnit_le hr μ]
    · rw [trunc, if_pos lt, advance]; push_cast; ring
  · have h1 := h.cheap
    have spare : 0 ≤ (2 + 4 * D) * stepLoss L k := by unfold stepLoss; positivity
    rw [← stepLoss]
    simp only [netExcess, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_succ] at h1 ⊢
    linear_combination step K hK ι a ha + ((K + 1) * levels L : ℝ) * (h1 + (Fintype.card ι * N ^ 2 : ℝ) * spare)

def remainder (f ν : ℝ → ℝ) (μ : ℝ) : ℝ := max (f μ - ν μ) 0

theorem IsDivisor.remainder {ν : ℝ → ℝ} (hf : IsDivisor C f) (hν : IsDivisor C' ν) : IsDivisor C (remainder f ν) :=
  hf.of_le ((hf.measurable.sub hν.measurable).max measurable_const) (fun _ => le_max_right ..)
    fun μ => max_le (sub_le_self _ (hν.nonneg μ)) (hf.nonneg μ)

theorem ExcessLE.sub_nullUnit (h : ExcessLE X f q) (sq : (I : F) ^ 2 = -1) (hf : IsDivisor C f) (le : ∀ μ, f μ ≤ C)
    (hC : 1 ≤ C) (range : r ∈ Set.Icc C⁻¹ (C / 2)) (hσ : 0 ≤ σ) :
    ExcessLE X (remainder f (σ * nullUnit r ·))
      (q + 2 * C ^ 3 * (deg (σ * nullUnit r ·) - deg f) + 2 * C ^ 3 * deg (remainder f (σ * nullUnit r ·))) := by
  have hr : 0 < r := lt_of_lt_of_le (by positivity) range.1
  have c0 : 0 < 2 * C ^ 3 := by positivity
  obtain ⟨c, hc, step⟩ := netExcess_backwardStep X sq hC range
  obtain ⟨_, hν⟩ := exists_isDivisor_nullUnit hr hσ
  rw [Tame.deg_mul, deg_nullUnit hr]
  refine excessLE_of_reaches (hf.remainder hν) c0.le (eventually_of_unequal_steps (P := fun L t e =>
    Reaches X C (2 * C ^ 3) L (remainder f (t * nullUnit r ·)) (q + 2 * C ^ 3 * (t * (Real.log 2 / 12) - deg f)) e)
    (c := c + (2 + 4 * C)) hσ (by positivity) (fun _ _ _ _ => Reaches.mono)
    (fun e pos => by unfold remainder; simpa [hf.nonneg, sub_eq_add_neg] using h.reaches hf le c0.le pos) ?_)
  filter_upwards [step, eventually_variance hr (zero_le_one.trans hC)] with L step variance t ht k hk _ e h
  filter_upwards [h, step k hk, variance k hk, eventually_floor hk] with N ⟨ι, _, _, a, h⟩ step variance floor
  obtain ⟨K, hK⟩ : ∃ K, K = ⌊k * N⌋₊ := ⟨_, rfl⟩
  have ha := h.isList.count
  refine ⟨_, inferInstance, inferInstance, fun s => trunc L (backwardStep r K (levels L) a s),
    (isList_backwardStep ha (h.le c0.ne')).trunc L,
    fun ne s μ pos => (Nat.cast_le.2 ((trunc_le ..).trans (Nat.sub_le ..))).trans (h.le ne s.1 μ pos),
    fun μ lt => ?_, ?_⟩
  · have n0 := nullUnit_nonneg hr μ
    have var := h.variance μ ((exp_neg_anti (by omega)).trans_lt lt)
    simp only [sub_sq_comm (a _ μ : ℝ)] at var
    refine variance K hK ι _ _ μ e c hc.le (fun i => ?_) var fun s => ?_
    · refine abs_sub_le_of_nonneg_of_le (by unfold remainder; positivity) ?_ (Nat.cast_nonneg _) ((ha i).le μ)
      rw [mul_comm]; gcongr; exact max_le (by linarith [le μ, mul_nonneg ht n0]) (by positivity)
    have next : N * remainder f ((t + k) * nullUnit r ·) μ =
        max (N * remainder f (t * nullUnit r ·) μ - k * N * nullUnit r μ) 0 := by
      have := mul_nonneg hk.1.le n0
      rw [show remainder f ((t + k) * nullUnit r ·) μ = max (remainder f (t * nullUnit r ·) μ - k * nullUnit r μ) 0 by
        simp only [remainder, add_mul]; grind, mul_max_of_nonneg _ _ N.cast_nonneg]
      ring_nf
    rw [trunc, if_pos lt, backwardStep, Nat.cast_sub rise_le, next]
    have key (a d d' y u T : ℝ) (h0 : 0 ≤ d) (h1 : d ≤ a) (h2 : d ≤ d') (h3 : T ≤ a → d = d') :
        (a - d - max (y - u) 0) ^ 2 ≤ (y - a + (d' - u)) ^ 2 + T ^ 2 := by
      obtain h | h : |a - d - max (y - u) 0| ≤ |y - a + (d' - u)| ∨ |a - d - max (y - u) 0| ≤ |T| := by grind
      exacts [le_add_of_le_of_nonneg (sq_le_sq.2 h) (sq_nonneg _), le_add_of_nonneg_of_le (sq_nonneg _) (sq_le_sq.2 h)]
    exact key _ _ _ _ _ _ (Nat.cast_nonneg _) (Nat.cast_le.2 rise_le) (Nat.cast_le.2 (rise_le_rise hr))
      fun h => by rw [rise_eq hr (Nat.cast_le.1 ((floor K hK).2.1.trans h))]
  · have spare : 0 ≤ (2 + 4 * C) * stepLoss L k := by unfold stepLoss; positivity
    rw [← stepLoss]
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_succ]
    linear_combination step K hK ι a ha (h.le c0.ne') +
      ((K + 1) * levels L : ℝ) * (h.cheap + (Fintype.card ι * N ^ 2 : ℝ) * spare)

end FontaineMazurTheory.Heights
