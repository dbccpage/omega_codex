import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.HodgeClass.Height
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.HodgeClass.Span

noncomputable section
namespace FormsAsCovers.Blur.Hodge
open Grand Chain 𝔸 MeasureTheory Set Filter Topology Real
variable {n a : ℕ} {c : Chain n} {R b : ℝ}

theorem shortTime_nonneg (c : Chain n) (R) : 0 ≤ shortTime c R := measureReal_nonneg

theorem IsProper.short_finite (h : IsProper c) (z : c.anomaly c.leg = 0) (R) : volume {t | t ∈ c.times 1 ∧ ∃ x ∈ c.group 1 t, x ≠ 0 ∧ x ∈ box R 1} ≠ ⊤ := by
  obtain ⟨s, S, e⟩ := h.exists_first z
  refine measure_ne_top_of_subset (s := Icc (c.time 1 s) (c.time 1 s + (c.fwd.green s (edge c)).real (box 0 1))) ?_ measure_Icc_lt_top.ne
  rintro t ⟨m, x, g, o, -⟩
  obtain ⟨b, B, rfl⟩ := c.exists_time m
  have l : s ≤ b := le_of_not_ge fun l => o (e x (c.stab_mono l (B.group_time 1 ▸ g)))
  refine ⟨(c.timed 1).mono.monotoneOn S B l, ?_⟩
  rw [← sub_le_iff_le_add', (c.beginsSharp h.sharp).time_sub 1 B l, Nat.cast_one]
  exact ENNReal.toReal_mono (isCompact_box 0 1).measure_ne_top (c.fwd.green_mono le_rfl (h.atomic_iff.1 B).le _)

theorem IsProper.exists_sparse (h : IsProper c) (z : c.anomaly c.leg = 0) (B : c.Atomic b) {τ} (l : shortTime c R < τ) :
    ∃ s ≤ b, (c.fwd.green s b).real (box 0 1) = τ ∧ ∀ x ∈ c.fwd.stab s, x ∈ box R 1 → x = 0 := by
  have p := (shortTime_nonneg c R).trans l.le
  obtain ⟨s, S, e⟩ := c.exists_time (c.isLowerSet_times 1 (sub_le_self _ p) (B.time_mem 1))
  have k : s ≤ b := ((c.timed 1).mono.le_iff_le S B).1 (by linarith)
  refine ⟨s, k, by simpa [e] using ((c.beginsSharp h.sharp).time_sub 1 B k).symm, fun x m o => by_contra fun ne => l.not_ge ?_⟩
  refine le_trans (by simp [e]) (measureReal_mono (s₁ := Icc (c.time 1 s) (c.time 1 b)) (fun t i => ?_) (h.short_finite z R))
  exact ⟨c.isLowerSet_times 1 i.2 (B.time_mem 1), x, c.group_mono 1 i.1 ((S.group_time 1).symm ▸ m), ne, o⟩

theorem HasHeight.far_le (h : HasHeight a c) (l : 1 ≤ R) {μ} (m : μ ≤ whole c) (f : ∀ᵐ x ∂μ, x ∉ box (R ^ 2) 1) :
    ∫ x, spread R (bell n) x ∂μ ≤ cost n a * (bell n).seminorm (2 * (n + a)) * height a c / R := by
  have p := one_pos.trans_le l
  have s (x) (e : spread R (bell n) x ≠ 0) : finite x ∈ lattice (Fin n) 1 := by_contra fun k => e (by simp [spread, widen_bell p.ne', k])
  rw [integral_congr_ae (g := (box (R ^ 2) 1)ᶜ.indicator (spread R (bell n))) (f.mono fun x k => (indicator_of_mem (mem_compl k) _).symm)]
  refine (le_of_abs_le (h.abs_le_of_decay (A := R⁻¹ * (bell n).seminorm (2 * (n + a))) m one_ne_zero one_pos le_rfl (fun x e => ?_) fun x => ?_)).trans_eq (by push_cast; ring)
  · simpa using s x (indicator_apply_ne_zero.1 e).2
  have := (bell n).seminorm_nonneg (2 * (n + a))
  obtain e | e := eq_or_ne ((box (R ^ 2) 1)ᶜ.indicator (spread R (bell n)) x) 0
  · rw [e, abs_zero, mul_zero]; positivity
  obtain ⟨k, e⟩ := indicator_apply_ne_zero.1 e
  have u : R ^ 2 ≤ ‖real x‖ := le_of_not_ge fun u => k ⟨u, s x e⟩
  have v : 1 + ‖real x‖ ≤ (1 + ‖R⁻¹ • real x‖) ^ 2 := by
    have e : ‖real x‖ = R * ‖R⁻¹ • real x‖ := by simp [norm_smul, abs_of_pos p, p.ne']
    rw [e, sq, mul_le_mul_iff_right₀ p] at u; rw [e]; nlinarith
  have w : (R ^ n)⁻¹ ≤ R⁻¹ := inv_anti₀ p (le_self_pow₀ l c.dim_ne_zero)
  rw [indicator_of_mem k, spread, Test.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (by positivity), widen_apply p.ne', inv_one, one_mul]
  grw [v, w, ← (bell n).le_seminorm _ (vec (R⁻¹ • real x) (finite x)), mul_left_comm, pow_mul]; rfl

theorem HasHeight.divisor_spread_le (h : HasHeight a c) (z : c.anomaly c.leg = 0) (l : 1 ≤ R) : divisor c (spread R (bell n)) ≤
    (cost n a * ((bell n).seminorm (2 * (n + a)) + 8 * (bell n).gauge (n + a) + 2 * (bell n).sobolev (n + a)) * height a c + 8 * shortTime c (R ^ 2)) / R := by
  have p := one_pos.trans_le l
  have pos := (isTheta_bell (n := n)).spread p |>.nonneg
  have k (τ) (t : shortTime c (R ^ 2) < τ) : ∫ x, spread R (bell n) x ∂tail c ≤
      cost n a * (bell n).seminorm (2 * (n + a)) * height a c / R + 8 * R⁻¹ / 1 * (cost n a * (bell n).gauge (n + a) * 1 * height a c + τ) := by
    have := height_nonneg a c; have := cost_heightConstant_nonneg (n := n) (a := a); have := (shortTime_nonneg c _).trans t.le
    have := (bell n).seminorm_nonneg (2 * (n + a)); have := (bell n).gauge_nonneg (n + a)
    refine h.integral_tail_le pos (by positivity) fun r b _ B => ?_
    obtain ⟨s, o, e, f⟩ := h.exists_sparse z B t
    have S := B.mono o
    have u : (c.fwd.early s).restrict {x | real x ≠ 0} ≤ whole c := (Measure.restrict_mono le_rfl (c.fwd.early_mono (h.atomic_iff.1 S).le)).trans tail_le_whole
    have v := (h.le_tail B s).trans tail_le_whole
    have i := (h.integrates_whole (spread R (bell n))).mono_measure u
    have j := c.fwd.integrable (spread R (bell n)) s b
    have m : (c.fwd.green r b).restrict {x | real x ≠ 0} ≤ (c.fwd.early s).restrict {x | real x ≠ 0} + c.fwd.green s b := by
      refine (Measure.restrict_mono le_rfl (c.fwd.green_le_early le_rfl)).trans ?_
      rw [← c.fwd.early_add o, Measure.restrict_add]; exact add_le_add le_rfl Measure.restrict_le_self
    refine (integral_mono_measure m (ae_of_all _ pos) (i.add_measure j)).trans ?_
    rw [integral_add_measure i j, integral_spread_bell_eq_heat (c.isTransform s b) p]
    refine add_le_add (h.far_le l u ((ae_restrict_iff' measurableSet_off).2 ((ae_early h.sharp S).mono fun x m r k => r (by simp [f x m k])))) ?_
    obtain ⟨w, ne, line⟩ := h.exists_line B
    refine (Grows.of_realLine (c.isTransform s b).right ne (line _) (inv_pos.2 p) (inv_le_one_of_one_le₀ l)).trans ?_
    gcongr
    rw [show gaussianMass _ 1 = gaussianMass (c.fwd.green s b) 1 by simpa [gaussianMass] using ((c.isTransform s b).eq (bell n)).symm,
      ← sub_le_iff_le_add, ← e, ← heat_restrict_eq_sub (c.fwd.integrates s b) one_pos]
    exact le_of_abs_le (h.abs_widen_le v one_pos le_rfl _)
  have k := ge_of_tendsto ((Continuous.tendsto (by fun_prop) _).mono_left nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall (a := shortTime c (R ^ 2)) (s := Ioi _) k)
  linear_combination k + le_of_abs_le (h.abs_sub_tail_le l (bell n))

theorem spread_nonneg {φ : Test (Fin n) ℝ} (p : 0 < R) (h : ∀ x, 0 ≤ φ x) (x) : 0 ≤ spread R φ x :=
  mul_nonneg (inv_pos.2 (pow_pos p n)).le (widen_apply p.ne' φ x ▸ h _)

theorem HasHeight.le_divisor_spread (h : HasHeight a c) (l : 1 ≤ R) {φ : Test (Fin n) ℝ} (p : ∀ x, 0 ≤ φ x) :
    -(2 * cost n a * φ.sobolev (n + a) * height a c / R) ≤ divisor c (spread R φ) :=
  (abs_le.1 (h.abs_sub_tail_le l φ)).1.trans (sub_le_self _ (integral_nonneg (spread_nonneg (one_pos.trans_le l) p)))

variable (n) in
theorem exists_bumps [HasField n] : ∃ ψ : Fin (frank n) → Test (Fin n) ℝ, (∀ i, ψ i 0 = 0 ∧ ∫ x, ψ i x = 1 ∧ HasCompactSupport (ψ i) ∧ ∀ x, 0 ≤ ψ i x) ∧
    ∀ c : Chain n, IsProper c → c.IsFixed → ∃ i, ∀ R > 0, ∫ x, spread R (ψ i) x ∂tail c = 0 := by
  obtain ⟨δ, p, gap⟩ := exists_gap n
  choose φ b using fun i => exists_bump_at (u := vec (vertex n i) 0) (U := {x | ‖real x - vertex n i‖ < min δ 1})
    ((isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simpa))
  have m (i) : 0 < ∫ x, φ i x := (φ i).continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (b i).compact (b i).nonneg (((b i).eq_one rfl).trans_ne one_ne_zero)
  refine ⟨fun i => (∫ x, φ i x)⁻¹ • φ i, fun i => ⟨?_, by simp [integral_const_mul, (m i).ne'], (b i).compact.mul_left, fun x => mul_nonneg (inv_pos.2 (m i)).le ((b i).nonneg x)⟩, fun c h f => ?_⟩
  · simp [(b i).eq_zero (x := 0) (by simp [vertex])]
  obtain ⟨i, gap⟩ := gap c h f
  refine ⟨i, fun R o => integral_eq_zero_of_ae (h.ae_tail.mono fun x ⟨s, A, m⟩ => ?_)⟩
  simp [spread, widen_apply o.ne', (b i).eq_zero (x := vec (R⁻¹ • real x) (finite x)) (inf_le_of_left_le (gap s A x m _)).not_gt]

end FormsAsCovers.Blur.Hodge
