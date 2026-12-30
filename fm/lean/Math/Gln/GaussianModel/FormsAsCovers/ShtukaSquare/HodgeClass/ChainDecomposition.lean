import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.HodgeClass.Defs

noncomputable section
namespace FormsAsCovers.Blur.Hodge
open Grand Chain 𝔸 MeasureTheory Set Filter Topology
open Matrix hiding vec
variable {n : ℕ} {c c' : Chain n} {φ ψ : Test (Fin n) ℝ} {s : ℝ} {x : Fin n → 𝔸}

theorem measurableSet_off : MeasurableSet {x : Fin n → 𝔸 | real x ≠ 0} := (isOpen_ne.preimage continuous_real).measurableSet

theorem ae_early (z : c.z = 0) (A : c.Atomic s) : ∀ᵐ x ∂c.fwd.early s, x ∈ c.fwd.stab s :=
  Measure.ae_sum_iff.2 fun k => ae_mono (c.fwd.green_mono le_rfl (by simp)) ((c.beginsSharp z).ae_mem A _)

theorem tendsto_early (c : Chain n) (s) {E} (m : MeasurableSet E) : Tendsto (fun a => c.fwd.green a s E) atBot (𝓝 (c.fwd.early s E)) := by
  simpa only [lintegral_indicator_one m] using c.fwd.tendsto_lintegral_early (E.indicator 1) s

theorem isTransform_middle (c : Chain n) : IsTransform (middle c) (middle c.mirror) := by
  simpa [middle] using c.isTransform (edge c) (-edge c.mirror)

instance : IsFiniteMeasureOnCompacts (middle c) := c.fwd.finiteOnCompacts ..

namespace IsProper
variable (h : IsProper c)
include h

protected theorem mirror : IsProper c.mirror := ⟨h.sharp', h.sharp, by simpa using h.outside⟩

theorem realSpan_ne (A : c.Atomic s) : realSpan (c.fwd.stab s) ≠ ⊤ := fun e =>
  h.outside ((c.inTube_iff (.sym 1)).2 ⟨_, A.time_mem 1, (c.full_of_sharp (.sym 1) h.sharp A).2 e⟩)

theorem exists_line (A : c.Atomic s) : ∃ u : Euc (Fin n), u ≠ 0 ∧ ∀ t (a : ℝ), (c.mirror.fwd.green (-s) t).map (vec (a • u) 0 + ·) = c.mirror.fwd.green (-s) t := by
  obtain ⟨u, m, z⟩ := (Submodule.ne_bot_iff _).1 (mt Submodule.orthogonal_eq_bot_iff.1 (h.realSpan_ne A))
  refine ⟨u, z, fun t a => (c.mirror.isTransform (-s) t).map_add_iff.2 ?_⟩
  rw [neg_neg]
  filter_upwards [(c.beginsSharp h.sharp).ae_mem A (-t)] with x k
  rw [𝔸.dotProduct_eq]; simp [inner_smul_right, m _ (Submodule.subset_span ⟨x, k, rfl⟩), Prod.mk_zero_zero]

theorem not_atomic (A : c.Atomic s) : ¬c.mirror.Atomic (-s) := fun B => by
  obtain ⟨t, l, B⟩ := B.exists_gt
  obtain ⟨u, z, e⟩ := h.exists_line A
  refine B (.inl ⟨u, z, fun a => ?_⟩)
  have e := e t a
  have k := (c.mirror.beginsSharp h.sharp').ae_mem B (-s)
  have : (ae (c.mirror.fwd.green (-s) t)).NeBot := ae_neBot.2 fun e => c.mirror.fwd.pos l univ_mem (by simp [e])
  obtain ⟨x, p, q⟩ := (k.and (ae_of_ae_map (measurable_const_add _).aemeasurable (e ▸ k))).exists
  simpa using sub_mem q p

theorem edge_spec : (∀ s, c.Atomic s ↔ s < edge c) ∧ c.core = c.fwd.stab (edge c) := by
  obtain ⟨s, A⟩ := c.mirror.exists_atomic
  obtain ⟨e, a, b, -⟩ := c.atomic_cases.resolve_left fun k => h.mirror.not_atomic A (k.1 _)
  rw [show edge c = e by simp only [edge, a, not_lt]; exact csInf_Ici]; exact ⟨a, b⟩

theorem atomic_iff : c.Atomic s ↔ s < edge c := h.edge_spec.1 s

theorem edge_le : edge c ≤ -edge c.mirror := le_of_not_gt fun l =>
  have ⟨_, a, b⟩ := exists_between l
  h.not_atomic (h.atomic_iff.2 b) (h.mirror.atomic_iff.2 (neg_lt.1 a))

theorem map_add_middle (m : x ∈ c.core) : (middle c).map (x + ·) = middle c := (h.edge_spec.2 ▸ m : x ∈ c.fwd.stab _) _ _ le_rfl

theorem ae_early_edge : ∀ᵐ x ∂c.fwd.early (edge c), ∃ s, c.Atomic s ∧ x ∈ c.fwd.stab s := by
  set E := (⋃ s : {s : ℚ // c.Atomic s}, (c.fwd.stab s.1 : Set (Fin n → 𝔸)))ᶜ
  have m : MeasurableSet E := (MeasurableSet.iUnion fun _ => (c.isClosed_stab _).measurableSet).compl
  have z (a) : c.fwd.green a (edge c) E = 0 := by
    rw [m.measure_eq_iSup_isCompact]; simp only [ENNReal.iSup_eq_zero]
    refine fun K l k => c.green_eq_zero_of_lt k fun s b => ?_
    obtain ⟨t, b, A⟩ := exists_rat_btwn b
    rw [← h.atomic_iff] at A
    exact measure_mono_null (fun x a b => l a (mem_iUnion.2 ⟨⟨t, A⟩, b⟩)) (ae_iff.1 (ae_mono (c.fwd.green_mono le_rfl b.le) ((c.beginsSharp h.sharp).ae_mem A a)))
  have := tendsto_nhds_unique (tendsto_early c (edge c) m) (tendsto_const_nhds.congr fun a => (z a).symm)
  filter_upwards [mem_ae_iff.2 this] with x k
  obtain ⟨s, k⟩ := mem_iUnion.1 k; exact ⟨_, s.2, k⟩

theorem ae_tail : ∀ᵐ x ∂tail c, ∃ s, c.Atomic s ∧ x ∈ c.fwd.stab s := ae_restrict_of_ae h.ae_early_edge

theorem finite_tail : IsFiniteMeasureOnCompacts (tail c) := ⟨fun K k => by
  obtain ⟨s, m, l⟩ := ((c.eventually_mem_box k one_ne_zero).and (eventually_lt_atBot (edge c))).exists
  rw [tail, Measure.restrict_apply' measurableSet_off, ← c.fwd.early_add l.le, Measure.add_apply,
    measure_mono_null (fun x a b => a.2 (mem_box_zero.1 (m x b a.1)).1) (ae_iff.1 (ae_early h.sharp (h.atomic_iff.2 l))), zero_add]
  exact (measure_mono inter_subset_left).trans_lt k.measure_lt_top⟩

theorem integrates : Integrates (tail c) := fun φ => by
  have := h.finite_tail
  have a : Integrable _ (tail c) := (c.fwd.integrable_early (φ := φ - φ 0 • origin n) (by simp) (edge c)).restrict
  exact (a.add (((origin n).continuous.integrable_of_hasCompactSupport hasCompactSupport_origin).const_mul (φ 0))).congr (.of_forall fun x => by simp)

theorem G_eq (φ) : c.G φ = period c φ + period c.mirror (Test.mirror φ) + divisor c φ := by
  rw [← c.upto_add_mirror (-edge c.mirror), divisor, middle, ← c.upto_sub h.edge_le, period, period, neg_neg]; ring

def periodMap : Test (Fin n) ℝ →ₗ[ℝ] ℝ := c.upto (edge c) - Blocks.integralOf h.integrates

def divisorMap : Test (Fin n) ℝ →ₗ[ℝ] ℝ :=
  Blocks.integralOf h.integrates + Blocks.integralOf (isTransform_middle c).left + Blocks.integralOf h.mirror.integrates ∘ₗ Test.mirror

theorem period_add (φ ψ) : period c (φ + ψ) = period c φ + period c ψ := h.periodMap.map_add φ ψ
theorem period_sub (φ ψ) : period c (φ - ψ) = period c φ - period c ψ := h.periodMap.map_sub φ ψ
theorem period_smul (r : ℝ) (φ) : period c (r • φ) = r * period c φ := h.periodMap.map_smul r φ
theorem divisor_add (φ ψ) : divisor c (φ + ψ) = divisor c φ + divisor c ψ := h.divisorMap.map_add φ ψ
theorem divisor_sub (φ ψ) : divisor c (φ - ψ) = divisor c φ - divisor c ψ := h.divisorMap.map_sub φ ψ
theorem divisor_smul (r : ℝ) (φ) : divisor c (r • φ) = r * divisor c φ := h.divisorMap.map_smul r φ

end IsProper

theorem period_of_zero (c : Chain n) (z : φ 0 = 0) : period c φ = ∫ x in {x | real x = 0}, φ x ∂c.fwd.early (edge c) := by
  rw [period, c.upto_of_zero z, tail, ← setIntegral_compl measurableSet_off (c.fwd.integrable_early z _)]; congr 2; ext; simp

theorem IsTheta.divisor_nonneg (h : IsTheta φ) (c : Chain n) : 0 ≤ divisor c φ :=
  add_nonneg (add_nonneg (integral_nonneg h.nonneg) (integral_nonneg h.nonneg)) (integral_nonneg h.mirror_nonneg)

variable (c) (g : GL (Fin n) 𝔸)

theorem real_mulVec_eq_zero : real (g.1 *ᵥ x) = 0 ↔ real x = 0 :=
  ⟨fun e => by rw [← inv_mulVec_mulVec g x, real_mulVec, e, map_zero], fun e => by rw [real_mulVec, e, map_zero]⟩

theorem green_smul (a b) : (g • c).fwd.green a b = (c.fwd.green a b).map (g.1 *ᵥ ·) := (c.carries_smul g a b).symm

theorem green_mirror_smul (a b) : (g • c).mirror.fwd.green a b = ENNReal.ofReal (absDet g)⁻¹ • (dualGL g • c.mirror).fwd.green a b := by
  rw [green_smul, ← map_inv]; rfl

theorem atomic_smul : (g • c).Atomic s ↔ c.Atomic s := (c.carries_smul g).atomic

theorem atomic_mirror_smul : (g • c).mirror.Atomic s ↔ c.mirror.Atomic s := by
  have z : ENNReal.ofReal (absDet g)⁻¹ ≠ 0 := by simpa using absDet_pos g
  have e : (g • c).mirror.fwd.stab s = (dualGL g • c.mirror).fwd.stab s := by
    ext u; refine forall₃_congr fun a b _ => ?_
    rw [green_mirror_smul, (MeasurePreserving.smul_measure ⟨measurable_const_add u, rfl⟩ _).map_eq]
    exact (ENNReal.isUnit_iff.2 ⟨z, ENNReal.ofReal_ne_top⟩).smul_left_cancel
  rw [← atomic_smul c.mirror (dualGL g), Atomic, e]; rfl

@[simp] theorem edge_smul : edge (g • c) = edge c := by simp only [edge, atomic_smul]

@[simp] theorem edge_mirror_smul : edge (g • c).mirror = edge c.mirror := by simp only [edge, atomic_mirror_smul]

theorem restrict_map_off (μ : Measure (Fin n → 𝔸)) : (μ.map (g.1 *ᵥ ·)).restrict {x | real x ≠ 0} = (μ.restrict {x | real x ≠ 0}).map (g.1 *ᵥ ·) := by
  rw [(measurableEmbedding_mulVec g).restrict_map]; congr 2; ext x; exact (real_mulVec_eq_zero g).not

theorem tail_smul : tail (g • c) = (tail c).map (g.1 *ᵥ ·) := by
  rw [tail, tail, ← restrict_map_off, edge_smul, Radii.early, Radii.early, Measure.map_sum (continuous_mulVec _).aemeasurable]; simp only [green_smul]

theorem middle_smul : middle (g • c) = (middle c).map (g.1 *ᵥ ·) := by simp [middle, green_smul]

theorem tail_mirror_smul : tail (g • c).mirror = ENNReal.ofReal (absDet g)⁻¹ • (tail c.mirror).map ((dualGL g).1 *ᵥ ·) := by
  rw [← tail_smul, tail, tail, ← Measure.restrict_smul, edge_smul, edge_mirror_smul]; congr 1
  ext E m; simp only [Radii.early, green_mirror_smul, Measure.smul_apply, Measure.sum_apply _ m, smul_eq_mul, ENNReal.tsum_mul_left]

theorem divisor_act (φ) : divisor (g • c) (g • φ) = divisor c φ := by
  simp only [divisor, tail_smul, middle_smul, tail_mirror_smul, integral_smul_measure, integral_map_mulVec, Test.mirror_act, smul_comm (dualGL g)⁻¹ (absDet g),
    inv_smul_smul, ENNReal.toReal_ofReal (inv_pos.2 (absDet_pos g)).le]
  simp [integral_const_mul, (absDet_pos g).ne']

variable {c}

theorem IsProper.smul (h : IsProper c) (g : GL (Fin n) 𝔸) : IsProper (g • c) := by
  refine ⟨by simpa using h.sharp, Radii.BeginsSharp.z_eq_zero (c := (g • c).mirror) ((c.mirror.beginsSharp h.sharp').move (dualGL g) (absDet_pos g⁻¹)), fun t => ?_⟩
  obtain ⟨s, i⟩ := (inTube_iff_inner _).1 t
  exact h.not_atomic ((atomic_smul c g).1 i.1) ((atomic_mirror_smul c g).1 i.mirror.1.1)

theorem IsProper.same (h : IsProper c) (e : Same c c') : IsProper c' :=
  ⟨e.z ▸ h.sharp, e.mirror.z ▸ h.sharp', by rw [c'.inTube_iff (.sym 1), ← e.times (Window.sym 1).mod, ← e.ball, ← c.inTube_iff]; exact h.outside⟩

theorem upto_same (e : Same c c') (A : c.Atomic s) (φ) : c'.upto (c'.radius 1 (c.time 1 s)) φ = c.upto s φ := by
  rw [← c'.before_eq_upto 1 (e.times 1 ▸ A.time_mem 1), ← e.before 1, c.before_eq_upto 1 (A.time_mem 1), A.radius_time 1]

theorem IsProper.upto_edge (h : IsProper c) (e : Same c c') (φ) : c'.upto (edge c') φ = c.upto (edge c) φ := by
  have k := h.same e
  have m {s} (l : s < edge c) : c.time 1 s ∈ c'.times 1 := e.times 1 ▸ (h.atomic_iff.2 l).time_mem 1
  have t : Tendsto (fun s => c'.radius 1 (c.time 1 s)) (𝓝[<] edge c) (𝓝 (edge c')) := by
    refine tendsto_order.2 ⟨fun b l => ?_, fun b l => eventually_nhdsWithin_of_forall fun s a => (k.atomic_iff.1 (c'.atomic_radius (m a))).trans l⟩
    have B := k.atomic_iff.2 l
    obtain ⟨a, A, q⟩ := c.exists_time (e.times 1 ▸ B.time_mem 1)
    filter_upwards [Ioo_mem_nhdsLT (h.atomic_iff.1 A)] with s o
    rw [← B.radius_time 1]
    exact c'.strictMonoOn_radius 1 (B.time_mem 1) (m o.2) (q ▸ (c.timed 1).mono A (h.atomic_iff.2 o.2) o.1)
  exact tendsto_nhds_unique_of_eventuallyEq (((c'.continuous_upto φ).tendsto _).comp t) (((c.continuous_upto φ).tendsto _).mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall fun s l => upto_same e (h.atomic_iff.2 l) φ)

theorem IsProper.tail_same (h : IsProper c) (e : Same c c') : tail c' = tail c := by
  suffices ∀ {c c' : Chain n}, IsProper c → Same c c' → c.fwd.early (edge c) ≤ c'.fwd.early (edge c') by
    rw [tail, tail, le_antisymm (this h e) (this (h.same e) e.symm)]
  intro c c' h e
  refine Measure.le_iff.2 fun E m => le_of_tendsto (tendsto_early c _ m) ((eventually_lt_atBot (edge c)).mono fun a l => ?_)
  have A := h.atomic_iff.2 l
  rw [(c.fwd.integrates a (edge c)).ext (c'.fwd.integrates (c'.radius 1 (c.time 1 a)) (edge c')) fun φ => by
    rw [← c.upto_sub l.le, ← c'.upto_sub ((h.same e).atomic_iff.1 (c'.atomic_radius (e.times 1 ▸ A.time_mem 1))).le, upto_same e A, h.upto_edge e]]
  exact c'.fwd.green_le_early le_rfl E

theorem IsProper.middle_same (h : IsProper c) (e : Same c c') : middle c' = middle c :=
  (c'.fwd.integrates _ _).ext (c.fwd.integrates _ _) fun φ => by
    have a := c.upto_add_mirror (-edge c.mirror) φ
    have b := c'.upto_add_mirror (-edge c'.mirror) φ
    rw [neg_neg] at a b
    rw [h.mirror.upto_edge e.mirror, ← e.G] at b
    rw [middle, ← c.upto_sub h.edge_le, ← c'.upto_sub (h.same e).edge_le, h.upto_edge e]; linarith

theorem IsProper.divisor_same (h : IsProper c) (e : Same c c') : divisor c' = divisor c := by
  ext φ; rw [divisor, h.tail_same e, h.middle_same e, h.mirror.tail_same e.mirror]; rfl

theorem IsProper.period_same (h : IsProper c) (e : Same c c') : period c' = period c := by
  ext φ; rw [period, h.tail_same e, h.upto_edge e]; rfl

def IsRational (μ : Measure (Fin n → 𝔸)) : Prop := ∀ k : ℚ, k ≠ 0 → μ.map (k • ·) = μ

theorem same_scalar (c : Chain n) {k : ℚ} (z : k ≠ 0) : Same c ((scalarGL z : GL (Fin n) 𝔸) • c) := ⟨G_eq_of_val <| by
  ext φ; rw [smul_val]; simp [scalarGL_smul, c.G_shrink z, φ.apply_zero, φ.integral_eq]⟩

theorem IsProper.rational_tail (h : IsProper c) : IsRational (tail c) := fun k z => by
  simpa only [tail_smul, scalarGL_mulVec] using h.tail_same (same_scalar c z)

theorem IsProper.rational_middle (h : IsProper c) : IsRational (middle c) := fun k z => by
  simpa only [middle_smul, scalarGL_mulVec] using h.middle_same (same_scalar c z)

theorem IsRational.integral_shrink {μ : Measure (Fin n → 𝔸)} (h : IsRational μ) {k : ℚ} (z : k ≠ 0) (φ) : ∫ x, shrink k φ x ∂μ = ∫ x, φ x ∂μ := by
  rw [← scalarGL_smul z, ← integral_map_mulVec]; simp only [scalarGL_mulVec, h k z]

theorem IsProper.divisor_mirror (h : IsProper c) (φ) : divisor c.mirror φ = divisor c (Test.mirror φ) := by
  have e : ∫ x, Test.mirror (Test.mirror φ) x ∂tail c.mirror = ∫ x, φ x ∂tail c.mirror := by
    have m (x) : φ (-x) = shrink (-1) φ x := by simp [shrink_apply]
    simp only [Test.mirror_mirror, m]
    rw [integral_div, integral_add (h.mirror.integrates _) (h.mirror.integrates _), h.mirror.rational_tail.integral_shrink (by simp)]; ring
  rw [divisor, divisor, e, (isTransform_middle c).eq, Chain.mirror_mirror]; ring

variable [HasField n]

def IsInvariant (μ : Measure (Fin n → 𝔸)) : Prop := ∀ a, μ.map ((multGL n a).1 *ᵥ ·) = μ

theorem IsProper.invariant_tail (h : IsProper c) (f : c.IsFixed) : IsInvariant (tail c) := fun a => by
  rw [← tail_smul, h.tail_same (f.same a).symm]

theorem IsProper.invariant_middle (h : IsProper c) (f : c.IsFixed) : IsInvariant (middle c) := fun a => by
  rw [← middle_smul, h.middle_same (f.same a).symm]

protected theorem IsProper.isProper_fmirror (h : IsProper c) : IsProper c.fieldMirror := h.mirror.smul _

end FormsAsCovers.Blur.Hodge
