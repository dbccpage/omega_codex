import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Bands.Main

noncomputable section
namespace FormsAsCovers.Summit.Prime.Strong.Cancel
open Grand Grand.𝔸 Grand.Chain Set MeasureTheory Filter FormsAsCovers.Tube FormsAsCovers.Graph FormsAsCovers.Graph.GraphBandOrders

variable {d N : ℕ} {c : Chain d} {s t σ : ℝ} {x : Fin d → 𝔸} {φ : Test (Fin d) ℝ}

def IsPlain (c : Chain d) : Prop := ∀ N : ℕ, N ≠ 0 → c.anomaly N = 0

open Classical in
theorem origin_eq (r : real x = 0) : origin d x = if finite x ∈ lattice (Fin d) 1 then 1 else 0 := by
  split_ifs with m
  exacts [(origin_congr (y := 0) (by simp [r]) (by simpa)).trans origin_zero, by_contra fun ne => m (by simpa using (origin d).hasLevel.support ne)]

theorem mem_mirror (z : c.z = 0) (A : c.Atomic s) (p : x ∈ perp (c.fwd.stab s)) : x ∈ c.mirror.fwd.stab (-s) := by
  refine (mem_stab_iff_upto _).2 fun φ => ?_
  have k (ξ) (m : ξ ∈ c.fwd.stab s) : Test.mirror (Test.translate x φ - φ) ξ = 0 := by
    have e : Test.toComplex (Test.translate x φ) = Test.translate x (Test.toComplex φ) := rfl
    rw [map_sub, Test.sub_apply, Test.mirror_apply, Test.mirror_apply, e, Test.transform_translate, Test.modulate_apply]
    have := p ξ m; have back := p _ (neg_mem m)
    rw [dotProduct_neg] at back
    simp [dotProduct_comm ξ, this, back]
  rw [← upto_add_mirror _ (-s), mirror_mirror, neg_neg, left_eq_add, c.upto_of_zero (k 0 (zero_mem _))]
  have := ae_early z (A.time_mem 1)
  rw [A.radius_time 1, A.group_time 1] at this
  exact integral_eq_zero_of_ae (this.mono k)

theorem green_eq (c : Chain d) (zero : φ 0 = 0 ∧ ∫ x, φ x = 0) : c.G φ = (∫ t, c.mass 1 t φ) + c.late φ := by
  obtain ⟨τ, m⟩ := c.nonempty_times 1
  have i := c.integrableOn_Iic 1 m φ
  rw [c.G_eq 1 τ zero.2, before]
  simp only [zero.1, sub_zero, zero_mul, zero_add] at i ⊢
  rw [intervalIntegral.integral_Iic_add_Ioi i (c.integrableOn_Ioi 1 τ zero.2)]

namespace IsPlain
variable (k : IsPlain c)
include k

theorem sharp : c.z = 0 := by simp [Chain.z, show c.anomaly 2 = 0 from k 2 two_ne_zero]

theorem scale_eq (ne : N ≠ 0) (A : c.Atomic s) : c.fwd.scale N s = s := by
  have h := c.beginsSharp k.sharp; have ne' : (N : ℚ) ≠ 0 := mod_cast ne
  obtain ⟨e, time⟩ := h.exists_time_eq 1
  obtain ⟨a, l, early, narrow⟩ := ((eventually_le_atBot s).and ((eventually_le_atBot e).and (c.eventually_mem_box hasCompactSupport_origin ne'))).exists
  have B := A.mono l; have less := h.scale_le B ne
  have more {x} (i : x ∈ box (ι := Fin d) 0 1) : (N : ℚ) • x ∈ box 0 1 := by
    rw [mem_box_zero] at i ⊢; exact ⟨by simp [i.1], by rw [Nat.cast_smul_eq_nsmul, map_nsmul]; exact nsmul_mem i.2 _⟩
  have same : c.upto a (shrink N (origin d) - origin d) = 0 := by
    have := ae_early k.sharp (B.time_mem 1)
    rw [B.radius_time 1, B.group_time 1] at this
    refine (c.upto_of_zero (by simp [shrink_apply ne']) a).trans (integral_eq_zero_of_ae (this.mono fun x m => sub_eq_zero.2 ((shrink_apply ne' ..).trans ?_)))
    by_cases i : x ∈ box 0 1
    · exact origin_congr (by rw [(mem_box_zero.1 i).1, (mem_box_zero.1 (more i)).1]) (iff_of_true (more i).2 i.2)
    refine (image_eq_zero_of_notMem_tsupport (f := origin d) fun o => i ?_).trans (image_eq_zero_of_notMem_tsupport (f := origin d) fun o => i ((narrow x m o).imp_right (lattice_le_one ·))).symm
    simpa [mem_box_zero, ne, smul_mem_lattice_iff ne'] using narrow _ (Nat.cast_smul_eq_nsmul ℚ N x ▸ nsmul_mem m N) o
  have first : c.fwd.scale N a = a := (h.timed 1).mono.injOn (B.mono less) B <| by
    simpa [time _ (less.trans early) _ le_rfl (B.mono less), time a early a le_rfl B, c.fwd.eq_zero le_rfl, c.upto_shrink ne', k N ne, sub_eq_zero] using same
  have C := A.mono (h.scale_le A ne)
  refine (h.scale_le A ne).antisymm (((h.timed 1).mono.le_iff_le A C).1 ((sub_le_sub_iff_right (c.time 1 a)).1 ?_))
  rw [h.time_sub 1 A l, h.time_sub 1 C (first.ge.trans ((c.fwd.scale N).monotone l))]
  refine ENNReal.toReal_mono (isCompact_box ..).measure_ne_top ?_
  conv_rhs => rw [← first, ← c.fwd.map_smul ne', Measure.map_apply (continuous_const_smul _).measurable (isCompact_box ..).measurableSet]
  exact measure_mono fun _ => more

theorem eq_zero (A : c.Atomic s) (m : x ∈ c.fwd.stab s) (r : real x = 0) : x = 0 := by
  obtain ⟨⟨D, z, i⟩, b, g, B⟩ := And.intro (divisible_ne_zero.and (eventually_mem_lattice (finite x))).exists A.exists_gt
  refine funext fun j => Prod.ext congr($r j) (eq_zero_of_multiples fun N ne => ?_)
  have both := mul_ne_zero ne z
  have := mem_lattice_of_map both ((c.beginsSharp k.sharp).box_ne_zero B g (by simpa)) (by rw [c.fwd.map_smul (mod_cast both), k.scale_eq both A, k.scale_eq both B])
    (m s b le_rfl) (mem_box_zero.2 ⟨r, i⟩)
  rw [Nat.cast_mul, mul_inv_cancel_right₀ (mod_cast z)] at this
  exact this j trivial

theorem inj (m : t ∈ c.times 1) : InjOn real (c.group 1 t : Set (Fin d → 𝔸)) := fun x a y b e =>
  sub_eq_zero.1 (k.eq_zero (c.atomic_radius m) (c.group_of_mem m ▸ sub_mem a b) (by rw [map_sub, e, sub_self]))

variable [NeZero d] (h : Turns c)
include h

theorem mass_zero (off : ∀ σ, t ∉ timesAt c σ) (zero : φ 0 = 0) : c.mass 1 t φ = 0 := by
  by_cases m : t ∈ c.times 1; swap; · exact c.mass_of_notMem 1 m φ
  refine (c.mass_apply ..).trans (integral_eq_zero_of_ae ((c.ae_mem_group 1 k.sharp t).mono fun x i => (congrArg φ (k.inj m i (zero_mem _) ?_)).trans zero))
  obtain ⟨D, z, small⟩ := (divisible_ne_zero.and (eventually_mem_lattice (finite x))).exists
  have : real ((D : ℚ) • x) ∈ points c t := ⟨_, Nat.cast_smul_eq_nsmul ℚ D x ▸ nsmul_mem i D, rfl, by rwa [map_smul, smul_mem_lattice_iff (mod_cast z), mul_one]⟩
  simpa [show points c t = ⊥ from by_contra fun ne => (h.lattice k.sharp m ne).elim fun σ k => off σ k.choose_spec.1, z] using this

theorem green_zero (back : IsPlain c.mirror) (line : HasRealLine c.core) (off : ∀ σ, densityTime c σ = 0) (zero : φ 0 = 0 ∧ ∫ x, φ x = 0) : c.G φ = 0 := by
  have pos {φ : Test (Fin d) ℝ} (zero : φ 0 = 0 ∧ ∫ x, φ x = 0) (p : ∀ ξ, real ξ = 0 → 0 ≤ Test.mirror φ ξ) : 0 ≤ c.G φ := by
    simpa [green_eq c zero, k.mass_zero h (fun σ m => densityTime_ne_zero.2 ⟨_, m⟩ (off σ)) zero.1] using c.tailPart_nonneg zero.2 fun ξ m => p ξ (h.perp_real line m)
  suffices key : ∀ {φ : Test (Fin d) ℝ}, φ 0 = 0 ∧ ∫ x, φ x = 0 → 0 ≤ c.G φ from le_antisymm (by simpa using key (φ := -φ) (by simpa [integral_neg] using zero)) (key zero)
  intro φ zero
  have level := (Test.mirror φ).hasLevel; have ne := (Test.mirror φ).level_ne_zero
  generalize (Test.mirror φ).level = D at level ne
  have z : (D : ℚ) ≠ 0 := mod_cast ne; have z' := inv_ne_zero z
  refine (pos (φ := φ + (Test.mirror φ).seminorm 0 • Test.mirror (shrink D (origin d) - shrink (D : ℚ)⁻¹ (origin d))) ⟨?_, ?_⟩ fun ξ r => ?_).trans_eq ?_
  · simp [zero.1, integral_shrink z, integral_shrink z']
  · rw [← Test.mirror_apply_zero]; simp only [map_add, map_smul, map_sub, Test.add_apply, Test.smul_apply, Test.sub_apply]; simp [zero.2, shrink_apply z, shrink_apply z']
  · have bound := neg_le_of_abs_le ((Test.mirror φ).norm_le_seminorm 0 ξ)
    simp only [map_add, map_smul, Test.add_apply, Test.smul_apply, Test.mirror_mirror, Test.sub_apply, shrink_apply z, shrink_apply z', smul_neg, origin_neg, add_self_div_two]
    rw [origin_eq (by simp [r]), origin_eq (by simp [r])]
    split_ifs with a b b <;> rw [LinearMap.map_smul finite, smul_mem_lattice_iff (by assumption), mul_one] at a b <;> rw [inv_inv] at b
    · simp [level.periodic (y := 0) r (by simpa), zero.2]
    · simpa [neg_le_iff_add_nonneg] using bound
    · exact absurd (lattice_le (D * D) (by simp [ne]) b) a
    simp [not_not.1 (mt level.support a)]
  rw [map_add, map_smul, ← mirror_G, map_sub, ← anomaly, ← anomaly, anomaly_inv, back D ne]; simp

theorem exists_orbit (back : IsPlain c.mirror) (on : densityTime c σ ≠ 0) (only : ∀ s, densityTime c s ≠ 0 → s = σ) : ∃ t ∈ c.times 1, ∃ (O : Euc (Fin d) ≃ₗᵢ[ℝ] Euc (Fin d)) (x : (Fin d → ℤ) → Fin d → 𝔸),
    (∀ w : Euc (Fin d), (O (WithLp.toLp 2 ((quarter d).mulVec w))).ofLp = (quarter d).mulVec (O w)) ∧
    (∀ v, x v ∈ c.group 1 t ∧ real (x v) = node σ O v ∧ finite (x v) ∈ lattice (Fin d) 1) ∧
    ∀ φ : Test (Fin d) ℝ, φ 0 = 0 ∧ ∫ x, φ x = 0 → (∀ x, φ x ≠ 0 → finite x ∈ lattice (Fin d) 1) → HasSum (φ <| x ·) (c.G φ / densityTime c σ) := by
  obtain ⟨⟨a, b, eq⟩, t, some⟩ := And.intro (exists_Ico c σ) (densityTime_ne_zero.1 on)
  have first : a ∈ timesAt c σ := eq.ge ⟨le_rfl, (eq.le some).1.trans_lt (eq.le some).2⟩
  obtain ⟨s, O, same, all, turn⟩ := h.lattice k.sharp first.2.1 (points_ne_bot first)
  obtain rfl := position_eq first same
  choose x mem using fun v => show node σ O v ∈ points c a from all.ge ⟨v, rfl⟩
  refine ⟨a, first.2.1, O, x, turn, mem, fun φ zero support => ?_⟩
  have inj : Function.Injective x := fun v w e => sub_eq_zero.1 <| by_contra fun ne => by
    have := (mem v).2.1.symm.trans ((congrArg real e).trans (mem w).2.1)
    exact (one_le_norm ne).not_gt (by simp [O.injective (smul_right_injective _ (Real.exp_ne_zero _) this)])
  have sum {t} (m : t ∈ timesAt c σ) : HasSum (φ <| x ·) (c.mass 1 t φ) := by
    have later (v) := c.group_mono 1 (eq.le m).1 (mem v).1; have ae := c.ae_mem_group 1 k.sharp t
    have S := hasSum_integral_iUnion (s := fun v => {x v}) (fun _ => measurableSet_singleton _) (fun _ _ ne => disjoint_singleton.2 (inj.ne ne)) (c.integrable 1 t φ).integrableOn
    rw [setIntegral_eq_integral_of_ae_compl_eq_zero (s := ⋃ v, {x v}) (ae.mono fun y i no => by_contra fun ne => (all.le (points_eq m first ▸ ⟨y, i, rfl, support y ne⟩)).elim fun v e =>
      no (mem_iUnion.2 ⟨v, k.inj m.2.1 i (later v) ((mem v).2.1.trans e).symm⟩)), ← mass_apply] at S
    refine S.congr_fun fun v => ?_
    rw [integral_singleton, ← c.map_add_measure 1 k.sharp (later v), map_measureReal_apply (measurable_const_add _) (measurableSet_singleton _),
      measureReal_congr (s := (x v + ·) ⁻¹' {x v}) (t := box 0 (1 : ℕ)) (ae.mono fun y i => propext ⟨fun e => by rw [add_eq_left.1 e]; exact mem_box_zero.2 (by simp), fun o =>
        add_eq_left.2 (k.inj m.2.1 i (zero_mem _) ((mem_box_zero.1 o).1.trans (map_zero _).symm))⟩), ← c.measure_box 1 k.sharp m.2.1, c.measure_zeroAtom 1 m.2.1, one_smul]
  obtain ⟨r, inner⟩ := c.inTube_iff_inner.1 (inTube_of_mem first)
  rw [green_eq c zero, second_half_eq_zero fun ξ p => by
      rw [back.eq_zero inner.mirror.1.1 (mem_mirror k.sharp inner.1 fun u m => p u (c.group_le_core 1 _ ((inner.1.group_time 1).ge m)))
        (h.perp_real (c.hasRealLine_core (inTube_of_mem first)) p), Test.mirror_apply_zero, zero.2], add_zero,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := timesAt c σ) fun t no => k.mass_zero h (fun s m => no (only s (densityTime_ne_zero.2 ⟨t, m⟩) ▸ m)) zero.1,
    setIntegral_congr_fun (eq ▸ measurableSet_Ico) fun _ m => (sum m).unique (sum first), setIntegral_const]
  exact (mul_div_cancel_left₀ (c.mass 1 a φ) on).symm ▸ sum first

end IsPlain

end FormsAsCovers.Summit.Prime.Strong.Cancel
