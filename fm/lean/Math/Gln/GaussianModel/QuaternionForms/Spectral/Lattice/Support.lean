import Gln.GaussianModel.QuaternionForms.Spectral.Lattice.Measure
import Gln.GaussianModel.QuaternionForms.Spectral.Lattice.Adjoin
import Gln.GaussianModel.QuaternionForms.ValuedField.ConvergenceInMeasure.Results

namespace QuaternionForms.Act
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory
open scoped ENNReal

variable {E R : Type} [VField E] [NRing R] {ρ : Act R (𝒪 E)} {x : Pt R} {a b : R} {s s' : ℝ} {f : E} {u : Pt R → ℝ}

theorem integrable_measure (c : Continuous u) : Integrable u ρ.measure := c.integrable_of_hasCompactSupport (.of_compactSpace u)

theorem integral_sub_lenTo_le (p : a ⫫ ρ) (q : 0 ≤ s) : ∫ x, (s - x.lenTo s a) ∂ρ.measure ≤ s - lenTo s (ρ a : E) := by
  grw [integral_sub (by simp) (integrable_measure (by fun_prop)), ← lenTo_pad_le p, lenTo_pad q]
  simp [Measure.real, measure_univ]; linarith

theorem integral_rank_le (p : a ⫫ ρ) : ∫ x : Pt R, ‖x a‖ ∂ρ.measure ≤ ‖(ρ a : E)‖ := by
  have o := eventually_gt_atTop (0 : ℝ)
  have t {E : Type} [VField E] (a : E) : Tendsto (fun s => (s - lenTo s a) / s) atTop (𝓝 ‖a‖) :=
    .congr' (o.mono fun s p => one_sub_div p.ne') (by simpa using (tendsto_lenTo_div_atTop a).const_sub 1)
  refine le_of_tendsto_of_tendsto (tendsto_integral_filter_of_dominated_convergence (F := fun s (x : Pt R) => (s - x.lenTo s a) / s) (fun _ => 1)
    (.of_forall fun _ => Continuous.aestronglyMeasurable (by fun_prop)) (o.mono fun s p => .of_forall fun x => ?_) (by simp)
    (.of_forall fun x => by simpa using t (x a))) (t _) (o.mono fun s q => ?_)
  · rw [Real.norm_of_nonneg (div_nonneg (sub_nonneg.2 (x.lenTo_le p.le a)) p.le), div_le_one p]; simp
  · dsimp only; grw [integral_div, integral_sub_lenTo_le p q.le]

theorem eq_of_support (m : x ∈ ρ.measure.support) (p : a ⫫ ρ) (q : b ⫫ ρ) (e : ρ a = ρ b) : x.hom a = x.hom b := by
  obtain ⟨H, k⟩ := exists_envelope (p.prod q).symm
  obtain ⟨x, -, rfl⟩ := H.agrees.exists_support m
  rw [H.apply a (by apart!), H.apply b (by apart!)] at e
  simp [H.injective e]

theorem v_le_of_support (m : x ∈ ρ.measure.support) (p : a ⫫ ρ) : v (ρ a : E) ≤ v (x a) := by
  refine EReal.ge_of_forall_gt_iff_ge.1 fun s l => ?_
  obtain q | q := le_or_gt s 0
  · exact le_trans (mod_cast q) (𝒪.v_nonneg _)
  have n (x : Pt R) := sub_nonneg.2 (x.lenTo_le q.le a)
  have := integral_sub_lenTo_le p q.le
  rw [lenTo_eq_self q.le l.le, sub_self] at this
  have : s - x.lenTo s a = 0 := Measure.support_subset_of_isClosed (isClosed_eq (by fun_prop) continuous_zero)
    ((integral_eq_zero_iff_of_nonneg n (integrable_measure (by fun_prop))).1 (this.antisymm (integral_nonneg n))) m
  rw [le_v_iff_lenTo q, Pt.lenTo_hom]; linarith

theorem dvd_of_support [HasConst R] (m : x ∈ ρ.measure.support) (p : a ⫫ ρ) (q : b ⫫ ρ) (u : IsUnit (ρ.pad b : E)) (d : ρ b ∣ ρ a) :
    x.hom b ∣ x.hom a := by
  obtain ⟨c, l, e⟩ : ∃ c, ρ 1 * c = c ∧ ρ.pad b * c = ρ a := let ⟨c, e⟩ := d; ⟨ρ 1 * c, by simp [← mul_assoc, e]⟩
  have i {c d} (h : ρ.pad b * c = ρ.pad b * d) : c = d := 𝒪.ext (u.mul_left_cancel (congrArg 𝒪.val h))
  obtain ⟨Q, _, χ, φ, t, j, k, w, -, rfl⟩ := ρ.exists_adjoin (a := ![a, b]) (pi_apart.2 (by simp [p, q])) l
    (fun g h k => i (by
      have ⟨x, y⟩ : g • a = a ∧ g • b = b := ⟨congrFun k 0, congrFun k 1⟩
      simpa only [smul_mul', ← smul_pad, ← smul_apply_smul, h, x, y, e] using (smul_mul' g _ _).symm.trans (congrArg (g • ·) e)))
    fun t h k => i (by
      have : Commute t (ρ.pad b) := (k 1).add_right ((Commute.one_right t).sub_right h)
      rw [← this.left_comm, ← mul_assoc _ c, e]; exact k 0)
  obtain ⟨x, -, rfl⟩ := k.exists_support m
  refine (Pt.hom_comap_dvd ..).2 (map_dvd _ ⟨t, j ?_⟩)
  rw [map_mul, k.apply_hom (a := a) (w.apply 0) p, k.apply_hom (a := b) (w.apply 1) q, ← pad_mul_unit (a := b), mul_assoc, l, e]

theorem rks_of_support (m : x ∈ ρ.measure.support) (p : a ⫫ ρ) (e : rks s (ρ.pad a : E) = 1) : rks s (x a) = 1 := by
  have w : Within 0 s (ρ.pad a : E) := within_iff_rks.2 ⟨𝒪.v_nonneg _, e⟩
  refine (rks_le_one ..).antisymm (ge_of_tendsto ((tendsto_rks_right s _).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self))
    (eventually_nhdsWithin_of_forall fun r l => ?_))
  obtain ⟨H, k⟩ := exists_envelope p.symm
  obtain ⟨x, n, rfl⟩ := H.agrees.exists_support m
  obtain ⟨c, t, q⟩ := exists_within_apart E l H.χ
  lift c to 𝒪 E using le_v_of_le t.le w.le_bound
  rw [𝒪.coe_apart_iff] at q
  rw [show ρ.pad a = H.χ.pad (H.φ a) by rw [pad, pad, H.one, H.apply a (by apart)]] at w
  obtain ⟨d, e⟩ := 𝒪.coe_divides.1 (w.divides t.le)
  have := dvd_of_support n (H.ι.apart q) (by apart) w.unit
    ⟨d, by rw [H.base c q, (show c ⫫ H.χ 1 by apart).comm.eq, e, ← mul_assoc, unit_mul_pad]⟩
  simpa [Pt.mem_above.1 (support_subset_above H.base n), t.rks_eq_one] using (𝒪.coe_divides.2 this).rks_le r

theorem within_of_support [ρ.Unital] (m : x ∈ ρ.measure.support) (p : a ⫫ ρ) (w : Within s s' (ρ a : E)) : Within s s' (x a) :=
  within_iff_rks.2 ⟨w.le.trans (v_le_of_support m p), rks_of_support m p (by simpa using w.rks_eq_one le_rfl)⟩

theorem isUnit_of_support (m : x ∈ ρ.measure.support) (p : a ⫫ ρ) (u : IsUnit (ρ.pad a)) : IsUnit (x.hom a) :=
  𝒪.isUnit_iff_within.2 (within_iff_rks.2 ⟨𝒪.v_nonneg _, rks_of_support m p ((𝒪.isUnit_iff_within.1 u).rks_eq_one le_rfl)⟩)

theorem tendsto_integral_lenTo {a : ℕ → R} (p : ∀ n, a n ⫫ ρ) (q : b ⫫ ρ) (t : Tendsto (fun n => ρ (a n)) atTop (𝓝 (ρ b))) (o : 0 ≤ s) :
    Tendsto (fun n => ∫ x, |x.lenTo s (a n) - x.lenTo s b| ∂ρ.measure) atTop (𝓝 0) := by
  have := ((𝒪.tendsto_zero_iff_lenTo.1 (tendsto_sub_nhds_zero_iff.2 t) (s + 1) (by linarith)).const_sub (s + 1)).const_mul s
  rw [sub_self, mul_zero] at this
  refine squeeze_zero (fun _ => by positivity) (fun n => ?_) this
  grw [← map_sub, ← integral_sub_lenTo_le (sub_apart (p n) q) (by linarith), ← integral_const_mul]
  refine integral_mono (integrable_measure (by fun_prop)) (integrable_measure (by fun_prop)) fun x => ?_
  simp only [← Pt.lenTo_hom, map_sub, 𝒪.coe_sub]
  refine (abs_lenTo_sub_le o ..).trans (mul_le_mul_of_nonneg_left ?_ o)
  linarith [lenTo_sub_le o (lt_add_one s).le (x (a n) - x b), lenTo_le o (x (a n) - x b)]

theorem len_of_tendsto {a : ℕ → R} (p : a ⫫ ρ) (t : TendstoM (fun n => (ρ.pad (a n) : E)) atTop f) {L : ℕ → Pt R → ℝ}
    (k : ∀ s : ℕ, ∀ᵐ x ∂ρ.measure, Tendsto (fun n => x.lenTo s (a n)) atTop (𝓝 (L s x))) : len f = ∫⁻ x, ⨆ s, .ofReal (L s x) ∂ρ.measure := by
  lift f to 𝒪 E using t.le_v (by simp)
  rw [← 𝒪.tendsto_iff] at t
  have u : Tendsto (fun n => ρ (a n)) atTop (𝓝 (ρ 1 * f)) := by simpa using t.const_mul (ρ 1)
  obtain ⟨Q, _, χ, φ, b, -, h, w, q, e⟩ := ρ.exists_adjoin (d := ρ 1 * f) p (by simp [← mul_assoc])
    (fun g h k => tendsto_nhds_unique (u.const_smul g) (u.congr fun n => by rw [← smul_apply_smul, h, ← Pi.smul_apply, k]))
    fun c _ k => tendsto_nhds_unique (u.const_mul c) ((u.mul_const c).congr fun n => (k n).symm)
  have i (n) := h.apply_hom (w.apply n) (p.apply n)
  obtain rfl : f = χ.pad b := by rw [pad, e, show χ 1 = ρ 1 by simpa using h.one]; exact tendsto_nhds_unique t (u.add_const _)
  have m := AEMeasurable.iSup fun s => (aemeasurable_of_tendsto_metrizable_ae' (by fun_prop) (k s)).ennreal_ofReal
  rw [h.measure_eq_map] at m k ⊢
  rw [len_pad q, lintegral_map' m (by fun_prop)]
  suffices ∀ s : ℕ, ∀ᵐ x ∂χ.measure, L s (x.comap φ) = x.lenTo s b from lintegral_congr_ae ((ae_all_iff.2 this).mono fun x e => by simp [e, Pt.len])
  intro s
  have z := ENNReal.tendsto_ofReal (tendsto_integral_lenTo (fun n => φ.apart (w.apply n)) q (by simpa only [i, e] using u) s.cast_nonneg)
  have c (n) : Continuous fun x : Pt Q => |x.lenTo s (φ (a n)) - x.lenTo s b| := by fun_prop
  have l := lintegral_liminf_le (μ := χ.measure) (u := atTop) fun n => (c n).measurable.ennreal_ofReal
  simp only [fun n => ofReal_integral_eq_lintegral_ofReal (χ.integrable_measure (c n)) (.of_forall fun _ => abs_nonneg _)] at z
  rw [z.liminf_eq, ENNReal.ofReal_zero, nonpos_iff_eq_zero, lintegral_eq_zero_iff (.liminf fun n => (c n).measurable.ennreal_ofReal)] at l
  filter_upwards [l, ae_of_ae_map (by fun_prop) (k s)] with x l k
  simpa [sub_eq_zero] using (ENNReal.tendsto_ofReal (k.sub_const (x.lenTo s b)).abs).liminf_eq.symm.trans l

end QuaternionForms.Act
