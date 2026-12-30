import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.FixedSystems.NefClasses

noncomputable section

namespace SteinbergRankThree.Hodge.Variety
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Fixed

variable {Ω : Lin} [Tensor Ω] {V : Variety Ω} {X : Sys Ω} {w : ℝ}

theorem width_pow (h : V.Width X w) (n : ℕ) : V.Width (X ^ n) (n * w) := by
  induction n with
  | zero => simpa using V.width_one
  | succ n ih => simpa [pow_succ, add_mul] using V.width_mul ih h

variable [Complete Ω]

theorem cls_sq_le (x : V.Width X w) : V.cls X ⬝ V.cls X ≤ 32 * w ^ 2 := by
  have h := hasVolume (.of_width x)
  generalize V.cls X ⬝ V.cls X = v at *
  obtain p | p := le_or_gt v 0
  · exact p.trans (by positivity)
  obtain ⟨η, h, n, l⟩ := ((h v p.le (v / 8) (by positivity)).and (Ioc_mem_nhdsGT (show 0 < √(v / 16) by positivity))).exists
  obtain ⟨m, h, z⟩ := (h.and (eventually_gt_atTop 0)).exists
  have u : 0 < η * m := by positivity
  have := V.pads_neBot u
  obtain ⟨_, b⟩ := (V.bound (Λ := m ^ 2 * v) 0 (width_pow x m) u u (half_pos one_pos) (by norm_num) (by positivity)).exists
  obtain ⟨q, h, b, -, k⟩ := (h.and (b.and (V.pad_over u))).exists
  rw [pow_zero, mul_one, ← mul_assoc] at b
  have : (q.1 * X ^ m).hull V.const (q.2 * m ^ 2 * v) / (q.2 * m ^ 2) ≤ (η + 2 * w) ^ 2 + v / 2 :=
    (div_le_iff₀ (by positivity)).2 (b.trans_eq (by push_cast; ring))
  rw [min_self] at h
  linarith [(abs_le.1 h).1, (Real.le_sqrt' n).1 l, sq_nonneg (η - 2 * w)]

variable (V) in
theorem exists_timelike : ∃ X w, V.Width X w ∧ Timelike (V.cls X) :=
  let ⟨X, w, _, x, h, p⟩ := V.exists_big
  ⟨X, w, x, (nef_cls X).timelike (cls_dot_self (.of_width x) h ▸ p)⟩

variable (V) in
theorem exists_norm_cls_le : ∃ C, ∀ X w, V.Width X w → ‖V.cls X‖ ≤ C * w := by
  obtain ⟨Z, u, z, t⟩ := V.exists_timelike
  obtain ⟨C, p, c⟩ := exists_norm_le_dot t
  refine ⟨C * (16 * (u + 1) ^ 2), fun X w x => ge_of_tendsto ((tendsto_id.const_mul _).mono_left (nhdsWithin_le_nhds (s := .Ioi w))) ?_⟩
  filter_upwards [self_mem_nhdsWithin] with s (l : w < s)
  have q := (V.width_nonneg x).trans_lt l
  replace x := V.width_mono x l.le
  have : s * (2 * (V.cls Z ⬝ V.cls X)) ≤ 32 * (s * u + s) ^ 2 := by
    refine le_of_tendsto_of_tendsto ((tendsto_floor q.le).mul_const _) (((((tendsto_floor q.le).mul_const _).add_const _).pow 2).const_mul _) ?_
    filter_upwards [eventually_gt_atTop 0] with n o
    generalize ⌊s * n⌋₊ = j
    have h := cls_sq_le (V.width_mul (width_pow z j) (width_pow x n))
    have : 2 * (V.cls (Z ^ j) ⬝ V.cls (X ^ n)) ≤ 32 * (j * u + n * s) ^ 2 := by
      simp only [cls_mul (.of_width (width_pow z j)) (.of_width (width_pow x n)), add_dot, dot_add] at h
      linarith [cls_dot_nonneg (V := V) (Z ^ j) (Z ^ j), cls_dot_nonneg (V := V) (X ^ n) (X ^ n), dot_comm (V.cls (Z ^ j)) (V.cls (X ^ n))]
    simp only [cls_pow (.of_width z), cls_pow (.of_width x), smul_dot, dot_smul] at this
    field_simp; linarith
  rw [mul_assoc]
  exact (c _ (nef_cls X)).trans (mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left (by dsimp; linarith) q) p.le)

theorem Nef.norm_sub_le {a b : V.Cl} {B δ : ℝ} (x : Nef a) (y : Nef b) (d : 0 ≤ δ) (na : ‖a‖ ≤ B) (nb : ‖b‖ ≤ B) (sa : 1 - δ ≤ a ⬝ a) (sb : 1 - δ ≤ b ⬝ b)
    (h : a ⬝ b ≤ 1 + δ) : ‖a - b‖ ^ 2 ≤ (8 * B ^ 2 + 4) * δ := by
  have p := nef_axis.dot_nonneg x
  have q := nef_axis.dot_nonneg y
  have k := axis_sq_le a b
  have e := dot_self (a - b)
  have l (a : V.Cl) : axis ⬝ a ≤ ‖a‖ := (le_abs_self _).trans (by simpa [norm_axis] using abs_dot_le axis a)
  have : δ * (axis ⬝ a + axis ⬝ b) ^ 2 ≤ δ * (B + B) ^ 2 := by gcongr; exacts [(l a).trans na, (l b).trans nb]
  grw [← sa, ← sb, h] at k
  simp only [dot_sub, sub_dot, dot_comm b a] at e
  linarith

theorem exists_polarisation_of (full : ∀ η > 0, ∀ ε > 0, ∀ᶠ p in V.pads η, (1 - ε) * η ^ 2 ≤ V.cls p.1 ⬝ V.cls p.1)
    (tight : ∀ η > 0, ∀ η' > 0, ∀ ε > 0, ∀ᶠ q in V.pads η', ∀ᶠ p in V.pads η, V.cls (p.1 * q.1) ⬝ V.cls (p.1 * q.1) ≤ (η + η') ^ 2 + ε) :
      ∃ H, Nef H ∧ H ⬝ H = 1 ∧ ∀ η > 0, Tendsto (fun p => V.cls p.1) (V.pads η) (𝓝 (η • H)) := by
  obtain ⟨C, c⟩ := V.exists_norm_cls_le
  obtain ⟨D, w⟩ := V.pad_width
  have := V.pads_neBot one_pos
  have cross {η δ} (n : 0 < η) (d : 0 < δ) : ∀ᶠ q in V.pads η, ∀ᶠ p in V.pads 1, V.cls p.1 ⬝ V.cls q.1 ≤ η * (1 + δ) := by
    obtain ⟨ε, e, l⟩ := exists_pos_mul_lt (mul_pos n d) (1 + η ^ 2 / 2)
    filter_upwards [tight 1 one_pos η n ε e, full η n ε e, w η n] with q t b y
    filter_upwards [t, full 1 one_pos ε e, w 1 one_pos] with p t a x
    simp only [cls_mul (.of_width x.1) (.of_width y.1), add_dot, dot_add, dot_comm (V.cls q.1) (V.cls p.1)] at t
    linarith
  have near {η ε} (n : 0 < η) (e : 0 < ε) : ∀ᶠ q in V.pads η, ∀ᶠ p in V.pads 1, dist (V.cls p.1) (η⁻¹ • V.cls q.1) ≤ ε := by
    obtain ⟨δ, d, l⟩ := exists_pos_mul_lt (pow_pos e 2) (8 * (C * D) ^ 2 + 4)
    filter_upwards [cross n d, full η n δ d, w η n] with q t b y
    filter_upwards [t, full 1 one_pos δ d, w 1 one_pos] with p t a x
    rw [dist_eq_norm, ← abs_norm]
    refine abs_le_of_sq_le_sq (((nef_cls _).norm_sub_le ((nef_cls _).smul (by positivity)) d.le (by simpa using c _ _ x.1) ?_ (by simpa using a) ?_ ?_).trans l.le) e.le
    · rw [norm_smul_of_nonneg (by positivity), inv_mul_le_iff₀ n]; linarith [c _ _ y.1]
    · rw [smul_dot, dot_smul, le_inv_mul_iff₀ n, le_inv_mul_iff₀ n]; linarith
    · rwa [dot_smul, inv_mul_le_iff₀ n]
  obtain ⟨H, t⟩ := cauchy_map_iff_exists_tendsto.1 (show Cauchy ((V.pads 1).map fun p => V.cls p.1) from Metric.cauchy_iff.2 ⟨inferInstance, fun ε e => by
    obtain ⟨q, h⟩ := (near one_pos (show 0 < ε / 3 by positivity)).exists
    exact ⟨Metric.closedBall _ _, h, fun a x b y => (dist_triangle_right ..).trans_lt ((add_le_add (α := ℝ) x y).trans_lt (by linarith))⟩⟩)
  refine ⟨H, isClosed_nef.mem_of_tendsto t (.of_forall fun _ => nef_cls _), le_antisymm ?_ ?_, fun η n => ?_⟩
  · have k (a) {b} := (isClosed_le ((continuous_const (y := a)).hodgeDot continuous_id) (continuous_const (y := b))).mem_of_tendsto t
    refine le_of_forall_pos_le_add fun δ d => k H ((cross one_pos d).mono fun q h => ?_)
    exact (dot_comm ..).trans_le (k _ (h.mono fun p h => by simpa [dot_comm] using h))
  · exact le_of_forall_pos_le_add fun δ d => (isClosed_le continuous_const (by fun_prop : Continuous fun a : V.Cl => a ⬝ a + δ)).mem_of_tendsto t
      ((full 1 one_pos δ d).mono (by simp))
  · have : Tendsto (fun p => η⁻¹ • V.cls p.1) (V.pads η) (𝓝 H) := Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε e =>
      (near n e).mono fun q h => Metric.mem_closedBall_comm.1 (Metric.isClosed_closedBall.mem_of_tendsto t h)
    simpa [n.ne'] using this.const_smul η

end SteinbergRankThree.Hodge.Variety
