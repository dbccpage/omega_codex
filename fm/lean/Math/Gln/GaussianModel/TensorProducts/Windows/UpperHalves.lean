import Gln.GaussianModel.TensorProducts.Windows.Theta
import Gln.GaussianModel.TensorProducts.Windows.TestFunction

noncomputable section
namespace GaussianTensorProducts.Window
open Grand Grand.𝔸 MeasureTheory Filter Topology FormsAsCovers.Boundary Set Real
open Chain.Blocks (decay decay_pos)
open FormsAsCovers.Boundary.Bars (bumpMass)
open scoped RealInnerProductSpace

variable {n j : ℕ} {c : Chain n} {δ ε x s d D top cap η W E : ℝ} {v l : Fin n → Euc (Fin n)} {t : Fin n → Fin n → 𝔸} {i : Fin n} {φ : Test (Fin n) ℝ}
  {ξ : Euc (Fin n)}

theorem Framed.le_real (h : Framed j c δ ε x s d D v l t) {a b} (p : s ≤ a) (le : a ≤ b) (q : b ≤ d) :
    depthRate n * (bumpMass c b - bumpMass c a) ≤ (c.fwd.green a b).real (cell v j) :=
  (exists_le_cell n).choose_spec.2 h.f le_rfl le (h.isFlagBasis.sharp b) (h.born p) fun k l => dual_anti (trace_monotone c q) (h.alive k l)

variable (n) in
theorem exists_mass : ∃ C ≥ 0, ∀ {j c δ ε x s d D η r φ t} {v l : Fin n → Euc (Fin n)} {i} (h : Framed j c δ ε x s d D v l t), Aims c j t i 1 φ →
    (∀ u, φ (-u) = φ u) → 0 ≤ η → (∀ u ∈ integralVectors₃ n, real u ∈ trace c d → u ∉ h.plane → |φ u| ≤ η * decay (n + 1) (real u)) → r ∈ Icc s d → Integral c v j i r →
      |c.upto r φ - c.upto s φ - theta j t φ * (c.fwd.green s r).real (cell v j)| ≤ C * η * (c.fwd.green s r).real (cell v j) := by
  obtain ⟨A, ne, sum⟩ := Chain.Blocks.exists_lintegral_decay_le (Fin n) one_pos 0
  obtain ⟨C, C0, box⟩ := Bars.exists_measure_le (Chain.isCompact_box (ι := Fin n) 1 1)
  have P := pace_pos_of_rank (n := n)
  refine ⟨A.toReal * C / depthRate n, by positivity, fun {j c δ ε x s d D η r φ t v l i} h aims even p small m int => ?_⟩
  have gap := sub_nonneg.2 (Bars.bumpMass_mono c m.1)
  have ae := h.isFlagBasis.sharp r s
  have le : span j t ≤ trace c s := (AddSubgroup.closure_le _).2 (image_subset_iff.2 fun k lt => show _ ∈ trace c s from (h.first k lt).subst (h.born le_rfl k lt))
  rw [c.upto_sub m.1, ← h.fold (G := c.fwd.stab s) (fun _ k => k s r le_rfl) (fun _ k => mem_trace.1 (le k)) aims.1 (c.fwd.integrates s r φ) (ae.mono fun u a b =>
    have z := (h.mem_cell.1 b).2.2
    h.coset aims even z (int _ z (mem_trace.2 ⟨u, a, b.1, (h.sum_co _).symm⟩)).choose_spec),
    ← setIntegral_compl h.isClosed_plane.measurableSet (c.fwd.integrates s r φ)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.le_real le_rfl m.1 m.2) (by positivity))
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ← Real.enorm_eq_ofReal_abs]
  calc _ ≤ ∫⁻ u in integralVectors₃ n, .ofReal η * .ofReal (decay (n + 1) (real u)) ∂c.fwd.green s r := (enorm_integral_le_lintegral_enorm _).trans <| by
        rw [← lintegral_indicator h.isClosed_plane.measurableSet.compl, ← lintegral_indicator Bars.isClopen_integralPoints.1.measurableSet]
        refine lintegral_mono_ae (ae.mono fun u a => indicator_apply_le' (fun no => ?_) (by simp))
        by_cases z : φ u = 0
        · simp [z]
        have k := int_of_ne aims.1 z
        rw [indicator_of_mem (SetLike.mem_coe.2 k), ← ENNReal.ofReal_mul p, Real.enorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal (small u k (trace_monotone c m.2 (mem_trace.2 ⟨u, a, k, rfl⟩)) no)
    _ ≤ .ofReal η * (.ofReal A.toReal * .ofReal (C * (bumpMass c r - bumpMass c s))) := by
        rw [lintegral_const_mul' _ _ (by simp), ENNReal.ofReal_toReal ne]
        gcongr
        simpa only [Fintype.card_fin] using sum ((c.fwd.green s r).restrict (integralVectors₃ n)) (.ofReal (C * (bumpMass c r - bumpMass c s))) fun a => by
          rw [Measure.restrict_apply' Bars.isClopen_integralPoints.1.measurableSet, pow_zero, ENNReal.ofReal_one, mul_one]
          exact (box c (-vec a 0) m.1).trans' (measure_mono fun u k => ⟨by simpa [neg_add_eq_sub] using k.1, by simpa using Bars.mem_integers_iff₂.1 k.2⟩)
    _ = _ := by rw [← ENNReal.ofReal_mul (by simp), ← ENNReal.ofReal_mul p]; congr 1; field_simp

theorem Framed.half (h : Framed j c δ ε x s d D v l t) (o : Over c top) (le : j < n → D ≤ cap) (rank : i < j) (aims : Aims c j t i 1 φ)
    (pos : ∀ ξ, 0 ≤ Test.mirror φ ξ) {θ} (θ0 : 0 ≤ θ) (η0 : 0 ≤ η) (mass : ∀ r ∈ Icc s d, Integral c v j i r →
      |c.upto r φ - c.upto s φ - θ * (c.fwd.green s r).real (cell v j)| ≤ η * (c.fwd.green s r).real (cell v j)) (m : E ∈ Icc 0 D) :
    |min (θ * E) (after c x φ) - θ * min E (closing cap c x j t i)| ≤ η * E := by
  have cont := h.continuous_real c s
  have zero : (c.fwd.green s s).real (cell v j) = 0 := by simp [c.fwd.eq_zero le_rfl]
  obtain ⟨r, ⟨sr, rd⟩, (e : Measure.real _ _ = _)⟩ := intermediate_value_Ico h.lt.le cont.continuousOn (a := s) (show min E (closing cap c x j t i) ∈ _ from
    ⟨zero.trans_le (le_min m.1 closing_nonneg), min_lt_of_left_lt (by linarith [h.long, h.le_real le_rfl h.lt.le le_rfl, h.pos, m.2])⟩)
  have less {a b} (p : s ≤ a) (l : a < b) (q : b ≤ d) : (c.fwd.green s a).real (cell v j) < (c.fwd.green s b).real (cell v j) := by
    linarith [h.real_add (c := c) p l.le, h.le_real p l.le q, mul_pos (pace_pos_of_rank (n := n)) (sub_pos.2 (Bars.strictMono_reparam c l))]
  have upto := c.continuous_upto φ
  have near : |c.upto r φ - c.upto s φ - θ * (c.fwd.green s r).real (cell v j)| ≤ η * (c.fwd.green s r).real (cell v j) := by
    obtain rfl | lt := sr.eq_or_lt
    · simp [zero]
    refine le_of_tendsto_of_tendsto (b := 𝓝[<] r) ((upto.sub continuous_const).sub (cont.const_mul θ)).abs.continuousWithinAt (cont.const_mul η).continuousWithinAt ?_
    filter_upwards [Ioo_mem_nhdsLT lt] with a k
    obtain ⟨p, q⟩ := lt_min_iff.1 ((less k.1.le k.2 rd.le).trans_eq e)
    obtain ⟨b, int, l⟩ := (h.lt_closing (h.simple o s) le measureReal_nonneg (p.trans_le m.2)).1 q
    exact mass a ⟨k.1.le, (k.2.trans rd).le⟩ (int.earlier (le_of_not_ge fun k => l.not_ge (h.real_mono le_rfl k)))
  rw [e] at near
  replace near := abs_le.1 (near.trans (mul_le_mul_of_nonneg_left inf_le_left η0))
  have nonneg := beyond_nonneg (c := c) (r := r) ((Test.mirror_apply_zero _).trans (aims.integral rank)) pos
  rw [beyond_mirror] at nonneg
  rw [h.radius.after (aims.integral rank), abs_le, le_sub_iff_add_le, sub_le_iff_le_add]
  obtain l | l := le_or_gt E (closing cap c x j t i)
  · rw [min_eq_left l] at near ⊢; exact ⟨le_min (by linarith) (by linarith), min_le_of_left_le (by linarith)⟩
  rw [min_eq_right l.le] at near e ⊢
  have : c.G φ = c.upto r φ := tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[>] r) tendsto_const_nhds upto.continuousWithinAt <| by
    filter_upwards [Ioo_mem_nhdsGT rd] with a k
    exact sub_eq_zero.1 (beyond_mirror.symm.trans (h.beyond_closed o aims (sr.trans k.1.le) fun int =>
      ((h.lt_closing (h.simple o s) le closing_nonneg (l.trans_le m.2)).2 ⟨a, int, e ▸ less sr k.1 k.2.le⟩).false))
  exact ⟨le_min (by nlinarith) (by linarith), min_le_of_right_le (by linarith)⟩

theorem aims_probe_of_inner_near (rows : Rows ε j (real <| t ·)) (one : 1 ≤ W) (small : W * ε ≤ (8 * (n + 1) : ℝ)⁻¹)
    (near : ∀ k : Fin n, k < j → |⟪ξ, real (t k)⟫ - if k = i then 1 else 0| ≤ 1 / 2) : Aims c j t i 1 (probe j W ξ) := ⟨level_probe_dvd_one, fun η ne => by
  obtain ⟨m, b⟩ := exists_abs_sub_le_width_of_mirror_probe_ne_zero ne
  refine ⟨m, fun d => (Nat.prime_iff_prime_int.1 c.leg_prime).not_isUnit (isUnit_of_dvd_unit d m.isUnit), fun k lt => ?_⟩
  have a : |(m : ℤ) * ⟪real η, real (t k)⟫ - ⟪ξ, real (t k)⟫| ≤ n * ((8 * (n + 1) : ℝ)⁻¹ * 2) := by
    rw [← real_inner_smul_left, ← inner_sub_left, inner_eq_dot]
    refine abs_sum_le fun e => (abs_mul ..).trans_le ((mul_le_mul_of_nonneg_right (b e) (abs_nonneg _)).trans ?_)
    rw [width, max_eq_left one]; split
    · gcongr; exact (rows k lt).le e
    exact le_trans (by gcongr; exact (rows k lt).high (by omega)) (small.trans (le_mul_of_one_le_right (by positivity) one_le_two))
  replace a := abs_le.1 (a.trans (show _ ≤ (1 / 4 : ℝ) by field_simp; linarith))
  replace b := abs_le.1 (near k lt)
  obtain rfl | rfl := Int.units_eq_one_or m <;> split_ifs at b ⊢ <;> push_cast at a ⊢ <;> exact abs_lt.2 ⟨by linarith, by linarith⟩⟩

variable (n) in
theorem exists_slab_le_div_pow_mul_decay (k : ℕ) : ∃ C ≥ 0, ∀ {j : ℕ} {W : ℝ} {u} (i : Fin n), 0 < W → W < ‖real u‖ ∨ j ≤ i ∧ 1 / 2 < |real u i| →
    firstTestFunction n j W u ≤ C / W ^ k * decay (n + 1) (real u) := by
  obtain ⟨C, C0, h⟩ := exists_pow_mul_slab_le n (k + (n + 1))
  refine ⟨2 ^ k * C, by positivity, fun {j W u} i p far => ?_⟩
  have z : 0 ≤ if j ≤ i.1 then W * |real u i| else 0 := by positivity
  have : (W / 2) ^ k * (1 + ‖real u‖) ^ (n + 1) * firstTestFunction n j W u ≤ C := le_trans (by
    rw [pow_add _ k]; gcongr ?_ ^ _ * ?_ ^ _ * _
    · exact firstTestFunction_nonneg
    · obtain l | ⟨a, b⟩ := far; linarith; rw [ite_eq_left a]; nlinarith [norm_nonneg (real u)]
    linarith) (h j W u i p.le)
  rw [← le_div_iff₀' (by positivity)] at this
  exact this.trans_eq (by rw [decay, div_pow]; field_simp)

variable (n) in
theorem eventually_theta : ∀ᶠ η in 𝓝 0, ∀ {j c δ ε x s d D W ξ t} {v l : Fin n → Euc (Fin n)} {i : Fin n}, Framed j c δ ε x s d D v l t → 0 ≤ W → i < j →
    (∀ k : Fin n, k < j → |⟪ξ, real (t k)⟫ - if k = i then 1 else 0| ≤ η) → 1 ≤ theta j t (probe j W ξ) := by
  classical
  obtain ⟨C, C0, bound⟩ := exists_pow_mul_slab_le n (n + 1 + 1)
  obtain ⟨S, -, sum⟩ := exists_sum_decay n
  filter_upwards [eventually_mul_lt (2 * π * n * skew n * C * S) one_pos] with η small j c δ ε x s d D W ξ t v l i h p rank near
  have η0 := (abs_nonneg _).trans (near i rank)
  have sk := skew_pos (n := n)
  have le (z) : (1 + ‖z‖) * firstTestFunction n j W (vec z 0) ≤ C * decay (n + 1) z := by
    rw [decay, le_mul_inv_iff₀' (by positivity), ← mul_assoc, ← pow_succ]
    exact le_trans (by gcongr ?_ ^ _ * _; exacts [firstTestFunction_nonneg, le_add_of_nonneg_right (by positivity)]) (bound j W _ i p)
  have summable := summable_of_sum_le (fun _ => (decay_pos ..).le) (sum _ h.spaced)
  refine le_trans ?_ (hasSum_le (fun z => ?_) ((hasSum_ite_eq (0 : span j t) (2 : ℝ)).sub (summable.hasSum.mul_left (2 * π * n * skew n * η * C)))
    ((summable.mul_left C).of_norm_bounded fun z => abs_probe_le_slab.trans ((le_mul_of_one_le_left firstTestFunction_nonneg (by simp)).trans (le z))).hasSum)
  · linarith [mul_le_mul_of_nonneg_left (summable.tsum_le_of_sum_le (sum _ h.spaced)) (show 0 ≤ 2 * π * n * skew n * η * C by positivity)]
  obtain ⟨low, int⟩ := h.span_iff.1 z.2
  obtain ⟨m, e⟩ := int i
  have err : |⟪ξ, z.1⟫ - m| ≤ n * (skew n * (1 + ‖z.1‖) * η) := by
    rw [show ⟪ξ, z.1⟫ - m = ∑ k, h.co z k * (⟪ξ, v k⟫ - if k = i then 1 else 0) by simp [mul_sub, ← inner_comb, h.sum_co, e]]
    refine abs_sum_le fun k => (le_or_gt j k).elim (fun l => by rw [low k l, zero_mul, abs_zero]; positivity) fun l => ?_
    rw [abs_mul, h.first k l]; gcongr
    exacts [h.rows.coef_le h.small low (fun e => by rw [h.sum_co]; linarith [abs_le_norm z.1 e]) k, near k l]
  have wave := abs_cos_sub_cos_le (2 * π * ⟪ξ, z.1⟫) (m * (2 * π))
  rw [cos_int_mul_two_pi, mul_comm (m : ℝ), ← mul_sub, abs_mul, abs_of_pos two_pi_pos] at wave
  replace wave := mul_le_mul_of_nonneg_right (abs_le.1 (wave.trans (mul_le_mul_of_nonneg_left err two_pi_pos.le))).1 (firstTestFunction_nonneg (j := j) (W := W) (u := vec z.1 0))
  have first : (if z = 0 then 2 else 0) ≤ firstTestFunction n j W (vec z.1 0) := by split_ifs with e; exacts [by simp [e, firstTestFunction_apply, bell_zero], firstTestFunction_nonneg]
  rw [testFunction_apply_eq_cos_mul, real_vec]
  linarith [mul_le_mul_of_nonneg_left (le z) (show 0 ≤ 2 * π * n * skew n * η by positivity)]

end GaussianTensorProducts.Window
