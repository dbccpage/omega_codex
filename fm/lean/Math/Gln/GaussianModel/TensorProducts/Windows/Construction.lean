import Gln.GaussianModel.TensorProducts.Windows.UpperHalves

noncomputable section
namespace GaussianTensorProducts.Window
open Grand Grand.𝔸 MeasureTheory Filter Topology FormsAsCovers.Boundary

variable {n j : ℕ} {c : Chain n} {x top δ : ℝ}

theorem Data.From.le_cap {K : Data n} {B : Bumps n δ} (e : K.From B) (p : 0 < K.depth c x top j) :
    K.depth c x top j ≤ top ∧ (j < n → K.depth c x top j ≤ after c x (K.alive (n - 1))) := by
  have t := K.top_pos e.nonneg p
  have mono := K.monotone_depth (c := c) (x := x) t.le e.nonneg
  refine ⟨(mono (le_max_left j n)).trans_eq (K.depth_of_le le_sup_right), fun l => ?_⟩
  have a := mono (show j ≤ n - 1 by omega)
  have b := e.nonneg (c := c) (x := x) (n - 1) (by omega)
  rw [K.depth_of_lt (j := n - 1) (by omega), K.depth_of_le (j := n - 1 + 1) (by omega)] at a
  clear * - a b t p; grind only [max_def, min_def]

variable (n) in
theorem nonempty_windowData : Nonempty (AdmissibleWindowData n) := by
  obtain ⟨δ, small⟩ := exists_small n
  obtain ⟨ρ, p, small⟩ := Metric.eventually_nhds_iff.1 small
  obtain ⟨η, p, lt, tiny, one⟩ := ((eventually_lt_nhds p).and ((eventually_le_nhds (show (0 : ℝ) < (8 * (n + 1) : ℝ)⁻¹ by positivity)).and (eventually_theta n))).exists_gt
  replace small {ε} (a : 0 ≤ ε) (b : ε ≤ η) : Small n δ ε := small (by simpa [abs_of_nonneg a] using b.trans_lt lt) a
  have m := small p.le le_rfl
  have δ1 := m.δ_lt.trans_le (Bars.slack_le' n)
  obtain ⟨B⟩ := nonempty_bumps (n := n) m.δ_pos (by linarith)
  let f (ψ : Fin n → Test (Fin n) ℝ) (k : ℕ) := if h : k < n then (depthRate n / 40) • Test.mirror (ψ ⟨k, h⟩) else 0
  have spec {ψ : Fin n → Test (Fin n) ℝ} (lev : ∀ k, (ψ k).level ∣ 2) (pos : ∀ k ξ, 0 ≤ ψ k ξ) (z : ∀ k, ψ k 0 = 0) (k) :
      (f ψ k).level ∣ 2 ∧ ∫ u, f ψ k u = 0 ∧ ∀ ξ, 0 ≤ Test.mirror (f ψ k) ξ := by
    dsimp only [f]; split
    swap; simp
    rw [← LinearMap.map_smul, Test.integral_mirror]
    have a (k ξ) : 0 ≤ ((depthRate n / 40) • ψ k) ξ := mul_nonneg (div_nonneg pace_pos_of_rank.le (by simp)) (pos k ξ)
    exact ⟨(Test.level_mirror_dvd _).trans ((Test.level_smul_dvd ..).trans (lev _)), by simp [z], fun ξ => by
      rw [Test.mirror_mirror]; exact div_nonneg (add_nonneg (a ..) (a ..)) two_pos.le⟩
  let K : Data n := ⟨η, f B.ψ, f B.χ, fun j W ξ => probe j W ξ, fun c x => closing (after c x (f B.ψ (n - 1))) c x⟩
  have e : K.From B := fun k => by simp [K, f]
  have short {ε} {w : Euc (Fin n)} (l : ε * ‖w‖ ≤ η) : n * (skew n * ‖w‖ * ε) ≤ 1 / 10 := by
    have s := skew_pos (n := n)
    linarith [m.skew, mul_le_mul_of_nonneg_left l (show 0 ≤ n * skew n by positivity), show 0 ≤ (n ^ 2 + n + 1) * skew n * η by positivity]
  refine ⟨K, p, spec (B.ψ_spec · |>.1) (B.ψ_spec · |>.2.1) (B.ψ_zero (by linarith)), spec (B.χ_spec · |>.1) (B.χ_spec · |>.2.1) B.χ_zero,
    fun _ _ _ _ => ⟨level_probe_dvd_one, fun _ => mirror_testFunction_nonneg⟩, fun _ => integral_testFunction, gauge_windowTest_le n, fun k => ?_, fun h => ?_, fun h l k a b => ?_,
    fun _ _ _ _ _ => closing_nonneg, fun h => ?_, fun h => ?_, fun k => ?_, ?_⟩
  · obtain ⟨C, -, h⟩ := exists_pow_mul_slab_le n k
    exact ⟨C, fun j W ξ u i l => (mul_le_mul_of_nonneg_left abs_probe_le_slab (by positivity)).trans (h j W u i (by positivity))⟩
  · obtain ⟨v, l, s, d, F⟩ := h.exists_framed e (small h.nonneg h.small)
    exact ⟨F.radius.time (F.simple h.legs s) ▸ (F.simple h.legs s).time_mem 1, F.simple h.legs⟩
  · obtain ⟨v, _, s, d, F⟩ := h.exists_framed e (small h.nonneg h.small)
    exact F.mem_span h.cut l k (short a) fun i l => (b i l).trans (by norm_num)
  · obtain ⟨v, l, s, d, F⟩ := h.exists_framed e (small h.nonneg h.small)
    exact F.exists_closing h.cut (F.simple h.legs s) (e.le_cap h.pos).2 h.pos
  · obtain ⟨v, l, s, d, F⟩ := h.exists_framed e (small h.nonneg h.small)
    exact F.twice h.legs h.cut (e.le_cap h.pos).2 (e.le_cap h.pos).1
  · obtain ⟨C, C0, mass⟩ := exists_mass n
    obtain ⟨S, S0, far⟩ := exists_slab_le_div_pow_mul_decay n k
    refine ⟨C * S, fun {c x top ε j t W ξ i} h two (le : _ ≤ η) rank near => ?_⟩
    obtain ⟨v, l, s, d, F⟩ := h.exists_framed e (small h.nonneg h.small)
    have θ := one (W := W) F (by positivity) rank near
    have wide : ε * W ≤ η := le.trans' (mul_le_mul_of_nonneg_left (by nlinarith) h.nonneg)
    have aims := aims_probe_of_inner_near (c := c) (W := W) (h.patch.rows F.small) (by linarith) (by linarith) fun k l =>
      (near k l).trans (tiny.trans (by rw [one_div]; gcongr; linarith [n.cast_nonneg (α := ℝ)]))
    rw [mul_div_assoc]
    refine ⟨θ, fun D => F.half h.legs (e.le_cap h.pos).2 rank aims (fun _ => mirror_testFunction_nonneg) (zero_le_one.trans θ) (by positivity) fun r =>
      mass F aims (Test.mirror_neg _) (by positivity) fun u int mem no => abs_probe_le_slab.trans ?_⟩
    by_contra big
    have b (i) := not_or.1 (mt (far (u := u) i (by positivity)) big)
    exact no ⟨int, F.low mem (short ((mul_le_mul_of_nonneg_left (not_lt.1 (b i).1) h.nonneg).trans wide)) fun i l =>
      (not_lt.1 (not_and.1 (b i).2 l)).trans (by norm_num)⟩
  obtain ⟨k, C, h⟩ := e.descend
  exact ⟨k, C, fun {c x top ε j t φ N} deep lev aims => h (i := ⟨j, deep.rank⟩) deep (small deep.nonneg deep.small)
    ⟨lev, by simpa only [Nat.lt_succ_iff, Fin.ext_iff] using aims⟩⟩

theorem over_of_factors {I P : Type} {n : I → ℕ} [Factors I n P] (i : I) {p : P} {q : ℕ} {σ : ℝ} (g : GL (Fin (n i)) 𝔸) (h : 0 < zp q p) (odd : zp 2 p = 0)
    (pos : 0 < top) (le : top ≤ tau p σ) (near : |σ - position g| ≤ 1 / 2) : Over (g⁻¹ • chain i p) top := by
  obtain ⟨q, pr, a, b⟩ := (dwell_cases (pos.trans_le le).ne').resolve_right fun no => h.ne' <| by
    clear h
    have zero : zp 0 p = 0 := by simp [Chain.zp, Chain.anomaly, Chain.shrink]
    induction q using Nat.recOnMul with
    | zero => exact zero
    | one => exact (det p).fibreWeight_eq_zero (det p).leg_prime.not_dvd_one
    | prime q pr => exact (no.1 q pr).1
    | mul a b x y => exact (eq_or_ne (a * b) 0).elim (· ▸ zero) fun ne => (FormsAsCovers.Tube.zParameter_mul (isFinite_of_dwell (pos.trans_le le).ne').1 ne).trans (by linarith)
  have inv : position g⁻¹ = -position g := by simp [position]
  have e : (g⁻¹ • chain i p).mirror.zp q = Real.exp (-position g) * zp' q p := by simp [smul_mirror_fibreAt, position, Real.exp_log (absDet_pos g)]
  obtain ⟨⟨s, x⟩, y, z⟩ := isProgression_dwell pr a b
  refine ⟨(Factors.whole i p).smul _, by simpa, q, fun σ => tau p (σ + position g), σ - position g, pr, by simpa, by rw [e]; exact mul_pos (Real.exp_pos _) b, ?_,
    by simpa only [inv, sub_neg_eq_add] using (Factors.obeys i a).smul g⁻¹, near, by simpa⟩
  rw [e, Chain.smul_fibreWeight, chain_fibreAt]
  exact ⟨⟨s - position g, fun σ => (x _).trans (exists_congr fun _ => by constructor <;> intro <;> linarith)⟩,
    fun {σ} => by simpa only [neg_add, Real.exp_add, mul_assoc] using y (σ := σ + position g),
    fun {σ} => by simpa only [neg_add, Real.exp_add, mul_assoc] using z (σ := σ + position g)⟩

end GaussianTensorProducts.Window
