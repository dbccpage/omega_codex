import Gln.GaussianModel.RationalPoints.Construction.Instability.CoolingExistence
import Gln.GaussianModel.RationalPoints.Construction.Instability.Sublinearity
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

noncomputable section
namespace GaussianFoundations.Points.Construction.SlopeInstability
open MeasureTheory Set Filter Topology
open GaussianFoundations.Flag hiding Chain
open scoped ENNReal
variable {α D E : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [AddCommGroup E] [Module ℝ E] {C : α → Prop} {d : α → ℝ} {a b s : α} {v ε : ℝ}

theorem Chain.pair (c : Chain C) (j) : HarderNarasimhanLattice.Pair C (c j) (c (j + 1)) := ⟨c.mem _, c.mem _, c.le_succ j⟩

theorem pieceMeanSquareSlope_add_le_of_max (p : HarderNarasimhanLattice.Pair C a s) (q : HarderNarasimhanLattice.Pair C s b) (m : ∀ x, C x → a ≤ x → x ≤ b → tilt d v x ≤ tilt d v s) :
    pieceMeanSquareSlope C d a s + pieceMeanSquareSlope C d s b ≤ pieceMeanSquareSlope C d a b := by
  simp only [pieceMeanSquareSlope_eq, ← mul_add, ← lintegral_add_left measurable_tail]
  gcongr with u
  have H x (h : C x ∧ a ≤ x ∧ x ≤ s) y (k : C y ∧ s ≤ y ∧ y ≤ b) :
      .ofReal (tilt d u x - tilt d u (if u ≤ 0 then s else a) + (tilt d u y - tilt d u (if u ≤ 0 then b else s))) ≤ tail C d a b u := by
    have A := m x h.1 h.2.1 (h.2.2.trans q.le)
    have B := m y k.1 (p.le.trans k.2.1) k.2.2
    obtain l | l := le_total u v
    · refine le_gain k.1 (p.le.trans k.2.1) k.2.2 ?_
      split_ifs <;> simp only [tilt] at A ⊢ <;> nlinarith [rk_mono h.2.2]
    · refine le_gain h.1 h.2.1 (h.2.2.trans q.le) ?_
      split_ifs <;> simp only [tilt] at B ⊢ <;> nlinarith [rk_mono k.2.1]
  refine ENNReal.biSup_add_biSup_le' ⟨s, p.right, p.le, le_rfl⟩ ⟨s, p.right, le_rfl, q.le⟩ fun x h y k => ?_
  have A := H x h (if u ≤ 0 then b else s) (by split_ifs <;> simp [q.1, q.2, q.3])
  have B := H (if u ≤ 0 then s else a) (by split_ifs <;> simp [p.1, p.2, p.3]) y k
  rw [sub_self] at A B
  obtain l | l := le_total (tilt d u x - tilt d u (if u ≤ 0 then s else a)) 0
  · simpa [ENNReal.ofReal_of_nonpos l] using B
  obtain l' | l' := le_total (tilt d u y - tilt d u (if u ≤ 0 then b else s)) 0
  · simpa [ENNReal.ofReal_of_nonpos l'] using A
  exact ENNReal.ofReal_add l l' ▸ H x h y k

namespace IsClosedDegree
variable (h : IsClosedDegree C d) {l : ℕ → ℝ} {N : ℕ}

def steps (l : ℕ → ℝ) (N : ℕ) (a b : α) (i : ℕ) : α := if i = 0 then a else if N < i then b else h.hn.step a b (l i)

@[simp] theorem steps_zero : h.steps l N a b 0 = a := rfl
@[simp] theorem steps_last : h.steps l N a b (N + 1) = b := by simp [steps]
theorem steps_eq {i} (p : i ≠ 0) (q : i ≤ N) : h.steps l N a b i = h.hn.step a b (l i) := by simp [steps, p, q.not_gt]

variable [CompleteSpace α]

theorem steps_mem (p : HarderNarasimhanLattice.Pair C a b) (i) : C (h.steps l N a b i) ∧ a ≤ h.steps l N a b i ∧ h.steps l N a b i ≤ b := by
  rw [steps]; split_ifs; exacts [⟨p.1, le_rfl, p.3⟩, ⟨p.2, p.3, le_rfl⟩, (h.isGreatest_step p _).1.1]

theorem monotone_steps (p : HarderNarasimhanLattice.Pair C a b) (anti : Antitone l) : Monotone (h.steps l N a b) := fun i j k => by
  have := h.isComplete
  obtain rfl | n := eq_or_ne i 0
  · exact (h.steps_mem p j).2.1
  obtain q | q := lt_or_ge N j
  · exact (h.steps_mem p i).2.2.trans_eq (by simp [steps, q, q.ne_zero])
  rw [h.steps_eq n (k.trans q), h.steps_eq (by omega) q]; exact h.hn.step_anti p (anti k)

theorem splits (c : Chain C) (anti : Antitone l) (N) : c.Splits (fun j => h.steps l N (c j) (c (j + 1))) (N + 1) :=
  ⟨N.succ_pos, fun j => h.monotone_steps (c.pair j) anti, fun j i => (h.steps_mem (c.pair j) i).1, by simp, by simp⟩

theorem chainInstability_splits (c : Chain C) (anti : Antitone l) (N) : (h.splits c anti N).chain.heat d = c.heat d := by
  refine le_antisymm ?_ (Chain.chainSecondMoment_mono h.toIsDegree (Chain.Splits.le_chain _))
  rw [Chain.heat, Chain.Splits.sum_chain]
  refine Finset.sum_le_sum fun j _ => ?_
  have m := h.steps_mem (l := l) (N := N) (c.pair j)
  set t := h.steps l N (c j) (c (j + 1))
  suffices ∀ k ≤ N, ∑ i ∈ .range (k + 1), pieceMeanSquareSlope C d (t i) (t (i + 1)) ≤ pieceMeanSquareSlope C d (c j) (t (k + 1)) by simpa [t] using this N le_rfl
  intro k le
  induction k with
  | zero => simp [t]
  | succ k ih =>
    grw [Finset.sum_range_succ, ih (by omega)]
    refine pieceMeanSquareSlope_add_le_of_max (v := l (k + 1)) ⟨c.mem j, (m _).1, (m _).2.1⟩ ⟨(m _).1, (m _).1, h.monotone_steps (c.pair j) anti (by omega)⟩ fun x p q r => ?_
    simpa only [t, h.steps_eq k.add_one_ne_zero le] using (h.isGreatest_step (c.pair j) _).1.2 x ⟨p, q, r.trans (m _).2.2⟩

theorem lower_bound_functional (p : HarderNarasimhanLattice.Pair C a b) {T δ : ℝ} (pos : 0 < T) (δpos : 0 < δ) (e : N * δ = 2 * T) :
    let l (i : ℕ) := T - i * δ
    let w := score d (h.steps l N a b) l (N + 1) + 4 * T * δ * rk (⊤ : α)
    0 ≤ w ∧ 2 * ∫⁻ u in Ioc (-T) T, tail C d a b u ≤ .ofReal w := by
  intro l w
  choose k le cut using exists_cut (l := l) (fun _ _ _ => by simp only [l]; gcongr) (N + 1)
  let f u := tilt d u (h.steps l N a b (k u)) - tilt d u (if u ≤ 0 then b else a) + if u ∈ Ioc (-T) T then δ * rk (⊤ : α) else 0
  have I : Integrates f (w / 2) := ((integrates_tilt_sub_tilt (d := d) (h.steps l N a b) le cut).add
    ((integrates_step T (δ * rk (⊤ : α))).sub (integrates_step (-T) (δ * rk (⊤ : α))))).congr
      (fun u => by simp only [f, steps_zero, steps_last, mem_Ioc, add_right_inj]; grind) (by ring)
  have H u (m : u ∈ Ioc (-T) T) x (q : C x ∧ a ≤ x ∧ x ≤ b) : tilt d u x - tilt d u (if u ≤ 0 then b else a) ≤ f u := by
    obtain ⟨i, r⟩ := Nat.exists_eq_add_one.2 ((cut u 0 N.succ_pos).1 (by simpa [l] using m.2))
    have s : k u ≤ N := not_lt.1 fun n => by linarith [(cut u N N.lt_succ_self).2 n, m.1]
    have A := not_le.1 (mt (cut u (i + 1) (by omega)).1 (by omega))
    have B := (cut u i (by omega)).2 (by omega)
    have M := (h.isGreatest_step p (l (i + 1))).1.2 x q
    have n : l i = l (i + 1) + δ := by simp [l]; ring
    simp only [f, m, ite_true, r, h.steps_eq i.add_one_ne_zero (r ▸ s), tilt] at M ⊢
    nlinarith [rk_nonneg x, rk_le_top (h.hn.step a b (l (i + 1))), rk_nonneg (⊤ : α)]
  have P u : 0 ≤ f u := by
    by_cases m : u ∈ Ioc (-T) T
    · simpa using H u m (if u ≤ 0 then b else a) (by split_ifs <;> simp [p.1, p.2, p.3])
    simp only [f, m, ite_false]
    obtain q | q := not_and_or.1 m
    · simp [(le u).antisymm ((cut u N N.lt_succ_self).1 (by linarith)), show u ≤ 0 by linarith]
    · simp [Nat.eq_zero_of_not_pos (mt (cut u 0 N.succ_pos).2 (by simpa [l] using q)), show ¬u ≤ 0 by linarith]
  refine ⟨by linarith [Integrates.zero.le I P], ?_⟩
  grw [setLIntegral_mono' (g := fun u => .ofReal (f u)) measurableSet_Ioc fun u m => show tail C d a b u ≤ _ from
    gain_le fun x p q r => ENNReal.ofReal_le_ofReal (H u m x ⟨p, q, r⟩), setLIntegral_le_lintegral, I.lintegral P, ← ENNReal.ofReal_ofNat,
    ← ENNReal.ofReal_mul zero_le_two, mul_div_cancel₀ _ two_ne_zero]

include h in
theorem exists_secondMoment_le_sum_score (c : Chain C) (f : c.heat d ≠ ∞) (pos : 0 < ε) : ∃ t N l, ∃ s : c.Splits t N, Antitone l ∧ s.chain.heat d = c.heat d ∧
    (c.heat d).toReal ≤ ∑ j ∈ .range c.n, score d (t j) l N + ε := by
  have lim := tendsto_finsetSum (.range c.n) fun j _ => ENNReal.Tendsto.const_mul (a := 2) ((aecover_Ioc (μ := volume) tendsto_neg_atTop_atBot
    tendsto_id).lintegral_tendsto_of_countably_generated (f := tail C d (c j) (c (j + 1))) measurable_tail.aemeasurable) (.inr ENNReal.ofNat_ne_top)
  simp only [← pieceMeanSquareSlope_eq] at lim
  obtain ⟨T, p, q⟩ := ((eventually_gt_atTop 0).and (((ENNReal.tendsto_toReal f).comp lim).eventually_const_lt (sub_lt_self _ (half_pos pos)))).exists
  obtain ⟨N, r, s⟩ := ((eventually_gt_atTop 0).and (((((tendsto_const_div_atTop_nhds_zero_nat (2 * T)).const_mul (4 * T)).mul_const (rk (⊤ : α))).const_mul
    (c.n : ℝ)).eventually_lt_const (u := ε / 2) (by simpa))).exists
  have anti : Antitone fun i : ℕ => T - i * (2 * T / N) := fun _ _ _ => by dsimp only; gcongr
  have H j := h.lower_bound_functional (N := N) (δ := 2 * T / N) (c.pair j) p (by positivity) (by field_simp)
  refine ⟨_, _, _, h.splits c anti N, anti, h.chainInstability_splits c anti N, ?_⟩
  have := ENNReal.toReal_le_of_le_ofReal (Finset.sum_nonneg fun j _ => (H j).1)
    ((Finset.sum_le_sum (s := .range c.n) fun j _ => (H j).2).trans (ENNReal.ofReal_sum_of_nonneg fun j _ => (H j).1).ge)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Function.comp_apply, id] at this q
  linarith

end IsClosedDegree

namespace DegreeData
variable {X : Directions D E} {V : DegreeData α X} {c : Chain V.Fin}

theorem exists_settled [CompleteSpace α] {q : Module.Dual ℝ E} (h : IsClosedDegree V.Fin (V.along q)) (f : c.heat (V.along q) ≠ ∞) (pos : 0 < ε) :
    ∃ c' ≥ c, c'.heat (V.along q) = c.heat (V.along q) ∧ ∀ p, c.heat (V.along p) ≠ ∞ →
      √(V.instability c q - ε) ≤ √(V.instability c p) + √(V.mean c' ((q - p) · ^ 2) - V.mean c ((q - p) · ^ 2)) := by
  obtain ⟨y, N, l, sp, anti, e, le⟩ := h.exists_secondMoment_le_sum_score c f pos
  refine ⟨_, sp.le_chain, e, fun p g => sqrt_le_add (instability_nonneg g) (sub_nonneg.2 (V.mean_sq_le _ sp.le_chain)) fun s sp' t tp st => ?_⟩
  let σ j := score (tilt (V.along p) (p (V.chern c j))) (y j) (fun i => s * (l i - q (V.chern c j))) N
  have A : ∑ j ∈ .range c.n, σ j ≤ V.instability c p := by
    rw [(instability_eq g).2, ← ENNReal.ofReal_le_iff_le_toReal (instability_eq g).1]
    refine (Finset.le_sum_of_subadditive _ ENNReal.ofReal_zero.le (fun _ _ => ENNReal.ofReal_add_le) _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [← sp.last, ← sp.first]; exact ofReal_score_le_pieceMeanSquareSlope (sp.mono j) (sp.mem j) (fun _ _ k => by gcongr; exact anti k) N
  let v a b := (rk b - rk a) * (q - p) (V.slope a b) ^ 2
  have B j : score (V.along q) (y j) l N - c.rank j * q (V.chern c j) ^ 2 ≤
      s⁻¹ * σ j + t⁻¹ * (∑ i ∈ .range N, v (y j i) (y j (i + 1)) - c.rank j * (q - p) (V.chern c j) ^ 2) := by
    set G := V.chern c j
    let φ x := t⁻¹ * ((q - p) G ^ 2 * rk x - 2 * (q - p) G * V.along (q - p) x) + 2 * q G * V.along q x - q G ^ 2 * rk x
    have : score (V.along q) (y j) l N ≤ s⁻¹ * σ j + t⁻¹ * ∑ i ∈ .range N, v (y j i) (y j (i + 1)) + ∑ i ∈ .range N, (φ (y j (i + 1)) - φ (y j i)) := by
      simp only [σ, score, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have k := sp.mono j (Nat.le_add_right i 1)
      have r := sub_nonneg.2 (rk_mono k)
      refine (le_add_of_nonneg_right (show 0 ≤ (rk (y j (i + 1)) - rk (y j i)) * t⁻¹ * ((q - p) (V.slope (y j i) (y j (i + 1)) - G) - t * (l i - q G)) ^ 2
        by positivity)).trans_eq ?_
      simp only [v, φ, tilt, fun p => eq_add_of_sub_eq (V.mul_slope p k).symm, map_sub, LinearMap.sub_apply]
      field_simp
      rw [eq_sub_of_add_eq st]; ring
    rw [Finset.sum_range_sub fun i => φ (y j i), sp.last, sp.first] at this
    simp only [φ, fun p => eq_add_of_sub_eq (V.mul_chern c p j).symm, Chain.rank, G] at this ⊢
    linarith
  have := Finset.sum_le_sum (s := .range c.n) fun j _ => B j
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← sp.sum_chain v] at this
  grw [A] at this
  exact le_trans (by simp only [instability, heat, mean]; linarith) this

end DegreeData
end GaussianFoundations.Points.Construction.SlopeInstability
