import Gln.GaussianModel.RationalPoints.Construction.Instability.BogomolovInequality

noncomputable section
namespace GaussianFoundations.Points.Construction.Flat.Remark
open MeasureTheory Set Filter Topology SlopeInstability DegreeData
open Mixture
open scoped NNReal ENNReal
variable {α D E : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [AddCommGroup E] [Module ℝ E] {C : α → Prop} {W : Flag α}

def Adds (c : Chain C) (W : Flag α) : Prop :=
  ∀ l, Antitone l → ∃ F : Flag α, F.IsFinite ∧ F.In C ∧ ∀ d : α → ℝ, d ⊥ = 0 → flagDeg d F = flagDeg d W + flagDeg d (c.flag l)

theorem meanOn_eq (F : Flag α) (x : α) : F.meanOn x = flagDeg (fun y => rk (y ⊓ x)) F := by simp [flagDeg, Flag.meanOn]

theorem exists_adds (c : Chain C) {Y : ℕ → α} (m : ∀ j, C (Y j)) (p : ∀ j, c j ≤ Y j) (q : ∀ j, Y j ≤ c (j + 1)) {b : ℝ} (pos : 0 ≤ b) :
    ∃ (W : Flag α) (l : ℕ → ℝ), Adds c W ∧
      (∀ d : α → ℝ, d ⊥ = 0 → flagDeg d W = ∑ j ∈ .range c.n, (l j * (d (c (j + 1)) - d (c j)) + b * (d (Y j) - d (c j)))) ∧
      ∀ j < c.n, ∀ X, c j ≤ X → X ≤ c (j + 1) → W.meanOn X - W.meanOn (c j) = l j * (rk X - rk (c j)) + b * (rk (Y j ⊓ X) - rk (c j)) := by
  have s : c.Splits (fun j i => if i = 0 then c j else if i = 1 then Y j else c (j + 1)) 2 :=
    ⟨two_pos, fun j => monotone_nat_of_le_succ fun i => by rcases i with _ | _ | i <;> simp [p, q], fun j i => by split_ifs <;> simp [m, c.mem], by simp, by simp⟩
  have H {l : ℕ → ℝ} (a : Antitone l) {d : α → ℝ} (z : d ⊥ = 0) : flagDeg d (s.chain.flag l) =
      ∑ j ∈ .range c.n, (l (2 * j) * (d (Y j) - d (c j)) + l (2 * j + 1) * (d (c (j + 1)) - d (Y j))) := by
    rw [s.chain.flagDeg_flag a z, show s.chain.n = 2 * c.n from rfl]
    induction c.n with
    | zero => rfl
    | succ n ih =>
      have e₀ := s.chain_apply n (i := 0) (by simp); have e₁ := s.chain_apply n (i := 1) (by simp); have e₂ := s.chain_apply n le_rfl
      rw [add_zero] at e₀
      rw [mul_add_one, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ, e₀, e₁, e₂]; simp [add_assoc]
  have a : Antitone fun k : ℕ => -(b * k) := fun _ _ _ => by dsimp only; gcongr
  have K (d : α → ℝ) (z : d ⊥ = 0) : flagDeg d (s.chain.flag fun k => -(b * k)) =
      ∑ j ∈ .range c.n, (-(b * (2 * j + 1)) * (d (c (j + 1)) - d (c j)) + b * (d (Y j) - d (c j))) := by
    rw [H a z]; congr! 1; push_cast; ring
  refine ⟨_, _, fun l k => ⟨s.chain.flag fun k => -(b * k) + l (k / 2), Chain.isFinite_flag .., Chain.flag_mem _ _, fun d z => ?_⟩, K, fun j n X u v => ?_⟩
  · rw [H (a.add fun _ _ h => k (Nat.div_le_div_right h)) z, H a z, c.flagDeg_flag k z, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show 2 * j / 2 = j by omega, show (2 * j + 1) / 2 = j by omega]; ring
  · rw [meanOn_eq, meanOn_eq, K _ (by simp), K _ (by simp), ← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem j (by simpa)]
    · simp [u, v, p, c.le_succ]
    · intro i _ e
      rcases e.lt_or_gt with e | e
      · have r : c (i + 1) ≤ c j := c.monotone e
        have t := (q i).trans r; have w := (p i).trans t
        simp [r, t, w, r.trans u, t.trans u, w.trans u]
      · have r : X ≤ c i := v.trans (c.monotone e)
        have t := r.trans (p i); have w := t.trans (q i)
        simp [r, t, w, u.trans r, u.trans t, u.trans w]

variable {X : Directions D E} {V : DegreeData α X} {c : Chain V.Fin} {P P' : Mixture D} {χ : D → D → ℝ}

variable (c W) in
def weightedHeat (P : Mixture D) : ℝ≥0∞ := c.heat (weighted (V.along (X.mix P)) W)

variable [CompleteSpace α] [FiniteDimensional ℝ E] [Nonempty D] (h : V.Cools χ) (add : Adds c W) (pos : P.Positive X.forms)
  (f : weightedHeat W c (P + P') ≠ ∞)
include h add pos f

theorem weightedHeat_step : weightedHeat W c P ≠ ∞ ∧ (weightedHeat W c P).toReal ≤
    (weightedHeat W c (P + P')).toReal - 2 * P'.eval (fun x => flagDeg (V.along (X.ev x)) W) - 2 * V.rise c χ P' P := by
  set S := (weightedHeat W c (P + P')).toReal - 2 * P'.eval fun x => flagDeg (V.along (X.ev x)) W with hS
  have can := h.bounded.canCool pos
  let l (b : ℝ) (j : ℕ) := -(2 * b.exp * j)
  have anti b : Antitone (l b) := fun _ _ _ => by simp only [l]; gcongr
  choose F finite mem sum using fun b => add _ (anti b)
  choose _ _ L using fun b => exists_levels (finite b)
  choose G maximiserFlag _ _ L' using fun b => can.exists_meanPreservingPlacing (L b)
  have k b : IsMaximisingFlag V.Fin (weighted (V.along (X.mix P)) W) (c.flag (l b)) (G b) := by
    have e x : (F b).meanOn x = W.meanOn x + (c.flag (l b)).meanOn x := by simpa only [meanOn_eq] using sum b _ (by simp)
    simpa only [IsMaximisingFlag, weighted, e, add_assoc] using maximiserFlag b
  choose y n steps near using fun b => (k b).exists_interpolatedMark b.exp_pos (L' b)
  have deg := can.toIsClosedDegree.weighted W
  obtain ⟨K, bdd⟩ := deg.bdd
  have t j : Tendsto (y · j) atTop (𝓝 (c j)) := tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (fun _ => dist_nonneg)
    (fun b => (le_div_iff₀' b.exp_pos).2 (by linarith [near b j, bdd _ ((y b).mem j)]))
      (Real.tendsto_exp_atTop.const_div_atTop (K - weighted (V.along (X.mix P)) W (c j)))
  have T : V.Tends y atTop c := ⟨n, t, fun p j => V.tendsto_along p pos (t j) (.of_forall fun b => (y b).mem j) fun r lt =>
    (((W.continuous_meanOn.tendsto _).comp (t j)).eventually_lt_const (lt_add_of_pos_right _ (sub_pos.2 lt))).mono fun b s => by
      have := le_of_add_le_of_nonneg_left (near b j) (by positivity)
      simp only [weighted, Function.comp] at this s; linarith⟩
  let m (z : Chain V.Fin) := P'.eval fun x => P.eval fun v => χ x v + ∑ j ∈ .range c.n with c.rank j ≠ 0, z.rank j * X.mixed x v (V.chern z j) (V.chern z j)
  have tm : Tendsto (fun b => m (y b)) atTop (𝓝 (V.rise c χ P' P)) := by
    simp only [m, rise, eval_eq, mean]
    refine tendsto_finsetSum _ fun x _ => .const_mul _ (tendsto_finsetSum _ fun v _ => .const_mul _ (.const_add _ ?_))
    rw [← Finset.sum_filter_of_ne (s := .range c.n) (p := (c.rank · ≠ 0)) fun _ _ => left_ne_zero_of_mul]
    exact tendsto_finsetSum _ fun j m => (T.rank j).mul (tendsto_bilin (T.chern (Finset.mem_filter.1 m).2) _)
  have H b : 0 ≤ S - 2 * m (y b) ∧
      ∑ j ∈ .range c.n, 2 * ∫⁻ u in Ioo (-b.exp) b.exp, tail V.Fin (weighted (V.along (X.mix P)) W) (c j) (c (j + 1)) u ≤ .ofReal (S - 2 * m (y b)) := by
    have iF x : HasDeg (V.along (X.ev x)) (c.flag (l b)) := hasDeg_of_finite (c.isFinite_flag _) (by simp)
    have iG := h.bounded.hasDeg pos (L b) (maximiserFlag b)
    have I R : Flag.Integrates (fun u => degreeSubLevelRank (weighted (V.along (X.mix R)) W) (c.flag (l b)) u (G b u))
        ((2 * flagDeg (V.along (X.mix R)) (G b) - 2 * flagDeg (V.along (X.mix R)) (c.flag (l b)) - Flag.d2 (c.flag (l b)) (G b) ^ 2 +
          2 * (W.pair (G b) - W.pair (c.flag (l b)))) / 2) :=
      ((integrates_penalisedDegree (integrates_mix iF R).1 (integrates_mix iG R).1).add ((W.integrates_pair (G b)).sub (W.integrates_pair (c.flag (l b))))).congr
        (fun u => by simp only [degreeSubLevelRank, tilt, weighted]; ring) (by ring)
    have A := (ENNReal.ofReal_le_iff_le_toReal f).1
      (c.integral_penalisedDegree_le_chainInstability (anti b) ((V.isClosedDegree (pos.add_right P')).weighted W).toIsDegree (k b).mem (I (P + P')))
    have B := c.sum_lintegral_tail_le_integral_penalisedDegree (b := b.exp) (anti b) deg.bot (k b) (fun i j p => by nlinarith [b.exp_pos, show (i + 1 : ℝ) ≤ j from mod_cast p]) (I P)
    have R := P'.eval_mono fun x => h.le pos x (finite b) (mem b) (maximiserFlag b) (y b) (steps b)
    have M : m (y b) ≤ V.rise (y b) χ P' P := P'.eval_mono fun x => P.eval_mono fun v => add_le_add_right
      (Finset.sum_le_sum_of_subset_of_nonneg (n b ▸ Finset.filter_subset ..) fun j _ _ => mul_nonneg ((y b).rank_nonneg j) (X.mixed_nonneg ..)) _
    simp only [sum b _ (V.along_bot _)] at R
    rw [eval_fun_add, ← rise, eval_fun_add] at R
    simp only [flagDeg_mix iF, flagDeg_mix iG, eval_add] at A B
    exact ⟨by linarith [B.1], B.2.trans (ENNReal.ofReal_le_ofReal (by linarith))⟩
  have lim := (tm.const_mul 2).const_sub S
  have := le_of_tendsto_of_tendsto' (tendsto_finsetSum _ fun j _ => ENNReal.Tendsto.const_mul ((aecover_Ioo (μ := volume)
    (tendsto_neg_atTop_atBot.comp Real.tendsto_exp_atTop) Real.tendsto_exp_atTop).lintegral_tendsto_of_countably_generated measurable_tail.aemeasurable)
      (.inr ENNReal.ofNat_ne_top)) (ENNReal.tendsto_ofReal lim) fun b => (H b).2
  simp only [← pieceMeanSquareSlope_eq] at this
  exact ⟨ne_top_of_le_ne_top (by simp) this, ENNReal.toReal_le_of_le_ofReal (ge_of_tendsto' lim fun b => (H b).1) this⟩

theorem weightedHeat_le : weightedHeat W c P ≠ ∞ ∧ (weightedHeat W c P).toReal + 2 * P'.eval (fun x => flagDeg (V.along (X.ev x)) W) +
    2 * V.rise c χ P' P + V.rise c χ P' P' ≤ (weightedHeat W c (P + P')).toReal := by
  have H (t : ℝ≥0) (k : ℕ) (f : weightedHeat W c (P + (k * t) • P') ≠ ∞) : (weightedHeat W c P).toReal +
      2 * (k * t) * (P'.eval (fun x => flagDeg (V.along (X.ev x)) W) + V.rise c χ P' P) + k * t * (k * t - t) * V.rise c χ P' P' ≤
        (weightedHeat W c (P + (k * t) • P')).toReal := by
    induction k with
    | zero => simp
    | succ k ih =>
      have := weightedHeat_step (P' := t • P') h add (pos.add_right ((k * t) • P'))
      rw [add_assoc, ← add_smul, ← add_one_mul, smul_rise, rise_add, rise_smul, eval_smul] at this
      push_cast at this f ⊢; linarith [(this f).2, ih (this f).1]
  refine ⟨(weightedHeat_step h add pos f).1, sub_nonpos.1 (ge_of_tendsto (tendsto_const_div_atTop_nhds_zero_nat (V.rise c χ P' P'))
    ((eventually_ne_atTop 0).mono fun k n => ?_))⟩
  have := H (k : ℝ≥0)⁻¹ k
  simp [n, div_eq_inv_mul, f] at this ⊢; linarith

end GaussianFoundations.Points.Construction.Flat.Remark
