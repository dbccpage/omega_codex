import Gln.GaussianModel.RationalPoints.Construction.Instability.ChainFlag
import Gln.GaussianModel.RationalPoints.Construction.Instability.Sublinearity
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

noncomputable section
namespace GaussianFoundations.Points.Construction.SlopeInstability.DegreeData
open MeasureTheory Set Filter Topology Mixture
open scoped NNReal ENNReal
variable {α D E ι : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [AddCommGroup E] [Module ℝ E] {X : Directions D E} {V : DegreeData α X}
  {c c' : Chain V.Fin} {P P' Q : Mixture D} {χ χ' : D → D → ℝ} {F G : Flag α}

theorem bounded_mix {a : α} (h : ∀ x, Bounded V.Fin (V.along (X.ev x)) a) (P) : Bounded V.Fin (V.along (X.mix P)) a := by
  choose K h using h
  exact ⟨P.eval K, fun y m => by simp only [along_mix, ← eval_mul_const, ← eval_fun_add]; exact P.eval_mono fun x => h x y m⟩

theorem BoundedSlopes.canCool [Nonempty D] (h : V.BoundedSlopes) (pos : P.Positive X.forms) : IsBoundedMixtureDegree V.Fin (V.along (X.mix P)) :=
  ⟨V.isClosedDegree pos, bounded_mix (fun x => (h x).1) P, bounded_mix (fun x => (h x).2) P⟩

theorem integrates_mix (h : ∀ x, HasDeg (V.along (X.ev x)) F) (P : Mixture D) :
    Flag.Integrates (fun u => V.along (X.mix P) (F u) - if u ≤ 0 then V.along (X.mix P) ⊤ else 0) (P.eval fun x => flagDeg (V.along (X.ev x)) F) :=
  (Flag.Integrates.sum P.support fun x => (h x).integrates.mul (P x)).congr (fun u => by split_ifs <;> simp [along_mix, eval_eq, mul_sub]) (P.eval_eq _).symm

theorem flagDeg_mix (h : ∀ x, HasDeg (V.along (X.ev x)) F) (P : Mixture D) :
    flagDeg (V.along (X.mix P)) F = P.eval fun x => flagDeg (V.along (X.ev x)) F := (integrates_mix h P).eq

theorem BoundedSlopes.bddBelow [CompleteSpace α] (h : V.BoundedSlopes) (pos : P.Positive X.forms) {a b} (L : Levels F a b)
    (k : IsMaximisingFlag V.Fin (V.along (X.mix P)) F G) (x) : ∃ K, ∀ u, K ≤ V.along (X.ev x) (G u) := by
  have : Nonempty D := ⟨x⟩
  obtain ⟨_, _, L'⟩ := (h.canCool pos).levels L k
  obtain ⟨K, p⟩ := k.bddBelow (V.isDegree_mix P) L L'
  exact (V.exists_lower pos K x).imp fun _ q u => q _ (k.mem u) (p u)

theorem BoundedSlopes.hasDeg [CompleteSpace α] (h : V.BoundedSlopes) (pos : P.Positive X.forms) {a b} (L : Levels F a b)
    (k : IsMaximisingFlag V.Fin (V.along (X.mix P)) F G) (x) : HasDeg (V.along (X.ev x)) G := by
  classical
  have : Nonempty D := ⟨x⟩
  obtain ⟨_, _, L'⟩ := (h.canCool pos).levels L k
  choose K p using h.bddBelow pos L k
  obtain ⟨K', q⟩ := (V.isDegree x).bdd
  refine L'.hasDeg (by simp) ⟨K x, K', fun u => ⟨p x u, q _ (k.mem u)⟩⟩ fun r => ⟨_, V.closed (Function.update K x r), fun u =>
    ⟨fun l => ⟨k.mem u, fun v => ?_⟩, fun m => by simpa [along] using m.2 x⟩⟩
  rw [Function.update_apply]; split_ifs with e; exacts [e ▸ l, p v u]

theorem Cools.mono (h : V.Cools χ) (l : ∀ x v, χ' x v ≤ χ x v) : V.Cools χ' :=
  ⟨h.bounded, fun p x _ _ f m k c s => le_trans (by gcongr; exact l ..) (h.le p x f m k c s)⟩

variable (V) in
structure Tends (y : ι → Chain V.Fin) (l : Filter ι) (c : Chain V.Fin) : Prop where
  n (i) : (y i).n = c.n
  step (j) : Tendsto (y · j) l (𝓝 (c j))
  along (p j) : Tendsto (fun i => V.along p (y i j)) l (𝓝 (V.along p (c j)))

namespace Tends
variable {y : ι → Chain V.Fin} {l : Filter ι} (h : V.Tends y l c)
include h

theorem rank (j) : Tendsto (fun i => (y i).rank j) l (𝓝 (c.rank j)) := (Flag.tendsto_rk (h.step _)).sub (Flag.tendsto_rk (h.step _))

theorem chern {j} (n : c.rank j ≠ 0) (p : Module.Dual ℝ E) : Tendsto (fun i => p (V.chern (y i) j)) l (𝓝 (p (V.chern c j))) := by
  simpa [DegreeData.chern, DegreeData.along] using ((h.rank j).inv₀ n).mul ((h.along p (j + 1)).sub (h.along p j))

end Tends

variable (V c χ) in
def rise (P' P : Mixture D) : ℝ := P'.eval fun x => P.eval fun v => χ x v + V.mean c fun g => X.mixed x v g g

@[simp] theorem rise_add : V.rise c χ P' (P + Q) = V.rise c χ P' P + V.rise c χ P' Q := by simp only [rise, eval_add]; exact eval_fun_add ..
@[simp] theorem rise_smul (t : ℝ≥0) : V.rise c χ P' (t • P) = t * V.rise c χ P' P := by simp only [rise, eval_smul, eval_const_mul]
@[simp] theorem smul_rise (t : ℝ≥0) : V.rise c χ (t • P') P = t * V.rise c χ P' P := eval_smul ..

theorem rise_mono (l : c ≤ c') : V.rise c χ P' P ≤ V.rise c' χ P' P :=
  P'.eval_mono fun x => P.eval_mono fun v => add_le_add_right (V.mean_bilin_le l (X.mixed_nonneg x v)) _

theorem rise_eq : V.rise c χ P' P = (V.mean c fun g => X.mix P' g * X.mix P g) - P'.eval fun x => P.eval (V.disc c χ x) := by
  simp only [X.mix_apply, ← P'.eval_mul_const]
  simp only [← P.eval_const_mul, mean_eval, ← eval_fun_sub, rise, disc]
  congr! 4; unfold Directions.ch; rw [mean_sub]; ring

theorem chainInstability_le_of_forall_pos {K : ℝ → ℝ} (k : Continuous K) {p : Module.Dual ℝ E} (q : Module.Dual ℝ E)
    (l : ∀ t ∈ Ioo (0 : ℝ) 1, c.heat (V.along (p + t • q)) ≠ ∞ ∧ V.heat c (p + t • q) ≤ K t) : c.heat (V.along p) ≠ ∞ ∧ V.heat c p ≤ K 0 := by
  have := finiteSecondMoment_along_le_of_forall_pos k q fun t m => ofReal_chainInstability (l t m).1 ▸ ENNReal.ofReal_le_ofReal (l t m).2
  refine ⟨ne_top_of_le_ne_top (by simp) this, ENNReal.toReal_le_of_le_ofReal (ge_of_tendsto (x := 𝓝[>] (0 : ℝ)) k.continuousWithinAt ?_) this⟩
  filter_upwards [Ioo_mem_nhdsGT one_pos] with t m using (V.finiteSecondMoment_nonneg ..).trans (l t m).2

namespace Cools
variable [CompleteSpace α] [FiniteDimensional ℝ E] [Nonempty D] (h : V.Cools χ)
include h

theorem chainInstability_le_of_positive_mixture (pos : P.Positive X.forms) (f : c.heat (V.along (X.mix (P + P'))) ≠ ∞) :
    c.heat (V.along (X.mix P)) ≠ ∞ ∧ V.heat c (X.mix P) ≤ V.heat c (X.mix (P + P')) - 2 * V.rise c χ P' P := by
  have can := h.bounded.canCool pos
  let l (b : ℝ) (j : ℕ) := -(2 * b.exp * j)
  have anti b : Antitone (l b) := fun _ _ _ => by simp only [l]; gcongr
  choose _ _ L using fun b => exists_levels (c.isFinite_flag (l b))
  choose G k _ _ L' using fun b => can.exists_meanPreservingPlacing (L b)
  choose y n steps near using fun b => (k b).exists_interpolatedMark b.exp_pos (L' b)
  obtain ⟨K, bdd⟩ := can.bdd
  have t j : Tendsto (y · j) atTop (𝓝 (c j)) := tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (fun _ => dist_nonneg)
    (fun b => (le_div_iff₀' b.exp_pos).2 (by linarith [near b j, bdd _ ((y b).mem j)])) (Real.tendsto_exp_atTop.const_div_atTop (K - V.along (X.mix P) (c j)))
  have T : V.Tends y atTop c := ⟨n, t, fun p j => V.tendsto_along p pos (t j) (.of_forall fun b => (y b).mem j) fun r lt =>
    .of_forall fun b => lt.le.trans (le_of_add_le_of_nonneg_left (near b j) (by positivity))⟩
  let m (z : Chain V.Fin) := P'.eval fun x => P.eval fun v => χ x v + ∑ j ∈ .range c.n with c.rank j ≠ 0, z.rank j * X.mixed x v (V.chern z j) (V.chern z j)
  have tm : Tendsto (fun b => m (y b)) atTop (𝓝 (V.rise c χ P' P)) := by
    simp only [m, rise, eval_eq, mean]
    refine tendsto_finsetSum _ fun x _ => .const_mul _ (tendsto_finsetSum _ fun v _ => .const_mul _ (.const_add _ ?_))
    rw [← Finset.sum_filter_of_ne (s := .range c.n) (p := (c.rank · ≠ 0)) fun _ _ => left_ne_zero_of_mul]
    exact tendsto_finsetSum _ fun j m => (T.rank j).mul (tendsto_bilin (T.chern (Finset.mem_filter.1 m).2) _)
  have H b : 0 ≤ V.heat c (X.mix (P + P')) - 2 * m (y b) ∧ ∑ j ∈ .range c.n, 2 * ∫⁻ u in Ioo (-b.exp) b.exp, tail V.Fin (V.along (X.mix P)) (c j) (c (j + 1)) u ≤
      .ofReal (V.heat c (X.mix (P + P')) - 2 * m (y b)) := by
    have iF x : HasDeg (V.along (X.ev x)) (c.flag (l b)) := hasDeg_of_finite (c.isFinite_flag _) (by simp)
    have iG := h.bounded.hasDeg pos (L b) (k b)
    have I R := integrates_penalisedDegree (integrates_mix iF R).1 (integrates_mix iG R).1
    have A := (ENNReal.ofReal_le_iff_le_toReal f).1 (c.integral_penalisedDegree_le_chainInstability (anti b) (V.isDegree_mix _) (k b).mem (I (P + P')))
    have B := c.sum_lintegral_tail_le_integral_penalisedDegree (b := b.exp) (anti b) can.bot (k b) (fun i j p => by nlinarith [b.exp_pos, show (i + 1 : ℝ) ≤ j from mod_cast p]) (I P)
    have R := P'.eval_mono fun x => h.le pos x (c.isFinite_flag _) (c.flag_mem _) (k b) (y b) (steps b)
    have M : m (y b) ≤ V.rise (y b) χ P' P := P'.eval_mono fun x => P.eval_mono fun v => add_le_add_right
      (Finset.sum_le_sum_of_subset_of_nonneg (n b ▸ Finset.filter_subset ..) fun j _ _ => mul_nonneg ((y b).rank_nonneg j) (X.mixed_nonneg ..)) _
    rw [eval_fun_add, ← rise] at R
    simp only [flagDeg_mix iF, flagDeg_mix iG, eval_add] at A B
    rw [← heat] at A
    exact ⟨by linarith [B.1], B.2.trans (ENNReal.ofReal_le_ofReal (by linarith))⟩
  have lim := (tm.const_mul 2).const_sub (V.heat c (X.mix (P + P')))
  have := le_of_tendsto_of_tendsto' (tendsto_finsetSum _ fun j _ => ENNReal.Tendsto.const_mul ((aecover_Ioo (μ := volume)
    (tendsto_neg_atTop_atBot.comp Real.tendsto_exp_atTop) Real.tendsto_exp_atTop).lintegral_tendsto_of_countably_generated measurable_tail.aemeasurable)
      (.inr ENNReal.ofNat_ne_top)) (ENNReal.tendsto_ofReal lim) fun b => (H b).2
  simp only [← pieceMeanSquareSlope_eq] at this
  exact ⟨ne_top_of_le_ne_top (by simp) this, ENNReal.toReal_le_of_le_ofReal (ge_of_tendsto' lim fun b => (H b).1) this⟩

theorem finiteHeat (pos : Q.Positive X.forms) (f : c.heat (V.along (X.mix Q)) ≠ ∞) : V.FiniteMeanSquareSlope c := fun x => by
  obtain ⟨K, R, e⟩ := pos.exists_le (dirac x + Q)
  have g := (h.chainInstability_le_of_positive_mixture (P' := R) (c := c) (pos.add_left (dirac x)) (by rw [← Directions.agree_iff.1 e, X.mix_smul]; exact finite_smul f K.2)).1
  refine (chainInstability_le_of_forall_pos (K := fun t => V.heat c (X.mix (dirac x + Q)) - 2 * ((1 - t) * (V.rise c χ Q (dirac x) + t * V.rise c χ Q Q)))
    (by fun_prop) (X.mix Q) fun t m => ?_).1
  lift t to ℝ≥0 using m.1.le
  have l : t ≤ 1 := m.2.le
  have := h.chainInstability_le_of_positive_mixture (c := c) (P' := (1 - t) • Q) ((pos.smul m.1).add_left (dirac x))
  rw [add_assoc, ← add_smul, add_tsub_cancel_of_le l, one_smul, smul_rise] at this
  simpa [l] using this g

omit h [CompleteSpace α] [Nonempty D] in
theorem _root_.GaussianFoundations.Points.Construction.SlopeInstability.Directions.exists_positive (X : Directions D E) : ∃ Q : Mixture D, Q.Positive X.forms := by
  obtain ⟨J, v, -, e, i⟩ := exists_linearIndependent' ℝ X.ev
  have := @Fintype.ofFinite J i.finite
  refine ⟨∑ j, dirac (v j), .of_le fun x => ?_⟩
  obtain ⟨a, k⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (e.ge (Submodule.subset_span ⟨x, rfl⟩))
  obtain ⟨K, l⟩ := Finite.exists_le fun j => (a j).toNNReal
  refine ⟨K, ∑ j, (K - a j).toNNReal • dirac (v j), Directions.agree_iff.2 ?_⟩
  ext; simp [← k, Finset.mul_sum, Real.toNNReal_le_iff_le_coe.1 (l _), sub_mul]

variable (f : V.FiniteMeanSquareSlope c) (P P')
include f

theorem finiteSecondMoment_add_rise_le : V.heat c (X.mix P) + 2 * V.rise c χ P' P ≤ V.heat c (X.mix (P + P')) := by
  obtain ⟨Q, pos⟩ := X.exists_positive
  have := (chainInstability_le_of_forall_pos (V := V) (c := c) (p := X.mix P) (K := fun t => (√(V.heat c (X.mix (P + P'))) + √(t ^ 2 * V.heat c (X.mix Q))) ^ 2 -
    2 * (V.rise c χ P' P + t * V.rise c χ P' Q)) (by fun_prop) (X.mix Q) fun t m => by
      have A := (Real.sqrt_le_iff.1 (sqrt_chainInstability_add_le (f.mix (P + P')) (finite_smul (f.mix Q) m.1.le))).2
      rw [V.finiteSecondMoment_smul _ _ m.1.le] at A
      lift t to ℝ≥0 using m.1.le
      have B := h.chainInstability_le_of_positive_mixture (P' := P') ((pos.smul m.1).add_left P) (f.mix _)
      simp only [add_right_comm P, X.mix_add, X.mix_smul, rise_add, rise_smul] at A B ⊢
      exact ⟨B.1, by linarith [B.2]⟩).2
  simpa [le_sub_iff_add_le] using this

theorem chainInstability_add_rise_le_mix_add : V.heat c (X.mix P) + 2 * V.rise c χ P' P + V.rise c χ P' P' ≤ V.heat c (X.mix (P + P')) := by
  have H (t : ℝ≥0) (k : ℕ) : V.heat c (X.mix P) + 2 * (k * t) * V.rise c χ P' P + k * t * (k * t - t) * V.rise c χ P' P' ≤ V.heat c (X.mix (P + (k * t) • P')) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have := h.finiteSecondMoment_add_rise_le (P + (k * t) • P') (t • P') f
      rw [add_assoc, ← add_smul, ← add_one_mul, smul_rise, rise_add, rise_smul] at this
      push_cast at this ⊢; linarith
  refine sub_nonpos.1 (ge_of_tendsto (tendsto_const_div_atTop_nhds_zero_nat (V.rise c χ P' P')) ((eventually_ne_atTop 0).mono fun k n => ?_))
  have := H (k : ℝ≥0)⁻¹ k
  simp [n, div_eq_inv_mul] at this ⊢; linarith

theorem instability_le_of_le (l : c' ≤ c) : V.heat c (X.mix P) - V.mean c' (X.mix P · ^ 2) ≤ V.heat c (X.mix (P + P')) - V.mean c' (X.mix (P + P') · ^ 2) +
    2 * (P'.eval fun x => P.eval (V.disc c' χ x)) + P'.eval fun x => P'.eval (V.disc c' χ x) := by
  have e : V.mean c' (X.mix (P + P') · ^ 2) = V.mean c' fun g => X.mix P g ^ 2 + 2 * (X.mix P' g * X.mix P g) + X.mix P' g * X.mix P' g := by
    congr! 2; simp; ring
  have := h.chainInstability_add_rise_le_mix_add P P' f
  grw [← rise_mono l, ← rise_mono l, rise_eq, rise_eq] at this
  rw [e, mean_add, mean_add, mean_const_mul]; linarith

theorem instability_le : V.instability c (X.mix P) ≤ V.instability c (X.mix (P + P')) +
    2 * (P'.eval fun x => P.eval (V.disc c χ x)) + P'.eval fun x => P'.eval (V.disc c χ x) := h.instability_le_of_le P P' f le_rfl

theorem bogomolov : 0 ≤ V.instability c (X.mix P) + P.eval fun x => P.eval (V.disc c χ x) := by simpa using h.instability_le 0 P f

theorem centred_le (k : ℕ → E) :
    let Δ x v := V.disc c χ x v - V.meanFrom c k (X.ch x v)
    V.instability c (X.mix P) + V.meanFrom c k (X.mix P · ^ 2) ≤ V.instability c (X.mix (P + P')) + V.meanFrom c k (X.mix (P + P') · ^ 2) +
      2 * (P'.eval fun x => P.eval (Δ x)) + P'.eval fun x => P'.eval (Δ x) := by
  have A (P : Mixture D) : (P'.eval fun x => P.eval fun v => V.meanFrom c k (X.ch x v)) ≤ V.meanFrom c k fun g => X.mix P' g * X.mix P g := by
    simp only [meanFrom, eval_fun_sum, eval_const_mul, X.mix_apply, Directions.ch, eval_fun_sub, eval_mul_const]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (sub_le_self _ (P'.eval_nonneg fun _ => P.eval_nonneg fun _ => X.mixed_nonneg ..))
      (c.rank_nonneg j)
  have e : V.meanFrom c k (X.mix (P + P') · ^ 2) = V.meanFrom c k (X.mix P · ^ 2) + 2 * (V.meanFrom c k fun g => X.mix P' g * X.mix P g) +
      V.meanFrom c k fun g => X.mix P' g * X.mix P' g := by
    simp only [meanFrom, Finset.mul_sum, ← Finset.sum_add_distrib, X.mix_add, LinearMap.add_apply]; congr! 1; ring
  simp only [eval_fun_sub]; linarith [A P, A P', h.instability_le P P' f]

end Cools
end GaussianFoundations.Points.Construction.SlopeInstability.DegreeData
