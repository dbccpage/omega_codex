import Gln.GaussianModel.RationalPoints.Construction.Instability.BogomolovInequality
import Gln.GaussianModel.RationalPoints.Construction.Instability.HarderNarasimhanRefinement

noncomputable section
namespace GaussianFoundations.Points.Construction.SlopeInstability
open MeasureTheory Set Filter Topology Mixture
open GaussianFoundations.Flag hiding Chain
open scoped ENNReal
variable {α D E : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [AddCommGroup E] [Module ℝ E] {C : α → Prop} {d : α → ℝ} {a b x : α} {ε δ : ℝ}

theorem Chain.deg_sub_le_chainInstability (c : Chain C) (h : IsDegree C d) (m : C x) (j) {t : ℝ} (pos : 0 < t) :
    .ofReal (2 * t * (d x - d (c j)) - t ^ 2 * dist x (c j)) ≤ c.heat d := by
  let l i := if i < j then t else 0
  have anti : Antitone l := fun _ _ _ => by grind
  have I y u : (t • ind y : Flag α) u = if u ≤ 0 then ⊤ else if u ≤ t then y else ⊥ := by simp [Flag.smul_apply _ pos, ind_apply, div_le_iff₀ pos]
  have e : c.flag l = t • ind (c j) := Flag.ext fun u => by
    obtain ⟨k, p, q, e⟩ := c.exists_flag_eq anti u
    have := q k; have := q 0; have := q j
    rw [e, I]; split_ifs
    · exact c.eq_top (by grind)
    · rw [show k = min j c.n by grind, c.monotone.map_inf, c.top, inf_top_eq]
    · rw [show k = 0 by grind, c.bot]
  refine c.integral_penalisedDegree_le_chainInstability (G := t • ind x) anti h ((h.isLat.ind m).smul h.isLat t) ((integrates_affine t
    (d x - d (c j) - t * exc (c j) x) (rk x - rk (c j))).congr (fun u => ?_) (by rw [dist_comm, dist_eq_two_mul_excess]; ring))
  have M y : (t • ind (c j)).meanOn y = t * rk (c j ⊓ y) := by rw [← pair_ind, pair_smul_left _ _ pos.le]; simp
  simp only [degreeSubLevelRank, e, I, tilt, weighted, M, excess_eq_rank_sub_rank_inf₂]
  split_ifs <;> first | linarith | (rw [inf_idem]; linarith)

theorem Chain.eventually_lt {c : Chain C} (h : IsDegree C d) (f : c.heat d ≠ ∞) (j) (pos : 0 < ε) : ∃ δ > 0, ∀ x, C x → dist x (c j) ≤ δ → d x ≤ d (c j) + ε := by
  let t := ((c.heat d).toReal + 1) / ε
  have p : 0 < t := by positivity
  refine ⟨(t ^ 2)⁻¹, by positivity, fun x m l => le_of_mul_le_mul_left ?_ p⟩
  have A := (ENNReal.ofReal_le_iff_le_toReal f).1 (c.deg_sub_le_chainInstability h m j p)
  have B : t * ε = _ := div_mul_cancel₀ _ pos.ne'
  have : t ^ 2 * dist x (c j) ≤ 1 := by grw [l]; exact mul_inv_le_one
  linarith [mul_pos p pos]

def HalfBounded (C : α → Prop) (d : α → ℝ) (up : Bool) (a : α) : Prop := Bounded (fun x => C x ∧ if up then a ≤ x else x ≤ a) d a

theorem Bounded.half (h : Bounded C d a) (up) : HalfBounded C d up a := h.imp fun _ k x m => k x m.1

theorem IsDegree.bounded (h : IsDegree C d) (p : HalfBounded C d true a) (q : HalfBounded C d false a) (m : C a) : Bounded C d a := by
  obtain ⟨K, A, B⟩ := (p.eventually.and q.eventually).exists
  refine ⟨K, fun x n => ?_⟩
  have A := A _ ⟨h.isLat.sup n m, le_sup_right⟩
  have B := B _ ⟨h.isLat.inf n m, inf_le_right⟩
  rw [dist_comm, dist_of_le le_sup_right] at A
  rw [dist_of_le inf_le_right] at B
  rw [dist_eq_rk]; linarith [h.super n m]

theorem IsClosedDegree.halfBounded_step [CompleteSpace α] (h : IsClosedDegree C d) (p : HarderNarasimhanLattice.Pair C a b) (v) {up : Bool}
    (k : HalfBounded C d up (if up then b else a)) : HalfBounded C d up (h.hn.step a b v) := by
  obtain ⟨⟨-, l, r⟩, M⟩ := (h.isGreatest_step p v).1
  obtain ⟨K, q, q', A⟩ := ((eventually_ge_atTop v).and ((eventually_ge_atTop (-v)).and k.eventually)).exists
  generalize h.hn.step a b v = s at *
  refine ⟨K, fun x ⟨m, n⟩ => ?_⟩
  cases up <;> simp only [Bool.false_eq_true, ite_false, ite_true, tilt] at n A M
  · have A := A _ ⟨h.isLat.inf m p.1, inf_le_right⟩
    rw [dist_of_le inf_le_right] at A
    rw [dist_of_le n, show rk x = rk (x ⊔ a) + rk (x ⊓ a) - rk a by linarith [rk_sup_add_inf x a]]
    nlinarith [M _ ⟨h.isLat.sup m p.1, le_sup_right, (sup_le n l).trans r⟩, h.super m p.1, rk_mono (sup_le n l)]
  · have A := A _ ⟨h.isLat.sup m p.2, le_sup_right⟩
    rw [dist_comm, dist_of_le le_sup_right] at A
    rw [dist_comm, dist_of_le n, show rk x = rk (x ⊔ b) + rk (x ⊓ b) - rk b by linarith [rk_sup_add_inf x b]]
    nlinarith [M _ ⟨h.isLat.inf m p.2, l.trans (le_inf n r), inf_le_right⟩, h.super m p.2, rk_mono (le_inf n r)]

theorem Chain.tail_le {c c' : Chain C} (h : IsDegree C d) (le : c ≤ c') (j u) :
    tail C d (c j) (c (j + 1)) u ≤ ∑ i ∈ .range c'.n, tail C d (c' i) (c' (i + 1)) u := by
  obtain l | l := lt_or_ge j c.n
  · exact (Finset.single_le_sum (f := fun j => tail C d (c j) (c (j + 1)) u) (by simp) (Finset.mem_range.2 l)).trans
      (sum_le_sum le (tail C d · · u) (fun _ => tail_self) fun _ _ _ p q r => h.tail_le_add p q r u)
  · simp [c.eq_top l, c.eq_top (l.trans j.le_succ)]

namespace DegreeData
variable {X : Directions D E} {V : DegreeData α X} {c c' c'' : Chain V.Fin} {y z : ℕ → Chain V.Fin} {P : Mixture D} {χ : D → D → ℝ}
  {p : Module.Dual ℝ E} {T : Finset (Mixture D)}

theorem Tends.limsup_tail (t : V.Tends y atTop c) (h : IsDegree V.Fin (V.along p)) (f : c.heat (V.along p) ≠ ∞) (j u) :
    limsup (fun k => tail V.Fin (V.along p) (y k j) (y k (j + 1)) u) atTop ≤ tail V.Fin (V.along p) (c j) (c (j + 1)) u := by
  refine ENNReal.le_of_forall_pos_le_add fun ε pos _ => limsup_le_of_le (by isBoundedDefault) ?_
  have pos : (0 : ℝ) < ε / 3 := by positivity
  have g : c.heat (tilt (V.along p) u) ≠ ∞ := ENNReal.sum_ne_top.2 fun j _ => by
    have := ne_top_of_le_ne_top f (c.pieceMeanSquareSlope_le j)
    simpa [pieceMeanSquareSlope_eq_add (c.mem _) (c.mem _) (c.le_succ j) (rank_mul_slope _ (c.le_succ j))] using this
  choose δ q near using fun j => Chain.eventually_lt (h.tilt u) g j pos
  have H j := (Metric.tendsto_nhds.1 (t.step j) _ (q j)).and
    (((t.along p j).sub ((tendsto_rk (t.step j)).const_mul u)).eventually_const_lt (sub_lt_self _ pos))
  filter_upwards [H j, H (j + 1)] with k A B
  refine gain_le fun x m l r => ?_
  have n := h.isLat.inf m (c.mem (j + 1))
  have a := near j _ (h.isLat.inf n (c.mem j)) <| by
    rw [dist_of_le inf_le_right, inf_assoc, inf_eq_right.2 (c.le_succ j), inf_comm, ← excess_eq_rank_sub_rank_inf₂]
    grw [← l, excess_le_dist₂, dist_comm]; exact A.1.le
  have b := near (j + 1) _ (h.isLat.sup m (c.mem (j + 1))) <| by
    rw [dist_comm, dist_of_le le_sup_right, ← exc]
    grw [r, excess_le_dist₂]; exact B.1.le
  refine ofReal_le_add (le_gain (h.isLat.sup n (c.mem j)) le_sup_right (sup_le inf_le_right (c.le_succ j)) le_rfl) ENNReal.ofReal_coe_nnreal.le ?_
  have s := (h.tilt u).super m (c.mem (j + 1))
  have s' := (h.tilt u).super n (c.mem j)
  split_ifs <;> simp only [tilt] at a b s s' ⊢ <;> linarith [A.2, B.2]

theorem Tends.pieceMeanSquareSlope_le (t : V.Tends y atTop c) (h : IsDegree V.Fin (V.along p)) (f : c.heat (V.along p) ≠ ∞) (le : ∀ k, ∀ᶠ N in atTop, y k ≤ z N)
    {K : ℝ} (bdd : ∀ N, (z N).heat (V.along p) ≤ .ofReal K) (j) (pos : 0 < ε) :
    ∀ᶠ k in atTop, pieceMeanSquareSlope V.Fin (V.along p) (y k j) (y k (j + 1)) ≤ pieceMeanSquareSlope V.Fin (V.along p) (c j) (c (j + 1)) + .ofReal ε := by
  refine (eventually_lt_of_limsup_lt (lt_of_le_of_lt ?_ (ENNReal.lt_add_right (ne_top_of_le_ne_top f (c.pieceMeanSquareSlope_le j)) (by simpa)))).mono
    fun _ => le_of_lt
  simp only [Chain.heat, pieceMeanSquareSlope_eq, ← lintegral_const_mul _ measurable_tail] at bdd ⊢
  refine (limsup_lintegral_le (fun u => liminf (fun N => ∑ i ∈ .range (z N).n, 2 * tail V.Fin (V.along p) (z N i) (z N (i + 1)) u) atTop) (by fun_prop)
    (fun k => .of_forall fun u => le_liminf_of_le (by isBoundedDefault) ((le k).mono fun N l => ?_)) ?_).trans (lintegral_mono fun u => ?_)
  · rw [← Finset.mul_sum]; exact mul_le_mul_right (Chain.tail_le h l j u) _
  · refine ne_top_of_le_ne_top (b := .ofReal K) (by simp) ((lintegral_liminf_le (by fun_prop)).trans (liminf_le_of_frequently_le' (.of_forall fun N => ?_)))
    rw [lintegral_finsetSum _ fun _ _ => by fun_prop]; exact bdd N
  · rw [ENNReal.limsup_const_mul_of_ne_top (by simp)]; exact mul_le_mul_right (t.limsup_tail h f j u) _

variable (V) in
structure Near (P : Mixture D) (T : Finset (Mixture D)) (ε : ℝ) (c' c : Chain V.Fin) : Prop where
  n : c'.n = c.n
  finite : V.FiniteMeanSquareSlope c'
  close : ∀ j < c.n, dist (c' j) (c j) ≤ ε ∧ V.along (X.mix P) (c j) - ε ≤ V.along (X.mix P) (c' j) ∧
    ∀ R ∈ T, pieceMeanSquareSlope V.Fin (V.along (X.mix R)) (c' j) (c' (j + 1)) ≤ pieceMeanSquareSlope V.Fin (V.along (X.mix R)) (c j) (c (j + 1)) + .ofReal ε

theorem Near.trans (pos : 0 < ε) (h : V.Near P T (ε / 2) c'' c') (k : V.Near P T (ε / 2) c' c) : V.Near P T ε c'' c := by
  refine ⟨h.n.trans k.n, h.finite, fun j l => ?_⟩
  obtain ⟨p, q, r⟩ := h.close j (k.n ▸ l)
  obtain ⟨p', q', r'⟩ := k.close j l
  refine ⟨by linarith [dist_triangle (c'' j) (c' j) (c j)], by linarith, fun R m => ?_⟩
  grw [r R m, r' R m, add_assoc, ← ENNReal.ofReal_add (half_pos pos).le (half_pos pos).le, add_halves]

namespace Cools
variable [CompleteSpace α] [FiniteDimensional ℝ E] [Nonempty D] (h : V.Cools χ) (pos : P.Positive X.forms) (f : V.FiniteMeanSquareSlope c) (T)
include h pos f

theorem exists_finiteSecondMoment_le (R) : ∃ K, ∀ c' ≥ c, c'.heat (V.along (X.mix P)) = c.heat (V.along (X.mix P)) → c'.heat (V.along (X.mix R)) ≤ .ofReal K := by
  obtain ⟨K, R', a⟩ := pos.exists_le R
  refine ⟨K ^ 2 * V.heat c (X.mix P) - 2 * V.rise c χ R' R, fun c' l e => ?_⟩
  have g : V.FiniteMeanSquareSlope c' := h.finiteHeat pos (e ▸ f.mix P)
  have := h.finiteSecondMoment_add_rise_le R R' g
  rw [← Directions.agree_iff.1 a, X.mix_smul, V.finiteSecondMoment_smul _ _ K.coe_nonneg, show V.heat c' (X.mix P) = V.heat c (X.mix P) by rw [heat, e, heat]] at this
  exact (ofReal_chainInstability (g.mix R)).ge.trans (ENNReal.ofReal_le_ofReal (by linarith [rise_mono (χ := χ) (P := R) (P' := R') l]))

theorem exists_moved (up : Bool) (εpos : 0 < ε) : ∃ c', V.Near P T ε c' c ∧ ∀ j up',
    HalfBounded V.Fin (V.along (X.mix P)) up' (c (j + up.toNat + up'.toNat - 1)) → HalfBounded V.Fin (V.along (X.mix P)) up' (c' j) := by
  have can := h.bounded.canCool pos
  have cl := can.toIsClosedDegree
  have := cl.isComplete
  let v (k : ℕ) : ℝ := if up then k else -k
  let s k i := cl.hn.step (c i) (c (i + 1)) (v k)
  have M k i : s k i ∈ maximisers _ _ := (cl.isGreatest_step (c.pair i) _).1
  let w k j := if j = 0 then ⊥ else if c.n ≤ j then ⊤ else s k (j + up.toNat - 1)
  let y k : Chain V.Fin := ⟨c.n, w k, monotone_nat_of_le_succ fun j => by
      simp only [w]; split_ifs <;> first | omega | contradiction | exact bot_le | exact le_top |
        exact (M ..).1.2.2.trans ((c.monotone (by omega)).trans (M ..).1.2.1),
    rfl, by have := c.top; by_cases e : c.n = 0 <;> simp_all [w], fun j => by simp only [w]; split_ifs; exacts [V.isLat.bot, V.isLat.top, (M ..).1.1]⟩
  have H j : Tendsto (w · j) atTop (𝓝 (c j)) ∧ ∀ k, V.along (X.mix P) (c j) ≤ V.along (X.mix P) (w k j) := by
    obtain _ | j := j
    · simp [w]
    by_cases q : c.n ≤ j + 1
    · simp [w, q, c.eq_top q]
    simp only [w, q, j.add_one_ne_zero, ite_false]
    rw [tendsto_iff_dist_tendsto_zero]
    cases up
    · refine ⟨?_, fun k => ?_⟩
      · simpa [dist_of_le (M _ j).1.2.2] using! ((cl.hn.tendsto_step_atBot (c.pair j)).comp
          (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)).const_sub (rk (c (j + 1)))
      · have := (M k j).2 _ ⟨c.mem _, c.le_succ j, le_rfl⟩
        simp [tilt, v] at this ⊢; nlinarith [rk_mono (M k j).1.2.2, k.cast_nonneg (α := ℝ)]
    · refine ⟨?_, fun k => ?_⟩
      · simpa [dist_comm _ (c _), dist_of_le (M _ _).1.2.1] using! ((cl.hn.tendsto_step_atTop (c.pair (j + 1))).comp
          tendsto_natCast_atTop_atTop).sub_const (rk (c (j + 1)))
      · have := (M k (j + 1)).2 _ ⟨c.mem _, le_rfl, c.le_succ _⟩
        simp [tilt, v] at this ⊢; nlinarith [rk_mono (M k (j + 1)).1.2.1, k.cast_nonneg (α := ℝ)]
  have t : V.Tends y atTop c := ⟨fun _ => rfl, fun j => (H j).1, fun p j =>
    V.tendsto_along p pos (H j).1 (.of_forall fun k => (y k).mem j) fun r l => .of_forall fun k => l.le.trans ((H j).2 k)⟩
  have anti (N : ℕ) : Antitone fun i : ℕ => (N - i : ℝ) := fun _ _ _ => by dsimp only; gcongr
  let z N := (cl.splits c (anti N) (2 * N)).chain
  have e N : (z N).heat _ = _ := cl.chainInstability_splits c (anti N) (2 * N)
  have g N : V.FiniteMeanSquareSlope (z N) := h.finiteHeat pos (e N ▸ f.mix P)
  have le k : ∀ᶠ N in atTop, y k ≤ z N := (eventually_gt_atTop k).mono fun N l => range_subset_iff.2 fun j => by
    simp only [y, w]; split_ifs
    exacts [⟨_, Chain.bot _⟩, ⟨_, Chain.top _⟩, ⟨_, (Chain.Splits.chain_apply (i := if up then N - k else N + k) _ (j + up.toNat - 1) (by grind)).trans <|
      (cl.steps_eq (by grind) (by grind)).trans (by cases up <;> simp [s, v, l.le])⟩]
  choose K B using h.exists_finiteSecondMoment_le pos f
  obtain ⟨k, near⟩ := ((Finset.range c.n).eventually_all.2 fun j _ => ((t.step j).eventually (Metric.closedBall_mem_nhds _ εpos)).and
    (T.eventually_all.2 fun R _ => t.pieceMeanSquareSlope_le (V.isDegree_mix R) (f.mix R) le (fun N => B R _ (Chain.Splits.le_chain _) (e N)) j εpos)).exists
  simp only [Finset.mem_range] at near
  refine ⟨y k, ⟨rfl, (g _).of_le (le k).exists.choose_spec, fun j l => ⟨(near j l).1, (sub_le_self _ εpos.le).trans ((H j).2 k), (near j l).2⟩⟩,
    fun j up' b => ?_⟩
  simp only [y, w]; split_ifs
  exacts [can.bounded_bot.half _, can.bounded_top.half _, cl.halfBounded_step (c.pair _) _ (by rw [← apply_ite c]; convert b using 2; cases up' <;> grind)]

theorem exists_near (εpos : 0 < ε) : ∃ c', V.Near P T ε c' c ∧ ∀ j, Bounded V.Fin (V.along (X.mix P)) (c' j) := by
  have can := h.bounded.canCool pos
  suffices H : ∀ k, ∃ c', V.Near P T ε c' c ∧ ∀ j, (c.n ≤ j + k → HalfBounded V.Fin (V.along (X.mix P)) true (c' j)) ∧
      (j + c.n < k → HalfBounded V.Fin (V.along (X.mix P)) false (c' j)) by
    obtain ⟨c', n, b⟩ := H (2 * c.n)
    exact ⟨c', n, fun j => (lt_or_ge j c.n).elim (fun _ => can.bounded ((b j).1 (by omega)) ((b j).2 (by omega)) (c'.mem j))
      fun l => c'.eq_top (n.n ▸ l) ▸ can.bounded_top⟩
  intro k
  induction k generalizing ε with
  | zero => exact ⟨c, ⟨rfl, f, by simp [εpos.le]⟩, fun j => ⟨fun l => c.eq_top (j := j) l ▸ can.bounded_top.half _, by simp⟩⟩
  | succ k ih =>
    obtain ⟨c', n, b⟩ := ih (half_pos εpos)
    obtain ⟨c'', n', b'⟩ := h.exists_moved T pos n.finite (k < c.n) (half_pos εpos)
    refine ⟨c'', n'.trans εpos n, fun j => ⟨fun l => b' _ _ ((b _).1 ?_), fun l => ?_⟩⟩
    · by_cases q : k < c.n <;> simp [q] <;> omega
    obtain _ | j := j
    exacts [c''.bot ▸ can.bounded_bot.half _, b' _ _ ((b _).2 (by simp [show ¬k < c.n by omega]; omega))]

theorem exists_bounded : ∃ y : ℕ → Chain V.Fin, V.Tends y atTop c ∧ (∀ k, V.FiniteMeanSquareSlope (y k)) ∧ (∀ k j, Bounded V.Fin (V.along (X.mix P)) (y k j)) ∧
    (∀ B : LinearMap.BilinForm ℝ E, Tendsto (fun k => V.mean (y k) fun g => B g g) atTop (𝓝 (V.mean c fun g => B g g))) ∧
    ∀ R, R = P ∨ R ∈ T → ∀ ε > 0, ∀ᶠ k in atTop, V.heat (y k) (X.mix R) ≤ V.heat c (X.mix R) + ε := by
  classical
  obtain ⟨J, v, -, e, i⟩ := exists_linearIndependent' ℝ X.ev
  have := @Fintype.ofFinite J i.finite
  obtain ⟨δ, -, δpos, lim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose y n b using fun k => h.exists_near (insert P T ∪ .image (fun j => dirac (v j)) .univ) pos f (δpos k)
  have top {j} (l : c.n ≤ j) k : y k j = c j := by rw [c.eq_top l, (y k).eq_top ((n k).n ▸ l)]
  have step j : Tendsto (y · j) atTop (𝓝 (c j)) := (lt_or_ge j c.n).elim
    (fun l => tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun k => ((n k).close j l).1) lim)) fun l => by simp [top l]
  have t : V.Tends y atTop c := ⟨fun k => (n k).n, step, fun p j => (lt_or_ge j c.n).elim (fun l => V.tendsto_along p pos (step j)
    (.of_forall fun k => (y k).mem j) fun r q => (lim.eventually_le_const (sub_pos.2 q)).mono fun k _ => by linarith [((n k).close j l).2.1])
      fun l => by simp [top l]⟩
  refine ⟨y, t, fun k => (n k).finite, b, fun B => ?_, fun R m ε εpos => ?_⟩
  · simp only [mean, t.n]
    refine tendsto_finsetSum _ fun j m => ?_
    by_cases z : c.rank j = 0; swap
    · exact (t.rank j).mul (tendsto_bilin (t.chern z) B)
    suffices H : ∀ p : Module.Dual ℝ E, Tendsto (fun k => p (√((y k).rank j) • V.chern (y k) j)) atTop (𝓝 (p 0)) by
      simpa [z, ← mul_assoc] using tendsto_bilin H B
    intro p
    induction (e.trans X.span_ev).ge (Submodule.mem_top (x := p)) using Submodule.span_induction with
    | zero => exact tendsto_const_nhds
    | add _ _ _ _ a b => exact a.add b
    | smul r _ _ a => exact a.const_mul r
    | mem _ r =>
      obtain ⟨x, rfl⟩ := r
      rw [map_zero]
      refine squeeze_zero_norm (fun k => Real.abs_le_sqrt (y := δ k) ?_) (by simpa using lim.sqrt)
      have := ((n k).close j (Finset.mem_range.1 m)).2.2 (dirac (v x)) (by simp)
      rw [eq_of_le_of_rk_le (c.le_succ j) (sub_eq_zero.1 z).le, pieceMeanSquareSlope_self, zero_add,
        pieceMeanSquareSlope_eq_add ((y k).mem _) ((y k).mem _) ((y k).le_succ j) (V.mul_chern (y k) _ j), ← Chain.rank] at this
      simpa [mul_pow] using (ENNReal.ofReal_le_ofReal_iff (δpos k).le).1 (le_add_self.trans this)
  · filter_upwards [(lim.const_mul (c.n : ℝ)).eventually_le_const (u := ε) (by simpa)] with k l
    refine ENNReal.toReal_le_of_le_ofReal (add_nonneg (V.finiteSecondMoment_nonneg ..) εpos.le) ?_
    grw [ENNReal.ofReal_add (V.finiteSecondMoment_nonneg ..) εpos.le, ofReal_chainInstability (f.mix R), Chain.heat, t.n,
      Finset.sum_le_sum fun j q => ((n k).close j (Finset.mem_range.1 q)).2.2 R (by grind), ← l]
    simp [Finset.sum_add_distrib, Chain.heat]

end Cools
end DegreeData
end GaussianFoundations.Points.Construction.SlopeInstability
