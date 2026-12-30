import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Sheaves.Bogomolov.WeightedFiltration.PieceIntegrals
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Sheaves.OptimalSubsheaf
noncomputable section
namespace SteinbergRankThree.Isogeny.Sheaf.MeanPreservingPlacing
open GaussianFoundations Lin.Sub MeasureTheory Finset Filter Topology
open scoped UpperHalfPlane
variable {K : Lin} [Ranked K] [Scalars K] {ν ι α : Type} [Fintype ν] [Fintype ι] [Fintype α] {τ : Bool → ℍ} {V : ι → Twist τ ν}
  {Z Z' : Cls ν} {R T : ℝ} {n i : ℕ} {F : ℕ → Subsheaf K ν ι} {P : ℝ → Subsheaf K ν ι}

theorem nonneg_of_pos (z : Z.Pos) : Z.Nonneg := fun f => (z f).posSemidef

theorem nonneg_add (z : Z.Pos) (z' : Z'.Nonneg) : (Z + Z').Nonneg := fun f => (z f).posSemidef.add (z' f)

theorem exists_isWeightedMaximiser [Complete K] (z : Z.Pos) (t : 0 ≤ T) {F : α → Subsheaf K ν ι} (h : ∀ a, Algebraic V (F a)) : ∃ P, IsWeightedMaximiser V Z T F P := by
  let φ (u : ℝ) (S : Subsheaf K ν ι) := T * ∑ a, rk (S ⊓ F a) - u * rk S
  have s {u v} (l : u ≤ v) (S U) : φ v S + φ u U ≤ φ v (S ⊓ U) + φ u (S ⊔ U) := by
    have : ∑ a, (rk (S ⊓ F a) + rk (U ⊓ F a)) ≤ ∑ a, (rk ((S ⊔ U) ⊓ F a) + rk (S ⊓ U ⊓ F a)) := sum_le_sum fun a _ => by
      rw [← rk_sup_add_inf]; gcongr rk ?_ + rk ?_ <;> order
    simp only [sum_add_distrib, φ] at this ⊢
    linear_combination T * this + (v - u) * rk_mono (inf_le_left (a := S) (b := U)) + u * rk_sup_add_inf S U
  have e (u) : ∃ S, IsBest V ⊥ ⊤ S Z (φ u) := by
    refine exists_isBest algebraic_bot bot_le z (LipschitzWith.of_le_add_mul' (T * Fintype.card α + |u|) fun S U => ?_) (s le_rfl)
    have : ∑ a, rk (S ⊓ F a) ≤ ∑ a, (rk (U ⊓ F a) + dist S U) := sum_le_sum fun a _ => by
      linarith [rk_le_rk_add_excess (S ⊓ F a) (U ⊓ F a), excess_inf_right_le S U (F a), excess_le_dist₂ S U]
    have k : |u * (rk S - rk U)| ≤ |u| * dist S U := by grw [abs_mul, abs_rk_sub_le]
    simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, φ] at this ⊢
    linear_combination T * this + (abs_le.1 k).1
  choose P p using e
  exact ⟨P, z, t, h, fun u v l => (p v).mono (p u) (nonneg_of_pos z) (s l _ _), fun u => (p u).mem.1, fun u S a => by
    simpa only [weighted, add_sub_assoc] using (p u).le S ⟨a, bot_le, le_top⟩⟩

variable (V n F) in
structure IsFlag : Prop where
  anti : Antitone F
  zero : F 0 = ⊤
  last : F n = ⊥
  algebraic (j : ℕ) : Algebraic V (F j)

def level (T : ℝ) (i : ℕ) : ℝ := (i + 1 / 2) * T

namespace IsFlag
variable (h : IsFlag V n F)
include h

theorem piece (j) : IsPiece V (F (j + 1)) (F j) := ⟨h.algebraic _, h.algebraic _, h.anti j.le_succ⟩

variable [Complete K]

theorem weighted_eq (u S) :
    weighted V Z T (fun a : Fin n => F a) u S = ∑ j ∈ range n, degSubSlopeMulRank V (S ⊓ F (j + 1)) (S ⊓ F j) Z (u - (j + 1) * T) := by
  rw [sum_range_induction _ fun k => (cls V S).deg Z - (cls V (S ⊓ F k)).deg Z + T * ∑ a ∈ range k, rk (S ⊓ F a) - u * rk S + (u - k * T) * rk (S ⊓ F k)]
  · simp [h.last, weighted, zero_deg, rk_bot, sum_range]
  · simp [h.zero]
  · intro k _; simp only [sum_range_succ, degSubSlopeMulRank, sub_deg]; push_cast; ring

theorem near (c : IsWeightedMaximiser V Z T (fun a : Fin n => F a) P) (l : i ≤ n) :
    (cls V (F i)).deg Z + T / 2 * dist (P (level T i)) (F i) ≤ (cls V (P (level T i))).deg Z := by
  have b := c.best (level T i) _ (h.algebraic i)
  generalize P (level T i) = S at *
  have e (k) (l : i ≤ k) : ∑ a ∈ range (k + 1), (rk (S ⊓ F a) - rk (F i ⊓ F a)) + dist S (F i) / 2 ≤ (i + 1 / 2) * (rk S - rk (F i)) := by
    induction k, l using Nat.le_induction with
    | base =>
      have := sum_le_card_nsmul (range i) (fun a => rk (S ⊓ F a) - rk (F i ⊓ F a)) (rk S - rk (F i)) fun a m => by
        rw [inf_eq_left.2 (h.anti (mem_range.1 m).le)]; grw [inf_le_left]
      rw [card_range, nsmul_eq_mul] at this
      rw [sum_range_succ, inf_idem, dist_eq_rk]; linarith [rk_sup_add_inf S (F i)]
    | succ k l e => rw [sum_range_succ, inf_eq_right.2 (h.anti (l.trans k.le_succ))]; linarith [rk_mono (inf_le_right (a := S) (b := F (k + 1)))]
  have := e n l
  have t := c.nonneg
  rw [sum_range_succ, h.last, inf_bot_eq, inf_bot_eq, sum_range, sum_sub_distrib] at this
  unfold weighted level at b; linear_combination b + T * this

theorem deg_le_rise (c : IsWeightedMaximiser V Z T (fun a : Fin n => F a) P) (z : Z'.Nonneg) (t : 0 < T) (r : 2 * R ≤ T) (u) :
    (cls V (P u)).deg Z' ≤ ∑ j ∈ range n, rise V (F (j + 1)) (F j) Z Z' R (u - (j + 1) * T) := by
  have a : weighted V (Z + Z') T (fun a : Fin n => F a) u (P u) ≤ _ := (h.weighted_eq ..).trans_le (sum_le_sum fun j _ =>
    inf_le_gain (h.algebraic _) (h.algebraic _) (h.piece j).le (nonneg_add c.pos z) (c.algebraic u) _)
  refine le_of_forall_pos_le_add fun δ p => ?_
  obtain ⟨ε, p, q⟩ := exists_pos_mul_lt p n
  obtain ⟨i, k⟩ : ∃ i, ∀ j : ℕ, j < i ↔ (j + 3 / 2) * T < u := ⟨⌈u / T - 3 / 2⌉₊, fun j => by rw [Nat.lt_ceil, lt_sub_iff_add_lt, lt_div_iff₀ t]⟩
  obtain ⟨S, ⟨s, l, m⟩, g⟩ : ∃ S ∈ between V (F (i + 1)) (F i),
      gain V (F (i + 1)) (F i) Z (u - (i + 1) * T) - ε < degSubSlopeMulRank V (F (i + 1)) S Z (u - (i + 1) * T) := by
    by_contra! e; linarith [gain_le (h.algebraic _) (h.piece i).le e]
  have b : ∑ j ∈ range n, (gain V (F (j + 1)) (F j) (Z + Z') (u - (j + 1) * T) - rise V (F (j + 1)) (F j) Z Z' R (u - (j + 1) * T) - ε) ≤
      weighted V Z T (fun a : Fin n => F a) u (P u) := by
    refine le_trans ?_ (c.best u S s); rw [h.weighted_eq]; refine sum_le_sum fun j _ => ?_
    rcases lt_trichotomy j i with e | rfl | e
    · have := (k j).1 e
      rw [gain_sub_rise, Set.indicator_of_notMem (by simp; linarith), Set.indicator_of_notMem fun x => by linarith [x.2],
        inf_eq_left.2 (m.trans (h.anti e)), inf_eq_left.2 (m.trans (h.anti e.le))]
      simp [degSubSlopeMulRank, zero_deg, p.le]
    · grw [inf_eq_left.2 m, inf_eq_right.2 l, (h.piece j).gain_sub_rise_le (nonneg_of_pos c.pos)]; exact g.le
    · have := not_lt.1 ((k i).not.1 (lt_irrefl i))
      have : (i + 1) * T ≤ j * T := by gcongr; exact_mod_cast e
      rw [gain_sub_rise, Set.indicator_of_mem (by simp; linarith), Set.indicator_of_notMem fun x => by linarith [x.1],
        inf_eq_right.2 ((h.anti e).trans l), inf_eq_right.2 ((h.anti (by omega)).trans l)]
      linarith
  simp only [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, weighted, deg_add] at a b; linarith

theorem integral_le (c : IsWeightedMaximiser V Z T (fun a : Fin n => F a) P) (z : Z'.Nonneg) (p : 0 ≤ R) (r : 2 * R < T)
    (e : ∀ j < n, Integrable (excess V (F (j + 1)) (F j) (Z + Z'))) :
    (∫ v in level T 0..level T n, (cls V (P v)).deg Z') + level T 0 * (cls V (⊤ : Subsheaf K ν ι)).deg Z' - T * ∑ a : Fin n, (cls V (F a)).deg Z' ≤
      ∑ j ∈ range n, ((∫ u, excess V (F (j + 1)) (F j) (Z + Z') u) - ∫ u in -R..R, excess V (F (j + 1)) (F j) Z u) := by
  have t : 0 < T := by linarith
  have k (j : ℕ) (a b) : IntervalIntegrable (fun u => rise V (F (j + 1)) (F j) Z Z' R (u - (j + 1) * T)) volume a b := by
    simpa using ((h.piece j).integrable_rise (nonneg_of_pos c.pos) (nonneg_add c.pos z) (a - (j + 1) * T) (b - (j + 1) * T)).comp_sub_right ((j + 1) * T)
  obtain ⟨Q, q⟩ := exists_integral c (level T 0) (level T n)
  have a := intervalIntegral.integral_mono (by unfold level; gcongr; simp) (q Z').1
    (by simpa only [sum_fn] using IntervalIntegrable.sum (range n) fun j _ => k j _ _) (h.deg_le_rise c z t r.le)
  rw [intervalIntegral.integral_finsetSum fun j _ => k j _ _] at a
  simp only [intervalIntegral.integral_comp_sub_right] at a
  have b := a.trans (sum_le_sum fun j m => (h.piece j).integral_rise (nonneg_of_pos c.pos) (nonneg_add c.pos z) (e j (mem_range.1 m)) p
    (by have : 0 ≤ j * T := by positivity
        simp only [level, Nat.cast_zero]; linarith)
    (by have : (j + 1) * T ≤ n * T := by gcongr; exact_mod_cast mem_range.1 m
        unfold level; linarith))
  rw [sum_sub_distrib, sum_range_induction (fun j : ℕ => (level T 0 - (j + 1) * T) * (cls V (F j) - cls V (F (j + 1))).deg Z')
    fun k => level T 0 * (cls V (F 0)).deg Z' - T * ∑ a ∈ range k, (cls V (F a)).deg Z' - (level T 0 - k * T) * (cls V (F k)).deg Z'] at b
  · rw [h.zero, h.last, cls_bot, zero_deg, sum_range fun a => (cls V (F a)).deg Z'] at b; linarith
  · simp
  · intro k _; simp only [sum_range_succ, sub_deg]; push_cast; ring

theorem tendsto {P : ℝ → ℝ → Subsheaf K ν ι} (c : ∀ᶠ T in atTop, IsWeightedMaximiser V Z T (fun a : Fin n => F a) (P T)) (z : Z.Pos) (l : i ≤ n) (g) :
    Tendsto (fun T => tiltCls V Z g (P T (level T i))) atTop (𝓝 (tiltCls V Z g (F i))) := by
  have a : Tendsto (fun T => dist (P T (level T i)) (F i)) atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ (tendsto_id.const_div_atTop (2 * (gain V (⊥ : Subsheaf K ν ι) ⊤ Z 0 - (cls V (F i)).deg Z)))
    filter_upwards [c, eventually_gt_atTop 0] with T c t
    have := le_gain (nonneg_of_pos z) ⟨c.algebraic (level T i), bot_le, le_top⟩ 0
    rw [cls_bot, sub_zero (cls V _)] at this; rw [id, le_div_iff₀ t]; linarith [h.near c l]
  have b : Tendsto (fun T => cls V (P T (level T i))) atTop (𝓝 (cls V (F i))) := by
    refine tendsto_pi_nhds.2 fun f => tendsto_pi_nhds.2 fun j => tendsto_pi_nhds.2 fun k => Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε p => ?_
    obtain ⟨δ, p, e⟩ := (h.algebraic i).cls_near z p
    filter_upwards [c, a.eventually_le_const p] with T c d
    exact e _ (c.algebraic _) d (by linarith [h.near c l, mul_nonneg c.nonneg (dist_nonneg (x := P T (level T i)) (y := F i))]) f j k
  exact ((((continuous_rk.tendsto _).comp (tendsto_iff_dist_tendsto_zero.2 a)).smul_const g).sub (b.const_smul (2 : ℝ))).const_mul _

theorem ends (z : Z.Nonneg) : ∀ᶠ T in atTop, ∀ P, IsWeightedMaximiser V Z T (fun a : Fin n => F a) P → P (level T 0) = ⊤ ∧ P (level T n) = ⊥ := by
  obtain ⟨b, l⟩ := Finite.exists_le fun j => |(V j).cls.deg Z|
  filter_upwards [eventually_gt_atTop (2 * b)] with T t P c
  constructor <;> refine dist_le_zero.1 ?_
  · have x := h.near c n.zero_le
    have y := (c.algebraic (level T 0)).deg_le_top z fun j => (abs_le.1 (l j)).1
    rw [h.zero, cls_top, sum_deg] at x
    rw [dist_of_le le_top, rk_top, Nat.card_eq_fintype_card] at x ⊢; nlinarith
  · have x := h.near c le_rfl
    have y := (c.algebraic (level T n)).deg_le z fun j => (abs_le.1 (l j)).2
    rw [h.last, cls_bot, zero_deg] at x
    rw [dist_comm, dist_of_le bot_le, rk_bot] at x ⊢; nlinarith

theorem bogomolov (z : Z.Pos) (z' : Z'.Nonneg) (e : ∀ j < n, Integrable (excess V (F (j + 1)) (F j) (Z + Z')))
    {g : ℕ → Cls ν} (s : ∀ i f, (g i f).IsSymm) (p : 0 ≤ R) :
    (chernCls V Z - ∑ j ∈ range n, (tiltCls V Z (g j) (F j) - tiltCls V Z (g j) (F (j + 1)))).deg Z' ≤
      ∑ j ∈ range n, ((∫ u, excess V (F (j + 1)) (F j) (Z + Z') u) - ∫ u in -R..R, excess V (F (j + 1)) (F j) Z u) := by
  obtain ⟨P, c⟩ := ((eventually_ge_atTop (0 : ℝ)).mono fun T t => exists_isWeightedMaximiser z t fun a : Fin n => h.algebraic a).choice
  refine le_of_tendsto (((continuous_deg continuous_id).tendsto _).comp ((tendsto_finsetSum _ fun j m =>
    (h.tendsto c z (mem_range.1 m).le (g j)).sub (h.tendsto c z (mem_range.1 m) (g j))).const_sub _)) ?_
  filter_upwards [c, h.ends (nonneg_of_pos z), eventually_gt_atTop (2 * R)] with T c k r
  exact (bogomolov_cls c (u := level T) (fun _ _ _ => by have := c.nonneg; unfold level; gcongr) (k _ c).1 (k _ c).2 z' s).trans (h.integral_le c z' p r e)
