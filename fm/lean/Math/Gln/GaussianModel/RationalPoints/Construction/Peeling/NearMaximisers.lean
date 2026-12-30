import Gln.GaussianModel.RationalPoints.Construction.Peeling.EulerCharacteristic

noncomputable section
namespace GaussianFoundations.Points.Construction.Peel
open Filter Topology Set
variable {α : Type*} [Lattice α] [OrderBot α] [RankLattice α]

theorem exists_extreme {τ : Type*} [Nonempty τ] {f r : τ → ℝ} {K B : ℝ} (b : ∀ X, f X ≤ K) (lo : ∀ X, 0 ≤ r X) (hi : ∀ X, r X ≤ B) :
    ∃ (M : ℝ) (T : ℕ → τ), (∀ X, f X ≤ M) ∧ Tendsto (fun n => f (T n)) atTop (𝓝 M) ∧
      ∀ δ > 0, ∃ η > 0, ∀ᶠ n in atTop, M - η ≤ f (T n) ∧ ∀ U, M - 2 * η ≤ f U → r U ≤ r (T n) + δ := by
  have le := le_ciSup ⟨K, forall_mem_range.2 b⟩
  let S := {ρ | ∃ η > 0, ∀ X, iSup f - η ≤ f X → r X ≤ ρ}
  have bd : BddBelow S := ⟨0, fun ρ ⟨η, p, h⟩ => (exists_lt_of_lt_ciSup (sub_lt_self (iSup f) p)).elim fun X l => (lo X).trans (h X l.le)⟩
  obtain ⟨u, -, p, z⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have H (n) : ∃ X, iSup f - u n ≤ f X ∧ sInf S - u n < r X := by by_contra! h; linarith [csInf_le bd ⟨_, p n, h⟩, p n]
  choose T a c using H
  refine ⟨_, T, le, tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using z.const_sub (iSup f)) tendsto_const_nhds a fun _ => le _, fun δ q => ?_⟩
  obtain ⟨ρ, ⟨η, e, h⟩, l⟩ := Real.lt_sInf_add_pos (s := S) ⟨B, 1, one_pos, fun X _ => hi X⟩ (half_pos q)
  refine ⟨_, half_pos e, ?_⟩
  filter_upwards [z.eventually_le_const (half_pos e), z.eventually_le_const (half_pos q)] with n _ _
  exact ⟨by linarith [a n], fun U m => by linarith [h U (by linarith), c n]⟩

namespace Deg
variable (D : Deg α) {Y : α} {B : ℝ}

@[simps] def restrict (P : α → Prop) (bot : P ⊥) (sup : ∀ {X Y}, P X → P Y → P (X ⊔ Y)) (inf : ∀ {X Y}, P X → P Y → P (X ⊓ Y))
    (closed : IsClosed {X | P X}) : Deg α where
  C X := D.C X ∧ P X
  d := D.d
  bot := ⟨D.bot, bot⟩
  d_bot := D.d_bot
  sup x y := ⟨D.sup x.1 y.1, sup x.2 y.2⟩
  inf x y := ⟨D.inf x.1 y.1, inf x.2 y.2⟩
  super x y := D.super x.1 y.1
  bdd := D.bdd.imp fun _ h X x => h X x.1
  closed t := by simpa only [and_right_comm] using (D.closed t).and closed

theorem of_tendsto {X : ℕ → α} {g : ℕ → ℝ} {t : ℝ} (m : ∀ n, D.C (X n)) (x : Tendsto X atTop (𝓝 Y)) (l : ∀ n, g n ≤ D.d (X n)) (h : Tendsto g atTop (𝓝 t)) :
    D.C Y ∧ t ≤ D.d Y := D.of_near fun _ p =>
  let ⟨n, a, b⟩ := ((h.eventually_const_le (sub_lt_self t p)).and (x.eventually (Metric.closedBall_mem_nhds Y p))).exists; ⟨_, m n, a.trans (l n), b⟩

variable [CompleteSpace α]

theorem exists_greatest (b : ∀ X : α, rk X ≤ B) (s : ℝ) :
    ∃ Y, D.C Y ∧ ∀ X, D.C X → D.d X + s * rk X ≤ D.d Y + s * rk Y ∧ (D.d Y + s * rk Y ≤ D.d X + s * rk X → X ≤ Y) := by
  have : Nonempty {X // D.C X} := ⟨⊥, D.bot⟩
  obtain ⟨K, k⟩ := D.bdd
  obtain ⟨M, T, le, lim, h⟩ := exists_extreme (f := fun X : {X // D.C X} => D.d X + s * rk X.1)
    (fun X => add_le_add (k _ X.2) (mul_le_mul (le_abs_self s) (b X) (rk_nonneg _) (abs_nonneg s))) (rk_nonneg ·.1) (b ·.1)
  have H {δ} (p : 0 < δ) : ∃ η > 0, ∀ᶠ n in atTop, M - η ≤ D.d (T n) + s * rk (T n).1 ∧ ∀ X, D.C X → M - η ≤ D.d X + s * rk X → exc X (T n) ≤ δ :=
    (h δ p).imp fun η h => ⟨h.1, h.2.mono fun n h => ⟨h.1, fun X x l => sub_le_iff_le_add'.2 <| h.2 ⟨_, D.sup x (T n).2⟩ <| by
      linear_combination l + h.1 + le ⟨_, D.inf x (T n).2⟩ + D.super x (T n).2 - s * rk_sup_add_inf X (T n)⟩⟩
  obtain ⟨Y, t⟩ := cauchySeq_tendsto_of_complete (u := fun n => (T n).1) <| Metric.cauchySeq_iff'.2 fun δ p =>
    let ⟨_, _, h⟩ := H (div_pos p three_pos)
    (eventually_atTop.1 h).imp fun N h n l => by linarith [dist_eq_excess_add_excess (T n).1 (T N), (h n l).2 _ (T N).2 (h N le_rfl).1, (h N le_rfl).2 _ (T n).2 (h n l).1]
  obtain ⟨y, d⟩ := D.of_tendsto (fun n => (T n).2) t (by simp) (lim.sub (((continuous_rk.tendsto Y).comp t).const_mul s))
  refine ⟨Y, y, fun X x => ⟨by linarith [le ⟨X, x⟩], fun l => excess_eq_zero₂.1 ((le_of_forall_gt_imp_ge_of_dense fun δ p => ?_).antisymm (exc_nonneg ..))⟩⟩
  obtain ⟨η, q, h⟩ := H p
  exact le_of_tendsto (((show Continuous (exc X) by fun_prop).tendsto Y).comp t) (h.mono fun _ h => h.2 X x (by linarith))

theorem exists_bounded (b : ∀ X : α, rk X ≤ B) (y : D.C Y) : ∃ X : ℕ → α, (∀ n, D.Bounded (X n) ∧ D.d Y ≤ D.d (X n)) ∧ Tendsto X atTop (𝓝 Y) := by
  have H (n : ℕ) : ∃ X, D.C X ∧ ∀ S, D.C S → D.d S - n * dist S Y ≤ D.d X - n * dist X Y :=
    ((D.weigh [(2 * n, Y)]).exists_greatest b (-n)).imp fun X h => ⟨h.1, fun S s => by
      have := (h.2 S s).1; simp [weigh, dist_eq_two_mul_excess, excess_eq_rank_sub_rank_inf₂] at this ⊢; linarith⟩
  choose X x h using H
  obtain ⟨K, k⟩ := D.bdd
  have e (n) := h n Y y
  simp only [dist_self] at e
  refine ⟨X, fun n => ⟨⟨n, x n, n.cast_nonneg, fun {S} s => by linear_combination h n S s + (n : ℝ) * dist_triangle S (X n) Y⟩,
    by linear_combination e n + (n : ℝ) * dist_nonneg (x := X n) (y := Y)⟩, tendsto_iff_dist_tendsto_zero.2 ?_⟩
  exact squeeze_zero' (.of_forall fun _ => dist_nonneg) ((eventually_gt_atTop 0).mono fun n p => (le_div_iff₀ (Nat.cast_pos.2 p)).2 (by linarith [e n, k _ (x n)]))
    (tendsto_const_div_atTop_nhds_zero_nat (K - D.d Y))

end Deg
end GaussianFoundations.Points.Construction.Peel
