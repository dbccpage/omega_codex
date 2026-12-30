import Gln.GaussianModel.RationalPoints.Construction.Peeling.Defs

noncomputable section
namespace GaussianFoundations.Points.Construction.Peel
open Filter Topology Finset
variable {α β : Type*}

namespace Weights
variable {w : Weights α} {f g : α → ℝ} {C : α → Prop}

@[simp] theorem sum_nil : Weights.sum [] f = 0 := rfl
@[simp] theorem sum_cons (p) : Weights.sum (p :: w) f = p.1 * f p.2 + w.sum f := rfl
@[simp] theorem in_nil : WeightsInClass [] C := by simp [WeightsInClass]
@[simp] theorem in_cons {p} : WeightsInClass (p :: w) C ↔ C p.2 ∧ w.WeightsInClass C := List.forall_mem_cons
theorem WeightsInClass.mono {C' : α → Prop} (h : w.WeightsInClass C) (k : ∀ ⦃X⦄, C X → C' X) : w.WeightsInClass C' := fun p m => k (h p m)
theorem sum_add : w.sum (fun F => f F + g F) = w.sum f + w.sum g := by induction w <;> simp [*]; ring
theorem sum_sub : w.sum (fun F => f F - g F) = w.sum f - w.sum g := by induction w <;> simp [*]; ring
theorem sum_mul (t : ℝ) : w.sum (fun F => t * f F) = t * w.sum f := by induction w <;> simp [*]; ring

theorem WeightsInClass.sum_le (h : w.WeightsInClass C) (l : ∀ F, C F → f F ≤ g F) : w.sum f ≤ w.sum g :=
  List.sum_le_sum fun p m => mul_le_mul_of_nonneg_left (l _ (h p m)) p.1.2

theorem WeightsInClass.sum_eq (h : w.WeightsInClass C) (l : ∀ F, C F → f F = g F) : w.sum f = w.sum g :=
  (h.sum_le fun F m => (l F m).le).antisymm (h.sum_le fun F m => (l F m).ge)

theorem sum_le (l : ∀ F, f F ≤ g F) : w.sum f ≤ w.sum g := WeightsInClass.sum_le (C := fun _ => True) (fun _ _ => trivial) fun F _ => l F

def total (w : Weights α) : ℝ := w.sum fun _ => 1

theorem sum_const (t : ℝ) : w.sum (fun _ => t) = t * w.total := by simpa [total] using sum_mul (w := w) (f := fun _ => 1) t
theorem total_nonneg (w : Weights α) : 0 ≤ w.total := by simpa [sum_const] using sum_le (w := w) (f := fun _ => 0) (g := fun _ => 1) (by simp)

theorem continuous_sum {T : Type*} [TopologicalSpace T] {f : T → α → ℝ} (h : ∀ F, Continuous (f · F)) : Continuous fun t => w.sum (f t) :=
  continuous_list_sum _ fun p _ => (h p.2).const_mul _

end Weights

variable [Lattice α] [OrderBot α] [RankLattice α] [Lattice β] [OrderBot β] [RankLattice β] {X Y Y' S H N N' : α} {s h h' δ δ' K K' ε : ℝ}

theorem rk_inf_super (X Y F : α) : rk (X ⊓ F) + rk (Y ⊓ F) ≤ rk ((X ⊔ Y) ⊓ F) + rk (X ⊓ Y ⊓ F) := by
  rw [← rk_sup_add_inf]; gcongr 2 <;> order

theorem isClosed_add {T : Type*} [TopologicalSpace T] {C C' : T → Prop} {d d' : T → ℝ} (b : ∃ K, ∀ X, C X → d X ≤ K) (b' : ∃ K, ∀ X, C' X → d' X ≤ K)
    (c : ∀ t, IsClosed {X | C X ∧ t ≤ d X}) (c' : ∀ t, IsClosed {X | C' X ∧ t ≤ d' X}) (t : ℝ) : IsClosed {X | (C X ∧ C' X) ∧ t ≤ d X + d' X} := by
  obtain ⟨K, b⟩ := b; obtain ⟨K', b'⟩ := b'
  refine isClosed_of_closure_subset fun X m => ⟨⟨?_, ?_⟩, le_of_forall_pos_le_add fun ε p => ?_⟩
  · exact ((c (t - K')).closure_subset_iff.2 (fun Y k => by exact ⟨k.1.1, by linarith [k.2, b' Y k.1.2]⟩) m).1
  · exact ((c' (t - K)).closure_subset_iff.2 (fun Y k => by exact ⟨k.1.2, by linarith [k.2, b Y k.1.1]⟩) m).1
  by_contra! n
  rcases ((c (d X + ε / 2)).union (c' (d' X + ε / 2))).closure_subset_iff.2
    (fun Y k => by exact (le_or_gt _ _).imp (⟨k.1.1, ·⟩) fun l => ⟨k.1.2, by linarith [k.2]⟩) m with k | k <;> linarith [k.2]

namespace Deg
variable (D : Deg α)

theorem le_h0 (y : D.C Y) (y' : D.C Y') (x : D.C X) (l : Y ≤ X) (l' : X ≤ Y') (s : ℝ) : D.d X - D.d Y + s * (rk X - rk Y) ≤ D.h0 Y Y' s :=
  D.hn.le_h0 ⟨y, y', l.trans l'⟩ x l l' s

theorem h0_le (y : D.C Y) (y' : D.C Y') (l : Y ≤ Y') (k : ∀ X, D.C X → Y ≤ X → X ≤ Y' → D.d X - D.d Y + s * (rk X - rk Y) ≤ h) : D.h0 Y Y' s ≤ h :=
  D.hn.h0_le ⟨y, y', l⟩ k

theorem h1_eq (Y Y' s) : D.h1 Y Y' s = D.h0 Y Y' s - (D.d Y' - D.d Y + s * (rk Y' - rk Y)) := rfl

theorem of_near {t : ℝ} (k : ∀ ε > 0, ∃ X, D.C X ∧ t - ε ≤ D.d X ∧ dist X Y ≤ ε) : D.C Y ∧ t ≤ D.d Y := by
  have H {ε : ℝ} (p : 0 < ε) : D.C Y ∧ t - ε ≤ D.d Y := (D.closed _).closure_subset <| Metric.mem_closure_iff.2 fun δ q =>
    let ⟨X, a, b, c⟩ := k (min ε (δ / 2)) (by positivity); ⟨X, ⟨a, by grind⟩, by rw [dist_comm]; grind⟩
  exact ⟨(H one_pos).1, le_of_forall_sub_le fun _ p => (H p).2⟩

theorem exists_bound {t : ℝ} (h : D.C Y → D.d Y < t) : ∃ K ≥ 0, ∀ X, D.C X → D.d X ≤ t + K * dist X Y := by
  obtain ⟨η, q, k⟩ := Metric.isOpen_iff.1 (D.closed t).isOpen_compl Y fun m => (h m.1).not_ge m.2
  obtain ⟨B, b⟩ := D.bdd
  refine ⟨|B - t| / η, by positivity, fun X x => ?_⟩
  obtain l | l := lt_or_ge (dist X Y) η
  · exact le_add_of_le_of_nonneg (not_le.1 (not_and.1 (k l) x)).le (by positivity)
  · grw [← l, div_mul_cancel₀ _ q.ne', ← le_abs_self]; linarith [b X x]

theorem exists_approxSlopeBoundPrice (y : D.C Y) (p : 0 < δ) : ∃ K, D.ApproxSlopeBoundPrice Y δ K :=
  (D.exists_bound fun _ => lt_add_of_pos_right _ p).imp fun _ h => ⟨y, h.1, h.2 _⟩

def add (D' : Deg α) : Deg α where
  C X := D.C X ∧ D'.C X
  d X := D.d X + D'.d X
  bot := ⟨D.bot, D'.bot⟩
  d_bot := by simp [d_bot]
  sup x y := ⟨D.sup x.1 y.1, D'.sup x.2 y.2⟩
  inf x y := ⟨D.inf x.1 y.1, D'.inf x.2 y.2⟩
  super x y := by linarith [D.super x.1 y.1, D'.super x.2 y.2]
  bdd := let ⟨_, a⟩ := D.bdd; let ⟨_, b⟩ := D'.bdd; ⟨_, fun X x => add_le_add (a X x.1) (b X x.2)⟩
  closed := isClosed_add D.bdd D'.bdd D.closed D'.closed

def weigh (w : Weights α) : Deg α :=
  { D with
    d X := D.d X + w.sum fun F => rk (X ⊓ F)
    d_bot := by simp [d_bot, rk_bot, Weights.sum_const]
    super {X Y} x y := by
      have := Weights.sum_le (w := w) (rk_inf_super X Y)
      simp only [Weights.sum_add] at this; linarith [D.super x y]
    bdd := let ⟨K, a⟩ := D.bdd; ⟨K + w.sum rk, fun X x => add_le_add (a X x) (Weights.sum_le fun _ => rk_mono inf_le_right)⟩
    closed t := by
      simpa using isClosed_add (C' := fun _ => True) (d' := fun X => w.sum fun F => rk (X ⊓ F)) D.bdd
        ⟨w.sum rk, fun _ _ => Weights.sum_le fun _ => rk_mono inf_le_right⟩ D.closed
        (fun t => by simpa using isClosed_le continuous_const (Weights.continuous_sum fun _ => by fun_prop)) t }

variable {D}

namespace ApproxSlopeBoundPrice

theorem mono (p : D.ApproxSlopeBoundPrice Y δ K) (l : K ≤ K') : D.ApproxSlopeBoundPrice Y δ K' := ⟨p.mem, p.nonneg.trans l, fun x => (p.le x).trans (by gcongr)⟩

theorem between (p : D.ApproxSlopeBoundPrice Y δ K) (q : D.ApproxSlopeBoundPrice Y' δ K) (l : Y ≤ Y') (x : D.C X) (s : ℝ) :
    D.d X - D.d Y + s * (rk X - rk Y) ≤ D.h0 Y Y' s + 2 * δ + (K + |s|) * (exc Y X + exc X Y') := by
  have u := D.sup x p.mem
  have a := p.le (D.inf x p.mem)
  have b := q.le (D.sup x q.mem)
  have c := D.super u q.mem
  have e := rk_sup_add_inf (X ⊔ Y) Y'
  rw [dist_of_le inf_le_right] at a; rw [dist_comm, dist_of_le le_sup_right] at b; rw [sup_assoc, sup_eq_right.2 l] at c e
  have i := mul_le_mul_of_nonneg_right (neg_le_abs s) (exc_nonneg Y X)
  have j := mul_le_mul_of_nonneg_right (le_abs_self s) (exc_nonneg X Y')
  rw [excess_eq_rank_sub_rank_inf₂ Y X, inf_comm] at i ⊢; unfold exc at j ⊢
  linear_combination a + b + c + i + j + D.super x p.mem + D.le_h0 p.mem q.mem (D.inf u q.mem) (le_inf le_sup_right l) inf_le_right s -
    s * e - s * rk_sup_add_inf X Y

theorem h0_neg (p : D.ApproxSlopeBoundPrice Y 0 K) (y : D.C Y') (l : Y ≤ Y') (k : s ≤ -K) : D.h0 Y Y' s ≤ 0 := D.h0_le p.mem y l fun X x a _ => by
  have := p.le x; rw [dist_comm, dist_of_le a] at this; nlinarith [rk_mono a]

theorem h0_pos (p : D.ApproxSlopeBoundPrice Y' 0 K) (y : D.C Y) (l : Y ≤ Y') (k : K ≤ s) : D.h0 Y Y' s ≤ D.d Y' - D.d Y + s * (rk Y' - rk Y) :=
  D.h0_le y p.mem l fun X x _ a => by have := p.le x; rw [dist_of_le a] at this; nlinarith [rk_mono a]

end ApproxSlopeBoundPrice

theorem price_eventually_slopeTailBound (y : D.C Y) (p : 0 < δ) : ∀ᶠ K in atTop, D.ApproxSlopeBoundPrice Y δ K :=
  (D.exists_approxSlopeBoundPrice y p).elim fun K h => (eventually_ge_atTop K).mono fun _ => h.mono

theorem Bounded.mem (b : D.Bounded Y) : D.C Y := b.choose_spec.mem
theorem Bounded.eventually (b : D.Bounded Y) : ∀ᶠ K in atTop, D.ApproxSlopeBoundPrice Y 0 K := b.elim fun K h => (eventually_ge_atTop K).mono fun _ => h.mono

theorem exists_between (y : D.C Y) (y' : D.C Y') (l : Y ≤ Y') (s : ℝ) (p : 0 < δ) :
    ∃ K ≥ |s|, ∀ X, D.C X → D.d X - D.d Y + s * (rk X - rk Y) ≤ D.h0 Y Y' s + δ + K * (exc Y X + exc X Y') :=
  let ⟨K, a, b⟩ := ((price_eventually_slopeTailBound y (half_pos p)).and (price_eventually_slopeTailBound y' (half_pos p))).exists
  ⟨K + |s|, le_add_of_nonneg_left a.nonneg, fun _ x => by linarith [a.between b l x s]⟩

namespace Drops

theorem mono {H'} (a : D.Drops H N s h) (l : H' ≤ H) (k : h ≤ h') : D.Drops H' N s h' := ⟨a.mem, fun x m => (a.le x (m.trans l)).trans k⟩

theorem inf (a : D.Drops H N s h) (b : D.Drops H N' s h') : D.Drops H (N ⊓ N') s (h + h') where
  mem x := by simpa only [inf_assoc] using b.mem (a.mem x)
  le x l := by
    have i := a.le x l; have j := b.le (a.mem x) (inf_le_left.trans l)
    simp only [excess_eq_rank_sub_rank_inf₂, inf_assoc] at *; linarith

theorem of_bound (n : D.C N) (k : ∀ S, D.C S → S ≤ H → D.d (S ⊔ N) - D.d N + s * exc S N ≤ h) : D.Drops H N s h :=
  ⟨(D.inf · n), fun x l => by linarith [k _ x l, D.super x n]⟩

theorem block {N : ℕ → α} (m : ℕ) (a : ∀ k ≤ m, D.Drops H (N k) s h) (e : ∀ k ≤ m, exc X (N k) ≤ δ) :
    ∃ M, D.Drops H M s ((m + 1) * h) ∧ exc X M ≤ (m + 1) * δ ∧ ∀ S, S ≤ M ↔ ∀ k ≤ m, S ≤ N k := by
  induction m with
  | zero => exact ⟨N 0, by simpa using a, by simpa using e, by simp⟩
  | succ m i =>
    obtain ⟨M, b, c, l⟩ := i (fun k l => a k (by omega)) fun k l => e k (by omega)
    refine ⟨_, (b.inf (a _ le_rfl)).mono le_rfl (by push_cast; linarith), ?_, fun S => by simp [l, Nat.le_succ_iff, or_imp, forall_and]⟩
    grw [excess_inf_le₂, c, e _ le_rfl]; push_cast; linarith

end Drops
end Deg

namespace Point
variable {D : Deg α} {Q : Deg β} {φ : α → β} {w : Weights α} {T : β}

theorem of_surjective (pos : 0 < ε) (mem : ∀ {Y}, D.C Y → Q.C (φ Y)) (inf : ∀ {Y Y'}, D.C Y → D.C Y' → φ (Y ⊓ Y') = φ Y ⊓ φ Y')
    (r : ∀ {Y}, D.C Y → rk (φ Y) = rk (φ ⊥) + ε * rk Y) (d : ∀ {Y}, D.C Y → Q.d (φ Y) = Q.d (φ ⊥) + ε * D.d Y)
    (onto : ∀ T, Q.C T → φ ⊥ ≤ T → ∃ S, D.C S ∧ φ S = T) : Point D Q ε φ := ⟨pos, mem, inf, r, d, fun {w s M T} _ i k t l => by
  obtain ⟨S, m, rfl⟩ := onto T t l
  rw [i.sum_eq (g := fun F => ε * rk (S ⊓ F)) fun F f => by rw [← inf m f, r (D.inf m f)]; ring, Weights.sum_mul, r m, d m]
  linarith [mul_le_mul_of_nonneg_left (k S m) pos.le]⟩

variable (p : Point D Q ε φ)
include p

theorem mono (y : D.C Y) (y' : D.C Y') (l : Y ≤ Y') : φ Y ≤ φ Y' := by rw [← inf_eq_left, ← p.map_inf y y', inf_eq_left.2 l]

theorem window (i : w.WeightsInClass D.C) (y : D.C Y) (y' : D.C Y') (big : |s| ≤ K)
    (k : ∀ X, D.C X → D.d X - D.d Y + s * (rk X - rk Y) + w.sum (fun F => rk (X ⊓ F) - rk (Y ⊓ F)) ≤ h + K * (exc Y X + exc X Y'))
    (t : Q.C T) (l : φ ⊥ ≤ T) :
    Q.d T - Q.d (φ Y) + s * (rk T - rk (φ Y)) + w.sum (fun F => rk (T ⊓ φ F) - rk (φ Y ⊓ φ F)) ≤ ε * h + K * (exc (φ Y) T + exc T (φ Y')) := by
  have n := (abs_nonneg s).trans big
  have := p.descent (w := (NNReal.mk K n, Y) :: (NNReal.mk K n, Y') :: w) (s := s - K) (M := h + D.d Y + (s + K) * rk Y + w.sum fun F => rk (Y ⊓ F))
    (by linarith [le_abs_self s]) (by simp [*]) (fun S m => by have := k S m; simp [excess_eq_rank_sub_rank_inf₂, Weights.sum_sub, inf_comm Y S] at this ⊢; linarith) t l
  have e := i.sum_eq (f := fun F => rk (φ Y ⊓ φ F)) fun F f => by rw [← p.map_inf y f, p.rk_eq (D.inf y f)]
  simp only [Weights.sum_cons, Weights.sum_sub, excess_eq_rank_sub_rank_inf₂, e, Weights.sum_add, Weights.sum_mul, p.d_eq y, p.rk_eq y, inf_comm (φ Y) T, NNReal.coe_mk] at this ⊢
  linarith

theorem drops (y : D.C Y) (y' : D.C Y') (l : Y ≤ Y') (big : |s| ≤ K) (k : ∀ X, D.C X → D.d X - D.d Y + s * (rk X - rk Y) ≤ h + K * (exc Y X + exc X Y'))
    (H : β) : Q.Drops H (φ Y) s (ε * h + K * exc H (φ Y')) := .of_bound (p.mem y) fun S m b => by
  have n := (abs_nonneg s).trans big
  have := p.window (w := []) (by simp) y y' big (by simpa using k) (Q.sup m (p.mem y)) (le_sup_of_le_right (p.mono D.bot y bot_le))
  grw [excess_eq_zero₂.2 le_sup_right, excess_sup_le₂, excess_eq_zero₂.2 (p.mono y y' l), excess_mono₃ b le_rfl] at this
  simpa [exc] using this

theorem drops_of_le (y : D.C Y) (y' : D.C Y') (l : Y ≤ Y') (s : ℝ) : Q.Drops (φ Y') (φ Y) s (ε * D.h0 Y Y' s) :=
  ⟨(Q.inf · (p.mem y)), fun m b => le_of_forall_pos_le_add fun δ q => by
    obtain ⟨K, n, k⟩ := Deg.exists_between y y' l s (div_pos q p.pos)
    simpa [mul_add, mul_div_cancel₀ _ p.pos.ne'] using (p.drops y y' l n k _).le m b⟩

end Point
end GaussianFoundations.Points.Construction.Peel
