import Gln.GaussianModel.Foundations.Flag.Main

noncomputable section
namespace GaussianFoundations.Motives.Marks

theorem excess_inf_le_sum₇ {α I : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] (x : α) (s : Finset I) (f : I → α) :
    exc x (s.inf f) ≤ ∑ i ∈ s, exc x (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp [exc]
  | cons i s _ ih => grw [Finset.inf_cons, Finset.sum_cons, excess_inf_le₂, ih]

inductive Term (I : Type*) | leaf (i : I) | sup (s t : Term I) | inf (s t : Term I)

namespace Term
variable {I α β : Type*} [Lattice α] [Lattice β] (t : Term I) {x y : I → α} {f g : I → ℝ}

@[simp] def eval (x : I → α) : Term I → α
  | leaf i => x i
  | sup s t => s.eval x ⊔ t.eval x
  | inf s t => s.eval x ⊓ t.eval x

@[simp] def sum (f : I → ℝ) : Term I → ℝ
  | leaf i => f i
  | sup s t | inf s t => s.sum f + t.sum f

@[simp] def size : Term I → ℝ
  | leaf _ => 1
  | sup s t | inf s t => s.size + t.size

theorem one_le_size : 1 ≤ t.size := by induction t <;> simp <;> linarith
theorem size_pos : 0 < t.size := one_pos.trans_le t.one_le_size

theorem sum_le {c : ℝ} (h : ∀ i, f i ≤ c) : t.sum f ≤ t.size * c := by induction t <;> simp [h] <;> linarith
theorem sum_mono (h : ∀ i, f i ≤ g i) : t.sum f ≤ t.sum g := by induction t <;> simp [h] <;> linarith
theorem sum_nonneg (h : ∀ i, 0 ≤ f i) : 0 ≤ t.sum f := by induction t <;> simp [h] <;> linarith
theorem sum_div (c : ℝ) : t.sum f / c = t.sum fun i => f i / c := by induction t <;> simp [add_div, *]

open scoped BigOperators in
theorem expect_sum_le {G : Type*} [Fintype G] {f : G → I → ℝ} {c : ℝ} (h : ∀ i, 𝔼 g, f g i ≤ c) : 𝔼 g, t.sum (f g) ≤ t.size * c := by
  induction t <;> simp only [sum, size, Finset.expect_add_distrib, one_mul, h] <;> linarith

theorem eval_mono (h : ∀ i, x i ≤ y i) : t.eval x ≤ t.eval y := by induction t <;> simp only [eval, h] <;> gcongr
@[simp] theorem eval_const (a : α) : t.eval (fun _ => a) = a := by induction t <;> simp [*]
theorem le_eval {a : α} (h : ∀ i, a ≤ x i) : a ≤ t.eval x := t.eval_const a ▸ t.eval_mono h

theorem eval_mem [BoundedOrder α] {P : α → Prop} (hP : Flag.IsLat P) (h : ∀ i, P (x i)) : P (t.eval x) := by
  induction t with
  | leaf i => exact h i
  | sup s t a b => exact hP.sup a b
  | inf s t a b => exact hP.inf a b

theorem map_eval [BoundedOrder α] {P : α → Prop} (hP : Flag.IsLat P) (h : ∀ i, P (x i)) (φ : α → β)
    (hs : ∀ a b, P a → P b → φ (a ⊔ b) = φ a ⊔ φ b) (hi : ∀ a b, P a → P b → φ (a ⊓ b) = φ a ⊓ φ b) :
    φ (t.eval x) = t.eval fun i => φ (x i) := by
  induction t <;> simp [eval_mem _ hP h, *]

theorem exc_eval_le_sum [OrderBot α] [RankLattice α] (x y : I → α) : exc (t.eval x) (t.eval y) ≤ t.sum fun i => exc (x i) (y i) := by
  induction t with
  | leaf i => rfl
  | sup s t a b => exact (excess_sup_sup ..).trans (add_le_add a b)
  | inf s t a b => exact (excess_inf_inf ..).trans (add_le_add a b)

theorem dist_le [OrderBot α] [RankLattice α] (x y : I → α) : dist (t.eval x) (t.eval y) ≤ t.sum fun i => dist (x i) (y i) := by
  induction t with
  | leaf i => rfl
  | sup s t a b => exact (dist_sup_sup ..).trans (add_le_add a b)
  | inf s t a b => exact (dist_inf_inf ..).trans (add_le_add a b)

theorem remark {d : Term I → ℝ} {e : ℝ} (he : 0 ≤ e) (add : ∀ s t, d (sup s t) + d (inf s t) = d s + d t)
    (leaves : ∀ i, d (leaf i) ≤ e) (lower : ∀ s, s.size ≤ t.size → -(s.size ^ 2 * e) ≤ d s) : d t ≤ t.size ^ 3 * e := by
  have key (s t : Term I) : s.size ^ 3 * e + t.size ^ 3 * e + (s.size + t.size) ^ 2 * e ≤ (s.size + t.size) ^ 3 * e := by
    have a := s.one_le_size; have b := t.one_le_size
    have : s.size + t.size ≤ 3 * (s.size * t.size) := by nlinarith
    rw [← add_mul, ← add_mul]; gcongr ?_ * e; nlinarith
  induction t with
  | leaf i => simpa using leaves i
  | sup s t a b | inf s t a b =>
    have x := lower (inf s t) le_rfl; have y := lower (sup s t) le_rfl
    simp only [size] at *
    linarith [add s t, key s t, a fun u l => lower u (by linarith [t.size_pos]), b fun u l => lower u (by linarith [s.size_pos])]

@[simp] def sups (f : ℕ → Term I) : ℕ → Term I
  | 0 => f 0
  | n + 1 => sup (sups f n) (f (n + 1))

theorem eval_sups [OrderBot α] (f : ℕ → Term I) (n) : (sups f n).eval x = (Finset.range (n + 1)).sup fun i => (f i).eval x := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.range_add_one]; simp [ih, sup_comm]

theorem size_sups {f : ℕ → Term I} {c : ℝ} {n} (h : ∀ i ≤ n, (f i).size ≤ c) : (sups f n).size ≤ (n + 1) * c := by
  induction n with
  | zero => simpa using h
  | succ n ih => simp; linarith [ih fun i l => h i (by omega), h _ le_rfl]

def plus (a b : ℕ → Term I) (k : ℕ) : Term I := sups (fun i => inf (a i) (b (k - i))) k

theorem size_plus {a b : ℕ → Term I} {c : ℝ} {n : ℕ} (ha : ∀ k < n, (a k).size ≤ c) (hb : ∀ k < n, (b k).size ≤ c) (k) (h : k < n) :
    (plus a b k).size ≤ n * (2 * c) := by
  have := (a k).size_pos.trans_le (ha k h)
  refine (size_sups (c := 2 * c) fun i l => ?_).trans (by gcongr; exact_mod_cast h)
  simp only [size]; linarith [ha i (by omega), hb (k - i) (by omega)]

end Term
end GaussianFoundations.Motives.Marks
