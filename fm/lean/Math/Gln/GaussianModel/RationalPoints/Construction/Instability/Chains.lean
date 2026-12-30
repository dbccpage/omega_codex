import Gln.GaussianModel.RationalPoints.Construction.Instability.PieceInstability

noncomputable section
namespace GaussianFoundations.Points.Construction.SlopeInstability.Chain
open Set
open GaussianFoundations.Flag hiding Chain
open scoped ENNReal
variable {α M : Type*} [Lattice α] [BoundedOrder α] [AddCommMonoid M] {C C' : α → Prop} (c : Chain C) {c' : Chain C} {d : α → ℝ} {i j N : ℕ}

theorem monotone : Monotone c := c.isChain.mono
theorem le_succ (j) : c j ≤ c (j + 1) := c.monotone j.le_succ
theorem mem (j) : C (c j) := c.isChain.mem j
@[simp] theorem bot : c 0 = ⊥ := c.isChain.bot
@[simp] theorem top : c c.n = ⊤ := c.isChain.top
theorem eq_top (h : c.n ≤ j) : c j = ⊤ := top_unique (c.top ▸ c.monotone h)
theorem le_def {c : Chain C} : c ≤ c' ↔ range c ⊆ range c' := .rfl

@[simps] def copy (h : ∀ j, C' (c j)) : Chain C' := ⟨c.n, c, c.monotone, c.bot, c.top, h⟩

@[simps] def single (h : IsLat C) : Chain C :=
  ⟨1, fun j => if j = 0 then ⊥ else ⊤, monotone_nat_of_le_succ (by simp), rfl, rfl, fun j => by split_ifs; exacts [h.bot, h.top]⟩

theorem sum_le_sum [PartialOrder M] [IsOrderedAddMonoid M] {c : Chain C} (le : c ≤ c') (f : α → α → M) (zero : ∀ a, f a a = 0)
    (add : ∀ a b e, C b → a ≤ b → b ≤ e → f a e ≤ f a b + f b e) :
    ∑ j ∈ .range c.n, f (c j) (c (j + 1)) ≤ ∑ j ∈ .range c'.n, f (c' j) (c' (j + 1)) := by
  let A k := ∑ j ∈ .range k, f (c' j) (c' (j + 1))
  have H i k (l : c' i ≤ c' k) : A i + f (c' i) (c' k) ≤ A k := by
    obtain h | h := le_total i k
    · induction k, h using Nat.le_induction with
      | base => simp [zero]
      | succ k h ih =>
        grw [add _ _ _ (c'.mem k) (c'.monotone h) (c'.le_succ k), ← add_assoc, ih (c'.monotone h)]; exact (Finset.sum_range_succ ..).ge
    · rw [l.antisymm (c'.monotone h), zero, add_zero]
      refine (Finset.sum_subset (Finset.range_mono h) fun j m n => ?_).ge
      rw [← ((c'.monotone (by simpa using m)).trans (l.trans (c'.monotone (by simpa using n)))).antisymm' (c'.le_succ j), zero]
  suffices ∀ j k, c' k = c j → ∑ j ∈ .range j, f (c j) (c (j + 1)) ≤ A k from this _ _ (by simp)
  intro j
  induction j with
  | zero => intro k e; simpa [e, zero, A] using H 0 k
  | succ j ih =>
    intro k e
    obtain ⟨i, h⟩ := le_def.1 le ⟨j, rfl⟩
    grw [Finset.sum_range_succ, ih i h, ← H i k (by rw [h, e]; exact c.le_succ j), h, e]

structure Splits (t : ℕ → ℕ → α) (N : ℕ) : Prop where
  pos : 0 < N
  mono : ∀ j, Monotone (t j)
  mem : ∀ j i, C (t j i)
  first : ∀ j, t j 0 = c j
  last : ∀ j, t j N = c (j + 1)

namespace Splits
variable {c} {t : ℕ → ℕ → α} (h : c.Splits t N)
include h

theorem div_mod (j) (l : i ≤ N) : t ((N * j + i) / N) ((N * j + i) % N) = t j i := by
  obtain rfl | l := l.eq_or_lt
  · simp [Nat.mul_add_div h.pos, Nat.div_self h.pos, h.first, h.last]
  · simp [Nat.mul_add_div h.pos, Nat.div_eq_of_lt l, Nat.mod_eq_of_lt l]

def chain : Chain C where
  n := N * c.n
  step k := t (k / N) (k % N)
  isChain := ⟨monotone_nat_of_le_succ fun k => by
    have := h.div_mod (k / N) (Nat.mod_lt k h.pos)
    rw [Nat.succ_eq_add_one, ← add_assoc, Nat.div_add_mod] at this
    exact this ▸ h.mono _ (Nat.le_succ _), by simp [h.first], by simp [h.first, h.pos], fun _ => h.mem ..⟩

theorem chain_apply (j) (l : i ≤ N) : h.chain (N * j + i) = t j i := h.div_mod j l

theorem le_chain : c ≤ h.chain := range_subset_iff.2 fun j => ⟨_, (h.chain_apply j N.zero_le).trans (h.first j)⟩

theorem sum_chain (f : α → α → M) :
    ∑ k ∈ .range h.chain.n, f (h.chain k) (h.chain (k + 1)) = ∑ j ∈ .range c.n, ∑ i ∈ .range N, f (t j i) (t j (i + 1)) := by
  rw [show h.chain.n = N * c.n from rfl]
  induction c.n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]
    congr! 3 with i m
    exacts [h.chain_apply n (Finset.mem_range_le m), h.chain_apply n (Finset.mem_range.1 m)]

end Splits

variable [RankLattice α]

@[simp] theorem rank_nonneg (j) : 0 ≤ c.rank j := sub_nonneg.2 (rk_mono (c.le_succ j))
@[simp] theorem sum_rank : ∑ j ∈ .range c.n, c.rank j = rk (⊤ : α) := by simp only [rank]; rw [Finset.sum_range_sub fun j => rk (c j)]; simp [rk_bot]

theorem chainSecondMoment_mono {c : Chain C} (h : IsDegree C d) (le : c ≤ c') : c.heat d ≤ c'.heat d :=
  sum_le_sum le (pieceMeanSquareSlope C d) (fun _ => pieceMeanSquareSlope_self) fun _ _ _ => h.pieceMeanSquareSlope_le_add

theorem pieceMeanSquareSlope_le (j) : pieceMeanSquareSlope C d (c j) (c (j + 1)) ≤ c.heat d := by
  obtain h | h := lt_or_ge j c.n
  · exact Finset.single_le_sum (f := fun j => pieceMeanSquareSlope C d (c j) (c (j + 1))) (by simp) (Finset.mem_range.2 h)
  · simp [c.eq_top h, c.eq_top (h.trans j.le_succ)]

end GaussianFoundations.Points.Construction.SlopeInstability.Chain
