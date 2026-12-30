import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Pigeonhole

namespace FormsAsCovers.Tuples.Pairs
open Finset

theorem exists_close {α : Type} [Fintype α] {M : ℕ} (big : (2 * M + 1) ^ M < Fintype.card α) (f : α → ℕ → ℝ) (h : ∀ a l, |f a l| ≤ 1) :
    ∃ a b, a ≠ b ∧ ∀ l < M, M * |f b l - f a l| ≤ 1 := by
  have nn (a l) : 0 ≤ M * (f a l + 1) := mul_nonneg M.cast_nonneg (by linarith [(abs_le.1 (h a l)).1])
  obtain ⟨a, b, n, e⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun a (l : Fin M) => (⟨⌊M * (f a l + 1)⌋₊, Nat.lt_succ_of_le <| Nat.floor_le_of_le <| by
    push_cast; nlinarith [(abs_le.1 (h a l)).2, M.cast_nonneg (α := ℝ)]⟩ : Fin (2 * M + 1))) (by simpa using big)
  refine ⟨a, b, n, fun l m => ?_⟩
  have e : ⌊M * (f a l + 1)⌋₊ = ⌊M * (f b l + 1)⌋₊ := congrArg Fin.val (congrFun e ⟨l, m⟩)
  have x := (Nat.floor_eq_iff (nn a l)).1 e
  have y := (Nat.floor_eq_iff (nn b l)).1 rfl
  rcases abs_cases (f b l - f a l) with ⟨r, -⟩ | ⟨r, -⟩ <;> rw [r] <;> linarith [x.1, x.2, y.1, y.2]

variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem abs_mean_le {p x y : ι → ℝ} (p0 : ∀ i, 0 ≤ p i) (p1 : ∑ i, p i = 1) (hx : ∀ i, |x i| ≤ 1) (hy : ∀ i, |y i| ≤ 1) :
    |∑ i, p i * (x i * y i)| ≤ 1 :=
  (abs_sum_le_sum_abs ..).trans <| p1 ▸ sum_le_sum fun i _ => by
    rw [abs_mul, abs_mul, abs_of_nonneg (p0 i)]; exact mul_le_of_le_one_right (p0 i) ((mul_le_of_le_one_left (abs_nonneg _) (hx i)).trans (hy i))

theorem exists_pair {δ : ℝ} (pos : 0 < δ) : ∃ N, ∀ {α ι κ : Type} [Fintype α] [Fintype ι] [Fintype κ] (p : ι → ℝ) (q : κ → ℝ) (G : ι → κ → ℝ)
    (x : α → ι → ℝ) (y : α → κ → ℝ), N < Fintype.card α → (∀ i, 0 ≤ p i) → (∀ j, 0 ≤ q j) → ∑ i, p i = 1 → ∑ j, q j = 1 → (∀ i j, |G i j| ≤ p i * q j) →
      (∀ a i, x a i ∈ Set.Icc 0 1) → (∀ a j, y a j ∈ Set.Icc 0 1) → ∃ a b, a ≠ b ∧ ∑ i, ∑ j, (x b i - x a i) * y b j * G i j ≤ δ := by
  obtain ⟨M, big⟩ := exists_nat_gt (3 / δ ^ 2)
  have M0 : (0 : ℝ) < M := lt_trans (by positivity) big
  refine ⟨(2 * M + 1) ^ M, fun {α ι κ} _ _ _ p q G x y card p0 q0 p1 q1 hG hx hy => ?_⟩
  have ab {t : ℝ} (h : t ∈ Set.Icc 0 1) : |t| ≤ 1 := abs_le.2 ⟨by linarith [h.1], h.2⟩
  by_contra! far
  have (m : ℕ) (le : m ≤ M) : ∃ (d : ℕ → ι → ℝ) (z : ℕ → κ → ℝ) (T : ι → κ → ℝ), (∀ l i, |d l i| ≤ 1) ∧ (∀ l j, |z l j| ≤ 1) ∧
      (∀ i j, T i j = ∑ l ∈ range m, d l i * z l j) ∧ m * δ ≤ ∑ i, ∑ j, T i j * G i j ∧ ∑ i, ∑ j, p i * q j * T i j ^ 2 ≤ 3 * m := by
    induction m with
    | zero => exact ⟨0, 0, 0, by simp⟩
    | succ m ih =>
      obtain ⟨d, z, T, hd, hz, e, lo, hi⟩ := ih (by omega)
      obtain ⟨a, b, n, c⟩ := exists_close card (fun a l => ∑ i, p i * (x a i * d l i)) fun a l => abs_mean_le p0 p1 (fun i => ab (hx a i)) (hd l)
      obtain ⟨u, eu⟩ : ∃ u : ι → ℝ, ∀ i, x b i - x a i = u i := ⟨_, fun _ => rfl⟩
      have hu (i) : |u i| ≤ 1 := by have := hx a i; have := hx b i; grind
      have hv (j) := ab (hy b j)
      have far := far a b n
      simp only [← sum_sub_distrib, ← mul_sub, ← sub_mul, eu] at c far
      refine ⟨fun l => if l = m then u else d l, fun l => if l = m then y b else z l, fun i j => T i j + u i * y b j,
        fun l => by dsimp only; split; exacts [hu, hd l], fun l => by dsimp only; split; exacts [hv, hz l], fun i j => ?_, ?_, ?_⟩
      · simp only [sum_range_succ, e, ite_true, add_left_inj]
        exact sum_congr rfl fun l h => by simp [(mem_range.1 h).ne]
      · simp only [add_mul, sum_add_distrib]; push_cast; linarith
      have cross : ∑ i, ∑ j, p i * q j * (u i * y b j) * T i j ≤ 1 := calc
        _ = ∑ l ∈ range m, (∑ i, p i * (u i * d l i)) * ∑ j, q j * (y b j * z l j) := by
          simp only [sum_mul_sum]; simp only [e, mul_sum]; rw [sum_comm (s := range m)]
          exact sum_congr rfl fun i _ => sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)
        _ ≤ ∑ _l ∈ range m, 1 / (M : ℝ) := sum_le_sum fun l h => (le_abs_self _).trans <| by
          rw [abs_mul]
          exact (mul_le_of_le_one_right (abs_nonneg _) (abs_mean_le q0 q1 hv (hz l))).trans ((le_div_iff₀' M0).2 (c l (by grind)))
        _ ≤ 1 := by rw [sum_const, card_range, nsmul_eq_mul, mul_one_div, div_le_one M0]; exact_mod_cast (by omega : m ≤ M)
      have sq : ∑ i, ∑ j, p i * (u i * u i) * (q j * (y b j * y b j)) ≤ 1 := by
        rw [← sum_mul_sum]; refine (le_abs_self _).trans ?_
        rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (abs_mean_le p0 p1 hu hu)).trans (abs_mean_le q0 q1 hv hv)
      have (i : ι) (j : κ) : p i * q j * (T i j + u i * y b j) ^ 2 = p i * q j * T i j ^ 2 + p i * q j * (u i * y b j) * T i j +
        p i * q j * (u i * y b j) * T i j + p i * (u i * u i) * (q j * (y b j * y b j)) := by ring
      simp only [this, sum_add_distrib]; push_cast; linarith
  obtain ⟨-, -, T, -, -, -, lo, hi⟩ := this M le_rfl
  have : ∑ i, ∑ j, 6 * δ * (T i j * G i j) ≤ ∑ i, ∑ j, (δ ^ 2 * (p i * q j * T i j ^ 2) + 9 * (p i * q j)) := by
    gcongr ∑ i, ∑ j, ?_ with i _ j
    have : T i j * G i j ≤ |T i j| * (p i * q j) := (le_abs_self _).trans (by rw [abs_mul]; gcongr; exact hG i j)
    rw [← sq_abs (T i j)]
    nlinarith [mul_nonneg (mul_nonneg (p0 i) (q0 j)) (sq_nonneg (δ * |T i j| - 3))]
  simp only [sum_add_distrib, ← mul_sum, q1, mul_one, p1] at this
  rw [div_lt_iff₀ (by positivity)] at big
  nlinarith [mul_le_mul_of_nonneg_left lo pos.le, mul_le_mul_of_nonneg_left hi (sq_nonneg δ)]

def IsValuation {β : Type} [Lattice β] (P : Set β) (v : β → ℝ) : Prop := ∀ X ∈ P, ∀ Y ∈ P, v (X ⊔ Y) + v (X ⊓ Y) = v X + v Y

theorem exists_steps {α β : Type} [Lattice β] [BoundedOrder β] {P : Set β} (lat : IsSublattice P) (bot : ⊥ ∈ P) (top : ⊤ ∈ P) {X : α → β}
    (m : ∀ a, X a ∈ P) (s : Finset α) : ∃ (ι : Type) (_ : Fintype ι) (A B : ι → β), (∀ i, A i ∈ P ∧ B i ∈ P ∧ A i ≤ B i) ∧
      (∀ w : β → ℝ, ∑ i, (w (B i) - w (A i)) = w ⊤ - w ⊥) ∧
      ∀ a ∈ s, ∃ x : ι → ℝ, (∀ i, x i ∈ Set.Icc 0 1) ∧ ∀ v, IsValuation P v → v ⊥ = 0 → v (X a) = ∑ i, x i * (v (B i) - v (A i)) := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨Unit, inferInstance, ⊥, ⊤, by simp [bot, top]⟩
  | insert b s _ ih =>
    obtain ⟨ι, _, A, B, h, t, ih⟩ := ih
    have c (i) := lat.supClosed (h i).1 (lat.infClosed (h i).2.1 (m b))
    refine ⟨ι ⊕ ι, inferInstance, Sum.elim A fun i => A i ⊔ B i ⊓ X b, Sum.elim (fun i => A i ⊔ B i ⊓ X b) B, by simp [h, c],
      fun w => by simp [← t w]; ring, forall_mem_insert .. |>.2 ⟨⟨Sum.elim 1 0, by simp, fun v val z => ?_⟩, fun a n => ?_⟩⟩
    · have (i : ι) : v (A i ⊔ B i ⊓ X b) - v (A i) = v (B i ⊓ X b) - v (A i ⊓ X b) := by
        have := val _ (h i).1 _ (lat.infClosed (h i).2.1 (m b))
        rw [← inf_assoc, inf_of_le_left (h i).2.2] at this; linarith
      simpa [this, z] using (t fun Z => v (Z ⊓ X b)).symm
    · obtain ⟨x, hx, e⟩ := ih a n
      refine ⟨Sum.elim x x, Sum.rec hx hx, fun v val z => ?_⟩
      rw [e v val z, Fintype.sum_sum_type, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by simp only [Sum.elim_inl, Sum.elim_inr]; ring

end FormsAsCovers.Tuples.Pairs
