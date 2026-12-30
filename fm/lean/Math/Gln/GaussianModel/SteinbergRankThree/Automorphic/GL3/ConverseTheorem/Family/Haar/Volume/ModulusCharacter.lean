import Mathlib

noncomputable section
namespace AutomorphicGLn.Family.Volume

variable {n : ℕ} {B B' : ℝ} {x : Fin n → ℝ}

def weight (x : Fin n → ℝ) : ℝ := ∑ i, (2 * i.1 + 1 - n) * x i

theorem weight_add (x y : Fin n → ℝ) : weight (fun i => x i + y i) = weight x + weight y := by
  simp only [weight, mul_add, Finset.sum_add_distrib]

theorem weight_div (x : Fin n → ℝ) (c : ℝ) : weight (fun i => x i / c) = weight x / c := by
  simp only [weight, Finset.sum_div, mul_div_assoc]

theorem weight_succ (x : Fin (n + 1) → ℝ) :
    weight x = weight (fun i : Fin n => x i.castSucc) - ∑ i : Fin n, x i.castSucc + n * x (.last n) := by
  rw [weight, Fin.sum_univ_castSucc, weight, ← Finset.sum_sub_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by rw [Fin.val_castSucc]; push_cast; ring
  · rw [Fin.val_last]; push_cast; ring

theorem weight_const (y : ℝ) : weight (fun _ : Fin n => y) = 0 := by
  induction n with
  | zero => simp [weight]
  | succ n ih => rw [weight_succ, ih]; simp

def Reduced (B : ℝ) (x : Fin n → ℝ) : Prop := weight x ≤ B ∧ ∀ i j, weight x + x i - x j ≤ B

theorem Reduced.mean (h : Reduced B x) (i : Fin n) : weight x + |x i - (∑ j, x j) / n| ≤ B := by
  have hn : (0 : ℝ) < n := by exact_mod_cast i.pos
  have e : ∑ j, x j = ∑ _ : Fin n, (∑ j, x j) / n := by simp; field_simp
  obtain ⟨j, -, hj⟩ := Finset.exists_le_of_sum_le ⟨i, Finset.mem_univ _⟩ e.le
  obtain ⟨j', -, hj'⟩ := Finset.exists_le_of_sum_le ⟨i, Finset.mem_univ _⟩ e.ge
  rw [← le_sub_iff_add_le', abs_le]
  constructor <;> linarith [h.2 i j, h.2 j' i]

theorem abs_div_le (i : Fin n) (S : ℝ) : |S / n| ≤ |S| := by
  rw [abs_div, Nat.abs_cast]
  exact div_le_self (abs_nonneg _) (by exact_mod_cast i.pos)

theorem Reduced.abs_le (h : Reduced B x) (i : Fin n) : weight x + |x i| ≤ B + |∑ j, x j| := by
  linarith [h.mean i, abs_div_le i (∑ j, x j), abs_sub_abs_le_abs_sub (x i) ((∑ j, x j) / n)]

theorem Reduced.snoc (h : Reduced B x) (h0 : 0 ≤ B') (h' : -∑ i, x i ≤ B') (y : ℝ) :
    Reduced (B + 2 * B') fun i => (Fin.snoc x 0 : Fin (n + 1) → ℝ) i + y := by
  have hS : |∑ i, x i| ≤ ∑ i, x i + 2 * B' := _root_.abs_le.2 ⟨by linarith, by linarith⟩
  rw [Reduced, weight_add, weight_const, weight_succ]
  simp only [Fin.forall_fin_succ', Fin.snoc_castSucc, Fin.snoc_last]
  refine ⟨?_, fun i => ⟨fun j => ?_, ?_⟩, fun i => ?_, ?_⟩
  · linarith [h.1]
  · linarith [h.2 i j]
  · linarith [h.abs_le i, le_abs_self (x i)]
  · linarith [h.abs_le i, neg_le_abs (x i)]
  · linarith [h.1]

def cone (n : ℕ) (B : ℝ) : Set (Fin n → ℤ) :=
  {m | weight (fun i => m i) ≤ B ∧ ∀ i, weight (fun i => m i) + |(m i : ℝ)| ≤ B}

theorem exists_floor_mem_cone (n : ℕ) (B : ℝ) :
    ∃ B', ∀ x : Fin n → ℝ, Reduced B x → |∑ i, x i| ≤ 1 → (fun i => ⌊x i / 2⌋) ∈ cone n B' := by
  refine ⟨B / 2 + 2 + ∑ i : Fin n, |(2 * i.1 + 1 - n : ℝ)|, fun x h hS => ?_⟩
  have near (i) : |(⌊x i / 2⌋ : ℝ) - x i / 2| ≤ 1 :=
    abs_le.2 ⟨by linarith [Int.lt_floor_add_one (x i / 2)], by linarith [Int.floor_le (x i / 2)]⟩
  have e := weight_add (fun i => (⌊x i / 2⌋ : ℝ) - x i / 2) fun i => x i / 2
  simp only [sub_add_cancel, weight_div] at e
  have le : weight (fun i => (⌊x i / 2⌋ : ℝ) - x i / 2) ≤ ∑ i : Fin n, |(2 * i.1 + 1 - n : ℝ)| :=
    Finset.sum_le_sum fun i _ => (le_abs_self _).trans ((abs_mul _ _).trans_le (mul_le_of_le_one_right (abs_nonneg _) (near i)))
  refine ⟨by linarith [h.1], fun i => ?_⟩
  have : |x i / 2| = |x i| / 2 := by rw [abs_div, abs_two]
  linarith [h.abs_le i, near i, abs_sub_abs_le_abs_sub (⌊x i / 2⌋ : ℝ) (x i / 2)]

theorem summable_cone (n : ℕ) (B : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Summable fun m : cone n B => Real.exp (δ * weight fun i => m.1 i) := by
  set ε := δ / (n + 1) with hε
  have pos : 0 < ε := by positivity
  have h1 : Summable fun a : ℤ => Real.exp (|(a : ℝ)| * -ε) := by
    have := Real.summable_exp_nat_mul_iff.2 (neg_lt_zero.2 pos)
    exact .of_nat_of_neg (by simpa using this) (by simpa using this)
  have h2 : Summable fun m : Fin n → ℤ => ∏ i, Real.exp (|(m i : ℝ)| * -ε) := by
    refine summable_of_sum_le (c := ∏ _ : Fin n, ∑' a : ℤ, Real.exp (|(a : ℝ)| * -ε)) (fun m => by positivity) fun s => ?_
    refine (Finset.sum_le_sum_of_subset_of_nonneg (t := Fintype.piFinset fun i => s.image (· i))
      (fun m hm => Fintype.mem_piFinset.2 fun i => Finset.mem_image_of_mem _ hm) fun _ _ _ => by positivity).trans ?_
    rw [← Finset.prod_univ_sum (f := fun _ (a : ℤ) => Real.exp (|(a : ℝ)| * -ε))]
    gcongr
    exact h1.sum_le_tsum _ fun _ _ => by positivity
  refine ((h2.mul_left (Real.exp (δ * B))).subtype (· ∈ cone n B)).of_nonneg_of_le (fun _ => by positivity) fun m => ?_
  have h := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => m.2.2 i
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  have e : δ = ε * (n + 1) := by rw [hε]; field_simp
  rw [Function.comp, ← Real.exp_sum, ← Real.exp_add, Real.exp_le_exp, ← Finset.sum_mul, e]
  linarith [mul_le_mul_of_nonneg_left (add_le_add h m.2.1) pos.le]

end AutomorphicGLn.Family.Volume
