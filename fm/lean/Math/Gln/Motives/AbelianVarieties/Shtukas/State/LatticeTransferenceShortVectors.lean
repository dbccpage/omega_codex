import Mathlib

namespace ShtukaTheory.State
open Finset Complex
open scoped ComplexConjugate

theorem exists_window {A : ℕ} (hA : 0 < A) : ∃ (ψ ψ' : ℕ → ℝ) (w : ℝ), (A : ℝ) ≤ 4 * w + 1 ∧ 0 < ∑ b ∈ range A, ψ b ^ 2 ∧
    ∑ b ∈ range A, ψ' b ^ 2 ≤ ∑ b ∈ range A, ψ b ^ 2 ∧
    ∀ z : ℂ, ∑ b ∈ range A, ψ' b * z ^ b = w * (1 - z) * ∑ b ∈ range A, ψ b * z ^ b := by
  obtain rfl | h : A = 1 ∨ 2 ≤ A := by omega
  · exact ⟨1, 0, 0, by simp⟩
  have h : (2 : ℝ) ≤ A := mod_cast h
  have s (a : ℝ) (n : ℕ) : ∑ b ∈ range n, ((b + 1) * (a - 1 - b)) ^ 2 =
      n * (n + 1) * ((2 * n + 1) * (5 * a ^ 2 + 3 * n ^ 2 + 3 * n - 1) - 15 * a * n * (n + 1)) / 30 := by
    induction n with | zero => simp | succ n ih => rw [sum_range_succ, ih]; push_cast; ring
  have s' (a : ℝ) (n : ℕ) : ∑ b ∈ range n, (a / 4 * (a - 1 - 2 * b)) ^ 2 =
      a ^ 2 * n * (3 * a ^ 2 - 6 * a * n + 4 * n ^ 2 - 1) / 48 := by
    induction n with | zero => simp | succ n ih => rw [sum_range_succ, ih]; push_cast; ring
  have p : (0 : ℝ) < A * (A ^ 2 - 1) := mul_pos (by linarith) (by nlinarith)
  have q := mul_nonneg p.le (sq_nonneg (A : ℝ))
  refine ⟨fun b => (b + 1) * (A - 1 - b), fun b => A / 4 * (A - 1 - 2 * b), A / 4, by linarith, by rw [s]; linarith,
    by rw [s, s']; linarith, fun z => ?_⟩
  have t (a : ℂ) (n : ℕ) : ∑ b ∈ range n, a / 4 * (a - 1 - 2 * b) * z ^ b =
      a / 4 * (1 - z) * ∑ b ∈ range n, (b + 1) * (a - 1 - b) * z ^ b + a / 4 * n * (a - n) * z ^ n := by
    induction n with | zero => simp | succ n ih => rw [sum_range_succ, sum_range_succ, ih]; push_cast; ring
  push_cast; rw [t]; ring

variable {G ι : Type} [AddCommGroup G] [Fintype G] [Fintype ι] {g : ι → G} {A : ι → ℕ}

theorem parseval {B : Type} (s : Finset B) {p : B → G} (inj : Set.InjOn p s) (c : B → ℂ) :
    ∑ χ : AddChar G ℂ, ‖∑ b ∈ s, c b * χ (p b)‖ ^ 2 = Fintype.card G * ∑ b ∈ s, ‖c b‖ ^ 2 := by
  classical
  apply ofReal_injective
  push_cast
  simp only [← mul_conj', map_sum, sum_mul_sum]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun a ha => ?_
  have this (b) : ∑ χ : AddChar G ℂ, c a * χ (p a) * conj (c b * χ (p b)) =
      c a * conj (c b) * ∑ χ : AddChar G ℂ, χ (p a - p b) := by
    rw [mul_sum]
    refine sum_congr rfl fun χ _ => ?_
    rw [sub_eq_add_neg, χ.map_add_eq_mul, χ.map_neg_eq_conj, map_mul]; ring
  rw [sum_comm]
  simp only [this, AddChar.sum_apply_eq_ite, sub_eq_zero]
  rw [sum_eq_single_of_mem a ha fun b hb n => by simp [inj.ne ha hb n.symm]]
  simp [mul_comm]

omit [Fintype G] in
theorem char_sum (χ : AddChar G ℂ) (x : ι → G) : χ (∑ k, x k) = ∏ k, χ (x k) :=
  (congrArg χ.toMonoidHom (ofAdd_sum ..)).trans (map_prod ..)

theorem exists_char (hA : ∀ k, 0 < A k) (inj : ∀ b : ι → ℤ, (∀ k, |b k| < A k) → ∑ k, b k • g k = 0 → b = 0)
    {ζ : ι → ℂ} (hζ : ∀ k, ‖ζ k‖ = 1) :
    ∃ χ : AddChar G ℂ, ∀ k, A k * ‖1 - ζ k * χ (g k)‖ ≤ 4 * Fintype.card ι + 6 := by
  classical
  have P (ψ : ι → ℕ → ℝ) : ∑ χ : AddChar G ℂ, ∏ k, ‖∑ b ∈ range (A k), ψ k b * (ζ k * χ (g k)) ^ b‖ ^ 2 =
      Fintype.card G * ∏ k, ∑ b ∈ range (A k), ψ k b ^ 2 := by
    have := parseval (Fintype.piFinset fun k => range (A k)) (p := fun b => ∑ k, b k • g k) (fun a ha b hb e => by
      simp only [mem_coe, Fintype.mem_piFinset, mem_range] at ha hb e
      have := inj (fun k => a k - b k) (fun k => by have := ha k; have := hb k; rw [abs_lt]; omega) (by simp [sub_smul, e])
      exact funext fun k => by simpa [sub_eq_zero] using congrFun this k) fun b => ∏ k, ψ k (b k) * ζ k ^ b k
    simp only [prod_pow, ← norm_prod, prod_univ_sum]
    simp only [char_sum, AddChar.map_nsmul_eq_pow, ← prod_mul_distrib, mul_assoc, ← mul_pow] at this
    rw [this]; simp [hζ, ← prod_pow]
  choose ψ ψ' w hw pos le e using fun k => exists_window (hA k)
  let F (χ : AddChar G ℂ) := ∏ k, ‖∑ b ∈ range (A k), ψ k b * (ζ k * χ (g k)) ^ b‖ ^ 2
  have one (k) : ∑ χ, F χ * (w k * ‖1 - ζ k * χ (g k)‖) ^ 2 ≤ ∑ χ, F χ := by
    refine le_of_eq_of_le (sum_congr rfl fun χ _ => ?_) ((P (Function.update ψ k (ψ' k))).trans_le (le_of_le_of_eq ?_ (P ψ).symm))
    · simp only [F]
      rw [← prod_erase_mul _ _ (mem_univ k), ← prod_erase_mul _ _ (mem_univ k), mul_assoc]
      congr 1
      · exact prod_congr rfl fun l hl => by rw [Function.update_of_ne (ne_of_mem_erase hl)]
      · rw [Function.update_self, e]; simp only [norm_mul, mul_pow, norm_real, Real.norm_eq_abs, sq_abs]; ring
    · gcongr _ * ∏ l, ?_ with l
      rcases eq_or_ne l k with rfl | n <;> simp [*]
  have p : 0 < ∑ χ, F χ := (P ψ).symm ▸ mul_pos (Nat.cast_pos.2 Fintype.card_pos) (prod_pos fun k _ => pos k)
  obtain ⟨χ, -, h⟩ := exists_lt_of_sum_lt (s := univ) (f := fun χ => F χ * ∑ k, (w k * ‖1 - ζ k * χ (g k)‖) ^ 2)
    (g := fun χ => F χ * (Fintype.card ι + 1)) (by
      simp only [mul_sum, ← sum_mul]
      rw [sum_comm]
      refine (sum_le_sum fun k _ => one k).trans_lt ?_
      simp only [sum_const, card_univ, nsmul_eq_mul]; linarith)
  refine ⟨χ, fun k => ?_⟩
  have a := (single_le_sum (fun k _ => sq_nonneg (w k * ‖1 - ζ k * χ (g k)‖)) (mem_univ k)).trans_lt
    (lt_of_mul_lt_mul_left h (prod_nonneg fun _ _ => sq_nonneg _))
  have b : ‖1 - ζ k * χ (g k)‖ ≤ 1 + 1 := (norm_sub_le ..).trans (by simp [hζ])
  nlinarith [mul_le_mul_of_nonneg_right (hw k) (norm_nonneg (1 - ζ k * χ (g k))), sq_nonneg (w k * ‖1 - ζ k * χ (g k)‖ - 1),
    (Fintype.card ι).cast_nonneg (α := ℝ)]

theorem exists_row {N : ℕ} (hN : 0 < N) (kill : ∀ k, N • g k = 0) (hA : ∀ k, 0 < A k)
    (inj : ∀ b : ι → ℤ, (∀ k, |b k| < A k) → ∑ k, b k • g k = 0 → b = 0) (θ : ι → ℝ) :
    ∃ u : ι → ℤ, (∀ b : ι → ℤ, ∑ k, b k • g k = 0 → (N : ℤ) ∣ ∑ k, u k * b k) ∧
      ∀ k, |u k * (A k / N : ℝ) - θ k| ≤ 4 * Fintype.card ι + 6 := by
  have hζ (k) := norm_exp_ofReal_mul_I (-(2 * Real.pi * θ k / A k))
  obtain ⟨χ, h⟩ := exists_char hA inj hζ
  have N0 : (N : ℂ) ≠ 0 := mod_cast hN.ne'
  have π0 := Real.pi_pos
  have this (k) : ∃ u : ℤ, χ (g k) = exp (u * (2 * Real.pi * I / N)) ∧ |u * (A k / N : ℝ) - θ k| ≤ 4 * Fintype.card ι + 6 := by
    have h := h k
    have A0 := hA k
    set a := 2 * Real.pi * θ k / A k with ha
    set z := exp ((-a : ℝ) * I) * χ (g k)
    have n : ‖z‖ = 1 := by simp only [z, norm_mul, norm_exp_ofReal_mul_I]; simp
    have e : χ (g k) = exp ((a + arg z : ℝ) * I) := by
      have := norm_mul_exp_arg_mul_I z
      rw [n, ofReal_one, one_mul] at this
      rw [ofReal_add, add_mul, exp_add, this, ← mul_assoc, ← exp_add]; simp
    obtain ⟨u, hu⟩ := exp_eq_one_iff.1 (show exp (N * ((a + arg z : ℝ) * I)) = 1 by
      rw [exp_nat_mul, ← e, ← χ.map_nsmul_eq_pow, kill, χ.map_zero_eq_one])
    refine ⟨u, by rw [e, ← mul_div_assoc, ← hu, mul_div_cancel_left₀ _ N0], le_trans ?_ h⟩
    have r : N * (a + arg z) = u * (2 * Real.pi) := by simpa using congrArg im hu
    have b := angle_le_mul_norm_sub norm_one n
    rw [angle_one_left (by rintro e; simp [e] at n)] at b
    have : u * (A k / N : ℝ) - θ k = A k * (arg z / (2 * Real.pi)) := by
      rw [ha] at r; field_simp at r ⊢; linarith
    rw [this, abs_mul, Nat.abs_cast, abs_div, abs_of_pos Real.two_pi_pos]
    gcongr
    rw [div_le_iff₀ Real.two_pi_pos]; nlinarith [norm_nonneg (1 - z)]
  choose u e le using this
  refine ⟨u, fun b hb => ?_, le⟩
  have := char_sum χ fun k => b k • g k
  simp only [hb, χ.map_zero_eq_one, χ.map_zsmul_eq_zpow, e, ← exp_int_mul, ← exp_sum, ← mul_assoc, ← sum_mul] at this
  obtain ⟨c, hc⟩ := exp_eq_one_iff.1 this.symm
  refine ⟨c, Int.cast_injective (α := ℂ) ?_⟩
  push_cast
  simp only [mul_comm (u _ : ℂ)]
  field_simp at hc
  exact hc

theorem exists_rows (ι : Type) [Fintype ι] [DecidableEq ι] : ∃ C : ℕ, ∀ (G : Type) [AddCommGroup G] [Finite G] (g : ι → G)
    (A : ι → ℕ) (N : ℕ), 0 < N → (∀ k, N • g k = 0) → (∀ k, 0 < A k) →
    (∀ b : ι → ℤ, (∀ k, |b k| < A k) → ∑ k, b k • g k = 0 → b = 0) →
    ∃ u : Matrix ι ι ℤ, u.det ≠ 0 ∧ (∀ j k, |u j k| * A k ≤ C * N) ∧
      ∀ j (b : ι → ℤ), ∑ k, b k • g k = 0 → (N : ℤ) ∣ ∑ k, u j k * b k := by
  let c := 4 * Fintype.card ι + 6
  let M := Fintype.card ι * c + c + 1
  refine ⟨M + c, fun G _ _ g A N hN kill hA inj => ?_⟩
  have := Fintype.ofFinite G
  choose u d le using fun j => exists_row hN kill hA inj fun k => if k = j then M else 0
  have hc : (4 * Fintype.card ι + 6 : ℝ) = c := by simp [c]
  simp only [hc] at le
  refine ⟨.of u, fun z => det_ne_zero_of_sum_row_lt_diag (A := .of fun j k => u j k * (A k / N : ℝ)) (fun j => ?_) ?_, fun j k => ?_, d⟩
  · refine (sum_le_sum (g := fun _ => (c : ℝ)) fun k hk => ?_).trans_lt
      ((sum_le_univ_sum_of_nonneg fun _ => c.cast_nonneg).trans_lt (lt_of_lt_of_le ?_ (le_abs_self _)))
    · simpa only [ne_of_mem_erase hk, ↓reduceIte, sub_zero, Matrix.of_apply, Real.norm_eq_abs] using le j k
    · have := (abs_le.1 (le j j)).1
      have hM : (M : ℝ) = Fintype.card ι * c + c + 1 := by simp [M]
      simp only [↓reduceIte] at this
      simp only [sum_const, card_univ, nsmul_eq_mul, Matrix.of_apply]; linarith
  · have := Matrix.det_mul_row (fun k => (A k / N : ℝ)) ((Matrix.of u).map Int.cast)
    rw [← Int.cast_det, z] at this
    simpa [mul_comm] using this
  · have a : |u j k * (A k / N : ℝ)| ≤ M + c := by
      have := abs_le.1 (le j k)
      rw [abs_le]; split_ifs at this <;> constructor <;> linarith [M.cast_nonneg (α := ℝ)]
    rw [abs_mul, abs_of_nonneg (a := _ / _) (by positivity), ← mul_div_assoc, div_le_iff₀ (by positivity)] at a
    exact_mod_cast a

end ShtukaTheory.State
