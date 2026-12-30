import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.TopPowers
import Mathlib.Analysis.SpecialFunctions.Pow.Real

noncomputable section
namespace RankTwoForms.Hybrid
open Finset

theorem exists_groups (n Q : ℕ) (β : Type) [Fintype β] : ∃ (q : ℕ) (l : Fin q → Fin n) (pick : (β → Bool) → Fin q → Bool) (σ : β → Fin q → ℝ),
    Monotone l ∧ q = n * ((Fintype.card β + 1) * (2 * Q)) ∧ (∀ p b, |σ p b| ≤ 1) ∧
    (∀ y (F : Fin n → Bool → ℝ), ∑ b, F (l b) (pick y b) = ∑ j, (Fintype.card β + 1) * Q * (F j true + F j false)) ∧
    ∀ p y (F : Fin n → ℝ), (∑ b, if pick y b then F (l b) * σ p b else 0) = (∑ j, Q * F j) * if y p then -1 else 1 := by
  classical
  let J := Option β × Bool × Fin Q
  let E : Fin (n * Fintype.card J) ≃ Fin n × J := finProdFinEquiv.symm.trans (.prodCongr (.refl _) (Fintype.equivFin J).symm)
  let pick (y : β → Bool) (c : J) := c.1.elim true y == c.2.1
  let σ (p) (c : J) : ℝ := if c.1 = some p then if c.2.1 then -1 else 1 else 0
  refine ⟨_, fun b => (E b).1, fun y b => pick y (E b).2, fun p b => σ p (E b).2, fun _ _ h => Nat.div_le_div_right h, by simp [J],
    fun _ _ => by dsimp only [σ]; split_ifs <;> simp, fun y F => ?_, fun p y F => ?_⟩
  · rw [E.sum_comp fun c => F c.1 (pick y c.2), Fintype.sum_prod_type]
    congr with j
    rw [Fintype.sum_prod_type, sum_congr rfl (g := fun _ => Q * (F j true + F j false)) fun p _ => ?_]
    · simp [mul_assoc]
    cases h : p.elim true y <;> simp [Fintype.sum_prod_type, pick, h] <;> ring
  rw [E.sum_comp fun c => if pick y c.2 then F c.1 * σ p c.2 else 0, Fintype.sum_prod_type, sum_mul]
  congr with j
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single (some p) fun _ h => by simp [σ, h]]
  cases h : y p <;> simp [Fintype.sum_prod_type, pick, σ, h]

structure BallThicknessData {n : ℕ} [NeZero n] (β : Type) (m : Fin n → ℝ) (ρ v θ η : ℝ) (P M : ℕ) where
  q : ℕ
  countLe₂ : q ≤ P
  l : Fin q → Fin n
  mono : Monotone l
  r : Fin q → ℝ
  thin (b) : r b ∈ Set.Icc 0 θ
  mass (j : Fin n) : ∑ b with l b = j.1, r b ^ (2 * j.1 + 2) * m (l b) = (1 - ρ) * ρ ^ j.1 * v ^ (j.1 + 1)
  σ : β → Fin q → ℝ
  σ_le (p b) : |σ p b| ≤ r b
  σ_eq (p b) : l b ≠ 0 → σ p b = 0
  k : Fin q → ℕ
  k_pos (b) : 0 < k b
  t : (β → Bool) → Fin q → ℕ
  t_eq (y b) : l b ≠ 0 → t y b = 0
  sum_t (y y') : ∑ b, t y b = ∑ b, t y' b
  le (y b) : k b + t y b ≤ 2 * θ * M
  room_mem (y) : ∀ j ≤ n, room l (fun b => m (l b)) (fun b => k b + t y b) (fun _ => M ^ 2 * v) j ∈ Set.Icc (ρ ^ n / 2) 1
  (G height : ℝ)
  G_pos : 0 < G
  gain (p y) : ∑ b, t y b * ((2 * l b + 2) * (σ p b / v) * m (l b)) = G * if y p then -1 else 1
  level (y) : ∑ b, t y b * ((2 * l b + 2) * (r b ^ (2 * (l b).1 + 1) / v ^ ((l b).1 + 1)) * m (l b)) = height
  thicknessInequality (y) : M * ∑ j : Fin n, 2 * ρ ^ j.1 - ∑ b, (k b + t y b) * ((2 * l b + 2) * (r b ^ (2 * (l b).1 + 1) / v ^ ((l b).1 + 1)) * m (l b)) +
    M * n * ρ ^ n ≤ G * η

variable {n P M Q : ℕ} [NeZero n] {β : Type} [Fintype β] {m r : Fin n → ℝ} {ρ v θ η τ : ℝ}

theorem sum_levels (ρ : ℝ) (n : ℕ) : ∑ j : Fin n, (2 * ρ ^ j.1 - (2 * j + 2) * ((1 - ρ) * ρ ^ j.1)) = 2 * n * ρ ^ n := by
  induction n with
  | zero => simp
  | succ n h => rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, h]; simp; ring

theorem nonempty_parameterData (r0 : 1 / 2 ≤ ρ) (r1 : ρ < 1) (v0 : 0 < v) (t0 : 0 < τ) (t1 : τ ≤ 1 / 2) (sq : τ ^ 2 = ρ ^ n) (Q0 : 0 < Q) (M0 : 0 < M)
    (few : n * ((Fintype.card β + 1) * (2 * Q)) ≤ P) (thin : ∀ j, r j ∈ Set.Ioc 0 θ) (thick : ∀ j, 1 ≤ θ * (M * r j)) (small : 4 * θ ≤ ρ ^ n)
    (mass : ∀ j, m j = (1 - ρ) * ρ ^ j.1 * v ^ (j.1 + 1) / (2 * (Fintype.card β + 1) * Q) / r j ^ (2 * j.1 + 2))
    (gain : 4 * n * τ * (Fintype.card β + 1) ≤ (1 - ρ) * η) : Nonempty (BallThicknessData β m ρ v θ η P M) := by
  obtain ⟨q, l, pick, σ, mono, rfl, abs, sum, sign⟩ := exists_groups n Q β
  have ρ0 : 0 < ρ := by linarith
  have ρ1 : 0 < 1 - ρ := by linarith
  have pos (j) := (thin j).1
  have θ0 := (pos 0).trans_le (thin 0).2
  have θτ : 4 * θ ≤ τ := by nlinarith
  let s (j : Fin n) := if j = 0 then τ else 0
  have s0 (j) : 0 ≤ s j := by positivity
  have s1 (j) : s j ≤ 1 / 2 := by dsimp only [s]; split_ifs <;> linarith
  let k (j) := ⌊(1 - s j) * (M * r j)⌋₊
  let T (j) := ⌊2 * s j * (M * r j)⌋₊
  let t (j) (c : Bool) := if c then T j else 0
  have near (j c) : ∃ z, k j + t j c = z * (M * r j) ∧ 0 ≤ z ∧ z ≤ 1 + (if c then s j else -s j) ∧ 1 + (if c then s j else -s j) - 2 * θ ≤ z := by
    have := pos j; have := s0 j; have := thick j
    have : k j ≤ (1 - s j) * (M * r j) := Nat.floor_le (mul_nonneg (by linarith [s1 j]) (by positivity))
    have : T j ≤ 2 * s j * (M * r j) := Nat.floor_le (by positivity)
    have : _ < (k j + 1 : ℝ) := Nat.lt_floor_add_one _
    have : _ < (T j + 1 : ℝ) := Nat.lt_floor_add_one _
    refine ⟨(k j + t j c) / (M * r j), by field_simp, by positivity, (div_le_iff₀ (by positivity)).2 ?_, (le_div_iff₀ (by positivity)).2 ?_⟩ <;>
      cases c <;> simp only [t, ite_true, Bool.false_eq_true, ite_false, Nat.cast_zero] <;> linarith
  choose z e z0 hi lo using near
  have T0 : τ * (M * r 0) ≤ T 0 := by
    have : 2 * s 0 * (M * r 0) < T 0 + 1 := Nat.lt_floor_add_one _
    simp only [s, ite_true] at this; nlinarith [thick 0, mul_pos (Nat.cast_pos.2 M0) (pos 0)]
  have T1 : (0 : ℝ) < T 0 := lt_of_lt_of_le (by have := pos 0; positivity) T0
  have level (y) (F : Fin n → Bool → ℝ) (j : Fin n) : ∑ b with l b = j.1, F (l b) (pick y b) = (Fintype.card β + 1) * Q * (F j true + F j false) := by
    rw [sum_filter, sum y fun i c => if i.1 = j then F i c else 0, Fintype.sum_eq_single j (by simp +contextual [Fin.val_inj])]; simp
  refine ⟨⟨_, few, l, mono, fun b => r (l b), fun _ => ⟨(pos _).le, (thin _).2⟩, fun j => ?_, fun p b => (if l b = 0 then r (l b) else 0) * σ p b, fun p b => ?_,
    by simp +contextual, fun b => k (l b), fun b => Nat.floor_pos.2 ?_, fun y b => t (l b) (pick y b), by simp +contextual [t, T, s], fun y y' => ?_, fun y b => ?_,
    fun y j c => ⟨?_, ?_⟩, T 0 * (1 - ρ) / ((Fintype.card β + 1) * r 0), _, by have := pos 0; positivity, fun p y => ?_,
    fun y => sum y fun j c => t j c * ((2 * j + 2) * (r j ^ (2 * j.1 + 1) / v ^ (j.1 + 1)) * m j), fun y => ?_⟩⟩
  · have := pos j; rw [level default fun i _ => r i ^ (2 * j.1 + 2) * m i, mass]; field_simp; ring
  · split_ifs
    · rw [abs_mul, abs_of_pos (pos _)]; exact mul_le_of_le_one_right (pos _).le (abs p b)
    · simpa using (pos _).le
  · exact (thick (l b)).trans (by have := pos (l b); gcongr; linarith [s1 (l b)])
  · exact_mod_cast (sum y fun j c => t j c).trans (sum y' fun j c => t j c).symm
  · have : z (l b) (pick y b) ≤ 2 := (hi ..).trans (by split_ifs <;> linarith [s0 (l b), s1 (l b)])
    rw [e, mul_right_comm, mul_assoc]; have := pos (l b); gcongr; exact (thin _).2
  · have : ρ ^ j - (if j = 0 then 0 else (1 - ρ) * τ ^ 2) ≤ room l (fun b => m (l b)) (fun b => k (l b) + t (l b) (pick y b)) (fun _ => M ^ 2 * v) j := by
      induction j with
      | zero => simp
      | succ j h =>
        specialize h (by omega)
        lift j to Fin n using c
        have a : z j true ^ (2 * j.1 + 2) + z j false ^ (2 * j.1 + 2) ≤ 2 + 2 * s j ^ 2 := calc
          _ ≤ (1 + s j) ^ (2 * j.1 + 2) + (1 + -s j) ^ (2 * j.1 + 2) := by gcongr; exacts [z0 .., hi j true, z0 .., hi j false]
          _ = _ := by obtain rfl | k := eq_or_ne j 0 <;> [(simp [s]; ring); simp [s, k, one_add_one_eq_two]]
        rw [room_succ, level y fun i c => (k i + t i c) ^ (2 * j.1 + 2) * m i]
        calc _ ≤ ρ ^ j.1 - (if j.1 = 0 then 0 else (1 - ρ) * τ ^ 2) - (1 - ρ) * ρ ^ j.1 / 2 * (2 + 2 * s j ^ 2) := le_of_eq (by
              obtain rfl | k := eq_or_ne j 0 <;> [simp [s]; simp [s, k]] <;> ring)
          _ ≤ _ := sub_le_sub h <| le_of_eq_of_le (by
            have := pos j; simp only [e, mass, prod_const, card_range, mul_pow]; field_simp; ring) (mul_le_mul_of_nonneg_left a (by positivity))
    have a := pow_le_pow_of_le_one ρ0.le r1.le c
    refine le_trans ?_ this; rw [sq]; split_ifs <;> nlinarith [pow_pos ρ0 n]
  · exact sub_le_self _ (sum_nonneg fun b _ => by have := pos (l b); beta_reduce; rw [mass]; positivity)
  · refine Eq.trans (sum_congr rfl fun b _ => ?_) ((sign p y fun j => T j * (2 * j + 2) * (if j = 0 then r j else 0) / v * m j).trans ?_)
    · cases pick y b <;> simp only [t, ite_true, Bool.false_eq_true, ite_false] <;> ring
    have := pos 0
    rw [Fintype.sum_eq_single 0 (by simp +contextual), mass]; congr 1; simp; field_simp
  rw [sum y fun j c => (k j + t j c) * ((2 * j + 2) * (r j ^ (2 * j.1 + 1) / v ^ (j.1 + 1)) * m j)]
  have a := sum_levels ρ n
  have b : ∑ j : Fin n, 2 * ρ ^ j.1 ≤ n * 2 := by simpa using sum_le_card_nsmul univ (fun j : Fin n => 2 * ρ ^ j.1) 2 (by simp [pow_le_one₀ ρ0.le r1.le])
  rw [sum_sub_distrib] at a
  calc _ ≤ M * ∑ j : Fin n, 2 * ρ ^ j.1 - M * (1 - 2 * θ) * ∑ j : Fin n, (2 * j + 2) * ((1 - ρ) * ρ ^ j.1) + M * n * ρ ^ n := by
        rw [mul_sum _ _ (M * (1 - 2 * θ))]; gcongr _ - ∑ _, ?_ + _ with j
        calc _ ≤ M * ((z j true + z j false) / 2) * ((2 * j + 2) * ((1 - ρ) * ρ ^ j.1)) := by
              have a := lo j true; have b := lo j false
              simp only [ite_true, Bool.false_eq_true, ite_false] at a b; gcongr; linarith
          _ = _ := by have := pos j; simp only [e, mass]; field_simp; ring
    _ ≤ M * (4 * n * τ ^ 2) := by
        rw [mul_assoc, mul_assoc, ← mul_sub, ← mul_add, sq]; gcongr
        have : ∑ j : Fin n, (2 * j + 2) * ((1 - ρ) * ρ ^ j.1) ≤ n * 2 := by linarith [show 0 ≤ 2 * n * ρ ^ n by positivity]
        nlinarith [n.cast_nonneg (α := ℝ)]
    _ = τ * (M * r 0) / ((Fintype.card β + 1) * r 0) * (4 * n * τ * (Fintype.card β + 1)) := by have := pos 0; field_simp
    _ ≤ T 0 / ((Fintype.card β + 1) * r 0) * ((1 - ρ) * η) := by have := pos 0; gcongr
    _ = _ := by ring

end RankTwoForms.Hybrid
