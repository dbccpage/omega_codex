import Gln.Reciprocity.FontaineMazur.Heights.Absorption
import Gln.Reciprocity.FontaineMazur.Heights.DigitPointsBoxes
import Gln.Reciprocity.FontaineMazur.Heights.FourPoints.FlagPoints
import Gln.Reciprocity.FontaineMazur.Heights.FourPoints.JetSizeSum

open Finset Filter Topology NumberField Discrete CatZeroCone EuclideanCone ModP FiltrationCone
open scoped NNReal RealInnerProductSpace Matrix
noncomputable section
namespace FontaineMazurTheory.Heights

variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F} {ι κ Γ Δ : Type} [Fintype ι]
  [Fintype κ] [Finite Γ] [Nonempty Γ] [Finite Δ] [Nonempty Δ]

theorem exists_data_of_flags {G : Type} [Finite G] [AddCommGroup G] {K : ℕ} (hK : 0 < K) {Λ δ δ' : ℝ} (hΛ : 0 ≤ Λ)
    (hδ : δ ≤ δ') {φ : Fin 4 → G → Fin (K + 1) → ℤ} {α β : ι → DigitProfile} {M : ι → ℝ} {C : ℝ}
    (mass : Fin 4 → ℕ → ι → ℝ) (total : Fin 4 → ℕ → ℝ)
    (h : ∀ v l, HasData X (φ v) Λ δ (fun i k => if k.1 ≤ l then β i else α i) (mass v l) (total v l))
    (hM : ∀ i, (∑ v, ∑ l ∈ range K, mass v l i) / K ≤ M i) (hC : (∑ v, ∑ l ∈ range K, total v l) / K ≤ C) :
    ∃ x : Fin 4 → ι → CenteredFamily X G,
      (∀ v i, Absorbs (flag K (α i) (β i)) (φ v) (x v i) ∧ LeAlong id (x v i) 1 δ') ∧
      (∀ i, ∑ v, ⟪x v i, 1⟫ ≤ M i) ∧ ∑ v, cost Λ (.pi (x v)) ≤ C := by
  choose x hx le using fun v => (HasData.mean hΛ (h v) hK).mono (β := fun i => flag K (α i) (β i))
    (fun i k => by simp only [sum_range_ite_le, flag, div_eq_inv_mul, mul_smul, Nat.cast_smul_eq_nsmul, smul_add])
    (fun _ => le_rfl) le_rfl
  refine ⟨x, fun v i => ⟨(hx v i).1, (hx v i).2.1.mono hδ⟩, fun i => le_trans ?_ (hM i), le_trans ?_ hC⟩ <;>
    rw [sum_div]
  exacts [sum_le_sum fun v _ => (hx v i).2.2, sum_le_sum fun v _ => le v]

variable (X) in
theorem exists_data : ∃ c : ℕ, ∀ K m : ℕ, 0 < K → c * K ≤ m → ∀ (ι : Type) [Fintype ι] (a : ι → DigitProfile)
    (Λ A W : ℝ), 0 ≤ Λ → 0 ≤ W → (∀ i, a i ≤ 1 ∧ Fits (m - c * K) (a i)) →
    (∀ m' : ℕ, m ≤ m' + c * K → m' ≤ m + c * K → cost (2 * Λ) (boxPoint X a fun _ => m') ≤ A + m' * W) →
    (∃ x : Fin 4 → ι → CenteredFamily X (Box (sides m K)),
      (∀ v i, Absorbs (flag K (a i) 1) (fun d => jets K v *ᵥ Box.val d) (x v i) ∧ LeAlong id (x v i) 1 (c * √K)) ∧
      (∀ i, ∑ v, ⟪x v i, 1⟫ ≤ 2 * (K + 1) * logMass (a i) +
        (2 * ∑ l, (sides m K l : ℝ) + K * (K + 1) / 6) * Real.log 2 + c * K * √m) ∧
      ∑ v, cost Λ (.pi (x v)) ≤ 2 * (K + 1) * A +
        (2 * ∑ l, (sides m K l : ℝ) - K * (K + 1) / 6 + c * K * √m) * W + c * Λ * Fintype.card ι * K) ∧
    ∃ x : Fin 4 → ι → CenteredFamily X (Box (sides m K)),
      (∀ v i, Absorbs (flag K 0 (a i)) (fun d => jets K v *ᵥ Box.val d) (x v i) ∧ LeAlong id (x v i) 1 (c * √K)) ∧
      (∀ i, ∑ v, ⟪x v i, 1⟫ ≤ 2 * (K + 1) * logMass (a i) + c * K * √m) ∧
      ∑ v, cost Λ (.pi (x v)) ≤ 2 * (K + 1) * A +
        (2 * ∑ l, (sides m K l : ℝ) + K * (K + 1) / 6 + c * K * √m) * W + c * Λ * Fintype.card ι * K := by
  refine ⟨1000, fun K m hK hm ι _ a Λ A W hΛ hW ha affine => ?_⟩
  have one : (1 : ℝ) ≤ K := mod_cast hK
  have root : (K : ℝ) ≤ K * √K := le_mul_of_one_le_right (by positivity) (Real.one_le_sqrt.2 one)
  have large : (K : ℝ) * √K ≤ K * √m := by gcongr; omega
  have hδ : 4 * √(Fintype.card (Fin (K + 1))) ≤ (1000 : ℕ) * √K := by
    have : √(K + 1) ≤ 2 * √K := (Real.sqrt_le_left (by positivity)).2 (by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith)
    push_cast [Fintype.card_fin]
    linarith [Real.sqrt_nonneg K]
  have fits {n : ℕ} (h : m ≤ n + 7 * K) (i) : Fits n (a i) := (ha i).2.mono (by omega) fun _ _ => id
  have split (v) (s : Finset (Fin (K + 1))) (A W : ℝ) :
      ∑ k ∈ s, (A + jetSize m K v k * W) = #s * A + (∑ k ∈ s, jetSize m K v k) * W := by
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, sum_mul]
  have total {v} {s : Finset (Fin (K + 1))} {n : s → ℕ} (h : ∀ i, m ≤ n i + 7 * K ∧ n i ≤ m + 7 * K)
      (near : |∑ i, (n i : ℝ) - ∑ k ∈ s, jetSize m K v k| ≤ 22 * (K * √K)) :
      ∑ k, cost (2 * Λ) (boxPoint X a fun _ => n k) ≤ 22 * (K * √K) * W + ∑ k ∈ s, (A + jetSize m K v k * W) := by
    refine (sum_le_sum fun k _ => affine (n k) (by have := h k; omega) (by have := h k; omega)).trans ?_
    rw [split, sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_mul, card_univ, Fintype.card_coe]
    linarith [mul_le_mul_of_nonneg_right (abs_le.1 near).2 hW]
  have l₀ := Real.log_nonneg one_le_two
  have l₁ : Real.log 2 ≤ 1 := Real.log_two_lt_d9.le.trans (by norm_num)
  have spare : 0 ≤ Λ * Fintype.card ι * K := by positivity
  have error : 104 * (K * √K) + (K + 1) / 3 ≤ 1000 * (K * √m) := by linarith
  have room : 0 ≤ K * √K * W := by positivity
  constructor
  · refine exists_data_of_flags hK hΛ hδ
      (fun v l i => (∑ k, (sides m K k : ℝ) + 26 * (K * √K)) * Real.log 2 +
        ∑ k : Fin (K + 1) with ¬k.1 ≤ l, (logMass (a i) + jetSize m K v k * -Real.log 2))
      (fun v l => 22 * (K * √K) * W + ∑ k : Fin (K + 1) with ¬k.1 ≤ l, (A + jetSize m K v k * W))
      (fun v l => ?_) (fun i => ?_) ?_
    · obtain ⟨b, n, inj, zero, short, each, near⟩ := exists_short_vectors (m := m) hK (by omega) v
        (s := {k | ¬k.1 ≤ l}) (by simp only [mem_filter_univ]; omega)
      refine (hasData_forward hΛ inj zero short (fun i => (ha i).1) fun i k => fits (each k).1 i).mono
        (fun i k => by simp only [mem_filter_univ, ite_not]) (fun i => ?_)
        ((sum_le_sum fun k _ => cost_penalisedHeight_mono hΛ (by linarith)).trans (total each near))
      rw [split, Fintype.card_fin, Nat.cast_succ]
      linarith [mul_le_mul_of_nonneg_right (abs_le.1 near).1 l₀, mul_le_mul_of_nonneg_right root l₀,
        mul_le_mul_of_nonneg_right one l₀]
    · rw [mean_last_jets hK, Nat.cast_ofNat]
      linarith [mul_le_mul error l₁ l₀ (by positivity)]
    · rw [mean_last_jets hK, Nat.cast_ofNat]
      linarith [mul_le_mul_of_nonneg_right error hW, mul_le_mul_of_nonneg_right one hW]
  · refine exists_data_of_flags hK hΛ hδ
      (fun v l i => 0 + ∑ k : Fin (K + 1) with k.1 ≤ l, (logMass (a i) + jetSize m K v k * 0))
      (fun v l => 100 * Λ * Fintype.card ι * (2 * K) + 22 * (K * √K) * W +
        ∑ k : Fin (K + 1) with k.1 ≤ l, (A + jetSize m K v k * W)) (fun v l => ?_) (fun i => ?_) ?_
    · obtain ⟨B, n, hB, short, each, near⟩ := exists_short_forms (m := m) hK (by omega) v
        (s := {k | k.1 ≤ l}) (by simp only [mem_filter_univ]; omega)
      refine (hasData_backward hΛ (Matrix.det_ne_zero_of_right_inverse (exists_jets_mul_jets K v).choose_spec)
        hB short (fun i => (ha i).1) (fun i k => fits (by unfold sides; omega) i)
        fun i k => fits (each k).1 i).mono (fun i k => by simp only [mem_filter_univ]) (fun i => by simp) ?_
      rw [add_comm, add_assoc]
      refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity)) (total each near)
      exact_mod_cast (card_le_univ _).trans (by rw [Fintype.card_fin]; omega)
    · rw [mean_first_jets hK, Nat.cast_ofNat]
      linarith
    · rw [mean_first_jets hK, Nat.cast_ofNat]
      linarith [mul_le_mul_of_nonneg_right error hW]

end FontaineMazurTheory.Heights
