import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Integral
import Gln.GaussianModel.Ramanujan.GramIntersectionMatrix.Hecke
import Gln.GaussianModel.Ramanujan.Primitive.OrbitSums

noncomputable section
namespace RamanujanBound.Gram
open Finset RamanujanBound.Lat MeasureTheory ComplexConjugate
open scoped MatrixGroups
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O K]
  [Finite (IsLocalRing.ResidueField O)] {n : ℕ} {Γ : Subgroup SL(n, K)} {Ω : Type} [MulAction Γ Ω] [MeasurableSpace Ω]
  {μ : Measure Ω} {α : Fin n → ℂ} {f : Lat O K n → Ω → ℂ}

def HasSign (r : ℚ) (μ : Measure Ω) (f : Lat O K n → Ω → ℂ) : Prop :=
  ∀ T ⊆ range n, ∀ (c : T → ℂ) (ν : ℝ), (∃ x : T, c x ≠ 0 ∧ ∃ A : Lat O K n, A.level = x + 1 ∧ ¬f A =ᵐ[μ] 0) →
    (∀ (y : T) (A : Lat O K n), A.level = y + 1 →
      ∑ x : T, c x • ∑ B ∈ between (A.scale 1) (A.scale (-1)) (x + 1), (meet r A B : ℂ) • f B = (ν * c y) • f A) → 0 ≤ (-1) ^ (n - 1) * ν

omit [MulAction Γ Ω] in
theorem HasSign.nonneg {r : ℚ} (sign : HasSign r μ f) (hr : 0 < r) (h : IsEigen α f) {T} (sub : T ⊆ range n) {c : T → ℂ} {ν : ℝ}
    (live : ∃ x : T, c x ≠ 0 ∧ ∃ A : Lat O K n, A.level = x + 1 ∧ ¬f A =ᵐ[μ] 0)
    (eq : ∀ y : T, ∑ x : T, scaling O n r y * scaling O n r x * form α y x * c x = ν * c y) : 0 ≤ ν := by
  have lt (x : T) : x.1 < n := mem_range.1 (sub x.2)
  have := sign T sub c (ν / (-r) ^ (n - 1)) live fun y A e => by
    simp only [fun x => sum_meet h hr.ne' (lt x) (lt y) e, smul_smul, ← sum_smul]
    congr 1; push_cast
    rw [div_mul_eq_mul_div, ← eq, sum_div]
    congr! 1; ring
  rw [neg_pow (r : ℝ), ← mul_div_assoc, mul_div_mul_left _ _ (by simp), le_div_iff₀ (by positivity)] at this
  simpa using this

variable [IsFiniteMeasure μ] [MeasurableConstSMul Γ Ω] [SMulInvariantMeasure Γ Ω μ]

theorem exists_norms (h : IsEigenform Γ α f) (reps : ∀ i : ℤ, ∃ R, IsReps Γ (fun A : Lat O K n => A.level = i) R) :
    ∃ N : ℤ → ℝ, (∀ i, 0 ≤ N i) ∧ (∀ i, N i = 0 ↔ ∀ A, A.level = i → f A =ᵐ[μ] 0) ∧
      ∀ i (d : ℕ), esym α d * N i = conj (esym α⁻¹ d) * N (i + d) := by
  choose R hR using reps
  have lp A : MemLp (f A) 2 μ := (h.bounded A).elim fun C b => .of_bound (h.measurable A).aestronglyMeasurable C (.of_forall b)
  have int A B : Integrable (fun ω => conj (f A ω) * f B ω) μ := (lp A).star.integrable_mul (lp B)
  let I A B := ∫ ω, conj (f A ω) * f B ω ∂μ
  have inv (γ : Γ) A B : I (γ • A) (γ • B) = I A B := (integral_smul_eq_self _ (g := γ)).symm.trans (by simp [h.invariant, I])
  let N A := ∫ ω, ‖f A ω‖ ^ 2 ∂μ
  have diag A : I A A = N A := by simp only [I, N, Complex.conj_mul']; exact_mod_cast rfl
  have zero A : N A = 0 ↔ f A =ᵐ[μ] 0 := by
    rw [integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) (lp A).norm.integrable_sq]; simp [Filter.EventuallyEq]
  refine ⟨fun i => ∑ A ∈ R i, N A, fun i => by positivity, fun i => ?_, fun i d => ?_⟩
  · rw [sum_eq_zero_iff_of_nonneg fun _ _ => by positivity]
    simp only [← zero]
    refine ⟨fun z A e => ?_, fun z A m => z A ((hR i).mem m)⟩
    obtain ⟨γ, m⟩ := (hR i).exists_smul e
    simpa [diag, z _ m] using (inv γ A A).symm
  have := (hR i).transport (hR (i + d)) (s := up d) (t := down d) (fun A B => by simp only [mem_down, mem_up]; grind)
    (fun γ A B _ m => smul_mem_up.2 m) I fun γ A B _ _ => inv γ A B
  have left A : ∑ B ∈ up d A, I A B = heckeValue (residues O) α d * N A := by
    rw [← integral_finsetSum _ fun B _ => int A B, ← diag, ← integral_const_mul]
    simp only [← mul_sum, ← Finset.sum_apply, h.eigen d A]; simp [mul_left_comm]
  have right B : ∑ A ∈ down d B, I A B = conj (heckeValue (residues O) α⁻¹ d) * N B := by
    rw [← integral_finsetSum _ fun A _ => int A B, ← diag, ← integral_const_mul]
    simp only [← sum_mul, ← map_sum, ← Finset.sum_apply, h.eigen.down d B]; simp [mul_assoc]
  simpa [left, right, ← mul_sum, heckeValue, mul_assoc, residues_ne] using this

theorem tempered_of_hasSign (h : IsEigenform Γ α f) (reps : ∀ i : ℤ, ∃ R, IsReps Γ (fun A : Lat O K n => A.level = i) R)
    (live : ∃ A, ¬f A =ᵐ[μ] 0) (unit : ‖∏ i, α i‖ = 1) {r : ℚ} (hr : 0 < r) (sign : HasSign r μ f) (k) : ‖α k‖ = 1 := by
  classical
  obtain ⟨N, pos, zero, adj⟩ := exists_norms (μ := μ) h reps
  have p0 : ∏ i, α i ≠ 0 := fun e => by simp [e] at unit
  have ne i : α i ≠ 0 := prod_ne_zero_iff.1 p0 i (mem_univ i)
  have period : Function.Periodic N n := fun i => by
    have := adj i n
    simp only [esym_top, Pi.inv_apply, prod_inv_distrib, Complex.inv_eq_conj unit, Complex.conj_conj] at this
    exact_mod_cast (mul_left_cancel₀ p0 this).symm
  obtain ⟨x₀, l₀, h₀⟩ : ∃ x < n, N (x + 1) ≠ 0 := by
    obtain ⟨A, a⟩ := live
    obtain ⟨i, m, e⟩ := period.exists_mem_Ico (by simpa using k.pos) A.level 1
    refine ⟨(i - 1).toNat, by grind, fun z => a ((zero _).1 ?_ A rfl)⟩
    rw [e, ← z]; congr 1; grind
  have shift (d : ℕ) : ∑ x ∈ range n, N (x + 1 + d) = ∑ x ∈ range n, N (x + 1) := by
    induction d with
    | zero => simp
    | succ d ih =>
      have := (sum_range_succ (fun x : ℕ => N (x + 1 + d)) n).symm.trans (sum_range_succ' ..)
      rw [add_rotate (n : ℤ), period, ih] at this
      simpa [add_assoc, add_comm] using this.symm
  have herm d : esym α d = conj (esym α⁻¹ d) := by
    have := sum_congr (Eq.refl (range n)) fun x _ => adj (x + 1) d
    simp only [← mul_sum, ← Complex.ofReal_sum, shift] at this
    exact mul_right_cancel₀ (Complex.ofReal_ne_zero.2 (sum_pos' (fun (x : ℕ) _ => pos (x + 1))
      ⟨x₀, mem_range.2 l₀, (pos _).lt_of_ne' h₀⟩).ne') this
  let T := {x ∈ range n | N ((x : ℕ) + 1) ≠ 0}
  refine tempered_of_eigenvalues ne (fun d => by simp [herm]) (S := {x : ℕ | N (x + 1) ≠ 0}) ⟨x₀, h₀⟩ (fun x d e => ?_) (T := T)
    (fun x a b => mem_filter.2 ⟨mem_range.2 b, a⟩) (scaling_ne (O := O) (n := n) hr.ne') (fun ν c c0 eq => ?_) k
  · have := adj (x + 1) d
    rw [← herm, mul_right_inj' e, Complex.ofReal_inj] at this
    simp [this, add_right_comm]
  obtain ⟨x, hx⟩ := Function.ne_iff.1 c0
  exact sign.nonneg hr h.eigen (filter_subset ..) ⟨x, hx, by simpa [zero] using (mem_filter.1 x.2).2⟩ eq

open scoped ComplexOrder in
theorem trace_le_of_hasSign (h : IsEigenform Γ α f) (reps : ∀ i : ℤ, ∃ R, IsReps Γ (fun A : Lat O K n => A.level = i) R) (two : 2 ≤ n)
    (live : ∃ A, A.level = 0 ∧ ¬f A =ᵐ[μ] 0) {r : ℚ} (hr : 0 < r) (sign : HasSign r μ f) : (∑ i, α i) * ∑ i, (α i)⁻¹ ≤ n ^ 2 := by
  obtain ⟨N, pos, zero, adj⟩ := exists_norms (μ := μ) h reps
  have ne := h.eigen.ne_zero (by rintro rfl; simp at live)
  have one (α : Fin n → ℂ) : ∑ i, α i = esym α 1 := by simp [esym, powersetCard_one]
  rw [one, one fun i => (α i)⁻¹, ← Pi.inv_def]
  by_cases trace : esym α 1 = 0
  · simp [trace]
  have n₀ : N 0 ≠ 0 := by simpa [zero] using live
  have alive {d} (e : esym α d ≠ 0) : ∃ A : Lat O K n, A.level = d ∧ ¬f A =ᵐ[μ] 0 := by
    have : N d ≠ 0 := fun z => by simpa [z, e, n₀] using adj 0 d
    simpa [zero] using this
  obtain ⟨s, hs⟩ : ∃ s : ℝ, esym α 1 * esym α⁻¹ 1 = s := ⟨‖esym α⁻¹ 1‖ ^ 2 * N 1 / N 0, by
    rw [eq_div_of_mul_eq (by simpa) (adj 0 1)]; push_cast; rw [← Complex.conj_mul']; ring⟩
  rw [hs]
  suffices s ≤ n ^ 2 by exact_mod_cast this
  by_contra! big
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.2 (by omega : 0 < n)
  have m0 : 0 ≠ m := by omega
  have p0 : ∏ i, α i ≠ 0 := prod_ne_zero_iff.2 fun i _ => ne i
  have corners : esym α m * esym α⁻¹ m = s := by
    rw [← hs, esym_compl ne (add_comm 1 m), esym_compl ne (i := m) (j := 1) rfl]; ring
  have last : form α m m = m + 1 := by
    have e (k : Fin (m + 1)) : (univ.erase k).powersetCard m = {univ.erase k} := by simpa using powersetCard_self (univ.erase k)
    simp [form_eq ne, rest, e, fun k => (prod_ne_zero_iff.2 fun i _ => ne i : ∏ i ∈ univ.erase k, α i ≠ 0)]
  have a0 := scaling_ne (O := O) (n := m + 1) hr.ne' 0
  have b0 := scaling_ne (O := O) (n := m + 1) hr.ne' m
  generalize ha : scaling O (m + 1) r 0 = a at a0
  generalize hb : scaling O (m + 1) r m = b at b0
  have gap := mul_lt_mul_of_pos_left big (by positivity : 0 < a ^ 2 * b ^ 2)
  push_cast at gap big
  obtain ⟨ν, neg, root⟩ : ∃ ν < 0, (a ^ 2 * (m + 1) - ν) * (b ^ 2 * (m + 1) - ν) = a ^ 2 * b ^ 2 * s := by
    have : 0 ≤ s := (sq_nonneg _).trans big.le
    refine ⟨((a ^ 2 + b ^ 2) * (m + 1) - √(((a ^ 2 - b ^ 2) * (m + 1)) ^ 2 + 4 * a ^ 2 * b ^ 2 * s)) / 2,
      div_neg_of_neg_of_pos (sub_neg.2 (Real.lt_sqrt_of_sq_lt (by linarith))) two_pos, ?_⟩
    linear_combination Real.sq_sqrt (x := ((a ^ 2 - b ^ 2) * (m + 1)) ^ 2 + 4 * a ^ 2 * b ^ 2 * s) (by positivity) / 4
  let c (x : ℕ) : ℂ := if x = m then (ν - a ^ 2 * (m + 1) : ℝ) else a * b * esym α m
  refine neg.not_ge (sign.nonneg hr h.eigen (T := {0, m}) (by grind) (c := (c ·))
    ⟨⟨m, by simp⟩, ?_, by simpa using alive (d := m + 1) (by rwa [esym_top])⟩ fun ⟨y, mem⟩ => ?_)
  · simpa only [c, ite_true, Complex.ofReal_ne_zero] using (sub_neg.2 (neg.trans (by positivity))).ne
  rw [sum_coe_sort _ fun x => scaling O _ r y * scaling O _ r x * form α y x * c x, sum_pair m0]
  have root := congrArg Complex.ofReal root
  push_cast at root
  obtain rfl | rfl : y = 0 ∨ y = m := by simpa using mem
  · simp [form, c, m0, ha, hb]; ring
  · rw [last]; simp [form, c, m0, ha, hb]
    linear_combination a ^ 2 * b ^ 2 * corners - root
end RamanujanBound.Gram
