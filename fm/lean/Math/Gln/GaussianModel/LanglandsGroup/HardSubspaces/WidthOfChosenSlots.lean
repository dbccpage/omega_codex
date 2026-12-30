import Gln.GaussianModel.LanglandsGroup.HardSubspaces.RandomSignsMean
import Gln.GaussianModel.LanglandsGroup.HardSubspaces.SmoothingShuffle
import Gln.GaussianModel.LanglandsGroup.HardSubspaces.Width
import Gln.GaussianModel.MaassForms.HardSubspace.Permutations.WidthRetention

noncomputable section
namespace LanglandsGroupTheory.Hard
open GaussianFoundations Maass Maass.HardSubspace₂.Permutations Finset Equiv MeasureTheory
open scoped BigOperators

variable {K : Lin} [Tensor K] {α Ω : Type*} [Fintype α] [Fintype Ω] [Nonempty Ω] (Q : Maass.Partition K α) {M : ℝ}

section
variable (o : Ω → α → ℝ) {f : Ω → α → ℝ} (Y Z : K.Sub Unit)

def graded (f : Ω → α → ℝ) (Y : K.Sub Unit) : ℝ := 𝔼 σ, ∑ a, f σ a * grade Q (o σ) Y a

theorem graded_sub_le {e : Ω → α → ℝ} {d : ℝ} (p : 0 ≤ M) (q : ∀ σ a, 0 ≤ e σ a) (h : ∀ σ a, |f σ a| ≤ M + e σ a) (l : ∀ a, 𝔼 σ, e σ a ≤ d) :
    graded Q o f Y - graded Q o f Z ≤ M * dist Y Z + d := by
  have k σ : ∑ a, f σ a * (grade Q (o σ) Y a - grade Q (o σ) Z a) ≤ M * dist Y Z + ∑ a, rk (Q a) * e σ a := by
    grw [← sum_abs_grade_sub Q (o σ) Y Z, mul_sum, ← sum_add_distrib]; refine sum_le_sum fun a _ => (le_abs_self _).trans ?_
    have := q σ a
    grw [abs_mul, h, add_mul, mul_comm (e σ a)]; gcongr; exact abs_grade_sub_le Q
  simp only [graded, ← expect_sub_distrib, ← sum_sub_distrib, ← mul_sub]; refine (expect_le_expect fun σ _ => k σ).trans ?_
  simp only [expect_add_distrib, Fintype.expect_const, expect_sum_comm, ← mul_expect]; gcongr; exact Q.mean_le fun a _ => l a

theorem abs_graded_le {d : ℝ} (l : ∀ a, 𝔼 σ, |f σ a| ≤ d) : |graded Q o f Y| ≤ d := by
  rw [graded, expect_sum_comm]; refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun a _ => ?_).trans (Q.mean_le fun a _ => l a))
  rw [mul_expect]; exact (abs_expect_le ..).trans (expect_le_expect fun σ _ => by grw [abs_mul, abs_grade_le, mul_comm])

theorem graded_sum {I : Type*} (s : Finset I) (f : I → Ω → α → ℝ) : graded Q o (fun σ a => ∑ i ∈ s, f i σ a) Y = ∑ i ∈ s, graded Q o (f i) Y := by
  simp only [graded, sum_mul, sum_comm (t := s), expect_sum_comm]

theorem le_wd (c c₁ c₂ : α → ℝ) : ∑ a, c a * (grade Q c₁ Y a - grade Q c₂ Y a) ≤ wd Q Y c := by
  classical
  obtain ⟨m, l⟩ := Finite.exists_ge c
  have i a (_ : a ∈ univ) : Integrable ((Set.Ico m (c a)).indicator fun _ => grade Q c₁ Y a - grade Q c₂ Y a) :=
    (integrableOn_const (by simp)).integrable_indicator measurableSet_Ico
  refine le_trans ?_ (integral_mono (integrable_finsetSum _ i) (integrable_cutWidth ..) fun τ => ?_)
  · simp [integral_finsetSum _ i, l, sub_mul, ← mul_sum, sum_grade]
  by_cases h : m ≤ τ <;> simp only [Set.indicator_apply, Set.mem_Ico, h, true_and, false_and, ← sum_filter]
  · let s : Finset α := {a | τ < c a}
    rw [show {a | τ < c a} = (s : Set α) by simp [s], cutWidth, ← coe_compl, summands_coe, summands_coe, sum_sub_distrib]
    linarith [le_sum_grade Q c₂ Y s, le_sum_grade Q c₁ Y sᶜ, sum_grade Q c₁ Y, sum_add_sum_compl s (grade Q c₁ Y)]
  · simpa using cutWidth_nonneg Q

end

variable {I : Type} [Fintype I] [DecidableEq I] {n h T : ℕ} [NeZero h]

def part (w : α → I → Fin n → Bool) (S : Finset I) (σ : I → Fin n → Bool) (a : α) : ℝ := ∑ i ∈ S, dot (σ i) (w a i)

theorem graded_le {w : α → I → Fin n → Bool} {w' : α → I ⊕ I → Fin n → Bool} {S : Finset I} {v : I → Fin n → Bool}
    (e : ∀ a i, w' a (.inl i) = if i ∈ S then w a i else v i) (o Y) :
    2 * graded Q o (part w S) Y ≤ 𝔼 σ, wd Q Y (part w' univ σ) := by
  let ν (σ : I → Fin n → Bool) a := grade Q (o σ) Y a - grade Q (o fun i l => !σ i l) Y a
  have odd := Fintype.expect_bijective _ (Function.Involutive.bijective (f := fun (σ : I → Fin n → Bool) i l => !σ i l) fun _ => by simp) _
    (fun σ => ∑ a, part w S σ a * grade Q (o σ) Y a) fun _ => rfl
  have neg σ a : part w S (fun i l => !σ i l) a = -part w S σ a := by simp only [part, dot_not, sum_neg_distrib]
  simp only [neg, neg_mul, sum_neg_distrib, expect_neg_distrib] at odd
  rw [← Fintype.expect_equiv (sumArrowEquivProdArrow ..).symm _ _ fun _ => rfl, ← univ_product_univ, expect_product]
  calc _ = 𝔼 σ, ∑ a, part w S σ a * ν σ a := by simp only [ν, mul_sub, sum_sub_distrib, expect_sub_distrib, graded]; linarith
    _ ≤ _ := expect_le_expect fun σ _ => le_trans ?_ (expect_le_expect fun σ' _ => le_wd Q Y _ (o σ) (o fun i l => !σ i l))
  have mean a : 𝔼 σ', part w' univ ((sumArrowEquivProdArrow ..).symm (σ, σ')) a = part w S σ a + ∑ i with i ∉ S, dot (σ i) (v i) := by
    have z i (y : Fin n → Bool) : 𝔼 σ' : I → Fin n → Bool, dot (σ' i) y = 0 := by
      simpa [expect_odd (f := fun z => z)] using expect_mul_indep (dot · y) (g := fun _ => 1) (i := i) (by simp)
    simp [part, expect_add_distrib, expect_sum_comm, z, e, apply_ite, sum_ite]
  simp [expect_sum_comm, ← expect_mul, mean, add_mul, sum_add_distrib, ← mul_sum, sum_grade, ν]

theorem exists_retained [Nonempty I] (two : Halves K) {X : K.Sub Unit} {π : α → Perm I} (w : α → I → Fin n → Bool) {c γ r : ℝ} (c0 : 0 < c) (n0 : 0 < n)
    (hγ : γ = c / (8 * h)) (hr : r = √(Fintype.card I) * √n) (wide : c * r ≤ graded Q (part w univ) (part w univ) X) (hT : 4 * T ≤ γ ^ 2 * √(Fintype.card I))
    {B : (I → Fin h) → K.Sub Unit} (splits : ∀ ω, ∀ i ∈ selected ω, SplitsBy Q (π · i) (B ω)) (near : 𝔼 ω, dist X (B ω) ≤ c ^ 2 / 32) :
    ∃ S F, IsSmoothing T Q X π S F ∧ T * (γ * r) ≤ ∑ t ∈ range T, graded Q (part w univ) (part w S) (F t) := by
  have h1 : (1 : ℝ) ≤ h := mod_cast NeZero.pos h
  have γ0 : 0 < γ := by rw [hγ]; positivity
  have r0 : 0 < r := by rw [hr]; positivity
  obtain ⟨M, hM, M0⟩ : ∃ M, M = 2 * √n / γ ∧ 0 < M := ⟨_, rfl, by positivity⟩
  let τ i := graded Q (part w univ) fun σ a => trunc M (dot (σ i) (w a i))
  have clip S Y : |graded Q (part w univ) (part w S) Y - ∑ i ∈ S, τ i Y| ≤ γ * r := by
    convert abs_graded_le Q (part w univ) Y fun a => expect_abs_sum_le M0 (w a) S using 1
    · simp only [τ, ← graded_sum]; simp only [graded, sum_sub_distrib, sub_mul, expect_sub_distrib, part]
    · rw [hM, hr]; field_simp; simp
  obtain ⟨F, k⟩ := exists_smoothings T Q X π two
  let φ S i := ∑ t ∈ range T, τ i (F S t)
  have full ω : T * (r * (3 * c / 4) - γ * r - r * (8 / c) * dist X (B ω)) ≤ ∑ i, φ (selected ω) i := by
    have a Y : r * (3 * c / 4) - γ * r - r * (4 / c) * (dist X (B ω) + dist Y (B ω)) ≤ ∑ i, τ i Y := by
      have t0 : 0 < r * (4 / c) := by positivity
      have := graded_sub_le Q (part w univ) X Y (f := part w univ) (e := fun σ a => part w univ σ a ^ 2 / (r * (4 / c))) (d := r * c / 4) t0.le
        (fun _ _ => by positivity) (fun σ a => by
          rw [← sub_le_iff_le_add', le_div_iff₀ t0, ← sq_abs]; nlinarith only [sq_nonneg (|part w univ σ a| - r * (4 / c) / 2), sq_nonneg (r * (4 / c))])
        fun a => by simp only [← expect_div, part, expect_sq_sum_dot]; field_simp; simp [hr, mul_pow]
      grw [dist_triangle_right X Y (B ω)] at this; linarith [abs_le.1 (clip univ Y)]
    rw [sum_comm]; refine le_trans ?_ (sum_le_sum fun t _ => a _)
    simp only [sum_sub_distrib, ← mul_sum, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
    grw [(k _).1.idle (splits ω)]; apply le_of_eq; ring
  obtain ⟨ω, -, g⟩ : ∃ ω : I → Fin h, ω ∈ univ ∧ 2 * (T * (γ * r)) ≤ ∑ i ∈ selected ω, φ (selected ω) i := by
    refine exists_le_of_le_expect univ_nonempty ?_
    have a := expect_selected (h := h) (φ := φ) (d := fun S i => M * total T (F S) (F (S.erase i))) (fun _ _ => by unfold total; positivity) fun S i => by
      rw [← sub_le_iff_le_add', ← sum_sub_distrib, total_comm, total, mul_sum]
      exact sum_le_sum fun t _ => (graded_sub_le Q _ _ _ (e := 0) (d := 0) M0.le (by simp) (by simp [abs_trunc_le M0.le]) (by simp)).trans (add_zero _).le
    have b := expect_le_expect fun ω (_ : ω ∈ univ) => full ω
    have e := expect_le univ_nonempty fun (ω : I → Fin h) _ => (k (selected ω)).2
    simp only [sum_add_distrib, expect_add_distrib, ← mul_sum, ← mul_expect, expect_sub_distrib, Fintype.expect_const] at a b
    have : 3 * (T * (γ * r)) ≤ (𝔼 ω : I → Fin h, ∑ i, φ (selected ω) i) / h :=
      calc _ = T * (r * (3 * c / 4) - h * (γ * r) - r * (8 / c) * (c ^ 2 / 32)) / h := by rw [hγ]; field_simp; ring
        _ ≤ _ := by grw [← b]; gcongr _ * (_ - ?_ - _ * ?_) / _; exact le_mul_of_one_le_left (by positivity) h1
    have : M * (2 * T ^ 2) ≤ T * (γ * r) :=
      calc _ = T * (M / 2 * (4 * T)) := by ring
        _ ≤ _ := by grw [hT, hM, hr]; apply le_of_eq; field_simp
    linarith [mul_le_mul_of_nonneg_left e M0.le]
  refine ⟨_, _, (k (selected ω)).1, ?_⟩
  have := sum_le_sum fun t (_ : t ∈ range T) => (abs_le.1 (clip (selected ω) (F (selected ω) t))).1
  rw [sum_sub_distrib, sum_comm, sum_const, card_range, nsmul_eq_mul] at this; linarith

end LanglandsGroupTheory.Hard
