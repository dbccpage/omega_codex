import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.NarrowPolynomials.PrimeSums
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Basic

noncomputable section
namespace AutomorphicGLn.Converse.Average
open AutomorphicGLn.Statement Filter Set Real

def left (K : ℕ) (ξ : ℝ) : ℝ := ⌊ξ * (4 * K)⌋ / (4 * K)

variable (K : ℕ) [NeZero K]

theorem four_mul_pos : (0 : ℝ) < 4 * K := by have := NeZero.pos K; positivity

theorem left_le (ξ : ℝ) : left K ξ ≤ ξ := (div_le_iff₀ (four_mul_pos K)).2 (Int.floor_le _)

theorem lt_left (ξ : ℝ) : ξ < left K ξ + 1 / (4 * K) := by
  rw [left, ← add_div, lt_div_iff₀ (four_mul_pos K)]; exact Int.lt_floor_add_one _

theorem le_left (ξ : ℝ) : ξ - 1 ≤ left K ξ := by linarith [lt_left K ξ, bin_width_le K]

theorem mem_left (ξ : ℝ) : ξ ∈ Icc (left K ξ) (left K ξ + 1 / (4 * K)) := ⟨left_le K ξ, (lt_left K ξ).le⟩

theorem left_mono : Monotone (left K) := fun _ _ h => by have := four_mul_pos K; unfold left; gcongr

theorem left_div (i : ℤ) : left K (i / (4 * K)) = i / (4 * K) := by
  rw [left, div_mul_cancel₀ _ (four_mul_pos K).ne', Int.floor_intCast]

theorem left_left (ξ : ℝ) : left K (left K ξ) = left K ξ := left_div K _

theorem tendsto_left : Tendsto (left K) atTop atTop :=
  tendsto_atTop_mono (le_left K) (tendsto_atTop_add_const_right _ _ tendsto_id)

variable {K} in
theorem left_eq {x ξ : ℝ} (hx : left K x = x) (h : ξ ∈ Ico x (x + 1 / (4 * K))) : left K ξ = x := by
  rw [← hx] at h ⊢
  rw [left, ← add_div, mem_Ico, div_le_iff₀ (four_mul_pos K), lt_div_iff₀ (four_mul_pos K)] at h
  rw [left, Int.floor_eq_iff.2 h, left]

theorem tendsto_exp_mul {a : ℝ} (ha : 0 < a) : Tendsto (fun x => exp (a * x)) atTop atTop :=
  tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop ha)

theorem eventually_mul_le_exp {a : ℝ} (ha : 0 < a) (C : ℝ) : ∀ᶠ x in atTop, C * x ≤ exp (a * x) :=
  ((isLittleO_pow_exp_pos_mul_atTop 1 ha).const_mul_left C).eventuallyLE.mono fun x h =>
    (le_abs_self _).trans (by simpa using h)

variable {k : Type} [Field k] [NumberField k] (ex : Finset ℕ)

def Decays (r : ℝ) (E : Power k → ℂ) : Prop :=
  ∀ᶠ x in atTop, left K x = x → len (bin k K ex x) (shift E (1 / 2)) ≤ exp (-r * x)

omit [NeZero K] in
theorem len_bounded [IsImaginaryQuadratic k] {M : Power k → ℂ} {T : ℝ} (hM : ∀ n, ‖M n‖ ≤ T) :
    ∃ C, ∀ x, len (bin k K ex x) (shift M (1 / 2)) ≤ C := by
  refine ⟨√(2 * exp 1 * T ^ 2), fun x => sqrt_le_sqrt ?_⟩
  have sub : bin k K ex x ⊆ upTo k (x + 1) := fun n hn =>
    mem_upTo.2 (by linarith [(deg_mem_of_mem_bin hn).2, bin_width_le K])
  refine (Finset.sum_le_card_nsmul _ _ (T ^ 2 * exp (-x)) fun n hn => ?_).trans ?_
  · grw [norm_shift, mul_pow, hM, ← exp_nat_mul]
    gcongr; norm_num; linarith [(deg_mem_of_mem_bin hn).1]
  · grw [nsmul_eq_mul, Finset.card_le_card sub, card_upTo, exp_add, exp_neg]
    apply le_of_eq; field_simp

theorem eventually_small {F : Forms k} {K : ℕ} {Y : ℝ} {τ} (h : τ ∈ F.small K Y) : ∀ᶠ Y in atTop, τ ∈ F.small K Y :=
  (eventually_ge_atTop Y).mono fun _ le => F.small_mono le_rfl le h

end AutomorphicGLn.Converse.Average
