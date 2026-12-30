import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.MixingChain.Mixture
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.MixingChain.Moments.GradingOverlap
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.MixingChain.Moments.GaussianQuadraticForm
noncomputable section
namespace SteinbergRankThree.Isogeny.GaussianMixingBounds
open GaussianFoundations Sheaf MeasureTheory Finset Matrix Moments Questions
open scoped UpperHalfPlane
variable {K : Lin} [Ranked K] [Scalars K] {τ : Bool → ℍ} {ν ι : Type} [Fintype ν] [Fintype ι]

namespace Moments
theorem deg_line (M : Cls ν) (f s) : M.deg (.line f s) = s ⬝ᵥ M f *ᵥ s := by
  cases f <;> simp [Cls.deg, Cls.line, mul_vecMulVec, dotProduct_comm]

theorem mean_sum_le [Nonempty ι] {f : ι → (ν → ℝ) → ℝ} {B : ℝ} (m : ∀ j, Modest (f j)) (h : ∀ j, ∫ s, f j s ∂gauss ν ≤ B) :
    ∫ s, ∑ j, (Fintype.card ι : ℝ)⁻¹ * f j s ∂gauss ν ≤ B := by
  rw [integral_finsetSum _ fun j _ => (m j).integrable.const_mul _]
  simp only [integral_const_mul]; grw [h]; simp

theorem mean_add_le {f g h : (ν → ℝ) → ℝ} {A B : ℝ} (t : ℕ) (a : ∫ s, f s ∂gauss ν ≤ A) (b : ∫ s, g s ∂gauss ν ≤ B) (l : ∀ s, h s ≤ t * (f s + g s))
    (p : Modest f := by fun_prop) (q : Modest g := by fun_prop) (r : Modest h := by fun_prop) : ∫ s, h s ∂gauss ν ≤ t * (A + B) := by
  refine (mean_le l).trans ?_
  rw [integral_const_mul, integral_add p.integrable q.integrable]; gcongr

theorem charge_fourth {A : Type} {b : ℕ} (p : 0 < b) (ω : A → Matrix (Fin b) (Fin b) ℤ) (a : A) (h : ∀ i j, ω a i j ^ 2 = 1) :
    ∫ s, charge ω s a ^ 4 ∂gauss (Fin b ⊕ Fin b) ≤ fourth := by
  let B : Matrix (Fin b) (Fin b) ℝ := of fun i j => ω a i j / (2 * b)
  have e i j : (ω a i j : ℝ) ^ 2 = 1 := mod_cast h i j
  convert fourth_le (A := fromBlocks 0 B Bᵀ 0) (isSymm_zero.fromBlocks rfl isSymm_zero) (by simp [trace]) one_pos ?_ using 4 with s
  · simp only [charge, dotProduct, mulVec, Fintype.sum_sum_type]
    simp [B, mul_sum, sum_div]
    conv_rhs => rhs; rw [sum_comm]
    simp only [← sum_add_distrib]; congr! 2; ring
  · simp
  · simp [B, div_pow, e]; field_simp; norm_num
end Moments

namespace Spells
variable {b Λ : ℕ} {T : Twist τ (Fin b ⊕ Fin b)}

theorem trace_cls {ω} (h : Spells Λ ω T) (f) : (T.cls f).trace = 0 := by
  obtain ⟨ε, h⟩ := h f
  simp [-zsmul_eq_mul, Twist.cls, h, trace]

theorem deg_one {ω} (h : Spells Λ ω T) : T.cls.deg 1 = 0 := by simp [Cls.deg, h.trace_cls]

theorem exists_error {A : Type} {ω : A → Matrix (Fin b) (Fin b) ℤ} {a : A} (h : Spells Λ (ω a) T) (p : 0 < b) (q : 0 < Λ) {r : ℝ} (e : r ^ 2 = (4 * Λ * b : ℝ)⁻¹)
    (l : ∑ i, ∑ i', (∑ j, ω a i j * ω a i' j) ^ 2 ≤ 4 * b ^ 3) (f) : ∃ E, Modest E ∧ ∫ s, E s ^ 4 ∂gauss _ ≤ fourth * (b / Λ ^ 2) ^ 2 ∧
      ∀ s, T.cls.deg (.line f (r • s)) = (bif f then 1 else -1) * charge ω s a + E s := by
  obtain ⟨ε, h⟩ := h f
  set D : Matrix (Fin b) (Fin b) ℤ := of fun j k => if j = k then 0 else ∑ i, ε i * ω a i j * ω a i k
  have s : D.IsSymm := .ext fun j k => by simp only [D, of_apply, eq_comm (a := k), mul_right_comm]
  have z j : D j j = 0 := by simp [D]
  have n : ∑ j, ∑ k, D j k ^ 2 ≤ 4 * b ^ 3 := calc
    _ ≤ ∑ j, ∑ k, (∑ i, ε i * ω a i j * ω a i k) ^ 2 := by gcongr 2 with j _ k; by_cases h : j = k <;> simp [D, h, sq_nonneg]
    _ = ∑ i, ∑ i', ↑(ε i * ε i') * (∑ j, ω a i j * ω a i' j) ^ 2 := by
      simp only [sq, sum_mul_sum]; simp only [mul_sum]
      rw [sum_comm_cycle]; congr! 1; rw [sum_comm_cycle]; congr! 3; push_cast; ring
    _ ≤ _ := le_trans (by gcongr with i _ j; rcases Int.units_eq_one_or (ε i * ε j) with h | h <;> simp [h, sq_nonneg]) l
  clear_value D
  refine ⟨_, ?_, fourth_le (A := fromBlocks 0 0 0 (D.map fun x => x / (2 * Λ * b))) (isSymm_zero.fromBlocks rfl (s.map _)) (by simp [trace, z])
    (by positivity) ?_, fun s => ?_⟩
  · simp only [dotProduct, mulVec]; fun_prop
  · rify at n; simp [div_pow, ← sum_div]; grw [n]; field_simp; norm_num
  · rw [Moments.deg_line, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_smul, ← sq, e]
    simp only [charge, dotProduct, mulVec, Fintype.sum_sum_type, Twist.cls, h, Matrix.map_apply, Matrix.smul_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
      fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, smul_eq_mul, mul_add, mul_sum, sum_div, sum_add_distrib, transpose_apply]
    conv_lhs => lhs; rhs; rw [sum_comm]
    simp only [← sum_add_distrib]; congr! 2; cases f <;> simp <;> field_simp <;> ring
end Spells

variable (K τ) in
theorem exists_moments : ∃ C, ∀ κ > (0 : ℝ), ∀ ε > (0 : ℝ), ∃ R : ℝ, ∀ {b Λ : ℕ}, R ≤ b → R * √b ≤ Λ → ∀ {ι : Type} [Fintype ι] [Nonempty ι]
    {ω : ι → Matrix (Fin b) (Fin b) ℤ} {V : ι → Twist τ (Fin b ⊕ Fin b)}, (∀ a i j, ω a i j ^ 2 = 1) →
    (∀ a, ∑ i, ∑ i', (∑ j, ω a i j * ω a i' j) ^ 2 ≤ 4 * b ^ 3) → (∀ a, Spells Λ (ω a) (V a)) → ∀ (c : Chain K V) (t : c.Tempered),
    c.σ ((4 * Λ * b : ℝ)⁻¹ • 1) ≤ ε → κ ≤ ∫ s, lovasz (overlap c) (charge ω s) ∂gauss (Fin b ⊕ Fin b) →
      ∃ r, (chains K V).GaussianMixingBounds ⟨c, t⟩ r (κ / 2) C ε := by
  refine ⟨(8 : ℕ) * (fourth + 1), fun κ hκ ε hε => ?_⟩
  obtain ⟨η, hη, η₁, ηκ, ηε⟩ : ∃ η > 0, η ≤ 1 ∧ η ≤ κ / 8 ∧ η ≤ ε / 8 := ⟨min 1 (min (κ / 8) (ε / 8)), by positivity, by simp⟩
  obtain ⟨R, R₁, Rε, Rη⟩ : ∃ R, 1 ≤ R ∧ 1 / ε ≤ R ∧ fourth / η ^ 4 ≤ R := ⟨max 1 (max (1 / ε) (fourth / η ^ 4)), by simp⟩
  rw [div_le_iff₀ (by positivity)] at Rε Rη
  refine ⟨R, fun {b Λ} hb hΛ ι _ _ ω V one gram sp c t cold mixes => ⟨√(4 * Λ * b)⁻¹, ?_⟩⟩
  have p : 0 < b := by rify; linarith
  have q : 0 < Λ := by rify; exact lt_of_lt_of_le (by positivity) hΛ
  have e := Real.sq_sqrt (x := (4 * Λ * b)⁻¹) (by positivity)
  generalize √(4 * Λ * b)⁻¹ = r at e
  choose E m four deg using fun a => (sp a).exists_error p q e (gram a)
  replace four a f : ∫ s, E a f s ^ 4 ∂gauss _ ≤ η ^ 4 := by
    have := fourth_nonneg
    grw [four, ← hΛ, mul_pow, Real.sq_sqrt (by simp), Rη]; field_simp; exact one_le_pow₀ R₁
  have low a f k := lower_le (m a f) hη (four a f) (k := k)
  have mc a : Modest fun s => charge ω s a := by unfold charge; fun_prop
  refine ⟨by simp; nlinarith, ?_, fun a => (sp a).trace_cls _, e ▸ cold, ?_, fun f => ?_, ?_⟩
  · have : R ≤ Λ := (le_mul_of_one_le_right (by positivity) (Real.one_le_sqrt.2 (R₁.trans hb))).trans hΛ
    simp [e]; field_simp; nlinarith
  · have d (M Z Z' : Cls (Fin b ⊕ Fin b)) : M.deg (Z + Z') = M.deg Z + M.deg Z' := by simp only [Cls.deg, Pi.add_apply, mul_add, trace_add, sum_add_distrib]
    simp only [Law.mean, chains, d, deg]
    refine mean_sum_le (ι := ι) (by fun_prop) fun a => (mean_add_le 2 (low a true 2 (by simp)) (low a false 2 (by simp)) fun s => ?_).trans (by push_cast; nlinarith)
    simp; linarith [sq_nonneg (E a true s - E a false s)]
  · simp only [Law.mean, chains, deg]
    refine mean_sum_le (ι := ι) (by fun_prop) fun a => mean_add_le 8 (charge_fourth p ω a (one a)) ((four a f).trans (pow_le_one₀ hη.le η₁)) fun s => ?_
    grw [Even.add_pow_le (by decide)]; cases f <;> simp <;> linarith
  · simp only [chains, deg, Bool.cond_true, Bool.cond_false, one_mul, neg_mul]
    have k := mean_sum_le (f := fun a s => |E a true s| + |E a false s|) (by fun_prop) fun a =>
      mean_add_le 1 (low a true 1 (by simp)) (low a false 1 (by simp)) (by simp)
    have l := mean_le fun s => mixing_le c (fun a => charge ω s a) (fun a => -charge ω s a) (fun a => charge ω s a + E a true s) fun a => -charge ω s a + E a false s
    rw [integral_add (by modest) (by modest)] at l
    simp only [add_sub_cancel_left, ← lovasz_overlap] at l
    push_cast at k; linarith
