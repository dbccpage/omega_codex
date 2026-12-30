import Gln.GaussianModel.RankTwo.Automorphic.Twists.LindelofBound
import Gln.GaussianModel.RankTwo.Automorphic.Twists.FunctionalEquation

noncomputable section
namespace Automorphic
open NumberField Filter GaussianFoundations.Zeros.LFun Twists Complex ComplexConjugate
open scoped Real
variable {F : Type} [Field F] [NumberField F]

def Steady (b : Ideal (𝓞 F) → ℂ) (d B T κ : ℝ) : Prop := ∃ a r Λ, Completed a r 0 Λ ∧ (∀ ξ, ‖a ξ‖ ≤ d) ∧
  (∀ s : ℂ, 1 < s.re → HasSum (fun 𝔫 => b 𝔫 / (𝔫.absNorm : ℂ) ^ s) (Complex.exp (LSeries (logCoeff a) s))) ∧
  ∀ t : ℝ, |t - T| ≤ B ^ 2 → |2 * (r + (arch k1 a (1 / 2 + t * I)).re) - κ| ≤ (B ^ 8)⁻¹

variable (F) in
theorem Twists.equation_of_steady (d k : ℕ) : ∃ A : ℕ, ∀ᶠ B : ℝ in atTop, ∀ T ∈ Set.Icc (B ^ k) (2 * B ^ k), ∀ u ≥ A * Real.log B, ∀ κ,
    |κ - 2 * u| ≤ k ^ 2 * Real.log B → ∀ b : Ideal (𝓞 F) → ℂ, Steady b d B T κ → Nonempty (Equation b A u B T κ) := by
  obtain ⟨C, lin⟩ := finite_le d
  obtain ⟨D, _, conv⟩ := convexity d
  obtain ⟨A, eA⟩ : ∃ A, A = k ^ 2 + 1 + 100 * d * (k + 1) := ⟨_, rfl⟩
  use A + 300 * d
  filter_upwards [eventually_ge_atTop C, eventually_ge_atTop 21, Real.tendsto_log_atTop.eventually_ge_atTop 1] with B hC big lB T t u low κ near b ⟨a, r, Λ, h, le, sum, st⟩
  have one : 1 ≤ B := by linarith
  have p := one_pos.trans_le one
  have scale : |r - u| ≤ A * B.log := by
    have o := one_le_pow₀ (n := k) one
    have : 7 * (1 + |(1 / 2 + T * I).im|) ≤ B ^ (k + 1) := by simp [pow_succ]; rw [abs_of_nonneg] <;> nlinarith [t.1, t.2]
    have x := (abs_re_le_norm _).trans (norm_arch_one_le_log h.measurable le (s := 1 / 2 + T * I) (by norm_num))
    grw [this, Real.log_pow] at x
    have y := (st T (by simp; positivity)).trans (inv_le_one_of_one_le₀ (one_le_pow₀ one))
    rw [abs_le] at x y near ⊢
    push_cast [eA] at x ⊢
    constructor <;> linarith
  obtain ⟨ε, n, symm⟩ := h.symm
  let g (s) := arch k0 a s + r * s
  have dg (s : ℂ) (p : 0 < s.re) : HasDerivAt g (arch k1 a s + r) s := (hasDerivAt_archimedean_k0 h.measurable le p).add (hasDerivAt_const_mul _)
  let γ (s) := ε * conj (exp (g (1 - conj s))) / exp (g s)
  have bound (s : ℂ) (m : s.re ∈ Set.Icc (1 / 2 - 1 / 4) (1 / 2)) : ‖γ s‖ ≤ rexp (r * (1 - 2 * s.re)) * (7 * (1 + |s.im|)) ^ (300 * d) := by
    obtain ⟨l, u⟩ := m
    simp only [γ, show 1 - conj s = s + (1 - 2 * s.re : ℝ) by apply Complex.ext <;> simp; ring]
    grw [← exp_norm_arch_zero_sub_le h.measurable le (h := 1 - 2 * s.re) (by constructor <;> linarith) (by constructor <;> linarith), ← re_le_norm (_ - _)]
    simp [n, norm_exp, ← Real.exp_add, ← Real.exp_sub, g]; linarith
  refine ⟨1 / 4, finite a r Λ, γ, _, by norm_num, fun s l => finite_eq h l ▸ sum s l,
    ⟨fun s m => (differentiable_finite h le (by linarith [m.1])).differentiableWithinAt, _, by positivity, _, fun s m => conv h le s (by linarith [m.1])⟩,
    ⟨.div (.const_mul (differentiableOn_mirror (f := fun s => exp (g s)) fun s m => (dg _ (by simp; linarith [m.2])).differentiableAt.cexp) ε)
      (fun s m => (dg s (by linarith [m.1])).differentiableAt.cexp.differentiableWithinAt) (by simp), rexp |r| * 7 ^ (300 * d), by positivity, 300 * d, fun s m => ?_⟩,
    fun s _ => ?_, fun s e => ?_, fun s m => ?_, turns_of_log n (fun t => dg _ (by simp)) fun t => by simp only [γ, mirror_line], fun t m => ?_⟩
  · grw [bound s m, mul_pow, mul_assoc]; gcongr; nlinarith [m.1, m.2, le_abs_self r, abs_nonneg r]
  · rw [finite, symm s]; simp only [finite, γ, g, map_div₀, ← exp_conj]; field_simp
  · grw [bound s (by norm_num [e]), pow_add, ← mul_assoc, e]
    gcongr ?_ * (?_ * _) ^ _; swap; linarith
    grw [← abs_nonneg, add_zero, mul_one, ← Real.exp_log (pow_pos p A), ← Real.exp_add]
    simp; linarith [abs_le.1 scale]
  · grw [lin h le s (by constructor <;> linarith [m.1, m.2]), hC]
    gcongr rexp ?_ * _ * _
    push_cast at low
    linarith [show |r| ≤ 2 * u by rw [abs_le] at scale ⊢; constructor <;> linarith [show 0 ≤ d * B.log by positivity]]
  rw [add_re, add_comm]; exact st t m

theorem reflects_of_steady {c : Place F → ℕ → ℂ} (one : ∀ v, c v 0 = 1) (le : ∀ v, ∀ k : ℕ, ‖c v k‖ ≤ k + 1) (d : ℝ) (k : ℕ) :
    ∀ᶠ l : ℕ in atTop, ∀ᶠ B : ℝ in atTop, ∀ T ∈ Set.Icc (B ^ k) (2 * B ^ k), ∀ 𝔮 ∈ moduli F (B ^ l), ∀ κ,
      |κ - 2 * Real.log (pnorm 𝔮)| ≤ k ^ 2 * Real.log B → (∀ ψ, Admissible 𝔮 B ψ → Steady (fun 𝔫 => euler c 𝔫 * ψ.χ 𝔫) d B T κ) →
        Reflects (euler c) 𝔮 B T k := by
  obtain ⟨A, h⟩ := equation_of_steady F ⌈d⌉₊ k
  filter_upwards [reflects (moment_euler one le 2) k A, eventually_ge_atTop A] with l r big
  filter_upwards [r, h, eventually_ge_atTop 1] with B r h one T t 𝔮 q κ near st
  refine r T t 𝔮 q κ near fun ψ adm => h T t _ ?_ κ near _ ?_
  · rw [← Real.log_pow]; exact Real.log_le_log (by positivity) ((pow_le_pow_right₀ one big).trans (mem_moduli.1 q).2.1)
  obtain ⟨a, r, Λ, h, b, e⟩ := st ψ adm
  exact ⟨a, r, Λ, h, fun ξ => (b ξ).trans (Nat.le_ceil d), e⟩

end Automorphic
