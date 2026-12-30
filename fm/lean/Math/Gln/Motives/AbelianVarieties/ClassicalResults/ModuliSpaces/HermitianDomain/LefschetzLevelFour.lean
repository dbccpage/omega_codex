import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.HermitianDomain.ClassicalThetaSeries
import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamily.ThetaTransformationLemmas

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.HalfTwist₂
open ShtukaTheory.Abelian Matrix Complex
open SiegelFamily (sym siegel classicalThetaSeries pos IsClassicalThetaFunction)
open SiegelFamily.TransportA (mat lo hi law ratio)
open scoped Real

namespace LefschetzLevelFour
variable {g : ℕ} {τ : sym g} {f h : (Fin g → ℂ) → ℂ}

theorem cl_mul (hf : IsClassicalThetaFunction 2 τ 0 f) (hh : IsClassicalThetaFunction 2 τ 0 h) (a : Fin g → ℂ) : IsClassicalThetaFunction 4 τ 0 fun x => f (x + a) * h (x + -a) where
  diff := by
    have := hf.diff
    have := hh.diff
    fun_prop
  one j z := by rw [add_right_comm z _ a, add_right_comm z _ (-a), hf.one, hh.one]
  tau j z := by
    rw [add_right_comm z _ a, add_right_comm z _ (-a), hf.tau, hh.tau, mul_mul_mul_comm, ← Complex.exp_add]
    congr 2
    simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply]
    push_cast
    ring

theorem cl_add (hf : IsClassicalThetaFunction 2 τ 0 f) (a : Fin g → ℂ) : IsClassicalThetaFunction 2 τ a fun x => f (x + a) where
  diff := by
    have := hf.diff
    fun_prop
  one j z := by rw [add_right_comm z _ a, hf.one]
  tau j z := by rw [add_right_comm z _ a, hf.tau, Pi.add_apply, Pi.zero_apply, add_zero]

theorem exp_single (j k : Fin g) : exp (2 * π * I * (Pi.single j 1 : Fin g → ℂ) k) = 1 := by
  by_cases h : k = j <;> simp [h]

theorem cl_one (hf : IsClassicalThetaFunction 2 τ 0 f) (j : Fin g) : IsClassicalThetaFunction 2 τ 0 fun x => f (x + (2 : ℂ)⁻¹ • Pi.single j 1) where
  diff := by
    have := hf.diff
    fun_prop
  one k z := by rw [add_right_comm z, hf.one]
  tau k z := by
    have e1 (x : ℂ) : exp x = exp (x + 2 * π * I * (Pi.single j 1 : Fin g → ℂ) k) := by
      rw [Complex.exp_add, exp_single, mul_one]
    rw [add_right_comm z, hf.tau, e1]
    congr 2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring

theorem cl_tau (hf : IsClassicalThetaFunction 2 τ 0 f) (j : Fin g) : IsClassicalThetaFunction 2 τ 0 fun x => exp (2 * π * I * x j) * f (x + (2 : ℂ)⁻¹ • τ.1 j) where
  diff := by
    have := hf.diff
    fun_prop
  one k z := by rw [add_right_comm z, hf.one, Pi.add_apply, mul_add, Complex.exp_add, exp_single, mul_one]
  tau k z := by
    rw [add_right_comm z, hf.tau, ← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
    congr 2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, τ.2 k j]
    push_cast
    ring

theorem int_of_exp {x : ℝ} (h : exp (2 * π * I * x) = 1) : ∃ k : ℤ, x = k := by
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 h
  rw [mul_comm (k : ℂ)] at hk
  exact ⟨k, by exact_mod_cast mul_left_cancel₀ Complex.two_pi_I_ne_zero hk⟩

theorem points (hτ : τ ∈ siegel g) {w : Fin g → ℂ} {e : HomologyBasisIndex g → ℝ} {c : ℂ}
    (hc : ∀ k, classicalThetaSeries 4 k τ (w + pos τ e) = c * classicalThetaSeries 4 k τ w) (i) : ∃ k : ℤ, e i = k := by
  have hi (z) : ∃ f : {f // IsClassicalThetaFunction 2 τ 0 f}, f.1 z ≠ 0 := by
    obtain ⟨k, hk⟩ := Move1.exists_ne le_rfl hτ z
    exact ⟨⟨_, Move1.cl two_pos hτ k⟩, hk⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = pos τ e := ⟨_, rfl⟩
  rw [← hδ] at hc
  obtain ⟨b, r, -, hb, hr⟩ := ratio (ι := {f // IsClassicalThetaFunction 2 τ 0 f}) (P := fun z f => f.1 (z + δ)) (R := fun z f => f.1 z) two_pos
    (Move1.bij hτ).2 (fun f => cl_add f.2 δ) (fun f => f.2) fun x => by
      refine ⟨Function.ne_iff.2 (hi _), ?_⟩
      obtain ⟨h, hh⟩ := hi (w + δ + -(x - w))
      refine ⟨c * h.1 (w + -(x - w)) / h.1 (w + δ + -(x - w)), funext fun f => ?_⟩
      obtain ⟨k, hk⟩ := Move1.span (by norm_num) hτ (cl_mul f.2 h.2 (x - w))
      have e1 := hk (w + δ)
      simp only [hc, mul_left_comm _ c, ← Finset.mul_sum] at e1
      rw [← hk w, show w + δ + (x - w) = x + δ by abel, show w + (x - w) = x by abel] at e1
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hh]
      linear_combination e1
  obtain rfl : b = e + e := (Move1.bij hτ).1 (by
    rw [SiegelFamily.TangentVectorRigidity.pos_add, ← hδ, ← hb, zero_add, ← add_smul]
    norm_num)
  have hr0 : r ≠ 0 := by
    rintro rfl
    obtain ⟨f, hf⟩ := hi (0 + δ)
    exact hf (by rw [← hr 0 f, zero_mul, zero_mul])
  refine int_of_exp ?_
  rcases i with j | j
  · obtain ⟨f, hf⟩ := hi ((2 : ℂ)⁻¹ • Pi.single j 1)
    have e1 := hr 0 ⟨_, cl_one f.2 j⟩
    have e2 := hr ((2 : ℂ)⁻¹ • Pi.single j 1) f
    have e3 : lo (e + e) ⬝ᵥ ((2 : ℂ)⁻¹ • Pi.single j 1) = e (.inl j) := by
      rw [dotProduct_smul, dotProduct_single_one, lo, Pi.add_apply, ofReal_add, smul_eq_mul]
      ring
    simp only [dotProduct_zero, mul_zero, neg_zero, exp_zero, mul_one, zero_add] at e1
    rw [e3, add_comm, ← e1, Complex.exp_neg] at e2
    exact inv_eq_one.1 (mul_left_cancel₀ hr0 ((mul_right_cancel₀ hf e2).trans (mul_one _).symm))
  · obtain ⟨f, hf⟩ := hi ((2 : ℂ)⁻¹ • τ.1 j)
    have e1 := hr 0 ⟨_, cl_tau f.2 j⟩
    have e2 := hr ((2 : ℂ)⁻¹ • τ.1 j) f
    have e3 : lo (e + e) ⬝ᵥ ((2 : ℂ)⁻¹ • τ.1 j) = δ j - e (.inr j) := by
      rw [hδ, pos, add_sub_cancel_right]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [lo, Pi.add_apply, ofReal_add, Pi.smul_apply, smul_eq_mul]
      ring
    simp only [dotProduct_zero, mul_zero, neg_zero, exp_zero, mul_one, zero_add, Pi.zero_apply, one_mul] at e1
    rw [add_comm, ← e2, e3, ← mul_assoc, mul_left_comm, ← Complex.exp_add] at e1
    rw [mul_left_cancel₀ hr0 ((mul_one _).trans (mul_right_cancel₀ hf e1))]
    congr 1
    ring

end LefschetzLevelFour

theorem stLef : LefschetzLevelFourInjective := by
  intro g τ hτ a b
  obtain ⟨e, rfl⟩ : ∃ e, a = b + e := ⟨a - b, by abel⟩
  simp only [Pi.add_apply, add_sub_cancel_left]
  constructor
  · rintro ⟨-, c, hc⟩
    refine LefschetzLevelFour.points hτ (w := pos τ b) (c := c * exp (4 * π * I * quad τ b) / exp (4 * π * I * quad τ (b + e))) fun k => ?_
    have e1 := congrFun hc k
    rw [P, Pi.smul_apply, P, SiegelFamily.TangentVectorRigidity.pos_add, smul_eq_mul] at e1
    rw [div_mul_eq_mul_div, eq_div_iff (exp_ne_zero _)]
    linear_combination e1
  · intro h
    choose k hk using h
    obtain ⟨c, hc⟩ := Move1.exists_ne (d := 4) (by norm_num) hτ (pos τ (b + e))
    refine ⟨Function.ne_iff.2 ⟨c, mul_ne_zero (exp_ne_zero _) hc⟩, exp (4 * π * I * quad τ (b + e)) *
      exp (-(π * I * (4 : ℕ) * (lo e ⬝ᵥ mat τ *ᵥ lo e)) - 2 * π * I * (4 : ℕ) * (lo e ⬝ᵥ (pos τ b + 0))) /
        exp (4 * π * I * quad τ b), funext fun c => ?_⟩
    rw [P, Pi.smul_apply, P, SiegelFamily.TangentVectorRigidity.pos_add, smul_eq_mul, SiegelFamily.TransportA.pos_eq τ e,
      law (Move1.cl (by norm_num) hτ c) (p := lo e) (q := hi e) (fun i => ⟨k _, by rw [lo, hk, ofReal_intCast]⟩)
        (fun i => ⟨k _, by rw [hi, hk, ofReal_intCast]⟩), ← mul_assoc, ← mul_assoc, div_mul_cancel₀ _ (exp_ne_zero _)]

end AbelianMotives.ClassicalResults₂.HalfTwist₂
