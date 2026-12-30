import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.AppellHumbert.AnalyticStatements

noncomputable section
namespace AbelianMotives.ClassicalResults₂.AppellHumbert₂
open ShtukaTheory.Abelian Complex
open scoped Real

namespace Affine
variable {g : ℕ}

theorem second_diff {f : E g → ℂ} {c : ℂ} {l : E g →L[ℂ] ℂ} {B : E g →L[ℂ] E g →L[ℂ] ℂ}
    (h : ∀ v, f v = c + l v + B v v) (x v : E g) : f (v + x) + f (-v + x) = 2 * f x + 2 * B v v := by
  simp only [h, map_add, map_neg, ContinuousLinearMap.add_apply, ContinuousLinearMap.neg_apply]
  ring

theorem eq_zero_of_exp {γ : ℂ} (h : ∀ t : ℂ, exp (γ * t ^ 2) = 1) : γ = 0 := by
  by_contra hγ
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (π * I / γ) (n := 2) (by norm_num)
  have h1 := h t
  rw [ht, mul_div_cancel₀ _ hγ, exp_pi_mul_I] at h1
  norm_num at h1

end Affine

theorem affine (hl : StLog) (h5 : StGrowth) (h6 : StQuad) : StAffine := by
  intro g Ω e p he hp hd
  have hq : ∀ a, ∃ (c : ℂ) (l : E g →L[ℂ] ℂ) (B : E g →L[ℂ] E g →L[ℂ] ℂ), ∀ v, e a v = exp (c + l v + B v v) := by
    intro a
    obtain ⟨f, hf, hef⟩ := hl g (e a) (he.diff a) (he.ne a)
    obtain ⟨C, hC⟩ := h5 g Ω e p he hp hd a
    obtain ⟨c, l, B, hB⟩ := h6 g f C hf fun n v hv => by
      have h := hC n v hv
      rwa [hef, norm_exp, Real.log_exp] at h
    exact ⟨c, l, B, fun v => by rw [hef, hB]⟩
  choose c l B hB using hq
  have h2 : ∀ a x v, e a (v + x) * e a (-v + x) = e a x ^ 2 * exp (2 * B a v v) := by
    intro a x v
    have h := Affine.second_diff (f := fun v => c a + l a v + B a v v) (fun _ => rfl) x v
    rw [hB, hB, hB, sq, ← exp_add, ← exp_add, ← exp_add]
    congr 1
    linear_combination h
  have h0 : ∀ a v, e a v * e a (-v) = e a 0 ^ 2 * exp (2 * B a v v) := by
    intro a v
    simpa only [add_zero] using h2 a 0 v
  have hadd : ∀ a b v, exp (2 * B (a + b) v v) = exp (2 * B a v v) * exp (2 * B b v v) := by
    intro a b v
    apply mul_left_cancel₀ (pow_ne_zero 2 (he.ne (a + b) 0))
    rw [← h0, he.add, he.add, he.add, zero_add]
    linear_combination (e b v * e b (-v)) * h2 a (lat Ω b) v
      + (e a (lat Ω b) ^ 2 * exp (2 * B a v v)) * h0 b v
  have hzero : ∀ v, exp (2 * B 0 v v) = 1 := by
    intro v
    have h := hadd 0 0 v
    rw [add_zero] at h
    apply mul_left_cancel₀ (exp_ne_zero (2 * B 0 v v))
    rw [← h, mul_one]
  have hdbl : ∀ a v, exp (2 * B (2 • a) (2 • v) (2 • v)) = exp (2 * B a v v) ^ 3 * exp (2 * B (-a) v v) := by
    intro a v
    obtain ⟨c', l', B', hp'⟩ := hp
    have hpe : exp (p (v + lat Ω a) - p v) * exp (p (-v + lat Ω a) - p (-v)) = exp (p (lat Ω a) - p 0) ^ 2 := by
      have h₁ := Affine.second_diff hp' (lat Ω a) v
      have h₂ := Affine.second_diff hp' 0 v
      rw [add_zero, add_zero] at h₂
      rw [sq, ← exp_add, ← exp_add]
      congr 1
      linear_combination h₁ - h₂
    have d0 := hd a 0
    rw [smul_zero, neg_zero, zero_add] at d0
    apply mul_left_cancel₀ (pow_ne_zero 2 (he.ne (2 • a) 0))
    rw [← h0, ← smul_neg, hd, hd, d0, neg_neg]
    calc _ = (exp (p (v + lat Ω a) - p v) * exp (p (-v + lat Ω a) - p (-v))) * (e a v * e a (-v)) ^ 3
              * (e (-a) v * e (-a) (-v)) := by ring
      _ = _ := by rw [hpe, h0, h0]; ring
  have hsix : ∀ a v, exp (12 * B a v v) = 1 := by
    intro a v
    have h := hdbl a v
    have hn := hadd a (-a) v
    rw [add_neg_cancel, hzero] at hn
    have h4 : exp (2 * B a (2 • v) (2 • v)) = exp (2 * B a v v) ^ 4 := by
      rw [← exp_nat_mul, two_smul]
      congr 1
      simp only [map_add, ContinuousLinearMap.add_apply]
      push_cast
      ring
    rw [two_smul ℕ a, hadd, h4] at h
    have h12 : exp (12 * B a v v) = exp (2 * B a v v) ^ 6 := by
      rw [← exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [h12]
    apply mul_left_cancel₀ (pow_ne_zero 2 (exp_ne_zero (2 * B a v v)))
    linear_combination h - exp (2 * B a v v) ^ 2 * hn
  intro a
  refine ⟨exp (c a), l a, fun v => ?_⟩
  have hz : 12 * B a v v = 0 := Affine.eq_zero_of_exp fun t => by
    rw [← hsix a (t • v)]
    congr 1
    simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  have hz' : B a v v = 0 := by linear_combination hz / 12
  rw [hB, hz', add_zero, exp_add]

end AbelianMotives.ClassicalResults₂.AppellHumbert₂
