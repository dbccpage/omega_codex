import Gln.GaussianModel.FormsAsCovers.SheafTests.DivisorPolynomialAction
import Mathlib.Algebra.MvPolynomial.Division

namespace FormsAsCovers.Tests
open MvPolynomial

theorem log_add_cones {A : Type*} [CommRing A] [Algebra ℝ A] {N n : ℕ} (hn : N = n + 1) {x y : A} {f g h : A →+ ℝ}
    (s : ∀ c, h c = f (c * (1 - y)) + g c) (s' : ∀ c, h c = g (c * (1 - x)) + f c)
    (hf : ∀ c, f (c * x ^ n) = 0) (hg : ∀ c, g (c * y ^ n) = 0) (hh : ∀ c, h (c * (x + y - x * y) ^ n) = 0) :
    h ((exists_logPoly N).choose.aeval (x + y - x * y)) = f ((exists_logPoly N).choose.aeval x) + g ((exists_logPoly N).choose.aeval y) := by
  have spec := (exists_logPoly N).choose_spec
  generalize (exists_logPoly N).choose = L at *
  let u : MvPolynomial Bool ℝ := X true
  let v : MvPolynomial Bool ℝ := X false
  let I := Ideal.span {u ^ N, v ^ N, (u + v - u * v) ^ N}
  have key (B : Type) [CommRing B] [Algebra ℝ B] [Algebra ℚ B] (a b : B) (ha : a ^ N = 0) (hb : b ^ N = 0) (hc : (a + b - a * b) ^ N = 0) :
      (a + b - a * b) * L.aeval (a + b - a * b) - a * L.aeval a - b * L.aeval b = 0 := by
    have := Grand.GradedComplexes.nilLog_mul (u := 1 - a) (v := 1 - b) (by simpa using ⟨N, ha⟩) (by simpa using ⟨N, hb⟩)
    rw [show (1 - a) * (1 - b) = 1 - (a + b - a * b) by ring, spec _ _ ha, spec _ _ hb, spec _ _ hc] at this
    linear_combination -this
  have m : (u + v - u * v) * L.aeval (u + v - u * v) - u * L.aeval u - v * L.aeval v ∈ I := by
    obtain ⟨q, hq⟩ : ∃ q : _ →ₐ[ℝ] _ ⧸ I, ∀ a, q a = 0 ↔ a ∈ I := ⟨Ideal.Quotient.mkₐ ℝ I, fun _ => Ideal.Quotient.eq_zero_iff_mem⟩
    have z (a) (h : a ^ N ∈ ({u ^ N, v ^ N, (u + v - u * v) ^ N} : Set _)) : q a ^ N = 0 := by rw [← map_pow, hq]; exact Ideal.subset_span h
    simp only [← hq, map_sub, map_mul, map_add, ← Polynomial.aeval_algHom_apply]
    exact key _ _ _ (z _ (by simp)) (z _ (by simp)) (by simpa only [map_sub, map_mul, map_add] using z (u + v - u * v) (by simp))
  obtain ⟨α, β, γ, e⟩ := Submodule.mem_span_triple.1 m
  subst hn
  have r : v * (L.aeval (u + v - u * v) - L.aeval v - β * v ^ n - γ * (u + v - u * v) ^ n) =
      u * (L.aeval u + α * u ^ n - (L.aeval (u + v - u * v) - γ * (u + v - u * v) ^ n) * (1 - v)) := by
    simp only [smul_eq_mul] at e
    linear_combination -e
  obtain ⟨c, hc⟩ : u ∣ _ := (X_dvd_mul_iff.1 ⟨_, r⟩).resolve_left (by simp [v])
  rw [hc, mul_left_comm] at r
  obtain ⟨φ, hu, hv⟩ : ∃ φ : _ →ₐ[ℝ] A, φ u = x ∧ φ v = y := ⟨aeval (cond · x y), by simp [u, v]⟩
  have e₁ := congr(f (φ $(mul_left_cancel₀ (X_ne_zero _) r)))
  have e₂ := congr(g (φ $hc))
  have e₃ := s (L.aeval (x + y - x * y) - φ γ * (x + y - x * y) ^ n)
  have e₄ := (s (φ c)).symm.trans (s' _)
  simp only [map_sub, map_mul, map_add, map_pow, map_one, ← Polynomial.aeval_algHom_apply, hu, hv, hf, hg, hh] at e₁ e₂ e₃
  simp only [mul_sub, mul_one, map_sub] at e₄
  rw [mul_comm (φ c), mul_comm (φ c)] at e₄
  linarith

end FormsAsCovers.Tests
