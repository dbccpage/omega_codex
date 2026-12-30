import Mathlib

set_option autoImplicit false

open Filter Topology Complex

namespace MainClauses.ArithmeticGeometry.Field.LocalFactorTransport

theorem eq_of_half {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) (h : ∀ s : ℂ, 1 < s.re → f s = g s) : f = g := by
  have a : AnalyticOnNhd ℂ f Set.univ := fun z _ => hf.analyticAt z
  have b : AnalyticOnNhd ℂ g Set.univ := fun z _ => hg.analyticAt z
  have c : ∀ᶠ s : ℂ in 𝓝 2, 1 < s.re := (isOpen_lt continuous_const continuous_re).mem_nhds (by simp)
  exact a.eq_of_eventuallyEq b (c.mono h)

end MainClauses.ArithmeticGeometry.Field.LocalFactorTransport
