import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Complex.CauchyIntegral

set_option autoImplicit false

open Complex Filter Topology
open scoped Classical

namespace MainClauses.ArithmeticGeometry.Rest.ZerosAndPoles

variable {f g : ℂ → ℂ}

theorem order_entire (d : Differentiable ℂ f) (ne : f ≠ 0) (s : ℂ) : meromorphicOrderAt f s = (analyticOrderNatAt f s : ℤ) ∧ (analyticOrderNatAt f s = 0 ↔ f s ≠ 0) := by
  have a := d.analyticAt s
  have top : analyticOrderAt f s ≠ ⊤ := fun k => ne (AnalyticOnNhd.eq_of_eventuallyEq (fun z _ => d.analyticAt z) (fun _ _ => analyticAt_const)
    (analyticOrderAt_eq_top.1 k))
  rw [a.meromorphicOrderAt_eq, ← a.analyticOrderAt_eq_zero, analyticOrderNatAt]
  generalize analyticOrderAt f s = y at *
  lift y to ℕ using top
  simp

theorem order_congr (a : Meromorphic f) (b : Meromorphic g) (c : ℝ) (h : ∀ s : ℂ, c < s.re → f s = g s) (s : ℂ) : meromorphicOrderAt f s = meromorphicOrderAt g s := by
  have top : meromorphicOrderAt (f - g) (c + 1 : ℝ) = ⊤ := meromorphicOrderAt_eq_top_iff.2 (eventually_nhdsWithin_of_eventually_nhds
    (((isOpen_lt continuous_const continuous_re).eventually_mem (show ((c + 1 : ℝ) : ℂ) ∈ {s : ℂ | c < s.re} by simp)).mono fun z hz => sub_eq_zero.2 (h z hz)))
  have := MeromorphicOn.meromorphicOrderAt_eq_top_of_isPreconnected (U := Set.univ) (fun z _ => (a z).sub (b z)) isPreconnected_univ (Set.mem_univ _) (Set.mem_univ s) top
  exact meromorphicOrderAt_congr ((meromorphicOrderAt_eq_top_iff.1 this).mono fun z hz => sub_eq_zero.1 hz)

theorem order_linear (z s : ℂ) : meromorphicOrderAt (fun w => w - z) s = ((if s = z then 1 else 0 : ℕ) : ℤ) := by
  split_ifs with h
  · subst h
    simp
  · have a : AnalyticAt ℂ (fun w : ℂ => w - z) s := by fun_prop
    rw [a.meromorphicOrderAt_eq, a.analyticOrderAt_eq_zero.2 (sub_ne_zero.2 h)]
    simp

theorem order_polar (T : Multiset ℂ) (s : ℂ) : AnalyticAt ℂ (fun w => (T.map fun z => (w - z) * (w - 1 - z)).prod) s ∧
    meromorphicOrderAt (fun w => (T.map fun z => (w - z) * (w - 1 - z)).prod) s = ((T.count s + T.count (s - 1) : ℕ) : ℤ) := by
  induction T using Multiset.induction_on with
  | empty => exact ⟨by simpa using analyticAt_const, by simp [meromorphicOrderAt_const]⟩
  | cons z T ih =>
    have a : AnalyticAt ℂ (fun w : ℂ => w - z) s := by fun_prop
    have b : AnalyticAt ℂ (fun w : ℂ => w - (1 + z)) s := by fun_prop
    simp only [Multiset.map_cons, Multiset.prod_cons, sub_sub _ 1 z]
    refine ⟨(a.mul b).mul ih.1, ?_⟩
    rw [fun_meromorphicOrderAt_mul (a.fun_mul b).meromorphicAt ih.1.meromorphicAt, fun_meromorphicOrderAt_mul a.meromorphicAt b.meromorphicAt, ih.2, order_linear, order_linear,
      Multiset.count_cons, Multiset.count_cons, if_congr (sub_eq_iff_eq_add' (a := s) (b := 1) (c := z)) rfl rfl]
    norm_cast
    omega

end MainClauses.ArithmeticGeometry.Rest.ZerosAndPoles
