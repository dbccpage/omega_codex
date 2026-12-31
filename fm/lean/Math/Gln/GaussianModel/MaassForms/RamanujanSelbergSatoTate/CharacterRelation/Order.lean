import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace Maass.Further.Relation
open Filter Topology Complex

variable {ι : Type*} {T : Finset ι} {f g : ℂ → ℂ} {s : ℂ} {m n : ℤ}

structure HasOrder (f : ℂ → ℂ) (s : ℂ) (n : ℤ) : Prop where
  meromorphic : MeromorphicAt f s
  eq : meromorphicOrderAt f s = n

namespace HasOrder

theorem zero (h : AnalyticAt ℂ f s) (z : f s ≠ 0) : HasOrder f s 0 :=
  ⟨h.meromorphicAt, by rw [h.meromorphicOrderAt_eq, h.analyticOrderAt_eq_zero.2 z]; rfl⟩

theorem one (h : AnalyticAt ℂ f s) (z : f s = 0) (d : deriv f s ≠ 0) : HasOrder f s 1 :=
  ⟨h.meromorphicAt, by rw [h.meromorphicOrderAt_eq, h.analyticOrderAt_eq_one_of_zero_deriv_ne_zero z d]; rfl⟩

theorem mul (h : HasOrder f s m) (k : HasOrder g s n) : HasOrder (fun z => f z * g z) s (m + n) :=
  ⟨h.1.mul k.1, (meromorphicOrderAt_mul h.1 k.1).trans (by rw [h.eq, k.eq]; rfl)⟩

theorem inv (h : HasOrder f s m) : HasOrder (fun z => (f z)⁻¹) s (-m) :=
  ⟨h.1.inv, (meromorphicOrderAt_inv (f := f)).trans (by rw [h.eq]; rfl)⟩

theorem prod {F : ι → ℂ → ℂ} {n : ι → ℤ} (h : ∀ i ∈ T, HasOrder (F i) s (n i)) :
    HasOrder (fun z => ∏ i ∈ T, F i z) s (∑ i ∈ T, n i) := by
  refine ⟨.fun_prod fun i m => (h i m).1, ?_⟩
  rw [meromorphicOrderAt_fun_prod fun i m => (h i m).1, WithTop.coe_sum]
  exact Finset.sum_congr rfl fun i m => (h i m).eq

theorem order_div (k : HasOrder g s n) (h : MeromorphicAt f s) :
    meromorphicOrderAt (fun z => f z / g z) s + n = meromorphicOrderAt f s := by
  have : meromorphicOrderAt (fun z => f z * (g z)⁻¹) s = _ := meromorphicOrderAt_mul h k.inv.1
  simp only [div_eq_mul_inv]
  rw [this, k.inv.eq, add_assoc, ← WithTop.coe_add, neg_add_cancel, WithTop.coe_zero, add_zero]

theorem residue (h : HasOrder f s n) : Tendsto (fun z => (z - s) * logDeriv f z) (𝓝[≠] s) (𝓝 n) := by
  obtain ⟨g, a, z, e⟩ := (meromorphicOrderAt_eq_int_iff h.1).1 h.eq
  have c : ContinuousAt (fun w => n + (w - s) * logDeriv g w) s :=
    continuousAt_const.add (.mul (by fun_prop) (a.deriv.continuousAt.div a.continuousAt z))
  have t := c.tendsto.mono_left (nhdsWithin_le_nhds (s := {s}ᶜ))
  simp only [sub_self, zero_mul, add_zero] at t
  refine t.congr' ?_
  filter_upwards [logDeriv_congr_nhdsNE e, self_mem_nhdsWithin, nhdsWithin_le_nhds a.eventually_analyticAt,
    nhdsWithin_le_nhds (a.continuousAt.eventually_ne z)] with w e (ne : w ≠ s) (b : AnalyticAt ℂ g w) (y : g w ≠ 0)
  have ne := sub_ne_zero.2 ne
  have d : DifferentiableAt ℂ (fun z => z - s) w := by fun_prop
  simp only [smul_eq_mul] at e
  rw [e, logDeriv_fun_mul (f := fun z => (z - s) ^ n) w (zpow_ne_zero _ ne) y (d.zpow (.inl ne)) b.differentiableAt,
    logDeriv_fun_zpow d, logDeriv_apply (fun z => z - s), deriv_sub_const, deriv_id'']
  field_simp

end HasOrder

theorem order_eq_top (h : Meromorphic f) {x : ℂ} (e : meromorphicOrderAt f x = ⊤) (s : ℂ) : meromorphicOrderAt f s = ⊤ :=
  MeromorphicOn.meromorphicOrderAt_eq_top_of_isPreconnected (U := .univ) (fun z _ => h z) isPreconnected_univ trivial trivial e

theorem sum_orders {F G : ι → ℂ → ℂ} {c : ι → ℂ} {x : ℂ} (h : ∀ i ∈ T, Meromorphic (F i)) (a : ∀ i ∈ T, AnalyticAt ℂ (G i) x)
    (e : ∀ i ∈ T, F i =ᶠ[𝓝 x] fun z => exp (G i z)) (r : (fun z => ∑ i ∈ T, c i * G i z) =ᶠ[𝓝 x] 0) (s : ℂ) :
    ∃ n : ι → ℤ, (∀ i ∈ T, HasOrder (F i) s (n i)) ∧ ∑ i ∈ T, c i * n i = 0 := by
  have o (i) (m : i ∈ T) : ∃ n, HasOrder (F i) s n := by
    obtain ⟨n, k⟩ := WithTop.ne_top_iff_exists.1 fun t : meromorphicOrderAt (F i) s = ⊤ => by
      obtain ⟨z, u, v⟩ := ((meromorphicOrderAt_eq_top_iff.1 (order_eq_top (h i m) t x)).and (nhdsWithin_le_nhds (e i m))).exists
      exact exp_ne_zero _ (v.symm.trans u)
    exact ⟨n, h i m s, k.symm⟩
  choose! n o using o
  have M : Meromorphic fun z => ∑ i ∈ T, c i * logDeriv (F i) z := fun z =>
    .fun_sum fun i m => (MeromorphicAt.const _ _).mul (h i m z).logDeriv
  have Z : ∀ᶠ z in 𝓝 x, ∑ i ∈ T, c i * logDeriv (F i) z = 0 := by
    filter_upwards [T.eventually_all.2 fun i m => logDeriv_congr_nhds (e i m),
      T.eventually_all.2 fun i m => (a i m).eventually_analyticAt, r.deriv] with z e a r
    rw [(HasDerivAt.fun_sum fun i m => (a i m).differentiableAt.hasDerivAt.const_mul (c i)).deriv] at r
    refine (Finset.sum_congr rfl fun i m => ?_).trans (r.trans (by simp))
    rw [e i m, logDeriv_apply, deriv_cexp (a i m).differentiableAt, mul_div_cancel_left₀ _ (exp_ne_zero _)]
  have Z := order_eq_top M (meromorphicOrderAt_eq_top_iff.2 (nhdsWithin_le_nhds Z)) s
  refine ⟨n, o, tendsto_nhds_unique (tendsto_finsetSum T fun i m => (o i m).residue.const_mul (c i)) (tendsto_const_nhds.congr' ?_)⟩
  filter_upwards [meromorphicOrderAt_eq_top_iff.1 Z] with z e
  simp only [mul_left_comm _ (z - s), ← Finset.mul_sum, e, mul_zero]

end Maass.Further.Relation
