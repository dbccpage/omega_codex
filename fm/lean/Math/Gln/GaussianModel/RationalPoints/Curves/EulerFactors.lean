import Gln.GaussianModel.Foundations.Zeros.AnalyticHypotheses

noncomputable section
namespace GaussianFoundations.Points
open Filter Topology Matrix Statement Zeros
open Complex (I)
variable {n N N' r r' : ℕ} {U U' : ℕ → Matrix (Fin n) (Fin n) ℂ} {F F' : ℂ → ℂ} {s : ℂ}

open scoped ComplexOrder in
theorem euler_ne_zero {U : Matrix (Fin n) (Fin n) ℂ} (u : star U * U = 1) {p : ℕ} (hp : p.Prime) (pos : 0 < s.re) :
    (1 - (p : ℂ) ^ (-s) • U).det ≠ 0 := fun h => by
  have lt : ‖(p : ℂ) ^ (-s)‖ < 1 := by
    rw [Complex.norm_natCast_cpow_of_pos hp.pos]; exact Real.rpow_lt_one_of_one_lt_of_neg (mod_cast hp.one_lt) (by simpa)
  generalize (p : ℂ) ^ (-s) = c at *
  obtain ⟨v, ne, e⟩ := exists_mulVec_eq_zero_iff.2 h
  rw [sub_mulVec, one_mulVec, sub_eq_zero] at e
  have k : star v ⬝ᵥ v = star c * c * (star v ⬝ᵥ v) := by
    conv_lhs => rw [e, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, ← star_eq_conjTranspose, star_smul, smul_mul_smul_comm, u]
    simp [smul_mulVec]
  rw [right_eq_mul₀ (by simpa using ne), Complex.star_def, Complex.conj_mul'] at k
  exact (pow_lt_one₀ (norm_nonneg c) lt two_ne_zero).ne (mod_cast k)

theorem exists_tail (h : IsLFunction U N r F) (u : ∀ p, star (U p) * U p = 1) {M : ℕ} (l : N ≤ M) (r' : ℕ) : ∃ G : ℂ → ℂ,
    AnalyticOnNhd ℂ G {s | 0 < s.re} ∧ (∀ s : ℂ, 0 < s.re → s ≠ 1 → analyticOrderAt G s = analyticOrderAt F s) ∧
      ∀ s : ℂ, 1 < s.re → G s = (∏' p : ℕ, if p.Prime ∧ M ≤ p then (1 - (p : ℂ) ^ (-s) • U p).det⁻¹ else 1) * (s - 1) ^ (r + r') := by
  let P := {p ∈ Finset.Ico N M | p.Prime}
  let D (s : ℂ) := (∏ p ∈ P, (1 - (p : ℂ) ^ (-s) • U p).det) * (s - 1) ^ r'
  have d : Differentiable ℂ D := .fun_mul (.fun_finsetProd fun p m => by
    have : Differentiable ℂ fun s : ℂ => (p : ℂ) ^ (-s) := differentiable_neg.const_cpow (.inl (mod_cast (Finset.mem_filter.1 m).2.ne_zero))
    simp only [det_apply', Matrix.sub_apply, Matrix.smul_apply]; fun_prop) (by fun_prop)
  have a := h.holomorphic.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re)
  refine ⟨F * D, fun s p => (a s p).mul (d.analyticAt s), fun s p ne => ?_, fun s p => ?_⟩
  · rw [analyticOrderAt_mul (a s p) (d.analyticAt s), (d.analyticAt s).analyticOrderAt_eq_zero.2, add_zero]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun q m => euler_ne_zero (u q) (Finset.mem_filter.1 m).2 p) (pow_ne_zero _ (sub_ne_zero.2 ne))
  have ne : s - 1 ≠ 0 := sub_ne_zero.2 (by rintro rfl; simp at p)
  have k := ((hasProd_subtype_iff_mulIndicator (s := {p : ℕ | p.Prime ∧ N ≤ p}) (f := fun p : ℕ => (1 - (p : ℂ) ^ (-s) • U p).det⁻¹)).1
    (h.hasProd s p)).mul (hasProd_subtype_iff_mulIndicator.1 (P.hasProd fun p => (1 - (p : ℂ) ^ (-s) • U p).det))
  rw [(k.congr_fun fun q => ?_).tprod_eq]
  · simp only [Pi.mul_apply, D, pow_add]; field_simp
  have := fun hq => euler_ne_zero (p := q) (u q) hq (one_pos.trans p)
  classical
  simp only [Set.mulIndicator_apply, P, Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico, Set.mem_ofPred_eq]
  clear * - this l; grind

theorem order_congr (h : IsLFunction U N r F) (h' : IsLFunction U' N' r' F') (u : ∀ p, star (U p) * U p = 1) (u' : ∀ p, star (U' p) * U' p = 1)
    (e : ∀ᶠ p : ℕ in atTop, p.Prime → ∀ c : ℂ, (1 - c • U p).det = (1 - c • U' p).det) (pos : 0 < s.re) (ne : s ≠ 1) :
    analyticOrderAt F s = analyticOrderAt F' s := by
  obtain ⟨M, e, l, l'⟩ := ((eventually_forall_ge_atTop.2 e).and ((eventually_ge_atTop N).and (eventually_ge_atTop N'))).exists
  obtain ⟨G, a, o, p⟩ := exists_tail h u l r'
  obtain ⟨G', a', o', p'⟩ := exists_tail h' u' l' r
  have near {x : ℝ} {s : ℂ} (h : x < s.re) : ∀ᶠ z in 𝓝 s, x < z.re := (isOpen_lt continuous_const Complex.continuous_re).mem_nhds h
  rw [← o s pos ne, ← o' s pos ne]
  refine analyticOrderAt_congr ((near pos).mono (a.eqOn_of_preconnected_of_eventuallyEq a' (convex_halfSpace_re_gt 0).isPreconnected
    (z₀ := 2) (by simp) ((near (x := 1) (by simp)).mono fun s h => ?_)))
  rw [p s h, p' s h, add_comm]
  exact congrArg (· * _) (tprod_congr fun q => ite_congr rfl (fun h => by rw [e q h.2 h.1]) fun _ => rfl)

theorem order_completedZeta (t : ℝ) : analyticOrderNatAt completedRiemannZeta (1 / 2 + t * I) = zetaOrder t := by
  have z : (1 / 2 + t * I : ℂ) ≠ 0 ∧ (1 / 2 + t * I : ℂ) ≠ 1 := by simp [Complex.ext_iff]
  have a : AnalyticAt ℂ completedRiemannZeta (1 / 2 + t * I) := Complex.analyticAt_iff_eventually_differentiableAt.2
    (((eventually_ne_nhds z.1).and (eventually_ne_nhds z.2)).mono fun _ h => differentiableAt_completedZeta h.1 h.2)
  have g := Complex.differentiable_Gammaℝ_inv.analyticAt (1 / 2 + t * I)
  refine congrArg ENat.toNat (.trans ?_ (analyticOrderAt_congr (f := completedRiemannZeta * fun s => s.Gammaℝ⁻¹)
    ((eventually_ne_nhds z.1).mono fun _ h => (riemannZeta_def_of_ne_zero h).symm)))
  rw [analyticOrderAt_mul a g, g.analyticOrderAt_eq_zero.2 (inv_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos (by simp))), add_zero]

theorem completedZeta_ne_zero (rh : RiemannHypothesis) (h : s.re ≠ 1 / 2) : completedRiemannZeta s ≠ 0 := by
  wlog p : 1 / 2 < s.re with H
  · have : s.re < 1 / 2 := h.lt_of_le (not_lt.1 p)
    exact completedRiemannZeta_one_sub s ▸ H (s := 1 - s) rh (by simp; linarith) (by simp; linarith)
  intro e
  have z : riemannZeta s = 0 := by rw [riemannZeta_def_of_ne_zero (Complex.ne_zero_of_re_pos (by linarith)), e, zero_div]
  refine h (rh s z ?_ (by rintro rfl; exact riemannZeta_one_ne_zero z))
  rintro ⟨n, rfl⟩
  simp at p; linarith [n.cast_nonneg (α := ℝ)]

end GaussianFoundations.Points
