import Gln.GaussianModel.Foundations.Moduli.Crossings.WindowSums
import Gln.GaussianModel.Foundations.Zeros.RiemannZeta.NoPositiveZero
import Gln.GaussianModel.Foundations.Hecke.Landau

noncomputable section
namespace GaussianFoundations.Moduli.Crossings
open Filter Topology MeasureTheory Complex Set HeckeCharacters₂ ArithmeticFunction
variable {f : ℝ → ℝ} {δ : ℝ} {s : ℂ}

theorem laplace_exp (c : ℝ) {a : ℝ} (l : a < s.re) : IntegrableOn (fun x : ℝ => exp (-s * x) * (c * Real.exp (a * x) : ℝ)) (Ioi 0) ∧
    ∫ x : ℝ in Ioi 0, exp (-s * x) * (c * Real.exp (a * x) : ℝ) = c * (s - a)⁻¹ := by
  have e (x : ℝ) : exp (-s * x) * (c * Real.exp (a * x) : ℝ) = c * exp (-(s - a) * x) := by
    push_cast; rw [mul_left_comm, ← exp_add]; ring_nf
  simp only [e]
  refine ⟨(integrableOn_exp_mul_complex_Ioi (by simpa) _).const_mul _, ?_⟩
  rw [integral_const_mul, integral_exp_mul_complex_Ioi (by simpa), neg_div_neg_eq]; simp

theorem Test.laplace_window (t : Test δ f) (small : δ < Real.log 2) (l : 1 < s.re) :
    IntegrableOn (fun x : ℝ => exp (-s * x) * window Λ f x) (Ioi 0) ∧
      ∫ x : ℝ in Ioi 0, exp (-s * x) * window Λ f x = laplace volume (-·) (f ·) s * LSeries (Λ ·) s := by
  let g (s : ℂ) (n : ℕ) (x : ℝ) := exp (-s * x) * (Λ n * f (Real.log n - x) : ℝ)
  have c := t.smooth.continuous
  have i n : IntegrableOn (g s n) (Ioi 0) := (Continuous.integrable_of_hasCompactSupport (by fun_prop)
    (((t.compact.comp_homeomorph (.subLeft (Real.log n))).mul_left (f := fun _ => Λ n)).comp_left ofReal_zero).mul_left).integrableOn
  have e s n : ∫ x in Ioi 0, g s n x = laplace volume (-·) (f ·) s * LSeries.term (Λ ·) s n := by
    by_cases z : Λ n = 0
    · simp [g, z, LSeries.term]
    have n₀ : n ≠ 0 := by rintro rfl; simp at z
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero, ← integral_sub_left_eq_self _ _ (Real.log n), laplace, ← integral_mul_const]
    · congr 1; ext τ
      simp only [g, sub_sub_cancel, LSeries.term_of_ne_zero n₀, cpow_def_of_ne_zero (Nat.cast_ne_zero.2 n₀)]
      rw [show -s * (Real.log n - τ : ℝ) = -s * (-τ : ℝ) - Complex.log n * s by push_cast; ring, exp_sub, ofReal_mul]; ring
    · intro x m
      have : f (Real.log n - x) = 0 := by_contra fun k => m (mem_Ioi.2 (by linarith [(t.near k).2, Zeros.log_two_le_of_vonMangoldt z]))
      simp [g, this]
  have sum : Summable fun n => ∫ x in Ioi 0, ‖g s n x‖ := summable_ofReal.1 <|
    ((LSeriesSummable_vonMangoldt (s := s.re) l).mul_left (laplace volume (-·) (f ·) s.re)).congr fun n => by
      rw [← e, ← integral_complex_ofReal]
      simp [g, norm_exp, abs_of_nonneg (t.nonneg _), abs_of_nonneg vonMangoldt_nonneg]
  have H x : HasSum (g s · x) (exp (-s * x) * window Λ f x) := (hasSum_ofReal.2 (t.hasSum (w := Λ) (.inl (by simp))).summable.hasSum).mul_left _
  refine ⟨integrable_of_hasSum i sum H, ?_⟩
  simp only [← (H _).tsum_eq, ← integral_tsum_of_summable_integral_norm i sum, e, tsum_mul_left, LSeries]

theorem order_zeta₁ (s) : analyticOrderAt riemannZeta₁ s ≠ ⊤ :=
  AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected (x := 1) (fun s _ => differentiable_riemannZeta₁.analyticAt s) isPreconnected_univ trivial trivial
    (by simp [(differentiable_riemannZeta₁.analyticAt 1).analyticOrderAt_eq_zero.2 (by simp [riemannZeta₁_one])])

theorem residues_vonMangoldt : Residues (LSeries (Λ ·)) fun s => (if s = 1 then 1 else 0) - analyticOrderNatAt riemannZeta₁ s := by
  refine ((Residues.pole 1).sub (.logDeriv differentiable_riemannZeta₁ order_zeta₁)).congr (fun s l => ?_) fun _ _ => rfl
  have n : s ≠ 1 := by rintro rfl; simp at l
  have := right_ne_zero_of_mul (riemannZeta_eq_inv_sub_mul n ▸ riemannZeta_ne_zero_of_one_lt_re l)
  have := sub_ne_zero.2 n
  rw [LSeries_vonMangoldt_eq_deriv_riemannZeta_div l, deriv_riemannZeta_eq_neg_inv_sub_sq_mul_add n, riemannZeta_eq_inv_sub_mul n, logDeriv_apply]
  field_simp; ring

theorem Plenty.ne_zero (h : Plenty Λ) {ρ : ℂ} (right : 1 / 2 < ρ.re) : riemannZeta₁ ρ ≠ 0 := by
  obtain ⟨δ, δ₀, small⟩ := (nhds_basis_Icc_pos (0 : ℝ)).eventually_iff.1 <| (eventually_lt_nhds (Real.log_pos one_lt_two)).and <|
    (show Continuous fun τ : ℝ => (exp (-ρ * (-τ : ℝ))).re by fun_prop).continuousAt.eventually_const_lt (u := 0) (by simp)
  obtain ⟨f, K, t, h⟩ := h δ δ₀
  obtain ⟨a, h⟩ := eventually_atTop.1 h
  have c := t.smooth.continuous
  have one : laplace volume (-·) (f ·) 1 = (∫ τ, Real.exp τ * f τ : ℝ) := by simpa using laplace_ofReal (μ := volume) (X := (-·)) f 1
  have m₀ := t.integral_pos
  generalize ∫ τ, Real.exp τ * f τ = m at *
  let C := max K (m * Real.exp (a / 2))
  let R x := window Λ f x + C * Real.exp (1 / 2 * x) - m * Real.exp (1 * x)
  have R₀ x : 0 ≤ R x := by
    simp only [R, C, one_mul, one_div, inv_mul_eq_div, sub_nonneg]
    obtain l | l := le_total a x
    · grw [← le_max_left, ← h x l, mul_comm]
    · refine le_add_of_nonneg_of_le (tsum_nonneg fun _ => mul_nonneg vonMangoldt_nonneg (t.nonneg _)) ?_
      grw [← le_max_right, ← l, mul_assoc, ← Real.exp_add, add_halves]
  have lap {s : ℂ} (l : 1 < s.re) : IntegrableOn (fun x : ℝ => exp (-s * x) * R x) (Ioi 0) ∧
      ∫ x : ℝ in Ioi 0, exp (-s * x) * R x = laplace volume (-·) (f ·) s * LSeries (Λ ·) s + C * (s - (1 / 2 : ℝ))⁻¹ - m * (s - (1 : ℝ))⁻¹ := by
    obtain ⟨i₁, e₁⟩ := t.laplace_window (small ⟨by linarith, by simp⟩).1 l
    obtain ⟨i₂, e₂⟩ := laplace_exp C (one_half_lt_one.trans l)
    obtain ⟨i₃, e₃⟩ := laplace_exp m l
    simp only [R, ofReal_add, ofReal_sub, mul_add, mul_sub (exp _)]
    exact ⟨(i₁.add i₂).sub i₃, by rw [integral_sub (i₁.fun_add i₂) i₃, integral_add i₁ i₂, e₁, e₂, e₃]⟩
  have entire s : AnalyticAt ℂ (laplace volume (-·) (f ·)) s := Converges.analyticAt (β := s.re - 1) measurable_neg
    (fun _ _ => Continuous.integrable_of_hasCompactSupport (by fun_prop) (t.compact.comp_left ofReal_zero).mul_left) s (by simp)
  have res : Residues (laplace (volume.restrict (Ioi 0)) id (R ·)) fun s => -(laplace volume (-·) (f ·) s * analyticOrderNatAt riemannZeta₁ s) := by
    refine (((residues_vonMangoldt.mul entire).add ((Residues.pole _).const_mul _)).sub ((Residues.pole _).const_mul _)).congr
      (fun _ l => (lap l).2.symm) fun s l => ?_
    rw [ite_eq_right (c := s = (1 / 2 : ℝ)) fun e => l.ne' (congrArg re e), ofReal_one]
    split_ifs with e
    · rw [e, one]; ring
    · ring
  have zero s : analyticOrderNatAt riemannZeta₁ s = 0 ↔ riemannZeta₁ s ≠ 0 := by
    simp [analyticOrderNatAt, order_zeta₁, (differentiable_riemannZeta₁.analyticAt s).analyticOrderAt_eq_zero]
  have k := res.converges measurable_id ((ae_restrict_mem measurableSet_Ioi).mono fun _ => le_of_lt) R₀ (fun _ l => (lap l).1) le_rfl
    fun σ l => by simp [(zero σ).2 (Zeros.Zeta.zeta₁_ne_zero (one_half_pos.trans l))]
  refine (zero ρ).1 (Nat.cast_eq_zero.1 ((mul_eq_zero.1 (neg_eq_zero.1 (res.eq_zero le_rfl (k.analyticAt measurable_id) right))).resolve_left ?_))
  exact ne_zero_of_re_pos (re_integral_pos c t.compact t.nonneg (fun e => t.pos.ne' (congrFun e 0)) (by fun_prop)
    fun τ n => (small (by simpa using t.near n)).2)

theorem Plenty.riemann {P : Set ℕ} (h : Plenty (P.indicator fun n => Real.log n)) (sub : P ⊆ {p | p.Prime}) : _root_.RiemannHypothesis := by
  replace h : Plenty Λ := h.mono (e := 0) ⟨0, by simp⟩ (by simp) fun n => by
    simpa using indicator_apply_le' (fun m => (vonMangoldt_apply_prime (sub m)).ge) (f := fun n : ℕ => Real.log n) fun _ => vonMangoldt_nonneg
  have right (s : ℂ) (n : s ≠ 1) (z : riemannZeta s = 0) : s.re ≤ 1 / 2 :=
    not_lt.1 fun l => by simp [riemannZeta_eq_inv_sub_mul n, h.ne_zero l, sub_eq_zero, n] at z
  refine fun s z trivial n => (right s n z).antisymm ?_
  have s₀ : s ≠ 0 := by rintro rfl; simp [riemannZeta_zero] at z
  rw [riemannZeta_def_of_ne_zero s₀, div_eq_zero_iff, Gammaℝ_eq_zero_iff] at z
  obtain z | ⟨_ | k, rfl⟩ := z
  · have := right (1 - s) (by simpa) (by rw [riemannZeta_def_of_ne_zero (sub_ne_zero.2 n.symm), completedRiemannZeta_one_sub, z, zero_div])
    rw [sub_re, one_re] at this
    linarith
  · simp at s₀
  · exact (trivial ⟨k, by simp⟩).elim

end GaussianFoundations.Moduli.Crossings
