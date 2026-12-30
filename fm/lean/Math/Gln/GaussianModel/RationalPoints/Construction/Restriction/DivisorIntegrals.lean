import Gln.GaussianModel.RationalPoints.Construction.QuadraticForms.PositiveMixture

noncomputable section
namespace GaussianFoundations.Points.Construction.Cut
open Filter Topology MeasureTheory Rules Probe
open scoped RealInnerProductSpace
variable {Z : Flow} {S : Zeros.Spectrum Z} {ψ : Z → ℝ} {E : Type*} [AddCommGroup E] [Module ℝ E] [ShiftRightModule S E] [FiniteDimensional ℝ E] {n : Form E}

theorem integral_affine (s : S.Divisor ψ) (a : ℝ) (t : S.N) (u : ℝ) : (Integrable fun z => ψ z * (a * Z.exp z + 2 * t.eval z + u)) ∧
    ∫ z, ψ z * (a * Z.exp z + 2 * t.eval z + u) = a * comass ψ + 2 * ⟪t, S.classOf ψ⟫ + u * mass ψ := by
  obtain ⟨i, e⟩ : (Integrable fun z => ψ z * t.eval z) ∧ ∫ z, ψ z * t.eval z = ⟪t, S.classOf ψ⟫ := by
    rw [t.inner_eq]; exact (star t).integral_shift s.fin Zeros.Spectrum.N.τ
  have k (z) : ψ z * (a * Z.exp z + 2 * t.eval z + u) = a * (Z.exp z * ψ z) + 2 * (ψ z * t.eval z) + u * ψ z := by ring
  have h := s.test.integrable_exp.const_mul a
  have j := s.test.integrable.const_mul u
  replace i := i.const_mul 2
  simp only [k, integral_add (h.fun_add i) j, integral_add h i, e, integral_const_mul]
  exact ⟨(h.add i).add j, rfl⟩

theorem eventually_form_le {α : Type*} {l : Filter α} {g : α → Form E} (d : n.PosDef) (h : ∀ x, Tendsto (g · x) l (𝓝 0)) {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ i in l, ∀ x, |g i x| ≤ ε * n x := by
  let b := Module.finBasis ℝ E
  choose C le using fun i => d.exists_sq_le (b.coord i)
  have T := tendsto_finsetSum .univ fun j _ => tendsto_finsetSum .univ fun k _ =>
    ((((h (b j + b k)).sub (h (b j))).sub (h (b k))).div_const 2).abs.mul_const (C j + C k : ℝ)
  simp only [← Form.bil_eq] at T
  filter_upwards [T.eventually_le_const (u := ε) (by simpa)] with i small x
  have := d.nonneg x
  conv_lhs => rw [← b.sum_repr x, Form.apply_sum]
  grw [← small, Finset.abs_sum_le_sum_abs, Finset.sum_mul]; gcongr with j
  grw [Finset.abs_sum_le_sum_abs, Finset.sum_mul]; gcongr with k
  have : |b.coord j x| * |b.coord k x| ≤ (C j + C k) * n x := by
    nlinarith [le j x, le k x, sq_abs (b.coord j x), sq_abs (b.coord k x), sq_nonneg (|b.coord j x| - |b.coord k x|), sq_nonneg (b.coord j x), sq_nonneg (b.coord k x)]
  grw [mul_assoc, ← this]; simp; linarith

theorem exists_form_le (d : n.PosDef) (g : Form E) : ∃ C, ∀ x, |g x| ≤ C * n x := by
  obtain ⟨t, h, p⟩ := ((eventually_form_le (g := fun t : ℝ => t⁻¹ • g) d (fun x => by simpa using tendsto_inv_atTop_zero.mul_const (g x)) one_pos).and
    (eventually_gt_atTop 0)).exists
  exact ⟨t, by simpa [abs_of_pos p, inv_mul_le_iff₀ p] using h⟩

theorem integrable_spread (g : Form E) (s : S.Divisor ψ) (x : E) : Integrable fun z => ψ z * g (shift z x - x) := by
  simpa only [sub_eq_add_neg] using (g.integral x (-x) s.fin).1

theorem exists_near [S.Growth] (d : n.PosDef) {ε : ℝ} (p : 0 < ε) :
    ∃ ψ, S.Divisor ψ ∧ mass ψ = 1 ∧ comass ψ = 1 ∧ ∀ x, ∫ z, ψ z * n (shift z x - x) ≤ ε * n x := by
  let b := Module.finBasis ℝ E
  choose C le using fun i => d.exists_sq_le (b.coord i)
  let f (z : Z) := Module.finrank ℝ E * ∑ i, C i * n (shift z (b i) - b i)
  let K := Module.finrank ℝ E * ∑ i, C i * (2 * n (b i))
  have k : 0 ≤ K := mul_nonneg (by simp) (Finset.sum_nonneg fun i _ => by have := d.nonneg (b i); positivity)
  have top (z x) : n (shift z x - x) ≤ f z * n x := by
    have e : shift z x - x = ∑ i, b.coord i x • (shift z (b i) - b i) := by
      simp only [smul_sub, Finset.sum_sub_distrib, ← map_smul, ← map_sum, b.coord_apply, b.sum_repr]
    have h (u v : E) : n.bil u v ≤ (n u + n v) / 2 := by linarith [n.apply_sub u v, d.nonneg (u - v)]
    grw [e, n.apply_sum, Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h _ _]
    simp only [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum, add_self_div_two, f, mul_assoc _ _ (n x),
      Finset.sum_mul, n.apply_smul]
    gcongr _ * ∑ i, ?_ with i; linarith [mul_le_mul_of_nonneg_right (le i x) (d.nonneg (shift z (b i) - b i))]
  have far (z) : f z ≤ K * (1 + Z.exp z) := by
    simp only [f, K, mul_assoc _ _ (1 + Z.exp z), Finset.sum_mul]; gcongr _ * ∑ i, _ * ?_ with i
    linarith [n.parallelogram (shift z (b i)) (b i), d.nonneg (shift z (b i) + b i), n.apply_shift (b i) z]
  have cont : Continuous f := by
    refine continuous_const.mul (continuous_finsetSum _ fun i _ => ?_)
    have := (n.kappa (b i) (b i)).continuous_eval
    simp only [n.apply_sub, n.apply_shift, ← n.eval_kappa]; fun_prop
  obtain ⟨η, q, small⟩ := exists_pos_mul_lt p (1 + K)
  obtain ⟨ψ, s, -, μ, ν, out⟩ := S.exists_divisor_near ((cont.tendsto 1).eventually_le_const (u := η) (by simpa [f])) q
  refine ⟨ψ, s, μ, ν, fun x => ?_⟩
  have m := (isClosed_le cont (continuous_const (y := η))).measurableSet.compl
  have i := ((show Integrable fun z => ψ z * (1 + Z.exp z) by simpa [mul_add, mul_comm] using s.test.integrable.fun_add s.test.integrable_exp).indicator m).const_mul K
  have j := s.test.integrable.mul_const η
  have := d.nonneg x
  refine (integral_mono (integrable_spread n s x) ((j.fun_add i).mul_const (n x)) fun z => ?_).trans ?_
  · have o : 0 ≤ ψ z := s.nonneg z
    dsimp only; grw [top, ← mul_assoc]; gcongr
    by_cases l : f z ≤ η <;> simp [l] <;> nlinarith [far z]
  · grw [integral_mul_const, integral_add j i, integral_mul_const, integral_const_mul, integral_indicator m, out, ← mass, μ, ← add_mul, small.le]

end GaussianFoundations.Points.Construction.Cut
