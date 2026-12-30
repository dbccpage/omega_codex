import Gln.GaussianModel.MaassForms.Automorphic.LSeries.PartialDerivatives
import Gln.GaussianModel.MaassForms.Automorphic.LSeries.MaximumPrinciple

noncomputable section
namespace Maass.Automorphic.Series
open Statement Filter Topology Set Asymptotics CongruenceSubgroup
open UpperHalfPlane hiding I
open scoped MatrixGroups
variable {f : ℍ → ℂ} {μ : ℂ} {y W : ℝ} {N : ℕ}

namespace HasEigenvalue

theorem second (h : HasEigenvalue μ f) (p : 0 < y) (x : ℝ) :
    ∃ a b, Second (fun x => f (pt x y)) x a ∧ Second (fun y => f (pt x y)) y b ∧ a + b = -μ / y ^ 2 * f (pt x y) := by
  have s := h.isSmooth
  refine ⟨_, _, ⟨_, .of_forall fun x => ?_, (s.along _).re p x⟩, ⟨_, (lt_mem_nhds p).mono fun y p => ?_, (s.along _).im p x⟩, h.equation p x⟩
  · simpa only [comp_ofComplex_eq f p] using s.re p x
  · exact (s.im p x).congr_of_eventuallyEq ((lt_mem_nhds p).mono fun y p => (comp_ofComplex_eq f p x).symm)

theorem strip (h : HasEigenvalue μ f) (q : ∀ z, f (W +ᵥ z) = f z) {κ Y : ℝ} (k : 0 < κ) (w : 2 * κ * W = 1)
    (l : ∀ y ≥ Y, 0 < y ∧ ‖μ‖ / y ^ 2 ≤ κ ^ 2) (c : ℝ) : Strip (fun x y => f (pt (c + x) y) - f (pt (c - x) y)) κ W Y where
  pos := k
  width := w
  continuous := by
    have k {u : ℝ → ℝ} (c : Continuous u) : ContinuousOn (fun p : ℝ × ℝ => f (pt (u p.1) p.2)) {p | Y ≤ p.2} :=
      (h.smooth.continuousOn.comp (f := fun p : ℝ × ℝ => u p.1 + p.2 * Complex.I) (by fun_prop) fun p i => by simpa using (l _ i).1).congr
        fun p i => (comp_ofComplex_eq f (l _ i).1 _).symm
    exact (k (continuous_const_add c)).sub (k (continuous_sub_left c))
  left := by simp
  right y := by rw [sub_eq_zero, ← q (pt (c - W) y), ← q (W +ᵥ _), vadd_pt, vadd_pt]; congr 2; ring
  laplace x y i := by
    obtain ⟨a, b, A, B, e⟩ := h.second (l y i).1 (c + x)
    obtain ⟨a', b', A', B', e'⟩ := h.second (l y i).1 (c - x)
    refine ⟨_, _, A.const_add.sub A'.const_sub, B.sub B', ?_⟩
    rw [sub_add_sub_comm, e, e', ← mul_sub]
    exact norm_mul_le_of_le (by simpa using (l y i).2) le_rfl

theorem decay (h : HasEigenvalue μ f) (w : 0 < W) (q : ∀ z, f (W +ᵥ z) = f z) {n : ℕ} (g : f =O[atImInfty] fun z => z.im ^ n)
    (c : ∀ z, ∫ x in (0 : ℝ)..W, f (x +ᵥ z) = 0) : ∃ κ > 0, f =O[atImInfty] fun z => Real.exp (-κ * z.im) := by
  obtain ⟨κ, k, e⟩ : ∃ κ > 0, 2 * κ * W = 1 := ⟨1 / (2 * W), by positivity, by field_simp⟩
  obtain ⟨C, g⟩ := g.bound
  obtain ⟨Z, g⟩ := (atImInfty_mem _).1 g
  obtain ⟨Y, l⟩ := ((eventually_ge_atTop Z).and ((eventually_gt_atTop 0).and ((tendsto_const_nhds (x := ‖μ‖)).div_atTop (tendsto_pow_atTop two_ne_zero)
    |>.eventually_le_const (pow_pos k 2)))).exists_forall_of_atTop
  have b (x y : ℝ) (i : Y ≤ y) : ‖f (pt x y)‖ ≤ C * y ^ n := by
    obtain ⟨a, p, -⟩ := l y i
    simpa [im_pt p, abs_of_pos p, a] using g (pt x y)
  refine ⟨κ, k, .of_bound ((C + C) * Y ^ n / Real.cos 1 / Real.exp (-κ * Y)) ((atImInfty_mem _).2 ⟨Y, fun z i => ?_⟩)⟩
  have d (t : ℝ) (j : t ∈ uIoc 0 W) := (h.strip q k e (fun y i => (l y i).2) (t / 2 + z.re)).decay (C := C + C) (n := n) (x := t / 2)
    (fun x y i => (norm_sub_le_of_le (b _ y i) (b _ y i)).trans (add_mul ..).ge) (by rw [uIoc_of_le w.le] at j; constructor <;> linarith [j.1, j.2]) i
  simp only [add_right_comm _ z.re, add_halves, add_sub_cancel_left, ← vadd_pt, pt_re_im] at d
  have m := intervalIntegral.norm_integral_le_of_norm_le_const d
  have := h.continuous
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) ..) intervalIntegrable_const, c, mul_comm] at m
  simpa [w.ne'] using m

end HasEigenvalue

theorem _root_.Maass.Statement.IsCuspForm.hasEigenvalue (h : IsCuspForm N f) : ∃ μ, HasEigenvalue μ f := h.laplace.imp fun _ k => ⟨h.smooth, k⟩

theorem _root_.Maass.Statement.IsCuspForm.isPeriodic (h : IsCuspForm N f) : IsPeriodic f :=
  ⟨h.hasEigenvalue.choose_spec.continuous, fun z => modular_T_smul z ▸ h.invariant _ (Gamma0_mem.2 Int.cast_zero) z⟩

theorem _root_.Maass.Statement.IsCuspForm.decay (h : IsCuspForm N f) (z : N ≠ 0) (γ : SL(2, ℤ)) :
    ∃ κ > 0, (fun z => f (γ • z)) =O[atImInfty] fun z => Real.exp (-κ * z.im) := by
  refine (h.hasEigenvalue.choose_spec.comp_int γ).decay (W := N) (by positivity) (fun z => ?_) (h.growth γ).choose_spec (h.cuspidal γ)
  have m := (Gamma_normal N).conj_mem _ (ModularGroup_T_pow_mem_Gamma N N dvd_rfl) γ
  have e := h.invariant _ (Gamma0_mem.2 (Gamma_mem.1 m).2.2.1) (γ • z)
  rwa [mul_smul, inv_smul_smul, mul_smul, modular_T_zpow_smul] at e

theorem _root_.Maass.Statement.IsCuspForm.tendsto (h : IsCuspForm N f) (z : N ≠ 0) (γ : SL(2, ℤ)) (n : ℕ) :
    Tendsto (fun z : ℍ => z.im ^ n * ‖f (γ • z)‖) atImInfty (𝓝 0) := by
  obtain ⟨κ, k, o⟩ := h.decay z γ
  exact ((isBigO_refl ..).mul o.norm_left).trans_tendsto
    (by simpa [Function.comp_def, atImInfty] using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero n κ k).comp (tendsto_comap : Tendsto im atImInfty _))

theorem _root_.Maass.Statement.IsCuspForm.bounded (h : IsCuspForm N f) (z : N ≠ 0) : ∃ C, ∀ z, ‖f z‖ ≤ C := by
  have := NeZero.mk z
  simpa using ModularGroup.exists_bound_of_subgroup_invariant_of_isBigO h.isPeriodic.continuous le_rfl
    (fun γ => by simpa using (h.tendsto z γ 0).isBigO_one ℝ) h.invariant

theorem _root_.Maass.Statement.IsCuspForm.rapid (h : IsCuspForm N f) (z : N ≠ 0) (γ : SL(2, ℤ)) (n : ℕ) :
    ∃ C ≥ 0, ∀ z : ℍ, ‖f (γ • z)‖ ≤ C / z.im ^ n := by
  obtain ⟨C, b⟩ := h.bounded z
  obtain ⟨Y, k⟩ := (atImInfty_mem _).1 ((h.tendsto z γ n).eventually_le_const one_pos)
  refine ⟨max 1 (Y ^ n * C), by positivity, fun z => (le_div_iff₀' (by positivity)).2 (le_max_iff.2 ((le_total Y z.im).imp (k z) fun l => ?_))⟩
  have := z.im_pos.trans_le l
  gcongr; exact b _

end Maass.Automorphic.Series
