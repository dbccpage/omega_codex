import Gln.GaussianModel.SteinbergForms.Automorphic.StandardLFunction.TestFunctions
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

noncomputable section
namespace SteinbergForms.Analysis.Standard
open NumberField GaussianFoundations.Ideles Filter Topology
open MeasureTheory hiding integral
open scoped Classical

variable [Datum] {f : Frame} {α : Place F → Fin n → ℂ} {φ : AlgebraAdelesˣ → ℂ} {Φ : AlgebraAdeles → ℂ}

theorem IsRapid.integrable_add (r : IsRapid Φ) : Integrable Φ := by
  obtain ⟨c, -, e⟩ := exists_volume_eq
  rw [e]
  exact ((Alg.coords (B := D) (R := Adele F)).symm.toHomeomorph.measurableEmbedding.integrable_map_iff.2 (Automorphic.Tate.Rapid.integrable r)).smul_measure_nnreal

theorem IsForm.exists_zeta (h : IsForm f α φ) (b : IsBruhat Φ) (z : Φ 0 = 0) (x) : ∃ Z J : ℂ → ℂ, Differentiable ℂ Z ∧ Differentiable ℂ J ∧
    (∀ s : ℂ, s.re ≤ 1 → J s ≠ 0) ∧ ∀ s : ℂ, n + 1 < s.re → Z s = J s * ∫ g, term Φ (fun g => φ (x * g)) s g := by
  obtain ⟨c, k⟩ : ∃ c : Circle, ∀ g, φ (ray 1 * g) = c * φ g := h.central _
  have d := b.mul (ray 1)⁻¹ 1
  have B : IsBalanced fun y => Φ y + -((size (ray 1)⁻¹ : ℂ) ^ n) * Φ ((ray 1)⁻¹.1 * y * (1 : AlgebraAdelesˣ)) := by
    refine ⟨Automorphic.Tate.Bruhat.add b (.const_mul d _), by simp [z], ?_⟩
    simp only [transform, mul_zero, map_zero, AddChar.map_zero_eq_one, Circle.coe_one, mul_one]
    rw [integral_add b.rapid.integrable_add (d.rapid.integrable_add.const_mul _), integral_const_mul, integral_mul]
    simp
  refine ⟨_, fun s => 1 - c * Complex.exp (s + m / 2 - n), differentiable_zeta h.1 B x, by fun_prop, fun s l e => ?_, fun s l => ?_⟩
  · have p : (2 : ℝ) ≤ m := mod_cast two_le_m
    have := congrArg Norm.norm (sub_eq_zero.1 e).symm
    simp [Complex.norm_exp] at this; linarith
  have i := ((h.direct b x).integrable l).comp_mul_left (ray 1)⁻¹
  rw [zeta_eq h.1 B x l, one_sub_mul]
  nth_rw 3 [← integral_mul_left_eq_self _ (ray 1)⁻¹]
  rw [← integral_const_mul, ← integral_sub ((h.direct b x).integrable l) (i.const_mul _)]
  refine congrArg _ (funext ((mul_left_surjective (ray 1)).forall.2 fun g => ?_))
  have : (size (ray 1 * g) : ℂ) ^ (s + m / 2) = Complex.exp (s + m / 2) * (size g : ℂ) ^ (s + m / 2) := by
    rw [map_mul, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (size_pos _).le (size_pos _).le, Complex.cpow_def_of_ne_zero (by simp),
      ← Complex.ofReal_log (size_pos _).le]
    simp
  simp only [term, inv_mul_cancel_left, this, ← mul_assoc x, ← ray_comm 1 x, mul_assoc (ray 1), k]
  simp only [Units.val_mul, Units.inv_mul_cancel_left, Units.val_one, mul_one, map_inv size, size_ray, Complex.exp_sub, Complex.ofReal_inv, Complex.ofReal_exp,
    Complex.ofReal_one, inv_pow, ← Complex.exp_nat_mul]
  ring

theorem IsForm.exists_ratio (h : IsForm f α φ) {x} (ne : φ x ≠ 0) {z : ℂ} (l : z.re ≤ 1) :
    ∃ Z J : ℂ → ℂ, Differentiable ℂ Z ∧ Differentiable ℂ J ∧ J z ≠ 0 ∧ ∀ s : ℂ, n + 1 < s.re → Z s = euler f.S α s * J s := by
  obtain ⟨δ, p, k⟩ := h.exists_ne ne z
  obtain ⟨ε, q, big⟩ := exists_narrow (f := f) ((continuous_size.tendsto 1).eventually_const_le (u := 1 / 2) (by norm_num)) fun v o g k c => by simp [size_gl _ c]
  obtain ⟨N, pos, small⟩ := exists_nat_small f.S fun _ => lt_min p q
  have o : 0 < ‖comp arch (0 - 1)‖ := norm_pos_iff.2 fun e => one_ne_zero <| (basisD D).ext_elem fun i => mixedEmbedding_injective F <| by
    have := congrFun e i
    rwa [zero_sub, map_neg, Pi.neg_apply, Pi.zero_apply, neg_eq_zero, comp_apply, ← map_one (Alg.of (B := D) _), Alg.coords_apply, Alg.repr_of, arch_algebraMap,
      ← show mixedEmbedding F ((basisD D).repr 0 i) = 0 by simp] at this
  let γ : ContDiffBump (0 : Inf) := ⟨_, _, half_pos (lt_min q o), half_lt_self (lt_min q o)⟩
  have near {γ' x} (e : ∀ u, γ u = 0 → γ' u = 0) (t : test f N 0 γ' x ≠ 0) : ‖comp arch (x - 1)‖ < min ε ‖comp arch (0 - 1)‖ :=
    not_le.1 fun l => t (by simp only [test, base, e _ (γ.zero_of_le_dist (by rwa [dist_zero_right])), Complex.ofReal_zero, ite_self, zero_mul])
  have good {γ' : Inf → ℝ} (c : ContDiff ℝ (⊤ : ℕ∞) γ') (e : ∀ u, γ u = 0 → γ' u = 0) : IsBruhat (test f N 0 γ') ∧
      IntegrableOn (term (test f N 0 γ') (fun g => φ (x * g)) z) (core f) ∧ Differentiable ℂ fun s => ∫ g in core f, term (test f N 0 γ') (fun g => φ (x * g)) s g := by
    have b : IsBruhat (test f N 0 γ') := isBruhat_test pos
      ⟨((γ.hasCompactSupport.mono fun u => mt (e u)).comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp c), fun _ => rfl⟩
    have o := (isOpen_core f).measurableSet
    have u := o.inter (continuous_size.measurable (measurableSet_Ici (a := 1 / 2)))
    have zero (s) : ∀ g ∈ (core f : Set AlgebraAdelesˣ) \ (core f ∩ size ⁻¹' .Ici (1 / 2)), term (test f N 0 γ') (fun g => φ (x * g)) s g = 0 := fun g i =>
      mul_eq_zero_of_left (not_not.1 fun t => i.2 ⟨i.1, big g i.1 (lt_min_iff.1 (near e t)).1.le fun v s =>
        (pi_norm_le_iff_of_nonneg q.le).2 fun i => ((mem_of_test t).2 v s i).trans (lt_min_iff.1 (small v s)).2.le⟩) _
    simp only [fun s => setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (μ := volume) o Set.inter_subset_left (zero s)]
    exact ⟨b, ((h.direct b x).tail u one_half_pos (fun _ => And.right) z).of_forall_sdiff_eq_zero o (zero z), (h.direct b x).entire u one_half_pos fun _ => And.right⟩
  obtain ⟨b, i, -⟩ := good γ.contDiff fun _ => id
  obtain ⟨t, -, k⟩ := k N 0 γ _ 1 (fun v s => (lt_min_iff.1 (small v s)).1.le) (fun _ => γ.nonneg) (γ.one_of_mem_closedBall (Metric.mem_closedBall_self γ.rIn_pos.le))
    one_ne_zero (h.direct b x) i fun g _ _ => by simp [show withArch 0 (0 : Adele F) = 0 from Adele.ext (by simp) (by simp)]
  have e (u) : γ u = 0 → gauss t u * γ u = 0 := mul_eq_zero_of_right _
  obtain ⟨b, -, d⟩ := good (contDiff_gauss.mul γ.contDiff) e
  obtain ⟨Z, J, a, j, ne, e⟩ := h.exists_zeta b (not_not.1 fun t => (near e t).not_ge (min_le_right ..)) x
  exact ⟨Z, _, a, j.fun_mul d, mul_ne_zero (ne z l) k, fun s l => by rw [e s l, h.euler_direct l x b (isUsual_test (by simp)), mul_left_comm]⟩

omit [Datum] in
theorem eventually_large {P : ℂ → Prop} {σ : ℝ} (h : ∀ s : ℂ, σ < s.re → P s) : ∀ᶠ s in 𝓝 (σ + 1 : ℂ), P s :=
  eventually_of_mem ((GaussianFoundations.HeckeCharacters₂.isOpen_re σ).mem_nhds (by simp)) h

omit [Datum] in
theorem eq_of_large {a b : ℂ → ℂ} (p : Differentiable ℂ a) (q : Differentiable ℂ b) {σ : ℝ} (h : ∀ s : ℂ, σ < s.re → a s = b s) (s) : a s = b s :=
  congrFun (AnalyticOnNhd.eq_of_eventuallyEq (fun z _ => p.analyticAt z) (fun z _ => q.analyticAt z) (eventually_large h)) s

theorem IsForm.entire (h : IsForm f α φ) {x} (ne : φ x ≠ 0) : ∃ L : ℂ → ℂ, Differentiable ℂ L ∧ ∀ s : ℂ, 1 < s.re → L s = euler f.S α s := by
  choose! Z J a b ne e using fun z => h.exists_ratio (z := z) ne
  have o := GaussianFoundations.HeckeCharacters₂.isOpen_re 1
  refine ⟨fun s => if 1 < s.re then euler f.S α s else Z s s / J s s, fun z => ?_, fun _ l => ite_eq_left l⟩
  obtain l | l := lt_or_ge 1 z.re
  · exact (differentiableAt_euler h.norm l).congr_of_eventuallyEq (eventually_of_mem (o.mem_nhds l) fun _ l => ite_eq_left l)
  refine ((a z l z).fun_div (b z l z) (ne z l)).congr_of_eventuallyEq (((b z l z).continuousAt.eventually_ne (ne z l)).mono fun s j => ?_)
  dsimp only; split_ifs with k
  · exact (eq_div_iff j).2 <| .symm <| ((a z l).differentiableOn.analyticOnNhd o).eqOn_of_preconnected_of_eventuallyEq
      (DifferentiableOn.analyticOnNhd (fun s k => ((differentiableAt_euler h.norm k).fun_mul (b z l s)).differentiableWithinAt) o)
      (convex_halfSpace_re_gt 1).isPreconnected (by simp; positivity) (eventually_large (e z l)) k
  rw [not_lt] at k
  exact (div_eq_div_iff (ne s k) j).2 (eq_of_large ((a s k).fun_mul (b z l)) ((a z l).fun_mul (b s k)) (σ := n + 1) (fun u p => by rw [e s k u p, e z l u p]; ring) s)

end SteinbergForms.Analysis.Standard
