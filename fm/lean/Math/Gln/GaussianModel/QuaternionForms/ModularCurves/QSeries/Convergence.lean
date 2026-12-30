import Gln.GaussianModel.QuaternionForms.ModularCurves.QSeries.Expansion
import Gln.GaussianModel.QuaternionForms.ModularCurves.QSeries.DividedDerivatives

noncomputable section
namespace QuaternionForms.Modular
open HahnSeries Finset Filter Topology Metric Real
open UpperHalfPlane hiding I
open Complex (I)
open scoped Manifold

theorem exists_combination_dvd {f : ℕ → ℂ → ℂ} {g : ℂ → ℂ} (hf : ∀ n, AnalyticOnNhd ℂ (f n) (ball 0 1)) (hg : AnalyticOnNhd ℂ g (ball 0 1))
    (ng : ¬ Set.EqOn g 0 (ball 0 1)) {R : ℝ} (hR : R < 1) : ∃ (s : Finset ℕ) (c : ℕ → ℂ) (a : ℂ → ℂ), (∃ n ∈ s, c n ≠ 0) ∧
      ∀ z ∈ closedBall 0 R, AnalyticAt ℂ a z ∧ ∑ n ∈ s, c n * f n z = a z * g z := by
  have sub := closedBall_subset_ball (x := (0 : ℂ)) hR
  have nz (z) (m : z ∈ ball 0 1) : ∀ᶠ w in 𝓝[≠] z, g w ≠ 0 := not_frequently.1 fun h =>
    ng (hg.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_ball m h)
  have : Finite {z ∈ closedBall 0 R | g z = 0} := Set.Finite.to_subtype <| by_contra fun i =>
    let ⟨z, m, a⟩ := Set.Infinite.exists_accPt_of_subset_isCompact i (isCompact_closedBall 0 R) fun _ h => h.1
    accPt_iff_frequently_nhdsNE.1 a ((nz z (sub m)).mono fun _ n h => n h.2)
  obtain ⟨s, c, e, n⟩ := not_linearIndependent_iff.1 (Module.Finite.not_linearIndependent_of_infinite (R := ℂ)
    fun n (z : {z ∈ closedBall 0 R | g z = 0}) (k : Fin (analyticOrderNatAt g z.1)) => iteratedDeriv k (f n) z)
  let F z := ∑ n ∈ s, c n * f n z
  refine ⟨s, c, fun z => limUnder (𝓝[≠] z) (F / g), n, fun z m => ?_⟩
  have a (n) : AnalyticAt ℂ (fun z => c n * f n z) z := analyticAt_const.mul (hf n z (sub m))
  have aF : AnalyticAt ℂ F z := s.analyticAt_fun_sum fun n _ => a n
  have ag := hg z (sub m)
  obtain ⟨g', ag', ng', eg⟩ := (ag.analyticOrderNatAt_eq_iff fun t =>
    ((analyticOrderAt_eq_top.1 t).filter_mono (nhdsWithin_le_nhds (s := {z}ᶜ))).frequently (nz z (sub m))).1 rfl
  obtain ⟨F', aF', eF⟩ := (natCast_le_analyticOrderAt aF (n := analyticOrderNatAt g z)).1 <|
    (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero aF).2 fun k l => by
      rw [iteratedDeriv_fun_sum fun n _ => (a n).contDiffAt]
      simpa using congrFun (congrFun e ⟨z, m, apply_eq_zero_of_analyticOrderNatAt_ne_zero (by omega)⟩) ⟨k, l⟩
  have ab := aF'.div ag' ng'
  have eb : ∀ᶠ w in 𝓝 z, F w = (F' / g') w * g w := by
    filter_upwards [eg, eF, ag'.continuousAt.eventually_ne ng'] with w a b c
    simp [a, b]; field_simp
  have : F' / g' =ᶠ[𝓝 z] fun z => limUnder (𝓝[≠] z) (F / g) := by
    filter_upwards [eb.eventually_nhds, ab.eventually_analyticAt, isOpen_ball.mem_nhds (sub m)] with w a b c
    refine ((b.continuousAt.mono_left nhdsWithin_le_nhds).congr' ?_).limUnder_eq.symm
    filter_upwards [nhdsWithin_le_nhds a, nz w c] with x a b using eq_div_of_mul_eq b a.symm
  exact ⟨ab.congr this, eb.self_of_nhds.trans (congrArg (· * g z) this.eq_of_nhds)⟩

variable {h : ℕ} {w c : Ser}

theorem bounded_of_equation (hh : h ≠ 0) (hw : w ∈ grid h) {A : Ser} {a : ℂ} (hA : A ∈ convergent) (lA : Lead A 0 a) {Φ : Polynomial ℂ}
    (d : 0 < Φ.degree) (e : tw (fun α => Φ.eval α) w = A * w) (τ : ℍ) : ∃ B, ∀ α, ‖(rot τ w).coeff α‖ ≤ B := by
  obtain ⟨f, hf⟩ := hA
  obtain ⟨M, hM⟩ := eventually_atTop.1 ((Φ.tendsto_norm_atTop d (z := fun α : ℚ => (α : ℂ)) (l := atTop)
    (by simpa [Function.comp_def] using tendsto_abs_atTop_atTop.comp ((tendsto_ratCast_atTop_iff (R := ℝ)).2 tendsto_id))).eventually_gt_atTop (∑' β, ‖(rot τ A).coeff β‖))
  obtain ⟨B, p, hB⟩ := ((grid_finite hh hw M).image fun α => ‖(rot τ w).coeff α‖).bddAbove.exists_ge 0
  refine ⟨B, ?_⟩
  by_contra! n
  have ne (α) (l : B < ‖(rot τ w).coeff α‖) : w.coeff α ≠ 0 := fun e => p.not_gt (by simpa [e] using l)
  have wf : {α | B < ‖(rot τ w).coeff α‖}.IsWF := w.isWF_support.mono ne
  obtain ⟨α, l, least⟩ : ∃ α, B < ‖(rot τ w).coeff α‖ ∧ ∀ β < α, ‖(rot τ w).coeff β‖ ≤ B :=
    ⟨_, wf.min_mem n, fun δ l => le_of_not_gt fun e => wf.not_lt_min _ e l⟩
  refine (mul_lt_mul_of_pos_right (hM α (le_of_not_ge fun k => l.not_ge (hB _ ⟨α, ⟨ne α l, k⟩, rfl⟩))) (p.trans_lt l)).not_ge ?_
  rw [← norm_mul, show Φ.eval (α : ℂ) * (rot τ w).coeff α = (rot τ (A * w)).coeff α by rw [← e]; simp; ring, map_mul, coeff_mul]
  refine (norm_sum_le_of_le _ (n := fun x => ‖(rot τ A).coeff x.1‖ * ‖(rot τ w).coeff α‖) fun x hx => ?_).trans ?_
  · obtain ⟨a, -, e⟩ := Finset.mem_antidiagonal.1 hx
    rw [norm_mul]; gcongr _ * ?_
    obtain k | k := (show x.2 ≤ α by linarith [lA.le (right_ne_zero_of_mul a)]).eq_or_lt
    exacts [k ▸ le_rfl, (least _ k).trans l.le]
  · rw [← sum_mul, ← sum_image (g := Prod.fst) (f := fun β => ‖(rot τ A).coeff β‖) fun x a y b =>
      Subtype.ext_iff.1 ∘ Set.AddAntidiagonal.eq_of_fst_eq_fst (x := ⟨x, Finset.mem_antidiagonal.1 a⟩) (y := ⟨y, Finset.mem_antidiagonal.1 b⟩)]
    gcongr
    exact Summable.sum_le_tsum _ (fun _ _ => norm_nonneg _) ((hf τ).summable.norm.congr fun _ => by rw [coeff_rot, mul_comm])

theorem convergent_of_bounded (hh : h ≠ 0) (hw : w ∈ grid h) (b : ∀ ε : ℝ, 0 < ε → ∃ B, ∀ α, ‖(rot (ε * I) w).coeff α‖ ≤ B) : w ∈ convergent := by
  obtain rfl | nw := eq_or_ne w 0; · exact zero_mem _
  refine ⟨fun τ => ∑' α : ℚ, w.coeff α * cis (α * τ), fun τ => Summable.hasSum ?_⟩
  have p := τ.im_pos
  obtain ⟨B, b⟩ := b _ (half_pos p)
  refine (Function.Injective.summable_iff (g := fun n : ℕ => w.order + n / h) (fun _ _ => by simp [hh]) fun α n => ?_).1
    (((summable_geometric_of_lt_one (exp_pos _).le (exp_lt_one_iff.2 (neg_neg_of_pos (by positivity : 0 < π * τ.im / h)))).mul_left
      (B * exp (-(π * τ.im * w.order)))).of_norm_bounded fun n => ?_)
  · refine mul_eq_zero_of_left (by_contra fun e => n ?_) _
    obtain ⟨i, a⟩ := mem_grid.1 hw α e
    obtain ⟨j, b⟩ := mem_grid.1 hw _ (mt coeff_order_eq_zero.1 nw)
    obtain ⟨n, rfl⟩ := Int.le.dest (Int.cast_le.1 (by rw [← a, ← b]; gcongr; exact order_le_of_coeff_ne_zero e : (j : ℚ) ≤ i))
    exact ⟨n, by push_cast at a; field_simp; linarith⟩
  · grw [← b (w.order + n / h)]
    simp only [Function.comp, coeff_rot, mul_comm (cis _), norm_mul, norm_cis, mul_assoc ‖w.coeff _‖, ← exp_nat_mul, ← exp_add]
    gcongr; simp; apply le_of_eq; ring

theorem convergent_of_der (hh : h ≠ 0) (hw : w ∈ grid h) (hc : c ∈ grid h) (nc : c ≠ 0) (H : ∀ n, c * der^[n] w ∈ convergent) : w ∈ convergent := by
  obtain rfl | nw := eq_or_ne w 0; · exact zero_mem _
  wlog lc : Lead c (-w.order) c.leadingCoeff generalizing c
  · refine this (c := (single (c * w).order 1)⁻¹ * c) (mul_mem (inv_mem (grid_of_support (mul_mem hc hw) fun α e =>
      coeff_single_of_ne (by rintro rfl; exact mul_ne_zero nc nw (coeff_order_eq_zero.1 e)))) hc) (by simp [nc]) (fun n => ?_) ?_
    · rw [mul_assoc, inv_single]; exact mul_mem ⟨_, expands_single _ _⟩ (H n)
    · simpa [order_mul nc nw] using ((lead_single (c * w).order 1).inv one_ne_zero).mul (lead_order c)
  choose u hu using H
  have hp : (0 : ℝ) < h := by positivity
  have it (n) : der^[n] w = tw (fun α => (α : ℂ) ^ n) w := by ext; exact coeff_iterate_der _ _ _
  have per (n) := periodic_comp_ofComplex ((hu n).periodic (mul_mem hc (it n ▸ tw_mem_grid hw _)))
  have an (n) := (differentiableOn_cuspFunction_ball hp (per n) (hu n).holomorphic.1
    ((((it n ▸ hu n).tendsto (lc.mul ((lead_order w).tw _))).isBigO_one ℝ).congr_left (by simp))).analyticOnNhd isOpen_ball
  have ev (n τ) := eq_cuspFunction τ hp.ne' (per n)
  have nq (τ : ℍ) := Function.Periodic.norm_qParam_lt_one hp τ.im_pos
  refine convergent_of_bounded hh hw fun ε hε => ?_
  let t : ℍ := ⟨(ε / 2 : ℝ) * I, by simpa⟩
  let up (τ : ℍ) : ℍ := ⟨t + τ, add_pos t.im_pos τ.im_pos⟩
  obtain ⟨s, k, a, ⟨i, hi, ki⟩, ha⟩ := exists_combination_dvd (fun n => an (n + 1)) (an 0) (fun e => mul_ne_zero nc nw <|
    (hu 0).unique fun τ => by rw [← ev, e (mem_ball_zero_iff.2 (nq τ))]; simp) (nq t)
  have mem (τ) : Function.Periodic.qParam h (up τ) ∈ closedBall 0 ‖Function.Periodic.qParam h t‖ := by
    simp only [mem_closedBall_zero_iff, Function.Periodic.norm_qParam, neg_mul]; gcongr; simp [up, τ.im_pos.le]
  obtain ⟨B, hB⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn fun z m => (ha z m).1.continuousAt.continuousWithinAt
  have hA := expands_qExpansion (f := fun τ => a (Function.Periodic.qParam h (up τ))) (Nat.pos_of_ne_zero hh)
    (fun τ => ((ha _ (mem τ)).1.differentiableAt.comp (f := fun z => Function.Periodic.qParam h (t + z)) (τ : ℂ) (by fun_prop)).mdifferentiableAt.comp τ (mdifferentiable_coe τ))
    (fun τ => congrArg a (Complex.exp_eq_exp_iff_exists_int.2 ⟨1, by simp [up]; field_simp; ring⟩)) (isBoundedAtImInfty_iff.2 ⟨B, 0, fun τ _ => hB _ (mem τ)⟩)
  let Φ : Polynomial ℂ := ∑ n ∈ s, .monomial (n + 1) (k n)
  have hΦ : Expands (fun τ => ∑ n ∈ s, k n * u (n + 1) τ) (c * tw (fun α => Φ.eval α) w) := by
    rw [show tw (fun α => Φ.eval α) w = ∑ n ∈ s, C (k n) * der^[n + 1] w by
      ext; simp only [coeff_sum, coeff_C_mul, coeff_iterate_der]; simp [Φ, Polynomial.eval_finsetSum, sum_mul, mul_assoc]]
    intro τ
    simpa only [mul_sum, coeff_sum, sum_mul, mul_left_comm c, Pi.mul_apply] using hasSum_sum (s := s) fun n _ => (expands_C (k n)).mul (hu (n + 1)) τ
  obtain ⟨B, b⟩ := bounded_of_equation hh (w := rot t w) (tw_mem_grid hw _) ⟨_, hA⟩ ⟨fun β l => by
      rw [coeff_scale]
      exact embDomain_of_notMem_range fun ⟨n, e⟩ => (div_neg_of_neg_of_pos l (by positivity)).not_ge ((Nat.cast_nonneg n).trans_eq e), rfl⟩ (Φ := Φ)
    (lt_of_lt_of_le (mod_cast i.succ_pos) (Polynomial.le_degree_of_ne_zero (n := i + 1) (by simpa [Φ, Polynomial.coeff_monomial, hi]))) (by
      refine mul_left_cancel₀ ((map_ne_zero (rot t)).2 nc) ?_
      rw [mul_left_comm, ← map_mul]
      refine Eq.trans ?_ ((hΦ.rot t (A := up) fun _ => rfl).unique fun τ => by
        convert hA.mul (Expands.rot (F := c * w) (hu 0) t (A := up) fun _ => rfl) τ using 1
        simpa only [ev, Function.comp, Pi.mul_apply] using (ha _ (mem τ)).2)
      rw [map_mul]; congr 1; ext; simp; ring) t
  refine ⟨B, fun α => le_of_eq_of_le ?_ (b α)⟩
  simp only [coeff_rot, ← mul_assoc (cis _), ← cis_add, t]; push_cast; ring_nf

end QuaternionForms.Modular
