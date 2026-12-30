import Gln.GaussianModel.SteinbergRankThree.Automorphic.GodementJacquet.LocalFactors.ConstantModulus

noncomputable section

namespace SteinbergRankThree.Analysis.Standard

open NumberField GaussianFoundations.Ideles Filter Topology ComplexConjugate Standard.Types
open MeasureTheory hiding integral
open Complex (I exp)

variable [Datum] {S : Finset (Place E)} {α : Place E → Fin 3 → ℂ}

structure Rates (F : Factors S α) where
  ne : F.Nonzero
  (m r : ∀ p, Char (loc p).K → ℝ)
  turns {p} : p ∈ placesWithInfinite S → ∀ θ, Turns (fun t => F.γ p (twist θ t)) (m p θ) fun t => r p (twist θ t)
  m_twist {p} : p ∈ placesWithInfinite S → ∀ θ t, m p (twist θ t) = m p θ

namespace Rates

variable {F : Factors S α} (R : Rates F) {v : Place E}

theorem nonempty [HasDense] (ne : F.Nonzero) : Nonempty (Rates F) :=
  (F.exists_rates ne).elim fun m ⟨r, h⟩ => ⟨ne, m, r, fun p θ => (h _ p θ).1, fun p θ => (h _ p θ).2⟩

def height (p : Spot) (θ : Char (loc p).K) : ℝ := ‖F.γ p θ‖ / Real.exp (R.m p θ)

theorem height_nonneg (p θ) : 0 ≤ R.height p θ := by unfold height; positivity
theorem continuous {p} (h : p ∈ placesWithInfinite S) (θ) : Continuous fun t => R.r p (twist θ t) := (R.turns h θ).elim fun _ h => h.2.1

theorem global (χ) :
    (∀ t : ℝ, ‖F.L χ (-5 + t * I)‖ = Real.exp (33 / 2 * F.outer χ) * (∏ p ∈ placesWithInfinite S, R.height p (twist ((loc p).comp χ) t)) * ‖F.L χ (6 + t * I)‖) ∧
    ∃ φ : ℝ → ℝ, (∀ t, HasDerivAt φ (3 * F.outer χ + ∑ p ∈ placesWithInfinite S, R.r p (twist ((loc p).comp χ) t)) t) ∧
      ∀ t : ℝ, F.L χ (1 / 2 + t * I) = exp (-(φ t * I)) * conj (F.L χ (1 / 2 + t * I)) := by
  obtain ⟨c, k⟩ := F.product χ
  have n : c ≠ 0 := (R.ne.ratio χ).exists.elim fun t n => left_ne_zero_of_mul (k t ▸ n)
  have k (t : ℝ) : F.L χ (-5 + t * I) / conj (F.L χ (6 + t * I)) =
      c * exp (-((3 * F.outer χ : ℝ) * t * I)) * ∏ p ∈ placesWithInfinite S, F.γ p (twist ((loc p).comp χ) t) := by
    rw [mul_right_comm, ← k, Twists.ratio, mul_assoc, ← Complex.exp_add]; simp [Twists.outer]
  have a := ((Turns.turns_const_mul_exp n (3 * F.outer χ)).mul (.prod (placesWithInfinite S) fun p h => R.turns h ((loc p).comp χ))).hasRate ((F.continues χ).congr (.of_forall k))
  have z := (a.norm.and (R.ne.norm χ)).exists.elim fun _ h => (Real.exp_eq_one_iff _).1 (h.1.symm.trans h.2)
  obtain ⟨φ, d, e⟩ := a.out
  refine ⟨fun t => ?_, φ, d, ?_⟩
  · rw [← div_eq_iff (norm_ne_zero_iff.2 (R.ne χ t)), ← Complex.norm_conj (F.L χ (6 + _)), ← norm_div, k]
    simp only [height, Finset.prod_div_distrib, ← Real.exp_sum, norm_mul, norm_prod, mul_div_assoc', mul_div_right_comm (Real.exp _)]
    rw [Finset.sum_congr rfl fun p h => R.m_twist h _ t, ← Real.exp_log (norm_pos_iff.2 n), Complex.norm_exp, ← Real.exp_add, ← Real.exp_sub]
    congr 2; norm_num; linarith
  · have := (F.entire χ).continuous
    have : Continuous φ := continuous_iff_continuousAt.2 fun t => (d t).continuousAt
    refine funext_iff.1 (volume.eq_of_ae_eq ?_ (by fun_prop) (by fun_prop))
    filter_upwards [e, (R.ne.mostly χ).ae (1 / 2)] with t e n
    rwa [z, mirror_half, div_eq_iff ((map_ne_zero _).2 n), Complex.ofReal_zero, zero_sub] at e

def excess (v : Place E) (θ : Char (v.adicCompletion E)) : ℝ := R.r (.inl v) θ - 3 * (depth v θ * Real.log (pnorm v))

theorem continuous_excess (h : v ∈ S) (θ) : Continuous fun t => R.excess v (twist θ t) := by
  simp only [excess, depth_twist]; exact (R.continuous (inl_mem.2 h) θ).sub continuous_const

theorem prime (h : v ∈ S) : ∀ᶠ C in atTop, ∀ θ : Char (v.adicCompletion E), R.excess v θ ≤ C ∧ (depth v θ = 0 → |R.excess v θ| ≤ C) ∧
    (∀ t, |R.excess v (twist θ t) - R.excess v θ| ≤ 2 * C) ∧ R.height (.inl v) θ ≤ Real.exp (33 / 2 * (depth v θ * Real.log (pnorm v)) + C) := by
  obtain ⟨n, deep⟩ := F.deep v h
  have m := inl_mem.2 h
  filter_upwards [bounded (f := (|R.excess v ·|)) (fun θ => (R.continuous_excess h θ).abs) n, bounded (v := v) (f := R.height (.inl v)) (fun θ =>
    ((F.continuous (.inl v) θ).norm.div_const (Real.exp (R.m (.inl v) θ))).congr fun t => congr(_ / Real.exp $((R.m_twist m θ t).symm))) n,
    eventually_ge_atTop (17 * n : ℝ)] with C a b c θ
  have := n.cast_nonneg (α := ℝ)
  obtain l | l := le_or_gt (depth v θ) n
  · have := mul_nonneg (depth v θ).cast_nonneg (log_pnorm_pos (v := v)).le
    exact ⟨le_of_abs_le (a θ l), fun _ => a θ l, fun t => (abs_sub _ _).trans (by linarith [a θ l, a (twist θ t) (by simpa)]),
      (b θ l).trans (.trans (by linarith) (Real.add_one_le_exp _))⟩
  obtain ⟨k, le, e⟩ := deep θ l.le
  have z : F.γ (.inl v) θ ≠ 0 := fun z => by
    obtain ⟨_, e⟩ := ((R.turns m θ).hasRate ((Continues.const 0).congr (.of_forall fun t => ((e t).trans (by rw [z, zero_mul])).symm))).norm.exists
    exact Real.exp_ne_zero _ (e.symm.trans norm_zero)
  obtain ⟨x, y⟩ := (R.turns m θ).unique (n := Real.log ‖F.γ (.inl v) θ‖ - 11 / 2 * (3 * k)) (q := fun _ => 3 * k) (by
    convert Turns.turns_const_mul_exp z (3 * k) using 2 with t; exact (e t).trans (by simp))
  have y (t) : R.excess v (twist θ t) = 3 * k - 3 * (depth v θ * Real.log (pnorm v)) := by rw [excess, depth_twist]; exact congr($y t - _)
  have o := twist_zero θ ▸ y 0
  refine ⟨by linarith, by omega, fun t => by rw [y, o, sub_self, abs_zero]; linarith, ?_⟩
  rw [height, ← Real.exp_log (norm_pos_iff.2 z), ← Real.exp_sub, x, Real.exp_le_exp]; linarith

def real (w : InfinitePlace E) (θ : Char ℝ) (t : ℝ) : ℝ := R.r (.inr w) (twist θ t)

theorem continuous_real (w θ) : Continuous (R.real w θ) := R.continuous (inr_mem (w := w)) θ

theorem real_near (w θ) {δ : ℝ} (p : 0 < δ) : ∀ᶠ C in atTop, ∀ t, |R.real w θ t - 3 * Real.log (2 + |t|)| ≤ δ * Real.log (2 + |t|) + C := by
  obtain ⟨g, a, e⟩ := F.real w θ
  obtain ⟨C, h⟩ := a.rate ((R.turns (inr_mem (w := w)) θ).hasRate ⟨a.1, .of_forall e⟩) p
  exact (eventually_ge_atTop C).mono fun _ l t => (h t).trans (by gcongr)

theorem real_height (w) (θ : Char ℝ) : ∀ᶠ C in atTop, ∀ t, R.height (.inr w) (twist θ t) ≤ Real.exp (21 * Real.log (2 + |t|) + C) := by
  obtain ⟨g, a, e⟩ := F.real w θ
  obtain ⟨A, h⟩ := a.far 5
  obtain ⟨B, k⟩ := isCompact_Icc (a := -A) (b := A) |>.exists_bound_of_continuousOn (F.continuous (.inr w) θ).continuousOn
  filter_upwards [(Real.tendsto_exp_atTop.atTop_mul_const (R.m (.inr w) θ).exp_pos).eventually_ge_atTop (max A B)] with C l t
  rw [height, show R.m (.inr w) (twist θ t) = _ from R.m_twist inr_mem _ t, div_le_iff₀ (Real.exp_pos _), Real.exp_add, mul_assoc, mul_comm 21,
    ← Real.rpow_def_of_pos (by positivity)]
  obtain c | c := le_total |t| A
  · exact (k t (abs_le.1 c)).trans ((le_of_max_le_right l).trans (le_mul_of_one_le_left (by positivity) (Real.one_le_rpow (by grind) (by simp))))
  · refine (congrArg _ (e t)).ge.trans ((h (-5 + t * I) (by simp) (by simpa)).2.trans ?_)
    grw [le_of_max_le_left l, mul_comm]; norm_num; gcongr; linarith

end Rates

end SteinbergRankThree.Analysis.Standard
