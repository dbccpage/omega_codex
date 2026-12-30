import Gln.GaussianModel.MaassForms.TwoLegs.Reciprocity.ClassField.FixedField
import Gln.GaussianModel.MaassForms.TwoLegs.Reciprocity.ClassField.PowerAveraging

noncomputable section
namespace Maass.Legs.ReciprocityClassField.ClassField
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places Filter Topology MeasureTheory
open GaussianFoundations.Ideles (Place Onto pnorm primeClass)
open Square (selecting)
open scoped IsMulCommutative

variable {F : Type} [Field F] [NumberField F] {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Y Y' Z : Flow} {q : Onto F Y} {q' : Onto F Y'}
  {div : Place F → L.Div} {N : Cover Θ Z} {A : Y' → L.Sub Unit} {ε : ℝ}

theorem IsLipschitz.likely (a : IsLipschitz q' div A) (h : Factors Θ.primes div) (e : 0 < ε) : ∀ᶠ x in likely Θ.primes, ∀ 𝔭, x ∈ selecting Θ.primes div 𝔭 →
    ∃ᶠ n : ℕ in atTop, (n : ℝ)⁻¹ * ∑ j ∈ .range n, dist (val x.2 (A 1)) (val x.2 (A (q'.map (primeClass 𝔭) ^ j)⁻¹)) < ε := by
  have : (0 : ℝ) < Module.finrank ℚ F := mod_cast Module.finrank_pos
  refine likely_iff.2 (ENNReal.tendsto_nhds_zero.2 fun b pb => ?_)
  obtain ⟨η, -, pos, lt⟩ := ENNReal.lt_iff_exists_real_btwn.1 pb
  replace pos := ENNReal.ofReal_pos.1 pos
  obtain ⟨C, k⟩ := a.congruent
  obtain ⟨t, pt, l⟩ := exists_pos_mul_lt (a := η / Module.finrank ℚ F * ε) (by positivity) C
  filter_upwards [Square.eventually_union h, eventually_primesAbove.2 (k t pt)] with p union k
  let d 𝔭 (j : ℕ) := {v | Selects Θ.primes div p v 𝔭}.indicator fun v => dist (val v (A 1)) (val v (A (q'.map (primeClass 𝔭) ^ j)⁻¹))
  refine (measure_mono fun v m => ?_).trans ((union (fun 𝔭 => {v | pnorm 𝔭 = p ∧ ∀ᶠ n : ℕ in atTop, v ∈ {v | ε ≤ (n : ℝ)⁻¹ * ∑ j ∈ .range n, d 𝔭 j v}}) η fun 𝔭 m => ?_).trans lt.le)
  · simp only [Set.mem_ofPred_eq, not_forall, not_frequently, not_lt] at m
    obtain ⟨𝔭, s, big⟩ := m
    exact Set.mem_biUnion s.2.mem ⟨s.1, by simpa only [Set.mem_ofPred_eq, d, Set.indicator_of_mem (s := {v | Selects Θ.primes div p v 𝔭}) s.2] using big⟩
  by_cases deg : pnorm 𝔭 = p
  swap; · simp [deg]
  have int j : Integrable (d 𝔭 j) (placesOver Θ.primes p) := (integrable_dist_val ..).indicator measurableSet_selects
  have mean j : ∫ v, d 𝔭 j v ∂placesOver Θ.primes p ≤ η / Module.finrank ℚ F * ε := by
    obtain rfl | z := j.eq_zero_or_pos
    · simp [d]; positivity
    replace k := (k 𝔭 m (deg ▸ p.2) (q'.map (primeClass 𝔭) ^ j)⁻¹ j z).trans l.le
    rw [inv_mul_cancel] at k
    rw [integral_indicator measurableSet_selects]
    have := measurable_order (Θ.primes.div p)
    refine le_trans ?_ ((h.integral_locDist_le _ _ (mul_pos pt (Y'.exp_pos _)) p 𝔭).trans k)
    exact integral_mono (integrable_dist_val ..) (.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) (Nat.card Unit)
      (.of_forall fun v => (Real.norm_of_nonneg (locDist_nonneg ..)).trans_le (locDist_le_card ..))) fun v => le_locDist ..
  simp only [deg, true_and]
  refine measure_eventually_le fun n => (placesOver_lt_le ((integrable_finsetSum _ fun j _ => int j).const_mul _)
    (fun v => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Set.indicator_nonneg (fun _ _ => dist_nonneg) _)) e).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [div_le_iff₀ e, integral_const_mul, integral_finsetSum _ fun j _ => int j]
  exact inv_mul_le_of_le_mul₀ n.cast_nonneg (by positivity) ((Finset.sum_le_sum fun j _ => mean j).trans (by simp))

variable [HasCopies L]

theorem likely_apart (c : Continuous A) (m : ∀ y, N.field (A y)) (e : 0 < ε) :
    ∀ᶠ x in likely Θ.primes, ∀ y, Y'.pos y = 0 → dist (A 1) (A y) ≤ dist (val x.2 (A 1)) (val x.2 (A y)) + ε := by
  obtain ⟨T, -, cover⟩ := Y'.isCompact_ker.elim_nhds_subcover _ fun y _ => c.tendsto y (Metric.ball_mem_nhds _ (ε := ε / 3) (by positivity))
  filter_upwards [T.eventually_all.2 fun y _ => (N.unramified (m 1) (m y)).eventually_const_lt (sub_lt_self _ (b := ε / 3) (by positivity))] with x h y p
  obtain ⟨z, k, (d : dist (A y) (A z) < _)⟩ := Set.mem_iUnion₂.1 (cover p)
  linarith [h z k, dist_triangle_right (A 1) (A y) (A z), dist_triangle (val x.2 (A 1)) (val x.2 (A y)) (val x.2 (A z)), (val x.2).dist_le (A y) (A z)]

theorem Setup.exact (S : Setup Θ q div) (le : S.LF ≤ N.field) {f : Y →ₜ* Y'} (e : ∀ c, f (q.map c) = q'.map c) (lie : Y'.Lie) (a : IsLipschitz q' div A)
    (inj : A.Injective) : ∀ᶠ x in likely Θ.primes, ∀ 𝔭, x ∈ selecting Θ.primes div 𝔭 → ∀ u, Frob N x u → ∃ c, (u, c) ∈ S.rel N ∧ f c = q'.map (primeClass 𝔭) := by
  have := q'.isMulCommutative
  have cont := a.uniformContinuous.continuous
  have code := S.ours.isCode_quotient e a
  have mem : ∀ y, S.LF (A y) := q'.surjective.forall.2 fun c => e c ▸ code_mem code _
  have act c : ∀ y, S.act c (A y) = A (y * f c) := q'.surjective.forall.2 fun y => by simpa only [map_mul, e] using S.spread.act_code code c (q.map y)
  have pos : ∀ c, Y'.pos (f c) = Y.pos c := q.surjective.forall.2 (by simp [e])
  obtain ⟨δ, d, one⟩ := eq_one_of_mean lie (f := fun y => dist (A 1) (A y)) (by fun_prop) (dist_self _) fun y n => dist_pos.2 (inj.ne n.symm)
  filter_upwards [a.likely S.factors (half_pos d), likely_apart cont (fun y => le (mem y)) (half_pos d), S.frob_fixes S.deg (S.field_le_LF.trans le)]
    with x mean apart split 𝔭 s u fr
  obtain ⟨c, r, -⟩ := S.existsUnique_rel le ((split u fr).2 ⟨𝔭, s⟩)
  have p : Y'.pos (f c / q'.map (primeClass 𝔭)) = 0 := by simp [pos, ← Spread.rel_pos r, fr.2, s.1]
  refine ⟨c, r, div_eq_one.1 (one _ p (((mean 𝔭 s).and_eventually (eventually_ne_atTop 0)).mono fun n ⟨l, z⟩ => ?_))⟩
  have period (j : ℕ) : val x.2 (A ((f c / q'.map (primeClass 𝔭)) ^ j)) = val x.2 (A (q'.map (primeClass 𝔭) ^ j)⁻¹) := by
    rw [div_pow, div_eq_inv_mul, ← map_pow f, ← act, ← Spread.rel_act (z := u ^ j) (c := c ^ j) (pow_mem r j) (mem _) (le (mem _))]
    exact (Square.periodGroup N x.2).pow_mem fr.1 j _ _ (le (mem _))
  grw [Finset.sum_le_sum fun j _ => apart ((f c / q'.map (primeClass 𝔭)) ^ j) (by rw [Y'.pos_pow, p, mul_zero])]
  simp only [period, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_add, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 z : (n : ℝ) ≠ 0)]
  linarith

end Maass.Legs.ReciprocityClassField.ClassField
