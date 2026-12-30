import Gln.Reciprocity.FontaineMazur.DeRham.FiniteGeneration.Bezout.ConditionCount
import Gln.Reciprocity.FontaineMazur.DeRham.FiniteGeneration.Bezout.RanksToLocalTerms

open Real Set Filter Topology MetricLattice RealFiltration FontaineMazurTheory.Traces
open scoped BigOperators RealInnerProductSpace NNReal

namespace FontaineMazurTheory.DeRham.Bezout

open Bundle Cover Generation

variable {Λ : DepthSpace} {E W B : Bundle Λ} [IsSpace W] {P : PrimeDepths Λ} {F : Type} [Field F] [NumberField F]
  [IsGalois ℚ F] {V : PlaceDepths P (Primes.ramified F) (Primes.law F)} {t : Tensor E W B}
  {S : (Pt Gal(F/ℚ) → ℝ) → E.Sub} {x x' y y' : Gal(F/ℚ) → RealFiltration W.Sub} {C a c e r u u₀ A : ℝ} {N : ℕ}

theorem tendsto_weight_reaching (hr : 0 ≤ r) (u : ℝ) : Tendsto (fun A => weight (reaching u r A)) atTop (𝓝 r) :=
  (tendsto_weight_window hr).comp (tendsto_id.atTop_div_const (exp_pos _))

theorem eventually_good_reaching (bad : Finset ℕ) (u r : ℝ) : ∀ᶠ A in atTop, ∀ p ∈ reaching u r A, p.Prime ∧ p ∉ bad :=
  (tendsto_id.atTop_div_const (exp_pos _)).eventually (eventually_good bad r)

theorem IsSetting.eventually_le_terms (h : IsSetting V t S C) (small : IsSmall r a C N) (above : u₀ + 1 ≤ u)
    (hy : ∀ κ, y κ ∈ Icc (const (-1)) (const 0)) (hy' : ∀ κ, y' κ ∈ Icc (const (-a)) (const 0))
    (mean : ∀ κ, (y' κ).mean ≤ -(a * (1 / 2 - r)))
    (count : a * ∑ k ∈ Finset.range N, relVal (t.left (S (low u₀ (k * a))) ⊓ sections t S (Ico u₀ (u₀ + 1 / 4)) y)
      (sections t S (Ico u (u + r)) y') ≤ r * a * (1 / 2 - c / 4 + 12 * r)) :
    ∀ᶠ A in atTop, r * a * (c / 4 - 14 * r) ≤
      terms V (reaching u r A) A (fun _ g => y' g⁻¹) (centre V (reaching u₀ (1 / 4) A) A fun _ g => y g⁻¹) := by
  have room := small.room u
  obtain ⟨pos, short, ha, ar, hN, -⟩ := small
  have rank (k : ℕ) : Tendsto (fun A => meanAbove (centre V (reaching u₀ (1 / 4) A) A fun _ g => y g⁻¹) (k * a - 1) -
      meanAbove (centre₂ V (reaching u₀ (1 / 4) A) (reaching u r A) A (y ·⁻¹) (y' ·⁻¹)) (k * a - 1)) atTop
      (𝓝 (relVal (t.left (S (low u₀ (k * a))) ⊓ sections t S (Ico u₀ (u₀ + 1 / 4)) y) (sections t S (Ico u (u + r)) y'))) := by
    have div : IsDivisor (low (F := F) u₀ (k * a)) := isDivisor_block (by positivity) ..
    have below (x : Pt Gal(F/ℚ)) (hx : u₀ ≤ x.u) : low u₀ (k * a) x = 0 := by
      simp only [low, base, Pi.smul_apply, Weil.block_apply, smul_eq_mul]; grind
    simpa only [deg_low, one_mul, relVal, inf_assoc] using
      (tendsto_meanAbove_centre (r := 1 / 4) h.curve t div below (by norm_num) zero_le_one hy (by norm_num)).sub
        (tendsto_meanAbove_centre₂ (r := 1 / 4) (u' := u) h.curve t div below (by norm_num) zero_le_one hy pos ha.le hy'
          (by linarith) (by linarith))
  have weights := tendsto_weight_reaching pos.le u
  have lim := ((weights.mul_const (a * (1 / 2 - r))).sub (((weights.mul_const a).pow 2).div_const 2)).sub
    ((tendsto_finset_sum (Finset.range N) fun k _ => rank k).const_mul a)
  have lt : a < 2 := by linarith
  filter_upwards [lim.eventually_const_le (u := r * a * (c / 4 - 14 * r)) (by linear_combination count + r ^ 2 * a / 2 * lt),
    eventually_gt_atTop 0, eventually_good_reaching (Primes.ramified F) u r] with A le hA good
  exact le.trans (sub_terms_le_sum V hA (disjoint_reaching hA (by linarith)) good ha.le hN (fun g => (hy _).2)
    (fun g => hy' _) fun g => mean _)

theorem inner_shift {x x' : RealFiltration W.Sub} (h : x.mean = 0) (h' : x'.mean = 0) :
    ⟪x.translate (-(1 / 2)), x'.translate (-(1 / 2))⟫ = ⟪x, x'⟫ + 1 / 4 := by
  rw [inner_translate, EuclideanCone.inner_comm, inner_translate, EuclideanCone.inner_comm,
    Fibres.mean_translate_of IsSpace.dim_eq, h, h']
  ring

theorem IsNearSmallHeight.norm_shift (h : IsNearSmallHeight t S r C x) (κ) : ‖(x κ).translate (-(1 / 2))‖ ≤ 1 := by
  have := inner_shift (h.mean κ) (h.mean κ)
  rw [EuclideanCone.inner_self, EuclideanCone.inner_self] at this
  exact le_of_sq_le_sq (by nlinarith [h.norm κ, EuclideanCone.norm_nonneg (x κ)]) zero_le_one

theorem terms_le_of_near {a : ℝ≥0} {s s' : Finset ℕ} (cheap : IsNearSmallHeight t S r C x) (obj56 : IsNearSmallHeight t S r C x') (hA : 0 < A)
    (ha : 0 < a) (hr : 0 ≤ r) (good : ∀ p ∈ s, p.Prime ∧ p ∉ Primes.ramified F)
    (good' : ∀ p ∈ s', p.Prime ∧ p ∉ Primes.ramified F) (hy' : ∀ κ, y' κ ∈ Icc (const (-a)) (const 0))
    (near : ∀ κ, dist (y κ) ((x κ).translate (-(1 / 2))) ≤ r)
    (near' : ∀ κ, dist (y' κ) (a • (x' κ).translate (-(1 / 2))) ≤ a * r) :
    terms V s' A (fun _ g => y' g⁻¹) (centre V s A fun _ g => y g⁻¹) ≤
      a * (terms V s' (a * A) (fun _ g => x' g⁻¹) (centre V s A fun _ g => x g⁻¹) + weight s' * weight s * (1 / 4 + 2 * r)) := by
  have hA' : 0 < a * A := by positivity
  have w := Window.weight_nonneg s'
  have := le_of_abs_le (abs_terms_sub_le V (s := s') hA a.coe_nonneg (by positivity)
    (fun _ _ g => norm_le_of_mem a.coe_nonneg (hy' g⁻¹)) (fun _ _ g => near' g⁻¹) (centre V s A fun _ g => y g⁻¹)
    (centre V s A fun _ g => (x g⁻¹).translate (-(1 / 2))))
  grw [dist_centre_le V hA hr fun _ _ g => near g⁻¹, norm_centre_le V hA zero_le_one fun _ _ g => cheap.norm_shift g⁻¹] at this
  rw [terms_smul V hA ha, terms_translate V hA' good', centre_translate V hA good, terms_translate_left V hA',
    Fibres.mean_translate_of IsSpace.dim_eq, mean_centre V hA] at this
  simp only [cheap.mean, obj56.mean, Fibres.placeSum, mul_zero, Finset.sum_const_zero] at this
  linarith

theorem IsSetting.eventually_le_terms_of_isNearSmallHeight (h : IsSetting V t S C) (small : IsSmall r a C N)
    (far : IsLargeFrequencyRatio r a C N (u - u₀)) (cheap : IsNearSmallHeight t S r C x) (obj56 : IsNearSmallHeight t S r C x') (he : 0 ≤ e)
    (inner : ∀ p : ℕ, p.Prime → C < p → log p ∈ Icc (u - u₀ - 1 / 4) (u - u₀) → ∀ g, 0 < Primes.law F p g →
      ∀ κ, -e ≤ ⟪x (g⁻¹ * κ), x' κ⟫) :
    ∀ᶠ A in atTop, -(r * (e / 4 + 16 * r)) ≤
      terms V (reaching u r A) (a * A) (fun _ g => x' g⁻¹) (centre V (reaching u₀ (1 / 4) A) A fun _ g => x g⁻¹) := by
  have ⟨pos, short, ha, ar, _, _, hC⟩ := small
  lift a to ℝ≥0 using ha.le
  obtain ⟨y, hy, near, height⟩ := cheap.near (ρ := 1 / 4) u₀ one_pos le_rfl (by norm_num) (by norm_num)
  obtain ⟨y', hy', near', height'⟩ := obj56.near u (a := a) ha (NNReal.coe_le_one.1 (by linarith)) pos (by linarith)
  simp only [NNReal.coe_one, one_smul, one_mul] at hy near height
  have mean (κ) : |(y' κ).mean + a / 2| ≤ a * r := by
    refine le_trans (le_of_eq (congrArg _ ?_)) ((abs_mean_sub_le_dist ..).trans (near' κ))
    rw [mean_smul, Fibres.mean_translate_of IsSpace.dim_eq, obj56.mean]; ring
  have count := h.sum_relVal_le (c := 1 / 4 - e - 2 * r) small hy' hy far (by linarith)
    ⟨height.1, le_trans (neg_le_neg ?low) height.2⟩ ⟨height'.1, le_trans (neg_le_neg ?high) height'.2⟩ ?inner
  case low =>
    rw [exp_add, mul_assoc]
    gcongr exp u₀ * (_ * ?_)
    linarith [(expect_mean_mem hy).1]
  case high =>
    have means : -(a * (1 / 2 + r)) ≤ 𝔼 κ, (y' κ).mean :=
      Finset.le_expect Finset.univ_nonempty fun κ _ => by linarith [(abs_le.1 (mean κ)).1]
    have growth := le_of_abs_le (abs_exp_sub_one_le (x := r) (by rw [abs_of_pos pos]; linarith))
    rw [abs_of_pos pos, sub_le_iff_le_add] at growth
    rw [exp_add, mul_assoc]
    gcongr exp u * ?_
    grw [show r * -𝔼 κ, (y' κ).mean + C * a ^ 2 ≤ r * a * (1 / 2 + 2 * r) by linear_combination r * means + a.toReal * hC, growth]
    linear_combination 4 * r ^ 2 * a * short
  case inner =>
    intro p hp large mem g hg κ
    have one := EuclideanCone.inner_sub_inner_le (y' κ) ((x (g⁻¹ * κ)).translate (-(1 / 2))) (y (g⁻¹ * κ))
    have two := EuclideanCone.inner_sub_inner_le ((x (g⁻¹ * κ)).translate (-(1 / 2))) (a • (x' κ).translate (-(1 / 2))) (y' κ)
    grw [norm_le_of_mem ha.le (hy' κ), dist_comm, near, EuclideanCone.inner_comm (y' κ), EuclideanCone.inner_comm (y' κ)] at one
    grw [cheap.norm_shift, dist_comm, near', EuclideanCone.inner_smul_right, inner_shift (cheap.mean _) (obj56.mean _)] at two
    linear_combination one + two + a.toReal * inner p hp large mem g hg κ
  have weights := ((tendsto_weight_reaching pos.le u).mul (tendsto_weight_reaching (r := 1 / 4) (by norm_num) u₀)).mul_const
    (1 / 4 + 2 * r)
  filter_upwards [h.eventually_le_terms small (by linarith [far.one_le]) hy hy' (fun κ => by linarith [le_of_abs_le (mean κ)])
    count, eventually_gt_atTop 0, eventually_good_reaching (Primes.ramified F) u₀ (1 / 4),
    eventually_good_reaching (Primes.ramified F) u r,
    weights.eventually_le_const (u := r * (1 / 16 + 3 / 2 * r)) (by linarith [mul_pos pos pos])] with A le hA good good' w
  refine le_of_mul_le_mul_left ?_ ha
  linear_combination le + terms_le_of_near (V := V) cheap obj56 hA ha pos.le good good' hy' near near' + a.toReal * w

theorem IsSetting.eventually_le_terms_mul (h : IsSetting V t S C) (small : IsSmall r a C N)
    (far : ∀ D ≥ u - u₀, IsLargeFrequencyRatio r a C N D) (cheap : IsNearSmallHeight t S r C x) (obj56 : IsNearSmallHeight t S r C x') (he : 0 ≤ e)
    (inner : ∀ p : ℕ, p.Prime → C < p → log p ∈ Icc (u - u₀ - 1 / 4) (u - u₀ + 1 / 4) → ∀ g, 0 < Primes.law F p g →
      ∀ κ, -e ≤ ⟪x (g⁻¹ * κ), x' κ⟫) {k : ℕ} (le : k * r ≤ 1 / 4) :
    ∀ᶠ A in atTop, -(k * r * (e / 4 + 16 * r)) ≤ terms V (reaching u (k * r) A) (a * A) (fun _ g => x' g⁻¹)
      (centre V (reaching u₀ (1 / 4) A) A fun _ g => x g⁻¹) := by
  have pos := small.pos
  induction k with
  | zero => exact .of_forall fun A => by simp [reaching, window, terms]
  | succ k ih =>
    rw [Nat.cast_succ, add_one_mul] at le ⊢
    have nonneg : 0 ≤ k * r := by positivity
    filter_upwards [ih (by linarith), eventually_gt_atTop 0, h.eventually_le_terms_of_isNearSmallHeight (u := u + k * r) (u₀ := u₀)
      small (far _ (by linarith)) cheap obj56 he fun p hp large mem =>
        inner p hp large ⟨by linarith [mem.1], by linarith [mem.2]⟩] with A first hA last
    have : reaching u (k * r + r) A = reaching u (k * r) A ∪ reaching (u + k * r) r A := by
      ext p
      simp only [Finset.mem_union, mem_reaching hA, mem_Ioc]
      grind
    rw [this, terms_union V (disjoint_reaching hA le_rfl)]
    linarith

end FontaineMazurTheory.DeRham.Bezout
