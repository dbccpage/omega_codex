import Gln.Reciprocity.FontaineMazur.Cover.Sheet.Limit.Extension
import Gln.Reciprocity.FontaineMazur.Ground.Slope.Basic

noncomputable section

open MeasureTheory Real Set Filter Topology MetricLattice

namespace FontaineMazurTheory.Cover.Sheet

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {P : PrimeDepths Λ} {law : FrobeniusLaw K}
  {V : Places P law} {E W T : Bundle Λ}

variable {S : (Pt K → ℝ) → E.Sub} {χ χ' : Pt K → ℝ} {a b : ℝ}

def ThinHeight (S : (Pt K → ℝ) → E.Sub) (χ : Pt K → ℝ) (a : ℝ) : Prop := ∀ ε > 0, ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ u,
  ∃ Y : E.Sub, dist Y (S (left (.central u) (t • χ))) ≤ t * ε ∧ Y.DegGE (-(t * (exp u * (a + ε))))

namespace ThinHeight

theorem mono (h : ThinHeight S χ a) (le : a ≤ b) : ThinHeight S χ b := fun ε pos => by
  filter_upwards [h ε pos, self_mem_nhdsWithin] with t h (ht : 0 < t) u
  exact (h u).imp fun Y h => ⟨h.1, h.2.mono (by gcongr)⟩

theorem translate (h : ThinHeight S χ a) (v : ℝ) : ThinHeight S (left (.central v) χ) (exp v * a) := fun ε pos => by
  filter_upwards [h (min ε (ε / exp v)) (by positivity), self_mem_nhdsWithin] with t h (ht : 0 < t) u
  obtain ⟨Y, near, deg⟩ := h (u + v)
  rw [← left_smul, left_left, ← Pt.central_add]
  refine ⟨Y, near.trans (by gcongr; exact min_le_left ..), deg.mono ?_⟩
  rw [exp_add, mul_assoc, mul_add (exp v)]
  gcongr
  exact (le_div_iff₀' (exp_pos v)).1 (min_le_right ..)

variable (hS : IsPrecurve V 1 S)
include hS

theorem zero : ThinHeight S 0 0 := fun ε pos => by
  have := hS.isNeutral
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t) u
  exact ⟨⊤, by simp only [smul_zero, left_zero, hS.map_zero, dist_self]; positivity, .top,
    by rw [Bundle.IsNeutral.deg_top, neg_nonpos]; positivity⟩

theorem sup (hχ : IsDivisor χ) (hχ' : IsDivisor χ') (h : ThinHeight S χ a) (h' : ThinHeight S χ' b) :
    ThinHeight S (χ ⊔ χ') (a + b) := fun ε pos => by
  have := hS.isNeutral
  filter_upwards [h _ (half_pos pos), h' _ (half_pos pos), self_mem_nhdsWithin] with t h h' (ht : 0 < t) u
  obtain ⟨Y, near, deg⟩ := h u
  obtain ⟨Y', near', deg'⟩ := h' u
  rw [show t • (χ ⊔ χ') = t • χ ⊔ t • χ' from funext fun _ => mul_max_of_nonneg _ _ ht.le, left_sup,
    hS.map_sup ((hχ.smul ht.le).left _) ((hχ'.smul ht.le).left _)]
  exact ⟨Y ⊓ Y', (dist_inf_inf_le_add ..).trans (by linarith), (deg.inf deg').mono (by linarith)⟩

theorem of_approx (hχ : IsDivisor χ)
    (h : ∀ ε > 0, ∃ χ', IsDivisor χ' ∧ ∫ x, |χ x - χ' x| ≤ ε ∧ ThinHeight S χ' (a + ε)) : ThinHeight S χ a := by
  intro ε pos
  obtain ⟨χ', hχ', le, h⟩ := h _ (half_pos pos)
  filter_upwards [h _ (half_pos pos), self_mem_nhdsWithin] with t h (ht : 0 < t) u
  obtain ⟨Y, near, deg⟩ := h u
  have := hS.dist_le ((hχ.smul ht.le).left (.central u)) ((hχ'.smul ht.le).left (.central u))
  simp only [left_apply, Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul, abs_of_pos ht, integral_const_mul,
    integral_mul_left_eq_self (fun x => |χ x - χ' x|)] at this
  exact ⟨Y, (dist_triangle_right _ _ (S (left (.central u) (t • χ')))).trans (by nlinarith), deg.mono (by linarith)⟩

theorem of_bumps {c : Pt K → ℝ} (hc : IsBump c) (h : ∀ χ, IsBump χ → χ ≤ c → ThinHeight S χ (deg χ + b))
    (hχ : IsDivisor χ) (le : χ ≤ c) : ThinHeight S χ (deg χ + b) := of_approx hS hχ fun ε pos => by
  obtain ⟨F, hF, near⟩ := exists_bump_near hχ pos
  have hF' := (hF.inf hc).isDivisor
  have near : ∫ x, |χ x - (F ⊓ c) x| ≤ ε := le_trans (integral_mono (integrable_gap hχ hF')
    (integrable_gap hχ hF.isDivisor) fun x => by simpa [le x] using abs_inf_sub_inf_le_abs (χ x) (F x) (c x)) near
  exact ⟨_, hF', near, (h _ (hF.inf hc) inf_le_right).mono
    (by linarith [neg_le_of_abs_le (abs_deg_sub_le hχ.integrable hF'.integrable)])⟩

theorem of_short (short : ∀ η > 0, ∃ θ > 0, ∀ c, Weil.IsTest c → 0 ≤ c → (∀ v, c v ≠ 0 → |v| ≤ θ) →
    ∀ χ, IsBump χ → χ ≤ base c → ThinHeight S χ (deg χ + η * Weil.deg c)) (hχ : IsBump χ) : ThinHeight S χ (wt χ) := by
  refine of_approx hS hχ.isDivisor fun ε pos => ⟨χ, hχ.isDivisor, by simpa using pos.le, ?_⟩
  obtain ⟨R, -, lives⟩ := hχ.exists_livesNear
  obtain ⟨τ, hτ, top⟩ := hχ.exists_le
  obtain ⟨η, hη, rfl⟩ : ∃ η > 0, 4 * τ * η * exp (R + 1) = ε := ⟨ε / (4 * τ * exp (R + 1)), by positivity, by field_simp⟩
  obtain ⟨θ, hθ, short⟩ := short η hη
  let f : ContDiffBump (0 : ℝ) := ⟨θ / 2, θ, half_pos hθ, half_lt_self hθ⟩
  have test : Weil.IsTest (τ • ⇑f) := .smul ⟨f.contDiff, f.hasCompactSupport⟩ τ
  have nn : 0 ≤ τ • ⇑f := smul_nonneg hτ.le fun _ => f.nonneg
  have degree : Weil.deg f ≤ 2 * θ := (f.integral_le_measure_closedBall volume).trans_eq (Real.volume_real_closedBall hθ.le)
  replace short := short _ test nn fun v hv => not_lt.1 fun lt => hv (by
    simp [f.zero_of_le_dist (x := v) (by simpa using lt.le)])
  let D (I : Set ℝ) : Pt K → ℝ := (Pt.u ⁻¹' I).indicator χ
  have hD {I} (hI : MeasurableSet I) : IsDivisor (D I) := hχ.isDivisor.indicator (Pt.continuous_u.measurable hI)
  have int {I} (hI : MeasurableSet I) : Integrable fun x => x.freq * D I x :=
    integrable_continuous_mul Pt.continuous_frequency (hD hI).integrable (hχ.hasCompactSupport.mono (by simp [D]))
  have piece (v : ℝ) : ThinHeight S (D (Ico v (v + θ / 2))) (wt (D (Ico v (v + θ / 2))) + 2 * τ * η * θ * exp v) := by
    have div := hD (I := Ico v (v + θ / 2)) measurableSet_Ico
    have := (of_bumps hS (isBump_base nn test.continuous test.hasCompactSupport) short (div.left (.central v)⁻¹) fun x =>
      indicator_apply_le' (fun hx => ?_) fun _ => nn _).translate v
    · rw [left_left, mul_inv_cancel, left_one, deg_left, Weil.deg_smul] at this
      have le : _ ≤ wt _ := div.le_integral_mul (a := exp v) (int measurableSet_Ico)
        fun x hx => exp_le_exp.2 (mem_of_indicator_ne_zero hx.ne').1
      exact this.mono (by linarith [mul_le_mul_of_nonneg_left degree (show 0 ≤ exp v * η * τ by positivity)])
    · have hx : 0 ≤ x.u ∧ x.u < θ / 2 := by simpa using hx
      simpa [f.one_of_mem_closedBall (x := x.u) (by simpa [abs_of_nonneg hx.1] using hx.2.le)] using top _
  have all (m : ℕ) : ∀ v ≤ -R + m * (θ / 2), ThinHeight S (D (Iio v)) (wt (D (Iio v)) + 4 * τ * η * exp v) := by
    induction m with
    | zero =>
      intro v hv
      rw [show D (Iio v) = 0 from funext fun x => indicator_apply_eq_zero.2 fun (hx : x.u < v) =>
        lives.eq_zero (lt_abs.2 (.inr (by push_cast at hv; linarith))), wt_zero]
      exact (zero hS).mono (by positivity)
    | succ m ih =>
      intro w hw
      obtain ⟨v, rfl⟩ : ∃ v, w = v + θ / 2 := ⟨w - θ / 2, by ring⟩
      have := sup hS (hD measurableSet_Iio) (hD measurableSet_Ico) (ih v (by push_cast at hw; linarith)) (piece v)
      have both : D (Iio v) ⊔ D (Ico v (v + θ / 2)) = D (Iio (v + θ / 2)) ∧
          D (Iio (v + θ / 2)) = D (Iio v) + D (Ico v (v + θ / 2)) := by
        constructor <;> ext x <;> have := hχ.apply_nonneg x <;>
          simp only [D, Pi.sup_apply, Pi.add_apply, indicator, mem_preimage, mem_Iio, mem_Ico] <;>
          clear * - this hθ <;> grind
      refine (both.1 ▸ this).mono ?_
      rw [both.2, wt_add (int measurableSet_Iio) (int measurableSet_Ico), exp_add]
      linarith [mul_le_mul_of_nonneg_left (add_one_le_exp (θ / 2)) (show 0 ≤ τ * η * exp v by positivity)]
  obtain ⟨m, hm⟩ := exists_nat_ge ((2 * R + 1) / (θ / 2))
  have := all m (R + 1) (by linarith [(div_le_iff₀ (half_pos hθ)).1 hm])
  rwa [show D (Iio (R + 1)) = χ from indicator_eq_self.2 fun x hx =>
    show x.u < R + 1 by linarith [le_of_abs_le (lives x hx)]] at this

end ThinHeight

end FontaineMazurTheory.Cover.Sheet
