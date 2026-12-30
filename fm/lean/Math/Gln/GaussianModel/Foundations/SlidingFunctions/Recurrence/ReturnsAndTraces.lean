import Gln.GaussianModel.Foundations.SlidingFunctions.Recurrence.ApproximateReturns
import Gln.GaussianModel.Foundations.SlidingFunctions.Digits.Scrambling.Defs
import Gln.GaussianModel.Foundations.Motives.FlagCodes.HighProbability

noncomputable section
namespace GaussianFoundations.SlidingFunctions.RecurrentFamily.Family
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Real Polynomial Set Matrix
open GaussianFoundations.Integers (PrimePlace placesOver log_prime_pos tendsto_log_prime)
variable {L : Lin} [World L] {ℓ r : ℕ} [hℓ : Fact ℓ.Prime] {R : Digits L ℓ} [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow}
  {T : Tower D Z} {c : Lead R} {M : Coefs ℓ} {β ε : ℝ} {Q : ℕ → ℤ[X]} (F : Family T c M)

structure Sees (a₀ a₁ : ℝ) : Prop where
  contains : ∀ᶠ n in atTop, ∀ (t) (p : Nat.Primes) (k : ℕ), M.Good p → High n (k * log p - 2) → ∀ᵐ v ∂placesOver D p, ∀ᶠ a in 𝓝[>] 0,
    3 / 4 ≤ response v a (F.X n t (Z.real (k * log p - 1))) (T.natural c M F.N n 0 0 (T.θ (p, v) ^ k))
  hides : ∀ n ≥ F.N + M.slack, ∀ t z v d σ a, |a| ∈ Icc a₀ a₁ → response v d (F.X n t z) (c.mark F.N n (M.form 0 σ) fun x => ↑(a * F.u x)) < 1 / 4

def Fixes (β t ξ : ℝ) (ω : PrimePlace L) (d : ℝ) : Prop :=
  moved R (level ξ) ω.2 d (F.X (level ξ) t (Z.real ξ)) (F.elt β (level ξ) (Z.real ξ * T.θ ω) - F.elt β (level ξ) (Z.real ξ)) ≤ 1 / 4

theorem _root_.GaussianFoundations.SlidingFunctions.RecurrentFamily.tendsto_power (p : Nat.Primes) : Tendsto (fun k : ℕ => k * log p - 1) atTop atTop :=
  tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const (log_prime_pos p))

variable [Averaging L] (S : M.RecurrenceHypothesis r β Q)
include S

theorem small_of_fixes (s : F.Sees (exp β * ε) (exp β * (r + r))) {p : Nat.Primes} (g : M.Good p) : ∀ᶠ k : ℕ in atTop, ∀ t, ∀ᵐ v ∂placesOver D p,
    ∀ d > 0, F.Fixes β t (k * log p - 1) (p, v) d → |angleSum β Q p (k + 1) - angleSum β Q p k| < ε := by
  have := F.B.top_pos; have := hℓ.out.pos
  obtain ⟨η, q, near⟩ := c.exists_d2_mark_le F.N (ε := 1 / 4 / (8 * F.B.top)) (by positivity)
  filter_upwards [(tendsto_power p).eventually ((tendsto_level.eventually s.contains).and (high_level_sub.and (F.ample.and
    (((tendsto_exp_div_pow_level ℓ β).mul_const (exp β * (exp (β * log p) + 1) * r)).eventually_le_const (u := η) (by simpa)))))] with k ⟨max, high, l, fine⟩ t
  filter_upwards [max t p k g (le_of_le_of_eq high (by ring)), ae_trace S T.toFrobenius g] with v max tr d pos fix
  have hk : k * log p = k * log p - 1 + 1 := by ring
  generalize k * log p - 1 = ξ at *
  unfold Fixes at fix
  generalize level ξ = n at *
  obtain ⟨a, max, m⟩ := (max.and (Ioo_mem_nhdsGT pos)).exists
  by_contra! big
  have hide := s.hides n l t (Z.real ξ) v a (T.galois (T.θ (p, v) ^ k)) (exp β * (angleSum β Q p (k + 1) - angleSum β Q p k)) (by
    rw [abs_mul, abs_exp]; exact ⟨by gcongr, by grw [abs_sub, abs_angleSum_le S g, abs_angleSum_le S g]⟩)
  refine max.not_gt ((BesselInequality.response_le_moved v a (R.gate (push 0 n (F.elt β n (Z.real ξ * T.θ (p, v)) - F.elt β n (Z.real ξ)))) ..).trans_lt ?_)
  grw [mul_le_mul ((rampDist_mono v _ _ m.1 m.2.le).trans fix) (T.norm_natural_le ..) (Flag.norm_nonneg _) (by simp),
    T.push_natural c (F.finitary.of_factors fun _ _ e => by simp [elt, e])]
  refine (add_lt_add_left ((sub_le_iff_le_add.1 (le_of_abs_le (abs_rampPairing_sub_right ..))).trans_lt (add_lt_add_of_le_of_lt
    (mul_le_mul (T.norm_box_le c F.B F.pos l .zero ..) (near (M.ample F.pos l ..) (F.finitary.of_factors fun _ _ e => by simp [elt, e])
      (F.finitary.of_factors fun _ _ e => by simp [e]) fun x => ?_) (d2_nonneg ..) (by positivity)) hide)) _).trans_eq (by field_simp; norm_num)
  simp only [Pi.sub_apply, elt, dotProduct_sub, dotProduct_smul, form_translate, map_mul, Box.map_real, one_mul, mul_one, Pi.zero_apply]
  rw [← map_mul, ← pow_succ, (tr _).1, (tr _).1, zsmul_eq_mul, zsmul_eq_mul, ← Int.cast_mul, ← Int.cast_mul, ← Int.cast_sub, fracPow_intCast, ← AddCircle.coe_add,
    dist_eq_norm, ← AddCircle.coe_sub]
  refine QuotientAddGroup.norm_mk_le_norm.trans (le_trans ?_ fine)
  have round (y : ℝ) : ∃ e, |e| ≤ 1 ∧ _root_.round y = y - e := ⟨_, (abs_sub_round y).trans (half_le_self zero_le_one), by simp⟩
  choose e le round using round
  simp only [Int.cast_sub, Int.cast_mul, fun k => (tr k).2, round, Nat.cast_succ, add_one_mul, hk, Z.pos_mul, Z.pos_real, T.pos_θ, mul_add β, exp_add, mul_one]
  calc _ = |exp (β * ξ) / ℓ ^ n * exp β * (e (ℓ ^ n * F.u x / exp (β * ξ)) * angleSum β Q p k -
        exp (β * log p) * e (ℓ ^ n * F.u x / (exp (β * ξ) * exp (β * log p))) * angleSum β Q p (k + 1))| := by rw [norm_eq_abs]; congr 1; field_simp; ring
    _ ≤ _ := by
      grw [abs_mul, abs_of_pos (by positivity), abs_sub, abs_mul, abs_mul, abs_mul, le, le, abs_angleSum_le S g, abs_angleSum_le S g, abs_exp]; apply le_of_eq; ring

variable [Ladder T c M]

theorem fixes_of_close : ∀ᶠ j in atTop, ∀ᶠ p : Nat.Primes in cofinite, ∀ᶠ ξ in atTop, ∀ t, placesOver D p {v | ¬(
    rampDist v (exp (ξ - t) * 2⁻¹ * D.ord p v) (F.A β j t (Z.real ξ)) (F.A β j t (Z.real ξ * T.θ (p, v))) < 1 / 8 →
      F.Fixes β t ξ (p, v) (exp (ξ - t) * 2⁻¹ * D.ord p v))} ≤ .ofReal 2⁻¹ := by
  obtain ⟨h, q, cross⟩ := F.crosses (1 / 64) (by simp)
  filter_upwards [F.ladder (ε := 1 / 128) (by simp) (h := 2⁻¹) (by simp)] with j lad
  filter_upwards [eventually_good M, (tendsto_log_prime.const_mul_atTop q).eventually_ge_atTop 2⁻¹] with p g deep
  filter_upwards [lad p g, tendsto_level.eventually cross, high_level, F.ample, F.near_A S 0 (ε := 1 / 32) (by simp),
    F.rampDist_A_le S (log p) (ε := 1 / 32) (by simp)] with ξ lad cross high l zero one t
  obtain ⟨η, i, mean, lad⟩ := lad t
  have i' := F.integrable_dist l h (ξ - t) t (Z.real ξ) p 1
  have cross := cross t (Z.real ξ) (by simpa) p g 1
  rw [Z.pos_real] at cross
  refine Arms.markov (ε := 1 / 16) (i'.add (i.const_mul 2)) (by simp) (by rw [integral_add' i' (i.const_mul 2), integral_const_mul]; linarith) ?_
  filter_upwards [lad, ae_ord_pos D p] with v ⟨nonneg, lad⟩ o
  refine ⟨add_nonneg (rampDist_nonneg ..) (by positivity), fun small close => ?_⟩
  obtain ⟨δ, s, e⟩ := F.exists_shift l (F.elt_finitary β (level ξ) (Z.real ξ * T.θ (p, v)))
  have one := (one t (Z.real ξ) (Z.real ξ * T.θ (p, v)) v (exp (ξ - t) * 2⁻¹ * D.ord p v) (by simp [T.pos_θ])).trans
    (add_le_add_left (rampDist_mono v (b := D.thick h (ξ - t) (p, v)) _ _ (by positivity) (by grw [PrimeDivisors.thick, deep, mul_comm (exp _)])) _)
  have down := (lad _ le_rfl s (F.real (exp (β * Z.pos (Z.real ξ * T.θ (p, v)))) (Z.real ξ * T.θ (p, v))) (Z.real ξ) (Z.real ξ * T.θ (p, v)) (by simp) (by simp [T.pos_θ])).1
  have up := (lad _ le_rfl s (F.real (exp (β * Z.pos (Z.real ξ))) (Z.real ξ)) (Z.real ξ) (Z.real ξ) (by simp) (by simp)).2 rfl
  simp only [← e, Pi.add_apply, pow_one] at up down small
  rw [Fixes, moved_sub _ _ _ _ _ (F.elt_finitary ..) (F.elt_finitary ..)]
  rw [rampDist_comm] at close
  refine (rampDist_triangle ..).trans ((add_le_add up ((rampDist_le_l2Dist ..).trans ((d2_comm ..).trans_le (zero t _ (by simp))))).trans ?_)
  linarith [(rampDist_triangle ..).trans (add_le_add down close.le)]

theorem visible (s : F.Sees (exp β * ε) (exp β * (r + r))) : ∀ᶠ j in atTop, ∀ᶠ p : Nat.Primes in cofinite,
    (∀ᵐ v ∂placesOver D p, T.galois (T.θ (p, v)) ∈ M.level j) → ∀ᶠ k : ℕ in atTop, ∀ t, ∀ Δ ≥ exp (k * log p - 1 - t) * 2⁻¹,
      2⁻¹ < (placesOver D p).real {v | rampDist v (Δ * D.ord p v) (F.A β j t (Z.real (k * log p - 1))) (F.A β j t (Z.real (k * log p - 1 + log p))) < 1 / 8} →
        |angleSum β Q p (k + 1) - angleSum β Q p k| < ε := by
  filter_upwards [F.fixes_of_close S, eventually_ge_atTop F.B.a] with j h l
  filter_upwards [h, eventually_good M] with p h g split
  filter_upwards [(tendsto_power p).eventually h, F.small_of_fixes S s g] with k h small t Δ deep often
  refine by_contra fun n => often.not_ge (ENNReal.toReal_le_of_le_ofReal (by simp) (le_trans (measure_mono_ae ?_) (h t)))
  filter_upwards [split, small t, ae_ord_pos D p] with v m small o (close : _ < _) fix
  rw [F.A_mul l m, T.pos_θ] at fix
  exact n (small _ (by positivity) (fix ((rampDist_mono v _ _ (by positivity) (by grw [deep])).trans_lt close)))

end GaussianFoundations.SlidingFunctions.RecurrentFamily.Family
