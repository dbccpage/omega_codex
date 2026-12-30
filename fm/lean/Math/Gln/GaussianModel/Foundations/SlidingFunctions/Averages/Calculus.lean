import Gln.GaussianModel.Foundations.SlidingFunctions.Averages.Flatness
import Gln.GaussianModel.Foundations.SlidingFunctions.Averages.Weights

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Averages
open GaussianFoundations.Flag GaussianFoundations.Motives MeasureTheory Set Filter Topology Real
open Motives.Averages (gain)
open Integers (PrimePlace placesOver)
open scoped ENNReal
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} (T : Frobenius D Z) {w : Nat.Primes →₀ ℝ}

theorem cost_convexFunctional_average_le_lintegral {s φ κ} {m m' : PrimePlace L → L.SubspaceFlag} (h : Loaded w s m) (k : BddFlags m') (y : IsYoung φ) (b : BddReal κ) (p : ∀ ω, 0 ≤ κ ω)
    (l : ∫ ω, κ ω ∂loads D w ≤ 1) : cost φ (average D w s fun ω => κ ω • m ω) (average D w s fun ω => κ ω • m' ω) ≤
      ∫⁻ ω, .ofReal (κ ω) * cost φ (m ω) (m' ω) ∂loads D w := by
  have key {m m' : PrimePlace L → L.SubspaceFlag} (j : BddFlags m) (k : BddFlags m') {φ} (y : IsYoung φ) :
      ∫⁻ c, .ofReal (excess (average D w s fun ω => κ ω • m ω) (average D w s fun ω => κ ω • m' ω) c) ∂y.upper ≤
        ∫⁻ ω, .ofReal (κ ω) * ∫⁻ c, .ofReal (excess (m ω) (m' ω) c) ∂y.upper ∂loads D w := by
    simp only [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← ENNReal.ofReal_mul (p _)]
    rw [lintegral_lintegral_swap (Measurable.aemeasurable (by unfold Function.uncurry; fun_prop))]
    refine lintegral_mono_ae (y.ae_nonneg.mono fun c n => ?_)
    rw [← ofReal_integral_eq_lintegral_ofReal (BddReal.integrable (by fun_prop)) (.of_forall fun _ => mul_nonneg (p _) (by simp))]
    simp only [← excess_smul _ _ _ (p _)]
    exact ENNReal.ofReal_le_ofReal ((antitone_excess _ _ ((integral_mul_const ..).trans_le (mul_le_of_le_one_left n l))).trans
      (excess_le D (h.of_marks (j.smul b)) (k.smul b) (b.mul (.const c))))
  simp only [y.cost_meanDeviation_eq_lintegral_excess, mul_add]
  exact (add_le_add (key h.marks k y) (key k h.marks y.neg)).trans (le_lintegral_add ..)

variable {m m' : Z → L.SubspaceFlag} {f g κ : Z → ℝ} {z : Z} {P : Z → Prop}

theorem avg_eq (h : Marked m) (t z) (n : ∀ p, 0 ≤ w p) (e : ∀ ω, m (T.θ ω * z⁻¹) ≠ 0 → w ω.1 = log ω.1 / ω.1) :
    T.avg m t z = average D w (exp (Z.pos z - t)) fun ω => m (T.θ ω * z⁻¹) := by
  classical
  obtain ⟨ξ, l⟩ := h.support
  have f : {p | ∃ v, m (T.θ (p, v) * z⁻¹) ≠ 0}.Finite := (eventually_cofinite.1 (Integers.tendsto_log_prime.eventually_gt_atTop (ξ + Z.pos z))).subset
    fun p ⟨v, n⟩ => (sub_le_iff_le_add.1 (T.pos_θ_mul_inv z (p, v) ▸ le_of_abs_le (l _ n))).not_gt
  rw [Frobenius.avg, weighted, markedLoads, dite_eq_left f]
  refine congr_loads D ⟨n, exp_pos _, by fun_prop⟩ (fun p => ?_) fun ω x => ?_ <;> rw [Finsupp.indicator_apply]
  · split_ifs; exacts [(Integers.weight_pos p).le, le_rfl]
  · rw [dite_eq_left (f.mem_toFinset.2 ⟨_, x⟩), e ω x]

structure Sees (z : Z) (w : Nat.Primes →₀ ℝ) (P : Z → Prop) : Prop where
  nonneg (p) : 0 ≤ w p
  eq (ω) : P (T.θ ω * z⁻¹) ∨ w ω.1 = log ω.1 / ω.1
  integral {F : PrimePlace L → ℝ} : (∀ ω, P (T.θ ω * z⁻¹) → F ω = 0) → ∫ ω, F ω ∂weights D = ∫ ω, F ω ∂loads D w

theorem exists_sees (h : Confined f) (k : Confined g) (z) : ∃ w, Sees T z w fun ζ => f ζ = 0 ∧ g ζ = 0 := by
  obtain ⟨a, h⟩ := h.support
  obtain ⟨b, k⟩ := k.support
  have l (ω : PrimePlace L) (n : log ω.1 ∉ Ico 0 (0 + (max a b + Z.pos z + 1))) : f (T.θ ω * z⁻¹) = 0 ∧ g (T.θ ω * z⁻¹) = 0 := by
    have := T.pos_θ_mul_inv z ω; have := Integers.log_prime_pos ω.1; grind
  refine ⟨Marks.weights (max a b + Z.pos z + 1) 0, Marks.weights_nonneg _ _,
    fun ω => (em' _).imp (l ω) fun i => Marks.weights_apply.trans (ite_eq_left i), fun e => ?_⟩
  rw [← window_eq_loads, window_eq_restrict]; exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun ω n => e ω (l ω n)).symm

namespace Sees
variable {T} (s : Sees T z w P)
include s

theorem loaded (h : BddFlags m) (t) : Loaded w (exp (Z.pos z - t)) fun ω => m (T.θ ω * z⁻¹) := ⟨s.nonneg, exp_pos _, by fun_prop⟩

theorem avg (h : Marked m) (e : ∀ ζ, P ζ → m ζ = 0 := by simp +contextual) {t} :
    T.avg m t z = average D w (exp (Z.pos z - t)) fun ω => m (T.θ ω * z⁻¹) := avg_eq T h t z s.nonneg fun ω n => (s.eq ω).resolve_left (mt (e _) n)

theorem total (f : Z → ℝ) (e : ∀ ζ, P ζ → f ζ = 0 := by simp +contextual) : T.total f z = ∫ ω, f (T.θ ω * z⁻¹) ∂loads D w := s.integral fun _ => e _

theorem resp (m : Z → L.SubspaceFlag) (e : ∀ ζ, P ζ → m ζ = 0 := by simp +contextual) {t} : T.resp m t z = gain D w (exp (Z.pos z - t)) fun ω => m (T.θ ω * z⁻¹) :=
  funext fun y => (s.integral fun _ p => by simp [e _ p]).trans <| integral_congr_ae <| .of_forall fun ω => by
    obtain p | p := s.eq ω
    · simp [e _ p]
    · simp only [markOrder, PrimeDivisors.thick, p, exp_sub _ (log _), exp_log (Integers.prime_pos _)]; congr 1; ring

end Sees

theorem avg_smul (h : Marked m) (t z) {c : ℝ} (p : 0 < c) : T.avg (fun ζ => c • m ζ) t z = c • T.avg m (t - log c) z := by
  obtain ⟨w, s⟩ := exists_sees T h.norm .zero z
  have k := h.smul (.const c)
  have e : exp (Z.pos z - (t - log c)) = c * exp (Z.pos z - t) := by rw [← sub_add, exp_add, exp_log p, mul_comm]
  rw [s.avg h, s.avg k, smul_eq_smul D (s.loaded h.1 (t - log c)) (s.loaded k.1 t) fun ω => ?_, e, mul_div_cancel_right₀ _ (exp_ne_zero _)]
  rw [Flag.smul_smul _ (mul_nonneg (exp_nonneg _) (s.nonneg _)) p.le, e]; ring_nf

theorem norm_avg_le (h : Marked m) (t z) : ‖T.avg m t z‖ ≤ T.total (‖m ·‖) z := by
  obtain ⟨w, s⟩ := exists_sees T h.norm .zero z
  rw [s.avg h, s.total _]; exact norm_le D (s.loaded h.1 t)

theorem avg_eq_zero (h : Marked m) (t) (l : T.total (‖m ·‖) z ≤ 0) : T.avg m t z = 0 :=
  Flag.norm_eq_zero.1 (le_antisymm ((norm_avg_le T h t z).trans l) (by simp))

theorem d2_avg_le (h : Marked m) (h' : Marked m') (t z) : d2 (T.avg m t z) (T.avg m' t z) ≤ T.total (fun ζ => d2 (m ζ) (m' ζ)) z := by
  obtain ⟨w, s⟩ := exists_sees T h.norm h'.norm z
  rw [s.avg h, s.avg h', s.total _]; exact d2_le D (s.loaded h.1 t) (by fun_prop)

theorem d2_avg_unit (h : Marked m) (t t' z) : d2 (T.avg m t z) (T.avg m t' z) ≤ 2 * |t - t'| * T.total (‖m ·‖) z := by
  wlog l : t' ≤ t generalizing t t'
  · rw [d2_comm, abs_sub_comm]; exact this _ _ (by linarith)
  have e (y : L.SubspaceFlag) : d2 (exp (t' - t) • y) y ≤ |t - t'| * ‖y‖ := by
    nth_rw 2 [← Flag.one_smul y]
    rw [d2_smul_smul _ (exp_nonneg _) zero_le_one, abs_of_nonpos (by simpa), abs_of_nonneg (by simpa)]
    exact mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp (t' - t)]) (by simp)
  have k := h.smul (.const (exp (t' - t)))
  have a := (d2_avg_le T k h t' z).trans (T.total_mono (k.d2 h) (h.norm.mul_left (.const _)) (fun _ => e _) z)
  rw [avg_smul T h _ _ (exp_pos _), log_exp, sub_sub_cancel, T.total_const_mul] at a
  grw [d2_triangle _ (exp (t' - t) • T.avg m t z), a, d2_comm, e, norm_avg_le T h]; linarith

theorem d2_avg_move (h : Marked m) (h' : Marked m') (t t' z z') : d2 (T.avg m t z) (T.avg m' t' z') ≤
    (∫ ω, d2 (m (T.θ ω * z⁻¹)) (m' (T.θ ω * z'⁻¹)) ∂weights D) + 2 * |Z.pos z - t - (Z.pos z' - t')| * T.total (‖m ·‖) z := by
  have := (d2_triangle ..).trans (add_le_add (d2_avg_unit T h t _ z) (d2_avg_le T h (h'.translate (z * z'⁻¹)) (t' + Z.pos (z * z'⁻¹)) z))
  rw [T.avg_translate, add_comm (_ * _), abs_sub_comm] at this
  convert this using 2 <;> simp [Frobenius.total, mul_assoc]; ring_nf; simp

theorem lipschitz_avg : ∃ C > 0, ∀ (m : Z → L.SubspaceFlag) (B ξ : ℝ) (J : Finset ℝ), Marked m → (∀ ζ, ‖m ζ‖ ≤ B) → (∀ a ∈ J, ξ ≤ a) →
    (∀ ζ, ∀ r ≥ 0, (∀ a ∈ J, a ∉ Icc (Z.pos ζ) (Z.pos ζ + r)) → m (ζ * Z.real r) = m ζ) → ∀ t z, ∀ r ≥ 0,
      d2 (T.avg m t z) (T.avg m t (z * Z.real r)) ≤ 2 * B * J.card * (r + C * exp (-(Z.pos z + ξ) / 4)) + 2 * r * T.total (‖m ·‖) z := by
  refine (weights_interval D).imp fun C ⟨p, W⟩ => ⟨p, fun m B ξ J h b l e t z r n => (d2_avg_move T h h ..).trans (add_le_add ?_ (by simp [abs_of_nonneg n]))⟩
  have q : 0 ≤ 2 * B := by linarith [b 1, (m 1).norm_nonneg]
  let S a := {ω : PrimePlace L | log ω.1 ∈ Icc (Z.pos z + a) (Z.pos z + a + r)}
  have s (a) : MeasurableSet (S a) := measurableSet_prime (log · ∈ _)
  have i (a) : Integrable ((S a).indicator fun _ => 2 * B) (weights D) := (integrableOn_const (weights_ne_top fun _ h => h.2)).integrable_indicator (s a)
  refine (integral_mono_of_nonneg (.of_forall fun _ => d2_nonneg ..) (integrable_finsetSum J fun a _ => i a) (.of_forall fun ω => ?_)).trans ?_
  · have o (a) (_ : a ∈ J) : 0 ≤ (S a).indicator (fun _ => 2 * B) ω := indicator_nonneg (fun _ _ => q) ω
    by_cases x : ∃ a ∈ J, ω ∈ S a
    · obtain ⟨a, j, x⟩ := x
      exact le_trans (by dsimp only; grw [indicator_of_mem x, d2_le_norm_add, b, b]; linarith) (Finset.single_le_sum o j)
    · refine le_trans ?_ (Finset.sum_nonneg o)
      dsimp only
      rw [← e (_ * (z * _)⁻¹) r n fun a j k => x ⟨a, j, by simp only [T.pos_θ_mul_inv] at k; simp [S] at k ⊢; grind⟩, ← Z.real_comm r z]; simp [mul_assoc]
  rw [integral_finsetSum _ fun a _ => i a, mul_right_comm, ← nsmul_eq_mul']
  refine Finset.sum_le_card_nsmul _ _ _ fun a j => ?_
  rw [integral_indicator_const _ (s a), smul_eq_mul, mul_comm]
  refine mul_le_mul_of_nonneg_left (le_trans (b := r + C * exp (-(Z.pos z + a) / 4)) ?_ (by grw [← l a j])) q
  linarith [le_of_abs_le (W (Z.pos z + a) (Z.pos z + a + r) _ (by simpa) Ioo_subset_Icc_self le_rfl)]

theorem lintegral_avg_le {φ B} {Λ : ℝ} (h : BddFlags m) (k : Confined κ) (t z) (p : ∀ ζ, 0 ≤ κ ζ) (y : IsYoung φ) (l : T.total κ z ≤ Λ)
    (b : ∀ ζ, ∫⁻ x, .ofReal (φ (Λ * x)) ∂(m ζ).law ≤ B) : ∫⁻ x, .ofReal (φ x) ∂(T.avg (fun ζ => κ ζ • m ζ) t z).law ≤ B := by
  have c := y.continuous.measurable
  rw [← cost_differenceMean_zero _ c]
  obtain rfl | q := ((T.total_nonneg p z).trans l).eq_or_lt
  · obtain ⟨C, n⟩ := h.bounded
    have := T.total_mono (k.marked h).norm (k.mul (.const C)) (fun ζ => (Flag.norm_smul _ (p ζ)).trans_le (mul_le_mul_of_nonneg_left (n ζ) (p ζ))) z
    rw [T.total_mul_const, l.antisymm (T.total_nonneg p z), zero_mul] at this
    simp [avg_eq_zero T (k.marked h) t this, y.cost_diffMean_self]
  obtain ⟨w, s⟩ := exists_sees T k .zero z
  have n (ω) := div_nonneg (p (T.θ ω * z⁻¹)) q.le
  rw [s.total _, ← div_le_one q, ← integral_div] at l
  have a := cost_convexFunctional_average_le_lintegral (s.loaded (h.smul (.const Λ)) t) (.const 0) y (by fun_prop) n l
  simp only [Flag.smul_smul _ (n _) q.le, div_mul_cancel₀ _ q.ne', Flag.smul_zero] at a
  rw [← s.avg .zero, avg_eq_zero T .zero t (by simp), ← s.avg (k.marked h)] at a
  refine a.trans ((lintegral_mono fun ω => mul_le_mul_right ((?_ : _ = _).trans_le (b (T.θ ω * z⁻¹))) _).trans ?_)
  · rw [← Flag.smul_zero Λ, cost_differenceMean_smul _ _ c q.le, cost_differenceMean_zero _ (by fun_prop)]
  · rw [lintegral_mul_const _ (by have := k.measurable; fun_prop), ← ofReal_integral_eq_lintegral_ofReal (BddReal.integrable (by fun_prop)) (.of_forall n)]
    exact mul_le_of_le_one_left' (by simpa)

theorem momentLE_avg {B ξ} (h : IsMarking B ξ m) (t z) : (T.avg m t z).MomentLE ((8 * ξ + 4) ^ 4 * B) := by
  have y : IsYoung (· ^ 4) := ⟨Even.convexOn_pow (by decide), by simp, fun _ => by positivity⟩
  obtain p | p := lt_or_ge ξ 0
  · rw [MomentLE, avg_eq_zero T h.marked t (by simp [fun ζ => of_not_not (mt (h.support (ζ := ζ)) (p.trans_le (abs_nonneg _)).not_ge)]),
      ← cost_differenceMean_zero _ (by fun_prop), y.cost_diffMean_self]; simp
  let κ := {ζ | |Z.pos ζ| ≤ ξ}.indicator fun _ => (1 : ℝ)
  have s (ζ) (n : κ ζ ≠ 0) : |Z.pos ζ| ≤ ξ := (mem_of_indicator_ne_zero n :)
  rw [show m = fun ζ => κ ζ • m ζ from funext fun ζ => by by_cases x : m ζ = 0; simp [x]; simp [κ, h.support x]]
  refine lintegral_avg_le T h.marked.1 ⟨(BddReal.const 1).indicator (measurableSet_le (by fun_prop) (by fun_prop)), ξ, s⟩ t z (indicator_nonneg (by simp)) y
    (T.total_le (B := 1) (fun ζ => by simp only [κ, indicator]; split_ifs <;> simp) p s z) fun ζ => ?_
  simp only [one_mul, mul_pow, ENNReal.ofReal_mul (y.nonneg _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact mul_le_mul_right (h.moment ζ) _

theorem avg_levels_mem_Icc (h : Marked m) (k : Confined κ) (t z) (l : ∀ ζ, (m ζ).LawSupportedIn (Icc (-κ ζ) (κ ζ))) :
    (T.avg m t z).LawSupportedIn (Icc (-T.total κ z) (T.total κ z)) := by
  have e (y : L.SubspaceFlag) (c) : y.LawSupportedIn (Icc (-c) c) ↔ excess 0 y c ≤ 0 ∧ excess y 0 c ≤ 0 := by
    simp only [RampLaws.lawSupportedIn_Icc_iff₄, excess_nonpos_iff, Flag.le_def, shift_apply, const_apply, Flag.zero_apply, sub_nonpos]
    exact and_congr_left' ((Equiv.subRight c).forall_congr (by simp)).symm
  obtain ⟨w, s⟩ := exists_sees T h.norm k z
  rw [e, ← avg_eq_zero T (z := z) .zero t (by simp), s.avg h, s.avg .zero, s.total _]
  exact ⟨(excess_le D (s.loaded (.const 0) t) (by fun_prop) (by fun_prop)).trans (integral_nonpos fun _ => ((e ..).1 (l _)).1),
    (excess_le D (s.loaded h.1 t) (.const 0) (by fun_prop)).trans (integral_nonpos fun _ => ((e ..).1 (l _)).2)⟩

end GaussianFoundations.SlidingFunctions.Averages
