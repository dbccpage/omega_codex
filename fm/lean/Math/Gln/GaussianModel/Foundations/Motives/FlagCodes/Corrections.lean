import Gln.GaussianModel.Foundations.Motives.FlagCodes.HighProbability
import Gln.GaussianModel.Foundations.Motives.Averages.Basic
import Gln.GaussianModel.Foundations.Motives.FlagGeometry.Height
import Gln.GaussianModel.Foundations.Motives.FlagGeometry.Completeness

noncomputable section
namespace GaussianFoundations.Motives.Arms
open Filter Topology MeasureTheory Set GaussianFoundations.Flag Real
open Integers (PrimePlace placesOver window most primesIn window_apply weight_pos most_iff)
variable {L : Lin} [World L] {y z R : L.SubspaceFlag} {ε h : ℝ} {I : Type*}

structure Ladder (L : Lin) [World L] (S : Set Site) where
  (R R' : ℕ → L.SubspaceFlag)
  neutral (a) : (R a).In (Neutral ·) ∧ (R' a).In (Neutral ·)
  on (a) : (R a).In (On S ·) ∧ (R' a).In (On S ·)

theorem height_add_neutral (n : R.In (Neutral ·)) : (y + R).height ≤ y.height := by simpa [height_eq_zero.2 n] using height_add_le y R

namespace Ladder
variable {S : Set Site} (K : Ladder L S) (s : List ℕ)

def descend (y : L.SubspaceFlag) : L.SubspaceFlag := s.foldr (fun a y => y + K.R a + K.R' a) y

@[simp] theorem descend_nil : K.descend [] y = y := rfl
@[simp] theorem descend_cons (a) : K.descend (a :: s) y = K.descend s y + K.R a + K.R' a := rfl

theorem d2_descend (y z) : d2 (K.descend s y) (K.descend s z) ≤ d2 y z := by
  induction s with
  | nil => rfl
  | cons a s h => simp only [descend_cons]; grw [d2_add_add_le, d2_add_add_le]; simpa

theorem height_descend (y) : (K.descend s y).height ≤ y.height := by
  induction s with
  | nil => rfl
  | cons a s h => exact (height_add_neutral (K.neutral a).2).trans ((height_add_neutral (K.neutral a).1).trans h)

theorem on_descend (o : y.In (On S ·)) : (K.descend s y).In (On S ·) := by
  induction s with
  | nil => exact o
  | cons a s h => exact (h.add (K.on a).1 (isLat_class _) (On.closed S _)).add (K.on a).2 (isLat_class _) (On.closed S _)

def Corrects (A C : ℕ → I → L.SubspaceFlag) : Prop := ∀ ε > 0, ∀ᶠ l in atTop, ∀ a ≤ l, ∀ i, d2 (K.descend (List.Ico a l) (A l i)) (C a i) ≤ ε

theorem exists_corrected {A : ℕ → L.SubspaceFlag} {e : ℕ → ℝ} (t : Tendsto e atTop (𝓝 0)) {n : ℕ}
    (h : ∀ a ≥ n, d2 (A (a + 1) + K.R a + K.R' a) (A a) + e (a + 1) ≤ e a) (a) :
    ∃ C, ∀ l ≥ n, a ≤ l → d2 (K.descend (List.Ico a l) (A l)) C ≤ e l := by
  have key l (p : n ≤ l) (q : a ≤ l) : ∀ m ≥ l, d2 (K.descend (List.Ico a m) (A m)) (K.descend (List.Ico a l) (A l)) ≤ e l - e m := by
    refine Nat.le_induction (by simp) fun m k i => ?_
    rw [List.Ico.succ_top (q.trans k), descend, List.foldr_append]
    exact (d2_triangle _ _ _).trans ((add_le_add (K.d2_descend _ (A (m + 1) + K.R m + K.R' m) _) i).trans (by linarith [h m (p.trans k)]))
  obtain ⟨C, c⟩ := exists_converges (y := fun l => K.descend (List.Ico a l) (A l)) fun ε p => by
    obtain ⟨N, c⟩ := Metric.cauchySeq_iff.1 t.cauchySeq ε p
    exact ⟨N + n + a, fun m k => (key _ (by omega) (by omega) m k).trans_lt (lt_of_abs_lt (c _ (by omega) m (by omega)))⟩
  refine ⟨C, fun l p q => ?_⟩
  simpa [d2_comm] using le_of_tendsto_of_tendsto (c.d2 (.const _)) (t.const_sub (e l)) (eventually_atTop.2 ⟨l, key l p q⟩)

namespace Corrects
variable {K} {A C : ℕ → I → L.SubspaceFlag} (c : K.Corrects A C) (a : ℕ) {i : I}
include c

theorem uniformly : TendstoUniformly (fun l i => Sq.mk (K.descend (List.Ico a l) (A l i))) (fun i => ⟨C a i⟩) atTop :=
  Metric.tendstoUniformly_iff.2 fun ε e => ((c _ (half_pos e)).and (eventually_ge_atTop a)).mono fun _ h i =>
    (d2_comm ..).trans_lt ((h.1 a h.2 i).trans_lt (half_lt_self e))

theorem converges (i) : Converges (fun l => K.descend (List.Ico a l) (A l i)) atTop (C a i) := converges_iff.2 ((c.uniformly a).tendsto_at i)

theorem height_le {H} (h : ∀ l, (A l i).height ≤ H) : (C a i).height ≤ H :=
  height_le_of_tendsto (c.converges a i).tendsto (.of_forall fun l => (K.height_descend ..).trans (h l))

theorem on (h : ∀ l, (A l i).In (On S ·)) : (C a i).In (On S ·) := (c.converges a i).isIn (On.closed S _) (.of_forall fun l => K.on_descend _ (h l))

theorem uniformContinuous {f : ℝ → I} (h : ∀ l, UniformContinuous fun x => Sq.mk (A l (f x))) : UniformContinuous fun x => Sq.mk (C a (f x)) :=
  ((c.uniformly a).comp f).uniformContinuous (.of_forall fun l =>
    (LipschitzWith.mk_one (f := fun y : Sq _ => Sq.mk (K.descend (List.Ico a l) y.1)) fun _ _ => K.d2_descend ..).uniformContinuous.comp (h l))

theorem continuous {f : ℝ → I} (h : ∀ l, Continuous fun x => Sq.mk (A l (f x))) : Continuous fun x => Sq.mk (C a (f x)) :=
  ((c.uniformly a).comp f).continuous (.of_forall fun l =>
    (LipschitzWith.mk_one (f := fun y : Sq _ => Sq.mk (K.descend (List.Ico a l) y.1)) fun _ _ => K.d2_descend ..).continuous.comp (h l))

end Corrects
end Ladder

variable [Sheaves L] [Places L] [Averages L] {D : PrimeDivisors L Nat.Primes}

theorem exists_atypical (D : PrimeDivisors L Nat.Primes) (n : R.In (Neutral ·)) (e : 0 < ε) : ∃ C ≥ 0, ∀ y : L.SubspaceFlag, y.height ≠ ⊤ → ∀ Δ : Nat.Primes → ℝ, (∀ p, 0 < Δ p) →
    ∀ s : Finset _, ∑ p ∈ s, Δ p * (placesOver D p).real {v | ¬response v (Δ p * D.ord p v) y R - pair y R ≤ ε} ≤ C * y.height.toReal := by
  obtain ⟨η, q, small⟩ := exists_pos_mul_lt e (‖R‖ ^ 2)
  refine ⟨2 / (ε * η), by positivity, fun y f Δ d s => ?_⟩
  let w : Nat.Primes →₀ ℝ := .indicator s fun p _ => Δ p
  have a : Avg D w η fun _ => R := ⟨fun p => by classical simp only [w, Finsupp.indicator_apply]; split_ifs <;> simp [(d p).le], q, .const _⟩
  have le := a.integral_neutral_le n f
  have i := (a.integrable y).sub (integrable_const (pair y R))
  have sum := integral_loads a.nonneg (Finsupp.support_indicator_subset ..) i
  rw [integral_sub' (a.integrable y) (integrable_const _), integral_const, loads_real_univ a.nonneg, smul_eq_mul] at sum
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (sum.ge.trans (by rw [Flag.pair_comm]; linarith : _ ≤ y.height.toReal / η)) (by positivity : 0 ≤ 2 / ε)).trans_eq (by field_simp))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun p m => ?_
  have hw : w p = Δ p := Finsupp.indicator_of_mem m _
  have nn v := sub_nonneg.2 ((Flag.pair_comm ..).trans_le (pair_le_rampPairing v (markOrder D w η (p, v)) R y))
  rw [mul_left_comm]
  refine mul_le_mul hw.ge (ENNReal.toReal_le_of_le_ofReal (mul_nonneg (by positivity) (integral_nonneg nn)) ?_) measureReal_nonneg (a.nonneg p)
  refine markov (integrable_loads.1 i p (hw ▸ d p)) (half_pos e) (by field_simp; rfl) ((ae_ord_pos D p).mono fun v o => ⟨nn v, fun l => ?_⟩)
  simp only [Pi.sub_apply, markOrder, hw, mul_assoc] at l
  linarith [rampPairing_exchange v y R (mul_pos (d p) o) q]

variable (D) in
abbrev lowOrder (h : ℝ) (ω : PrimePlace L) : ℝ := h * (log ω.1 / ω.1) * D.ord ω.1 ω.2

theorem most_upper (n : R.In (Neutral ·)) (e : 0 < ε) (p : 0 < h) (f : y.height ≠ ⊤) : ∀ᶠ ω in most D, response ω.2 (lowOrder D h ω) y R - pair y R ≤ ε := by
  obtain ⟨C, -, l⟩ := exists_atypical D n e
  have d q := mul_pos p (weight_pos q)
  have s := summable_of_sum_le (fun q => mul_nonneg (d q).le measureReal_nonneg) (l y f _ d)
  refine most_iff.1 fun ι => ?_
  have t {g : Nat.Primes → ℝ} (s : Summable g) : Tendsto (fun P => ∑ q ∈ primesIn ι P, g q) atTop (𝓝 0) := fun U u => by
    obtain ⟨T, k⟩ := s.vanishing u
    exact (Integers.eventually_primesIn T.eventually_cofinite_notMem ι).mono fun P h => k _ (Finset.disjoint_left.2 h)
  refine ENNReal.ofReal_zero ▸ (ENNReal.tendsto_ofReal (t (s.mul_left h⁻¹))).congr fun P => ?_
  rw [window_apply, ENNReal.ofReal_sum_of_nonneg fun q _ => by have := d q; positivity]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← mul_assoc, inv_mul_cancel_left₀ p.ne', ENNReal.ofReal_mul (weight_pos q).le, ofReal_measureReal]; rfl

theorem most_lower (n : R.In (Neutral ·)) (e : 0 < ε) (p : 0 < h) {Y : ℝ → L.SubspaceFlag} (f : ∀ ξ, (Y ξ).height ≤ .ofReal (exp ξ)) (ξ : ℝ) :
    ∀ᶠ ω in most D, response ω.2 (lowOrder D h ω) (Y (ξ - log ω.1)) R - pair (Y (ξ - log ω.1)) R ≤ ε := by
  obtain ⟨C, c, l⟩ := exists_atypical D n e
  refine Integers.most_le_likely (Integers.likely_iff.2 (tendsto_nhds_bot_mono' (ENNReal.ofReal_zero ▸ ENNReal.tendsto_ofReal
    (tendsto_const_nhds (x := C * exp ξ).div_atTop (Integers.tendsto_log_prime.const_mul_atTop p)) :) fun q => ?_))
  have l := l _ (ne_top_of_le_ne_top (by simp) (f (ξ - log q))) _ (fun q => mul_pos p (weight_pos q)) {q}
  have a := Integers.prime_pos q; have b := Integers.log_prime_pos q
  grw [Finset.sum_singleton, ENNReal.toReal_le_of_le_ofReal (exp_pos _).le (f _), exp_sub, exp_log a, ← le_div_iff₀' (by positivity)] at l
  exact (ofReal_measureReal (by finiteness)).ge.trans (ENNReal.ofReal_le_ofReal (l.trans_eq (by field_simp)))

theorem Ladder.most_descend {S} (K : Ladder L S) (s) (e : 0 < ε) (p : 0 < h) {Y : ℝ → L.SubspaceFlag} (f : ∀ ξ, (Y ξ).height ≤ .ofReal (exp ξ)) (ξ : ℝ) : ∀ᶠ ω in most D,
    rampDist ω.2 (lowOrder D h ω) (K.descend s (Y ξ)) (K.descend s (Y (ξ - log ω.1))) ≤ rampDist ω.2 (lowOrder D h ω) (Y ξ) (Y (ξ - log ω.1)) + ε := by
  induction s generalizing ε with
  | nil => simp [e.le]
  | cons a s i =>
    have add {R : L.SubspaceFlag} (n : R.In (Neutral ·)) (Y : ℝ → L.SubspaceFlag) (f : ∀ ξ, (Y ξ).height ≤ .ofReal (exp ξ)) : ∀ᶠ ω in most D,
        rampDist ω.2 (lowOrder D h ω) (Y ξ + R) (Y (ξ - log ω.1) + R) ≤ rampDist ω.2 (lowOrder D h ω) (Y ξ) (Y (ξ - log ω.1)) + ε / 5 + ε / 5 := by
      have q : 0 < (ε / 5) ^ 2 / 2 := by positivity
      filter_upwards [most_upper n q p (ne_top_of_le_ne_top (by simp) (f ξ)), most_lower n q p f ξ] with ω u l
      grw [rampDist_add_le, u, l, mul_div_cancel₀ _ two_ne_zero, sqrt_sq (by positivity)]
    have g ξ := (K.height_descend s _).trans (f ξ)
    filter_upwards [i (ε := ε / 5) (by positivity), add (K.neutral a).1 _ g,
      add (K.neutral a).2 _ fun ξ => (height_add_neutral (K.neutral a).1).trans (g ξ)] with ω a b c
    simp only [Ladder.descend_cons]; linarith

end GaussianFoundations.Motives.Arms
