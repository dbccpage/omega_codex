import Gln.Motives.AbelianVarieties.BaseExistence.MorphismsToTwists

noncomputable section
namespace AbelianMotives.BaseExistence₄
open GaussianFoundations GaussianFoundations.Places GaussianFoundations.Motives GaussianFoundations.Motives.Fields NumberField MeasureTheory Filter Topology
open GaussianFoundations.Integers (Cover Realisation placesOver)
open Maass RankTwoForms.Planes
open GaussianFoundations.Large (Same)
variable {τ : Scale} {L : Lin} [World L] {K : Type} [Field K] [NumberField K] (W : AllFields τ L) (e : K →+* Qbar)

theorem exists_close (t : InfinitePlace K → K) {r : ℝ} (p : 0 < r) : ∃ z : K, ∀ w : InfinitePlace K, w (z - t w) ≤ r := by
  obtain ⟨z, h⟩ := Metric.denseRange_iff.1 (InfinitePlace.denseRange_algebraMap_pi K) (fun w => WithAbs.toAbs w.1 (t w)) r p
  refine ⟨z, fun w => ?_⟩
  have := (dist_le_pi_dist _ _ w).trans h.le
  rw [dist_comm, dist_eq_norm] at this
  exact this

theorem exists_integral_close : ∃ κ : ℝ, ∀ z : K, ∃ a : K, IsIntegral ℤ a ∧ ∀ w : InfinitePlace K, w (a - z) ≤ κ := by
  let b := integralBasis K
  refine ⟨∑ w : InfinitePlace K, ∑ i, w (b i), fun z => ⟨∑ i, (⌊b.repr z i⌋ : K) * b i, ?_, fun w => ?_⟩⟩
  · refine IsIntegral.sum _ fun i _ => (isIntegral_intCast _).mul ?_
    rw [integralBasis_apply]; exact RingOfIntegers.isIntegral_coe _
  · refine le_trans ?_ (Finset.single_le_sum (f := fun w : InfinitePlace K => ∑ i, w (b i))
      (fun w _ => Finset.sum_nonneg fun i _ => apply_nonneg w _) (Finset.mem_univ w))
    have e : ∑ i, (⌊b.repr z i⌋ : K) * b i - z = ∑ i, ((-Int.fract (b.repr z i) : ℚ) : K) * b i := by
      conv_lhs => enter [2]; rw [← b.sum_repr z]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Rat.smul_def, Int.fract]; push_cast; ring
    rw [e]
    refine (w.1.sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [← InfinitePlace.coe_apply, map_mul]
    refine mul_le_of_le_one_left (apply_nonneg w _) ?_
    rw [InfinitePlace.map_ratCast, norm_neg, ← Rat.norm_cast_real, Real.norm_eq_abs, abs_of_nonneg (mod_cast Int.fract_nonneg _)]
    exact_mod_cast (Int.fract_lt_one _).le

theorem place_two (w : InfinitePlace K) : w 2 = 2 := by simpa using w.map_natCast 2

open Classical in
theorem exists_near_idempotent : ∃ κ : ℝ, ∀ (w : InfinitePlace K) (M : ℕ), ∃ ε : K, IsIntegral ℤ (2 ^ M * ε) ∧ ∀ w' : InfinitePlace K,
    w' (ε - if w = w' then 1 else 0) ≤ κ / 2 ^ M := by
  obtain ⟨κ, h⟩ := exists_integral_close (K := K)
  refine ⟨κ + 1, fun w M => ?_⟩
  obtain ⟨z, hz⟩ := exists_close (fun w' => (2 : K) ^ M * if w = w' then 1 else 0) one_pos
  obtain ⟨a, i, ha⟩ := h z
  have n : (2 : K) ^ M ≠ 0 := pow_ne_zero _ two_ne_zero
  refine ⟨a / 2 ^ M, by rwa [mul_div_cancel₀ _ n], fun w' => ?_⟩
  have e : (a / 2 ^ M - if w = w' then 1 else 0) = ((a - z) + (z - 2 ^ M * if w = w' then 1 else 0)) / 2 ^ M := by field_simp; ring
  rw [e, map_div₀, map_pow, place_two]
  gcongr
  exact (w'.1.add_le _ _).trans (add_le_add (ha w') (hz w'))

open Classical in
structure Approx (k T : ℕ) (ε : InfinitePlace K → τ → K) : Prop where
  integral (w i) : IsIntegral ℤ (2 ^ (k * τ.N i) * ε w i)
  close : ∀ᶠ i in τ.𝒰, ∀ w w' : InfinitePlace K, w' (ε w i - if w = w' then 1 else 0) ≤ Real.exp (-T * τ.N i)

theorem exists_approx (T : ℕ) : ∃ k, ∃ ε : InfinitePlace K → τ → K, Approx k T ε := by
  obtain ⟨κ, h⟩ := exists_near_idempotent (K := K)
  choose ε i c using h
  obtain ⟨k, l⟩ := pow_unbounded_of_one_lt (Real.exp (T + 1)) (one_lt_two : (1 : ℝ) < 2)
  refine ⟨k, fun w j => ε w (k * τ.N j), fun w j => i .., (τ.tendsto_cast.eventually_ge_atTop κ).mono fun j m w w' => (c ..).trans ?_⟩
  rw [div_le_iff₀ (by positivity), pow_mul]
  calc κ ≤ Real.exp (τ.N j) := by linarith [Real.add_one_le_exp (τ.N j : ℝ)]
    _ = Real.exp (-T * τ.N j) * Real.exp (T + 1) ^ τ.N j := by rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    _ ≤ _ := by gcongr

def poles (k : ℕ) : L.Div := (k * Real.log 2) • W.splitting.div ⟨2, Nat.prime_two⟩

theorem house_le_of_places {y : K} {t : ℝ} (h : ∀ w : InfinitePlace K, w y ≤ t) : house y ≤ t :=
  (canonicalEmbedding.norm_le_iff ..).2 ((InfinitePlace.le_iff_le ..).1 h)

theorem size_of_bound {k : ℕ} {c : ℝ} {y : τ → K} (int : ∀ i, IsIntegral ℤ (2 ^ (k * τ.N i) * y i))
    (le : ∀ s > c, ∀ᶠ i in τ.𝒰, ∀ w : InfinitePlace K, w (y i) ≤ Real.exp (s * τ.N i)) : W.Size (poles W k + c • W.infty) fun i => e (y i) := by
  have a : W.Size (((k : ℝ) * 1) • W.size (2 : Qbar)⁻¹) fun i => (2 : Qbar)⁻¹ ^ (k * τ.N i) :=
    AllFields.SizeOn.pow _ (Width.ratio_mul _ k (Width.ratio_self _))
  have b : W.Size ((k * Real.log 2 + c) • W.infty) fun i => e (2 ^ (k * τ.N i) * y i) := by
    refine AllFields.SizeOn.of_house e fun s l => (le (s - k * Real.log 2) (by linarith)).mono fun i m => ⟨int i, house_le_of_places fun w => ?_⟩
    have : Real.exp (s * τ.N i) = 2 ^ (k * τ.N i) * Real.exp ((s - k * Real.log 2) * τ.N i) := by
      conv_rhs => enter [1]; rw [← Real.exp_log two_pos, ← Real.exp_nat_mul]
      rw [← Real.exp_add]; congr 1; push_cast; ring
    rw [map_mul, map_pow, place_two, this]
    gcongr; exact m w
  have s : W.size (2 : Qbar)⁻¹ = -(Real.log 2 • (W.infty - W.splitting.div ⟨2, Nat.prime_two⟩)) := by
    have h := W.size_rat_inv 2
    have h' := W.size_prime ⟨2, Nat.prime_two⟩
    rw [Rat.cast_ofNat] at h
    rw [h]; exact congrArg _ (by simpa only [Nat.cast_ofNat] using h')
  refine ((a.mul b).congr (.of_forall fun i => ?_)).mono (le_of_eq ?_)
  · rw [map_mul, map_pow, map_ofNat, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow, one_mul]
  · rw [s, poles]; module

open Classical in
structure Parts (V : InfinitePlace K → L.Div) : Prop where
  nonneg (w) : 0 ≤ V w
  le (w) : V w ≤ W.infty
  inf {w w'} : w ≠ w' → V w ⊓ V w' = 0
  same : Same W.infty (∑ w, V w)
  mor {k T ε} : 0 < T → Approx k T ε → ∀ w,
    (GaussianVarieties.Pascal.num W fun i => e (ε w i)).Mor 0 fun _ => poles W k - (T : ℝ) • ∑ w' ∈ Finset.univ.erase w, V w'

end AbelianMotives.BaseExistence₄
