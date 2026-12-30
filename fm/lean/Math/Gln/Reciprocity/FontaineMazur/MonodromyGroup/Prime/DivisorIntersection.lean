import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Prime.ReductionSlopes
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Family.Basic
import Gln.Reciprocity.FontaineMazur.BaseCurve.SmoothDivisors
import Gln.Reciprocity.FontaineMazur.WeilPairing.NullDivisors

noncomputable section

open Filter Topology Real Set MeasureTheory MetricLattice

namespace FontaineMazurTheory.Monodromy

open Weil BaseCurve

variable {Λ : DepthSpace} {E : Bundle Λ} {P : PrimeDepths Λ} {S : (ℝ → ℝ) → E.Sub} {L D : ℝ → ℝ} {a d η r m : ℝ} {p : ℕ}

namespace Crossing

theorem fibreSlope_translate (d a : ℝ) (D : ℝ → ℝ) (v : ℝ) :
    fibreSlope d (translate a D) v = fibreSlope d D (v - a) * exp a := by
  simp only [fibreSlope, pairing_translate, exp_sub]
  field_simp

theorem fibreSlope_add_smul (hL : IsSmooth L) (hD : IsSmooth D) (d t v : ℝ) :
    fibreSlope d (L + t • D) v = d * exp v - Weil.pairing L v - t * Weil.pairing D v := by
  rw [fibreSlope, pairing_add hL (hD.smul t), pairing_smul]
  ring

theorem eventually_le_fibreSlope (hD : IsSmooth D) (lt : deg D < d) : ∀ᶠ C in atTop, ∀ v, -C ≤ fibreSlope d D v := by
  obtain ⟨K, hK⟩ : ∃ K, ∀ v, |zeroTerm D v| ≤ exp (v / 2) * K := ⟨_, hD.abs_zeroTerm_le_integral⟩
  have pos := sub_pos.2 lt
  filter_upwards [eventually_ge_atTop (wt D + K ^ 2 / (4 * (d - deg D)))] with C hC v
  have sq : exp v = exp (v / 2) ^ 2 := by rw [← exp_nat_mul]; congr 1; ring
  have : exp (v / 2) * K - (d - deg D) * exp v ≤ K ^ 2 / (4 * (d - deg D)) := by
    rw [le_div_iff₀ (by positivity), sq]
    nlinarith [sq_nonneg (K - 2 * (d - deg D) * exp (v / 2))]
  rw [fibreSlope, hD.pairing_eq]
  linarith [(abs_le.1 (hK v)).1]

theorem exists_bump (hp : p.Prime) (hη : 0 < η) : ∃ B, IsTest B ∧ 0 ≤ B ∧ deg B ≤ 1 / 2 ∧ (∀ v ≤ 1 / 2, B v = 0) ∧
    1 < B (log p) ∧ Weil.pairing B 0 < log p + η := by
  have two : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have half : 1 / 2 < log p := by linarith [log_two_gt_d9, log_le_log two_pos two]
  have below : log (p - 1) < log p := log_lt_log (by linarith) (by linarith)
  have above : log p < log (p + 1) := log_lt_log (by linarith) (by linarith)
  have small : ∀ᶠ w in 𝓝 (0 : ℝ), 1 / 2 < log p - w ∧ log (p - 1) < log p - w ∧ log p + w < log (p + 1) ∧
      (1 + w) * w < 1 / 2 ∧ (1 + w) * (log p + 2 * w) < log p + η := by
    refine .and ?_ (.and ?_ (.and ?_ (.and ?_ ?_))) <;>
      exact ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by linarith)
  obtain ⟨w, hw, w₁, w₂, w₃, w₄, w₅⟩ := small.exists_gt
  have le : log p - w ≤ log p := by linarith
  set χ := plateau w (log p - w) (log p)
  have test : IsTest χ := isTest_plateau hw _ _
  have χ0 : 0 ≤ χ := plateau_nonneg hw le
  have one : χ (log p) = 1 := plateau_eq_one hw (by linarith) le_rfl
  have low (v) (h : v ≤ log p - w) : χ v = 0 := plateau_of_le hw le h
  have degree : deg χ = w := by rw [deg_plateau hw le]; ring
  have finite : finiteTerm χ 0 = log p := by
    have neg (n : ℕ) : χ (0 - log n) = 0 := low _ (by linarith [log_natCast_nonneg n])
    simp only [finiteTerm, neg, exp_zero, one_mul, zero_add, zero_div, add_zero]
    rw [tsum_eq_single p, one, mul_one, ArithmeticFunction.vonMangoldt_apply_prime hp]
    intro n ne
    rcases n.eq_zero_or_pos with rfl | pos
    · simp
    refine mul_eq_zero_of_right _ ?_
    rcases ne.lt_or_gt with lt | lt
    · have : (n : ℝ) + 1 ≤ p := by exact_mod_cast lt
      exact low _ ((log_le_log (by positivity) (by linarith)).trans w₂.le)
    · exact plateau_of_ge hw le (w₃.le.trans (log_le_log (by positivity) (by exact_mod_cast lt)))
  have arch : archTerm χ 0 ≤ 2 * w := by
    have := abs_archTerm_le (u := 0) (B := χ) test.integrable (fun v => by
      rw [abs_of_nonneg (χ0 v)]; exact mul_le_of_le_one_left (χ0 v) (by simp)) one_half_pos
      fun v h => low v (by linarith [(abs_lt.1 h).2])
    rw [← Weil.deg, degree] at this
    linarith [le_abs_self (archTerm χ 0)]
  refine ⟨(1 + w) • χ, test.smul _, smul_nonneg (by positivity) χ0, by rw [deg_smul, degree]; exact w₄.le,
    fun v h => by simp [low v (by linarith)], by simp [one, hw], ?_⟩
  rw [pairing_smul, Weil.pairing, finite]
  nlinarith

theorem exists_thin (hr : 0 < r) (hm : 0 < m) : ∃ A, IsTest A ∧ 0 ≤ A ∧ 0 < deg A ∧ deg A < 1 / 2 ∧
    ∀ v, 0 < A v → |v| < r ∧ A v ≤ m ∧ |Weil.pairing A v| ≤ m := by
  obtain ⟨χ, test, χ0, one, low, high⟩ := exists_test_deg_eq_one (neg_lt_self hr)
  obtain ⟨K, hK⟩ := test.exists_abs_le
  obtain ⟨K', hK'⟩ := (isCompact_Icc (a := -r) (b := r)).exists_bound_of_continuousOn
    test.isSmooth.continuous_pairing.continuousOn
  have small : ∀ᶠ t in 𝓝 (0 : ℝ), t < 1 / 2 ∧ t * K < m ∧ t * K' < m := by
    refine .and ?_ (.and ?_ ?_) <;> exact ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by linarith)
  obtain ⟨t, ht, t₁, t₂, t₃⟩ := small.exists_gt
  have degree : deg (t • χ) = t := by rw [deg_smul, one, mul_one]
  refine ⟨t • χ, test.smul _, smul_nonneg ht.le χ0, by rwa [degree], by rwa [degree], fun v hv => ?_⟩
  have near : |v| < r := abs_lt.2 ⟨not_le.1 fun h => by simp [low v h] at hv, not_le.1 fun h => by simp [high v h] at hv⟩
  refine ⟨near, le_trans ?_ t₂.le, le_trans ?_ t₃.le⟩
  · exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hK v)) ht.le
  · rw [pairing_smul, abs_mul, abs_of_pos ht]
    exact mul_le_mul_of_nonneg_left (hK' v (abs_le.1 near.le)) ht.le

variable (hS : IsBaseCurve P S)
include hS

theorem slopesLE_translate (hD : IsSmooth D) (D0 : 0 ≤ D) (lt : deg D < E.dim)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ∀ v, 0 < D v → fibreSlope E.dim (0 + t • D) v ≤ a) (u : ℝ) :
    SlopesLE Bundle.Sub.deg (S (translate u D)) ⊤ (a * exp u) := by
  have := hS.slopesLE_smooth (a := a * exp u) .zero le_rfl (hD.translate u) (fun v => D0 (v - u))
    (by rwa [zero_add, deg_translate]) fun t ht v hv => (fibreSlope_translate _ u (0 + t • D) v).trans_le
      (mul_le_mul_of_nonneg_right (h t ht _ hv) (exp_pos u).le)
  rwa [zero_add, hS.map_zero] at this

theorem slopesGE_translate (hL : IsSmooth L) (L0 : 0 ≤ L) (hD : IsSmooth D) (D0 : 0 ≤ D) (lt : deg (L + D) < E.dim)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ∀ v, 0 < D v → a ≤ fibreSlope E.dim (L + t • D) v) (u : ℝ) :
    SlopesGE Bundle.Sub.deg (S (translate u (L + D))) (S (translate u L)) (a * exp u) :=
  hS.slopesGE_smooth (hL.translate u) (fun v => L0 (v - u)) (hD.translate u) (fun v => D0 (v - u))
    ((deg_translate u (L + D)).trans_lt lt) fun t ht v hv =>
    (mul_le_mul_of_nonneg_right (h t ht _ hv) (exp_pos u).le).trans (fibreSlope_translate _ u (L + t • D) v).ge

theorem eventually_slopesGE_sections (hD : IsTest D) (D0 : 0 ≤ D) (lt : deg D < E.dim) :
    ∀ᶠ C in atTop, ∀ u, SlopesGE Bundle.Sub.deg ⊥ (S (translate u D)) (-(C * exp u)) := by
  obtain ⟨N, hN, le, degree⟩ := exists_nullDivisor_ge hD.continuous hD.2 D0 (half_pos (sub_pos.2 lt))
  have lt' : deg N < E.dim := by linarith
  filter_upwards [eventually_le_fibreSlope hD.isSmooth lt, eventually_le_fibreSlope hN.smooth lt',
    eventually_ge_atTop (wt N)] with C C₁ C₂ C₃ u
  have hM := hN.translate u
  have ltM := (deg_translate u N).trans_lt lt'
  have null := (hS.slopesLE_sections hM.smooth.regular hM.nonneg).slopesGE (by
    rw [hS.deg_smooth hM.smooth hM.nonneg ltM, hS.val_of_le (.of_regular hM.smooth.regular hM.nonneg) ltM.le,
      exactHeight, hM.isNull.Q_eq, Bundle.val_bot, Bundle.Sub.deg_bot]
    linarith)
  have rest := slopesGE_translate hS (a := -C) hD.isSmooth D0 (hN.smooth.sub hD.isSmooth) (sub_nonneg.2 le)
    (by rwa [add_sub_cancel]) (fun t ht v _ => by
      rw [fibreSlope_add_smul hD.isSmooth (hN.smooth.sub hD.isSmooth), pairing_sub hN.smooth hD.isSmooth]
      have h₁ := mul_le_mul_of_nonneg_left (C₁ v) (sub_nonneg.2 ht.2)
      have h₂ := mul_le_mul_of_nonneg_left (C₂ v) ht.1
      unfold fibreSlope at h₁ h₂
      linarith) u
  rw [add_sub_cancel, neg_mul] at rest
  exact (null.mono (by rw [wt_translate]; nlinarith [exp_pos u])).trans rest

theorem red_translate_le (hp : p.Prime) (hL : IsDivisor L) (hD : IsDivisor D) (ha : 0 < a)
    (h : ∀ v, 0 < D v → D v + a / exp v ≤ L (v + log p)) (u : ℝ) :
    (S (translate u L)).red ((a * exp u) • P p) ≤ (S (translate u D)).red ((a * exp u) • P p) := by
  simpa only [zero_add] using hS.fermat (j := 1) hp .zero (hL.translate u) (hD.translate u) one_ne_zero
    (mul_pos ha (exp_pos u)) fun v hv => by
      have := h _ hv
      rw [Int.cast_one, one_mul, min_eq_left (exp_le_exp.2 (le_add_log v p))]
      rwa [exp_sub, div_div_eq_mul_div, sub_add_eq_add_sub] at this

theorem rational_sections (hD : IsTest D) (D0 : 0 ≤ D) (lt : deg D < E.dim) :
    Rational P ⊤ fun u => S (translate u D) := by
  refine rational_iff.2 fun ε hε => ?_
  obtain ⟨R, hR, zero⟩ := hD.exists_eq_zero
  obtain ⟨C, hC⟩ := (eventually_slopesGE_sections hS hD D0 lt).exists
  obtain ⟨τ, hτ, eq⟩ : ∃ τ > (0 : ℝ), τ * (4 * (R + 1)) = ε := ⟨ε / (4 * (R + 1)), by positivity, by field_simp⟩
  obtain ⟨r, hr, close⟩ := Metric.uniformContinuous_iff_le.1 (hD.2.uniformContinuous_of_continuous hD.continuous) τ hτ
  have div := IsDivisor.of_isTest hD D0
  have divχ : IsDivisor (τ • block (-(R + 1)) (R + 1)) := (IsDivisor.of_regular (.block _ _) (block_nonneg _ _)).smul hτ.le
  set D' := D + τ • block (-(R + 1)) (R + 1)
  have div' : IsDivisor D' := div.add divχ
  have value {v} (h : |v| < R + 1) : D' v = D v + τ := by
    have : v ∈ Ioc (-(R + 1)) (R + 1) := ⟨(abs_lt.1 h).1, (abs_lt.1 h).2.le⟩
    simp only [D', block, Pi.add_apply, Pi.smul_apply, indicator_of_mem this, Pi.one_apply, smul_eq_mul, mul_one]
  have dim (u) : val (S (translate u D)) = E.dim - deg D := by
    rw [hS.val_of_le (div.translate u) ((deg_translate u D).trans_le lt.le), deg_translate]
  have gap (u) : relVal (S (translate u D)) (S (translate u D')) ≤ ε / 2 := by
    rw [relVal_of_ge (hS.anti (div.translate u) (div'.translate u) fun v => divχ.le_add_right (L := D) _), dim,
      hS.val_eq (div'.translate u), deg_translate]
    have : deg D' = deg D + ε / 2 := by rw [div.deg_add divχ, deg_smul, deg_block (by linarith)]; linarith
    linarith [le_max_left (E.dim - deg D') 0]
  refine .of_bounds (r := min r 1) (θ := τ * exp (-R)) (k := C * (E.dim - deg D)) (N := 0) (by positivity) (by positivity)
    (.of_forall fun u => ⟨fun v hv => ?_, .of_degGE ((hC u).degGE.mono (by rw [dim]; linarith)) hε.le, fun p _ hp _ => ?_⟩)
  · have le : translate v D ≤ translate u D' := fun w => by
      rcases le_or_gt R |w - v| with far | near
      · exact (zero _ far).trans_le (div'.1 _)
      have := @close (w - v) (w - u) (abs_le.2 ⟨by linarith [hv.2, min_le_left r 1], by linarith [hv.1]⟩)
      rw [abs_lt] at near
      rw [translate_apply, translate_apply, value (abs_lt.2 ⟨by linarith [hv.1], by linarith [hv.2, min_le_right r 1]⟩)]
      linarith [(abs_le.1 this).2]
    have := relVal_mono (le_refl (S (translate u D))) (hS.anti (div.translate v) (div'.translate u) le)
    rw [dist_eq_relVal_add_relVal]
    linarith [gap u, val_sub_val (S (translate u D)) (S (translate v D)), dim u, dim v]
  · have pos : 0 < τ * exp (-R) * exp u := by positivity
    have le := red_translate_le hS (a := τ * exp (-R)) hp (div'.translate (log p)) div (by positivity) (fun v hv => by
      have near : |v| < R := not_le.1 fun h => hv.ne' (zero v h)
      rw [translate_apply, add_sub_cancel_right, value (by linarith), add_le_add_iff_left, div_le_iff₀ (exp_pos v)]
      gcongr
      exact (abs_lt.1 near).1.le) u
    rw [translate_translate] at le
    have small := (relAt_le_iff (ε := 0) hp pos).2 ((lengthMod_eq_zero_iff.2 le).trans_le (by simp))
    have := relAt_le_add (P := P) (p := p) (t := τ * exp (-R) * exp u) (S (translate (u + log p) D)) (S (translate u D))
      (S (translate (u + log p) D')) (S (translate u D))
    rw [relVal_eq_zero_iff.2 (le_refl (S (translate u D)))] at this
    rw [distAt]
    linarith [gap (u + log p), dim u, dim (u + log p),
      relAt_sub_relAt (P := P) hp pos (S (translate u D)) (S (translate (u + log p) D))]

end Crossing

open Crossing in
theorem exists_crossing (hS : IsBaseCurve P S) (one : E.dim = 1) (hp : p.Prime) (hη : 0 < η) :
    ∃ (A B : ℝ → E.Sub) (d C : ℝ), d < 1 ∧ Rational P ⊤ A ∧ Rational P ⊤ B ∧
      ∀ u, val (A u) = d ∧ Crossing (exp u • P p) (A u) (B u) (exp u) (η * exp u) (C * exp u) := by
  obtain ⟨B, hB, B0, degB, low, high, meets⟩ := exists_bump hp (half_pos hη)
  obtain ⟨m, hm, mη, mB⟩ : ∃ m > (0 : ℝ), m < η / 2 ∧ m < B (log p) - 1 :=
    ((eventually_lt_nhds (half_pos hη)).and (eventually_lt_nhds (sub_pos.2 high))).exists_gt
  have near : ∀ᶠ v in 𝓝 (0 : ℝ), v < 1 / 2 ∧ m + exp (-v) < B (v + log p) ∧ exp v < 1 + η / 2 ∧
      1 - η / 2 - log p < exp v - Weil.pairing B v := by
    have := hB.continuous
    have := hB.isSmooth.continuous_pairing
    refine .and ?_ (.and ?_ (.and ?_ ?_)) <;> refine ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) ?_ <;>
      (try simp only [neg_zero, exp_zero, zero_add]) <;> linarith
  obtain ⟨r, hr, near⟩ := Metric.eventually_nhds_iff.1 near
  obtain ⟨A, hA, A0, pos, degA, thin⟩ := exists_thin hr hm
  replace near (v) (h : 0 < A v) := @near v (by simpa using (thin v h).1)
  have divA := IsDivisor.of_isTest hA A0
  have divB := IsDivisor.of_isTest hB B0
  have ltA : deg A < E.dim := by linarith
  have ltB : deg B < E.dim := by linarith
  have lt : deg (B + A) < E.dim := by rw [divB.deg_add divA]; linarith
  have small (t) (ht : t ∈ Icc (0 : ℝ) 1) (v) (h : 0 < A v) : |t * Weil.pairing A v| ≤ m := by
    rw [abs_mul, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans (thin v h).2.2
  obtain ⟨s, hs⟩ := exists_fibreSlope_le IsSmooth.zero hB E.dim
  obtain ⟨C, C₁, C₂, C₃⟩ := ((eventually_slopesGE_sections hS hA A0 ltA).and
    ((eventually_slopesGE_sections hS (hB.add hA) (add_nonneg B0 A0) lt).and (eventually_ge_atTop s))).exists
  refine ⟨_, _, 1 - deg A, C, by linarith, rational_sections hS hA A0 ltA, rational_sections hS hB B0 ltB, fun u => ?_⟩
  have disj (v) : translate u B v = 0 ∨ translate u A v = 0 :=
    (A0 (v - u)).lt_or_eq.imp (fun h => low _ (near _ h).1.le) .symm
  have inf : S (translate u A) ⊓ S (translate u B) = S (translate u (B + A)) := by
    rw [inf_comm, translate_add_right]
    simpa only [zero_add] using hS.inf_of_disjoint .zero (divB.translate u) (divA.translate u) disj
  refine ⟨?_, depth_nonneg P p (exp_pos u).le, ?_, ?_, ?_, ?_, C₁ u, inf ▸ C₂ u, ?_⟩
  · rw [hS.val_of_le (divA.translate u) ((deg_translate u A).trans_le ltA.le), deg_translate, one]
  · rw [sup_comm]
    simpa only [zero_add, hS.map_zero] using hS.sup_of_disjoint .zero (divB.translate u) (divA.translate u) disj
      (by rw [zero_add]; exact (deg_translate u (B + A)).trans_le lt.le)
  · simpa only [one_mul] using red_translate_le hS hp divB divA one_pos (fun v h => by
      rw [one_div, ← exp_neg]; linarith [(thin v h).2.1, (near v h).2.1]) u
  · refine (slopesLE_translate hS (a := 1 + η) hA.isSmooth A0 ltA (fun t ht v h => ?_) u).mono (by linarith)
    rw [fibreSlope_add_smul .zero hA.isSmooth, pairing_zero, one]
    linarith [(abs_le.1 (small t ht v h)).1, (near v h).2.2.1]
  · rw [inf, size_depth hp]
    refine (slopesGE_translate hS (a := 1 - η - log p) hB.isSmooth B0 hA.isSmooth A0 lt (fun t ht v h => ?_) u).mono
      (by linarith)
    rw [fibreSlope_add_smul hB.isSmooth hA.isSmooth, one]
    linarith [(abs_le.1 (small t ht v h)).2, (near v h).2.2.2]
  · exact slopesLE_translate hS hB.isSmooth B0 ltB (fun t ht v h => (hs t ht v h).trans C₃) u

end FontaineMazurTheory.Monodromy
