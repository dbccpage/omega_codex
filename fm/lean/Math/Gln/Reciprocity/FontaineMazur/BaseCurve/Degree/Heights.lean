import Gln.Reciprocity.FontaineMazur.BaseCurve.Degree.LoweringDivisor
import Gln.Reciprocity.FontaineMazur.BaseCurve.FermatInequality

open MeasureTheory Real Set Filter Topology MetricLattice

namespace FontaineMazurTheory.BaseCurve

open Weil Bundle

variable {Λ : DepthSpace} {E : Bundle Λ} {P : PrimeDepths Λ} {B D X Y : ℝ → ℝ} {b c d ε δ x : ℝ} {p : ℕ}

namespace IsFirstCurve

variable {S : (ℝ → ℝ) → E.Sub} (h : IsFirstCurve P c b S)

include h

theorem reach (hp : p.Prime) (hX : Regular X) (hB : Regular B) (B0 : 0 ≤ B) (cont : Continuous B)
    (cap : ∀ u, (X + B) u ≤ c) (hf : ∀ u, fold p X u ≤ c / 2 / log p) (small : ∀ u, |u| * B u ≤ c / 4)
    (hx : |x| < log p / 2) : Reach S (b • P p) X B x (b * exp x * (log p / p * B (x - log p))) := by
  have lp : 0 < log p := log_pos (by exact_mod_cast hp.one_lt)
  set I := Ioc (-(3 / 2) * log p) (-(3 / 2) * log p + log p) with hI
  have reg : Regular (I.indicator B) := hB.indicator ordConnected_Ioc
  have dB := IsDivisor.of_regular hB B0
  have div : IsDivisor (I.indicator B) := dB.indicator measurableSet_Ioc
  have le : I.indicator B ≤ B := indicator_le_self' fun u _ => B0 u
  have le' : I.indicator B ≤ (c / 2 / log p) • block (-(3 / 2) * log p) (-(3 / 2) * log p + log p) := fun u => by
    rw [block, ← hI]
    by_cases hu : u ∈ I
    · simp only [indicator_of_mem hu, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, le_div_iff₀ lp]
      nlinarith [small u, neg_le_abs u, hu.2, dB.apply_nonneg u]
    · simp [hu]
  have F : FermatBelow (b • P p) p S (X + I.indicator B) := h.fermat hp (hX.add reg) (fun u => by
    have := fold_mono reg ((Regular.block ..).smul _) le' hp.two_le u
    rw [fold_smul, fold_block_period hp.two_le] at this
    rw [fold_add hX reg hp.two_le]
    exact (add_le_add (hf u) this).trans_eq (by ring)) fun u => (add_le_add le_rfl (le u)).trans (cap u)
  rw [abs_lt] at hx
  have e : I.indicator B =ᶠ[𝓝 (x - log p)] B :=
    eventually_of_mem (show I ∈ _ from Ioc_mem_nhds (by linarith) (by linarith)) fun _ hu => indicator_of_mem hu _
  have := F.reach (x := x) (unit_depth_pos P hp h.scale_pos) div (j := -1) (by simp)
  simp only [Int.cast_neg, Int.cast_one, neg_one_mul, ← sub_eq_add_neg] at this
  refine ((this (cont.continuousAt.congr e.symm)).mono (h.roch.mono cap) div dB le).of_le (le_of_eq ?_)
  rw [e.eq_of_nhds, min_eq_right (exp_le_exp.2 (by linarith)), exp_sub, exp_log (by exact_mod_cast hp.pos), size_smul,
    P.size_eq hp]
  ring

theorem le_deg_inf (hX : Regular X) (X0 : 0 ≤ X) (cX : Continuous X) (hY : IsBalancedDivisor Y)
    (capX : ∀ u, X u ≤ c) (capY : ∀ u, Y u ≤ c) (hd : deg X + deg Y ≤ 1) (finX : (S X).FinDeg) (finY : (S Y).FinDeg)
    (small : ∀ u, |u| * Y u ≤ c / 4) {s : Finset ℕ} {R m : ℝ} (hp : p ∉ s) (hδ : 0 ≤ δ)
    (hs : ∀ p ∈ s, p.Prime ∧ R < log p / 2 ∧ ∀ u, fold p X u ≤ c / 2 / log p)
    (hm : ∀ x, |x| ≤ R → Y x = 0 ∧ m ≤ ∑ p ∈ s, log p / p * Y (x - log p) - ∑ p ∈ s, log p / p * X (x - log p)) :
    (S X).deg + (S Y).deg + contact (δ • P p) (S X) (S Y) + b * m * ∫ u in Icc (-R) R, exp u * X u ≤
      (S X ⊓ S Y).deg := by
  have := h.isNeutral
  have hb := h.scale_pos
  have dX := IsDivisor.of_regular hX X0
  have dY := IsDivisor.of_regular hY.regular hY.nonneg
  have dG := dX.inf dY
  have e : X + (Y - X ⊓ Y) = X ⊔ Y := by rw [← add_sub_assoc, ← inf_add_sup X Y]; abel
  have cap : X ⊔ Y ≤ fun _ => c := sup_le capX capY
  have hd' : deg (X ⊔ Y) ≤ E.dim := by linarith [h.dim_eq, dX.deg_inf_add_deg_sup dY, dG.deg_nonneg]
  have key := fermat_inequality (S := S) (G := X ⊓ Y) (A := X - X ⊓ Y) (B := Y - X ⊓ Y) (C := c)
    (ϖ := ∑ q ∈ s, b • P q) (δ₀ := δ • P p) (K := Icc (-R) R) (g := fun u => b * exp u * m)
  simp only [add_sub_cancel, e] at key
  specialize key (h.roch.mono cap) dG (dX.sub dG inf_le_left) (dY.sub dG inf_le_right)
    (fun u => (le_total (X u) (Y u)).imp (by simp +contextual) (by simp +contextual)) hd' finX finY
    (fun u => (sub_le_self _ (dG.apply_nonneg u)).trans (capX u))
    ((inf_comm ..).trans (Depth.inf_sum_eq_zero (smul_nonneg hδ (P.nonneg p)) fun q hq =>
      Depth.smul_inf_smul_eq_zero (P.disjoint (ne_of_mem_of_not_mem hq hp).symm) hδ hb.le)) isCompact_Icc (by fun_prop) ?_
  · intro x hx
    replace hx := abs_le.2 hx
    refine (Reach.sum ((P.apart s).smul (f := fun _ => b) fun _ _ => hb.le) fun q hq =>
      h.reach (hs q hq).1 hX (hY.regular.sub (hX.inf hY.regular)) (sub_nonneg.2 inf_le_right)
        (hY.continuous.sub (cX.min hY.continuous)) (by rw [e]; exact cap) (hs q hq).2.2
        (fun u => (mul_le_mul_of_nonneg_left (sub_le_self _ (dG.apply_nonneg u)) (abs_nonneg u)).trans (small u))
        (hx.trans_lt (hs q hq).2.1)).of_le ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ((hm x hx).2.trans ?_) (by positivity)
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun q _ => ?_
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left (min_le_left _ _) _) (by positivity)
  rw [h.roch.map_inf dX dY capX capY hd', h.roch.map_sup dX dY capX capY,
    setIntegral_congr_fun measurableSet_Icc (g := fun u => b * m * (exp u * X u)) fun u hu => by
      simp only [Pi.sub_apply, Pi.inf_apply, (hm u (abs_le.2 hu)).1, min_eq_right (dX.apply_nonneg u)]; ring,
    integral_const_mul] at key
  linarith [IsNeutral.deg_nonpos (finX.sup finY)]

end IsFirstCurve

namespace Degree

variable {S : ℕ → (ℝ → ℝ) → E.Sub} (hS : ∀ n, IsFirstCurve P c (unit n)⁻¹ (S n))

include hS

theorem eventually_congruences (hD : Regular D) (hp : p.Prime) : ∀ᶠ n in atTop,
    FermatBelow ((unit n)⁻¹ • P p) p (S n) (unit n • D) ∧ UnramifiedBelow ((unit n)⁻¹ • P p) p (S n) (unit n • D) := by
  filter_upwards [eventually_fold_le hD (hS 0).cap_pos, eventually_unit_smul_le hD (hS 0).cap_pos,
    ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (log p / 8)] with n hf cap large
  have hf := hf p hp ((div_le_iff₀' (by norm_num)).1 large)
  exact ⟨(hS n).fermat hp (hD.smul _) hf cap, (hS n).unramified hp (hD.smul _) hf cap⟩

theorem eventually_degGE_balanced (hD : IsBalancedDivisor D) :
    ∀ᶠ n in atTop, (S n (unit n • D)).DegGE (-((1 - unit n * deg D) * wt D)) := by
  filter_upwards [eventually_unit_smul_le hD.regular (hS 0).cap_pos, eventually_unit_mul_le (deg D) one_half_pos] with n cap hd
  have pos := unit_pos n
  have bal := hD.smul pos.le
  convert (hS n).degGE bal.isBalanced bal.smooth bal.nonneg cap (by rw [deg_smul]; linarith) using 1
  rw [deg_smul, wt_smul]
  field_simp

theorem eventually_degGE_lowering (hd : 0 < d) (hε : 0 < ε) :
    ∀ᶠ n in atTop, (S n (lowering d n)).DegGE (-(ε * unit n)) := by
  filter_upwards [eventually_lowering_le hd.le (hS 0).cap_pos, eventually_deg_lowering d,
    eventually_wt_lowering_le hd.le hε] with n cap e le
  have pos := unit_pos n
  have bal := balanced_lowering d n
  have := (hS n).degGE bal.isBalanced bal.smooth bal.nonneg cap (by linarith [mul_pos hd pos])
  refine ⟨this.1, (neg_le_neg (le_of_eq_of_le ?_ le)).trans this.2⟩
  rw [e, sub_sub_cancel]
  field_simp

theorem eventually_le_deg_inf (hD : IsSmooth D) (h0 : 0 ≤ D) (lt : deg D < d) (p : ℕ) (hδ : 0 ≤ δ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, (S n (unit n • D)).FinDeg → (S n (unit n • D) ⊓ S n (lowering d n)).DegGE
      ((S n (unit n • D)).deg + contact (δ • P p) (S n (unit n • D)) (S n (lowering d n)) +
        (1 - d * unit n) * wt D - ε * unit n) := by
  have hc := (hS 0).cap_pos
  have hd := (deg_nonneg h0).trans_lt lt
  have dec := Decays.of_regular hD.regular h0 hD.continuous
  obtain ⟨θ, hθ, θε⟩ := exists_pos_mul_lt hε (2 * wt D + 2)
  filter_upwards [eventually_unit_smul_le hD.regular hc, eventually_lowering_le hd.le hc, eventually_deg_lowering d,
    eventually_degGE_lowering hS hd hθ, eventually_abs_mul_lowering_le hd.le (div_pos hc four_pos),
    eventually_fold_le hD.regular (half_pos hc), eventually_le_sum_lowering hd.le hθ, dec.eventually_sum_le hθ,
    dec.eventually_le_integral hθ, eventually_unit_mul_le (d + 2 * θ) one_pos,
    tendsto_natCast_atTop_atTop.eventually_gt_atTop (2 * log p)]
    with n capX capY dY htY small hf sumY sumX int one large fin
  have pos := unit_pos n
  have := log_natCast_nonneg p
  have key := (hS n).le_deg_inf (hD.regular.smul _) (smul_nonneg pos.le h0) (hD.smul _).continuous (balanced_lowering d n)
    capX capY (by rw [deg_smul, dY]; nlinarith) fin htY.1 small (s := primeRange n) (R := n / 8) (p := p)
    (m := 1 - (d + 2 * θ) * unit n) (fun h => by linarith [(mem_primeRange.1 h).2.1]) hδ
    (fun q hq => let ⟨a, b, c⟩ := mem_primeRange.1 hq; ⟨a, by linarith, hf q a c⟩)
    fun x hx => ⟨lowering_eq_zero (by linarith [neg_abs_le x]), by
      simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ (unit n), ← Finset.mul_sum]
      linarith [sumY x hx, mul_le_mul_of_nonneg_left (sumX x hx) pos.le]⟩
  simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm (exp _) (unit n), integral_const_mul] at key
  rw [mul_mul_mul_comm, inv_mul_cancel₀ pos.ne', one_mul] at key
  rw [← wt] at int
  refine ⟨fin.inf htY.1, ?_⟩
  linarith [htY.2, mul_le_mul_of_nonneg_left int (sub_nonneg.2 one), mul_lt_mul_of_pos_right θε pos,
    show 0 ≤ (d + 2 * θ) * θ * unit n ^ 2 by positivity]

theorem eventually_deg_le (hD : IsSmooth D) (h0 : 0 ≤ D) (hε : 0 < ε) : ∀ᶠ n in atTop, (S n (unit n • D)).FinDeg →
    (S n (unit n • D)).deg + (1 - unit n * deg D) * wt D ≤ ε * unit n := by
  have := (hS 0).isNeutral
  obtain ⟨θ, hθ, θε⟩ := exists_pos_mul_lt hε (wt D + 1)
  filter_upwards [eventually_le_deg_inf hS hD h0 (lt_add_of_pos_right _ hθ) 2 le_rfl hθ] with n h fin
  rw [zero_smul, contact_zero] at h
  linarith [(h fin).2, IsNeutral.deg_nonpos (h fin).1, mul_lt_mul_of_pos_right θε (unit_pos n)]

omit hS in
theorem exists_two_completions (hD : IsTest D) (h0 : 0 ≤ D) (hε : 0 < ε) : ∃ (A B : ℝ → ℝ) (N : ℕ),
    IsSmooth A ∧ 0 ≤ A ∧ IsSmooth B ∧ 0 ≤ B ∧ (∀ u, A u = 0 ∨ B u = 0) ∧ IsBalancedDivisor (D + A) ∧
      IsBalancedDivisor (D + B) ∧
      deg B * wt A + wt B * deg A - 2 * Q D - ε < ∑ p ∈ N.primesBelow, primeForm p B A := by
  obtain ⟨ν, hν, le, vanish⟩ := hD.exists_balanced_ge_atBot
  have hB := hν.smooth.sub hD.isSmooth
  have B0 := sub_nonneg.2 le
  obtain ⟨a, Bv⟩ : ∃ a, ∀ u ≤ a, (ν - D) u = 0 :=
    eventually_atBot.1 ((vanish.and hD.eventually_atBot).mono fun u h => by simp [h.1, h.2])
  obtain ⟨θ, hθ, θε⟩ := exists_pos_mul_lt hε (2 * deg (ν - D))
  obtain ⟨A, hA, A0, Av, Aw, bal⟩ := hD.exists_low_completion hθ (a - log 2)
  have arch := archForm_le hA.regular hB.regular A0 B0 (fun v hv => Av v hv.le) fun v hv => Bv v (by linarith)
  have pol := bal.toIsNull.polar_right D
  rw [polar_add_right hD.regular hD.regular hA.regular, polar_self] at pol
  have lim := tendsto_sum_primeForm hB.regular hA.regular
  rw [form_eq hB.regular hA.regular, archForm_comm hB.regular hA.regular,
    polar_sub_left hν.regular hD.regular hA.regular, hν.isNull.polar_left] at lim
  obtain ⟨N, hN⟩ := (lim.eventually_const_lt (u := deg (ν - D) * wt A + wt (ν - D) * deg A - 2 * Q D - ε)
    (by linarith [mul_le_mul_of_nonneg_right Aw (deg_nonneg B0)])).exists
  exact ⟨A, ν - D, N, hA, A0, hB, B0, fun u => (le_total a u).imp (fun h => Av u (by linarith [log_pos one_lt_two])) (Bv u),
    bal.divisor (hD.isSmooth.add hA) (add_nonneg h0 A0), by simpa, hN⟩

theorem eventually_degGE_test (hD : IsTest D) (h0 : 0 ≤ D) (hε : 0 < ε) :
    ∀ᶠ n in atTop, (S n (unit n • D)).DegGE (-((1 - unit n * deg D) * wt D + (2 * Q D + ε) * unit n)) := by
  obtain ⟨A, B, N, hA, A0, hB, B0, disj, weighted_sum_balance, balB, sum⟩ := exists_two_completions hD h0 (half_pos hε)
  have all := weighted_sum_balance.smooth.add hB
  filter_upwards [eventually_degGE_balanced hS weighted_sum_balance, eventually_degGE_balanced hS balB,
    eventually_deg_le hS all (add_nonneg weighted_sum_balance.nonneg B0) (half_pos hε),
    eventually_unit_smul_le all.regular (hS 0).cap_pos, eventually_unit_smul_le hA.regular one_pos,
    eventually_unit_mul_le (deg (D + A + B)) one_pos, (eventually_all_finset N.primesBelow).2 fun p hp =>
      eventually_congruences hS all.regular (Nat.prime_of_mem_primesBelow hp)] with n htA htB lower cap bdd hd F
  have pos := unit_pos n
  rw [← deg_smul, ← (hS n).dim_eq] at hd
  simp only [smul_add] at htA htB lower cap hd F
  have roch := (hS n).roch.mono cap
  have dD := (IsDivisor.of_isTest hD h0).smul pos.le
  have dA := (IsDivisor.of_regular hA.regular A0).smul pos.le
  have dB := (IsDivisor.of_regular hB.regular B0).smul pos.le
  have disj' (u) : (unit n • A) u = 0 ∨ (unit n • B) u = 0 := by simpa [pos.ne'] using disj u
  have key := fermat_inequality_primes roch dD dA dB disj' hd htA.1 htB.1 bdd (inv_pos.2 pos) (hA.regular.smul _)
    (hB.regular.smul _) (hB.smul _).continuous fun p hp => ⟨Nat.prime_of_mem_primesBelow hp, (F p hp).1⟩
  simp only [primeForm_smul_left, primeForm_smul_right, ← Finset.mul_sum, inv_mul_cancel_left₀ pos.ne'] at key
  specialize lower (roch.inf_of_disjoint dD dA dB disj' le_rfl ▸ htA.1.inf htB.1)
  refine ⟨roch.sup_of_disjoint dD dA dB disj' le_rfl hd ▸ htA.1.sup htB.1, ?_⟩
  simp only [deg_add, wt_add, weighted_sum_balance.regular, hD.regular, hA.regular, hB.regular] at htA htB lower
  linarith [htA.2, htB.2, mul_lt_mul_of_pos_left sum pos]

theorem eventually_degGE_inf (hD : IsTest D) (h0 : 0 ≤ D) (lt : deg D < d) (p : ℕ) (hδ : 0 ≤ δ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, (S n (unit n • D) ⊓ S n (lowering d n)).DegGE
      (contact (δ • P p) (S n (unit n • D)) (S n (lowering d n)) - ((d - deg D) * wt D + 2 * Q D + ε) * unit n) := by
  filter_upwards [eventually_le_deg_inf hS hD.isSmooth h0 lt p hδ (half_pos hε),
    eventually_degGE_test hS hD h0 (half_pos hε)] with n h ht
  exact ⟨(h ht.1).1, by linarith [(h ht.1).2, ht.2]⟩

theorem eventually_contact_le (hD : Regular D) (h0 : 0 ≤ D) (supp : HasCompactSupport D) (lt : deg D < 1) (p : ℕ)
    (hδ : 0 ≤ δ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, contact (δ • P p) (S n (unit n • D)) (S n (lowering 1 n)) ≤ ε * unit n := by
  have := (hS 0).isNeutral
  have quarter := div_pos hε four_pos
  obtain ⟨D₁, hD₁, le, lt, hQ⟩ : ∃ D₁, IsTest D₁ ∧ D ≤ D₁ ∧ deg D₁ < 1 ∧ Q D₁ ≤ ε / 4 := by
    obtain ⟨F, hF, lim⟩ := hD.exists_test_above h0 supp
    obtain ⟨k, hk⟩ := (lim.tendsto_deg.eventually_lt_const lt).exists
    obtain ⟨θ, hθ, small⟩ := exists_between (lt_min quarter (sub_pos.2 hk))
    rw [lt_min_iff] at small
    obtain ⟨r, hr, r0, -, rd, -, rQ⟩ := (hF k).1.exists_test_completion hθ 0
    exact ⟨_, (hF k).1.add hr, le_add_of_le_of_nonneg (hF k).2 r0,
      by rw [deg_add (hF k).1.regular hr.regular]; linarith, by linarith⟩
  have nonneg := h0.trans le
  obtain ⟨d, small, hd, d1⟩ : ∃ d, (d - deg D₁) * wt D₁ < ε / 4 ∧ d ∈ Ioo (deg D₁) 1 :=
    (Eventually.and (nhdsWithin_le_nhds ((Continuous.tendsto' (by fun_prop) _ 0 (by simp)).eventually_lt_const quarter))
      (Ioo_mem_nhdsGT lt)).exists
  have hc := half_pos (hS 0).cap_pos
  filter_upwards [eventually_degGE_inf hS hD₁ nonneg hd p hδ quarter, eventually_unit_smul_le hD₁.regular hc,
    eventually_lowering_le ((deg_nonneg nonneg).trans hd.le) hc, eventually_deg_lowering d,
    eventually_disjoint_lowering hD₁.hasCompactSupport d] with n ht capX capY dg disj
  have pos := unit_pos n
  have dX := (IsDivisor.of_isTest hD₁ nonneg).smul pos.le
  have dY := isDivisor_lowering d n
  have roch := (hS n).roch.mono (M' := unit n • D₁ + lowering d n) fun u =>
    (add_le_add (capX u) (capY u)).trans_eq (add_halves c)
  have top := roch.sup_of_disjoint .zero dX dY disj (by simp)
    (by rw [zero_add, dX.deg_add dY, dg, deg_smul, (hS n).dim_eq]; nlinarith)
  rw [zero_add, zero_add, roch.map_zero (dX.add dY).1] at top
  have l := roch.anti ((IsDivisor.of_regular hD h0).smul pos.le) dX (smul_le_smul_of_nonneg_left le pos.le) dY.le_add_right
  have l' := roch.anti (isDivisor_lowering 1 n) dY (lowering_anti d1.le n) dX.le_add_left
  have mono := contact_le_of_ge (smul_nonneg hδ (P.nonneg p)) l l'
  rw [top, top_unique (top.ge.trans (sup_le_sup l l'))] at mono
  linarith [ht.2, IsNeutral.deg_nonpos ht.1, mul_lt_mul_of_pos_right small pos, mul_le_mul_of_nonneg_right hQ pos.le]

end Degree

end FontaineMazurTheory.BaseCurve
