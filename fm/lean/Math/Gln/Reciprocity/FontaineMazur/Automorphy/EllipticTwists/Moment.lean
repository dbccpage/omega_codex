import Gln.Reciprocity.FontaineMazur.Automorphy.EllipticTwists.Curves
import Gln.Reciprocity.FontaineMazur.EllipticCurves.SatoTate.Main
import Gln.Reciprocity.FontaineMazur.EllipticCurves.SatoTate.IntegralJInvariant

noncomputable section

open NumberField Filter Topology

namespace FontaineMazurTheory.Automorphy.EllipticTwists

open Completion
open SatoTate (smallPrimes HasRealMean)

variable {F : Type} [Field F] [NumberField F] {W : WeierstrassCurve (𝓞 F)} {v : Place F} {f : Place F → ℝ} {m c C s : ℝ}

private theorem sum_mul_rpow_le (le : ∀ X, ∑ v ∈ smallPrimes F X, f v ≤ C) (hs : 0 ≤ s) (X : ℕ) :
    ∑ v ∈ smallPrimes F X, f v * RamanujanSelberg.q v ^ (-s) ≤ C := by
  suffices h : ∑ v ∈ smallPrimes F X, f v * (RamanujanSelberg.q v ^ (-s) - (X + 1 : ℕ) ^ (-s)) ≤ C * (1 - (X + 1 : ℕ) ^ (-s)) by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul] at h
    linarith [mul_le_mul_of_nonneg_right (le X) (Real.rpow_nonneg (X + 1).cast_nonneg (-s))]
  induction X with
  | zero =>
    rw [Finset.sum_eq_zero fun v mem => absurd ((HeightOneSpectrum.one_lt_absNorm v).trans_le (SatoTate.mem_smallPrimes.1 mem)) (by decide)]
    simp
  | succ X h =>
    rw [Finset.sum_subset (s₂ := smallPrimes F (X + 1)) (fun v mem => SatoTate.mem_smallPrimes.2 (SatoTate.mem_smallPrimes.1 mem).step)
      fun v mem out => by
        rw [SatoTate.mem_smallPrimes] at mem out
        rw [RamanujanSelberg.q, mem.antisymm (not_le.1 out), sub_self, mul_zero]] at h
    have anti : ((X + 1 + 1 : ℕ) : ℝ) ^ (-s) ≤ (X + 1 : ℕ) ^ (-s) := Real.rpow_le_rpow_of_nonpos (by positivity) (by simp) (by linarith)
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul] at h ⊢
    linarith [mul_le_mul_of_nonneg_right (le (X + 1)) (sub_nonneg.2 anti)]

variable (F) in
private theorem dirichletMean_const : HasDirichletMean (fun _ : Place F => 1) 1 := by
  have cusp : IsCuspidal fun (_ : Place F) (_ : Fin 1) => (1 : ℂ) := by
    refine ⟨fun _ => 1, ⟨continuous_const, fun _ _ => rfl, fun _ => ⟨1, by simp⟩, ⟨1, by simp⟩, fun i _ _ => by omega, one_ne_zero⟩,
      .of_forall fun v => ⟨by simp, fun _ _ _ => rfl, fun ϖ _ i le g => ?_⟩⟩
    have orbit (t : GL (Fin 1) (v.adicCompletion F)) : MulAction.orbit (RamanujanSelberg.KO v 1) (t : _ ⧸ RamanujanSelberg.KO v 1) = {(t : _ ⧸ RamanujanSelberg.KO v 1)} := by
      refine Set.range_eq_singleton fun k => Eq.trans (congrArg QuotientGroup.mk ?_) (QuotientGroup.mk_mul_of_mem t k.2)
      change k.1 * t = t * k.1
      ext a b : 2
      simp [Matrix.mul_apply, Subsingleton.elim a 0, Subsingleton.elim b 0, mul_comm]
    rw [RamanujanSelberg.hecke, orbit, finsum_mem_singleton]
    interval_cases i <;> simp [Multiset.esymm, Multiset.powersetCard_one]
  simpa using cusp.hasDirichletMean one_pos (by simp)

private theorem eventually_lt_of_hasRealMean (h : HasRealMean f m) (bound : ∀ᶠ v in cofinite, |f v| ≤ C) (lt : m < c) :
    ∀ᶠ s : ℝ in 𝓝[>] 1, (∑' v, f v * RamanujanSelberg.q v ^ (-s)) / Real.log (s - 1)⁻¹ < c := by
  obtain ⟨d, low, high⟩ := exists_between lt
  obtain ⟨B, le⟩ : ∃ B, ∀ X, ∑ v ∈ smallPrimes F X, (f v - d) ≤ B := by
    refine exists_bound_of_eventually (C := 0) ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [(SatoTate.hasRealMean_iff.1 h).eventually_lt_const low, (SatoTate.tendsto_card_smallPrimes F).eventually_gt_atTop 0] with X lt pos
    simpa using (div_le_iff₀' (Nat.cast_pos.2 pos)).1 lt.le
  have large : Tendsto (fun s : ℝ => Real.log (s - 1)⁻¹) (𝓝[>] 1) atTop :=
    Real.tendsto_log_atTop.comp <| tendsto_inv_nhdsGT_zero.comp <| tendsto_nhdsWithin_iff.2
      ⟨tendsto_sub_nhds_zero_iff.2 nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun s (hs : 1 < s) => sub_pos.2 hs⟩
  filter_upwards [((Tendsto.const_mul d (dirichletMean_const F)).add (large.const_div_atTop B)).eventually_lt_const (u := c) (by simpa),
    large.eventually_ge_atTop 0, self_mem_nhdsWithin] with s lt nonneg (hs : 1 < s)
  have zeta := Poles.summable_q (K := F) hs
  have sum : Summable fun v => f v * RamanujanSelberg.q v ^ (-s) := (zeta.abs.mul_left C).of_norm_bounded_eventually <|
    bound.mono fun v le => (abs_mul ..).trans_le (mul_le_mul_of_nonneg_right le (abs_nonneg _))
  have total := le_of_tendsto' ((sum.hasSum.sub (zeta.hasSum.mul_left d)).comp (SatoTate.tendsto_smallPrimes F)) (b := B) fun X => by
    simpa only [sub_mul, Function.comp_apply] using sum_mul_rpow_le le (zero_le_one.trans hs.le) X
  simp only [one_mul, ← mul_div_assoc, ← add_div] at lt
  exact lt.trans_le' (div_le_div_of_nonneg_right (sub_le_iff_le_add'.1 total) nonneg)

theorem primeMean_of_hasRealMean (h : HasRealMean f m) (bound : ∀ᶠ v in cofinite, |f v| ≤ C) : PrimeMean (inducedTrace f) m := by
  refine (hasDirichletMean_iff bound).1 (tendsto_order.2 ⟨fun c lt => ?_, fun c => eventually_lt_of_hasRealMean h bound⟩)
  simpa only [neg_mul, one_mul, tsum_neg, neg_div, neg_lt_neg_iff] using
    eventually_lt_of_hasRealMean (h.const_mul (-1)) (C := C) (c := -c) (bound.mono (by simp)) (by linarith)

open Elliptic in
private theorem hasRealMean_chebyshev (ne : W.Δ ≠ 0) (pole : ¬W.Δ ∣ W.c₄ ^ 3) {n : ℕ} (hn : n ≠ 0) :
    HasRealMean (fun v => (Polynomial.Chebyshev.U ℝ n).eval (deviation W v / 2)) 0 := by
  have := isElliptic_baseChange ne
  obtain ⟨ℓ, prime, large, image⟩ := exists_containsSpecialLinear (W.baseChange F) (not_hasComplexMultiplier ne pole)
  have := Fact.mk prime
  obtain ⟨ρ, h⟩ := exists_isTateRep ℓ (W.baseChange F)
  obtain ⟨ι, traces⟩ := (h.hasNormalisedTraces ne).exists_hasTraces
  obtain ⟨m, mean, occurs⟩ := traces.exists_mean hn
  obtain rfl : m = 0 := by_contra fun pos => (occurs pos).elim <| SatoTate.RankTwo.not_isSummand_symmetric (ρ := cohomology ρ)
    (fun H _ ⟨_, ne, eigen⟩ => ne (h.eq_zero_of_finiteIndex image large H eigen)) hn
  simpa using mean

theorem primeMean_pow_four (ne : W.Δ ≠ 0) (singular : (reduction W v).Δ = 0) (node : (reduction W v).c₄ ≠ 0) :
    PrimeMean (inducedTrace (curveTrace W ^ 4)) 2 := by
  have pole : ¬W.Δ ∣ W.c₄ ^ 3 := fun dvd => pow_ne_zero 3 node <| zero_dvd_iff.1 <| by
    rw [← singular, reduction, WeierstrassCurve.map_Δ, WeierstrassCurve.map_c₄, ← map_pow]
    exact map_dvd _ dvd
  have mean := ((hasRealMean_chebyshev ne pole four_ne_zero).add ((hasRealMean_chebyshev ne pole two_ne_zero).const_mul 3)).add (.const 2)
  refine primeMean_of_hasRealMean (C := 2 ^ 4) (mean.congr ?_ (by simp))
    ((eventually_abs_curveTrace_le ne).mono fun v le => (abs_pow ..).trans_le (pow_le_pow_left₀ (abs_nonneg _) le 4))
  filter_upwards [Elliptic.eventually_deviation_eq ne, eventually_reduction_Δ_ne_zero ne] with v eq smooth
  rw [eq.2, ← curveTrace_eq_traceAt smooth]
  simp [Polynomial.Chebyshev.U_eq ℝ 4, Polynomial.Chebyshev.U_eq ℝ 3, Polynomial.Chebyshev.U_two]
  ring

end FontaineMazurTheory.Automorphy.EllipticTwists
