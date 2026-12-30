import Gln.GaussianModel.MaassForms.TwoLegs.Square.InducedIdeleClasses

noncomputable section
namespace Maass.Legs.Square
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places Filter Topology MeasureTheory
open GaussianFoundations.Ideles (Place pnorm primeClass flow toFlow)
open scoped ENNReal Pointwise

theorem measure_difference_le {X : Type*} [MeasurableSpace X] {μ : Measure X} {B : ℕ → Set X} {η : ℝ≥0∞} (h : ∀ j, μ (B j) ≤ η) :
    μ {v | ∃ d, ∀ j, v ∈ B j ∨ v ∈ B (d + j)} ≤ 4 * η := by
  rw [Set.ofPred_exists, measure_iUnion_eq_iSup_accumulate]
  refine iSup_le fun n => ?_
  let f j := (toMeasurable μ (B j)).indicator (1 : X → ℝ≥0∞)
  have m j : Measurable (f j) := measurable_one.indicator (measurableSet_toMeasurable ..)
  have one {j v} (k : v ∈ B j) : f j v = 1 := Set.indicator_of_mem (subset_toMeasurable _ _ k) _
  have := mul_meas_ge_le_lintegral (μ := μ) (f := fun v => 2 * ∑ j ∈ .range (2 * (n + 1)), f j v) (by fun_prop) (n + 1 : ℕ)
  rw [lintegral_const_mul _ (by fun_prop), lintegral_finsetSum _ fun j _ => m j] at this
  refine (ENNReal.mul_le_mul_iff_right (a := (n + 1 : ℕ)) (by simp) (by simp)).1 (le_trans ?_ (this.trans ?_))
  · refine mul_le_mul' le_rfl (measure_mono fun v k => ?_)
    obtain ⟨d, l, k⟩ := Set.mem_accumulate.1 k
    have := Finset.card_nsmul_le_sum (.range (n + 1)) (fun j => f j v + f (d + j) v) 1 fun j _ => by obtain k | k := k j <;> simp [one k]
    rw [Finset.card_range, nsmul_one, Finset.sum_add_distrib] at this
    refine this.trans ((add_le_add (Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))) ?_).trans_eq (two_mul _).symm)
    exact (le_add_self.trans_eq (Finset.sum_range_add (f · v) d _).symm).trans (Finset.sum_le_sum_of_subset (Finset.range_mono (by omega)))
  · simp only [f, lintegral_indicator_one (measurableSet_toMeasurable ..), measure_toMeasurable]
    grw [Finset.sum_le_card_nsmul _ _ _ fun j _ => h j]
    apply le_of_eq; simp; ring

variable {F : Type} [Field F] [NumberField F]

open Ideles in
theorem conjugate_classes (two : Module.finrank ℚ F = 2) {p : Nat.Primes} {𝔭 𝔮 : Place F} (ne : 𝔭 ≠ 𝔮) (a : pnorm 𝔭 = p) (b : pnorm 𝔮 = p) :
    real F (Real.log p) ^ 2 / (primeClass 𝔭 * primeClass 𝔮) ∈ U F 1 := by
  have p0 := prime_pos p
  let q : Fˣ := .mk0 p.1 (mod_cast p.2.ne_zero)
  obtain ⟨y, e⟩ := mul_right_surjective (primeIdele 𝔭 * primeIdele 𝔮) (diag q * realIdele F (Real.log p + Real.log p))
  have ar : arch y.1 = 1 := by
    have := congrArg (fun x : Idele F => arch x.1) e
    simp only [Units.val_mul, map_mul, arch_primeIdele, mul_one, arch_realIdele, diag_val, q, Units.val_mk0, map_natCast] at this
    rw [this, two, show -(Real.log p + Real.log p) / (2 : ℕ) = -Real.log p by ring, Real.exp_neg, Real.exp_log p0, ← map_natCast (algebraMap ℝ _), ← map_mul,
      mul_inv_cancel₀ p0.ne', map_one]
  have le v : ‖ev v y.1‖ ≤ 1 := by
    have := congrArg (fun x : Idele F => ‖ev v x.1‖) e
    simp only [Units.val_mul, map_mul, norm_mul, ev_realIdele, mul_one, diag_val, q, Units.val_mk0, map_natCast] at this
    have small (h : pnorm v = p) : ‖(p.1 : v.adicCompletion F)‖ ≤ (pnorm v : ℝ)⁻¹ := by
      rw [← norm_lt_one_iff]; simpa only [map_natCast] using (norm_int_lt_iff v _).2 (mem_primesAbove.1 (mem_primesAbove_of_eq h))
    obtain rfl | h := eq_or_ne v 𝔭
    · simpa [ev_primeIdele_ne ne, a, p0] using this.trans_le (small a)
    obtain rfl | k := eq_or_ne v 𝔮
    · simpa [ev_primeIdele_ne h, b, p0] using this.trans_le (small b)
    · simpa [ev_primeIdele_ne h, ev_primeIdele_ne k] using this.trans_le (norm_nat_le ..)
  have one : inorm y = 1 := by simpa [a, b, Real.exp_add, Real.exp_neg, Real.exp_log p0, p.2.ne_zero] using congrArg inorm e
  refine ⟨y, mem_level.2 ⟨ar, fun v => ⟨(le v).antisymm ?_, (norm_sub_le_max ..).trans (by simpa using le v)⟩⟩, eq_div_of_mul_eq' ?_⟩
  · simpa [one] using inorm_le (x := y) (r := 1) ⟨ar ▸ max_le (by simp [pi_norm_le_iff_of_nonneg]) (by simp [pi_norm_le_iff_of_nonneg]), le⟩ {v}
  · refine (congrArg (QuotientGroup.mk' _) e).trans ?_
    rw [map_mul, QuotientGroup.mk'_apply, show (diag q : Cl F) = 1 from (QuotientGroup.eq_one_iff _).2 ⟨q, rfl⟩, one_mul, sq, ← real_add]; rfl

namespace Family
variable {L : Lin} [World L] [Sheaves L] [Places L] [HasCopies L] {Θ : Integers.Theta L} {Z : Flow} {div : Place F → L.Div} {ι : Type} {N : Cover Θ Z}
  (C : Family div ι N)

theorem not_normal (two : Module.finrank ℚ F = 2) (ker : ∀ c, (1, c) ∈ C.rel → c ∈ Ideles.U F 1) : ¬∀ g z c, (z, c) ∈ C.rel → (g * z * g⁻¹, c) ∈ C.rel := by
  intro normal
  let S : Set (Z × Cl F) := C.rel * ({1} : Set Z) ×ˢ (Ideles.U F 1 : Set (Cl F))
  have closed : IsClosed {a : Z × flow F | (a.1, (toFlow F).symm a.2 ^ 2) ∈ S} :=
    (C.closed.mul_right_of_isCompact (isCompact_singleton.prod Ideles.isCompact_U)).preimage (continuous_fst.prodMk ((map_continuous (toFlow F).symm).snd'.pow 2))
  have key (y : flow F) ε (e : 0 < ε) : ∃ (p : Nat.Primes) (𝔭 𝔮 : Place F) (k : Z) (t : ℝ), 𝔭 ≠ 𝔮 ∧ pnorm 𝔭 = p ∧ pnorm 𝔮 = p ∧
      (k, primeClass 𝔭 / primeClass 𝔮) ∈ C.rel ∧ dist 1 k < 4 * ε ∧ dist (toFlow F (primeClass 𝔭)) (y * (flow F).real t) < ε := by
    obtain ⟨Fr, conj⟩ := exists_frobenius N e
    have near : ∀ᶠ p : Nat.Primes in cofinite, ∀ 𝔭 : Place F, pnorm 𝔭 = p → ∃ z, (z, primeClass 𝔭) ∈ C.rel ∧ dist (Fr p) z < 2 * ε := by
      filter_upwards [C.factors.exists_selects (N.exists_period.and (conj.and (C.near_frobenius e)))] with p h 𝔭 deg
      obtain ⟨v, -, sel, ⟨u, m, pos⟩, a, b⟩ := h 𝔭 (mem_primesAbove_of_eq deg) ∅ (by simp)
      obtain ⟨w, c, a⟩ := a u m pos
      obtain ⟨g, eq⟩ := isConj_iff.1 c.symm
      obtain ⟨z, r, b⟩ := b u m pos 𝔭 ⟨deg, sel⟩
      exact ⟨_, normal g z _ r, by rw [← eq, dist_mul_right, dist_mul_left]; linarith [dist_triangle_left w z u]⟩
    have far : Tendsto (fun t => y * (flow F).real t) atTop (comap (flow F).pos atTop) :=
      tendsto_comap_iff.2 (by simpa [Function.comp_def] using tendsto_atTop_add_const_left _ ((flow F).pos y) tendsto_id)
    have most {Q : Nat.Primes → Prop} (h : ∀ᶠ p in cofinite, Q p) : ∀ᶠ x in most Θ.primes, Q x.1 :=
      most_le_likely (likely_of_ae (Q := fun x => Q x.1) (h.mono fun _ q => .of_forall fun _ => q))
    obtain ⟨t, x, 𝔭, ⟨near, split⟩, o, d⟩ := (far.eventually (hecke C.factors (most (near.and (C.factors.split_or_inert two))) e)).exists
    obtain ⟨𝔮, ne, deg⟩ : ∃ 𝔮, 𝔭 ≠ 𝔮 ∧ pnorm 𝔮 = x.1 := by
      obtain ⟨⟨a, b, ne, p, q⟩, -⟩ | ⟨-, a, p, q⟩ := split
      · exact (ne.ne_or_ne 𝔭).elim (fun n => ⟨a, n.symm, p⟩) fun n => ⟨b, n.symm, q⟩
      · obtain rfl := Finset.mem_singleton.1 (q ▸ o.2.mem)
        nlinarith [o.1, x.1.2.two_le]
    obtain ⟨z, r, a⟩ := near 𝔭 o.1
    obtain ⟨w, s, b⟩ := near 𝔮 deg
    exact ⟨_, 𝔭, 𝔮, z / w, t, ne, o.1, deg, div_mem r s, by
      rw [← dist_mul_right _ _ w, div_mul_cancel, one_mul]; linarith [dist_triangle_left w z (Fr x.1)], d⟩
  have square (y : flow F) (zero : (flow F).pos y = 0) : (toFlow F).symm y ^ 2 ∈ Ideles.U F 1 := by
    obtain ⟨⟨k, c⟩, r, ⟨_, w⟩, ⟨rfl, m⟩, e⟩ := closed.closure_subset <| (Metric.mem_closure_iff (a := ((1 : Z), y))).2 fun ε e => by
      obtain ⟨p, 𝔭, 𝔮, k, t, ne, a, b, r, small, d⟩ := key y (ε / 4) (by positivity)
      refine ⟨(k, toFlow F (primeClass 𝔭) / (flow F).real (Real.log p)), ⟨_, r, (1, _), ⟨rfl, inv_mem (conjugate_classes two ne a b)⟩, ?_⟩,
        max_lt (by dsimp only; linarith) ?_⟩
      · simp only [Prod.mk_mul_mk, mul_one, map_div, ContinuousMulEquiv.symm_apply_apply, Ideles.toFlow_symm_real, inv_div, div_pow]
        rw [← mul_div_assoc, div_mul_mul_cancel, ← sq]
      have := ((flow F).abs_pos_sub_le ..).trans_lt d
      simp only [Ideles.pos_toFlow, Ideles.pos_primeClass, a, Flow.pos_mul, zero, Flow.pos_real, zero_add] at this
      dsimp only
      rw [← dist_mul_right _ _ ((flow F).real (Real.log p)), div_mul_cancel]
      refine (dist_triangle_right _ _ (y * (flow F).real t)).trans_lt ?_
      rw [dist_mul_left, Flow.dist_real]; linarith
    simp only [Prod.mk_mul_mk, mul_one, Prod.mk.injEq] at e
    exact e.2 ▸ mul_mem (ker c (e.1 ▸ r)) m
  obtain ⟨p, 𝔭, 𝔮, -, -, ne, a, b, -⟩ := key 1 1 one_pos
  simpa using Ideles.independent (N := 1) ne (m := 2) (n := 2) (by
    simpa only [ContinuousMulEquiv.symm_apply_apply, div_pow, zpow_ofNat] using square (toFlow F (primeClass 𝔭 / primeClass 𝔮)) (by simp [a, b]))

theorem exact_frobenius {M : ℕ} (n : M ≠ 0) (ker : ∀ c, (1, c) ∈ C.rel → c ∈ Ideles.U F 1) {Q : PrimePlace L → Prop} (q : ∀ᶠ x in likely Θ.primes, Q x) :
    ∀ᶠ p in cofinite, ∀ 𝔭 ∈ primesAbove F p, ∃ v, Q (p, v) ∧ ∀ u ∈ N.act.periods v, Z.pos u = Real.log (pnorm 𝔭) → ∀ c, (u, c) ∈ C.rel →
      ∃ w ∈ Ideles.U F M, (u, primeClass 𝔭 * w) ∈ C.rel := by
  let S := C.rel.comap (.inr ..) ⊔ Ideles.U F M
  have closed : IsClosed (S : Set (Cl F)) := by
    rw [Subgroup.mul_normal]; exact (C.closed.preimage (Continuous.prodMk_right 1)).mul_right_of_isCompact Ideles.isCompact_U
  have zero c (m : c ∈ S) : Ideles.pos c = 0 := Ideles.pos_of_U (sup_le (c := Ideles.U F 1) (fun c => ker c) (Ideles.U_le (one_dvd M)) m)
  obtain ⟨O, o, lie⟩ := Ideles.lie_quotient (closed := closed) (zero := zero) n le_sup_right
  obtain ⟨ρ, pρ, ball⟩ := Metric.mem_nhds_iff.1 o
  set f := (Ideles.toQuotient S closed zero).map
  obtain ⟨I, ε, e, test⟩ := exists_finset_forall_le_imp_mem (Ideles.Facts.isCompact_preimage_pos (isCompact_singleton (x := 0)))
    ((Metric.isOpen_ball (x := 1) (ε := ρ / 2)).preimage (map_continuous f)) (fun i c => dist (C.A i c) (C.A i 1))
    (fun i => (C.code i).continuous.dist continuous_const) fun c p k => by
      have : f c = 1 := Ideles.toQuotient_eq_one.2 <| Subgroup.mem_sup_left <| C.mem_rel.2 ⟨Z.pos_one.trans p.symm, fun i d => by
        obtain ⟨z, r⟩ := C.surjective d
        rw [N.act.one_apply (C.mem ..), mul_comm, ← r.2, dist_le_zero.1 (k i), C.act_one r]⟩
      simpa [this] using pρ
  have : 0 < Module.finrank ℚ F := Module.finrank_pos
  obtain ⟨η, pη, lt⟩ := exists_pos_mul_lt (show (0 : ℝ) < 1 / Module.finrank ℚ F / 2 by positivity) (4 * I.card)
  choose t pt cong using fun i => (C.code i).congruent (η * (ε / 2)) (by positivity)
  filter_upwards [C.factors.exists_selects (q.and (I.eventually_all.2 fun i _ => C.dist_period i 1 (half_pos e))),
    eventually_primesAbove.2 (I.eventually_all.2 fun i _ => cong i)] with p ex cong 𝔭 above
  obtain ⟨v, good, sel, q, near⟩ := ex 𝔭 above _ <| (measure_difference_le fun j => (measure_biUnion_finset_le I _).trans <| I.sum_le_card_nsmul _ _ fun i m =>
    (C.factors.markov_val _ _ (mul_pos (pt i) (Real.exp_pos _)) (half_pos e) p 𝔭).trans (ENNReal.ofReal_le_ofReal ((div_le_iff₀ (half_pos e)).2
      (cong 𝔭 above i m 1 j)))).trans (le_trans (by simp [ENNReal.ofReal_mul, mul_assoc]) (ENNReal.ofReal_le_ofReal lt.le))
  refine ⟨v, q, fun u per pos c r => ?_⟩
  obtain ⟨y, rfl⟩ := mul_right_surjective (primeClass 𝔭) c
  obtain ⟨z, s⟩ := C.surjective (primeClass 𝔭)
  have py : Ideles.pos y = 0 := by simpa [pos] using r.1
  have small j (h : ∀ i ∈ I, dist (val v (C.A i (primeClass 𝔭 ^ j))) (val v (C.A i 1)) < ε / 2) : dist (f (y ^ j)) 1 < ρ / 2 :=
    test (y ^ j) (by simp [py]) fun i m => by
      have := near i m _ ((periodGroup N v).pow_mem per j) (primeClass 𝔭 ^ j) (by simp [pos])
      rw [← (N.act (z ^ j)).dist_eq (C.mem ..) (C.mem ..)]
      simp only [(C.mem_rel.1 (Prod.pow_mk u (y * primeClass 𝔭) j ▸ pow_mem r j)).2, (C.mem_rel.1 (Prod.pow_mk z (primeClass 𝔭) j ▸ pow_mem s j)).2, one_mul, mul_pow] at this ⊢
      linarith [h i m]
  have all (d : ℕ) : dist (f y ^ d) 1 < ρ := by
    simp only [Set.mem_ofPred_eq, not_exists, not_forall, not_or, Set.mem_iUnion, sel, true_and, not_le, one_mul] at good
    obtain ⟨j, a, b⟩ := good d
    rw [← dist_mul_right _ _ (f y ^ j), ← pow_add, one_mul, ← map_pow, ← map_pow]
    exact (dist_triangle_right _ _ 1).trans_lt (by linarith [small _ a, small _ b])
  obtain ⟨a, ma, w, mw, rfl⟩ := Subgroup.mem_sup.1 <| (Ideles.toQuotient_eq_one (c := y)).1 <| Subgroup.zpowers_eq_bot.1 <| lie (.zpowers (f y)) <| by
    rintro _ ⟨k, rfl⟩
    refine ball ?_
    obtain ⟨d, rfl | rfl⟩ := k.eq_nat_or_neg
    · simpa using all d
    · simpa using (dist_inv_inv ..).trans_lt (all d)
  exact ⟨w, mw, by simpa [mul_assoc, mul_comm w] using mul_mem (inv_mem (Subgroup.mem_comap.1 ma)) r⟩

end Family
end Maass.Legs.Square
