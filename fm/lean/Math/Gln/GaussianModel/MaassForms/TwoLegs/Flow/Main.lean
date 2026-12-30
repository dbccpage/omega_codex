import Gln.GaussianModel.MaassForms.TwoLegs.Flow.Congruence
import Gln.GaussianModel.MaassForms.TwoLegs.Flow.FiniteGroupCodes
import Gln.GaussianModel.MaassForms.TwoLegs.Covers.PlacesOverPrimes

noncomputable section
namespace Maass.Legs.Flowing
open GaussianFoundations GaussianFoundations.Integers Filter Topology MeasureTheory NumberField
open Ideles (Place pnorm)
open Motives.Fields (IsFrob isFrob_pnorm)
open scoped Classical

variable {τ : Scale} {F : Type} [Field F] [NumberField F] {L : Lin} [World L]

theorem exists_isFrob [IsGalois ℚ F] {p : Nat.Primes} {𝔭 : Place F} (m : 𝔭 ∈ primesAbove F p) : ∃ g, IsFrob p 𝔭 g := by
  rw [mem_primesAbove] at m
  obtain ⟨g, h⟩ := IsArithFrobAt.exists_of_isInvariant ℤ (F ≃ₐ[ℚ] F) 𝔭.asIdeal
  have := Fact.mk p.2
  have e : Ideal.span {(p.1 : ℤ)} = 𝔭.asIdeal.under ℤ :=
    Ideal.IsMaximal.eq_of_le inferInstance Ideal.IsPrime.ne_top' ((Ideal.span_singleton_le_iff_mem _).2 (by simpa using m))
  exact ⟨g, m, fun x => by simpa [← e, Int.card_ideal_quot] using h x⟩

theorem pnorm_le_of_isFrob {p : Nat.Primes} {𝔭 : Place F} (h : IsFrob p 𝔭 1) : pnorm 𝔭 ≤ p := by
  let := Ideal.Quotient.field 𝔭.asIdeal
  have := Fintype.ofFinite (𝓞 F ⧸ 𝔭.asIdeal)
  rw [pnorm, Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card, ← FiniteField.X_pow_card_sub_X_natDegree_eq (𝓞 F ⧸ 𝔭.asIdeal) p.2.one_lt]
  refine Polynomial.card_le_degree_of_subset_roots fun x _ => (Polynomial.mem_roots (FiniteField.X_pow_card_sub_X_ne_zero _ p.2.one_lt)).2 ?_
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  simpa [sub_eq_zero] using (Ideal.Quotient.eq.2 (h.sub_mem x)).symm

variable [Sheaves L] [Places L] [HasBlocks] {𝓦 : Wide τ F L} {D : PrimeDivisors L Nat.Primes}

theorem isTwisted_value (H : ExactLine 𝓦.toMatrices) (fac : Factors D fun 𝔭 => 𝓦.div (some 𝔭)) (u : Dial L) {X : Marked F L} (z : X 0 = ⊤)
    (o : ∀ b, On u.sitesᶜ (X b)) (two : ∀ g : F ≃ₐ[ℚ] F, g * g = 1) {frob : Nat.Primes → F ≃ₐ[ℚ] F}
    (fr : ∀ᶠ p in cofinite, (primesAbove F p).card ≤ 2 ∧ ∀ 𝔭 ∈ primesAbove F p, IsFrob p 𝔭 (frob p)) :
    IsTwisted D frob fun g t => value 𝓦.toMatrices u (conj g⁻¹ X) (Real.exp t) 0 where
  uniformContinuous g := (LipschitzWith.of_dist_le_mul (K := 2) fun s t => by
    simpa [Real.dist_eq] using H.dist_value_log u s.exp_pos t.exp_pos (conj_zero z g⁻¹) fun _ => o _).uniformContinuous
  cheap g _ e := (exists_bdl_near_value_ht_le H (conj_zero z g⁻¹) u (fun _ => o _) e).imp fun _ h t => h _ t.exp_pos
  crosses g ε e := by
    obtain ⟨h, h0, k⟩ := exists_congruent H (conj_zero z g⁻¹) u (fun _ => o _) two (ε := ε / 2 * ε) (by positivity)
    refine ⟨h, h0, ?_⟩
    filter_upwards [fr, fac.ae_selects, (Nat.Primes.coe_nat_injective.tendsto_cofinite.mono_right Nat.cofinite_eq_atTop.le).eventually k]
      with p ⟨card, fr⟩ sel k t
    have p0 := prime_pos p
    rw [mul_inv_rev, inv_inv, ← conj_conj, ← sub_eq_add_neg, Real.exp_sub, Real.exp_log p0]
    have l 𝔭 (m : 𝔭 ∈ primesAbove F p) := k _ p.2 𝔭 (fr 𝔭 m) (Real.exp t / p) (by positivity)
    simp only [mul_div_cancel₀ _ p0.ne', ← mul_div_assoc h, ← div_le_iff₀ e] at l
    replace l := (measure_biUnion_finset_le _ _).trans <| Finset.sum_le_card_nsmul _ _ _ fun 𝔭 m =>
      (fac.markov_thickDist _ _ (by positivity) e p 𝔭).trans (ENNReal.ofReal_le_ofReal (l 𝔭 m))
    grw [card, two_nsmul, ← ENNReal.ofReal_add (by positivity) (by positivity), add_halves] at l
    exact l.trans' (measure_mono_ae (sel.mono fun v ⟨𝔭, s⟩ m => Set.mem_iUnion₂.2 ⟨𝔭, s.mem, s, m⟩))

instance [ExactLines] : HasFlows where
  out {τ F _ _ L _ _ _ _} Θ 𝓦 u ι X two fac c h := by
    have : Algebra.IsQuadraticExtension ℚ F := ⟨two⟩
    have card := (IsGalois.card_aut_eq_finrank ℚ F).trans two
    obtain ⟨σ, ne, all⟩ := (Nat.card_eq_two_iff' 1).1 card
    have fr : ∀ᶠ p : Nat.Primes in cofinite, (primesAbove F p).card ≤ 2 ∧ ∀ 𝔭 ∈ primesAbove F p, IsFrob p 𝔭 (if Splits F p then 1 else σ) := by
      filter_upwards [fac.split_or_inert two]
      rintro p (⟨s, 𝔭, 𝔮, -, a, b, e⟩ | ⟨s, 𝔭, a, e⟩)
      · rw [e]; exact ⟨Finset.card_le_two, by simpa [s] using ⟨a ▸ isFrob_pnorm 𝔭, b ▸ isFrob_pnorm 𝔮⟩⟩
      obtain ⟨g, k⟩ := exists_isFrob (e ▸ Finset.mem_singleton_self 𝔭)
      obtain rfl := all g fun e => (pnorm_le_of_isFrob (e ▸ k)).not_gt (a ▸ lt_self_pow₀ p.2.one_lt one_lt_two)
      rw [e]; simpa [s]
    have := c.to_subtype
    have line (Y : Set.range X) : Y.1 0 = ⊤ ∧ ∀ a, On u.sitesᶜ (Y.1 a) := Y.2.elim fun i e => e ▸ h i
    filter_upwards [eventually_subgroup (fun Y => isTwisted_value (ExactLines.out 𝓦) fac u (line Y).1 (line Y).2
      (fun g => by rw [← sq, ← card, pow_card_eq_one']) fr) fun g => or_iff_not_imp_left.2 (all g)] with N ⟨mem, H, closed, index, act, frob⟩
    refine ⟨H, fun i s p => ?_, closed, index, fun z m i s p => ?_, by simpa [ne] using frob⟩
    · simpa [Real.exp_log p] using mem ⟨_, i, rfl⟩ 1 (Real.log s)
    · simpa [Real.exp_log p, Real.exp_add, Flow.exp, mul_comm] using act z m ⟨_, i, rfl⟩ 1 (Real.log s)

end Maass.Legs.Flowing
