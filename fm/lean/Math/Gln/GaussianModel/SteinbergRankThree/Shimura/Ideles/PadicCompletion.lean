import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.Places.PadicCompletion
import Mathlib.NumberTheory.Padics.RingHoms

namespace SteinbergRankThree
open GaussianFoundations.Ideles NumberField

variable {F : Type} [Field F] [NumberField F] {p : ℕ} [P : Fact p.Prime] (j : F →+* ℚ_[p])

theorem exists_padicPrime : ∃ w : Place F, pnorm w = p ∧ ∀ n : ℕ, ∀ a ∈ w.asIdeal ^ n, ‖j a‖ ≤ (p : ℝ)⁻¹ ^ n := by
  let J : 𝓞 F →+* ℤ_[p] := (j.comp (algebraMap _ _)).codRestrict (PadicInt.subring p) fun a => by
    obtain ⟨y, e⟩ := (IsIntegrallyClosed.isIntegral_iff (R := ℤ_[p])).1 (map_isIntegral_int j a.isIntegral_coe).tower_top
    exact (congrArg norm e).ge.trans y.2
  have s := ZMod.ringHom_surjective (PadicInt.toZMod.comp J)
  refine ⟨⟨RingHom.ker (PadicInt.toZMod.comp J), RingHom.ker_isPrime _, (Submodule.ne_bot_iff _).2 ⟨p, by simp, mod_cast P.1.ne_zero⟩⟩,
    (Nat.card_congr (RingHom.quotientKerEquivOfSurjective s).toEquiv).trans (Nat.card_zmod p), fun n a m => ?_⟩
  simp only [← RingHom.comap_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p] at m
  have := Ideal.le_comap_pow _ _ m
  rw [Ideal.mem_comap, Ideal.span_singleton_pow, ← PadicInt.norm_le_pow_iff_mem_span_pow] at this
  exact le_of_le_of_eq this (by simp)

theorem exists_padicCompletion : ∃ w : Place F, pnorm w = p ∧ ∃ e : w.adicCompletion F ≃+* ℚ_[p], (∀ x, ‖e x‖ = ‖x‖) ∧ ∀ a, e (algebraMap F _ a) = j a := by
  obtain ⟨w, e, h⟩ := exists_padicPrime j
  simp only [← norm_le_pow_iff, e] at h
  have one : (1 : ℝ) < p := mod_cast P.1.one_lt
  obtain ⟨φ, k⟩ := Places.exists_padicEquiv e <| by
    obtain ⟨n, k⟩ := exists_norm_eq_zpow (Nat.cast_ne_zero (R := w.adicCompletion F).2 P.1.ne_zero)
    have a := (norm_le_pow_iff w (pnorm w) 1).2 (by simpa using Ideal.absNorm_mem _)
    have b := h 2 p
    simp only [e, map_natCast, k, Padic.norm_p, ← zpow_natCast, inv_zpow'] at a b
    simp only [← zpow_neg_one, zpow_le_zpow_iff_right₀ one] at a b
    rw [k, e, show n = -1 by omega, zpow_neg_one]
  refine ⟨w, e, φ.symm, fun x => by rw [← k, φ.apply_symm_apply], RingHom.congr_fun (f := φ.symm.toRingHom.comp (algebraMap F _))
    (IsFractionRing.ringHom_ext (A := 𝓞 F) fun a => eq_of_forall_dist_le fun ε pos => ?_)⟩
  obtain ⟨n, l⟩ := exists_pow_lt w pos
  obtain ⟨x, hx⟩ := φ.surjective (algebraMap F _ a)
  obtain ⟨m, (d : ‖x - m‖ < _)⟩ := PadicInt.denseRange_intCast.exists_dist_lt (⟨x, by rw [← k, hx]; exact norm_int_le w a⟩ : ℤ_[p])
    (ε := (p : ℝ)⁻¹ ^ n) (by positivity)
  have := h n (a - m) (by rw [← k, map_sub, hx] at d; simpa using d.le)
  refine (IsUltrametricDist.dist_triangle_max _ (m : ℚ_[p]) _).trans ((max_le ?_ ?_).trans (e ▸ l).le)
  · rw [dist_eq_norm]; convert d.le using 3; exact φ.symm_apply_eq.2 hx.symm
  · rw [dist_eq_norm']; simpa using this

end SteinbergRankThree
