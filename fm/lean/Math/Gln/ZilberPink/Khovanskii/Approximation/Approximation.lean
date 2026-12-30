import Mathlib
import Gln.ZilberPink.Khovanskii.IndexedPointStatements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace KhovanskiiBound.L

open Finset

theorem lowDimApproximation_of_parameterReduction : PfaffianCalculusFacts → ParameterReductionStep → LowDimApproximation := by
  classical
  intro alg step c K m ι A μ _ _ _ S κ ρ L H Par F pt P hs hb hm hκ r0 r1
  induction m generalizing ι μ S L H Par F pt P with
  | zero =>
    rcases P.eq_empty_or_nonempty with rfl | hP
    · exact ⟨∅, ⟨subset_rfl, by simp⟩, ⊥, by simp, by simp⟩
    obtain ⟨b, -, P', h1, h2⟩ := alg.2.1 _ _ P (P.image pt) (fun a b => pt a = b)
      (fun a ha => ⟨_, mem_image_of_mem _ ha, rfl⟩) hP
    have h3 := (K.out hs.1).2.2.2.2.2 H (P.image pt) hs.2.1 (forall_mem_image.2 fun a ha =>
      ⟨fun i => (hs.2.2 a ha).1 i (by simp [card_eq_zero.1 hm]), (hs.2.2 a ha).2⟩)
    exact ⟨P', ⟨h1.1, h1.2.trans (by gcongr; simpa using h3)⟩, Submodule.span ℝ {fun l => F l b},
      (finrank_span_le_card _).trans (by simp), fun a ha => ⟨_, Submodule.mem_span_singleton_self _,
        fun l => by simp [h2 a ha]; positivity⟩⟩
  | succ m ih =>
    rcases P.eq_empty_or_nonempty with rfl | hP
    · exact ⟨∅, ⟨subset_rfl, by simp⟩, ⊥, by simp, by simp⟩
    obtain ⟨L', H', Par', F', pt', P', h1, h2, h3, h4, h5⟩ := step c K ι A μ S κ ρ L H Par F pt P hs hb
      (card_pos.1 (by omega)) hκ r0 r1 hP
    obtain ⟨P'', h6, V, h7, h8⟩ := ih _ _ _ L' H' Par' F' pt' P' h2 h3 (by omega)
      (hκ.trans Nat.lt_two_pow_self)
    rw [show tw (m + c) (2 ^ S) = tw (m + 1 + c) S from (alg.2.2 (m + c) 1 S 0).1.trans
      (by rw [add_right_comm])] at h6 h8
    have h9 : (tw 2 S : ℝ) ≤ tw (m + 1 + c) S := by
      exact_mod_cast (alg.2.2 _ _ S S).2.1 (K.two.trans (Nat.le_add_left _ _)) le_rfl
    have h10 : (1 : ℝ) ≤ tw 2 S := by exact_mod_cast Nat.one_le_two_pow
    generalize (tw (m + 1 + c) S : ℝ) = X at *
    have h11 : 0 < X := by linarith
    refine ⟨P'', ⟨h6.1.trans h1.1, h1.2.trans ((mul_le_mul (div_le_div_of_nonneg_right h9 (by positivity))
      h6.2 (by positivity) (by positivity)).trans_eq (by field_simp; ring))⟩, LinearMap.range (∑ i : Fin (κ + 1),
        LinearMap.funLeft ℝ ℝ (Prod.mk i) ∘ₗ V.subtype ∘ₗ LinearMap.proj (φ := fun _ => V) i),
      (LinearMap.finrank_range_le _).trans ?_, fun a ha => ?_⟩
    · rw [Module.finrank_pi_fintype, sum_const, card_fin, pow_succ']
      exact Nat.mul_le_mul_left _ h7
    obtain ⟨b, b1, b2⟩ := h5 a (h6.1 ha)
    obtain ⟨v, hv, h12⟩ := h8 a ha
    refine ⟨_, ⟨fun i => b i • ⟨v, hv⟩, rfl⟩, fun l => (abs_sub_le _ _ _).trans ((add_le_add (b2 l)
      (?_ : _ ≤ X * ((2 * X) ^ m * ρ ^ (κ + 1)))).trans ?_)⟩
    · simp only [LinearMap.sum_apply, Finset.sum_apply, ← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => ?_).trans ((sum_mul _ _ _).ge.trans
        (mul_le_mul_of_nonneg_right (b1.trans h9) (by positivity))))
      change |_ - b i * v (i, l)| ≤ _
      rw [← mul_sub, abs_mul]
      exact mul_le_mul_of_nonneg_left (h12 _) (abs_nonneg _)
    · have h13 := mul_le_mul_of_nonneg_right (h9.trans (le_mul_of_one_le_right h11.le
        (one_le_pow₀ (n := m) (by linarith : 1 ≤ 2 * X)))) (pow_pos r0 (κ + 1)).le
      rw [pow_succ (2 * X)]
      generalize (2 * X) ^ m = Y at *
      generalize ρ ^ (κ + 1) = r at *
      linarith

end KhovanskiiBound.L
