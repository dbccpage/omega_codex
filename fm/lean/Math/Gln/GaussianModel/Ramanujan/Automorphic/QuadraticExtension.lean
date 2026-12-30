import Mathlib

namespace RamanujanBound.Cusp
open NumberField IsDedekindDomain Ideal
variable {E : Type} [Field E] [NumberField E] {u v : HeightOneSpectrum (𝓞 E)}

theorem exists_coefficients (ne : u ≠ v) : ∃ a b : 𝓞 E, (∀ x, x * x - (b + a * x) ∉ v.asIdeal) ∧ a ∈ u.asIdeal ∧ u.asIdeal ^ 2 ⊔ span {b} = u.asIdeal := by
  have := finiteQuotientOfFreeOfNeBot _ v.ne_bot
  obtain ⟨c, hc⟩ := not_forall.1 (mt (Finite.injective_iff_surjective (f := fun x : 𝓞 E ⧸ v.asIdeal => x * x - x)).2 fun h =>
    zero_ne_one (@h 0 1 (by simp)))
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
  obtain ⟨π, e⟩ := exists_sup_span_eq (pow_le_self (I := u.asIdeal) two_ne_zero) (pow_ne_zero 2 u.ne_bot)
  obtain ⟨a, p, d, q, s⟩ := ((u.isCoprime_of_ne v ne).pow_left (m := 2)).exists
  obtain rfl := eq_sub_of_add_eq' s
  refine ⟨a, π + a * (c - π), fun x m => hc ⟨x, Ideal.Quotient.eq.2 ?_⟩, pow_le_self two_ne_zero p, .trans ?_ e⟩
  · convert add_mem m (mul_mem_right (π - c - x) _ q) using 1; ring
  · have (I : Ideal (𝓞 E)) : a * (c - π) ∈ u.asIdeal ^ 2 ⊔ I := mem_sup_left (mul_mem_right _ _ p)
    refine le_antisymm ?_ ?_ <;> refine sup_le le_sup_left ((span_singleton_le_iff_mem _).2 ?_)
    · exact add_mem (mem_sup_right (mem_span_singleton_self _)) (this _)
    · exact (Ideal.add_mem_iff_left _ (this _)).1 (mem_sup_right (mem_span_singleton_self _))

section
variable {L : Type} [Field L] [NumberField L] [Algebra E L] {a b : 𝓞 E} {θ : 𝓞 L}

theorem absNorm_le {J : Ideal (𝓞 L)} (ne : J ≠ ⊤) (l : v.asIdeal.map (algebraMap _ _) ≤ J) : v.asIdeal.absNorm ≤ J.absNorm ∧
    (θ * θ = algebraMap _ _ b + algebraMap _ _ a * θ → J.absNorm ≤ v.asIdeal.absNorm → ∃ x, x * x - (b + a * x) ∈ v.asIdeal) := by
  have : Finite (𝓞 L ⧸ J) := finiteQuotientOfFreeOfNeBot J (ne_bot_of_le_ne_bot (map_ne_bot_of_ne_bot v.ne_bot) l)
  have e := v.isMaximal.eq_of_le (comap_ne_top _ ne) (le_comap_of_map_le l)
  have i := quotientMap_injective' (H := e.le) e.ge
  refine ⟨(Nat.card_le_card_of_injective _ i :), fun h l => ?_⟩
  obtain ⟨x, p⟩ := (i.bijective_of_nat_card_le l).2.comp Ideal.Quotient.mk_surjective θ
  rw [Function.comp_apply, quotientMap_mk] at p
  refine ⟨x, e.ge (Ideal.Quotient.eq_zero_iff_mem (I := J) |>.1 ?_)⟩
  simpa only [map_sub, map_add, _root_.map_mul, p, sub_eq_zero] using congrArg (Ideal.Quotient.mk J) h

variable (d : Module.finrank E L = 2) (h : θ * θ = algebraMap _ _ b + algebraMap _ _ a * θ)

variable (L v) in
theorem exists_over : ∃ w : HeightOneSpectrum (𝓞 L), v.asIdeal.map (algebraMap _ _) ≤ w.asIdeal := by
  obtain ⟨P, p, o⟩ := (inferInstance : Nonempty (v.asIdeal.primesOver (𝓞 L)))
  exact ⟨⟨P, p, ne_bot_of_liesOver_of_ne_bot v.ne_bot P⟩, map_le_of_le_comap o.over.le⟩

include d in
theorem absNorm_map (I : Ideal (𝓞 E)) : (I.map (algebraMap _ (𝓞 L))).absNorm = I.absNorm ^ 2 := by
  rw [absNorm_algebraMap, ← d, IsFractionRing.finrank_eq (𝓞 E) E (𝓞 L) L]

include d h
theorem exists_inert (no : ∀ x, x * x - (b + a * x) ∉ v.asIdeal) : ∃ w : HeightOneSpectrum (𝓞 L), v.asIdeal.map (algebraMap _ _) = w.asIdeal := by
  obtain ⟨w, l⟩ := exists_over v L
  obtain ⟨J, e⟩ := dvd_iff_le.2 l
  obtain rfl | ne := eq_or_ne J ⊤
  · exact ⟨w, by simpa using e⟩
  have p := (absNorm_le (a := a) (b := b) (θ := θ) ne (le_of_dvd (Dvd.intro_left _ e.symm))).1
  have q := absNorm_map d v.asIdeal
  rw [e, _root_.map_mul] at q
  exact ((absNorm_le w.isPrime.ne_top l).2 h (by nlinarith [HeightOneSpectrum.one_lt_absNorm v])).elim fun x m => (no x m).elim

theorem exists_ramified (m : a ∈ u.asIdeal) (s : u.asIdeal ^ 2 ⊔ span {b} = u.asIdeal) :
    ∃ t : HeightOneSpectrum (𝓞 L), u.asIdeal.map (algebraMap _ _) = t.asIdeal ^ 2 := by
  obtain ⟨t, l⟩ := exists_over u L
  have ma := l (mem_map_of_mem _ m)
  have : θ ∈ t.asIdeal := or_self_iff.1 <| t.isPrime.mem_or_mem <|
    h ▸ add_mem (l (mem_map_of_mem _ (s.le (mem_sup_right (mem_span_singleton_self b))))) (mul_mem_right _ _ ma)
  obtain ⟨J, e⟩ : t.asIdeal ^ 2 ∣ u.asIdeal.map (algebraMap _ _) := by
    rw [dvd_iff_le, ← s, Ideal.map_sup, Ideal.map_pow, map_span, Set.image_singleton, sup_le_iff, span_singleton_le_iff_mem]
    exact ⟨pow_right_mono l 2, by simpa only [sq, sub_mul, h, add_sub_cancel_right] using mul_mem_mul (sub_mem this ma) this⟩
  have p := Nat.pow_le_pow_left (absNorm_le (a := a) (b := b) (θ := θ) t.isPrime.ne_top l).1 2
  have q := absNorm_map d u.asIdeal
  have r := Nat.one_le_pow 2 _ (HeightOneSpectrum.one_lt_absNorm u).le
  rw [e, _root_.map_mul, _root_.map_pow] at q
  exact ⟨t, by rw [e, absNorm_eq_one_iff.1 (show J.absNorm = 1 by apply le_antisymm <;> nlinarith), mul_top]⟩

end

theorem exists_quadratic (ne : u ≠ v) : ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra E L), Module.finrank E L = 2 ∧
    (∃ t : HeightOneSpectrum (𝓞 L), u.asIdeal.map (algebraMap _ _) = t.asIdeal ^ 2) ∧
      ∃ w : HeightOneSpectrum (𝓞 L), v.asIdeal.map (algebraMap _ _) = w.asIdeal := by
  obtain ⟨a, b, no, m, s⟩ := exists_coefficients ne
  have int {L : Type} [Field L] [Algebra E L] (x : L) (e : x * x = algebraMap _ _ b + algebraMap _ _ a * x) :
      ∃ θ : 𝓞 L, θ * θ = algebraMap _ _ b + algebraMap _ _ a * θ :=
    ⟨⟨x, isIntegral_trans (A := 𝓞 E) x ⟨.X ^ 2 - (.C b + .C a * .X), by monicity!, by simp [sq, e]⟩⟩, RingOfIntegers.ext e⟩
  obtain ⟨L, _, _, d, x, e⟩ : ∃ (L : Type) (_ : Field L) (_ : Algebra E L), Module.finrank E L = 2 ∧
      ∃ x : L, x * x = algebraMap E _ b + algebraMap E _ a * x := by
    have : Fact (∀ r : E, r ^ 2 ≠ b + a * r) := ⟨fun r e => (int r ((sq r).symm.trans e)).elim fun x (e : x * x = b + a * x) => no x (by simp [e])⟩
    exact ⟨QuadraticAlgebra E b a, inferInstance, inferInstance, QuadraticAlgebra.finrank_eq_two .., ⟨0, 1⟩, by ext <;> simp⟩
  have := Module.finite_of_finrank_eq_succ d
  have := NumberField.of_module_finite E L
  obtain ⟨θ, h⟩ := int x e
  exact ⟨L, _, this, _, d, exists_ramified d h m s, exists_inert d h no⟩

end RamanujanBound.Cusp
