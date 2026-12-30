import Gln.GaussianModel.RankTwo.Automorphic.FourthMoment.Defs

noncomputable section
namespace Automorphic.Fourth.Sums
open NumberField Finset
open GaussianFoundations.Statement.Hecke (coprime_span exists_lift)
open scoped Classical
variable {F : Type} [Field F] [NumberField F] {𝔠 : Ideal (𝓞 F)}

theorem exists_of_mem_chars {χ} (h : χ ∈ chars 𝔠) : ∃ η : MulChar (𝓞 F ⧸ 𝔠) ℂ, η ∘ Ideal.Quotient.mk 𝔠 = χ := by
  obtain ⟨ψ, -, rfl, rfl⟩ := mem_chars.1 h
  exact exists_mulChar ψ

variable (n : 𝔠 ≠ ⊥)
include n

theorem card_chars_le : #(chars 𝔠) ≤ totient 𝔠 := by
  have := Ideal.finiteQuotientOfFreeOfNeBot 𝔠 n
  have := Fintype.ofFinite (MulChar (𝓞 F ⧸ 𝔠) ℂ)
  rw [totient, ← MulChar.card_eq_card_units_of_hasEnoughRootsOfUnity _ ℂ, Nat.card_eq_fintype_card]
  exact card_le_card_of_surjOn (fun η : MulChar _ ℂ => η ∘ Ideal.Quotient.mk 𝔠) fun χ h => by simpa using exists_of_mem_chars h

section
variable [Fintype (𝓞 F ⧸ 𝔠)]

theorem card_le_of_span {s : Finset (𝓞 F ⧸ 𝔠)} (f : 𝓞 F ⧸ 𝔠 → 𝓞 F ⧸ 𝔠) {m : ℕ} (h : ∀ y ∈ s, #{x ∈ s | f x ∣ f y ∧ f y ∣ f x} ≤ m) :
    #s ≤ m * #(divisors 𝔠) := by
  refine (card_le_mul_card_image (f := fun x => (Ideal.span {f x}).comap (Ideal.Quotient.mk 𝔠)) s m
    (forall_mem_image.2 fun y m => (card_le_card (monotone_filter_right _ fun x _ e => ?_)).trans (h y m))).trans
      (Nat.mul_le_mul_left _ (card_le_card (image_subset_iff.2 fun x _ => (mem_divisors n).2 (Ideal.dvd_iff_le.2 fun z m => ?_))))
  · replace e := Ideal.comap_injective_of_surjective _ Ideal.Quotient.mk_surjective e
    exact ⟨Ideal.span_singleton_le_span_singleton.1 e.ge, Ideal.span_singleton_le_span_singleton.1 e.le⟩
  · simp [Ideal.Quotient.eq_zero_iff_mem.2 m]

theorem absNorm_le_totient : 𝔠.absNorm ≤ totient 𝔠 * #(divisors 𝔠) := by
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, totient, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  refine card_le_of_span n id fun y _ => card_le_card_of_surjOn (fun u : (𝓞 F ⧸ 𝔠)ˣ => y * u) fun x h => ?_
  obtain ⟨⟨b, e⟩, a, rfl⟩ : x ∣ y ∧ y ∣ x := (mem_filter.1 h).2
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  have mem {z} : z ∈ Ideal.torsionOf (𝓞 F) _ y ↔ Ideal.Quotient.mk 𝔠 z * y = 0 := by simp [Algebra.smul_def]
  obtain ⟨z, m, c⟩ := exists_lift (a := a) (coprime_span.2 ⟨b, mem.2 (by rw [map_sub, map_mul, map_one]; linear_combination -e)⟩) n
    fun z m => mem.2 (by simp [Ideal.Quotient.eq_zero_iff_mem.2 m])
  obtain ⟨w, c⟩ := coprime_span.1 c
  exact ⟨.mkOfMulEqOne (Ideal.Quotient.mk 𝔠 (a + z)) (Ideal.Quotient.mk 𝔠 w) (Ideal.Quotient.eq.2 c), mem_univ _, by
    simp only [Units.val_mkOfMulEqOne, map_add]; linear_combination mem.1 m⟩

theorem card_roots_le : #{x : 𝓞 F ⧸ 𝔠 | x ^ 2 = 1} ≤ (Ideal.span {(2 : 𝓞 F)}).absNorm * #(divisors 𝔠) := by
  refine card_le_of_span n (· - 1) fun y m => (card_le_card_of_injOn (t := {z | 2 * z = 0}) (· - y) (fun x h => ?_) sub_left_injective.injOn).trans ?_
  · simp only [coe_filter, mem_filter, mem_univ, true_and] at h m ⊢
    obtain ⟨h, ⟨a, e⟩, b, f⟩ := h
    show 2 * (x - y) = 0
    linear_combination (y + 1) * f - (x + 1) * e + b * m - a * h
  · let f := AddMonoidHom.mulLeft (2 : 𝓞 F ⧸ 𝔠)
    have e : Nat.card f.ker = #{z : 𝓞 F ⧸ 𝔠 | 2 * z = 0} := Nat.subtype_card _ (by simp [f])
    rw [← e, ← AddSubgroup.index_range, ← f.range.index_comap_of_surjective (f := (Ideal.Quotient.mk 𝔠).toAddMonoidHom) Ideal.Quotient.mk_surjective]
    refine Nat.le_of_dvd (mod_cast absNorm_pos (𝔫 := .span {(2 : 𝓞 F)}) (by simp)) (AddSubgroup.index_dvd_of_le fun z m => ?_)
    obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton.1 m
    exact ⟨Ideal.Quotient.mk 𝔠 w, rfl⟩

omit n in
theorem card_quadratic_le : #{χ ∈ chars 𝔠 | χ ^ 3 = χ} ≤ #{x : 𝓞 F ⧸ 𝔠 | x ^ 2 = 1} := by
  obtain ⟨e⟩ := MulChar.mulEquiv_units (𝓞 F ⧸ 𝔠) ℂ
  refine (card_le_card_of_surjOn (s := {u | u ^ 2 = 1}) (fun u => e.symm u ∘ Ideal.Quotient.mk 𝔠) fun χ h => ?_).trans
    (card_le_card_of_injOn Units.val (fun u h => by simpa [Units.ext_iff] using h) Units.val_injective.injOn)
  obtain ⟨m, h⟩ := mem_filter.1 h
  obtain ⟨η, rfl⟩ := exists_of_mem_chars m
  have : η ^ 2 = 1 := mul_eq_right.1 (MulChar.ext fun u => by
    obtain ⟨x, e⟩ := Ideal.Quotient.mk_surjective u.1
    rw [← pow_succ, MulChar.pow_apply_coe, ← e]; exact congrFun h x)
  exact ⟨e η, by simp [← map_pow, this], by simp⟩
end

omit n in
variable (F) in
theorem sum_quadratic : ∃ C ≥ (0 : ℝ), ∀ X ≥ 1, ∑ 𝔠 ∈ ideals F X, (#{χ ∈ chars 𝔠 | χ ^ 3 = χ} / totient 𝔠 : ℝ) ≤ C * X ^ (0.3 : ℝ) := by
  obtain ⟨C, p, h⟩ := (moment_of_le (b := fun 𝔠 : Ideal (𝓞 F) => #(divisors 𝔠))
    (fun ε p => (card_divisors_le F p).imp fun C h 𝔠 _ => by simpa using h.2 𝔠) 2).exists_pos (ε := 0.3) (by norm_num)
  refine ⟨(Ideal.span {(2 : 𝓞 F)}).absNorm * C, by positivity, fun X l => ?_⟩
  grw [mul_assoc, ← h X l, mul_sum]
  refine sum_le_sum fun 𝔠 m => ?_
  have n := (mem_ideals.1 m).1
  have := Ideal.finiteQuotientOfFreeOfNeBot 𝔠 n
  have := Fintype.ofFinite (𝓞 F ⧸ 𝔠)
  rw [← mul_div_assoc, totient, div_le_div_iff₀ (Nat.cast_pos.2 Nat.card_pos) (absNorm_pos n), Complex.norm_natCast]
  norm_cast
  exact (Nat.mul_le_mul (card_quadratic_le.trans (card_roots_le n)) (absNorm_le_totient n)).trans_eq (by unfold totient; ring)

end Automorphic.Fourth.Sums
