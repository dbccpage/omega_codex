import Gln.GaussianModel.RankTwo.Automorphic.CharacterFamilies.Defs
import Gln.GaussianModel.Foundations.Hecke.Characters

noncomputable section
namespace Automorphic.Family
open NumberField Finset ComplexConjugate GaussianFoundations.Statement.Hecke Classical
open scoped nonZeroDivisors
variable {F : Type} [Field F] [NumberField F] {𝔮 : Place F}

open Algebra.GrothendieckGroup in
theorem exists_extend {A B : Type} [CommMonoid A] [CommMonoid B] [IsCancelMul B] (f : A →* B) (g : A →* Circle) (h : ∀ a b, f a = f b → g a = g b) :
    ∃ k : B →* Circle, ∀ a, k (f a) = g a := by
  have e {G : Type} [CommGroup G] (f : A →* G) (a) : lift f (of a) = f a := congr($(lift.symm_apply_apply f) a)
  obtain ⟨k, hk⟩ := GaussianFoundations.HeckeCharacters₂.exists_extend (lift (of.comp f)) (lift g) fun x m => by
    obtain ⟨⟨a, b⟩, s⟩ := (Localization.monoidOf ⊤).surj x
    obtain rfl : x = of a / of b.1 := eq_div_of_mul_eq' s
    simp only [MonoidHom.mem_ker, map_div, div_eq_one, e] at m ⊢
    exact h _ _ (of_injective m)
  exact ⟨k.comp of, fun a => by simpa only [e, MonoidHom.comp_apply] using hk (of a)⟩

abbrev Dual (G : Type) [CommGroup G] := AddChar (Additive G) ℂ

def Dual.hom {G : Type} [CommGroup G] [Finite G] (ξ : Dual G) : G →* Circle :=
  .mk' (fun a => ⟨ξ (.ofMul a), mem_sphere_zero_iff_norm.2 (ξ.norm_apply _)⟩) fun _ _ => Circle.ext (ξ.map_add_eq_mul ..)

theorem expect_hom {G : Type} [CommGroup G] [Finite G] (a : G) : univ.expect (fun ξ : Dual G => (ξ.hom a : ℂ)) = if a = 1 then 1 else 0 :=
  (AddChar.expect_apply_eq_ite (Additive.ofMul a)).trans (by simp)

structure Residual (𝔮 : Place F) (η : 𝓞 F →* ℂ) : Prop where
  norm : ∀ a ∉ 𝔮.asIdeal, ‖η a‖ = 1
  zero : ∀ a ∈ 𝔮.asIdeal, η a = 0
  one (a) : a - 1 ∈ 𝔮.asIdeal → η a = 1

theorem exists_residual (𝔮 : Place F) : ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (η : ι → 𝓞 F →* ℂ), (∀ i, Residual 𝔮 (η i)) ∧
    ∀ ν ∉ 𝔮.asIdeal, ∀ μ, univ.expect (fun i => η i ν * conj (η i μ)) = if μ - ν ∈ 𝔮.asIdeal then 1 else 0 := by
  have := 𝔮.asIdeal.finiteQuotientOfFreeOfNeBot 𝔮.ne_bot
  let := Ideal.Quotient.field 𝔮.asIdeal
  obtain ⟨R, _, _, π, mem⟩ : ∃ (R : Type) (_ : Field R) (_ : Finite R) (π : 𝓞 F →+* R), ∀ a, a ∈ 𝔮.asIdeal ↔ π a = 0 :=
    ⟨𝓞 F ⧸ 𝔮.asIdeal, this, inferInstance, Ideal.Quotient.mk _, fun _ => Ideal.Quotient.eq_zero_iff_mem.symm⟩
  have (ξ : Dual Rˣ) : ∃ η : R →* ℂ, η 0 = 0 ∧ ∀ u : Rˣ, η u = ξ.hom u :=
    ⟨(MulChar.ofUnitHom (Circle.toUnits.comp ξ.hom)).toMonoidHom, MulChar.map_zero _, MulChar.ofUnitHom_coe _⟩
  choose η zero unit using this
  have lift (a) (h : a ∉ 𝔮.asIdeal) : ∃ u : Rˣ, π a = u := ⟨.mk0 _ (mt (mem a).2 h), rfl⟩
  refine ⟨Dual Rˣ, inferInstance, inferInstance, fun ξ => (η ξ).comp π, fun ξ => ⟨fun a h => ?_, ?_, ?_⟩, fun ν h μ => ?_⟩
  · obtain ⟨u, e⟩ := lift a h; simp [e, unit]
  · simp +contextual [mem, zero]
  · simp +contextual [mem, sub_eq_zero]
  obtain ⟨u, e⟩ := lift ν h
  by_cases m : μ ∈ 𝔮.asIdeal
  · simp [mem, (mem μ).1 m, zero, e]
  obtain ⟨v, f⟩ := lift μ m
  simpa [mem, e, f, unit, sub_eq_zero, mul_inv_eq_one, eq_comm (a := u), Units.val_inj, ← Circle.coe_inv_eq_conj] using expect_hom (u * v⁻¹)

theorem coprime_span_iff {a : 𝓞 F} : IsCoprime (.span {a}) 𝔮.asIdeal ↔ a ∉ 𝔮.asIdeal := by
  rw [isCoprime_comm, GaussianFoundations.HeckeCharacters₂.coprime_iff, Ideal.dvd_span_singleton]

omit [NumberField F] in
theorem ne_zero_of_notMem {a : 𝓞 F} (h : a ∉ 𝔮.asIdeal) : a ≠ 0 := by rintro rfl; simp at h

theorem Residual.exists_hecke {η t n} (r : Residual 𝔮 η) (h : ∀ u : (𝓞 F)ˣ, η u * arch t n (u : F) = 1) : ∃ ψ : Dual (ClassGroup (𝓞 F)) → Hecke F,
    (∀ ξ, (ψ ξ).𝔪 = 𝔮.asIdeal ∧ (ψ ξ).t = t ∧ (ψ ξ).n = n ∧ ∀ a, (ψ ξ).χ (.span {a}) = η a * arch t n (a : F)) ∧
      ∀ 𝔟 : Ideal (𝓞 F), ¬𝔟.IsPrincipal → ∑ ξ, (ψ ξ).χ 𝔟 = 0 := by
  have : IsCancelMul (Ideal (𝓞 F))⁰ := @CommMagma.IsLeftCancelMul.toIsCancelMul _ _
    ⟨fun a _ _ e => Subtype.ext (mul_left_cancel₀ (nonZeroDivisors.coe_ne_zero a) congr($e.1))⟩
  obtain ⟨k, e⟩ := exists_extend (A := 𝔮.asIdeal.primeCompl) (B := (Ideal (𝓞 F))⁰)
    ⟨⟨fun a => ⟨.span {a.1}, by simpa using ne_zero_of_notMem a.2⟩, by simp [Subtype.ext_iff]⟩, by simp [Ideal.span_singleton_mul_span_singleton]⟩
    ⟨⟨fun a => ⟨η a * arch t n (a.1 : F), mem_sphere_zero_iff_norm.2 (by
      rw [norm_mul, r.norm a a.2, norm_arch (by simpa using ne_zero_of_notMem a.2), mul_one])⟩, Circle.ext (by simp)⟩,
      fun a b => Circle.ext (by change _ * _ = _ * _ * (_ * _); simp; ring)⟩ fun a b e => by
      obtain ⟨u, e⟩ := Ideal.span_singleton_eq_span_singleton.1 congr($e.1)
      refine Circle.ext (?_ : η a * arch t n (a.1 : F) = η b * arch t n (b.1 : F))
      simp only [← e, map_mul]; linear_combination -η a * arch t n (a.1 : F) * h u
  let χ (ξ : Dual (ClassGroup (𝓞 F))) (𝔟 : Ideal (𝓞 F)) : ℂ := if h : 𝔟 ≠ ⊥ ∧ IsCoprime 𝔟 𝔮.asIdeal then
    (k * ξ.hom.comp ClassGroup.mk0) ⟨𝔟, mem_nonZeroDivisors_of_ne_zero h.1⟩ else 0
  have span (ξ a) : χ ξ (.span {a}) = η a * arch t n (a : F) := by
    by_cases m : a ∈ 𝔮.asIdeal
    · simp [χ, coprime_span_iff, m, r.zero]
    refine (dite_eq_left ⟨by simpa using ne_zero_of_notMem m, coprime_span_iff.2 m⟩).trans ?_
    rw [MonoidHom.mul_apply, MonoidHom.comp_apply, (ClassGroup.mk0_eq_one_iff _).2 ⟨a, rfl⟩, map_one, mul_one]
    exact congr(($(e ⟨a, m⟩) : ℂ))
  refine ⟨fun ξ => ⟨⟨⟨χ ξ, by simp [χ]⟩, by simpa using span ξ 1, fun 𝔞 𝔟 => ?_⟩, 𝔮.asIdeal, 𝔮.ne_bot, fun 𝔞 a b => by simp [χ, a, b],
    fun 𝔞 a => by simp [χ, a], t, n, fun a _ m => (span ξ a).trans (by rw [r.one a m, one_mul, arch_eq])⟩, fun ξ => ⟨rfl, rfl, rfl, span ξ⟩, fun 𝔟 p => ?_⟩
  · simp only [χ, ne_eq, Ideal.mul_eq_bot, IsCoprime.mul_left_iff]
    split_ifs <;> first | (simp; done) | (rw [← Circle.coe_mul, ← map_mul]; rfl) | (exfalso; tauto)
  change ∑ ξ, χ ξ 𝔟 = 0
  unfold χ; split_ifs with c
  · have := expect_hom (ClassGroup.mk0 ⟨𝔟, mem_nonZeroDivisors_of_ne_zero c.1⟩)
    simpa [← mul_sum, ClassGroup.mk0_eq_one_iff, p, expect_eq_sum_div_card] using this
  · simp

end Automorphic.Family
