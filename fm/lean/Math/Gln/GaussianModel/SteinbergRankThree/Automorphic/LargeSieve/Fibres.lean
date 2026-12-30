import Gln.GaussianModel.SteinbergRankThree.Automorphic.LargeSieve.Basic
import Gln.GaussianModel.RankTwo.Automorphic.CharacterFamilies.PoissonOnUnits

noncomputable section

namespace SteinbergRankThree.Analysis.Sieve.Poisson

open NumberField Finset ComplexConjugate Automorphic.Fourth.Resolve
open GaussianFoundations.Statement.Hecke hiding unitaryComplexCharacter unitaryComplexCharacter_eq absNorm_pos
open Automorphic.Family (Dual expect_hom)
open scoped Classical nonZeroDivisors

variable {F : Type} [Field F] [NumberField F] {𝔮 : Ideal (𝓞 F)} {η : MulChar (𝓞 F ⧸ 𝔮) ℂ} {t : InfinitePlace F → ℝ} {e : InfinitePlace F → ℤ} {ψ φ : Hecke F}

variable (η t e) in
def Fits : Prop := ∀ u : (𝓞 F)ˣ, η u.1 * arch t e (u : F) = 1

variable (η t e ψ) in
structure Over : Prop where
  modulus : ψ.𝔪 = 𝔮
  frequency : ψ.t = t
  parity : ψ.n = e
  span (a : 𝓞 F) : a ≠ 0 → ψ.χ (.span {a}) = η a * arch t e (a : F)

theorem Over.fits (h : Over η t e ψ) : Fits η t e := fun u => by simpa [Ideal.span_singleton_eq_top.2 u.isUnit] using (h.span u u.ne_zero).symm

theorem Over.unique {η' : MulChar (𝓞 F ⧸ 𝔮) ℂ} (h : Over η t e ψ) (k : Over η' t e ψ) : η = η' := DFunLike.ext _ _ fun x => by
  obtain ⟨ν, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨a, z, m⟩ := exists_ne_zero (h.modulus ▸ ψ.ne_bot) ν
  rw [← Ideal.Quotient.eq.2 m]
  exact mul_right_cancel₀ (arch_ne_zero (by simpa)) ((h.span a z).symm.trans (k.span a z))

theorem exists_over (h : ψ.𝔪 = 𝔮) : ∃ η : MulChar (𝓞 F ⧸ 𝔮) ℂ, Over η ψ.t ψ.n ψ := by
  subst h
  exact (Automorphic.Fourth.exists_mulChar ψ).imp fun η h => ⟨rfl, rfl, rfl, fun a z => by rw [← ψ.fin_mul_arch z, ← h]; rfl⟩

variable (η) in
theorem norm_mulChar (h : 𝔮 ≠ ⊥) {x} (u : IsUnit x) : ‖η x‖ = 1 :=
  have := Ideal.finiteQuotientOfFreeOfNeBot 𝔮 h
  ((η.toMonoidHom.comp (Units.coeHom _)).isOfFinOrder (isOfFinOrder_of_finite u.unit)).norm_eq_one

theorem exists_of_hom (h : 𝔮 ≠ ⊥) (k : _ →* Circle)
    (span : ∀ a ≠ 0, IsCoprime (.span {a}) 𝔮 → k (unitOf (.span {a})) = η a * arch t e ((a : 𝓞 F) : F)) :
    ∃ ψ, Over η t e ψ ∧ ∀ 𝔞 ≠ ⊥, IsCoprime 𝔞 𝔮 → ψ.χ 𝔞 = k (unitOf 𝔞) := by
  obtain ⟨ψ, rfl, a, b, val⟩ := exists_character h k (t := t) (n := e) fun a z m => by simp [span a z (coprime_of_sub m), Ideal.Quotient.eq.2 m]
  refine ⟨ψ, ⟨rfl, a, b, fun a z => ?_⟩, val⟩
  by_cases c : IsCoprime (.span {a}) ψ.𝔪
  · exact (val _ (by simpa) c).trans (span a z c)
  · rw [ψ.eq_zero _ c, η.map_nonunit (mt isUnit_mk.1 c), zero_mul]

theorem Fits.exists_hom (f : Fits η t e) (h : 𝔮 ≠ ⊥) :
    ∃ k : _ →* Circle, ∀ a ≠ 0, IsCoprime (.span {a}) 𝔮 → k (unitOf (.span {a})) = η a * arch t e ((a : 𝓞 F) : F) := by
  let A := (𝓞 F)⁰ ⊓ (IsUnit.submonoid _).comap (Ideal.Quotient.mk 𝔮)
  have nz (a : A) : a.1 ≠ 0 := nonZeroDivisors.ne_zero a.2.1
  obtain ⟨ρ, rho⟩ : ∃ ρ : A →* Circle, ∀ a, ρ a = η a.1 * arch t e (a.1 : F) := ⟨.mk' (fun a => ⟨η a.1 * arch t e (a.1 : F),
    mem_sphere_zero_iff_norm.2 (by rw [norm_mul, norm_mulChar η h a.2.2, norm_arch (by simpa using nz a), mul_one])⟩)
      fun a b => Circle.ext (by change _ * _ = _ * _ * (_ * _); simp; ring), fun _ => rfl⟩
  obtain ⟨k, eq⟩ := Automorphic.Family.exists_extend (A := A) (.mk' (fun a => unitOf (.span {a.1})) fun a b => by
    rw [← unitOf_mul, Ideal.span_singleton_mul_span_singleton] <;> simp [nz]) ρ fun a b eq => by
      obtain ⟨u, eq⟩ := (Ideal.span_singleton_eq_span_singleton (x := a.1) (y := b.1)).1 (by
        simpa [unitOf, nz, -FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.coeIdeal_inj] using eq)
      ext; simp [rho, ← eq]; linear_combination -η a.1 * arch t e (a.1 : F) * f u
  exact ⟨k, fun a z c => by simpa [rho] using congr(($(eq ⟨a, mem_nonZeroDivisors_of_ne_zero z, isUnit_mk.2 c⟩) : ℂ))⟩

theorem Over.exists_ratio (h : Over η t e ψ) (k : Over η t e φ) :
    ∃ ξ : Dual (ClassGroup (𝓞 F)), ∀ 𝔞 : (Ideal (𝓞 F))⁰, IsCoprime 𝔞.1 𝔮 → ψ.χ 𝔞 = φ.χ 𝔞 * ξ.hom (.mk0 𝔞) := by
  obtain ⟨A, mem⟩ : ∃ A : Submonoid (Ideal (𝓞 F))⁰, ∀ {𝔞}, 𝔞 ∈ A ↔ IsCoprime 𝔞.1 𝔮 :=
    ⟨⟨⟨{𝔞 | IsCoprime 𝔞.1 𝔮}, IsCoprime.mul_left⟩, isCoprime_one_left⟩, .rfl⟩
  have hom {ψ} (h : Over η t e ψ) : ∃ ρ : A →* Circle, ∀ 𝔞, ρ 𝔞 = ψ.χ 𝔞.1 := ⟨.mk' (fun 𝔞 => ⟨ψ.χ 𝔞.1, mem_sphere_zero_iff_norm.2
    (ψ.norm_eq _ (nonZeroDivisors.coe_ne_zero _) (h.modulus ▸ mem.1 𝔞.2))⟩) fun _ _ => Circle.ext (map_mul ψ.χ _ _), fun _ => rfl⟩
  obtain ⟨ρ, rho⟩ := hom h
  obtain ⟨σ, si⟩ := hom k
  have one (𝔞 : A) (p : ClassGroup.mk0 𝔞.1 = 1) : (ρ / σ) 𝔞 = 1 := by
    obtain ⟨a, p⟩ := (ClassGroup.mk0_eq_one_iff _).1 p
    have z : a ≠ 0 := by simpa [p] using nonZeroDivisors.coe_ne_zero 𝔞.1
    exact div_eq_one.2 (Circle.ext (by simp [rho, si, p, h.span a z, k.span a z]))
  obtain ⟨ξ, eq⟩ := Automorphic.Family.exists_extend (ClassGroup.mk0.comp A.subtype) (ρ / σ) fun 𝔞 𝔟 (same : ClassGroup.mk0 𝔞.1 = .mk0 𝔟.1) => by
    obtain ⟨𝔠, n, c, p⟩ := exists_coprime (nonZeroDivisors.coe_ne_zero 𝔞.1) (h.modulus ▸ ψ.ne_bot)
    obtain ⟨𝔠, p⟩ : ∃ 𝔠 : A, ClassGroup.mk0 (𝔠 * 𝔞).1 = 1 := ⟨⟨⟨𝔠, mem_nonZeroDivisors_of_ne_zero n⟩, mem.2 c⟩, (ClassGroup.mk0_eq_one_iff _).2 ⟨p⟩⟩
    simpa only [map_mul, mul_right_inj] using (one _ p).trans (one (𝔠 * 𝔟) (by simpa [same] using p)).symm
  refine ⟨⟨fun x => ξ x.toMul, by simp, by simp⟩, fun 𝔞 c => (?_ : _ = _ * (ξ (.mk0 𝔞) : ℂ))⟩
  simpa [rho, si] using congr(($(eq_div_iff_mul_eq''.1 (eq ⟨𝔞, mem.2 c⟩)) : ℂ)).symm

theorem Fits.exists_finset (f : Fits η t e) (h : 𝔮 ≠ ⊥) : ∃ s : Finset (Hecke F), (∀ ψ, ψ ∈ s ↔ Over η t e ψ) ∧ #s = classNumber F ∧
    ∀ 𝔟 : Ideal (𝓞 F), ¬𝔟.IsPrincipal → ∑ ψ ∈ s, ψ.χ 𝔟 = 0 := by
  obtain ⟨k, span⟩ := f.exists_hom h
  have cl {𝔞 : Ideal (𝓞 F)} (n : 𝔞 ≠ ⊥) : ClassGroup.mk F (unitOf 𝔞) = .mk0 ⟨𝔞, mem_nonZeroDivisors_of_ne_zero n⟩ := by
    rw [← ClassGroup.mk_mk0 F]; congr 1; ext1; simp [unitOf, n]
  choose Ψ ov val using fun ξ : Dual (ClassGroup (𝓞 F)) => exists_of_hom (η := η) (t := t) (e := e) h (k * ξ.hom.comp (ClassGroup.mk F)) fun a z c => by
    rw [MonoidHom.mul_apply, MonoidHom.comp_apply, cl (by simpa), (ClassGroup.mk0_eq_one_iff _).2 ⟨a, rfl⟩, map_one, mul_one, span a z c]
  have inj : Ψ.Injective := fun ξ ζ eq => AddChar.ext _ _ fun x => by
    obtain ⟨𝔞, a⟩ := ClassGroup.mk0_surjective x.toMul⁻¹
    obtain ⟨𝔠, n, c, p⟩ := exists_coprime (nonZeroDivisors.coe_ne_zero 𝔞) h
    have : ClassGroup.mk F (unitOf 𝔠) = x.toMul := by rw [← mul_inv_eq_one, ← a, cl n, ← map_mul]; exact (ClassGroup.mk0_eq_one_iff _).2 ⟨p⟩
    change (ξ.hom x.toMul : ℂ) = ζ.hom x.toMul
    simpa [val _ 𝔠 n c, this] using congr(($eq).χ 𝔠)
  refine ⟨univ.map ⟨Ψ, inj⟩, fun ψ => mem_map.trans ⟨fun ⟨ξ, _, e⟩ => e ▸ ov ξ, fun o => ?_⟩, by simp [classNumber], fun 𝔟 p => ?_⟩
  · refine (o.exists_ratio (ov 1)).imp fun ξ r => ⟨mem_univ _, .symm <| hecke_ext (o.modulus.trans (ov ξ).modulus.symm)
      (o.frequency.trans (ov ξ).frequency.symm) (o.parity.trans (ov ξ).parity.symm) fun 𝔞 n c => ?_⟩
    rw [o.modulus] at c
    simpa [val _ 𝔞 n c, cl n, show ∀ x, (Dual.hom 1 x : ℂ) = 1 from fun _ : ClassGroup (𝓞 F) => rfl] using r ⟨𝔞, mem_nonZeroDivisors_of_ne_zero n⟩ c
  have n : 𝔟 ≠ ⊥ := by rintro rfl; exact p inferInstance
  by_cases c : IsCoprime 𝔟 𝔮
  · simpa [val _ 𝔟 n c, cl n, ← mul_sum, ClassGroup.mk0_eq_one_iff, p, expect_eq_sum_div_card] using
      expect_hom (ClassGroup.mk0 ⟨𝔟, mem_nonZeroDivisors_of_ne_zero n⟩)
  · simp [fun ξ => (Ψ ξ).eq_zero 𝔟 ((ov ξ).modulus.symm ▸ c)]

end SteinbergRankThree.Analysis.Sieve.Poisson
