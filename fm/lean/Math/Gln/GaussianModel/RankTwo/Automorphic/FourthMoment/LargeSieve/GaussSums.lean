import Gln.GaussianModel.RankTwo.Automorphic.FourthMoment.Defs
import Gln.GaussianModel.RankTwo.Automorphic.FourthMoment.LargeSieve.BesselAdditiveLargeSieve

noncomputable section
namespace Automorphic.Fourth.Large
open NumberField Finset ComplexConjugate GaussianFoundations.Statement.Hecke
open scoped Classical
variable {F J : Type} [Field F] [NumberField F] {𝔞 𝔠 : Ideal (𝓞 F)}

theorem sum_mulChar_le {R : Type} [CommRing R] [Fintype R] {s : Finset (MulChar R ℂ)} {X : Finset (AddChar R ℂ)}
    (h : ∀ χ ∈ s, ∀ θ ∉ X, gaussSum χ θ⁻¹ = 0) (t : Finset J) (b : J → ℂ) (x : J → R) :
    Nat.card R / Nat.card Rˣ * ∑ χ ∈ s, ‖∑ n ∈ t, b n * χ (x n)‖ ^ 2 ≤ 4 * ∑ θ ∈ X, ‖∑ n ∈ t, b n * θ (x n)‖ ^ 2 := by
  have p : (0 : ℝ) < Nat.card R := mod_cast Nat.card_pos
  have q : (0 : ℝ) < Nat.card Rˣ := mod_cast Nat.card_pos
  have mul : Bessel univ s (fun x χ => χ x) (Nat.card Rˣ) := bessel_of_orthogonal fun χ _ η _ => by
    simp only [← RCLike.star_def, MulChar.star_apply', ← MulChar.mul_apply]
    split_ifs with e
    · simp [e, MulChar.sum_one_eq_card_units]
    · exact MulChar.sum_eq_zero_of_ne_one (mt mul_inv_eq_one.1 e)
  have add : Bessel univ X (fun x θ => θ⁻¹ x) (Nat.card R) := bessel_of_orthogonal fun θ _ η _ => by
    simpa [← AddChar.map_neg_eq_conj, ← AddChar.one_eq_zero, inv_mul_eq_one] using AddChar.sum_eq_ite (θ⁻¹ * η)
  have e (χ) (m : χ ∈ s) : ∑ y, (∑ θ ∈ X, (∑ n ∈ t, b n * θ (x n)) * θ⁻¹ y) * χ y = Nat.card R * ∑ n ∈ t, b n * χ (x n) := calc
    _ = ∑ θ : AddChar R ℂ, (∑ n ∈ t, b n * θ (x n)) * gaussSum χ θ⁻¹ := by
      rw [← sum_subset (subset_univ X) fun θ _ n => by rw [h χ m θ n, mul_zero]]
      simp only [_root_.gaussSum, sum_mul X, mul_sum univ, mul_assoc, mul_comm (χ _)]
      exact sum_comm
    _ = ∑ n ∈ t, ∑ y, b n * χ y * ∑ θ : AddChar R ℂ, θ (x n - y) := by
      simp only [_root_.gaussSum, sum_mul_sum]
      simp only [mul_sum, sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.inv_apply, mul_mul_mul_comm (b _)]
      exact sum_comm_cycle.symm
    _ = _ := by simp [AddChar.sum_apply_eq_ite, sub_eq_zero, ← sum_mul, mul_comm (Fintype.card R : ℂ)]
  have := (mul.flip q _).trans (mul_le_mul_of_nonneg_left (add fun θ => ∑ n ∈ t, b n * θ (x n)) (by positivity))
  simp +contextual only [flip, e, norm_mul, mul_pow, Complex.norm_natCast, ← mul_sum] at this
  rw [div_mul_eq_mul_div, div_le_iff₀ q]
  exact le_of_mul_le_mul_left (by linarith) p

theorem sum_chars_le [Fintype (𝓞 F ⧸ 𝔠)] (t : Finset J) (b : J → ℂ) (x : J → 𝓞 F) : 𝔠.absNorm / totient 𝔠 * ∑ χ ∈ chars 𝔠, ‖∑ n ∈ t, b n * χ (x n)‖ ^ 2 ≤
    4 * ∑ θ : AddChar (𝓞 F ⧸ 𝔠) ℂ with θ.IsPrimitive, ‖∑ n ∈ t, b n * θ (x n)‖ ^ 2 := by
  have inj : Function.Injective fun η : MulChar (𝓞 F ⧸ 𝔠) ℂ => η ∘ Ideal.Quotient.mk 𝔠 :=
    Ideal.Quotient.mk_surjective.injective_comp_right.comp DFunLike.coe_injective
  rw [← sum_preimage _ (chars 𝔠) inj.injOn _ fun χ m n => by obtain ⟨ψ, -, rfl, rfl⟩ := mem_chars.1 m; exact (n (exists_mulChar ψ)).elim]
  refine sum_mulChar_le (R := 𝓞 F ⧸ 𝔠) (fun η m θ n => not_not.1 fun z => ?_) t b fun n => x n
  obtain ⟨ψ, p, rfl, e⟩ := mem_chars.1 (mem_preimage.1 m)
  refine n (mem_filter.2 ⟨mem_univ _, fun a n h => n ?_⟩)
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  refine Ideal.Quotient.eq_zero_iff_mem.2 (p (.span {a} ⊔ ψ.𝔪) le_sup_right (fun u n c m => ?_) (Ideal.mem_sup_left (Ideal.mem_span_singleton_self a)))
  obtain ⟨r, y, m, k⟩ := Ideal.mem_span_singleton_sup.1 m
  obtain ⟨w, c⟩ := coprime_span.1 c
  have unit : IsUnit (Ideal.Quotient.mk ψ.𝔪 u) := .of_mul_eq_one (Ideal.Quotient.mk _ w) (Ideal.Quotient.eq.2 c)
  have same : θ⁻¹.mulShift u = θ⁻¹ := by
    ext x
    have := DFunLike.congr_fun h (r * -x)
    rw [AddChar.mulShift_apply, mul_left_comm] at this
    simp only [AddChar.mulShift_apply, AddChar.inv_apply, ← mul_neg, (eq_sub_iff_add_eq.1 k).symm, map_add, map_mul, map_one,
      Ideal.Quotient.eq_zero_iff_mem.2 m, add_zero, add_mul, AddChar.map_add_eq_mul, mul_assoc, this, AddChar.one_apply, one_mul]
  rw [← ψ.finitePart_eq_one n, ← ψ.fin_eq n, e]
  simpa [same, z] using gaussSum_mulShift η θ⁻¹ unit.unit

theorem exists_chart (n : 𝔞 ≠ ⊥) (h : 𝔠 ≠ ⊥) : ∃ π : 𝔞 →ₗ[𝓞 F] 𝓞 F, (∃ α, π α - 1 ∈ 𝔠) ∧ ∀ ψ : Hecke F, ψ.𝔪 = 𝔠 → ∃ z, ‖z‖ ≤ 1 ∧
    ∀ (ν : 𝔞) 𝔫, ν.1 ≠ 0 → 𝔞 * 𝔫 = .span {ν.1} → ψ.χ 𝔫 = ψ.fin (π ν) * arch ψ.t ψ.n (ν.1 : F) * z := by
  obtain ⟨α, 𝔟, a, -, c, e⟩ := exists_partner n (coprime_top _) h le_top
  obtain ⟨β, 𝔡, b, one, -, k⟩ := exists_partner (ne_bot_of_mul e a).2 c h le_rfl
  have (ν : 𝔞) : α ∣ ν * β := Ideal.mem_span_singleton.1 (e ▸ Ideal.mul_mem_mul ν.2 (Ideal.dvd_span_singleton.1 ⟨_, k.symm⟩))
  choose π eq using this
  refine ⟨⟨⟨π, fun x y => mul_left_cancel₀ a ?_⟩, fun r x => mul_left_cancel₀ a ?_⟩, ⟨⟨α, Ideal.dvd_span_singleton.1 ⟨_, e.symm⟩⟩, ?_⟩, ?_⟩
  · simp [mul_add, ← eq, add_mul]
  · simp [mul_left_comm α, ← eq, mul_assoc]
  · convert one using 2; exact mul_left_cancel₀ a (eq _).symm
  rintro ψ rfl
  have a' : (α : F) ≠ 0 := by simpa
  refine ⟨ψ.χ 𝔟 / arch ψ.t ψ.n (α : F), by simpa [norm_arch a'] using ψ.norm_le 𝔟, fun ν 𝔫 z g => ?_⟩
  have p : π ν ≠ 0 := right_ne_zero_of_mul (eq ν ▸ mul_ne_zero z b)
  have i : 𝔫 * .span {β} = 𝔟 * .span {π ν} := mul_left_cancel₀ n (by simp only [← mul_assoc, g, e, Ideal.span_singleton_mul_span_singleton, eq])
  replace i := congrArg ψ.χ i
  have j := congrArg (fun x : 𝓞 F => arch ψ.t ψ.n (x : F)) (eq ν)
  simp only [map_mul, ψ.eq_arch b one, ← ψ.fin_mul_arch p] at i j
  rw [← mul_div_assoc, eq_div_iff (arch_ne_zero a')]
  refine mul_right_cancel₀ (arch_ne_zero (t := ψ.t) (n := ψ.n) (a := (β : F)) (by simpa)) ?_
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  linear_combination arch ψ.t ψ.n (α : F) * i - ψ.χ 𝔟 * ψ.fin (π ν) * j

end Automorphic.Fourth.Large
