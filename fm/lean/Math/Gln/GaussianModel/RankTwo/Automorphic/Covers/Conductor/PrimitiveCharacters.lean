import Gln.GaussianModel.RankTwo.Automorphic.Defs
import Gln.GaussianModel.Foundations.Hecke.LFunctions.Primitive

noncomputable section
namespace Automorphic
open NumberField Ideal ComplexConjugate GaussianFoundations.Statement.Hecke
variable {F : Type} [Field F] [NumberField F] {ψ φ θ : Hecke F} {𝔮 : Place F} {B : ℝ}

theorem Admissible.primitive (h : Admissible 𝔮 B ψ) : ψ.Primitive := fun 𝔫 le H => by
  refine ((h.modulus ▸ 𝔮.isMaximal).eq_of_le ?_ le).ge
  rintro rfl
  have e : span {(-1 : 𝓞 F)} = ⊤ := by simp
  have := H (-1) (by simp) (e ▸ (coprime_top _).symm) trivial
  rw [e, χ_top, arch_apply, Finset.prod_eq_single_of_mem Units.dirichletUnitTheorem.w₀ (by simp)
    fun v _ n => by simp [h.even v n, GaussianFoundations.Statement.Hecke.unitaryComplexCharacter]] at this
  norm_num [h.odd, GaussianFoundations.Statement.Hecke.unitaryComplexCharacter] at this

namespace Conductor

theorem primitive_inv (h : ψ.Primitive) : ψ⁻¹.Primitive := fun 𝔫 le H => h 𝔫 le fun a n c m =>
  (starRingEnd ℂ).injective ((H a n c m).trans (arch_neg (by simpa using n)))

theorem le_of_primitive (h : ψ.Primitive) (c : IsCoprime ψ.𝔪 φ.𝔪) {𝔫} (le : ψ.𝔪 ⊓ φ.𝔪 ≤ 𝔫)
    (H : ∀ a : 𝓞 F, a ≠ 0 → IsCoprime (span {a}) (ψ.𝔪 ⊓ φ.𝔪) → a - 1 ∈ 𝔫 → ψ.raw a * φ.raw a = 1) : 𝔫 ≤ ψ.𝔪 := by
  by_cases top : ψ.𝔪 = ⊤
  · simp [top]
  obtain ⟨x, hx, y, hy, e⟩ := isCoprime_iff_exists.1 c
  refine le_sup_left.trans (h (𝔫 ⊔ ψ.𝔪) le_sup_right fun a n k m => ?_)
  obtain ⟨u, hu, v, hv, s⟩ := Submodule.mem_sup.1 m
  obtain ⟨a', inv⟩ := coprime_span.1 k
  have m₁ : a - (1 + u * y) ∈ ψ.𝔪 := by convert add_mem hv (mul_mem_left _ u hx) using 1; linear_combination -s - u * e
  have m₂ : 1 + u * y - 1 ∈ φ.𝔪 := by simpa using mul_mem_left _ u hy
  have inv' : (1 + u * y) * a' - 1 ∈ ψ.𝔪 := by convert sub_mem inv (mul_mem_left _ a' m₁) using 1; ring
  have n' : 1 + u * y ≠ 0 := fun z => top ((eq_top_iff_one _).2 (by simpa [z] using inv'))
  have := H _ n' (coprime_inf.2 ⟨coprime_span.2 ⟨_, inv'⟩, coprime_of_sub m₂⟩) (by simpa using mul_mem_right y _ hu)
  rwa [(φ.finitePart_eq_one n').2 (φ.eq_arch n' m₂), mul_one, ← ψ.auxiliaryMap_congr n n' m₁, ψ.finitePart_eq_one n] at this

theorem primitive_mul (h : ψ.Primitive) (k : φ.Primitive) (c : IsCoprime ψ.𝔪 φ.𝔪) : (ψ * φ).Primitive := fun 𝔫 le H => by
  have (a : 𝓞 F) (n : a ≠ 0) (p : IsCoprime (span {a}) (ψ.𝔪 ⊓ φ.𝔪)) (m : a - 1 ∈ 𝔫) : ψ.raw a * φ.raw a = 1 := by
    rw [raw, raw, div_mul_div_comm, ← arch_add (by simpa using n)]; exact ((ψ * φ).finitePart_eq_one n).2 (H a n p m)
  exact le_inf (le_of_primitive h c le this) (le_of_primitive k c.symm (inf_comm ψ.𝔪 _ ▸ le) (by simpa only [inf_comm, mul_comm] using this))

end Conductor
end Automorphic
