import Gln.Reciprocity.FontaineMazur.Automorphy.CMFields.PlacesOverEll.WeilGroup
import Gln.Reciprocity.FontaineMazur.Local.Parameters.AtEll.Decomposition
import Gln.Reciprocity.FontaineMazur.Character.Reduction.Frobenius
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.Defs

open PeriodRingTheory NumberField FontaineMazurTheory FontaineMazurTheory.Local FontaineMazurTheory.Automorphy.CMFields

namespace ReciprocityAllWeights.LocalGlobalCompatibility

variable {ℓ a j : ℕ} [hℓ : Fact ℓ.Prime] {x : WeilDeligneTheory.Pt} {e : CharactersWithLocalConditions.Qb →+* PadicAlgCl ℓ} (mem_iff : ∀ z : CharactersWithLocalConditions.Zb, z ∈ x.P ↔ ‖e z‖ < 1) {g : GalK ℚ_[ℓ]}
include mem_iff

theorem ell_mem : (ℓ : CharactersWithLocalConditions.Zb) ∈ x.P := (mem_iff _).2 (by simpa using Character.Adic.norm_prime_lt ℓ)

theorem sub_mem_of_norm {y z : CharactersWithLocalConditions.Zb} (h : ‖e y ^ ℓ ^ a - e z ^ ℓ ^ (a + j)‖ < 1) : y - z ^ ℓ ^ j ∈ x.P := by
  have := x.max
  have := Character.Euler.charP_quotient hℓ.out (ell_mem mem_iff)
  have mem : y ^ ℓ ^ a - z ^ ℓ ^ (a + j) ∈ x.P := (mem_iff _).2 (by simpa using h)
  rw [← Ideal.Quotient.eq_zero_iff_mem] at mem ⊢
  refine pow_eq_zero_iff (pow_ne_zero a hℓ.out.ne_zero) |>.1 ?_
  rw [map_sub, sub_pow_char_pow, ← map_pow, ← map_pow, ← pow_mul, ← pow_add, add_comm j, ← map_sub, mem]

theorem isFrobeniusPow_of_deg (h : PadicHodge.Deg g a (a + j)) : IsFrobeniusPow x.P ℓ j (Periods.restrict e g) := fun z => by
  have := h _ (Character.Adic.norm_integer_le e ((Periods.restrict e g)⁻¹ • z))
  have back : Periods.restrict e g ((Periods.restrict e g)⁻¹ • z : CharactersWithLocalConditions.Zb) = z := (Periods.restrict e g).apply_symm_apply z
  rw [← Periods.restrict_apply, norm_sub_rev, back] at this
  exact sub_mem_of_norm mem_iff (a := a) this

theorem isFrobeniusPow_inv_of_deg (h : PadicHodge.Deg g (a + j) a) : IsFrobeniusPow x.P ℓ j (Periods.restrict e g⁻¹) := fun z => by
  have := h _ (Character.Adic.norm_integer_le e z)
  rw [← Periods.restrict_apply] at this
  rw [map_inv, inv_inv]
  exact sub_mem_of_norm mem_iff (a := a) this

theorem mem_weil {φ : CharactersWithLocalConditions.G} (fixes : φ ∈ CharactersWithLocalConditions.Gal x.k) (h : IsFrobeniusPow x.P ℓ j φ) : φ ∈ x.W := by
  have := x.max; have := WeilDeligneTheory.fin_res x.k x.P
  obtain ⟨f, -, eq⟩ := WeilGroup.exists_q_eq_pow x (ell_mem mem_iff)
  let _ := Ideal.Quotient.field (x.P.under (𝓞 x.k))
  have : CharP (𝓞 x.k ⧸ x.P.under (𝓞 x.k)) ℓ := (CharP.charP_iff_prime_eq_zero hℓ.out).2 <| by
    rw [← map_natCast (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_comap, map_natCast]
    exact ell_mem mem_iff
  obtain ⟨k, rfl⟩ := (Character.Euler.forall_pow_eq_self_iff (k := 𝓞 x.k ⧸ x.P.under (𝓞 x.k)) eq j).1 fun y => by
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    have key := h (algebraMap _ _ y)
    rw [show φ⁻¹ • algebraMap _ CharactersWithLocalConditions.Zb y = algebraMap _ _ y from RingOfIntegers.ext (inv_mem fixes y), ← map_pow, ← map_sub] at key
    rw [← map_pow]
    exact (Ideal.Quotient.eq.2 key).symm
  refine inv_mem_iff.1 ((WeilDeligneTheory.mem_weilGroup_iff_exists_isDeg (k := x.k) (P := x.P)).2 ⟨k, inv_mem fixes, k, 0, by simp, fun z => ?_⟩)
  rw [pow_zero, pow_one, show GaloisComparison.qq x.k x.P = _ from eq, ← pow_mul]
  exact h z

end ReciprocityAllWeights.LocalGlobalCompatibility
