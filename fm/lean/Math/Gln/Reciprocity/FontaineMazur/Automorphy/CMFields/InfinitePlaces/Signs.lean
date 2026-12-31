import Gln.Reciprocity.FontaineMazur.Automorphy.CMFields.Characters
import Gln.Reciprocity.FontaineMazur.Automorphy.HasseWeil.SerreGammaFactor.Infinity
import Gln.ForMathlib.NumberTheory.RayClassElements.Signs

open NumberField Filter Topology
open scoped Classical

namespace FontaineMazurTheory.Automorphy.CMFields

open Character Character.Euler Traces.Galois

variable {F : Type} (Ω : Type) [Field F] [NumberField F] [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [Algebra F Ω]

theorem exists_isConjugationOver (φ : F →+* ℝ) : ∃ c : Gal(Ω/F), IsConjugationOver φ c := by
  have : IsGalois F Ω := .tower_top_of_isGalois ℚ F Ω
  obtain ⟨e, eq⟩ : ∃ e : Ω →+* ℂ, ∀ x, e (algebraMap F Ω x) = φ x :=
    ⟨_, ComplexEmbedding.lift_algebraMap_apply Ω (Complex.ofRealHom.comp φ)⟩
  obtain ⟨c, hc⟩ := ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := F) e (ComplexEmbedding.conjugate e) (RingHom.ext fun x => by simp [eq])
  exact ⟨c.symm, e, eq, RingHom.congr_fun hc⟩

theorem exists_odd_at [IsAlgClosed Ω] (k : Type) [Field k] (φ₀ : F →+* ℝ) : ∃ χ : Gal(Ω/ℚ) → k, IsFiniteCharacter (inclusion Ω F).range χ ∧
    ∀ φ c, IsConjugationOver φ c → χ (inclusion Ω F c) = if φ = φ₀ then -1 else 1 := by
  obtain ⟨x, ne, signs⟩ := Science.RayClassElements.exists_integer_neg_iff_mem {φ₀}
  obtain ⟨s, square⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap F Ω x) two_pos
  have distinct : -s ≠ s := fun e => ne (by simpa [CharZero.neg_eq_self_iff.1 e] using square.symm)
  have moves {g} (mem : g ∈ (inclusion Ω F).range) : g s = s ∨ g s = -s :=
    sq_eq_sq_iff_eq_or_eq_neg.1 (by rw [← map_pow, square, mem_range_inclusion_iff.1 mem])
  refine ⟨fun g => if g ∈ (inclusion Ω F).range then if g s = s then 1 else -1 else 0, ⟨fun _ no => if_neg no, ?_, fun g hg h hh => ?_⟩, ?_⟩
  · filter_upwards [eventually_fixes ℚ (algebraMap F Ω), (stabilizer_isOpen_of_isIntegral (K := ℚ) s).mem_nhds (one_mem _)] with g fixes root
    exact (if_pos (mem_range_inclusion fixes)).trans (if_pos root)
  · rw [if_pos hg, if_pos hh, if_pos (mul_mem hg hh)]
    rcases moves hg with a | a <;> rcases moves hh with b | b <;> simp [a, b, distinct]
  rintro φ c ⟨e, real, conj⟩
  have value : e s ^ 2 = φ x := by rw [← map_pow, square, real]
  have iff : inclusion Ω F c s = s ↔ ¬φ = φ₀ := by
    rw [← Set.mem_singleton_iff (b := φ₀), ← signs, not_lt, ← Complex.zero_le_real, ← value, Complex.sq_nonneg_iff, ← Complex.conj_eq_iff_im, ← conj]
    exact e.injective.eq_iff.symm
  exact (if_pos ⟨c, rfl⟩).trans ((if_congr iff rfl rfl).trans (ite_not ..))

end FontaineMazurTheory.Automorphy.CMFields
