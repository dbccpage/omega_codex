import Gln.GaussianModel.Foundations.Motives.ClassicalTheorems.CompactGroupLine
import Gln.GaussianModel.Foundations.Flow.Defs

namespace GaussianFoundations.Motives.Classic
open Polynomial
variable {n : ℕ}

theorem isIntegral_matrix {U : Matrix (Fin n) (Fin n) ℂ} (h : ∀ z ∈ spectrum ℂ U, IsAlgebraic ℚ z) : IsIntegral ℚ U := by
  refine ⟨(U.charpoly.roots.map (minpoly ℚ)).prod, monic_multiset_prod_of_monic _ _ fun z m =>
    minpoly.monic (h z (Matrix.mem_spectrum_iff_isRoot_charpoly.2 (isRoot_of_mem_roots m))).isIntegral, ?_⟩
  obtain ⟨q, e⟩ := Multiset.prod_dvd_prod_of_dvd (S := U.charpoly.roots) (X - C ·) (map (algebraMap ℚ ℂ) ∘ minpoly ℚ) fun z _ =>
    dvd_iff_isRoot.2 (by simp)
  rw [← aeval_def, ← aeval_map_algebraMap ℂ, Polynomial.map_multiset_prod, Multiset.map_map, e,
    ← (IsAlgClosed.splits _).eq_prod_roots_of_monic U.charpoly_monic, map_mul, U.aeval_self_charpoly, zero_mul]

theorem range_eq {Z : Flow} (π : Z →ₜ* Matrix.unitaryGroup (Fin n) ℂ)
    (many : {p : ℕ | p.Prime ∧ ∃ g, Z.pos g = Real.log p ∧ ∀ z ∈ spectrum ℂ (π g).1, IsAlgebraic ℚ z}.Infinite) (z) :
    ∃ g, Z.pos g = 0 ∧ π g = π z := by
  have : CompactSpace (Matrix.unitaryGroup (Fin n) ℂ) := isCompact_iff_compactSpace.1 <|
    (isCompact_closedBall (0 : ℂ) 1).matrix.of_isClosed_subset isClosed_unitary fun _ m i j => by simpa using entry_norm_bound_of_unitary m i j
  have : SeparatingDual ℂ (Matrix (Fin n) (Fin n) ℂ) := inferInstanceAs (SeparatingDual ℂ (Fin n → Fin n → ℂ))
  let p := (Fin.valEmbedding (n := 3)).trans many.natEmbedding
  obtain ⟨g, m, e⟩ : π (Z.real (Z.pos z)) ∈ Z.ker.map π.1 := mem_of_three_primes (A := Matrix (Fin n) (Fin n) ℂ)
    (fun _ : Unit => ⟨Submonoid.subtype _, continuous_subtype_val⟩) (fun a b h => Subtype.ext (h ())) (Y := π.1.range) (K := Z.ker.map π.1)
    (Z.isCompact_ker.image π.continuous).isClosed (by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; exact ⟨a * b * a⁻¹ * b⁻¹, by simp, by simp⟩)
    ⟨fun t => π (Z.real t), by simp, by simp [Z.real_add]⟩ (π.continuous.comp Z.continuous_real) (fun _ => ⟨_, rfl⟩)
    (Subtype.val_injective.comp p.injective) (fun a => (p a).2.1) (fun a => have ⟨g, e, alg⟩ := (p a).2.2
      ⟨π g, ⟨g, rfl⟩, ⟨_, by simp [e], map_div π ..⟩, fun _ => isIntegral_matrix alg⟩) (Z.pos z)
  exact ⟨g * Z.phase z, by simpa using m, by rw [map_mul, show π g = _ from e, ← map_mul, Z.real_mul_phase]⟩

end GaussianFoundations.Motives.Classic
