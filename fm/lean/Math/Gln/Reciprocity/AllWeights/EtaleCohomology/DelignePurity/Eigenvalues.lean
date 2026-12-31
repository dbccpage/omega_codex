import Mathlib
import Gln.Reciprocity.AllWeights.EtaleCohomology.DelignePurity.SpectralMapping

noncomputable section

open Module

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties

variable {F V W : Type} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W] (ι : F →+* ℂ)


open scoped Classical in
def eigenvalues (u : End F V) : Multiset ℂ := if _h : Module.Finite F V then (u.charpoly.map ι).roots else 0

theorem eigenvalues_eq [Module.Finite F V] (u : End F V) : eigenvalues ι u = (u.charpoly.map ι).roots := by
  unfold eigenvalues
  rw [dif_pos ‹_›]

theorem ComplexEigenvalues.of_not_finite (h : ¬ Module.Finite F V) (u : End F V) : eigenvalues ι u = 0 := by
  unfold eigenvalues
  rw [dif_neg h]

theorem ComplexEigenvalues.eq_matrix [Module.Finite F V] {n : Type} [Fintype n] [DecidableEq n] (b : Basis n F V)
    (u : End F V) : eigenvalues ι u = ((LinearMap.toMatrix b b u).map ι).charpoly.roots := by
  rw [eigenvalues_eq, Matrix.charpoly_map, LinearMap.charpoly_toMatrix]

theorem card_eigenvalues (u : End F V) : (eigenvalues ι u).card = finrank F V := by
  by_cases h : Module.Finite F V
  · rw [ComplexEigenvalues.eq_matrix ι (finBasis F V), ComplexEigenvalues.card_roots, Fintype.card_fin]
  · rw [ComplexEigenvalues.of_not_finite ι h, finrank_of_not_finite h, Multiset.card_zero]

theorem zero_notMem_eigenvalues {u : End F V} (unit : IsUnit u) : 0 ∉ eigenvalues ι u := by
  by_cases h : Module.Finite F V
  · rw [ComplexEigenvalues.eq_matrix ι (finBasis F V)]
    intro h0
    have h1 := Multiset.prod_eq_zero h0
    rw [← Matrix.det_eq_prod_roots_charpoly, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
      LinearMap.det_toMatrix] at h1
    exact ((unit.map LinearMap.det).map ι).ne_zero h1
  · rw [ComplexEigenvalues.of_not_finite ι h]
    exact Multiset.notMem_zero 0

theorem eigenvalues_pow (u : End F V) (n : ℕ) : eigenvalues ι (u ^ n) = (eigenvalues ι u).map (· ^ n) := by
  by_cases h : Module.Finite F V
  · rw [ComplexEigenvalues.eq_matrix ι (finBasis F V), ComplexEigenvalues.eq_matrix ι (finBasis F V),
      ← ComplexEigenvalues.roots_pow, ← LinearMap.toMatrix_pow, ← RingHom.mapMatrix_apply, map_pow,
      RingHom.mapMatrix_apply]
  · rw [ComplexEigenvalues.of_not_finite ι h, ComplexEigenvalues.of_not_finite ι h, Multiset.map_zero]

theorem eigenvalues_conj (e : V ≃ₗ[F] W) (u : End F V) : eigenvalues ι (e.conj u) = eigenvalues ι u := by
  by_cases h : Module.Finite F V
  · haveI : Module.Finite F W := Module.Finite.equiv e
    rw [eigenvalues_eq, eigenvalues_eq, LinearEquiv.charpoly_conj]
  · rw [ComplexEigenvalues.of_not_finite ι h,
      ComplexEigenvalues.of_not_finite ι (fun h' : Module.Finite F W => h (Module.Finite.equiv e.symm))]

theorem sum_eigenvalues (u : End F V) : (eigenvalues ι u).sum = ι (LinearMap.trace F V u) := by
  by_cases h : Module.Finite F V
  · rw [ComplexEigenvalues.eq_matrix ι (finBasis F V), ← Matrix.trace_eq_sum_roots_charpoly,
      LinearMap.trace_eq_matrix_trace F (finBasis F V)]
    simp [Matrix.trace]
  · rw [ComplexEigenvalues.of_not_finite ι h, LinearMap.trace, dif_neg]
    · simp
    · rintro ⟨s, ⟨b⟩⟩
      exact h (Module.Finite.of_basis b)

end ReciprocityAllWeights.EtaleCohomologyOfVarieties
