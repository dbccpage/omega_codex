import Mathlib

noncomputable section

open Matrix Finset

namespace FontaineMazurTheory.Local.Hodge.Wedge

variable {R S : Type} [CommRing R] [CommRing S] {r k : ℕ}

def subset : Fin (r.choose k) ≃ Set.powersetCard (Fin r) k :=
  (Finite.equivFinOfCardEq (by rw [Set.powersetCard.card, Nat.card_fin])).symm

def pick (s : Fin (r.choose k)) : Fin k → Fin r := Set.powersetCard.ofFinEmbEquiv.symm (subset s)

def pickEquiv (s : Fin (r.choose k)) : Fin k ≃ (subset s).1 := ((subset s).1.orderIsoOfFin (subset s).2).toEquiv

variable (k) in
def wedge : Matrix (Fin r) (Fin r) R →* Matrix (Fin (r.choose k)) (Fin (r.choose k)) R where
  toFun A := LinearMap.toMatrixAlgEquiv (((Pi.basisFun R (Fin r)).exteriorPower k).reindex subset.symm) (exteriorPower.map k A.mulVecLin)
  map_one' := by rw [mulVecLin_one, exteriorPower.map_id, LinearMap.toMatrixAlgEquiv_id]
  map_mul' A B := by rw [mulVecLin_mul, exteriorPower.map_comp, LinearMap.toMatrixAlgEquiv_comp]

variable (A : Matrix (Fin r) (Fin r) R)

theorem wedge_apply (s t) : wedge k A s t = (A.submatrix (pick s) (pick t)).det := by
  refine (LinearMap.toMatrixAlgEquiv_apply ..).trans ?_
  rw [Module.Basis.repr_reindex_apply, Module.Basis.reindex_apply, exteriorPower.basis_apply, exteriorPower.basis_repr_apply,
    exteriorPower.ιMulti_family, exteriorPower.map_apply_ιMulti, exteriorPower.ιMultiDual_apply_ιMulti, ← det_transpose]
  congr 1; ext i j; simp [pick]

theorem wedge_map {F : Type} [FunLike F R S] [RingHomClass F R S] (f : F) : wedge k (A.map f) = (wedge k A).map f := by
  ext s t; rw [map_apply, wedge_apply, wedge_apply]; exact ((f : R →+* S).map_det (A.submatrix (pick s) (pick t))).symm

theorem wedge_diagonal (d : Fin r → R) : wedge k (diagonal d) = diagonal fun s => ∏ j ∈ (subset s).1, d j := by
  ext s t
  rw [← one_mul (diagonal fun s : Fin (r.choose k) => _), mul_diagonal, ← (wedge k).map_one, wedge_apply, wedge_apply,
    ← prod_coe_sort, ← (pickEquiv t).prod_comp, mul_comm, ← det_mul_row]
  congr 1; ext i j
  rw [← one_mul (diagonal d), submatrix_apply, mul_diagonal]; exact mul_comm ..

theorem continuous_wedge [TopologicalSpace R] [IsTopologicalRing R] : Continuous (wedge (R := R) (r := r) k) :=
  continuous_matrix fun s t => by simp only [wedge_apply]; exact (continuous_id.matrix_submatrix _ _).matrix_det

theorem trace_wedge {L : Type} [Field L] [IsAlgClosed L] (A : Matrix (Fin r) (Fin r) L) :
    (wedge k A).trace = A.charpoly.roots.esymm k := by
  have deg : A.charpoly.natDegree = r := by simp
  have card : A.charpoly.roots.card = A.charpoly.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have sum : (wedge k A).trace = ∑ s ∈ powersetCard k (univ : Finset (Fin r)), (A.submatrix (Subtype.val : s → _) Subtype.val).det := by
    rw [sum_subtype (p := (· ∈ Set.powersetCard (Fin r) k)) (F := .ofFinite _) _ (by simp)]
    exact @Fintype.sum_equiv _ _ _ _ (.ofFinite _) _ subset _ _ fun s =>
      (wedge_apply ..).trans (det_submatrix_equiv_self (pickEquiv s) (A.submatrix Subtype.val Subtype.val))
  rcases lt_or_ge r k with lt | le
  · rw [sum, powersetCard_eq_empty.2 (by simpa), Multiset.esymm, Multiset.powersetCard_eq_empty _ (by omega)]; rfl
  have := A.charpoly_coeff_eq_sum_minors k (by simpa)
  rw [← sum, Fintype.card_fin, Polynomial.coeff_eq_esymm_roots_of_card card (by omega), deg, Nat.sub_sub_self le, A.charpoly_monic] at this
  simpa using this.symm

theorem forall_powersetCard (h : Fin r → ℕ) (P : ℕ → Prop) :
    (∀ s ∈ (univ.val.map h).powersetCard k, P s.sum) ↔ ∀ s : Fin (r.choose k), P (∑ j ∈ (subset s).1, h j) := by
  rw [Multiset.powersetCard_map, ← map_val_val_powersetCard, Multiset.forall_mem_map_iff, Multiset.forall_mem_map_iff,
    subset.forall_congr_right (q := fun s => P (∑ j ∈ s.1, h j))]
  simp only [mem_val, mem_powersetCard_univ]
  exact ⟨fun H s => H s.1 s.2, fun H s m => H ⟨s, m⟩⟩

theorem mul_esymm (Z : Multiset R) (k : ℕ) : k * Z.esymm k =
    (-1) ^ (k + 1) * ∑ a ∈ antidiagonal k with a.1 < k, (-1) ^ a.1 * Z.esymm a.1 * (Z.map (· ^ a.2)).sum := by
  classical
  obtain ⟨ι, _, f, rfl⟩ : ∃ (ι : Type) (_ : Fintype ι) (f : ι → R), univ.val.map f = Z := ⟨Z, _, _, Z.map_univ_coe⟩
  simpa [MvPolynomial.aeval_esymm_eq_multiset_esymm, MvPolynomial.psum] using
    congrArg (MvPolynomial.aeval f) (MvPolynomial.mul_esymm_eq_sum ι ℤ k)

end FontaineMazurTheory.Local.Hodge.Wedge
