import Gln.Motives.AbelianVarieties.Weights.Representation.Eigenvalues
import Gln.ForMathlib.Algebra.Matrix.Compound.Basic

noncomputable section
namespace ShtukaTheory.Abelian.Reference.Ordinary
open Polynomial Science.SubspaceTheorem

variable {n R S : Type*} [Fintype n] [DecidableEq n] [CommRing R] [CommRing S] {k : ℕ}

abbrev Subsets (n : Type*) [Fintype n] (k : ℕ) : Type := Set.powersetCard (Fin (Fintype.card n)) k

def wedge (k : ℕ) : Matrix n n R →* Matrix (Subsets n k) (Subsets n k) R where
  toFun A := compound k (A.reindex (Fintype.equivFin n) (Fintype.equivFin n))
  map_one' := by simp [compound_one]
  map_mul' A B := by simp [← compound_mul]

theorem wedge_map (f : R →+* S) (k : ℕ) (A : Matrix n n R) : wedge k (A.map f) = (wedge k A).map f :=
  compound_map f k (A.reindex (Fintype.equivFin n) (Fintype.equivFin n))

theorem continuous_wedge [TopologicalSpace R] [IsTopologicalRing R] (k : ℕ) : Continuous (wedge k : Matrix n n R → _) :=
  continuous_matrix fun _ _ => ((continuous_id.matrix_reindex _ _).matrix_submatrix _ _).matrix_det

theorem trace_wedge (h : k ≤ Fintype.card n) (A : Matrix n n R) :
    (wedge k A).trace = (-1) ^ k * A.charpoly.coeff (Fintype.card n - k) := by
  have := (A.reindex (Fintype.equivFin n) (Fintype.equivFin n)).charpoly_coeff_eq_sum_minors k (by simpa)
  rw [Matrix.charpoly_reindex, Fintype.card_fin] at this
  rw [this, ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul,
    Finset.sum_subtype (p := (· ∈ Set.powersetCard _ k)) (F := inferInstance) (Finset.powersetCard k _) (by simp)]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Matrix.det_submatrix_equiv_self (s.1.orderIsoOfFin s.2).toEquiv]
  rfl

section
variable {K n : Type} [Field K] [IsAlgClosed K] [Fintype n] [DecidableEq n] (A : Matrix n n K)

theorem roots_charpoly_pow (m : ℕ) : (A ^ m).charpoly.roots = A.charpoly.roots.map (· ^ m) := by
  simpa only [Weights.Rep.eigs, ← Matrix.toLin'_pow, Matrix.charpoly_toLin'] using Weights.Rep.eigs_pow A.toLin' m

theorem esymm_roots {P : K[X]} (hP : P.Monic) (h : k ≤ P.natDegree) :
    P.roots.esymm k = (-1) ^ k * P.coeff (P.natDegree - k) := by
  rw [coeff_eq_esymm_roots_of_splits (IsAlgClosed.splits P) (Nat.sub_le _ _), hP.leadingCoeff, Nat.sub_sub_self h]
  simp [← mul_assoc, ← mul_pow]

theorem roots_charpoly_wedge [CharZero K] (h : k ≤ Fintype.card n) :
    (wedge k A).charpoly.roots = (A.charpoly.roots.powersetCard k).map Multiset.prod := by
  refine Weights.Rep.multiset_eq_of_sum_pow fun m => ?_
  have := esymm_roots (k := k) (A ^ m).charpoly_monic (by simpa)
  rw [Matrix.charpoly_natDegree_eq_dim, ← trace_wedge h] at this
  rw [← roots_charpoly_pow, ← Matrix.trace_eq_sum_roots_charpoly, ← map_pow, ← this, roots_charpoly_pow, Multiset.esymm,
    Multiset.powersetCard_map]
  simp [Multiset.prod_map_pow]
end

end ShtukaTheory.Abelian.Reference.Ordinary
