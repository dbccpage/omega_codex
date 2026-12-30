import Gln.PCurvature.GrothendieckKatz.Basic.Defs

noncomputable section

open Module
open scoped Matrix

namespace GrothendieckKatz

variable {k A M : Type} [Field k] [CommRing A] [Algebra k A] [AddCommGroup M] [Module A M] {n : ℕ}
  (C : Connection k A M) (e : Basis (Fin n) A M)

theorem Connection.repr_nabla (D : Derivation k A A) (m : M) :
    ⇑(e.repr (C.nabla D m)) = D ∘ e.repr m + C.matrix e D *ᵥ e.repr m := by
  conv_lhs => rw [← e.sum_repr m, map_sum (C.nabla D)]
  simp only [C.leibniz, Finset.sum_add_distrib, map_add, Finsupp.coe_add, e.repr_sum_self]
  ext i
  simp [Matrix.mulVec, dotProduct, Connection.matrix, Basis.toMatrix_apply, mul_comm, add_comm]

private theorem Connection.toMatrix_nabla (D : Derivation k A A) (v : Fin n → M) :
    (e.toMatrix fun j => C.nabla D (v j)) = (e.toMatrix v).map D + C.matrix e D * e.toMatrix v :=
  Matrix.ext fun i j => congrFun (C.repr_nabla e D (v j)) i

private theorem toMatrix_sub (v w : Fin n → M) :
    (e.toMatrix fun j => v j - w j) = e.toMatrix v - e.toMatrix w := by
  ext i j
  simp [Basis.toMatrix_apply]

theorem Connection.isConnection_matrix : IsConnection (C.matrix e) where
  add D D' := by
    ext i j
    simp [Connection.matrix, Basis.toMatrix_apply]
  smul a D := by
    ext i j
    simp [Connection.matrix, Basis.toMatrix_apply]
  lie D D' := by
    rw [Connection.matrix]
    simp only [C.integrable]
    rw [toMatrix_sub, C.toMatrix_nabla e D fun j => C.nabla D' (e j),
      C.toMatrix_nabla e D' fun j => C.nabla D (e j)]
    exact add_sub_add_comm _ _ _ _

private theorem Connection.toMatrix_iterate_nabla (D : Derivation k A A) (p : ℕ) :
    (e.toMatrix fun j => (C.nabla D)^[p] (e j)) = iterMatrix D (C.matrix e D) p := by
  induction p with
  | zero => exact e.toMatrix_self
  | succ p ih =>
    simp only [Function.iterate_succ_apply']
    rw [C.toMatrix_nabla, ih, iterMatrix]

private theorem Connection.pCurvature_eq_iterMatrix_sub (p : ℕ) (D D' : Derivation k A A) :
    C.pCurvature e p D D' = iterMatrix D (C.matrix e D) p - C.matrix e D' := by
  rw [Connection.pCurvature, toMatrix_sub, C.toMatrix_iterate_nabla]
  rfl

theorem Connection.pCurvaturesIn_iff (𝔥 : Set (Matrix (Fin n) (Fin n) A)) :
    C.PCurvaturesIn e 𝔥 ↔ MatrixPCurvaturesIn (C.matrix e) 𝔥 := by
  simp only [Connection.PCurvaturesIn, C.pCurvature_eq_iterMatrix_sub]
  rfl

end GrothendieckKatz
