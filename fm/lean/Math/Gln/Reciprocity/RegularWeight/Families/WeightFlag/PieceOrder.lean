import Gln.Reciprocity.RegularWeight.Families.WeightFlag.CosetPolynomials

noncomputable section
namespace PhiModuleTheory.O.DominanceOrderJacobianMinor
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.GoodLowerTriangular ChangeOfWeight.LoFn ChangeOfWeight.RestrictedSeriesDerivative PhiModuleTheory.D Matrix
open scoped Kronecker

section
variable {F : Type} [Field F] {O : Subring F} (L : LocalDataAtP O) (S D : Finset L.Emb) (k : ℕ)
  [LinearOrder (PositiveRootVariables L S)] [Fintype (PositiveRootVariables L S)] [Fintype (VariableSubsetsOfCard L S D k)] {nV : ℕ}

def pieceSortKey (x : Fin nV × VariableSubsetsOfCard L S D k) : ℕ ×ₗ (ℕ ×ₗ ℕ) :=
  toLex (x.1.val, toLex (∑ v ∈ x.2.1, wv L S v, (Fintype.equivFin (VariableSubsetsOfCard L S D k) x.2).val))

omit [LinearOrder (PositiveRootVariables L S)] [Fintype (PositiveRootVariables L S)] in
theorem pieceSortKey_injective : Function.Injective (pieceSortKey (nV := nV) L S D k) := by
  intro x y h
  simp only [pieceSortKey, toLex_inj, Prod.mk.injEq] at h
  exact Prod.ext (Fin.ext h.1) ((Fintype.equivFin _).injective (Fin.ext h.2.2))

omit [LinearOrder (PositiveRootVariables L S)] [Fintype (PositiveRootVariables L S)] in
theorem lt_or_of_pieceSortKey_lt {x x' : Fin nV × VariableSubsetsOfCard L S D k} (h : pieceSortKey L S D k x' < pieceSortKey L S D k x) :
    x'.1 < x.1 ∨ (x'.1 = x.1 ∧ x'.2 ≠ x.2 ∧ ∑ v ∈ x'.2.1, wv L S v ≤ ∑ v ∈ x.2.1, wv L S v) := by
  have hne : x' ≠ x := fun he => lt_irrefl _ (he ▸ h)
  simp only [pieceSortKey, Prod.Lex.toLex_lt_toLex] at h
  rcases h with h | ⟨h1, h2⟩
  · exact Or.inl h
  · right
    have h1' : x'.1 = x.1 := Fin.ext h1
    refine ⟨h1', fun h3 => hne (Prod.ext h1' h3), ?_⟩
    rcases h2 with h2 | ⟨h2, -⟩
    · exact h2.le
    · exact h2.le
end

section
variable {ν β κ : Type} {n : ℕ}

def rIdx (σ : Fin n ≃ ν × κ) : Fin n × β ≃ (ν × β) × κ where
  toFun x := (((σ x.1).1, x.2), (σ x.1).2)
  invFun y := (σ.symm (y.1.1, y.2), y.1.2)
  left_inv x := by simp
  right_inv y := by simp
end

section
variable {F : Type} [Field F] {O : Subring F} {L : LocalDataAtP O} {S : Finset L.Emb} (D : Finset L.Emb) (k : ℕ)
  [LinearOrder (PositiveRootVariables L S)] [Fintype (PositiveRootVariables L S)] [Fintype (VariableSubsetsOfCard L S D k)] {B : Type} [CommRing B]

omit [LinearOrder (PositiveRootVariables L S)] [Fintype (PositiveRootVariables L S)] [Fintype (VariableSubsetsOfCard L S D k)] in
theorem blk_ne {X : Matrix (PositiveRootVariables L S) (PositiveRootVariables L S) B} (hX : ∀ v w, v.1 ≠ w.1 → X v w = 0) :
    ∀ v w, X v w ≠ 0 → (fun u : PositiveRootVariables L S => u.1) v = (fun u : PositiveRootVariables L S => u.1) w :=
  fun v w h => by_contra fun hn => h (hX v w hn)

theorem subtypeMinorMatrix_mul_mul (X Y Z : Matrix (PositiveRootVariables L S) (PositiveRootVariables L S) B) (hX : ∀ v w, v.1 ≠ w.1 → X v w = 0)
    (hZ : ∀ v w, v.1 ≠ w.1 → Z v w = 0) :
    subtypeMinorMatrix (fun K : Finset (PositiveRootVariables L S) => K.card = k ∧ ∀ v ∈ K, v.1.1 ∈ D) X *
      subtypeMinorMatrix (fun K : Finset (PositiveRootVariables L S) => K.card = k ∧ ∀ v ∈ K, v.1.1 ∈ D) Y *
      subtypeMinorMatrix (fun K : Finset (PositiveRootVariables L S) => K.card = k ∧ ∀ v ∈ K, v.1.1 ∈ D) Z =
      subtypeMinorMatrix (fun K : Finset (PositiveRootVariables L S) => K.card = k ∧ ∀ v ∈ K, v.1.1 ∈ D) (X * Y * Z) := by
  rw [subtypeMinorMatrix_mul _ X Y fun K _ M h => blk_left (fun u : PositiveRootVariables L S => u.1) (fun t : S => t.1 ∈ D) k
      (blk_ne hX) K.2.1 K.2.2 M _ h,
    subtypeMinorMatrix_mul _ (X * Y) Z fun _ Lk M h => blk_right (fun u : PositiveRootVariables L S => u.1) (fun t : S => t.1 ∈ D) k
      (blk_ne hZ) Lk.2.1 Lk.2.2 M _ h]

theorem subtypeMinorMatrix_mul_eq_one [DecidableEq (VariableSubsetsOfCard L S D k)] (X Y : Matrix (PositiveRootVariables L S) (PositiveRootVariables L S) B)
    (hX : ∀ v w, v.1 ≠ w.1 → X v w = 0) (h : X * Y = 1) :
    subtypeMinorMatrix (fun K : Finset (PositiveRootVariables L S) => K.card = k ∧ ∀ v ∈ K, v.1.1 ∈ D) X *
      subtypeMinorMatrix (fun K : Finset (PositiveRootVariables L S) => K.card = k ∧ ∀ v ∈ K, v.1.1 ∈ D) Y = 1 := by
  rw [subtypeMinorMatrix_mul _ X Y fun K _ M h => blk_left (fun u : PositiveRootVariables L S => u.1) (fun t : S => t.1 ∈ D) k
      (blk_ne hX) K.2.1 K.2.2 M _ h, h, subtypeMinorMatrix_one]
end

end PhiModuleTheory.O.DominanceOrderJacobianMinor

namespace PhiModuleTheory.O.DominanceOrderJacobianMinor
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.GoodLowerTriangular ChangeOfWeight.LoFn ChangeOfWeight.RestrictedSeriesDerivative PhiModuleTheory.D Matrix
open scoped Kronecker

section
variable {F : Type} [Field F] {O : Subring F} {L : LocalDataAtP O} {s : ℕ} {S D : Finset L.Emb} (hD : D ⊆ S)
  [LinearOrder (PositiveRootVariables L S)] [Fintype (PositiveRootVariables L S)] (k : ℕ) [Fintype (VariableSubsetsOfCard L S D k)] [DecidableEq (VariableSubsetsOfCard L S D k)]
  {B : Type} [CommRing B] [Algebra O B] {β β₁ : Type} [Fintype β] [DecidableEq β] [Fintype β₁]
  [DecidableEq β₁] {nV n : ℕ}

def variableSubsetMinorMatrix (X : Matrix (PositiveRootVariables L S) (PositiveRootVariables L S) B) : Matrix (VariableSubsetsOfCard L S D k) (VariableSubsetsOfCard L S D k) B :=
  subtypeMinorMatrix (fun K : Finset (PositiveRootVariables L S) => K.card = k ∧ ∀ v ∈ K, v.1.1 ∈ D) X

def frameG (GV : Pt L s D → Matrix (Fin nV) β₁ O) (H' : Pt L s S → Matrix (PositiveRootVariables L S) (PositiveRootVariables L S) B)
    (σ : Fin n ≃ Fin nV × VariableSubsetsOfCard L S D k) (p : Pt L s S) : Matrix (Fin n × β) ((β₁ × β) × VariableSubsetsOfCard L S D k) B :=
  ((((GV (resP L s S hD p)).map (algebraMap O B)) ⊗ₖ (1 : Matrix β β B)) ⊗ₖ (variableSubsetMinorMatrix k (H' p))ᵀ).submatrix
    (rIdx σ) id

def frameG' (G'V : Pt L s D → Matrix β₁ (Fin nV) O) (H : Pt L s S → Matrix (PositiveRootVariables L S) (PositiveRootVariables L S) B)
    (σ : Fin n ≃ Fin nV × VariableSubsetsOfCard L S D k) (q : Pt L s S) : Matrix ((β₁ × β) × VariableSubsetsOfCard L S D k) (Fin n × β) B :=
  ((((G'V (resP L s S hD q)).map (algebraMap O B)) ⊗ₖ (1 : Matrix β β B)) ⊗ₖ (variableSubsetMinorMatrix k (H q))ᵀ).submatrix
    id (rIdx σ)

theorem frameG_inv (GV : Pt L s D → Matrix (Fin nV) β₁ O) (G'V : Pt L s D → Matrix β₁ (Fin nV) O)
    (H H' : Pt L s S → Matrix (PositiveRootVariables L S) (PositiveRootVariables L S) B) (σ : Fin n ≃ Fin nV × VariableSubsetsOfCard L S D k)
    (hGV : ∀ p, GV p * G'V p = 1 ∧ G'V p * GV p = 1) (hH : ∀ p, H p * H' p = 1 ∧ H' p * H p = 1)
    (hHb : ∀ p v w, v.1 ≠ w.1 → H p v w = 0 ∧ H' p v w = 0) (p : Pt L s S) :
    frameG (β := β) hD k GV H' σ p * frameG' (β := β) hD k G'V H σ p = 1 ∧
      frameG' (β := β) hD k G'V H σ p * frameG (β := β) hD k GV H' σ p = 1 := by
  have hm : ∀ (X : Matrix (Fin nV) β₁ O) (X' : Matrix β₁ (Fin nV) O), X * X' = 1 →
      X.map (algebraMap O B) * X'.map (algebraMap O B) = (1 : Matrix (Fin nV) (Fin nV) B) := fun X X' h => by
    rw [← Matrix.map_mul, h, Matrix.map_one _ (map_zero _) (map_one _)]
  have hm' : ∀ (X : Matrix β₁ (Fin nV) O) (X' : Matrix (Fin nV) β₁ O), X * X' = 1 →
      X.map (algebraMap O B) * X'.map (algebraMap O B) = (1 : Matrix β₁ β₁ B) := fun X X' h => by
    rw [← Matrix.map_mul, h, Matrix.map_one _ (map_zero _) (map_one _)]
  constructor
  · unfold frameG frameG' variableSubsetMinorMatrix
    rw [submatrix_mul_submatrix_id, kron_two _ _ _ _ (hm _ _ (hGV _).1)
      (subtypeMinorMatrix_mul_eq_one D k _ _ (fun v w h => (hHb p v w h).1) (hH p).1), Matrix.submatrix_one_equiv]
  · unfold frameG frameG' variableSubsetMinorMatrix
    rw [Matrix.submatrix_mul_equiv, kron_two _ _ _ _ (hm' _ _ (hGV _).2)
      (subtypeMinorMatrix_mul_eq_one D k _ _ (fun v w h => (hHb p v w h).2) (hH p).2), Matrix.submatrix_id_id]
end

section
variable {F : Type} [Field F] {O : Subring F} {L : LocalDataAtP O} {s : ℕ} {S D : Finset L.Emb} (hD : D ⊆ S)
  [LinearOrder (PositiveRootVariables L S)] [Fintype (PositiveRootVariables L S)] (k : ℕ) [Fintype (VariableSubsetsOfCard L S D k)] [DecidableEq (VariableSubsetsOfCard L S D k)]
  {B : Type} [CommRing B] [Algebra O B] {β β₁ : Type} [Fintype β] [DecidableEq β] [Fintype β₁]
  [DecidableEq β₁] {nV n : ℕ}

theorem frameG_poly (GV : Pt L s D → Matrix (Fin nV) β₁ O) (G'V : Pt L s D → Matrix β₁ (Fin nV) O)
    (H H' : Pt L s S → Matrix (PositiveRootVariables L S) (PositiveRootVariables L S) B) (σ : Fin n ≃ Fin nV × VariableSubsetsOfCard L S D k)
    (hGVp : ∀ x y, IsPolynomialOnCosets L s D (fun p => GV p x y) ∧ IsPolynomialOnCosets L s D fun p => G'V p y x)
    (hHp : ∀ v w, IsPolynomialOnCosets L s S (fun p => H p v w) ∧ IsPolynomialOnCosets L s S fun p => H' p v w) :
    ∀ x y, IsPolynomialOnCosets L s S (fun p => frameG (β := β) hD k GV H' σ p x y) ∧
      IsPolynomialOnCosets L s S fun p => frameG' (β := β) hD k G'V H σ p y x := by
  intro x y
  constructor
  · show IsPolynomialOnCosets L s S (fun p => algebraMap O B (GV (resP L s S hD p) (σ x.1).1 y.1.1) *
      (1 : Matrix β β B) x.2 y.1.2 * finsetMinor (H' p) y.2.1 (σ x.1).2.1)
    exact cosetPolynomial_mul_of L s S (cosetPolynomial_mul_of L s S (cosetPolynomial_restrictPoint L s S hD (hGVp _ _).1) (cosetPolynomial_of_const L s S _))
      (polyC_finsetMinor L s S H' (fun v w => (hHp v w).2) _ _)
  · show IsPolynomialOnCosets L s S (fun p => algebraMap O B (G'V (resP L s S hD p) y.1.1 (σ x.1).1) *
      (1 : Matrix β β B) y.1.2 x.2 * finsetMinor (H p) (σ x.1).2.1 y.2.1)
    exact cosetPolynomial_mul_of L s S (cosetPolynomial_mul_of L s S (cosetPolynomial_restrictPoint L s S hD (hGVp _ _).2) (cosetPolynomial_of_const L s S _))
      (polyC_finsetMinor L s S H (fun v w => (hHp v w).1) _ _)

theorem minorMatrix_eq_smul_kronecker (e : B) (C : Matrix β₁ β₁ B) (R : Matrix β β B) (J : Matrix (PositiveRootVariables L S) (PositiveRootVariables L S) B) :
    ((fun (y x : (β₁ × β) × VariableSubsetsOfCard L S D k) => e * (C y.1.1 x.1.1 * R y.1.2 x.1.2) * finsetMinor J x.2.1 y.2.1) :
      Matrix ((β₁ × β) × VariableSubsetsOfCard L S D k) ((β₁ × β) × VariableSubsetsOfCard L S D k) B) =
      e • ((C ⊗ₖ R) ⊗ₖ (variableSubsetMinorMatrix (D := D) k J)ᵀ) := by
  ext y x
  simp [variableSubsetMinorMatrix, subtypeMinorMatrix, Matrix.kroneckerMap_apply]
  ring

theorem tri_entry (GVp : Matrix (Fin nV) β₁ O) (C : Matrix β₁ β₁ O) (G'Vq : Matrix β₁ (Fin nV) O)
    (R : Matrix β β B) (Hq J H'p : Matrix (PositiveRootVariables L S) (PositiveRootVariables L S) B) (e : B) (σ : Fin n ≃ Fin nV × VariableSubsetsOfCard L S D k)
    (hHq : ∀ v w, v.1 ≠ w.1 → Hq v w = 0) (hH'p : ∀ v w, v.1 ≠ w.1 → H'p v w = 0) (x y : Fin n × β) :
    ((((GVp.map (algebraMap O B)) ⊗ₖ (1 : Matrix β β B)) ⊗ₖ (variableSubsetMinorMatrix (D := D) k H'p)ᵀ).submatrix (rIdx σ) id *
      (e • (((C.map (algebraMap O B)) ⊗ₖ R) ⊗ₖ (variableSubsetMinorMatrix (D := D) k J)ᵀ)) *
      (((G'Vq.map (algebraMap O B)) ⊗ₖ (1 : Matrix β β B)) ⊗ₖ (variableSubsetMinorMatrix (D := D) k Hq)ᵀ).submatrix id (rIdx σ)) x y =
      e * (algebraMap O B ((GVp * C * G'Vq) (σ x.1).1 (σ y.1).1) * R x.2 y.2 *
        finsetMinor (Hq * J * H'p) (σ y.1).2.1 (σ x.1).2.1) := by
  rw [submatrix_mul_mul_submatrix, kron_three]
  unfold variableSubsetMinorMatrix
  rw [subtypeMinorMatrix_mul_mul D k Hq J H'p hHq hH'p]
  simp only [rIdx, subtypeMinorMatrix, Matrix.kroneckerMap_apply, Matrix.submatrix_apply, Matrix.smul_apply,
    Matrix.transpose_apply, Matrix.of_apply, smul_eq_mul, Equiv.coe_fn_mk, Matrix.one_apply, id]
  rw [← Matrix.map_mul, ← Matrix.map_mul, Matrix.map_apply]
end

end PhiModuleTheory.O.DominanceOrderJacobianMinor
