import Gln.Reciprocity.RegularWeight.Adeles.UnitaryGroup.FixedPoints
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.GeometricSums
import Gln.Functoriality.SmallRank.Adeles.AlgebrasWithInvolution.StrongApproximation
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix
set_option linter.unnecessarySeqFocus false
noncomputable section
namespace IwahoriModel.LandherrSplitUnitary
theorem splitHermitian_mul_self (A : Type) [CommRing A] : UnitaryLift.EvenFormMatrix Rank.r A * UnitaryLift.EvenFormMatrix Rank.r A = 1 := by
  simp [UnitaryLift.EvenFormMatrix, fromBlocks_multiply]
theorem splitHermitian_conjTranspose (A : Type) [CommRing A] [StarRing A] : (UnitaryLift.EvenFormMatrix Rank.r A)ᴴ = UnitaryLift.EvenFormMatrix Rank.r A := by
  simp [UnitaryLift.EvenFormMatrix, fromBlocks_conjTranspose]
theorem splitHermitian_map {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) : (UnitaryLift.EvenFormMatrix Rank.r A).map f = UnitaryLift.EvenFormMatrix Rank.r B := by
  simp [UnitaryLift.EvenFormMatrix, fromBlocks_map]
theorem splitHermitian_mul_splitHermitian_mul {A : Type} [CommRing A] (X : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) A) :
    UnitaryLift.EvenFormMatrix Rank.r A * (UnitaryLift.EvenFormMatrix Rank.r A * X) = X := by
  rw [← Matrix.mul_assoc, splitHermitian_mul_self, Matrix.one_mul]
variable (F : Type) [Field F] [NumberField F] [IsCMField F]
def SplitInvolutionMatrix : Type := Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) F
instance : Ring (SplitInvolutionMatrix F) := inferInstanceAs (Ring (Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) F))
instance : Algebra F (SplitInvolutionMatrix F) := inferInstanceAs (Algebra F (Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) F))
instance : FiniteDimensional F (SplitInvolutionMatrix F) := inferInstanceAs (FiniteDimensional F (Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) F))
def splitAdjoint (b : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) F) : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) F := UnitaryLift.EvenFormMatrix Rank.r F * bᴴ * UnitaryLift.EvenFormMatrix Rank.r F
variable {F} in
theorem splitAdjoint_splitAdjoint (b : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) F) : splitAdjoint F (splitAdjoint F b) = b := by
  simp only [splitAdjoint, conjTranspose_mul, splitHermitian_conjTranspose, conjTranspose_conjTranspose, Matrix.mul_assoc,
    splitHermitian_mul_splitHermitian_mul, splitHermitian_mul_self, Matrix.mul_one]
variable {F} in
theorem splitAdjoint_mul (a b : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) F) : splitAdjoint F (a * b) = splitAdjoint F b * splitAdjoint F a := by
  simp only [splitAdjoint, conjTranspose_mul, Matrix.mul_assoc, splitHermitian_mul_splitHermitian_mul]
variable {F} in
theorem splitAdjoint_smul (a : F) (b : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) F) : splitAdjoint F (a • b) = star a • splitAdjoint F b := by
  simp only [splitAdjoint, conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul]
instance : StarRing (SplitInvolutionMatrix F) where
  star b := splitAdjoint F b
  star_involutive b := splitAdjoint_splitAdjoint (F := F) b
  star_mul a b := splitAdjoint_mul (F := F) a b
  star_add a b := by
    change splitAdjoint F (a + b : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) F) = splitAdjoint F a + splitAdjoint F b
    exact (congrArg (· * UnitaryLift.EvenFormMatrix Rank.r F) ((congrArg (UnitaryLift.EvenFormMatrix Rank.r F * ·) (conjTranspose_add (M := (a : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) F)) b)).trans
      (Matrix.mul_add _ _ _))).trans (Matrix.add_mul _ _ _)
instance : StarModule F (SplitInvolutionMatrix F) where
  star_smul a b := by
    exact splitAdjoint_smul (F := F) a b
theorem star_def (b : SplitInvolutionMatrix F) : (star b : SplitInvolutionMatrix F) = splitAdjoint F b := rfl
def DiagonalizingMatrix : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) ℂ := fromBlocks 1 ((2 : ℂ)⁻¹ • 1) 1 (-((2 : ℂ)⁻¹ • 1))
def DiagonalizingMatrixInv : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) ℂ := fromBlocks ((2 : ℂ)⁻¹ • 1) ((2 : ℂ)⁻¹ • 1) 1 (-1)
theorem signatureMatrix_eq_fromBlocks : SignatureMatrix = fromBlocks 1 0 0 (-1) := by
  ext (i | i) (j | j) <;> simp [SignatureMatrix, signatureSigns, diagonal_apply, one_apply] <;> split_ifs <;> simp
theorem diagonalizingMatrix_mul_inv : DiagonalizingMatrix * DiagonalizingMatrixInv = 1 := by
  rw [DiagonalizingMatrix, DiagonalizingMatrixInv, fromBlocks_multiply, ← fromBlocks_one]; congr 1 <;> ext i j <;> simp [one_apply] <;> split_ifs <;> norm_num
theorem diagonalizingMatrixInv_mul : DiagonalizingMatrixInv * DiagonalizingMatrix = 1 := by
  rw [DiagonalizingMatrix, DiagonalizingMatrixInv, fromBlocks_multiply, ← fromBlocks_one]; congr 1 <;> ext i j <;> simp [one_apply] <;> split_ifs <;> norm_num
theorem diagonalizingMatrix_mul_splitHermitian : DiagonalizingMatrix * UnitaryLift.EvenFormMatrix Rank.r ℂ = SignatureMatrix * DiagonalizingMatrixInvᴴ := by
  rw [DiagonalizingMatrix, DiagonalizingMatrixInv, UnitaryLift.EvenFormMatrix, signatureMatrix_eq_fromBlocks, fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_multiply]
  congr 1 <;> ext i j <;> simp [one_apply]
theorem splitHermitian_mul_diagonalizingMatrixInv : UnitaryLift.EvenFormMatrix Rank.r ℂ * DiagonalizingMatrixInv = DiagonalizingMatrixᴴ * SignatureMatrix := by
  rw [DiagonalizingMatrix, DiagonalizingMatrixInv, UnitaryLift.EvenFormMatrix, signatureMatrix_eq_fromBlocks, fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_multiply]
  congr 1 <;> ext i j <;> simp [one_apply]
variable {F}
theorem emb_star (φ : F →+* ℂ) (x : F) : φ (star x) = star (φ x) :=
  IsCMField.complexEmbedding_complexConj F φ x
theorem mapMatrix_splitAdjoint (φ : F →+* ℂ) (b : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) F) :
    φ.mapMatrix (splitAdjoint F b) = UnitaryLift.EvenFormMatrix Rank.r ℂ * (φ.mapMatrix b)ᴴ * UnitaryLift.EvenFormMatrix Rank.r ℂ := by
  simp only [splitAdjoint, map_mul, RingHom.mapMatrix_apply, splitHermitian_map, conjTranspose_map _ (emb_star φ)]
theorem psi_mul (φ : F →+* ℂ) (a b : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) F) :
    DiagonalizingMatrix * φ.mapMatrix (a * b) * DiagonalizingMatrixInv = (DiagonalizingMatrix * φ.mapMatrix a * DiagonalizingMatrixInv) * (DiagonalizingMatrix * φ.mapMatrix b * DiagonalizingMatrixInv) := by
  rw [map_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc DiagonalizingMatrixInv DiagonalizingMatrix, diagonalizingMatrixInv_mul, Matrix.one_mul]
theorem psi_add (φ : F →+* ℂ) (a b : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) F) :
    DiagonalizingMatrix * φ.mapMatrix (a + b) * DiagonalizingMatrixInv = DiagonalizingMatrix * φ.mapMatrix a * DiagonalizingMatrixInv + DiagonalizingMatrix * φ.mapMatrix b * DiagonalizingMatrixInv := by
  rw [map_add, Matrix.mul_add, Matrix.add_mul]
theorem psi_scal (φ : F →+* ℂ) (a : F) : reindexAlgEquiv ℂ ℂ IwahoriModel.VH.ix4
    (DiagonalizingMatrix * φ.mapMatrix (algebraMap F (Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) F) a) * DiagonalizingMatrixInv) = scalar (Fin (2 * Rank.r)) (φ a) := by
  rw [algebraMap_eq_diagonal, RingHom.mapMatrix_apply, diagonal_map (map_zero φ)]
  simp only [Pi.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
  rw [← smul_one_eq_diagonal, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, diagonalizingMatrix_mul_inv, map_smul, map_one,
    scalar_apply, smul_one_eq_diagonal]
def diagonalizingConjHom (φ : F →+* ℂ) : SplitInvolutionMatrix F →+* Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) ℂ where
  toFun b := DiagonalizingMatrix * φ.mapMatrix (b : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) F) * DiagonalizingMatrixInv
  map_one' := by
    change DiagonalizingMatrix * φ.mapMatrix (1 : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) F) * DiagonalizingMatrixInv = 1
    rw [map_one, Matrix.mul_one, diagonalizingMatrix_mul_inv]
  map_mul' a b := by
    exact psi_mul φ a b
  map_zero' := by
    change DiagonalizingMatrix * φ.mapMatrix (0 : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) F) * DiagonalizingMatrixInv = 0
    rw [map_zero, Matrix.mul_zero, Matrix.zero_mul]
  map_add' a b := by
    exact psi_add φ a b
def splitSignatureSign (a : Fin (2 * Rank.r)) : ℤˣ := if (a : ℕ) < Rank.r then 1 else -1
theorem sigDiag : diagonal (fun a : Fin (2 * Rank.r) => (((splitSignatureSign a : ℤˣ) : ℤ) : ℂ)) = reindexAlgEquiv ℂ ℂ IwahoriModel.VH.ix4 SignatureMatrix := by
  rw [coe_reindexAlgEquiv, reindex_apply, SignatureMatrix, submatrix_diagonal_equiv]
  congr 1; funext a
  obtain ⟨k, rfl⟩ := IwahoriModel.VH.ix4.surjective a
  rcases k with k | k
  · have h : ((IwahoriModel.VH.ix4 (Sum.inl k) : Fin (2 * Rank.r)) : ℕ) = k := by simp [IwahoriModel.VH.ix4]
    simp [splitSignatureSign, signatureSigns, h]
  · have h : ((IwahoriModel.VH.ix4 (Sum.inr k) : Fin (2 * Rank.r)) : ℕ) = Rank.r + (Rank.r - (k + 1)) := by
      simp [IwahoriModel.VH.ix4, Fin.rev]
      omega
    have hk := k.2
    have h2 : ¬ ((IwahoriModel.VH.ix4 (Sum.inr k) : Fin (2 * Rank.r)) : ℕ) < Rank.r := by omega
    simp [splitSignatureSign, signatureSigns, h2]
theorem reindexAlgEquiv_conjTranspose (M : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) ℂ) :
    (reindexAlgEquiv ℂ ℂ IwahoriModel.VH.ix4 M)ᴴ = reindexAlgEquiv ℂ ℂ IwahoriModel.VH.ix4 Mᴴ := by
  simp only [coe_reindexAlgEquiv, conjTranspose_reindex]
theorem psi_adj (φ : F →+* ℂ) (b : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) F) :
    reindexAlgEquiv ℂ ℂ IwahoriModel.VH.ix4 (DiagonalizingMatrix * φ.mapMatrix (splitAdjoint F b) * DiagonalizingMatrixInv) = diagonal (fun a : Fin (2 * Rank.r) => (((splitSignatureSign a : ℤˣ) : ℤ) : ℂ)) *
      (reindexAlgEquiv ℂ ℂ IwahoriModel.VH.ix4 (DiagonalizingMatrix * φ.mapMatrix b * DiagonalizingMatrixInv))ᴴ * diagonal (fun a : Fin (2 * Rank.r) => (((splitSignatureSign a : ℤˣ) : ℤ) : ℂ)) := by
  rw [sigDiag, mapMatrix_splitAdjoint, reindexAlgEquiv_conjTranspose, ← map_mul, ← map_mul]
  congr 1
  rw [conjTranspose_mul, conjTranspose_mul]
  calc _ = DiagonalizingMatrix * UnitaryLift.EvenFormMatrix Rank.r ℂ * (φ.mapMatrix b)ᴴ * (UnitaryLift.EvenFormMatrix Rank.r ℂ * DiagonalizingMatrixInv) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [diagonalizingMatrix_mul_splitHermitian, splitHermitian_mul_diagonalizingMatrixInv]; simp only [Matrix.mul_assoc]
variable (F) in
open Classical in
def splitArchimedeanData₂ : UnitaryBaseChange.Arc (E := F) (SplitInvolutionMatrix F) (2 * Rank.r) where
  I := InfinitePlace F
  φ i := i.embedding
  bij := ⟨fun a b h => by simpa only [InfinitePlace.mk_embedding] using h, fun w => ⟨w, w.mk_embedding⟩⟩
  ψ i := (reindexAlgEquiv ℂ ℂ IwahoriModel.VH.ix4).toRingHom.comp (diagonalizingConjHom i.embedding)
  scal i a := psi_scal i.embedding a
  sg _ := splitSignatureSign
  adj i b := psi_adj i.embedding b
  central := inferInstanceAs (Algebra.IsCentral F (Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) F))
  simple :=
    haveI : Nonempty (UnitaryLift.EvenUnitaryIndex Rank.r) := ⟨Sum.inl ⟨0, Rank.pos⟩⟩
    inferInstanceAs (IsSimpleRing (Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) F))
  dim := by
    change Module.finrank F (Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) F) = (2 * Rank.r) ^ 2
    rw [Module.finrank_matrix, Module.finrank_self]
    simp only [Fintype.card_sum, Fintype.card_fin]; ring
end LandherrSplitUnitary
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix
open scoped TensorProduct
noncomputable section
namespace IwahoriModel.LandherrSplitUnitary
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
theorem splitArchimedeanData_exists_congruence (β : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) F) (i : (splitArchimedeanData₂ F).I) (z : GL (UnitaryLift.EvenUnitaryIndex Rank.r) ℂ)
    (hz : β.map i.embedding = z.valᴴ * SignatureMatrix * z.val) : ∃ y : GL (Fin (2 * Rank.r)) ℂ,
      (splitArchimedeanData₂ F).S i * (splitArchimedeanData₂ F).ψ i (UnitaryLift.EvenFormMatrix Rank.r F * β : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) F) = y.valᴴ * (splitArchimedeanData₂ F).S i * y.val := by
  let Qu : GL (UnitaryLift.EvenUnitaryIndex Rank.r) ℂ := ⟨DiagonalizingMatrixInv, DiagonalizingMatrix, diagonalizingMatrixInv_mul, diagonalizingMatrix_mul_inv⟩
  refine ⟨Units.map (reindexAlgEquiv ℂ ℂ IwahoriModel.VH.ix4).toMonoidHom (z * Qu), ?_⟩
  change diagonal (fun a : Fin (2 * Rank.r) => (((splitSignatureSign a : ℤˣ) : ℤ) : ℂ)) *
      reindexAlgEquiv ℂ ℂ IwahoriModel.VH.ix4 (DiagonalizingMatrix * i.embedding.mapMatrix (UnitaryLift.EvenFormMatrix Rank.r F * β) * DiagonalizingMatrixInv) =
    (reindexAlgEquiv ℂ ℂ IwahoriModel.VH.ix4 (z.val * DiagonalizingMatrixInv))ᴴ * diagonal (fun a : Fin (2 * Rank.r) => (((splitSignatureSign a : ℤˣ) : ℤ) : ℂ)) *
      reindexAlgEquiv ℂ ℂ IwahoriModel.VH.ix4 (z.val * DiagonalizingMatrixInv)
  rw [sigDiag, reindexAlgEquiv_conjTranspose, ← map_mul, ← map_mul, ← map_mul]
  congr 1
  rw [map_mul, RingHom.mapMatrix_apply, splitHermitian_map, RingHom.mapMatrix_apply, hz, conjTranspose_mul]
  calc _ = SignatureMatrix * (DiagonalizingMatrix * UnitaryLift.EvenFormMatrix Rank.r ℂ) * (z.valᴴ * SignatureMatrix * z.val) * DiagonalizingMatrixInv := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [diagonalizingMatrix_mul_splitHermitian, ← Matrix.mul_assoc SignatureMatrix SignatureMatrix, signatureMatrix_mul_self, Matrix.one_mul]; simp only [Matrix.mul_assoc]
variable (F) in
abbrev adelicMatrixTensorEquiv : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ F) ≃ₐ[F] UnitaryBaseChange.FiniteAdelicAlgebra F (SplitInvolutionMatrix F) := matrixEquivTensor (UnitaryLift.EvenUnitaryIndex Rank.r) F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)
theorem tmul_case (a : AutomorphicRepresentationsGL.FiniteAdeles₄ F) (b : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) F) :
    (matrixEquivTensor (UnitaryLift.EvenUnitaryIndex Rank.r) F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)).symm (star a ⊗ₜ[F] splitAdjoint F b) =
      UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ F) * ((matrixEquivTensor (UnitaryLift.EvenUnitaryIndex Rank.r) F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)).symm (a ⊗ₜ[F] b))ᴴ * UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ F) := by
  rw [matrixEquivTensor_apply_symm, matrixEquivTensor_apply_symm, conjTranspose_smul, Matrix.mul_smul,
    Matrix.smul_mul, splitAdjoint, Matrix.map_mul, Matrix.map_mul, splitHermitian_map, conjTranspose_map _ (ArithmeticGroupCohomology.alg_star F)]
theorem adelicMatrixTensorEquiv_symm_star (t : UnitaryBaseChange.FiniteAdelicAlgebra F (SplitInvolutionMatrix F)) :
    (adelicMatrixTensorEquiv F).symm (star t) = UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ F) * ((adelicMatrixTensorEquiv F).symm t)ᴴ * UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ F) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => exact tmul_case a b
  | add x y hx hy => rw [star_add, map_add, map_add, hx, hy, conjTranspose_add, Matrix.mul_add, Matrix.add_mul]
def firstRankIndex : Fin Rank.r := ⟨0, Rank.pos⟩
theorem splitHermitian_apply_inl_inr (A : Type) [CommRing A] : UnitaryLift.EvenFormMatrix Rank.r A (Sum.inl firstRankIndex) (Sum.inr firstRankIndex) = 1 := by simp [UnitaryLift.EvenFormMatrix]
theorem exists_eq_star_mul_self_of_similitude (β : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) F) (hβ : βᴴ = β) (hu : IsUnit β) (x : GL (UnitaryLift.EvenUnitaryIndex Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ F))
    (ν : AutomorphicRepresentationsGL.FiniteAdeles₄ F) (hx : x.valᴴ * β.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) * x.val = ν • UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ F))
    (h : (SplitInvolutionMatrix F)ˣ) (hh : ((h : SplitInvolutionMatrix F) : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) F) = UnitaryLift.EvenFormMatrix Rank.r F * β) :
    ∃ X : UnitaryBaseChange.FiniteAdelicUnits₃ F (SplitInvolutionMatrix F), UnitaryBaseChange.rat h = star X * X := by
  set βA := β.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) with hβA
  have hβA' : βAᴴ = βA := by rw [hβA, ← conjTranspose_map _ (ArithmeticGroupCohomology.alg_star F), hβ]
  have hν : star ν = ν := by
    have e := congrArg conjTranspose hx
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hβA', ← Matrix.mul_assoc, hx,
      conjTranspose_smul, splitHermitian_conjTranspose] at e
    have e' := congrFun (congrFun e (Sum.inl firstRankIndex)) (Sum.inr firstRankIndex)
    simp only [Matrix.smul_apply, splitHermitian_apply_inl_inr, smul_eq_mul, mul_one] at e'
    exact e'.symm
  have hU : IsUnit (ν • UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) := by
    rw [← hx]
    exact ((x.isUnit.star).mul (hu.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)).mapMatrix)).mul x.isUnit
  obtain ⟨u, hu'⟩ := hU
  have hν1 : IsUnit ν := by
    have e : ν • (UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ F) * u⁻¹.val) = 1 := by rw [← Matrix.smul_mul, ← hu', u.mul_inv]
    have e' := congrFun (congrFun e (Sum.inl firstRankIndex)) (Sum.inl firstRankIndex)
    rw [Matrix.smul_apply, one_apply_eq, smul_eq_mul] at e'
    exact isUnit_iff_exists_inv.2 ⟨_, e'⟩
  set c : AutomorphicRepresentationsGL.FiniteAdeles₄ F := ↑(hν1.unit⁻¹)
  have h1 : ν * c = 1 := hν1.mul_val_inv
  have h2 : c * ν = 1 := hν1.val_inv_mul
  have h3 : ν * star c = 1 := by rw [← hν, ← star_mul, h2, star_one]
  let Du : GL (UnitaryLift.EvenUnitaryIndex Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ F) := ⟨fromBlocks 1 0 0 (diagonal fun _ => c), fromBlocks 1 0 0 (diagonal fun _ => ν),
    by simp [fromBlocks_multiply, h2], by simp [fromBlocks_multiply, h1]⟩
  have hD : Du.valᴴ * (ν • UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) * Du.val = UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ F) := by
    simp [Du, UnitaryLift.EvenFormMatrix, fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_smul]
    refine ⟨?_, ?_⟩ <;> ext i j <;> simp [diagonal_apply, one_apply, h1, h3]
  set W := x * Du
  have hW : W.valᴴ * βA * W.val = UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ F) := by
    rw [Units.val_mul, conjTranspose_mul, ← hD, ← hx]; simp only [Matrix.mul_assoc]
  have hY : βA = (W⁻¹).valᴴ * UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ F) * (W⁻¹).val := by
    calc βA = (W.val * (W⁻¹).val)ᴴ * βA * (W.val * (W⁻¹).val) := by
          rw [W.mul_inv, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
      _ = (W⁻¹).valᴴ * (W.valᴴ * βA * W.val) * (W⁻¹).val := by rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hW]
  refine ⟨Units.map (adelicMatrixTensorEquiv F).toRingEquiv.toMonoidHom W⁻¹, Units.ext ((adelicMatrixTensorEquiv F).symm.injective ?_)⟩
  change (matrixEquivTensor (UnitaryLift.EvenUnitaryIndex Rank.r) F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)).symm ((1 : AutomorphicRepresentationsGL.FiniteAdeles₄ F) ⊗ₜ[F] ((h : SplitInvolutionMatrix F) : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) F)) =
    (adelicMatrixTensorEquiv F).symm (star (adelicMatrixTensorEquiv F (W⁻¹).val) * adelicMatrixTensorEquiv F (W⁻¹).val)
  rw [map_mul, adelicMatrixTensorEquiv_symm_star, AlgEquiv.symm_apply_apply, hh, matrixEquivTensor_apply_symm, one_smul, Matrix.map_mul,
    splitHermitian_map, ← hβA, hY]
  simp only [Matrix.mul_assoc]
def hermitianTwistUnit (β : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) F) (hu : IsUnit β) : (SplitInvolutionMatrix F)ˣ where
  val := (UnitaryLift.EvenFormMatrix Rank.r F * β : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) F)
  inv := (hu.unit⁻¹.val * UnitaryLift.EvenFormMatrix Rank.r F : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) F)
  val_inv := show UnitaryLift.EvenFormMatrix Rank.r F * β * (hu.unit⁻¹.val * UnitaryLift.EvenFormMatrix Rank.r F) = 1 by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc β, hu.mul_val_inv, Matrix.one_mul, splitHermitian_mul_self]
  inv_val := show hu.unit⁻¹.val * UnitaryLift.EvenFormMatrix Rank.r F * (UnitaryLift.EvenFormMatrix Rank.r F * β) = 1 by
    rw [Matrix.mul_assoc, splitHermitian_mul_splitHermitian_mul, hu.val_inv_mul]
end IwahoriModel.LandherrSplitUnitary
open _root_.IwahoriModel.LandherrSplitUnitary in
theorem IwahoriModel.landherr_splitUnitary_of_unramified (F : Type) [Field F] [NumberField F] [IsCMField F] (hU : UnitaryLift.Unr F)
    (β : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) F) (hβ : βᴴ = β)
    (harc : ∀ φ : F →+* ℂ, ∃ P N : Submodule ℂ (UnitaryLift.EvenUnitaryIndex Rank.r → ℂ), Module.finrank ℂ P = Rank.r ∧ Module.finrank ℂ N = Rank.r ∧
      (∀ v ∈ P, v ≠ 0 → 0 < (star v ⬝ᵥ (β.map φ *ᵥ v)).re) ∧ (∀ v ∈ N, v ≠ 0 → (star v ⬝ᵥ (β.map φ *ᵥ v)).re < 0))
    (hloc : ∃ (x : GL (UnitaryLift.EvenUnitaryIndex Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) (ν : AutomorphicRepresentationsGL.FiniteAdeles₄ F),
      x.valᴴ * β.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) * x.val = ν • UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) :
    ∃ γ : GL (UnitaryLift.EvenUnitaryIndex Rank.r) F, γ.valᴴ * β * γ.val = UnitaryLift.EvenFormMatrix Rank.r F := by
  have hz : ∀ φ : F →+* ℂ, ∃ z : GL (UnitaryLift.EvenUnitaryIndex Rank.r) ℂ, β.map φ = z.valᴴ * SignatureMatrix * z.val := fun φ => by
    obtain ⟨P, N, hp, hn, hP, hN⟩ := harc φ
    exact sylvester_exists_eq_conjTranspose_mul_of_signature (by rw [IsHermitian, ← conjTranspose_map _ (emb_star φ), hβ]) P N hp hn hP hN
  have hu : IsUnit β := by
    obtain ⟨z, hz0⟩ := hz (Classical.arbitrary (InfinitePlace F)).embedding
    have h1 : IsUnit (β.map (Classical.arbitrary (InfinitePlace F)).embedding) := by
      rw [hz0]; exact ((z.isUnit.star).mul (isUnit_iff_exists_inv.2 ⟨SignatureMatrix, signatureMatrix_mul_self⟩)).mul z.isUnit
    rw [isUnit_iff_isUnit_det] at h1 ⊢
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det] at h1
    exact isUnit_iff_ne_zero.2 fun h0 => by rw [h0, map_zero] at h1; exact not_isUnit_zero h1
  obtain ⟨x, ν, hx⟩ := hloc
  set h := hermitianTwistUnit β hu
  have hs : star h = h := Units.ext (by
    change splitAdjoint F (UnitaryLift.EvenFormMatrix Rank.r F * β) = UnitaryLift.EvenFormMatrix Rank.r F * β
    rw [splitAdjoint, conjTranspose_mul, hβ, splitHermitian_conjTranspose]; simp only [Matrix.mul_assoc, splitHermitian_mul_self, Matrix.mul_one])
  obtain ⟨b, hb⟩ := UnitaryBaseChange.landM F (SplitInvolutionMatrix F) (2 * Rank.r) (splitArchimedeanData₂ F) (by have := Rank.pos; omega) hU ⟨reindexAlgEquiv F F IwahoriModel.VH.ix4⟩ h hs
    (exists_eq_star_mul_self_of_similitude β hβ hu x ν hx h rfl) fun i => by
      obtain ⟨z, hz0⟩ := hz i.embedding
      exact splitArchimedeanData_exists_congruence β i z hz0
  let g : GL (UnitaryLift.EvenUnitaryIndex Rank.r) F := b
  have e1 : UnitaryLift.EvenFormMatrix Rank.r F * β = splitAdjoint F g.val * g.val := congrArg Units.val hb
  have e2 : β = g.valᴴ * UnitaryLift.EvenFormMatrix Rank.r F * g.val := by
    have e3 := congrArg (UnitaryLift.EvenFormMatrix Rank.r F * ·) e1
    simp only [splitAdjoint, Matrix.mul_assoc, splitHermitian_mul_splitHermitian_mul] at e3
    rw [e3, Matrix.mul_assoc]
  refine ⟨g⁻¹, ?_⟩
  rw [e2]
  calc _ = (g.val * (g⁻¹).val)ᴴ * UnitaryLift.EvenFormMatrix Rank.r F * (g.val * (g⁻¹).val) := by
        rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [g.mul_inv, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
theorem IwahoriModel.landherrSplitUnitary₂ : IwahoriModel.LandherrSplitUnitary := fun F _ _ _ β hU hβ harc hloc => IwahoriModel.landherr_splitUnitary_of_unramified F hU β hβ harc hloc
end
end
