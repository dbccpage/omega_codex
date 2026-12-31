import Gln.Reciprocity.RegularWeight.AutomorphicForms.QuasiSplitUnitary.HermitianSplitting
import Gln.Functoriality.SmallRank.AutomorphicForms.CohomologyU22.BlockTriangularMatrices
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryLatticeDatum.ProductAtInfinity
import Gln.Functoriality.SmallRank.RealGroups.SymmetricSpaces.Products
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryLatticeDatum.SmoothExtensions
import Gln.Functoriality.SmallRank.Adeles.UnitaryGroups.Main
import Gln.Functoriality.SmallRank.TraceFormula.DivisionAlgebraLattices.CocompactLatticeData
import Gln.Reciprocity.RegularWeight.AutomorphicForms.QuasiSplitUnitary.LatticeDatum
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.LocalMatching
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.AdeleRing
section
open IwahoriModel (Rank)
open scoped NumberField Matrix Topology Classical Matrix.Norms.Operator ComplexOrder
open NumberField Matrix
open UnitaryBaseChange UnitaryBaseChange.IndefiniteUnitarySymmetricSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology.IntegralHermitianFactorization
variable [Rank]
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
instance loCP : LinearOrder (AutomorphicRepresentationsGL.CP E) := LinearOrder.lift' (Fintype.equivFin (AutomorphicRepresentationsGL.CP E)) (Fintype.equivFin _).injective
instance (priority := high) dCP : DecidableEq (AutomorphicRepresentationsGL.CP E) := LinearOrder.toDecidableEq
variable (E) in
abbrev iH : Type := Σₗ _ : AutomorphicRepresentationsGL.CP E, NoncompactBasisIndex sgF
variable (E) in
abbrev kH : Type := Σ _ : AutomorphicRepresentationsGL.CP E, IK sgF
variable (E) in
def SPi := Sym.pi (I := AutomorphicRepresentationsGL.CP E) (G := fun _ => UnitaryWhittaker.UC (Sg sgF)) (A := fun _ => IndefiniteUnitarySymmetricSpace.ComplexFinMatrix (2 * Rank.r)) (ι := fun _ => NoncompactBasisIndex sgF)
  (κ := fun _ => IK sgF) (fun _ => unitarySymmetricSpace sgF) 1 (Or.inl rfl) fun _ => rfl
theorem mem_unitaryProduct_lieAlgebra_iff (Z : AutomorphicRepresentationsGL.CP E → IndefiniteUnitarySymmetricSpace.ComplexFinMatrix (2 * Rank.r)) : Z ∈ (SPi E).g ↔ ∀ i, Z i * Sg sgF + Sg sgF * (Z i)ᴴ = 0 := by
  show Z ∈ Submodule.pi Set.univ (fun _ => gU sgF) ↔ _
  rw [Submodule.mem_pi]
  exact ⟨fun h i => h i (Set.mem_univ _), fun h i _ => h i⟩
theorem sum_single {J : Type} [Fintype J] (c : AutomorphicRepresentationsGL.CP E → J → ℝ) (B : J → IndefiniteUnitarySymmetricSpace.ComplexFinMatrix (2 * Rank.r)) (i : AutomorphicRepresentationsGL.CP E) :
    (∑ i', ∑ j, c i' j • (Pi.single i' (B j) : AutomorphicRepresentationsGL.CP E → IndefiniteUnitarySymmetricSpace.ComplexFinMatrix (2 * Rank.r))) i = ∑ j, c i j • B j := by
  rw [Finset.sum_apply, Finset.sum_eq_single i]
  · rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ => by simp
  · intro i' _ h
    rw [Finset.sum_apply]
    exact Finset.sum_eq_zero fun j _ => by simp [Pi.single_eq_of_ne h.symm]
  · simp
theorem vecY_apply (y : iH E → ℝ) (i : AutomorphicRepresentationsGL.CP E) : LocallySymmetricDeRham.noncompactCombination (SPi E) y i = ∑ j, y (toLex ⟨i, j⟩) • Y sgF j := by
  have e : LocallySymmetricDeRham.noncompactCombination (SPi E) y = ∑ i', ∑ j, y (toLex ⟨i', j⟩) • (Pi.single i' (Y sgF j) : AutomorphicRepresentationsGL.CP E → IndefiniteUnitarySymmetricSpace.ComplexFinMatrix (2 * Rank.r)) := by
    have e1 : ∑ p : iH E, y p • ((SPi E).Y p).1 = ∑ q : (Σ _ : AutomorphicRepresentationsGL.CP E, NoncompactBasisIndex sgF), y (toLex q) • ((SPi E).Y (toLex q)).1 :=
      (Fintype.sum_equiv toLex _ _ fun _ => rfl).symm
    show ∑ p : iH E, y p • ((SPi E).Y p).1 = _
    rw [e1, Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => rfl
  rw [e, sum_single]
theorem vecX_apply (x : kH E → ℝ) (i : AutomorphicRepresentationsGL.CP E) :
    (∑ a, x a • ((SPi E).X a).1) i = ∑ j, x ⟨i, j⟩ • X sgF j := by
  have e : ∑ a, x a • ((SPi E).X a).1 = ∑ i', ∑ j, x ⟨i', j⟩ • (Pi.single i' (X sgF j) : AutomorphicRepresentationsGL.CP E → IndefiniteUnitarySymmetricSpace.ComplexFinMatrix (2 * Rank.r)) := by
    rw [Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => rfl
  rw [e, sum_single]
theorem Y_H (j : NoncompactBasisIndex sgF) : (Y sgF j)ᴴ = Y sgF j := (noncompactBasis_mem sgF j).1
theorem X_H (j : IK sgF) : (X sgF j)ᴴ = -X sgF j := (compactBasis_inCompactSubalgebra sgF j).1
theorem mem_range_vecY_iff_hermitian (Z : AutomorphicRepresentationsGL.CP E → IndefiniteUnitarySymmetricSpace.ComplexFinMatrix (2 * Rank.r)) : Z ∈ Set.range (LocallySymmetricDeRham.noncompactCombination (SPi E)) ↔ Z ∈ (SPi E).g ∧ ∀ i, (Z i)ᴴ = Z i := by
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ ((SPi E).Y p).2, fun i => ?_⟩
    rw [vecY_apply, conjTranspose_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [conjTranspose_smul, Y_H]; simp
  · rintro ⟨hZ, hh⟩
    refine ⟨fun p => cp sgF (ofLex p).2 (Z (ofLex p).1), funext fun i => ?_⟩
    rw [vecY_apply]
    have h1 := (mem_unitaryProduct_lieAlgebra_iff Z).1 hZ i
    rw [hh i] at h1
    exact (eq_sum_noncompactBasis sgF ⟨hh i, eq_neg_of_add_eq_zero_left h1⟩).symm
theorem inK_iff_skewHermitian (Z : AutomorphicRepresentationsGL.CP E → IndefiniteUnitarySymmetricSpace.ComplexFinMatrix (2 * Rank.r)) : LocallySymmetricDeRham.InCompactLieAlgebra₂ (SPi E) Z ↔ Z ∈ (SPi E).g ∧ ∀ i, (Z i)ᴴ = -Z i := by
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ ((SPi E).X p).2, fun i => ?_⟩
    rw [vecX_apply, conjTranspose_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [conjTranspose_smul, X_H]; simp
  · rintro ⟨hZ, hh⟩
    refine ⟨fun a => ck sgF a.2 (Z a.1), funext fun i => ?_⟩
    rw [vecX_apply]
    have h1 := (mem_unitaryProduct_lieAlgebra_iff Z).1 hZ i
    rw [hh i, Matrix.mul_neg, ← sub_eq_add_neg] at h1
    exact eq_sum_compactBasis sgF ⟨hh i, sub_eq_zero.1 h1⟩
theorem inner_basis_sum_smul (c : NoncompactBasisIndex sgF → ℝ) (k : NoncompactBasisIndex sgF) : ip (Y sgF k) (∑ j, c j • Y sgF j) = c k := by
  rw [traceForm_sum_right]
  simp only [traceForm_smul_right₂]
  have e : ∀ j, ip (Y sgF k) (Y sgF j) = if k = j then 1 else 0 := fun j => by
    rw [← cp_eq_ip_Y sgF (noncompactBasis_mem sgF k), noncompactCoordinate_basis]
  simp [e]
theorem tr_Y (c : NoncompactBasisIndex sgF → ℝ) : (((∑ j, c j • Y sgF j)ᴴ) * ∑ j, c j • Y sgF j).trace.re = 2 * ∑ j, c j * c j := by
  have hH : (∑ j, c j • Y sgF j)ᴴ = ∑ j, c j • Y sgF j := by
    rw [conjTranspose_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [conjTranspose_smul, Y_H]; simp
  have h : ip (∑ j, c j • Y sgF j) (∑ j, c j • Y sgF j) = ∑ j, c j * c j := by
    have e : ∀ Z : IndefiniteUnitarySymmetricSpace.ComplexFinMatrix (2 * Rank.r), ip Z (∑ j, c j • Y sgF j) = ∑ j, c j * ip Z (Y sgF j) := fun Z => by
      rw [traceForm_sum_right]; simp only [traceForm_smul_right₂]
    rw [e]
    exact Finset.sum_congr rfl fun j _ => by rw [traceForm_comm₃, inner_basis_sum_smul]
  rw [hH]
  simp only [ip] at h
  linarith
theorem dotProduct_self_eq_half_sum_trace (y : iH E → ℝ) : y ⬝ᵥ y = (1 / 2) * ∑ i, ((LocallySymmetricDeRham.noncompactCombination (SPi E) y i)ᴴ * LocallySymmetricDeRham.noncompactCombination (SPi E) y i).trace.re := by
  simp only [vecY_apply, tr_Y]
  rw [← Finset.mul_sum, ← mul_assoc]
  norm_num
  have e1 : ∑ p : iH E, y p * y p = ∑ q : (Σ _ : AutomorphicRepresentationsGL.CP E, NoncompactBasisIndex sgF), y (toLex q) * y (toLex q) :=
    (Fintype.sum_equiv toLex _ _ fun _ => rfl).symm
  show ∑ p : iH E, y p * y p = _
  rw [e1, Fintype.sum_sigma]
theorem elementOfCoordinates_smul (t : ℝ) (y : NoncompactBasisIndex sgF → ℝ) : BlockCoordinateMatrix sgF (t • y) = t • BlockCoordinateMatrix sgF y := by
  simp only [BlockCoordinateMatrix, Finset.smul_sum, smul_smul, Pi.smul_apply, smul_eq_mul]
theorem smul_mem_of_mem_Icc {y : NoncompactBasisIndex sgF → ℝ} (hy : y ∈ BoundedSymmetricDomain sgF) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : t • y ∈ BoundedSymmetricDomain sgF := by
  have hy' : (1 - (BlockCoordinateMatrix sgF y)ᴴ * BlockCoordinateMatrix sgF y).PosDef := hy
  show (1 - (BlockCoordinateMatrix sgF (t • y))ᴴ * BlockCoordinateMatrix sgF (t • y)).PosDef
  rw [elementOfCoordinates_smul, conjTranspose_smul]
  simp only [star_trivial, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have e : (1 : IndefiniteUnitarySymmetricSpace.ComplexFinMatrix (2 * Rank.r)) - (t * t) • ((BlockCoordinateMatrix sgF y)ᴴ * BlockCoordinateMatrix sgF y) =
      (t * t) • (1 - (BlockCoordinateMatrix sgF y)ᴴ * BlockCoordinateMatrix sgF y) + (1 - t * t) • (1 : IndefiniteUnitarySymmetricSpace.ComplexFinMatrix (2 * Rank.r)) := by
    rw [smul_sub, sub_smul, one_smul]; abel
  rw [e]
  rcases eq_or_lt_of_le ht.1 with h0 | h0
  · subst h0; simpa using Matrix.PosDef.one
  · have h1 : 0 ≤ 1 - t * t := by nlinarith [ht.2]
    exact (hy'.smul (by positivity)).add_posSemidef (Matrix.PosSemidef.one.smul h1)
theorem unitaryProduct_starShaped : LocallySymmetricDeRham.IsStarShapedChart (SPi E) := fun y hy t ht => by
  have hy' : ∀ i : AutomorphicRepresentationsGL.CP E, (fun j : NoncompactBasisIndex sgF => y (toLex ⟨i, j⟩)) ∈ BoundedSymmetricDomain sgF := hy
  show ∀ i : AutomorphicRepresentationsGL.CP E, (fun j : NoncompactBasisIndex sgF => (t • y) (toLex ⟨i, j⟩)) ∈ BoundedSymmetricDomain sgF
  exact fun i => smul_mem_of_mem_Icc (hy' i) ht
theorem card_neg : (Finset.univ.filter fun k => sgF k = -1).card = Rank.r := by
  have e : (Finset.univ.filter fun k => sgF k = -1) = Finset.univ \ (Finset.univ.filter fun k => sgF k = 1) := by
    ext k
    rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter]
    rcases Int.units_eq_one_or (sgF k) with h | h <;> rw [h] <;> simp <;> decide
  rw [e, Finset.card_sdiff_of_subset (Finset.filter_subset _ _), card_filter_sign_eq_one, Finset.card_univ, Fintype.card_fin]
  have := Rank.pos
  omega
theorem card_hermitianIndex : Fintype.card (NoncompactBasisIndex sgF) = 2 * Rank.r ^ 2 := by
  have h := sum_flaggedIndexPair (R := fun a b => sgF a = 1 ∧ sgF b = -1) (M := ℕ) fun _ _ _ => 1
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at h
  rw [h]
  have e : ∀ a b, (∑ m : Bool, if (sgF a = 1 ∧ sgF b = -1) then 1 else 0) =
      2 * ((if sgF a = 1 then 1 else 0) * (if sgF b = -1 then 1 else 0)) := fun a b => by
    by_cases h1 : sgF a = 1 <;> by_cases h2 : sgF b = -1 <;> simp [h1, h2]
  simp only [e, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.card_filter, card_filter_sign_eq_one, card_neg]
  ring
theorem card_iH : Fintype.card (iH E) = 2 * Rank.r ^ 2 * Fintype.card (AutomorphicRepresentationsGL.CP E) := by
  rw [show Fintype.card (iH E) = Fintype.card (Σ _ : AutomorphicRepresentationsGL.CP E, NoncompactBasisIndex sgF) from Fintype.card_congr toLex.symm,
    Fintype.card_sigma]
  simp [card_hermitianIndex, mul_comm]
end AutomorphicCohomology.IntegralHermitianFactorization
end
end
section
open IwahoriModel (Rank)
open scoped NumberField TensorProduct Matrix Topology Classical ENNReal NNReal
open NumberField Matrix MeasureTheory
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (EvenUnitaryIndex EvenFormMatrix)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct eC)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology.IntegralHermitianFactorization
variable [Rank]
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
abbrev sn : AdeleRingProduct E →+* AutomorphicRepresentationsGL.FiniteAdeles₄ E := RingHom.snd (ArchimedeanCompletionProduct E) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)
theorem adelicMatrix_ext₂ {X Y : Matrix (EvenUnitaryIndex Rank.r) (EvenUnitaryIndex Rank.r) (AdeleRingProduct E)} (h1 : ∀ w, X.map (eC w) = Y.map (eC w))
    (h2 : X.map sn = Y.map sn) : X = Y :=
  Matrix.ext fun a b => LocalHarmonicAnalysis.FlathNumberField.adeleRingProduct_ext (fun w => isEmptyElim w) (fun w => by simpa using congrArg (· a b) (h1 w))
    (by simpa using congrArg (· a b) h2)
def adelicMatrixOfComponents (x : AutomorphicRepresentationsGL.CP E → Matrix (EvenUnitaryIndex Rank.r) (EvenUnitaryIndex Rank.r) ℂ) (y : Matrix (EvenUnitaryIndex Rank.r) (EvenUnitaryIndex Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) : Matrix (EvenUnitaryIndex Rank.r) (EvenUnitaryIndex Rank.r) (AdeleRingProduct E) :=
  of fun a b => ((fun _ => (1 : Matrix (EvenUnitaryIndex Rank.r) (EvenUnitaryIndex Rank.r) ℝ) a b, fun w => x w a b), y a b)
theorem adelicMatrixOfComponents_map_complex (x : AutomorphicRepresentationsGL.CP E → Matrix (EvenUnitaryIndex Rank.r) (EvenUnitaryIndex Rank.r) ℂ) (y : Matrix (EvenUnitaryIndex Rank.r) (EvenUnitaryIndex Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) (w) :
    (adelicMatrixOfComponents x y).map (eC w) = x w := by ext a b; simp [adelicMatrixOfComponents, eC]
theorem adelicMatrixOfComponents_map_finite (x : AutomorphicRepresentationsGL.CP E → Matrix (EvenUnitaryIndex Rank.r) (EvenUnitaryIndex Rank.r) ℂ) (y : Matrix (EvenUnitaryIndex Rank.r) (EvenUnitaryIndex Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) :
    (adelicMatrixOfComponents x y).map sn = y := by ext a b; simp [adelicMatrixOfComponents]
theorem finitePart_star (x : AdeleRingProduct E) : sn (star x) = star (sn x) := rfl
theorem mix_mem (p : (AutomorphicRepresentationsGL.CP E → UnitaryWhittaker.UC (EvenFormMatrix Rank.r ℂ)) × UnitaryLift.EvenUnitaryGroup Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) :
    adelicMatrixOfComponents (fun w => (p.1 w).1.val) p.2.1.val * EvenFormMatrix Rank.r (AdeleRingProduct E) * (adelicMatrixOfComponents (fun w => (p.1 w).1.val) p.2.1.val)ᴴ = EvenFormMatrix Rank.r (AdeleRingProduct E) := by
  refine adelicMatrix_ext₂ (fun w => ?_) ?_
  · rw [Matrix.map_mul, Matrix.map_mul, conjTranspose_map _ (UnitaryLift.eC_map_star w), adelicMatrixOfComponents_map_complex, UnitaryLift.evenFormMatrix_map]; exact (p.1 w).2
  · rw [Matrix.map_mul, Matrix.map_mul, conjTranspose_map _ finitePart_star, adelicMatrixOfComponents_map_finite, UnitaryLift.evenFormMatrix_map]; exact p.2.2
def unitaryOfComponents : (AutomorphicRepresentationsGL.CP E → UnitaryWhittaker.UC (EvenFormMatrix Rank.r ℂ)) × UnitaryLift.EvenUnitaryGroup Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ E) →* UnitaryLift.EvenUnitaryGroup Rank.r (AdeleRingProduct E) :=
  MonoidHom.mk' (fun p => UnitaryLift.mkU UnitaryLift.evenFormMatrix_mul_self (adelicMatrixOfComponents (fun w => (p.1 w).1.val) p.2.1.val) (mix_mem p)) fun a b =>
    Subtype.ext (Units.ext (adelicMatrix_ext₂ (fun w => by
      show (adelicMatrixOfComponents _ _).map (eC w) = (adelicMatrixOfComponents _ _ * adelicMatrixOfComponents _ _).map (eC w)
      rw [Matrix.map_mul, adelicMatrixOfComponents_map_complex, adelicMatrixOfComponents_map_complex, adelicMatrixOfComponents_map_complex]; rfl) (by
      show (adelicMatrixOfComponents _ _).map sn = (adelicMatrixOfComponents _ _ * adelicMatrixOfComponents _ _).map sn
      rw [Matrix.map_mul, adelicMatrixOfComponents_map_finite, adelicMatrixOfComponents_map_finite, adelicMatrixOfComponents_map_finite]; rfl)))
def pCh (w : AutomorphicRepresentationsGL.CP E) : UnitaryLift.EvenUnitaryGroup Rank.r (AdeleRingProduct E) →* UnitaryWhittaker.UC (EvenFormMatrix Rank.r ℂ) := UnitaryLift.mapH (eC w) (UnitaryLift.eC_map_star w)
def pFh : UnitaryLift.EvenUnitaryGroup Rank.r (AdeleRingProduct E) →* UnitaryLift.EvenUnitaryGroup Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ E) := UnitaryLift.mapH sn finitePart_star
theorem mat_pCh (w : AutomorphicRepresentationsGL.CP E) (g : UnitaryLift.EvenUnitaryGroup Rank.r (AdeleRingProduct E)) : (pCh w g).1.val = (UnitaryLift.mat g).map (eC w) := rfl
theorem mat_pFh (g : UnitaryLift.EvenUnitaryGroup Rank.r (AdeleRingProduct E)) : (pFh g).1.val = (UnitaryLift.mat g).map sn := rfl
theorem pCh_cont (w : AutomorphicRepresentationsGL.CP E) : Continuous (pCh (E := E) w) :=
  UnitaryLift.continuous_unitaryGroupMap (UnitaryLift.eC_map_star w) (UnitaryLift.evenFormMatrix_map _) (LocalHarmonicAnalysis.FlathNumberField.continuous_complexComponent w)
theorem pFh_cont : Continuous (pFh (E := E)) := UnitaryLift.continuous_unitaryGroupMap finitePart_star (UnitaryLift.evenFormMatrix_map _) continuous_snd
theorem continuous_unitaryOfComponents : Continuous (unitaryOfComponents (E := E)) := by
  refine UnitaryWhittaker.continuous_unitaryGroup_of_continuous_mat UnitaryWhittaker.SH_mul_self ?_
  show Continuous fun p : (AutomorphicRepresentationsGL.CP E → UnitaryWhittaker.UC (EvenFormMatrix Rank.r ℂ)) × UnitaryLift.EvenUnitaryGroup Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ E) => adelicMatrixOfComponents (fun w => (p.1 w).1.val) p.2.1.val
  refine continuous_pi fun a => continuous_pi fun b => ?_
  show Continuous fun p : (AutomorphicRepresentationsGL.CP E → UnitaryWhittaker.UC (EvenFormMatrix Rank.r ℂ)) × UnitaryLift.EvenUnitaryGroup Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ E) =>
    (((fun _ => (1 : Matrix (EvenUnitaryIndex Rank.r) (EvenUnitaryIndex Rank.r) ℝ) a b, fun w => (p.1 w).1.val a b), p.2.1.val a b) : AdeleRingProduct E)
  exact (continuous_const.prodMk (continuous_pi fun w =>
    ((Units.continuous_val.comp (continuous_subtype_val.comp ((continuous_apply w).comp continuous_fst))).matrix_elem a b))).prodMk
      ((Units.continuous_val.comp (continuous_subtype_val.comp continuous_snd)).matrix_elem a b)
def eHs : UnitaryLift.EvenUnitaryGroup Rank.r (AdeleRingProduct E) ≃ₜ* (AutomorphicRepresentationsGL.CP E → UnitaryWhittaker.UC (EvenFormMatrix Rank.r ℂ)) × UnitaryLift.EvenUnitaryGroup Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ E) where
  toFun h := (fun w => pCh w h, pFh h)
  invFun := unitaryOfComponents
  left_inv h := Subtype.ext (Units.ext (adelicMatrix_ext₂ (fun w => adelicMatrixOfComponents_map_complex _ _ w) (adelicMatrixOfComponents_map_finite _ _)))
  right_inv p := Prod.ext (funext fun w => Subtype.ext (Units.ext (adelicMatrixOfComponents_map_complex _ _ w)))
    (Subtype.ext (Units.ext (adelicMatrixOfComponents_map_finite _ _)))
  map_mul' a b := Prod.ext (funext fun w => map_mul (pCh w) a b) (map_mul pFh a b)
  continuous_toFun := (continuous_pi fun w => pCh_cont w).prodMk pFh_cont
  continuous_invFun := continuous_unitaryOfComponents
def rx4 : GL (EvenUnitaryIndex Rank.r) ℂ ≃ₜ* GL (Fin (2 * Rank.r)) ℂ where
  toEquiv := (Units.mapEquiv (R4 ℂ).toMulEquiv).toEquiv
  map_mul' := map_mul (Units.mapEquiv (R4 ℂ).toMulEquiv)
  continuous_toFun := Continuous.units_map (R4 ℂ).toRingEquiv.toRingHom.toMonoidHom (by
    show Continuous fun x : Matrix (EvenUnitaryIndex Rank.r) (EvenUnitaryIndex Rank.r) ℂ => x.submatrix IwahoriModel.VH.ix4.symm IwahoriModel.VH.ix4.symm
    exact continuous_id.matrix_submatrix _ _)
  continuous_invFun := Continuous.units_map (R4 ℂ).symm.toRingEquiv.toRingHom.toMonoidHom (by
    show Continuous fun x : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) ℂ => x.submatrix IwahoriModel.VH.ix4 IwahoriModel.VH.ix4
    exact continuous_id.matrix_submatrix _ _)
theorem cm_iff {S : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) ℂ} (hS : S = cF * R4 ℂ (EvenFormMatrix Rank.r ℂ) * cF) (g : GL (EvenUnitaryIndex Rank.r) ℂ) :
    g ∈ UnitaryWhittaker.UC (EvenFormMatrix Rank.r ℂ) ↔ (rx4.trans (LatticeDatumSpectrum.adT cFU)) g ∈ UnitaryWhittaker.UC S := by
  have hv : ((rx4.trans (LatticeDatumSpectrum.adT cFU)) g).val = cF * R4 ℂ g.val * cF := rfl
  have key : (cF * R4 ℂ g.val * cF) * S * (cF * R4 ℂ g.val * cF)ᴴ = cF * R4 ℂ (g.val * EvenFormMatrix Rank.r ℂ * g.valᴴ) * cF := by
    rw [hS, conjTranspose_mul, conjTranspose_mul, conjTranspose_finDiagonalizer, conjTranspose_reindexFin, map_mul, map_mul]
    simp only [Matrix.mul_assoc, cc]
  show g.val * EvenFormMatrix Rank.r ℂ * g.valᴴ = EvenFormMatrix Rank.r ℂ ↔ ((rx4.trans (LatticeDatumSpectrum.adT cFU)) g).val * S * ((rx4.trans (LatticeDatumSpectrum.adT cFU)) g).valᴴ = S
  rw [hv, key]
  constructor
  · intro h; rw [h, hS]
  · intro h
    rw [hS] at h
    have h3 := congrArg (fun X => cF * X * cF) h
    simp only [Matrix.mul_assoc, cc, finDiagonalizer_mul_self, Matrix.mul_one] at h3
    exact (R4 ℂ).injective (by rw [Matrix.mul_assoc]; exact h3)
def cMh (i : (splitArchimedeanData E).I) : UnitaryWhittaker.UC (EvenFormMatrix Rank.r ℂ) ≃ₜ* UnitaryWhittaker.UC ((splitArchimedeanData E).S i) := LatticeDatumSpectrum.res (rx4.trans (LatticeDatumSpectrum.adT cFU)) (cm_iff (splitArchimedeanData_form i))
theorem cMh_val (i : (splitArchimedeanData E).I) (x : UnitaryWhittaker.UC (EvenFormMatrix Rank.r ℂ)) : (cMh i x).1.val = cF * R4 ℂ x.1.val * cF := rfl
def qIh : (AutomorphicRepresentationsGL.CP E → UnitaryWhittaker.UC (EvenFormMatrix Rank.r ℂ)) ≃ₜ* (splitArchimedeanData E).ArchimedeanUnitaryProduct where
  toFun x i := cMh i (x i)
  invFun y w := (cMh w).symm (y w)
  left_inv x := funext fun w => by simp
  right_inv y := funext fun i => by simp
  map_mul' x y := funext fun i => map_mul (cMh i) _ _
  continuous_toFun := continuous_pi fun i => (cMh i).continuous.comp (continuous_apply _)
  continuous_invFun := continuous_pi fun w => (cMh w).symm.continuous.comp (continuous_apply _)
def eUh : UnitaryLift.EvenUnitaryGroup Rank.r (AdeleRingProduct E) ≃ₜ* (splitArchimedeanData E).ArchimedeanUnitaryProduct × FiniteAdelicUnitaryGroup₃ E (MatrixWithHermitianInvolution E) := eHs.trans (AdelicUnitarySplitting.pc qIh eGF.symm)
theorem eUh_fst (x : UnitaryLift.EvenUnitaryGroup Rank.r (AdeleRingProduct E)) (i : (splitArchimedeanData E).I) : (eUh x).1 i = cMh i (pCh i x) := rfl
theorem eUh_snd (x : UnitaryLift.EvenUnitaryGroup Rank.r (AdeleRingProduct E)) : (eUh x).2 = eGF.symm (pFh x) := rfl
instance instAdelicGroupStructure : LG (UnitaryLift.EvenUnitaryGroup Rank.r (AdeleRingProduct E)) := {}
end AutomorphicCohomology.IntegralHermitianFactorization
end
end
section
open IwahoriModel (Rank)
open scoped NumberField TensorProduct Matrix Topology Classical ENNReal NNReal
open NumberField Matrix MeasureTheory
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (EvenUnitaryIndex EvenFormMatrix)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct eC φK)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology.IntegralHermitianFactorization
variable [Rank]
open UnitaryWhittaker UnitaryBaseChange.LatticeDatumSpectrum
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
section lat
variable (hM : StMeas (unitaryDatumH E Rank.r)) (hDc : StDec (unitaryDatumH E Rank.r))
variable (E) in
abbrev μH : Measure (UnitaryLift.EvenUnitaryGroup Rank.r (AdeleRingProduct E)) := Measure.haar
include hM in
theorem fdEx : ∃ D, SymplecticTransfer.IsSubgroupFundamentalDomain (ΓU (EvenFormMatrix Rank.r (AdeleRingProduct E))) D (μH E) := (hM.2.2.2.1 _ inferInstance).2.1
def UnitaryFundamentalDomain : Set (UnitaryLift.EvenUnitaryGroup Rank.r (AdeleRingProduct E)) := (fdEx hM).choose
theorem isFD_unitaryFundamentalDomain : SymplecticTransfer.IsSubgroupFundamentalDomain (ΓU (EvenFormMatrix Rank.r (AdeleRingProduct E))) (UnitaryFundamentalDomain hM) (μH E) := (fdEx hM).choose_spec
include hM in
theorem rinv : (μH E).IsMulRightInvariant := (hM.2.2.2.1 _ inferInstance).1
include hM in
theorem unimodular_haar_measure : IsTwoSidedHaarMeasure (μH E) := by
  have := rinv hM
  exact unimodularHaar_of_isMulRightInvariant _
theorem fundamentalDomain_measure_lt_top : μH E (UnitaryFundamentalDomain hM) < ⊤ := (hM.2.2.2.1 _ inferInstance).2.2 _ (isFD_unitaryFundamentalDomain hM)
include hDc in
theorem smoother : LocalHarmonicAnalysis.Smoother (ΓU (EvenFormMatrix Rank.r (AdeleRingProduct E))) (unitaryDatumH E Rank.r).𝒩 (μH E) (UnitaryFundamentalDomain hM) :=
  ((hDc _ inferInstance).2.2.2 _ (isFD_unitaryFundamentalDomain hM)).1
theorem closedN : ∀ U ∈ (unitaryDatumH E Rank.r).𝒩, IsClosed (U : Set (UnitaryLift.EvenUnitaryGroup Rank.r (AdeleRingProduct E))) := by
  rintro _ ⟨j, -, -, rfl⟩
  exact UnitaryLift.isClosed_unitaryUnipotentRadical _
variable [LG (splitArchimedeanData E).ArchimedeanUnitaryProduct] [LG (FiniteAdelicUnitaryGroup₃ E (MatrixWithHermitianInvolution E))]
def gH : Glob (splitArchimedeanData E).ArchimedeanUnitaryProduct (FiniteAdelicUnitaryGroup₃ E (MatrixWithHermitianInvolution E)) :=
  have uh := unimodular_haar_measure hM
  have cn : Countable (ΓU (EvenFormMatrix Rank.r (AdeleRingProduct E))) := hM.2.1
  have sp := split_meas (eUh (E := E)) (μH E)
  { H := UnitaryLift.EvenUnitaryGroup Rank.r (AdeleRingProduct E)
    Γ := ΓU (EvenFormMatrix Rank.r (AdeleRingProduct E))
    μ := μH E
    D := UnitaryFundamentalDomain hM
    𝒩 := (unitaryDatumH E Rank.r).𝒩
    hD := isFD_unitaryFundamentalDomain hM
    vol := fundamentalDomain_measure_lt_top hM
    disc := hM.2.2.1
    closed := closedN
    e := eUh
    μG := sp.choose
    μf := sp.choose_spec.choose
    hG := sp.choose_spec.choose_spec.1
    hf := sp.choose_spec.choose_spec.2.1
    prod := sp.choose_spec.choose_spec.2.2
    θ := ContinuousMulEquiv.refl _
    aut := ⟨Measure.map_id, fun _ => Iff.rfl, fun _ _ _ => Iff.rfl⟩
    θθ := fun _ => rfl
    compactApproximateIdentity₂ := LocalHarmonicAnalysis.compactApproximateIdentity_of_smoother _ (isFD_unitaryFundamentalDomain hM) hM.2.2.1 (fundamentalDomain_measure_lt_top hM) (smoother hM hDc) }
end lat
def unitaryRationalPoints : UnitaryLift.EvenUnitaryGroup Rank.r E →* UnitaryLift.EvenUnitaryGroup Rank.r (AdeleRingProduct E) := UnitaryLift.mapH (φK E) UnitaryLift.φK_star
theorem ΓH_mem (g : UnitaryLift.EvenUnitaryGroup Rank.r (AdeleRingProduct E)) : g ∈ ΓU (EvenFormMatrix Rank.r (AdeleRingProduct E)) ↔ ∃ b : UnitaryLift.EvenUnitaryGroup Rank.r E, g = unitaryRationalPoints b := by
  rw [UnitaryWhittaker.mem_ΓU]
  constructor
  · rintro ⟨γ, hγ⟩
    have hu : γ ∈ UnitaryLift.UG (EvenFormMatrix Rank.r E) := by
      show γ.val * EvenFormMatrix Rank.r E * γ.valᴴ = EvenFormMatrix Rank.r E
      have h : UnitaryLift.mat g * EvenFormMatrix Rank.r (AdeleRingProduct E) * (UnitaryLift.mat g)ᴴ = EvenFormMatrix Rank.r (AdeleRingProduct E) := g.2
      have e : γ.val.map (φK E) = UnitaryLift.mat g := congrArg Units.val hγ
      refine Matrix.map_injective (φK E).injective ?_
      show (γ.val * EvenFormMatrix Rank.r E * γ.valᴴ).map (φK E) = (EvenFormMatrix Rank.r E).map (φK E)
      rw [Matrix.map_mul, Matrix.map_mul, conjTranspose_map _ UnitaryLift.φK_star, UnitaryLift.evenFormMatrix_map, e]; exact h
    exact ⟨⟨γ, hu⟩, Subtype.ext hγ.symm⟩
  · rintro ⟨γ, rfl⟩; exact ⟨γ.1, rfl⟩
theorem unitaryRationalPoints_arch_component (b : UnitarySubgroupOfUnits (MatrixWithHermitianInvolution E)) (i : (splitArchimedeanData E).I) : ((eUh (unitaryRationalPoints (eQ b))).1 i).1 = (splitArchimedeanData E).gl i b.1 := by
  refine Units.ext ?_
  rw [eUh_fst, cMh_val]
  rfl
theorem unitaryRationalPoints_finite_component (b : UnitarySubgroupOfUnits (MatrixWithHermitianInvolution E)) : (eUh (unitaryRationalPoints (eQ b))).2 = rationalUnitaryInclusion b := by
  rw [eUh_snd, ContinuousMulEquiv.symm_apply_eq, finiteAdelicUnitaryEquiv_rational]
  exact Subtype.ext (Units.ext rfl)
theorem mem_aux (x : UnitaryLift.EvenUnitaryGroup Rank.r (AdeleRingProduct E)) : x ∈ ΓU (EvenFormMatrix Rank.r (AdeleRingProduct E)) ↔ ∃ b : UnitarySubgroupOfUnits (MatrixWithHermitianInvolution E),
    (∀ i, ((eUh x).1 i).1 = (splitArchimedeanData E).gl i b.1) ∧ (eUh x).2 = rationalUnitaryInclusion b := by
  rw [ΓH_mem]
  constructor
  · rintro ⟨b, rfl⟩
    refine ⟨eQ.symm b, fun i => ?_, ?_⟩
    · have := unitaryRationalPoints_arch_component (eQ.symm b) i
      rwa [MulEquiv.apply_symm_apply] at this
    · have := unitaryRationalPoints_finite_component (eQ.symm b)
      rwa [MulEquiv.apply_symm_apply] at this
  · rintro ⟨b, h1, h2⟩
    refine ⟨eQ b, eUh.injective (Prod.ext (funext fun i => Subtype.ext ?_) ?_)⟩
    · exact (h1 i).trans (unitaryRationalPoints_arch_component b i).symm
    · exact h2.trans (unitaryRationalPoints_finite_component b).symm
end AutomorphicCohomology.IntegralHermitianFactorization
end
end
section
open IwahoriModel (Rank)
open scoped NumberField TensorProduct Matrix Topology Classical ENNReal NNReal Matrix.Norms.Operator
open NumberField Matrix MeasureTheory
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (EvenUnitaryIndex EvenFormMatrix)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct eC φK)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology.IntegralHermitianFactorization
variable [Rank]
open UnitaryWhittaker UnitaryBaseChange.LatticeDatumSpectrum
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
def ArchimedeanMatrixLinear : (EvenUnitaryIndex Rank.r → EvenUnitaryIndex Rank.r → ArchimedeanCompletionProduct E) →ₗ[ℝ] ((splitArchimedeanData E).I → Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) ℂ) where
  toFun := fun x i => cF * R4 ℂ (Matrix.of fun a b => (x a b).2 i) * cF
  map_add' := fun x y => by
    funext i
    have : Matrix.of (fun a b => ((x + y) a b).2 i) = Matrix.of (fun a b => (x a b).2 i) + Matrix.of (fun a b => (y a b).2 i) := by
      ext a b; rfl
    show cF * R4 ℂ (Matrix.of fun a b => ((x + y) a b).2 i) * cF =
      cF * R4 ℂ (Matrix.of fun a b => (x a b).2 i) * cF + cF * R4 ℂ (Matrix.of fun a b => (y a b).2 i) * cF
    rw [this, map_add, Matrix.mul_add, Matrix.add_mul]
  map_smul' := fun t x => by
    funext i
    have : R4 ℂ (Matrix.of fun a b => ((t • x) a b).2 i) = t • R4 ℂ (Matrix.of fun a b => (x a b).2 i) := by
      ext a b; rfl
    show cF * R4 ℂ (Matrix.of fun a b => ((t • x) a b).2 i) * cF = t • (cF * R4 ℂ (Matrix.of fun a b => (x a b).2 i) * cF)
    rw [this, Matrix.mul_smul, Matrix.smul_mul]
section smt
variable [LG (splitArchimedeanData E).ArchimedeanUnitaryProduct] [LG (FiniteAdelicUnitaryGroup₃ E (MatrixWithHermitianInvolution E))] (hM : StMeas (unitaryDatumH E Rank.r)) (hDc : StDec (unitaryDatumH E Rank.r))
  {A' ι κ : Type} [NormedRing A'] [NormedAlgebra ℝ A'] [FiniteDimensional ℝ A'] [Fintype ι] [LinearOrder ι]
  [Fintype κ] [DecidableEq κ] (S : Sym (splitArchimedeanData E).ArchimedeanUnitaryProduct A' ι κ)
theorem mul_mem_unitaryTestFunctions {r : (splitArchimedeanData E).ArchimedeanUnitaryProduct → A'} (hr : Topology.IsEmbedding r) (L : (EvenUnitaryIndex Rank.r → EvenUnitaryIndex Rank.r → ArchimedeanCompletionProduct E) →ₗ[ℝ] A')
    (hL : ∀ g : UnitaryLift.EvenUnitaryGroup Rank.r (AdeleRingProduct E), r (eUh g).1 = L (LocalHarmonicAnalysis.FlathNumberField.matL g.1)) {a : (splitArchimedeanData E).ArchimedeanUnitaryProduct → ℂ} {f : FiniteAdelicUnitaryGroup₃ E (MatrixWithHermitianInvolution E) → ℂ}
    (hcs : HasCompactSupport a) (hsm : ∀ x, ∃ F : A' → ℂ, ContDiff ℝ (⊤ : ℕ∞) F ∧ ∀ᶠ y in 𝓝 x, a y = F (r y))
    (hf : IsLocallyConstantCompactSupport₂ f) (lg : HasCompactOpenSubgroupBasis (FiniteAdelicUnits₃ E (MatrixWithHermitianInvolution E))) [IsTopologicalGroup (FiniteAdelicUnits₃ E (MatrixWithHermitianInvolution E))]
    (hcl : IsClosed (UnitarySubgroupOfUnits (FiniteAdelicAlgebra E (MatrixWithHermitianInvolution E)) : Set (FiniteAdelicUnits₃ E (MatrixWithHermitianInvolution E)))) :
    (fun x : UnitaryLift.EvenUnitaryGroup Rank.r (AdeleRingProduct E) => a (eUh x).1 * f (eUh x).2) ∈ UnitaryWhittaker.UnitaryTestFunctions (EvenFormMatrix Rank.r (AdeleRingProduct E)) := by
  obtain ⟨F, hF, hF'⟩ := ext_smooth hr hcs hsm
  obtain ⟨b, hb, hb'⟩ := ext_lc lg (i := (Subtype.val : FiniteAdelicUnitaryGroup₃ E (MatrixWithHermitianInvolution E) → FiniteAdelicUnits₃ E (MatrixWithHermitianInvolution E)))
    hcl.isClosedEmbedding_subtypeVal hf.1 hf.2
  refine Submodule.subset_span ⟨?_, F ∘ L.toContinuousLinearMap, b ∘ eG.symm,
    hF.comp L.toContinuousLinearMap.contDiff, hb.comp_continuous eG.symm.continuous, fun g => ?_⟩
  · have h0 : HasCompactSupport fun p : (splitArchimedeanData E).ArchimedeanUnitaryProduct × FiniteAdelicUnitaryGroup₃ E (MatrixWithHermitianInvolution E) => a p.1 * f p.2 :=
      HasCompactSupport.intro (hcs.isCompact.prod hf.2.isCompact) fun p hp => by
        by_cases h1 : p.1 ∈ tsupport a
        · have h2 : p.2 ∉ tsupport f := fun h2 => hp ⟨h1, h2⟩
          rw [image_eq_zero_of_notMem_tsupport h2, mul_zero]
        · rw [image_eq_zero_of_notMem_tsupport h1, zero_mul]
    exact h0.comp_homeomorph (eUh (E := E)).toHomeomorph
  · have e1 : eG.symm (LocalHarmonicAnalysis.FlathNumberField.pF g.1) = (eUh g).2.1 := rfl
    show _ = F (L (LocalHarmonicAnalysis.FlathNumberField.matL g.1)) * b (eG.symm (LocalHarmonicAnalysis.FlathNumberField.pF g.1))
    rw [e1, hb', ← hL, ← hF']
theorem globalDatum_condition_of_isClosed_unitary (L : (EvenUnitaryIndex Rank.r → EvenUnitaryIndex Rank.r → ArchimedeanCompletionProduct E) →ₗ[ℝ] A')
    (hL : ∀ g : UnitaryLift.EvenUnitaryGroup Rank.r (AdeleRingProduct E), S.r (eUh g).1 = L (LocalHarmonicAnalysis.FlathNumberField.matL g.1)) (hU : UnitaryLift.Unr E) (lg : HasCompactOpenSubgroupBasis (FiniteAdelicUnits₃ E (MatrixWithHermitianInvolution E)))
    [IsTopologicalGroup (FiniteAdelicUnits₃ E (MatrixWithHermitianInvolution E))] (hcl : IsClosed (UnitarySubgroupOfUnits (FiniteAdelicAlgebra E (MatrixWithHermitianInvolution E)) : Set (FiniteAdelicUnits₃ E (MatrixWithHermitianInvolution E)))) :
    (gH hM hDc).SmoothedCuspFormsBounded₃ S := by
  intro a f hcs hsm hf φ hφ
  have hT := mul_mem_unitaryTestFunctions S.emb L hL hcs hsm hf lg hcl
  have hφ' : φ ∈ SymplecticTransfer.C2 (ΓU (EvenFormMatrix Rank.r (AdeleRingProduct E))) (unitaryDatumH E Rank.r).𝒩 (μH E) (UnitaryFundamentalDomain hM) := hφ
  obtain ⟨K2, hK2, H⟩ := (hDc (μH E) inferInstance).1 _ hT
  obtain ⟨Ω, c', hΩ, hcov⟩ := tSieg E (EvenUnitaryIndex Rank.r) _ (unitaryDatumH E Rank.r) hU
  obtain ⟨C2, r, C20, hl2⟩ := (hDc (μH E) inferInstance).2.1 _ (isFD_unitaryFundamentalDomain hM) K2 hK2
  obtain ⟨C, hC⟩ := H Ω c' r 0 hΩ
  refine ⟨C * (C2 * (eLpNorm φ 2 ((μH E).restrict (UnitaryFundamentalDomain hM))).toReal), fun (y : UnitaryLift.EvenUnitaryGroup Rank.r (AdeleRingProduct E)) => ?_⟩
  obtain ⟨γ, hγ, t, ht⟩ := hcov y
  have aut : UnitaryWhittaker.Aut φ := ⟨hφ'.1, hφ'.2.1⟩
  have := hC φ _ (by positivity) aut (hl2 φ aut hφ'.2.2.1) hφ'.2.2.2 (γ * y) t ht
  rw [show LocalHarmonicAnalysis.CuspFormDecay.cv (μH E) (fun x => a (eUh x).1 * f (eUh x).2) φ (γ * y) =
      LocalHarmonicAnalysis.CuspFormDecay.cv (μH E) (fun x => a (eUh x).1 * f (eUh x).2) φ y by
    simp only [LocalHarmonicAnalysis.CuspFormDecay.cv, mul_assoc, aut.2 γ hγ]] at this
  simp only [neg_zero, zero_mul, Real.exp_zero, mul_one] at this
  exact this
end smt
variable (E) in
def ArchimedeanSymmetricSpace : Sym (splitArchimedeanData E).ArchimedeanUnitaryProduct ((splitArchimedeanData E).I → Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) ℂ) (iH E) (kH E) := SPi E
theorem SA_r (x : (splitArchimedeanData E).ArchimedeanUnitaryProduct) (i : (splitArchimedeanData E).I) : (ArchimedeanSymmetricSpace E).r x i = (x i).1.val := rfl
theorem SA_K (k : ∀ _ : AutomorphicRepresentationsGL.CP E, UnitaryWhittaker.UC (IndefiniteUnitarySymmetricSpace.Sg sgF)) : k ∈ (SPi E).K ↔ ∀ i, k i ∈ UnitaryWhittaker.RealUnitaryMaximalCompact (IndefiniteUnitarySymmetricSpace.Sg sgF) :=
  Sym.pi_mem_K (I := AutomorphicRepresentationsGL.CP E) (fun _ => IndefiniteUnitarySymmetricSpace.unitarySymmetricSpace sgF) 1 (Or.inl rfl) fun _ => rfl
theorem SA_ell (k : ∀ _ : AutomorphicRepresentationsGL.CP E, UnitaryWhittaker.UC (IndefiniteUnitarySymmetricSpace.Sg sgF)) (h : ∀ i, (IndefiniteUnitarySymmetricSpace.unitarySymmetricSpace sgF).Ell (k i)) : (SPi E).Ell k :=
  Sym.pi_ell (I := AutomorphicRepresentationsGL.CP E) (fun _ => IndefiniteUnitarySymmetricSpace.unitarySymmetricSpace sgF) 1 (Or.inl rfl) (fun _ => rfl) k h
section set
variable [LG (splitArchimedeanData E).ArchimedeanUnitaryProduct] [LG (FiniteAdelicUnitaryGroup₃ E (MatrixWithHermitianInvolution E))] (hM : StMeas (unitaryDatumH E Rank.r)) (hDc : StDec (unitaryDatumH E Rank.r))
theorem setH {δ : Type} [Fintype δ] [DecidableEq δ] (w : (ArchimedeanSymmetricSpace E).CoefficientSystem δ) (t : (splitArchimedeanData E).I → GL (Fin (2 * Rank.r)) ℂ → ℂ)
    (hc : ∀ i x y, t i (x * y) = t i (y * x)) (ht : ∀ x, (w.I * w.W x).trace = ∏ i, t i (x i).1) :
    UnitarySetting (splitArchimedeanData E) (gH hM hDc) (ArchimedeanSymmetricSpace E) w t where
  mem x := mem_aux x
  th := ⟨fun x => Prod.ext (by
      show _ = 1 * (ArchimedeanSymmetricSpace E).θ _ * 1⁻¹
      have e : (ArchimedeanSymmetricSpace E).θ (eUh x).1 = (eUh x).1 := rfl
      simp [e]
      rfl) rfl, (ArchimedeanSymmetricSpace E).K.one_mem, one_mul 1⟩
  K k := (SA_K k).trans (forall_congr' fun i => (UnitaryWhittaker.mem_realUnitaryMaximalCompact (S := IndefiniteUnitarySymmetricSpace.Sg sgF) (g := k i)).trans mul_eq_one_comm)
  θ x := rfl
  ell k hk hs := SA_ell k fun i => IndefiniteUnitarySymmetricSpace.unitarySymmetricSpace_elliptic_of_separable sgF ((SA_K k).1 hk i) (hs i)
  cls := hc
  tr := ht
end set
end AutomorphicCohomology.IntegralHermitianFactorization
end
end
section
open IwahoriModel (Rank)
open scoped NumberField TensorProduct Matrix Topology Classical ENNReal NNReal Matrix.Norms.Operator
open NumberField Matrix
open UnitaryBaseChange UnitaryBaseChange.IndefiniteUnitarySymmetricSpace UnitaryBaseChange.Wt UnitaryWhittaker
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology.IntegralHermitianFactorization
variable [Rank]
section gen
variable {N d : ℕ} (sg : Fin N → ℤˣ) {a : Fin N → ℤ} {ξ : GL (Fin N) ℂ →* WeilDeligneTheory.Mat d ℂ}
def cfX {l gk gg} (h : DefiniteUnitaryGroup.IsHighestWeightRep a ξ) (hu : ∀ k ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin N), (ξ k)ᴴ * ξ k = 1) : (symUOf sg l gk gg).CoefficientSystem (Fin d) where
  W := RestrictToUnitary sg ξ
  sm p q x := restrictToUnitary_locally_contDiff sg (hwA h) p q x
  dW Z := dX ξ Z.1
  hasDerivAtCoefficient Z p q := der_W sg (hwA h) Z p q
  herm i := by
    show (dX ξ (Y sg i))ᴴ = dX ξ (Y sg i)
    rw [conjTranspose_dX (hwA h) hu, (noncompactBasis_mem sg i).1]
  unit k hk := hu k.1 (AutomorphicRepresentationsGL.Loc.mem_unitaryMaximalCompact.2 (conjTranspose_mul_self_of_mem_KC sg hk))
  cas := (casimirEigenvalue a).re / 2
  casimirEq := casimir_unitary_eq_smul_one sg h
  I := 1
  I_eq x := by rw [Matrix.one_mul, Matrix.mul_one]; rfl
theorem ex_u (h : DefiniteUnitaryGroup.IsHighestWeightRep a ξ) : ∃ (P P' : Matrix (Fin d) (Fin d) ℂ) (h2 : P' * P = 1) (h1 : P * P' = 1),
    ∀ k ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin N), (cjH ξ h2 h1 k)ᴴ * cjH ξ h2 h1 k = 1 := by
  obtain ⟨P, P', h1, h2, hk⟩ := ex_P (hwA h)
  exact ⟨P, P', h2, h1, hk⟩
end gen
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E]
section wt
variable (l : UnitaryWeight E) {P P' : ∀ i, Matrix (Fin (l.d i)) (Fin (l.d i)) ℂ} (h2 : ∀ i, P' i * P i = 1) (h1 : ∀ i, P i * P' i = 1)
  (hk : ∀ i, ∀ k ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin (2 * Rank.r)), (cjH (l.ξ i) (h2 i) (h1 i) k)ᴴ * cjH (l.ξ i) (h2 i) (h1 i) k = 1)
def wH : (ArchimedeanSymmetricSpace E).CoefficientSystem (∀ i, Fin (l.d i)) :=
  Sym.CoefficientSystem.pi (I := AutomorphicRepresentationsGL.CP E) (G := fun _ => UnitaryWhittaker.UC (Sg sgF)) (A := fun _ => IndefiniteUnitarySymmetricSpace.ComplexFinMatrix (2 * Rank.r)) (ι := fun _ => NoncompactBasisIndex sgF)
    (κ := fun _ => IK sgF) (fun _ => unitarySymmetricSpace sgF) 1 (Or.inl rfl) (fun _ => rfl) (δ := fun i => Fin (l.d i))
    fun i => cfX sgF (isHW_cjH (h2 i) (h1 i) (l.hw i)) (hk i)
theorem wH_W_eq_pm (x) : (wH l h2 h1 hk).W x = SP.pm fun i => P i * l.ξ i (x i).1 * P' i := rfl
theorem wH_I_eq_one : (wH l h2 h1 hk).I = 1 := SP.pm_one
theorem trace_wH_I_mul_W_eq_prod (x) : ((wH l h2 h1 hk).I * (wH l h2 h1 hk).W x).trace = ∏ i, (l.ξ i (x i).1).trace := by
  rw [wH_I_eq_one, Matrix.one_mul, wH_W_eq_pm, SP.trace_piKronecker]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, h2 i, Matrix.one_mul]
def gI (b : (MatrixWithHermitianInvolution E)ˣ) (hb : b ∈ UnitarySubgroupOfUnits (MatrixWithHermitianInvolution E)) (i : AutomorphicRepresentationsGL.CP E) : GL (Fin (2 * Rank.r)) ℂ :=
  Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) (IwahoriModel.VH.reindexGL₃ (eQ ⟨b, hb⟩).1)
theorem gl_eq (b : (MatrixWithHermitianInvolution E)ˣ) (hb : b ∈ UnitarySubgroupOfUnits (MatrixWithHermitianInvolution E)) (i : AutomorphicRepresentationsGL.CP E) : (splitArchimedeanData E).gl i b = cFU * gI b hb i * cFU⁻¹ := Units.ext (by
  show cF * R4 ℂ (b.val.m.map (AutomorphicRepresentationsGL.coE i)) * cF = cF * (R4 E b.val.m).map (AutomorphicRepresentationsGL.coE i) * cF
  rw [reindexFin_map])
theorem cfH : ∃ (Q : Matrix (∀ i, Fin (l.d i)) (∀ i, Fin (l.d i)) ℂ) (Q' : Matrix (∀ i, Fin (l.d i)) (∀ i, Fin (l.d i)) ℂ),
    Q * Q' = 1 ∧ Q' * Q = 1 ∧ ∀ (x : (splitArchimedeanData E).ArchimedeanUnitaryProduct) (b : UnitarySubgroupOfUnits (MatrixWithHermitianInvolution E)), (∀ i, (x i).1 = (splitArchimedeanData E).gl i b.1) →
      (wH l h2 h1 hk).W x * Q = Q * l.ρ (eQ b) := by
  have cc1 : ∀ i, l.ξ i cFU * l.ξ i cFU⁻¹ = 1 := fun i => by rw [← map_mul, mul_inv_cancel, map_one]
  have cc2 : ∀ i, l.ξ i cFU⁻¹ * l.ξ i cFU = 1 := fun i => by rw [← map_mul, inv_mul_cancel, map_one]
  refine ⟨SP.pm fun i => P i * l.ξ i cFU, SP.pm fun i => l.ξ i cFU⁻¹ * P' i, ?_, ?_, fun x b hx => ?_⟩
  · rw [SP.piKronecker_mul₄]
    refine SP.pm_eq_one_of_forall_eq_one _ fun i => ?_
    calc P i * l.ξ i cFU * (l.ξ i cFU⁻¹ * P' i) = P i * (l.ξ i cFU * l.ξ i cFU⁻¹) * P' i := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [cc1, Matrix.mul_one, h1]
  · rw [SP.piKronecker_mul₄]
    refine SP.pm_eq_one_of_forall_eq_one _ fun i => ?_
    calc l.ξ i cFU⁻¹ * P' i * (P i * l.ξ i cFU) = l.ξ i cFU⁻¹ * (P' i * P i) * l.ξ i cFU := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [h2, Matrix.mul_one, cc2]
  · have e : l.ρ (eQ b) = SP.pm fun i => l.ξ i (gI b.1 b.2 i) := rfl
    rw [wH_W_eq_pm, e, SP.piKronecker_mul₄, SP.piKronecker_mul₄]
    congr 1
    funext i
    rw [hx i, gl_eq b.1 b.2 i, map_mul, map_mul]
    calc P i * (l.ξ i cFU * l.ξ i (gI b.1 b.2 i) * l.ξ i cFU⁻¹) * P' i * (P i * l.ξ i cFU)
        = P i * l.ξ i cFU * l.ξ i (gI b.1 b.2 i) * l.ξ i cFU⁻¹ * (P' i * P i) * l.ξ i cFU := by simp only [Matrix.mul_assoc]
      _ = P i * l.ξ i cFU * l.ξ i (gI b.1 b.2 i) * (l.ξ i cFU⁻¹ * l.ξ i cFU) := by
          rw [h2, Matrix.mul_one, Matrix.mul_assoc _ (l.ξ i cFU⁻¹)]
      _ = _ := by rw [cc2, Matrix.mul_one]
end wt
end AutomorphicCohomology.IntegralHermitianFactorization
end
end
section
open IwahoriModel (Rank)
open scoped NumberField TensorProduct Matrix Topology Classical Matrix.Norms.Operator
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (EvenUnitaryIndex EvenFormMatrix)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct eC)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace IntegralHermitianFactorization
variable [Rank]
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
theorem localComponent_eq_conj (X : SimpleTraceFormula.GF E (2 * Rank.r)) (x : FiniteAdelicUnitaryGroup₃ E (MatrixWithHermitianInvolution E)) (w : Pl E) :
    SimpleTraceFormula.cp w (eX X x.1) = SimpleTraceFormula.cp w X * IwahoriModel.VH.unitaryLocalComponent w (eGF x) * (SimpleTraceFormula.cp w X)⁻¹ := by
  have e : eX X x.1 = X * (MatrixAlgebraFrames.hU (TensorMatrixAlgEquivFin (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) x.1) * X⁻¹ := rfl
  have e2 : SimpleTraceFormula.cp w (MatrixAlgebraFrames.hU (TensorMatrixAlgEquivFin (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) x.1) = IwahoriModel.VH.unitaryLocalComponent w (eGF x) := Units.ext (by
    show (R4 (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (TensorMatrixAlgEquiv (AutomorphicRepresentationsGL.FiniteAdeles₄ E) x.1.val)).map (AutomorphicRepresentationsGL.ev w) = R4 _ ((TensorMatrixAlgEquiv (AutomorphicRepresentationsGL.FiniteAdeles₄ E) x.1.val).map (AutomorphicRepresentationsGL.ev w))
    rw [reindexFin_map])
  rw [e, map_mul, map_mul, map_inv, e2]
end IntegralHermitianFactorization
open IntegralHermitianFactorization in
theorem unitaryDatumExists_holds [Rank] : UnitaryDatumExists := fun E _ _ hU l => by
  choose P P' h2 h1 hk using fun i => ex_u (l.hw i)
  obtain ⟨X, hX, hK⟩ := ex_x0 hU
  have hM : UnitaryWhittaker.StMeas (UnitaryWhittaker.unitaryDatumH E Rank.r) := UnitaryWhittaker.tMeas' E (EvenUnitaryIndex Rank.r) _ (UnitaryWhittaker.unitaryDatumH E Rank.r) hU
  have hDc : UnitaryWhittaker.StDec (UnitaryWhittaker.unitaryDatumH E Rank.r) := UnitaryWhittaker.tDec' E (EvenUnitaryIndex Rank.r) _ (UnitaryWhittaker.unitaryDatumH E Rank.r) hU
  obtain ⟨-, hstar, lgH, lgG, lgpH, lgpG, -⟩ := UnitaryBaseChange.soft E (MatrixWithHermitianInvolution E) (2 * Rank.r) (splitArchimedeanData E) (by have := Rank.pos; omega)
  haveI := lgH
  haveI := lgG
  haveI := ConjSelfDualComponents.locallyCompactGroup_archUnitary (splitArchimedeanData E)
  have hcl : IsClosed (UnitarySubgroupOfUnits (FiniteAdelicAlgebra E (MatrixWithHermitianInvolution E)) : Set (FiniteAdelicUnits₃ E (MatrixWithHermitianInvolution E))) := AdelicMatching.isClosed_unitary_of_continuous_star hstar
  exact ⟨{
    𝔅 := MatrixWithHermitianInvolution E
    A := splitArchimedeanData E
    q := mfH X hX
    ι := iH E
    κ := kH E
    δ := ∀ i, Fin (l.d i)
    S := ArchimedeanSymmetricSpace E
    w := wH l h2 h1 hk
    g := gH hM hDc
    ef := eGF
    eq := eQ
    eH := ContinuousMulEquiv.refl _
    c := cFU
    pl := Equiv.refl _
    emb := ⟨fun i => by simp [splitArchimedeanData, AutomorphicRepresentationsGL.coE, InfinitePlace.mk_embedding], fun i => rfl⟩
    sig := splitArchimedeanData_signature
    dim := card_iH
    finiteAdelicUnitaryGroupData := lgpG
    x0 := hK
    qe := fun x w => localComponent_eq_conj X x w
    rat := finiteAdelicUnitaryEquiv_rational
    set := setH hM hDc (wH l h2 h1 hk) (fun i x => (l.ξ i x).trace)
      (fun i x y => by rw [map_mul, map_mul, Matrix.trace_mul_comm]) (trace_wH_I_mul_W_eq_prod l h2 h1 hk)
    one := wH_I_eq_one l h2 h1 hk
    cf := by
      obtain ⟨Q, Q', a, b, c⟩ := cfH l h2 h1 hk
      refine ⟨Q, Q', ?_, ?_, ?_⟩
      · convert a
      · convert b
      · intro x b' hx
        convert c x b' hx
    smoothSymmetricSpace := globalDatum_condition_of_isClosed_unitary hM hDc (ArchimedeanSymmetricSpace E) ArchimedeanMatrixLinear (fun g => funext fun i => rfl) hU lgpH hcl
    θ := fun _ => rfl
    r := fun _ _ => rfl
    memLieAlgebraIff := mem_unitaryProduct_lieAlgebra_iff
    lie := ⟨mem_range_vecY_iff_hermitian, inK_iff_skewHermitian, ⟨1 / 2, by norm_num, dotProduct_self_eq_half_sum_trace⟩, unitaryProduct_starShaped⟩
    uc := by show cFᴴ * cF = 1; rw [conjTranspose_finDiagonalizer, finDiagonalizer_mul_self]
    lat := fun _ => Iff.rfl
    rad := fun U => ⟨fun h => ⟨U, h, rfl⟩, fun ⟨U', h, e⟩ => e ▸ h⟩
    inf := fun x i => by
      rw [show ((gH hM hDc).e x).1 i = cMh i (pCh i x) from rfl, cMh_val]
      show _ = cF * (R4 _ (UnitaryLift.mat x)).map (eC i) * cF
      rw [reindexFin_map]
      rfl
    fin := fun x => by
      show (eGF (eGF.symm (pFh x))).1.val = _
      rw [ContinuousMulEquiv.apply_symm_apply]
      rfl }⟩
end AutomorphicCohomology
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter Matrix
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange LocallySymmetricDeRham LocallySymmetricDeRham.BlockTriangularGrading
open IwahoriModel (Rank)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology.UnitaryWeightGrading
variable [Rank] {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {l : UnitaryWeight E} (u : UnitaryGroupDatum l)
theorem adelicUnitaryGroup_structure : LG (AdelicUnitaryGroup E) := {}
attribute [local instance] adelicUnitaryGroup_structure
theorem unimodular_haar_map : IsTwoSidedHaarMeasure (u.g.μ.map u.eH) := UnitaryBaseChange.LatticeDatumSpectrum.unimodularHaar_map_equiv u.eH u.g.μ
def latE : UnitaryWhittaker.ΓU (UnitaryLift.EvenFormMatrix Rank.r (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct E)) ≃ u.g.Γ where
  toFun γ := ⟨u.eH.symm γ.1, (u.lat _).2 (by simpa using γ.2)⟩
  invFun x := ⟨u.eH x.1, (u.lat _).1 x.2⟩
  left_inv γ := Subtype.ext (by simp)
  right_inv x := Subtype.ext (by simp)
theorem fd_tr : SymplecticTransfer.IsSubgroupFundamentalDomain (UnitaryWhittaker.ΓU (UnitaryLift.EvenFormMatrix Rank.r (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct E))) (u.eH '' u.g.D) (u.g.μ.map u.eH) := by
  refine u.g.hD.image_of_equiv u.eH.toHomeomorph.toEquiv ?_ (latE u) ?_
  · exact (MeasurePreserving.symm u.eH.toHomeomorph.toMeasurableEquiv ⟨u.eH.continuous.measurable, rfl⟩).quasiMeasurePreserving
  · intro γ x
    show u.eH ((latE u γ).1 * x) = γ.1 * u.eH x
    simp [latE]
theorem symm_mem_comap_adelicUnitary (U : Subgroup (AdelicUnitaryGroup E)) (x : U) : u.eH.symm x.1 ∈ U.comap u.eH.toMulEquiv.toMonoidHom := by
  rw [Subgroup.mem_comap]
  show u.eH (u.eH.symm x.1) ∈ U
  simp
def eU (U : Subgroup (AdelicUnitaryGroup E)) : U ≃ₜ* (U.comap u.eH.toMulEquiv.toMonoidHom) where
  toFun x := ⟨u.eH.symm x.1, symm_mem_comap_adelicUnitary u U x⟩
  invFun y := ⟨u.eH y.1, y.2⟩
  left_inv x := Subtype.ext (u.eH.apply_symm_apply _)
  right_inv y := Subtype.ext (u.eH.symm_apply_apply _)
  map_mul' x y := Subtype.ext (map_mul u.eH.symm x.1 y.1)
  continuous_toFun := Continuous.subtype_mk (u.eH.symm.continuous.comp continuous_subtype_val) (symm_mem_comap_adelicUnitary u U)
  continuous_invFun := Continuous.subtype_mk (u.eH.continuous.comp continuous_subtype_val) fun y => y.2
def radicalLatticeEquiv (U : Subgroup (AdelicUnitaryGroup E)) : u.g.Γ.subgroupOf (U.comap u.eH.toMulEquiv.toMonoidHom) ≃
    (UnitaryWhittaker.ΓU (UnitaryLift.EvenFormMatrix Rank.r (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct E))).subgroupOf U where
  toFun x := ⟨(eU u U).symm x.1, (u.lat _).1 x.2⟩
  invFun y := ⟨eU u U y.1, (u.lat _).2 (by
    show u.eH (u.eH.symm y.1.1) ∈ _
    rw [ContinuousMulEquiv.apply_symm_apply]
    exact Subgroup.mem_subgroupOf.1 y.2)⟩
  left_inv x := Subtype.ext ((eU u U).apply_symm_apply _)
  right_inv y := Subtype.ext ((eU u U).symm_apply_apply _)
set_option maxHeartbeats 2000000 in
theorem cusp_tr {φ : u.g.H → ℂ} (h : SymplecticTransfer.Cuspidal u.g.Γ u.g.𝒩 φ) :
    SymplecticTransfer.Cuspidal (UnitaryWhittaker.ΓU (UnitaryLift.EvenFormMatrix Rank.r (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct E))) (UnitaryWhittaker.unitaryDatumH E Rank.r).𝒩 (φ ∘ u.eH.symm) := by
  intro U hU ν Q q g
  have hU' := (u.rad _).2 ⟨U, hU, rfl⟩
  let e := eU u U
  let e' := e.toHomeomorph
  have me : MeasurableEmbedding e' := e'.measurableEmbedding
  obtain ⟨K, hK, hQ⟩ := q.2.2.2
  have q' : SymplecticTransfer.IsQ u.g.Γ (U.comap u.eH.toMulEquiv.toMonoidHom) (ν.map e') (e' '' Q) := by
    have := q.1
    refine ⟨e.isHaarMeasure_map ν, ?_, ?_, e' '' K, hK.image e'.continuous, Set.image_mono hQ⟩
    · refine q.2.1.image_of_equiv e'.toEquiv ?_ (radicalLatticeEquiv u U) ?_
      · exact (MeasurePreserving.symm e'.toMeasurableEquiv ⟨e'.continuous.measurable, rfl⟩).quasiMeasurePreserving
      · intro γ x
        show e ((radicalLatticeEquiv u U γ).1 * x) = γ.1 * e x
        rw [map_mul]
        congr 1
        exact e.apply_symm_apply γ.1
    · rw [me.map_apply, e'.injective.preimage_image, q.2.2.1]
  have h0 := h _ hU' _ _ q' (u.eH.symm g)
  rw [me.setIntegral_map, e'.injective.preimage_image] at h0
  have e2 : ∀ x : U, (φ ∘ u.eH.symm) (x.1 * g) = φ ((e' x).1 * u.eH.symm g) := fun x =>
    congrArg φ (map_mul u.eH.symm x.1 g)
  simp only [e2]
  exact h0
set_option maxHeartbeats 2000000 in
theorem c2_tr {φ : u.g.H → ℂ} (h : φ ∈ SymplecticTransfer.C2 u.g.Γ u.g.𝒩 u.g.μ u.g.D) :
    φ ∘ u.eH.symm ∈ SymplecticTransfer.C2 (UnitaryWhittaker.ΓU (UnitaryLift.EvenFormMatrix Rank.r (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct E))) (UnitaryWhittaker.unitaryDatumH E Rank.r).𝒩 (u.g.μ.map u.eH) (u.eH '' u.g.D) ∧
      eLpNorm (φ ∘ u.eH.symm) 2 ((u.g.μ.map u.eH).restrict (u.eH '' u.g.D)) = eLpNorm φ 2 (u.g.μ.restrict u.g.D) := by
  have me : MeasurableEmbedding u.eH := u.eH.toHomeomorph.measurableEmbedding
  have e0 : (u.g.μ.map u.eH).restrict (u.eH '' u.g.D) = (u.g.μ.restrict u.g.D).map u.eH := by
    rw [me.restrict_map, u.eH.injective.preimage_image]
  have nrm : eLpNorm (φ ∘ u.eH.symm) 2 ((u.g.μ.map u.eH).restrict (u.eH '' u.g.D)) = eLpNorm φ 2 (u.g.μ.restrict u.g.D) := by
    rw [e0, me.eLpNorm_map_measure]
    congr 1
    funext x
    simp
  have hc : Continuous (φ ∘ u.eH.symm) := h.1.comp u.eH.symm.continuous
  exact ⟨⟨hc, fun γ hγ z =>
    (congrArg φ (map_mul u.eH.symm γ z)).trans (h.2.1 _ ((u.lat _).2 (by simpa using hγ)) _), lt_of_eq_of_lt nrm (MeasureTheory.MemLp.eLpNorm_lt_top h.2.2.1), cusp_tr u h.2.2.2⟩, nrm⟩
end AutomorphicCohomology.UnitaryWeightGrading
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter Matrix
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange LocallySymmetricDeRham LocallySymmetricDeRham.BlockTriangularGrading
open IwahoriModel (Rank)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology.UnitaryWeightGrading
variable [Rank] {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {l : UnitaryWeight E} (u : UnitaryGroupDatum l)
attribute [local instance] adelicUnitaryGroup_structure
theorem reindex_symm_val_eq_submatrix {A : Type} [CommRing A] (g : GL (Fin (2 * Rank.r)) A) :
    (IwahoriModel.VH.reindexGL₃.symm g).val = g.val.submatrix IwahoriModel.VH.ix4 IwahoriModel.VH.ix4 := by
  have h := reix_eq_submatrix (IwahoriModel.VH.reindexGL₃.symm g)
  rw [MulEquiv.apply_symm_apply] at h
  rw [h]
  ext a b
  simp
theorem continuous_reindexGL₃ {A : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] :
    Continuous (IwahoriModel.VH.reindexGL₃ : GL (UnitaryLift.EvenUnitaryIndex Rank.r) A → GL (Fin (2 * Rank.r)) A) := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · have : (Units.val ∘ (IwahoriModel.VH.reindexGL₃ : GL (UnitaryLift.EvenUnitaryIndex Rank.r) A → GL (Fin (2 * Rank.r)) A)) = fun g => g.val.submatrix IwahoriModel.VH.ix4.symm IwahoriModel.VH.ix4.symm :=
      funext fun g => reix_eq_submatrix g
    rw [this]
    exact Units.continuous_val.matrix_submatrix _ _
  · have : (fun g => (IwahoriModel.VH.reindexGL₃ g)⁻¹.val : GL (UnitaryLift.EvenUnitaryIndex Rank.r) A → _) = fun g => (g⁻¹).val.submatrix IwahoriModel.VH.ix4.symm IwahoriModel.VH.ix4.symm :=
      funext fun g => by rw [← map_inv, reix_eq_submatrix]
    show Continuous (fun g => ((IwahoriModel.VH.reindexGL₃ g)⁻¹).val)
    rw [this]
    exact (Units.continuous_val.comp continuous_inv).matrix_submatrix _ _
theorem continuous_reindexGL_symm₂ {A : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] :
    Continuous (IwahoriModel.VH.reindexGL₃.symm : GL (Fin (2 * Rank.r)) A → GL (UnitaryLift.EvenUnitaryIndex Rank.r) A) := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · have : (Units.val ∘ (IwahoriModel.VH.reindexGL₃.symm : GL (Fin (2 * Rank.r)) A → GL (UnitaryLift.EvenUnitaryIndex Rank.r) A)) = fun g => g.val.submatrix IwahoriModel.VH.ix4 IwahoriModel.VH.ix4 :=
      funext fun g => reindex_symm_val_eq_submatrix g
    rw [this]
    exact Units.continuous_val.matrix_submatrix _ _
  · have : (fun g => (IwahoriModel.VH.reindexGL₃.symm g)⁻¹.val : GL (Fin (2 * Rank.r)) A → _) = fun g => (g⁻¹).val.submatrix IwahoriModel.VH.ix4 IwahoriModel.VH.ix4 :=
      funext fun g => by rw [← map_inv, reindex_symm_val_eq_submatrix]
    show Continuous (fun g => ((IwahoriModel.VH.reindexGL₃.symm g)⁻¹).val)
    rw [this]
    exact (Units.continuous_val.comp continuous_inv).matrix_submatrix _ _
def ArchimedeanMatrixAt (M : UnitaryLift.EvenUnitaryIndex Rank.r → UnitaryLift.EvenUnitaryIndex Rank.r → LocalHarmonicAnalysis.FlathNumberField.ArchimedeanCompletionProduct E) (i : u.A.I) : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) ℂ :=
  Matrix.of fun p q => (M (IwahoriModel.VH.ix4.symm p) (IwahoriModel.VH.ix4.symm q)).2 (u.pl i)
theorem changeFrameInv_add (W W') : fc u (W + W') = fc u W + fc u W' := by simp only [fc, mul_add, add_mul]
theorem changeFrameInv_smul (s : ℝ) (W) : fc u (s • W) = s • fc u W := by
  have e : ∀ X : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) ℂ, s • X = (s : ℂ) • X := fun X => by ext; simp
  simp only [fc]
  rw [e, e, Matrix.mul_smul, Matrix.smul_mul]
def RealComponentLinear : (UnitaryLift.EvenUnitaryIndex Rank.r → UnitaryLift.EvenUnitaryIndex Rank.r → LocalHarmonicAnalysis.FlathNumberField.ArchimedeanCompletionProduct E) →ₗ[ℝ] AA u where
  toFun M i := fc u (ArchimedeanMatrixAt u M i)
  map_add' M M' := by
    funext i
    rw [Pi.add_apply, ← changeFrameInv_add]
    congr 1
  map_smul' s M := by
    funext i
    rw [Pi.smul_apply, RingHom.id_apply, ← changeFrameInv_smul]
    congr 1
theorem r_Lm (g : AdelicUnitaryGroup E) : u.S.r ((hh u).symm g).1 = RealComponentLinear u (LocalHarmonicAnalysis.FlathNumberField.matL g.1) := by
  funext i
  rw [u.r, infinite_component_eq_conj_hh]
  simp only [ContinuousMulEquiv.apply_symm_apply]
  show fc u _ = fc u _
  congr 1
theorem tensor_mem_unitaryTestFunctions {a : u.A.ArchimedeanUnitaryProduct → ℂ} {f : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅 → ℂ} (hcs : HasCompactSupport a) (hsm : UnitaryBaseChange.IsLocallySmoothRestriction u.S.toLG a) (hf : IsLocallyConstantCompactSupport₂ f) :
    (fun z : AdelicUnitaryGroup E => u.g.tensorTestFunction₂ a f (u.eH.symm z)) ∈ UnitaryWhittaker.UnitaryTestFunctions (UnitaryLift.EvenFormMatrix Rank.r (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct E)) := by
  obtain ⟨F, hF, hF'⟩ := UnitaryBaseChange.LatticeDatumSpectrum.ext_smooth u.S.emb hcs hsm
  let rh : GL (UnitaryLift.EvenUnitaryIndex Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ E) ≃ₜ GL (Fin (2 * Rank.r)) (AutomorphicRepresentationsGL.FiniteAdeles₄ E) := ⟨IwahoriModel.VH.reindexGL₃.toEquiv, continuous_reindexGL₃, continuous_reindexGL_symm₂⟩
  have hi : Topology.IsClosedEmbedding (fun y : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅 => IwahoriModel.VH.reindexGL₃ (u.ef y).1) :=
    rh.isClosedEmbedding.comp (UnitaryLift.isClosedEmbedding_unitaryGroup_val.comp u.ef.toHomeomorph.isClosedEmbedding)
  obtain ⟨b, hb, hb'⟩ := UnitaryBaseChange.LatticeDatumSpectrum.ext_lc LocalHarmonicAnalysis.NumberFieldFlath.locallyProfinite_GL_finiteAdeles hi hf.1 hf.2
  refine Submodule.subset_span ⟨?_, F ∘ (RealComponentLinear u).toContinuousLinearMap, b ∘ IwahoriModel.VH.reindexGL₃, hF.comp (RealComponentLinear u).toContinuousLinearMap.contDiff,
    hb.comp_continuous continuous_reindexGL₃, fun g => ?_⟩
  · have h0 : HasCompactSupport fun p : u.A.ArchimedeanUnitaryProduct × UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅 => a p.1 * f p.2 :=
      HasCompactSupport.intro (hcs.isCompact.prod hf.2.isCompact) fun p hp => by
        by_cases h1 : p.1 ∈ tsupport a
        · have h2 : p.2 ∉ tsupport f := fun h2 => hp ⟨h1, h2⟩
          rw [image_eq_zero_of_notMem_tsupport h2, mul_zero]
        · rw [image_eq_zero_of_notMem_tsupport h1, zero_mul]
    exact h0.comp_homeomorph (hh u).symm.toHomeomorph
  · have e0 : u.g.e (u.eH.symm g) = (hh u).symm g := rfl
    have e1 : LocalHarmonicAnalysis.FlathNumberField.pF g.1 = (u.ef ((hh u).symm g).2).1 := by
      refine Units.ext ?_
      rw [finite_component_eq_hh_map_snd]
      simp only [ContinuousMulEquiv.apply_symm_apply]
      rfl
    show a (u.g.e (u.eH.symm g)).1 * f (u.g.e (u.eH.symm g)).2 = F (RealComponentLinear u (LocalHarmonicAnalysis.FlathNumberField.matL g.1)) * b (IwahoriModel.VH.reindexGL₃ (LocalHarmonicAnalysis.FlathNumberField.pF g.1))
    rw [e0, e1, hb', ← r_Lm, ← hF']
end AutomorphicCohomology.UnitaryWeightGrading
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter Matrix
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange LocallySymmetricDeRham LocallySymmetricDeRham.BlockTriangularGrading
open IwahoriModel (Rank)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology.UnitaryWeightGrading
variable [Rank] {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {l : UnitaryWeight E} (u : UnitaryGroupDatum l)
attribute [local instance] adelicUnitaryGroup_structure
theorem toAdelicUnitary_embedding (y : u.g.H) : hh u (u.g.e y) = u.eH y := by simp [hh]
theorem convolution_eq_integral_tensor {a : u.A.ArchimedeanUnitaryProduct → ℂ} {f : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅 → ℂ} {φ : u.g.H → ℂ} (y : u.g.H) :
    LocalHarmonicAnalysis.CuspFormDecay.cv (u.g.μ.map u.eH) (fun z => u.g.tensorTestFunction₂ a f (u.eH.symm z)) (φ ∘ u.eH.symm) (u.eH y) =
      ∫ x, u.g.tensorTestFunction₂ a f x * φ (y * x) ∂u.g.μ := by
  have me : MeasurableEmbedding u.eH := u.eH.toHomeomorph.measurableEmbedding
  rw [LocalHarmonicAnalysis.CuspFormDecay.cv, me.integral_map]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp [← map_mul]
theorem nu_haar : (u.g.μ.map u.eH).IsHaarMeasure := (unimodular_haar_map u).toIsHaarMeasure
theorem num_bd {V L C C2 C' T x N : ℝ} (hN : 0 ≤ N) (hL : 0 ≤ L) (h2 : 0 ≤ C2) (hT : 0 ≤ T)
    (hv : V ≤ C * (C2 * L) * Real.exp (-(N * max C' 1) * T)) :
    V ≤ |C| * C2 * Real.exp (N * max C' 1) * L ∧
      (x ≤ C' * (1 + T) → V ≤ |C| * C2 * Real.exp (N * max C' 1) * L * Real.exp (-N * x)) := by
  have p1 : 0 < max C' 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have h0 : 0 ≤ N * max C' 1 := mul_nonneg hN p1.le
  have hc : C * (C2 * L) ≤ |C| * C2 * L := by
    rw [mul_assoc |C|]; exact mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
  have hv' : V ≤ |C| * C2 * L * Real.exp (-(N * max C' 1) * T) :=
    hv.trans (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le)
  have hB : 0 ≤ |C| * C2 * L := by positivity
  refine ⟨hv'.trans ?_, fun h3 => hv'.trans ?_⟩
  · rw [mul_right_comm (|C| * C2) (Real.exp _) L]
    refine mul_le_mul_of_nonneg_left ?_ hB
    exact Real.exp_le_exp.2 (by nlinarith [mul_nonneg h0 hT])
  · have t0 : 0 ≤ 1 + T := by linarith
    have h5 : x ≤ max C' 1 * (1 + T) := h3.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) t0)
    have h6 : N * x ≤ N * (max C' 1 * (1 + T)) := mul_le_mul_of_nonneg_left h5 hN
    rw [mul_right_comm (|C| * C2) (Real.exp _) L, mul_assoc (|C| * C2 * L)]
    refine mul_le_mul_of_nonneg_left ?_ hB
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith)
theorem pt_bd {hSgΩ : Set (AdelicUnitaryGroup E)} {c C C' C2 r N : ℝ} (hN : 0 ≤ N) {K2 : Set (AdelicUnitaryGroup E)} {b : Fin Rank.r → AdelicUnitaryGroup E → ℝ} (α : AdelicUnitaryGroup E → ℂ)
    (hcov : ∀ g : AdelicUnitaryGroup E, ∃ γ ∈ UnitaryWhittaker.ΓU (UnitaryLift.EvenFormMatrix Rank.r (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct E)), ∃ t, (UnitaryWhittaker.unitaryDatumH E Rank.r).Sieg hSgΩ c (γ * g) t)
    (C20 : 0 ≤ C2) (hl2 : ∀ φ, UnitaryWhittaker.Aut φ → MemLp φ 2 ((u.g.μ.map u.eH).restrict (u.eH '' u.g.D)) → UnitaryWhittaker.LocBd (u.g.μ.map u.eH) K2
      (C2 * (eLpNorm φ 2 ((u.g.μ.map u.eH).restrict (u.eH '' u.g.D))).toReal) r φ)
    (hC : ∀ φ B, 0 ≤ B → UnitaryWhittaker.Aut φ → UnitaryWhittaker.LocBd (u.g.μ.map u.eH) K2 B r φ → SymplecticTransfer.Cuspidal (UnitaryWhittaker.ΓU (UnitaryLift.EvenFormMatrix Rank.r (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct E))) (UnitaryWhittaker.unitaryDatumH E Rank.r).𝒩 φ →
      ∀ g t, (UnitaryWhittaker.unitaryDatumH E Rank.r).Sieg hSgΩ c g t → ‖LocalHarmonicAnalysis.CuspFormDecay.cv (u.g.μ.map u.eH) α φ g‖ ≤ C * B * Real.exp (-(N * max C' 1) * ‖t‖))
    (hC' : ∀ x t, (UnitaryWhittaker.unitaryDatumH E Rank.r).Sieg hSgΩ c x t → ∀ j, ∀ γ ∈ UnitaryWhittaker.ΓU (UnitaryLift.EvenFormMatrix Rank.r (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct E)), b j (γ * x) ≤ C' * (1 + ‖t‖))
    (φ : u.g.H → ℂ) (hφ : φ ∈ SymplecticTransfer.C2 u.g.Γ u.g.𝒩 u.g.μ u.g.D) (z : AdelicUnitaryGroup E) :
    ‖LocalHarmonicAnalysis.CuspFormDecay.cv (u.g.μ.map u.eH) α (φ ∘ u.eH.symm) z‖ ≤ |C| * C2 * Real.exp (N * max C' 1) * (eLpNorm φ 2 (u.g.μ.restrict u.g.D)).toReal ∧
    ∀ j, ‖LocalHarmonicAnalysis.CuspFormDecay.cv (u.g.μ.map u.eH) α (φ ∘ u.eH.symm) z‖ ≤ |C| * C2 * Real.exp (N * max C' 1) * (eLpNorm φ 2 (u.g.μ.restrict u.g.D)).toReal *
      Real.exp (-N * b j z) := by
  obtain ⟨h2, nrm⟩ := c2_tr u hφ
  have aut : UnitaryWhittaker.Aut (φ ∘ u.eH.symm) := ⟨h2.1, h2.2.1⟩
  obtain ⟨γ, hγ, t, ht⟩ := hcov z
  have hL : 0 ≤ (eLpNorm φ 2 (u.g.μ.restrict u.g.D)).toReal := ENNReal.toReal_nonneg
  have hv := hC _ (C2 * (eLpNorm (φ ∘ u.eH.symm) 2 ((u.g.μ.map u.eH).restrict (u.eH '' u.g.D))).toReal) (by positivity) aut
    (hl2 _ aut h2.2.2.1) h2.2.2.2 (γ * z) t ht
  have e1 : LocalHarmonicAnalysis.CuspFormDecay.cv (u.g.μ.map u.eH) α (φ ∘ u.eH.symm) (γ * z) = LocalHarmonicAnalysis.CuspFormDecay.cv (u.g.μ.map u.eH) α (φ ∘ u.eH.symm) z := by
    simp only [LocalHarmonicAnalysis.CuspFormDecay.cv, mul_assoc, aut.2 γ hγ]
  rw [e1, nrm] at hv
  have n := fun x => num_bd (C' := C') (x := x) hN hL C20 (norm_nonneg t) hv
  refine ⟨(n 0).1, fun j => (n (b j z)).2 ?_⟩
  have h3 := hC' _ t ht j _ (inv_mem hγ)
  rwa [inv_mul_cancel_left] at h3
theorem dec_core (hSg : UnitaryWhittaker.StSieg (UnitaryWhittaker.unitaryDatumH E Rank.r)) (hDc : UnitaryWhittaker.StDec (UnitaryWhittaker.unitaryDatumH E Rank.r))
    {b : Fin Rank.r → AdelicUnitaryGroup E → ℝ} (hb : IsotropicHeights (E := E) b) (α : AdelicUnitaryGroup E → ℂ) (hT : α ∈ UnitaryWhittaker.UnitaryTestFunctions (UnitaryLift.EvenFormMatrix Rank.r (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct E)))
    (N : ℝ) (hN : 0 ≤ N) :
    ∃ B : ℝ, ∀ φ : u.g.H → ℂ, φ ∈ SymplecticTransfer.C2 u.g.Γ u.g.𝒩 u.g.μ u.g.D → ∀ z,
      ‖LocalHarmonicAnalysis.CuspFormDecay.cv (u.g.μ.map u.eH) α (φ ∘ u.eH.symm) z‖ ≤ B * (eLpNorm φ 2 (u.g.μ.restrict u.g.D)).toReal ∧
      ∀ j, ‖LocalHarmonicAnalysis.CuspFormDecay.cv (u.g.μ.map u.eH) α (φ ∘ u.eH.symm) z‖ ≤ B * (eLpNorm φ 2 (u.g.μ.restrict u.g.D)).toReal * Real.exp (-N * b j z) := by
  have hr := nu_haar u
  refine Exists.elim ((hDc (u.g.μ.map u.eH) hr).1 _ hT) fun K2 k1 => ?_
  refine Exists.elim hSg fun Ω k2 => Exists.elim k2 fun c k3 => ?_
  refine Exists.elim ((hDc (u.g.μ.map u.eH) hr).2.1 _ (fd_tr u) K2 k1.1) fun C2 k4 => Exists.elim k4 fun r k5 => ?_
  refine Exists.elim (hb.sieg Ω c k3.1) fun C' k7 => Exists.elim (k1.2 Ω c r (N * max C' 1) k3.1) fun C k6 => ?_
  exact ⟨|C| * C2 * Real.exp (N * max C' 1), fun φ hφ z => pt_bd u hN α k3.2 k5.1 k5.2 k6 k7 φ hφ z⟩
theorem decA (hSg : UnitaryWhittaker.StSieg (UnitaryWhittaker.unitaryDatumH E Rank.r)) (hDc : UnitaryWhittaker.StDec (UnitaryWhittaker.unitaryDatumH E Rank.r))
    {b : Fin Rank.r → AdelicUnitaryGroup E → ℝ} (hb : IsotropicHeights (E := E) b) (C0 : Cusps u.S (latticeImage u.g) u.Kf Rank.r) (hC0 : ∀ j x, C0.b j x = b j (hh u x)) :
    SmoothedCuspFormRapidDecay u.g C0 := by
  intro a f hcs hsm hf N hN
  refine Exists.elim (dec_core u hSg hDc hb _ (tensor_mem_unitaryTestFunctions u hcs hsm hf) N hN) fun B k => ⟨B, fun φ y => ?_⟩
  have h1 := k φ.1 φ.2 (u.eH y)
  have e0 := congrArg norm (convolution_eq_integral_tensor u (a := a) (f := f) (φ := φ.1) y)
  have e1 := EisensteinContinuation.N.norm_hilbertEmbedding (cuspidalL2Space_closed_invariant u.g.hD) φ
  have e2 := fun j => (hC0 j (u.g.e y)).trans (congrArg (b j) (toAdelicUnitary_embedding u y))
  refine ⟨e0.symm.trans_le (h1.1.trans_eq (congrArg (B * ·) e1.symm)), fun j => e0.symm.trans_le ((h1.2 j).trans_eq ?_)⟩
  exact congrArg₂ (fun s s' => B * s * Real.exp (-N * s')) e1.symm (e2 j).symm
end AutomorphicCohomology.UnitaryWeightGrading
end
end
