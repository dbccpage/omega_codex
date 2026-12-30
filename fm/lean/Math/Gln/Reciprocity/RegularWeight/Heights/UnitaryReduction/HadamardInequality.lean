import Gln.Reciprocity.RegularWeight.Heights.UnitaryReduction.CellsAndHeights
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Reciprocity.RegularWeight.Analysis.HermitianMatrices.MatrixInequalities
import Gln.Functoriality.SmallRank.Heights.UnitaryU22.ProductFormula
import Gln.Functoriality.SmallRank.RealGroups.JacquetIntegrals.HadamardInequality
import Gln.Reciprocity.RegularWeight.Lattices.GeometryOfNumbers.LocalisedLattice
section
open NumberField Matrix
open scoped ComplexOrder
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (finiteLatticeHeight)
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryCusps.UnitarySymmetricSpace₂.HadamardSmallHeight

theorem hadamard_det_sq_le_prod {n : ℕ} (N : Matrix (Fin n) (Fin n) ℂ) : ‖N.det‖ ^ 2 ≤ ∏ j, ∑ i, ‖N i j‖ ^ 2 := by
  set s : Fin n → ℝ := fun j => ∑ i, ‖N i j‖ ^ 2 with hs
  have s0 : ∀ j, 0 ≤ s j := fun j => Finset.sum_nonneg fun i _ => by positivity
  by_cases h : ∃ j, s j = 0
  · obtain ⟨j, hj⟩ := h
    have hc : ∀ i, N i j = 0 := fun i => by
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).1 hj i (Finset.mem_univ _)
      simpa using this
    rw [det_eq_zero_of_column_eq_zero j hc, norm_zero, zero_pow two_ne_zero]
    exact Finset.prod_nonneg fun j _ => s0 j
  push Not at h
  have sp : ∀ j, 0 < s j := fun j => lt_of_le_of_ne (s0 j) (h j).symm
  set c : Fin n → ℝ := fun j => (Real.sqrt (s j))⁻¹ with hcdef
  have key := ArchimedeanWhittakerTheory.Jac.had (N * diagonal fun j => (c j : ℂ))ᵀ fun r => by
    have e : ∀ i, ‖(N * diagonal fun j => (c j : ℂ))ᵀ r i‖ ^ 2 = c r ^ 2 * ‖N i r‖ ^ 2 := fun i => by
      rw [transpose_apply, mul_diagonal, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]; ring
    rw [Finset.sum_congr rfl fun i _ => e i, ← Finset.mul_sum]
    show c r ^ 2 * s r ≤ 1
    rw [hcdef, inv_pow, Real.sq_sqrt (s0 r), inv_mul_cancel₀ (sp r).ne']
  rw [det_transpose, det_mul, det_diagonal, norm_mul, norm_prod] at key
  have hc' : ∀ j, ‖((c j : ℝ) : ℂ)‖ = (Real.sqrt (s j))⁻¹ := fun j => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (Real.sqrt_pos.2 (sp j)))]
  simp only [hc'] at key
  rw [Finset.prod_inv_distrib, ← div_eq_mul_inv,
    div_le_one (Finset.prod_pos fun j _ => Real.sqrt_pos.2 (sp j))] at key
  calc ‖N.det‖ ^ 2 ≤ (∏ j, Real.sqrt (s j)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) key 2
    _ = ∏ j, s j := by
      rw [← Finset.prod_pow]; exact Finset.prod_congr rfl fun j _ => Real.sq_sqrt (s0 j)

theorem hadamard_posSemidef_det_le_prod {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℂ} (hQ : Q.PosSemidef) (V : Matrix (Fin n) (Fin n) ℂ) :
    ‖Q.det‖ * ‖V.det‖ ^ 2 ≤ ∏ j, (star (fun i => V i j) ⬝ᵥ (Q *ᵥ fun i => V i j)).re := by
  obtain ⟨C, rfl⟩ := UnitaryCusps.ComplexMatrixInequalities.exists_fact hQ
  have e : ∀ j, (star (fun i => V i j) ⬝ᵥ ((Cᴴ * C) *ᵥ fun i => V i j)).re = ∑ i, ‖(C * V) i j‖ ^ 2 :=
    fun j => by
      rw [← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec, UnitaryCusps.ComplexMatrixInequalities.quad_self, Complex.ofReal_re]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [mulVec, dotProduct, Matrix.mul_apply]
  rw [Finset.prod_congr rfl fun j _ => e j]
  have h := hadamard_det_sq_le_prod (C * V)
  rw [det_mul, norm_mul] at h
  calc _ = (‖C.det‖ * ‖V.det‖) ^ 2 := by rw [det_mul, det_conjTranspose, norm_mul, norm_star]; ring
    _ ≤ _ := h

theorem fin_le_prod {α κ : Type} [Fintype κ] (f : α → ℝ) (a : κ → α → ℝ) (h0 : ∀ u, 0 ≤ f u)
    (hle : ∀ u, f u ≤ ∏ j, a j u) (hf : (Function.mulSupport f).Finite)
    (ha : ∀ j, (Function.mulSupport (a j)).Finite) : ∏ᶠ u, f u ≤ ∏ j, ∏ᶠ u, a j u := by
  classical
  set s := (hf.union (Set.finite_iUnion ha)).toFinset
  have hs : ∀ j, Function.mulSupport (a j) ⊆ s := fun j u hu => by
    rw [Set.Finite.coe_toFinset]; exact Or.inr (Set.mem_iUnion.2 ⟨j, hu⟩)
  rw [finprod_eq_prod_of_mulSupport_subset f (s := s) (fun u hu => by rw [Set.Finite.coe_toFinset]; exact Or.inl hu),
    Finset.prod_congr rfl fun j _ => finprod_eq_prod_of_mulSupport_subset (a j) (hs j), Finset.prod_comm]
  exact Finset.prod_le_prod₀ (fun u _ => h0 u) fun u _ => hle u

section fin
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem norm_det_le_prod_finitePlaceMaxNorm {ι : Type} [Fintype ι] [DecidableEq ι] (u : Pl E) (M : Matrix ι ι (Fv E u)) :
    ‖M.det‖ ≤ ∏ j, ArithmeticGroupCohomology.finitePlaceMaxNorm u fun i => M i j := by
  rw [det_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (Finset.prod_nonneg fun j _ => ArithmeticGroupCohomology.LatticeHeightProductFormula.finitePlaceMaxNorm_nonneg _ _) fun σ _ => ?_
  have h1 : ‖(Equiv.Perm.sign σ) • ∏ i, M (σ i) i‖ = ‖∏ i, M (σ i) i‖ := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [h1, norm_prod]
  exact Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => ArithmeticGroupCohomology.LatticeHeightProductFormula.le_finitePlaceMaxNorm u (fun k => M k i) (σ i)

theorem finite_det_le_prod_finiteLatticeHeight {ι : Type} [Fintype ι] [DecidableEq ι] (g : GL ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) (V : GL ι E)
    (hv : ∀ j, (fun i => V.val i j) ≠ 0) : detF (g⁻¹ * rationalToFiniteAdelic V) ≤ ∏ j, finiteLatticeHeight g fun i => V.val i j := by
  unfold detF
  simp only [ArithmeticGroupCohomology.LatticeHeightProductFormula.finiteLatticeHeight_eq]
  refine fin_le_prod _ _ (fun u => NNReal.coe_nonneg _) (fun u => ?_) ?_ fun j => ArithmeticGroupCohomology.LatticeHeightProductFormula.fin_supp g (hv j)
  · rw [ArithmeticGroupCohomology.LatticeHeightProductFormula.absF_eq_norm, RingHom.map_det]
    refine (norm_det_le_prod_finitePlaceMaxNorm u _).trans (le_of_eq (Finset.prod_congr rfl fun j _ => congrArg _ (funext fun i => ?_)))
    simp [ArithmeticGroupCohomology.LatticeHeightProductFormula.localTranslatedVector, RingHom.mapMatrix_apply, Matrix.mul_apply, mulVec, dotProduct, rationalToFiniteAdelic]
  · have := ArithmeticGroupCohomology.LatticeHeightProductFormula.finite_mulSupport_norm_ev_unit (Matrix.GeneralLinearGroup.det (g⁻¹ * rationalToFiniteAdelic V))
    simpa [ArithmeticGroupCohomology.LatticeHeightProductFormula.absF_eq_norm] using this
end fin
end UnitaryCusps.UnitarySymmetricSpace₂.HadamardSmallHeight
end
end
section
open NumberField Matrix Module
open scoped ComplexOrder
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (GLa finiteLatticeHeight atC)
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryCusps.UnitarySymmetricSpace₂.HadamardSmallHeight

theorem smallG_of (h : HtAll) : SmallG := by
  intro E _ _ _ N Q g hN hspan
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  obtain ⟨H1, H2, -, -, -, -, H7, H8, -⟩ := h E (Fin (n + 1))
  obtain ⟨b, hbS, hbspan, hbli⟩ := exists_linearIndependent E {v : Fin (n + 1) → E | normalizedHeightGL Q g v < 1}
  rw [hspan] at hbspan
  let B := Basis.mk hbli (by rw [Subtype.range_coe, hbspan])
  let e : b ≃ Fin (n + 1) := B.indexEquiv (Pi.basisFun E (Fin (n + 1)))
  set v : Fin (n + 1) → Fin (n + 1) → E := fun j => (e.symm j : Fin (n + 1) → E) with hvdef
  have hvS : ∀ j, normalizedHeightGL Q g (v j) < 1 := fun j => hbS (e.symm j).2
  have hli : LinearIndependent E v := hbli.comp e.symm e.symm.injective
  have hv0 : ∀ j, v j ≠ 0 := fun j => hli.ne_zero j
  have hVu : IsUnit (Matrix.of fun i j => v j i) := Matrix.linearIndependent_cols_iff_isUnit.1 hli
  set V : GL (Fin (n + 1)) E := hVu.unit with hVdef
  have hA : ∀ j, 0 < archimedeanHeight Q.1 (v j) := fun j => H1 Q.1 (v j) Q.2.1 (hv0 j)
  have hF : ∀ j, 0 < finiteLatticeHeight g (v j) := fun j => H2 g (v j) (hv0 j)
  have hd : 0 < detF g := (H7 g g).1
  have arch : archimedeanDetNormSq V ≤ ∏ j, archimedeanHeight Q.1 (v j) := by
    unfold archimedeanHeight archimedeanDetNormSq
    rw [Finset.prod_comm]
    calc ∏ w, ‖(atC w V).val.det‖ ^ 2 = (∏ w, ‖(Q.1 w).det‖) * ∏ w, ‖(atC w V).val.det‖ ^ 2 := by
          rw [← norm_prod, Q.2.2, norm_one, one_mul]
      _ = ∏ w, ‖(Q.1 w).det‖ * ‖(atC w V).val.det‖ ^ 2 := by rw [Finset.prod_mul_distrib]
      _ ≤ _ := Finset.prod_le_prod₀ (fun w _ => by positivity) fun w _ => hadamard_posSemidef_det_le_prod (Q.2.1 w).posSemidef _
  have fin : detF g⁻¹ * detF (rationalToFiniteAdelic V) ≤ ∏ j, finiteLatticeHeight g (v j) := by
    rw [← (H7 g⁻¹ (rationalToFiniteAdelic V)).2]
    exact finite_det_le_prod_finiteLatticeHeight g V (fun j => hv0 j)
  have d1 : detF (1 : GL (Fin (n + 1)) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) = 1 := by
    have e1 := (H7 1 1).2
    rw [mul_one] at e1
    exact mul_left_cancel₀ (H7 1 1).1.ne' (e1.symm.trans (mul_one _).symm)
  have dinv : detF g * detF g⁻¹ = 1 := by rw [← (H7 g g⁻¹).2, mul_inv_cancel, d1]
  have h8 := H8 V
  have prod_eq : ∏ j, normalizedHeightGL Q g (v j) = (∏ j, archimedeanHeight Q.1 (v j)) * (∏ j, finiteLatticeHeight g (v j)) * detF g := by
    simp only [normalizedHeightGL, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    exact Real.rpow_inv_natCast_pow hd.le (Nat.succ_ne_zero n)
  have ge : 1 ≤ ∏ j, normalizedHeightGL Q g (v j) := by
    rw [prod_eq]
    calc (1 : ℝ) = archimedeanDetNormSq V * (detF g⁻¹ * detF (rationalToFiniteAdelic V)) * detF g := by
          linear_combination (-(detF g * detF g⁻¹)) * h8 - dinv
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul arch fin
          (mul_nonneg (H7 g⁻¹ g).1.le (H7 (rationalToFiniteAdelic V) g).1.le) (Finset.prod_nonneg fun j _ => (hA j).le)) hd.le
  have h0 : ∀ j, 0 ≤ normalizedHeightGL Q g (v j) := fun j =>
    (mul_pos (mul_pos (hA j) (hF j)) (Real.rpow_pos_of_pos hd _)).le
  have lt : ∏ j, normalizedHeightGL Q g (v j) < 1 := by
    rw [Fin.prod_univ_succ]
    calc _ ≤ normalizedHeightGL Q g (v 0) :=
          mul_le_of_le_one_right (h0 0) (Finset.prod_le_one₀ (fun j _ => h0 _) fun j _ => (hvS _).le)
      _ < 1 := hvS 0
  linarith
end UnitaryCusps.UnitarySymmetricSpace₂.HadamardSmallHeight
end
end
section
open NumberField Matrix
open scoped ComplexOrder
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (finiteLatticeHeight finitePlaceMaxNorm)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUq UUa)
open IntegralDuality (standardHermitianForm)
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryCusps.UnitarySymmetricSpace₂.HadamardSmallHeight
open ArithmeticGroupCohomology.LatticeHeightProductFormula (matrixQuadraticForm cauchyS vectorAtComplexPlace)

def splitHermitianForm {A : Type} [CommRing A] [StarRing A] {n : ℕ} (v v' : UnitaryLift.EvenUnitaryIndex n → A) : A := star v ⬝ᵥ (UnitaryLift.EvenFormMatrix n A *ᵥ v')

theorem splitHermitianForm_eq_sum {A : Type} [CommRing A] [StarRing A] {n : ℕ} (v v' : UnitaryLift.EvenUnitaryIndex n → A) :
    splitHermitianForm v v' = ∑ i, (star (v (.inl i)) * v' (.inr i) + star (v (.inr i)) * v' (.inl i)) := by
  simp [splitHermitianForm, UnitaryLift.EvenFormMatrix, dotProduct, mulVec, Fintype.sum_sum_type, Matrix.one_apply, Finset.sum_add_distrib]

theorem map_hS {A B : Type} [CommRing A] [StarRing A] [CommRing B] [StarRing B] {n : ℕ} (f : A →+* B)
    (hf : ∀ x, f (star x) = star (f x)) (v v' : UnitaryLift.EvenUnitaryIndex n → A) :
    f (splitHermitianForm v v') = splitHermitianForm (fun i => f (v i)) (fun i => f (v' i)) := by
  rw [splitHermitianForm_eq_sum, splitHermitianForm_eq_sum]; simp only [map_sum, map_add, map_mul, hf]

theorem bound_S {n : ℕ} (Q : Matrix (UnitaryLift.EvenUnitaryIndex n) (UnitaryLift.EvenUnitaryIndex n) ℂ) (hQ : Q.PosDef) (hSQ : Q * UnitaryLift.EvenFormMatrix n ℂ * Q = UnitaryLift.EvenFormMatrix n ℂ)
    (a b : UnitaryLift.EvenUnitaryIndex n → ℂ) : ‖splitHermitianForm a b‖ ^ 2 ≤ matrixQuadraticForm Q a * matrixQuadraticForm Q b := by
  have hH : Qᴴ = Q := hQ.isHermitian
  have e1 : splitHermitianForm a b = star a ⬝ᵥ (Q *ᵥ ((UnitaryLift.EvenFormMatrix n ℂ * Q) *ᵥ b)) := by
    rw [splitHermitianForm, mulVec_mulVec, ← Matrix.mul_assoc, hSQ]
  have sdot : ∀ (M : Matrix (UnitaryLift.EvenUnitaryIndex n) (UnitaryLift.EvenUnitaryIndex n) ℂ) (x z : UnitaryLift.EvenUnitaryIndex n → ℂ),
      star (M *ᵥ x) ⬝ᵥ z = star x ⬝ᵥ (Mᴴ *ᵥ z) := fun M x z => by
    rw [star_mulVec, ← dotProduct_mulVec]
  have h5 : (UnitaryLift.EvenFormMatrix n ℂ * Q)ᴴ * (Q * (UnitaryLift.EvenFormMatrix n ℂ * Q)) = Q := by
    rw [conjTranspose_mul, hH, UnitaryLift.evenFormMatrix_conjTranspose, ← Matrix.mul_assoc, hSQ, ← Matrix.mul_assoc, UnitaryLift.evenFormMatrix_mul_self, Matrix.one_mul]
  have e2 : matrixQuadraticForm Q ((UnitaryLift.EvenFormMatrix n ℂ * Q) *ᵥ b) = matrixQuadraticForm Q b := by
    unfold matrixQuadraticForm
    rw [sdot, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, h5]
  rw [e1, ← e2]
  exact cauchyS Q hQ a _

theorem hS_inv {A : Type} [CommRing A] [StarRing A] {n : ℕ} (g : UnitaryLift.EvenUnitaryGroup n A) (x y : UnitaryLift.EvenUnitaryIndex n → A) :
    splitHermitianForm (UnitaryLift.mat g *ᵥ x) (UnitaryLift.mat g *ᵥ y) = splitHermitianForm x y := by
  set M := UnitaryLift.mat g
  have hg : M * UnitaryLift.EvenFormMatrix n A * Mᴴ = UnitaryLift.EvenFormMatrix n A := g.2
  have h1 : M * (UnitaryLift.EvenFormMatrix n A * Mᴴ * UnitaryLift.EvenFormMatrix n A) = 1 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hg, UnitaryLift.evenFormMatrix_mul_self]
  have h2 : UnitaryLift.EvenFormMatrix n A * Mᴴ * UnitaryLift.EvenFormMatrix n A * M = 1 := _root_.mul_eq_one_comm.1 h1
  have h3 : Mᴴ * UnitaryLift.EvenFormMatrix n A * M = UnitaryLift.EvenFormMatrix n A := by
    calc Mᴴ * UnitaryLift.EvenFormMatrix n A * M = (UnitaryLift.EvenFormMatrix n A * UnitaryLift.EvenFormMatrix n A) * (Mᴴ * UnitaryLift.EvenFormMatrix n A * M) := by rw [UnitaryLift.evenFormMatrix_mul_self, Matrix.one_mul]
      _ = UnitaryLift.EvenFormMatrix n A * (UnitaryLift.EvenFormMatrix n A * Mᴴ * UnitaryLift.EvenFormMatrix n A * M) := by simp only [Matrix.mul_assoc]
      _ = UnitaryLift.EvenFormMatrix n A := by rw [h2, Matrix.mul_one]
  unfold splitHermitianForm
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, h3]

section cm
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem loc_hS {n : ℕ} (a b : UnitaryLift.EvenUnitaryIndex n → AutomorphicRepresentationsGL.FiniteAdeles₄ E) (u : Pl E) :
    ‖AutomorphicRepresentationsGL.ev u (splitHermitianForm a b)‖ ≤ finitePlaceMaxNorm (UnitaryLift.cP u) (fun i => AutomorphicRepresentationsGL.ev (UnitaryLift.cP u) (a i)) * finitePlaceMaxNorm u (fun i => AutomorphicRepresentationsGL.ev u (b i)) := by
  have hC : 0 ≤ finitePlaceMaxNorm (UnitaryLift.cP u) (fun i => AutomorphicRepresentationsGL.ev (UnitaryLift.cP u) (a i)) * finitePlaceMaxNorm u (fun i => AutomorphicRepresentationsGL.ev u (b i)) :=
    mul_nonneg (ArithmeticGroupCohomology.LatticeHeightProductFormula.finitePlaceMaxNorm_nonneg _ _) (ArithmeticGroupCohomology.LatticeHeightProductFormula.finitePlaceMaxNorm_nonneg _ _)
  have t : ∀ i j, ‖AutomorphicRepresentationsGL.ev u (star (a i) * b j)‖ ≤
      finitePlaceMaxNorm (UnitaryLift.cP u) (fun i => AutomorphicRepresentationsGL.ev (UnitaryLift.cP u) (a i)) * finitePlaceMaxNorm u (fun i => AutomorphicRepresentationsGL.ev u (b i)) := fun i j => by
    rw [map_mul, norm_mul, ArithmeticGroupCohomology.LatticeHeightProductFormula.norm_star]
    exact mul_le_mul (ArithmeticGroupCohomology.LatticeHeightProductFormula.le_finitePlaceMaxNorm _ (fun i => AutomorphicRepresentationsGL.ev (UnitaryLift.cP u) (a i)) i)
      (ArithmeticGroupCohomology.LatticeHeightProductFormula.le_finitePlaceMaxNorm u (fun i => AutomorphicRepresentationsGL.ev u (b i)) j) (norm_nonneg _) (ArithmeticGroupCohomology.LatticeHeightProductFormula.finitePlaceMaxNorm_nonneg _ _)
  rw [splitHermitianForm_eq_sum, map_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC fun i _ => ?_
  rw [map_add]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (t _ _) (t _ _))

theorem archimedeanHeight_eq_prod_qform [Rank] (Q : MajorantCell E) (v : UnitaryLift.EvenUnitaryIndex Rank.r → E) : archimedeanHeight Q.1 v = ∏ w, matrixQuadraticForm (Q.1 w) (vectorAtComplexPlace w v) := rfl

theorem archimedeanHeight_posU [Rank] (Q : MajorantCell E) {v : UnitaryLift.EvenUnitaryIndex Rank.r → E} (hv : v ≠ 0) : 0 < archimedeanHeight Q.1 v := by
  rw [archimedeanHeight_eq_prod_qform]; exact Finset.prod_pos fun w _ => ArithmeticGroupCohomology.LatticeHeightProductFormula.matrixQuadraticForm_pos (Q.2 w).1 (ArithmeticGroupCohomology.LatticeHeightProductFormula.vectorAtComplexPlace_ne_zero w hv)

theorem arch_S [Rank] (Q : MajorantCell E) (v v' : UnitaryLift.EvenUnitaryIndex Rank.r → E) :
    ∏ w, ‖AutomorphicRepresentationsGL.coE w (standardHermitianForm v v')‖ ^ 2 ≤ archimedeanHeight Q.1 v * archimedeanHeight Q.1 v' := by
  rw [archimedeanHeight_eq_prod_qform, archimedeanHeight_eq_prod_qform, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun w _ => by positivity) fun w _ => ?_
  have e : AutomorphicRepresentationsGL.coE w (standardHermitianForm v v') = splitHermitianForm (vectorAtComplexPlace w v) (vectorAtComplexPlace w v') := map_hS (AutomorphicRepresentationsGL.coE w) (ArithmeticGroupCohomology.LatticeHeightProductFormula.coE_star w) v v'
  rw [e]; exact bound_S _ (Q.2 w).1 (Q.2 w).2 _ _

theorem finprod_norm_herm_le_finiteLatticeHeight_mul [Rank] (g : UUa E) {v v' : UnitaryLift.EvenUnitaryIndex Rank.r → E} (hv : v ≠ 0) (hv' : v' ≠ 0) (h0 : standardHermitianForm v v' ≠ 0) :
    ∏ᶠ u : Pl E, ‖algebraMap E (Fv E u) (standardHermitianForm v v')‖ ≤ finiteLatticeHeight g.1 v * finiteLatticeHeight g.1 v' := by
  have hx : ∀ u, ‖algebraMap E (Fv E u) (standardHermitianForm v v')‖ ≤
      finitePlaceMaxNorm (ArithmeticGroupCohomology.LatticeHeightProductFormula.cPerm u) (ArithmeticGroupCohomology.LatticeHeightProductFormula.localTranslatedVector g.1 v (ArithmeticGroupCohomology.LatticeHeightProductFormula.cPerm u)) * finitePlaceMaxNorm u (ArithmeticGroupCohomology.LatticeHeightProductFormula.localTranslatedVector g.1 v' u) := fun u => by
    have e : algebraMap E (Fv E u) (standardHermitianForm v v') = AutomorphicRepresentationsGL.ev u (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (splitHermitianForm v v')) := rfl
    rw [e, map_hS _ (ArithmeticGroupCohomology.alg_star E) v v', ← hS_inv g⁻¹]
    exact loc_hS _ _ u
  have hA : finiteLatticeHeight g.1 v = ∏ᶠ u, finitePlaceMaxNorm (ArithmeticGroupCohomology.LatticeHeightProductFormula.cPerm u) (ArithmeticGroupCohomology.LatticeHeightProductFormula.localTranslatedVector g.1 v (ArithmeticGroupCohomology.LatticeHeightProductFormula.cPerm u)) := by
    rw [ArithmeticGroupCohomology.LatticeHeightProductFormula.finiteLatticeHeight_eq]
    exact (finprod_comp_equiv ArithmeticGroupCohomology.LatticeHeightProductFormula.cPerm (f := fun u => finitePlaceMaxNorm u (ArithmeticGroupCohomology.LatticeHeightProductFormula.localTranslatedVector g.1 v u))).symm
  rw [hA, ArithmeticGroupCohomology.LatticeHeightProductFormula.finiteLatticeHeight_eq]
  refine ArithmeticGroupCohomology.LatticeHeightProductFormula.fin_le2 _ _ _ (fun u => norm_nonneg _) hx ?_ ?_ (ArithmeticGroupCohomology.LatticeHeightProductFormula.fin_supp g.1 hv')
  · exact ArithmeticGroupCohomology.LatticeHeightProductFormula.fin_c h0
  · exact (ArithmeticGroupCohomology.LatticeHeightProductFormula.fin_supp g.1 hv).preimage (f := ArithmeticGroupCohomology.LatticeHeightProductFormula.cPerm) ArithmeticGroupCohomology.LatticeHeightProductFormula.cPerm.injective.injOn

theorem short_vectors_orthogonal [Rank] (Q : MajorantCell E) (g : UUa E) (v v' : UnitaryLift.EvenUnitaryIndex Rank.r → E) (h1 : archimedeanHeight Q.1 v * finiteLatticeHeight g.1 v < 1)
    (h2 : archimedeanHeight Q.1 v' * finiteLatticeHeight g.1 v' < 1) : standardHermitianForm v v' = 0 := by
  by_contra hx
  have hv : v ≠ 0 := by rintro rfl; apply hx; simp [standardHermitianForm]
  have hv' : v' ≠ 0 := by rintro rfl; apply hx; simp [standardHermitianForm]
  have e := ArithmeticGroupCohomology.LatticeHeightProductFormula.fin_of_ne hx
  have hF := finprod_norm_herm_le_finiteLatticeHeight_mul g hv hv' hx
  have hR := arch_S Q v v'
  have hR0 : 0 ≤ ∏ w : AutomorphicRepresentationsGL.CP E, ‖AutomorphicRepresentationsGL.coE w (standardHermitianForm v v')‖ ^ 2 := by positivity
  have a0 : 0 ≤ archimedeanHeight Q.1 v * finiteLatticeHeight g.1 v := mul_nonneg (archimedeanHeight_posU Q hv).le (ArithmeticGroupCohomology.LatticeHeightProductFormula.finiteLatticeHeight_nonneg _ _)
  have key : 1 ≤ (archimedeanHeight Q.1 v * finiteLatticeHeight g.1 v) * (archimedeanHeight Q.1 v' * finiteLatticeHeight g.1 v') := by
    rw [← e]
    calc _ ≤ (finiteLatticeHeight g.1 v * finiteLatticeHeight g.1 v') * (archimedeanHeight Q.1 v * archimedeanHeight Q.1 v') :=
          mul_le_mul hF hR hR0 (mul_nonneg (ArithmeticGroupCohomology.LatticeHeightProductFormula.finiteLatticeHeight_nonneg _ _) (ArithmeticGroupCohomology.LatticeHeightProductFormula.finiteLatticeHeight_nonneg _ _))
      _ = _ := by ring
  have := mul_lt_one_of_nonneg_of_lt_one_left a0 h1 h2.le
  linarith

theorem uni_inv [Rank] {g : GL (UnitaryLift.EvenUnitaryIndex Rank.r) E} (hg : UnitaryCusps.IsUni g) :
    (g⁻¹).val * UnitaryLift.EvenFormMatrix Rank.r E * ((g⁻¹).val)ᴴ = UnitaryLift.EvenFormMatrix Rank.r E := by
  set G := g.val
  set M := (g⁻¹).val
  set S := UnitaryLift.EvenFormMatrix Rank.r E
  have h : Gᴴ * S * G = S := hg
  have hGM : G * M = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hS2 : S * S = 1 := UnitaryLift.evenFormMatrix_mul_self
  have hSs : Sᴴ = S := UnitaryLift.evenFormMatrix_conjTranspose
  have hM : M = S * Gᴴ * S := by
    calc M = (S * (Gᴴ * S * G)) * M := by rw [h, hS2, Matrix.one_mul]
      _ = S * Gᴴ * S * (G * M) := by simp only [Matrix.mul_assoc]
      _ = S * Gᴴ * S := by rw [hGM, Matrix.mul_one]
  rw [hM, conjTranspose_mul, conjTranspose_mul, hSs, conjTranspose_conjTranspose]
  calc S * Gᴴ * S * S * (S * (G * S)) = S * (Gᴴ * (S * S) * S * G) * S := by simp only [Matrix.mul_assoc]
    _ = S * (Gᴴ * S * G) * S := by rw [hS2, Matrix.mul_one]
    _ = S := by rw [h, hS2, Matrix.one_mul]

theorem witt_isotropic_mem_standard_lagrangian [Rank] (W : Submodule E (UnitaryLift.EvenUnitaryIndex Rank.r → E)) (hW : ∀ v ∈ W, ∀ v' ∈ W, standardHermitianForm v v' = 0) :
    ∃ γ : UUq E, ∀ v ∈ W, ∀ i, (UnitaryLift.mat γ *ᵥ v) (Sum.inr i) = 0 := by
  rcases Nat.eq_zero_or_pos Rank.r with h0 | hpos
  · exact ⟨1, fun v _ i => by have := i.2; omega⟩
  obtain ⟨M, hWM, hM, hr⟩ := UnitaryCusps.UnitaryDualFamily.exists_lagrangian_ge W hW
  set c : Fin Rank.r := ⟨Rank.r - 1, by omega⟩
  obtain ⟨g, hg, hc⟩ := UnitaryCusps.wittIsotropicSubspaceIsCusp_holds (F := E) c M (by rw [hr]; show Rank.r = Rank.r - 1 + 1; omega) hM
  have hstd : UnitaryCusps.standardIsotropicSubspace E c ≤ UnitaryCusps.UnitaryDualFamily.firstBlockSubmodule₂ := Submodule.span_le.2 (by
    rintro _ ⟨j, -, rfl⟩
    exact UnitaryCusps.UnitaryDualFamily.mem_lagS_iff_inr_eq_zero.2 fun k => by simp)
  refine ⟨⟨g⁻¹, uni_inv hg⟩, fun v hv i => ?_⟩
  have hvM : v ∈ UnitaryCusps.cuspSubspace g c := hc ▸ hWM hv
  obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.1 hvM
  show ((g⁻¹).val *ᵥ (g.val *ᵥ x)) (Sum.inr i) = 0
  rw [mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec]
  exact UnitaryCusps.UnitaryDualFamily.mem_lagS_iff_inr_eq_zero.1 (hstd hx) i

theorem smallU_of : SmallU := by
  intro _ E _ _ _
  exact ⟨fun Q g v v' h1 h2 => short_vectors_orthogonal Q g v v' h1 h2, fun W hW => witt_isotropic_mem_standard_lagrangian W hW⟩
end cm
end UnitaryCusps.UnitarySymmetricSpace₂.HadamardSmallHeight
end
end
section
set_option linter.unusedVariables false
namespace UnitaryCusps.UnitarySymmetricSpace₂

theorem smallG (h : HtAll) : SmallG := HadamardSmallHeight.smallG_of h

theorem smallU (h : HtAll) : SmallU := HadamardSmallHeight.smallU_of

end UnitaryCusps.UnitarySymmetricSpace₂
end
