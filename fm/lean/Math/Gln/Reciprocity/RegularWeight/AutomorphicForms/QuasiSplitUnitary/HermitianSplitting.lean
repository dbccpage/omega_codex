import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.GroupCohomology.TwistedComplex
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryDefinitions.ConjugatePlace
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.HeckeSystem
import Gln.Reciprocity.RegularWeight.Statements.ArithmeticCohomology.FormalProperties
import Gln.Reciprocity.RegularWeight.Statements.ArithmeticCohomology.GeometricData
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DeRhamCohomology.Defs
section
open IwahoriModel (Rank)
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField Matrix IsDedekindDomain
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (EvenUnitaryIndex EvenFormMatrix cP orb chosenPlaceAbove₂ cL conjPlace_conjPlace₆)
open UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology.IntegralHermitianFactorization
variable [Rank]
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
def sel (u : Pl E) : Pl E := (chosenPlaceAbove₂ (orb u)).1
theorem orbit_conjPlace (u : Pl E) : orb (cP u) = orb u :=
  Subtype.ext (by simp only [orb, conjPlace_conjPlace₆]; exact Finset.pair_comm _ _)
theorem selectedPlace_conjPlace (u : Pl E) : sel (cP u) = sel u := by rw [sel, sel, orbit_conjPlace]
theorem selectedPlace_eq_or_eq_conjPlace (u : Pl E) : sel u = u ∨ sel u = cP u := by
  have h : sel u ∈ ({u, cP u} : Finset (Pl E)) := (chosenPlaceAbove₂ (orb u)).2
  simpa using h
theorem star_ev {w u : Pl E} (h : cP w = u) (x : AutomorphicRepresentationsGL.FiniteAdeles₄ E) : AutomorphicRepresentationsGL.ev u (star x) = cL h (AutomorphicRepresentationsGL.ev w x) :=
  DefiniteUnitaryGroup.c_apply (UnitaryLift.cA E) h x
theorem cL_alg {w u : Pl E} (h : cP w = u) (x : E) :
    cL h (AutomorphicRepresentationsGL.ev w (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) x)) = AutomorphicRepresentationsGL.ev u (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (star x)) := by
  rw [← star_ev h, ArithmeticGroupCohomology.alg_star]
theorem ex_t (hU : UnitaryLift.Unr E) (u : Pl E) (h : cP u = u) : ∃ x : E, star x + x = 1 ∧ u.valuation E x ≤ 1 := by
  obtain ⟨b, hb⟩ := hU u h
  have h0 : star (b : E) - b ≠ 0 := fun e => by rw [e, map_zero] at hb; exact zero_ne_one hb
  have hs : star (star (b : E) - b) = -(star (b : E) - b) := by simp
  refine ⟨-((b : E) / (star (b : E) - b)), ?_, ?_⟩
  · rw [star_neg, star_div₀, hs]
    field_simp
    ring
  · rw [Valuation.map_neg, map_div₀, hb, div_one]
    exact HeightOneSpectrum.valuation_le_one u b
theorem nrm_alg (u : Pl E) (x : E) (h : u.valuation E x ≤ 1) : ‖AutomorphicRepresentationsGL.ev u (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) x)‖ ≤ 1 := by
  rw [Valued.toNormedField.norm_le_one_iff]
  show Valued.v (x : u.adicCompletion E) ≤ 1
  rwa [HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
def tE (hU : UnitaryLift.Unr E) (u : Pl E) : E := if h : cP u = u then (ex_t hU u h).choose else 0
theorem traceOne_global_spec (hU : UnitaryLift.Unr E) {u : Pl E} (h : cP u = u) : star (tE hU u) + tE hU u = 1 ∧ u.valuation E (tE hU u) ≤ 1 := by
  rw [tE, dif_pos h]; exact (ex_t hU u h).choose_spec
def traceOneLocal (hU : UnitaryLift.Unr E) (u : Pl E) : Fv E u :=
  if cP u = u then AutomorphicRepresentationsGL.ev u (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (tE hU u)) else if u = sel u then 1 else 0
theorem norm_traceOne_local_le_one (hU : UnitaryLift.Unr E) (u : Pl E) : ‖traceOneLocal hU u‖ ≤ 1 := by
  rw [traceOneLocal]; split_ifs with h h'
  · exact nrm_alg u _ (traceOne_global_spec hU h).2
  · simp
  · simp
def tA (hU : UnitaryLift.Unr E) : AutomorphicRepresentationsGL.FiniteAdeles₄ E := AutomorphicRepresentationsGL.FiniteAdeles₄.mk' (traceOneLocal hU) (.of_forall (norm_traceOne_local_le_one hU))
theorem conj_add_traceOne_local (hU : UnitaryLift.Unr E) {w u : Pl E} (h : cP w = u) : cL h (traceOneLocal hU w) + traceOneLocal hU u = 1 := by
  by_cases i : cP w = w
  · obtain rfl : w = u := i.symm.trans h
    have e1 : traceOneLocal hU w = AutomorphicRepresentationsGL.ev w (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (tE hU w)) := if_pos i
    rw [e1, cL_alg, ← map_add, ← map_add, (traceOne_global_spec hU i).1, map_one, map_one]
  · subst h
    have i' : ¬ cP (cP w) = cP w := by rw [conjPlace_conjPlace₆]; exact fun e => i e.symm
    have e1 : traceOneLocal hU w = if w = sel w then 1 else 0 := if_neg i
    have e2 : traceOneLocal hU (cP w) = if cP w = sel w then 1 else 0 := by rw [traceOneLocal, if_neg i', selectedPlace_conjPlace]
    rw [e1, e2]
    rcases selectedPlace_eq_or_eq_conjPlace w with e | e
    · rw [e, if_pos rfl, if_neg i]; simp
    · rw [e, if_neg (fun c => i c.symm), if_pos rfl]; simp
theorem star_add_traceOne_adele (hU : UnitaryLift.Unr E) : star (tA hU) + tA hU = 1 := AutomorphicRepresentationsGL.ext_ev fun u => by
  rw [map_add, star_ev (conjPlace_conjPlace₆ u), map_one]
  exact conj_add_traceOne_local hU (conjPlace_conjPlace₆ u)
theorem traceOne_adele_mem_integers (hU : UnitaryLift.Unr E) : tA hU ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E := norm_traceOne_local_le_one hU
def eL (k : AutomorphicRepresentationsGL.FiniteAdeles₄ E) (u : Pl E) : Fv E u :=
  if cP u = u then AutomorphicRepresentationsGL.ev u k else if u = sel u then -1 else 1
theorem conj_mul_normNegOne_local {k : AutomorphicRepresentationsGL.FiniteAdeles₄ E} (hk : star k * k = -1) {w u : Pl E} (h : cP w = u) : cL h (eL k w) * eL k u = -1 := by
  by_cases i : cP w = w
  · obtain rfl : w = u := i.symm.trans h
    have e1 : eL k w = AutomorphicRepresentationsGL.ev w k := if_pos i
    rw [e1, ← star_ev, ← map_mul, hk, map_neg, map_one]
  · subst h
    have i' : ¬ cP (cP w) = cP w := by rw [conjPlace_conjPlace₆]; exact fun e => i e.symm
    have e1 : eL k w = if w = sel w then -1 else 1 := if_neg i
    have e2 : eL k (cP w) = if cP w = sel w then -1 else 1 := by rw [eL, if_neg i', selectedPlace_conjPlace]
    rw [e1, e2]
    rcases selectedPlace_eq_or_eq_conjPlace w with e | e
    · rw [e, if_pos rfl, if_neg i]; simp
    · rw [e, if_neg (fun c => i c.symm), if_pos rfl]; simp
theorem norm_normNegOne_local_le_one {k : AutomorphicRepresentationsGL.FiniteAdeles₄ E} (hk : star k * k = -1) (u : Pl E) : ‖eL k u‖ ≤ 1 := by
  by_cases i : cP u = u
  · have h := conj_mul_normNegOne_local hk i
    have h2 := congrArg norm h
    rw [norm_mul, UnitaryLift.norm_cL, norm_neg, norm_one] at h2
    nlinarith [norm_nonneg (eL k u)]
  · have e1 : eL k u = if u = sel u then -1 else 1 := if_neg i
    rw [e1]; split_ifs <;> simp
def eA {k : AutomorphicRepresentationsGL.FiniteAdeles₄ E} (hk : star k * k = -1) : AutomorphicRepresentationsGL.FiniteAdeles₄ E := AutomorphicRepresentationsGL.FiniteAdeles₄.mk' (eL k) (.of_forall (norm_normNegOne_local_le_one hk))
theorem star_mul_normNegOne_adele {k : AutomorphicRepresentationsGL.FiniteAdeles₄ E} (hk : star k * k = -1) : star (eA hk) * eA hk = -1 := AutomorphicRepresentationsGL.ext_ev fun u => by
  rw [map_mul, star_ev (conjPlace_conjPlace₆ u), map_neg, map_one]
  exact conj_mul_normNegOne_local hk (conjPlace_conjPlace₆ u)
theorem normNegOne_adele_mem_integers {k : AutomorphicRepresentationsGL.FiniteAdeles₄ E} (hk : star k * k = -1) : eA hk ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E := norm_normNegOne_local_le_one hk
theorem star_O {x : AutomorphicRepresentationsGL.FiniteAdeles₄ E} (h : x ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E) : star x ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E := fun u => by
  rw [star_ev (conjPlace_conjPlace₆ u), UnitaryLift.norm_cL]; exact h _
theorem exists_integral_traceOne_normNegOne (hU : UnitaryLift.Unr E) : ∃ t e : AutomorphicRepresentationsGL.FiniteAdeles₄ E, t ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E ∧ e ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E ∧ star t + t = 1 ∧ star e * e = -1 := by
  obtain ⟨k, hk⟩ := UnitaryTraceFormula.HermitianFormFrame.ex_eps hU
  exact ⟨tA hU, eA hk, traceOne_adele_mem_integers hU, normNegOne_adele_mem_integers hk, star_add_traceOne_adele hU, star_mul_normNegOne_adele hk⟩
section mat
variable {R : Type} [CommRing R] [StarRing R]
def ScalarBlock₂ (a : R) : Matrix (Fin Rank.r) (Fin Rank.r) R := a • 1
theorem scalarBlock_mul (a b : R) : ScalarBlock₂ a * ScalarBlock₂ b = ScalarBlock₂ (a * b) := by simp [ScalarBlock₂, smul_smul, mul_comm]
theorem scalarBlock_add (a b : R) : ScalarBlock₂ a + ScalarBlock₂ b = ScalarBlock₂ (a + b) := by simp [ScalarBlock₂, add_smul]
theorem conjTranspose_scalarBlock (a : R) : (ScalarBlock₂ a)ᴴ = ScalarBlock₂ (star a) := by simp [ScalarBlock₂, conjTranspose_smul]
theorem scalarBlock_one : ScalarBlock₂ (1 : R) = 1 := by simp [ScalarBlock₂]
theorem scalarBlock_zero : ScalarBlock₂ (0 : R) = 0 := by simp [ScalarBlock₂]
def HermitianSplittingMatrix (t e : R) : Matrix (EvenUnitaryIndex Rank.r) (EvenUnitaryIndex Rank.r) R := fromBlocks (ScalarBlock₂ 1) (ScalarBlock₂ (star t)) (ScalarBlock₂ e) (ScalarBlock₂ (-(e * t)))
theorem conjTranspose_mul_hermitianSplittingMatrix {t e : R} (ht : star t + t = 1) (he : star e * e = -1) : (HermitianSplittingMatrix t e)ᴴ * HermitianSplittingMatrix t e = EvenFormMatrix Rank.r R := by
  rw [HermitianSplittingMatrix, fromBlocks_conjTranspose, fromBlocks_multiply]
  simp only [conjTranspose_scalarBlock, scalarBlock_mul, scalarBlock_add, star_one, star_star, star_neg, star_mul']
  have e1 : 1 * 1 + star e * e = (0 : R) := by rw [he]; ring
  have e2 : 1 * star t + star e * -(e * t) = (1 : R) := by linear_combination ht - t * he
  have e3 : t * 1 + -(star e * star t) * e = (1 : R) := by linear_combination ht - star t * he
  have e4 : t * star t + -(star e * star t) * -(e * t) = (0 : R) := by linear_combination t * star t * he
  rw [e1, e2, e3, e4, scalarBlock_zero, scalarBlock_one]
  rfl
def X0 {t e : R} (ht : star t + t = 1) (he : star e * e = -1) : GL (EvenUnitaryIndex Rank.r) R :=
  ⟨HermitianSplittingMatrix t e, EvenFormMatrix Rank.r R * (HermitianSplittingMatrix t e)ᴴ, mul_eq_one_comm.1 (by rw [Matrix.mul_assoc, conjTranspose_mul_hermitianSplittingMatrix ht he, UnitaryLift.evenFormMatrix_mul_self]),
    by rw [Matrix.mul_assoc, conjTranspose_mul_hermitianSplittingMatrix ht he, UnitaryLift.evenFormMatrix_mul_self]⟩
end mat
def R4 (A : Type) [CommRing A] : Matrix (EvenUnitaryIndex Rank.r) (EvenUnitaryIndex Rank.r) A ≃ₐ[A] Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) A :=
  Matrix.reindexAlgEquiv A A IwahoriModel.VH.ix4
theorem conjTranspose_reindexFin {A : Type} [CommRing A] [StarRing A] (M : Matrix (EvenUnitaryIndex Rank.r) (EvenUnitaryIndex Rank.r) A) : (R4 A M)ᴴ = R4 A Mᴴ := by
  simp only [R4, Matrix.reindexAlgEquiv_apply, Matrix.conjTranspose_reindex]
theorem reindexGL_val₂ {A : Type} [CommRing A] (g : GL (EvenUnitaryIndex Rank.r) A) : (IwahoriModel.VH.reindexGL₃ g).val = R4 A g.val := rfl
theorem reindexGL_inv_val {A : Type} [CommRing A] (g : GL (EvenUnitaryIndex Rank.r) A) : ((IwahoriModel.VH.reindexGL₃ g)⁻¹).val = R4 A (g⁻¹).val := rfl
theorem scalarBlock_mem_integers {c : AutomorphicRepresentationsGL.FiniteAdeles₄ E} (h : c ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E) (i j) : ScalarBlock₂ c i j ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E := by
  simp only [ScalarBlock₂, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs
  · simpa using h
  · simpa using (AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E).zero_mem
theorem hermitianSplittingMatrix_mem_integers {t e : AutomorphicRepresentationsGL.FiniteAdeles₄ E} (ht : t ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E) (he : e ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E) (a b) : HermitianSplittingMatrix t e a b ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E := by
  rcases a with a | a <;> rcases b with b | b
  · exact scalarBlock_mem_integers (AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E).one_mem a b
  · exact scalarBlock_mem_integers (star_O ht) a b
  · exact scalarBlock_mem_integers he a b
  · exact scalarBlock_mem_integers ((AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E).neg_mem ((AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E).mul_mem he ht)) a b
theorem hermitianForm_mem_integers (a b) : EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ E) a b ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E := by
  rcases a with a | a <;> rcases b with b | b <;> simp only [EvenFormMatrix, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
    fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.one_apply]
  · exact (AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E).zero_mem
  · split_ifs; exacts [(AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E).one_mem, (AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E).zero_mem]
  · split_ifs; exacts [(AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E).one_mem, (AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E).zero_mem]
  · exact (AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E).zero_mem
theorem Xi_O {t e : AutomorphicRepresentationsGL.FiniteAdeles₄ E} (ht : t ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E) (he : e ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E) (a b) :
    (EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ E) * (HermitianSplittingMatrix t e)ᴴ) a b ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E := by
  rw [Matrix.mul_apply]
  exact (AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E).sum_mem fun c _ => (AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E).mul_mem (hermitianForm_mem_integers a c) (star_O (hermitianSplittingMatrix_mem_integers ht he b c))
theorem ex_x0 (hU : UnitaryLift.Unr E) : ∃ x : GL (Fin (2 * Rank.r)) (AutomorphicRepresentationsGL.FiniteAdeles₄ E), x.valᴴ * x.val = R4 _ (EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) ∧
    ∀ w, SimpleTraceFormula.cp w x ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)) := by
  obtain ⟨t, e, tO, eO, ht, he⟩ := exists_integral_traceOne_normNegOne hU
  refine ⟨IwahoriModel.VH.reindexGL₃ (X0 ht he), ?_, fun w => SymplecticTransfer.mem_integralGLSubgroup.2 ⟨fun i j => ?_, fun i j => ?_⟩⟩
  · rw [reindexGL_val₂, conjTranspose_reindexFin, ← map_mul]
    exact congrArg _ (conjTranspose_mul_hermitianSplittingMatrix ht he)
  · exact hermitianSplittingMatrix_mem_integers tO eO _ _ w
  · exact Xi_O tO eO _ _ w
end AutomorphicCohomology.IntegralHermitianFactorization
end
end
section
open IwahoriModel (Rank)
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (EvenUnitaryIndex EvenFormMatrix)
open UnitaryBaseChange UnitaryBaseChange.MatrixAlgebraFrames
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology.IntegralHermitianFactorization
variable [Rank]
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
def cH : Matrix (EvenUnitaryIndex Rank.r) (EvenUnitaryIndex Rank.r) ℂ := fromBlocks (r2 • 1) (r2 • 1) (r2 • 1) (-(r2 • 1))
theorem diagonalizer_mul_self : cH * cH = 1 := by
  simp only [cH, fromBlocks_multiply, smul_mul_smul_comm, Matrix.one_mul, Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul,
    neg_neg, ← add_smul, ← sub_eq_add_neg, sub_self, zero_smul, r2_sq, one_smul, fromBlocks_one]
theorem conjTranspose_diagonalizer : cHᴴ = cH := by
  simp [cH, fromBlocks_conjTranspose, conjTranspose_smul, r2_star]
def sgH : EvenUnitaryIndex Rank.r → ℤˣ
  | .inl _ => 1
  | .inr _ => -1
theorem diagonalizer_conj_hermitianForm : cH * EvenFormMatrix Rank.r ℂ * cH = diagonal fun a => ((sgH a : ℤ) : ℂ) := by
  have h1 : (fun a : EvenUnitaryIndex Rank.r => ((sgH a : ℤ) : ℂ)) = Sum.elim (fun _ => (1 : ℂ)) (fun _ => -1) := by
    funext a; rcases a with a | a <;> simp [sgH]
  have h2 : (diagonal fun _ : Fin Rank.r => (-1 : ℂ)) = -1 := by rw [← diagonal_one, diagonal_neg]
  rw [h1, ← fromBlocks_diagonal, diagonal_one, h2]
  simp only [cH, UnitaryLift.EvenFormMatrix, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul, Matrix.mul_one,
    smul_zero, zero_add, add_zero, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_neg, Matrix.neg_mul,
    Matrix.mul_neg, ← add_smul, r2_sq, one_smul, add_neg_cancel, neg_add_cancel, ← neg_add]
def cF : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) ℂ := R4 ℂ cH
theorem finDiagonalizer_mul_self : cF * cF = 1 := by rw [cF, ← map_mul, diagonalizer_mul_self, map_one]
theorem conjTranspose_finDiagonalizer : cFᴴ = cF := by rw [cF, conjTranspose_reindexFin, conjTranspose_diagonalizer]
theorem cc (X : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) ℂ) : cF * (cF * X) = X := by rw [← Matrix.mul_assoc, finDiagonalizer_mul_self, Matrix.one_mul]
def sgF (k : Fin (2 * Rank.r)) : ℤˣ := sgH (IwahoriModel.VH.ix4.symm k)
theorem finDiagonalizer_conj_hermitianForm : cF * R4 ℂ (EvenFormMatrix Rank.r ℂ) * cF = diagonal fun k => ((sgF k : ℤ) : ℂ) := by
  rw [cF, ← map_mul, ← map_mul, diagonalizer_conj_hermitianForm, R4, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply,
    Matrix.submatrix_diagonal_equiv]; rfl
theorem reindexFin_map {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (M : Matrix (EvenUnitaryIndex Rank.r) (EvenUnitaryIndex Rank.r) A) :
    (R4 A M).map f = R4 B (M.map f) := by
  simp only [R4, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply, Matrix.submatrix_map]
def ψA (φ : E →+* ℂ) : MatrixWithHermitianInvolution E →+* Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) ℂ where
  toFun b := cF * R4 ℂ (b.m.map φ) * cF
  map_one' := by
    show cF * R4 ℂ ((1 : Matrix (EvenUnitaryIndex Rank.r) (EvenUnitaryIndex Rank.r) E).map φ) * cF = 1
    rw [Matrix.map_one _ (map_zero φ) (map_one φ), map_one, Matrix.mul_one, finDiagonalizer_mul_self]
  map_mul' a b := by
    show cF * R4 ℂ ((a.m * b.m).map φ) * cF = cF * R4 ℂ (a.m.map φ) * cF * (cF * R4 ℂ (b.m.map φ) * cF)
    rw [Matrix.map_mul, map_mul]
    simp only [Matrix.mul_assoc, cc]
  map_zero' := by
    show cF * R4 ℂ ((0 : Matrix (EvenUnitaryIndex Rank.r) (EvenUnitaryIndex Rank.r) E).map φ) * cF = 0
    rw [Matrix.map_zero _ (map_zero φ), map_zero, Matrix.mul_zero, Matrix.zero_mul]
  map_add' a b := by
    show cF * R4 ℂ ((a.m + b.m).map φ) * cF = cF * R4 ℂ (a.m.map φ) * cF + cF * R4 ℂ (b.m.map φ) * cF
    rw [Matrix.map_add _ (map_add φ), map_add, Matrix.mul_add, Matrix.add_mul]
theorem ψA_apply (φ : E →+* ℂ) (b : MatrixWithHermitianInvolution E) : ψA φ b = cF * R4 ℂ (b.m.map φ) * cF := rfl
theorem card_IH : Fintype.card (EvenUnitaryIndex Rank.r) = 2 * Rank.r := by simp [EvenUnitaryIndex, two_mul]
variable (E) in
def splitArchimedeanData : Arc (E := E) (MatrixWithHermitianInvolution E) (2 * Rank.r) where
  I := AutomorphicRepresentationsGL.CP E
  φ := AutomorphicRepresentationsGL.coE
  bij := ⟨fun i j h => Subtype.ext (by
      have := congrArg id h; simpa [AutomorphicRepresentationsGL.coE, InfinitePlace.mk_embedding] using this),
    fun w => ⟨⟨w, (inferInstance : IsTotallyComplex E).isComplex w⟩, by simp [AutomorphicRepresentationsGL.coE, InfinitePlace.mk_embedding]⟩⟩
  ψ i := ψA (AutomorphicRepresentationsGL.coE i)
  scal i a := by
    rw [ψA_apply]
    show cF * R4 ℂ ((algebraMap E (Matrix (EvenUnitaryIndex Rank.r) (EvenUnitaryIndex Rank.r) E) a).map (AutomorphicRepresentationsGL.coE i)) * cF = _
    rw [Matrix.algebraMap_eq_diagonal, Pi.algebraMap_def, Algebra.algebraMap_self, RingHom.id_apply,
      Matrix.diagonal_map (map_zero _), R4, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply,
      Matrix.submatrix_diagonal_equiv]
    rw [show diagonal ((fun _ => AutomorphicRepresentationsGL.coE i a) ∘ ⇑IwahoriModel.VH.ix4.symm) = scalar (Fin (2 * Rank.r)) (AutomorphicRepresentationsGL.coE i a) from rfl,
      Matrix.mul_assoc, (Matrix.scalar_commute _ (fun _ => Commute.all _ _) cF).eq, cc]
  sg _ := sgF
  adj i b := by
    rw [ψA_apply, ψA_apply, ← finDiagonalizer_conj_hermitianForm]
    show cF * R4 ℂ ((EvenFormMatrix Rank.r E * b.mᴴ * EvenFormMatrix Rank.r E).map (AutomorphicRepresentationsGL.coE i)) * cF = _
    rw [Matrix.map_mul, Matrix.map_mul, UnitaryLift.evenFormMatrix_map, Matrix.conjTranspose_map _ (fun x =>
      IsCMField.complexEmbedding_complexConj E (AutomorphicRepresentationsGL.coE i) x), map_mul, map_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, conjTranspose_finDiagonalizer, conjTranspose_reindexFin]
    simp only [Matrix.mul_assoc, cc, conjTranspose_reindexFin, UnitaryLift.evenFormMatrix_conjTranspose]
  central := by exact inferInstanceAs (Algebra.IsCentral E (Matrix (EvenUnitaryIndex Rank.r) (EvenUnitaryIndex Rank.r) E))
  simple := by
    haveI : Nonempty (EvenUnitaryIndex Rank.r) := ⟨.inl ⟨0, Rank.pos⟩⟩
    exact inferInstanceAs (IsSimpleRing (Matrix (EvenUnitaryIndex Rank.r) (EvenUnitaryIndex Rank.r) E))
  dim := by
    show Module.finrank E (Matrix (EvenUnitaryIndex Rank.r) (EvenUnitaryIndex Rank.r) E) = _
    rw [Module.finrank_matrix, Module.finrank_self, card_IH]; ring
def cFU : GL (Fin (2 * Rank.r)) ℂ := ⟨cF, cF, finDiagonalizer_mul_self, finDiagonalizer_mul_self⟩
theorem finDiagonalizerUnit_inv_val : (cFU⁻¹).val = cF := rfl
theorem splitArchimedeanData_form (i : (splitArchimedeanData E).I) : (splitArchimedeanData E).S i = cF * R4 ℂ (EvenFormMatrix Rank.r ℂ) * cF := finDiagonalizer_conj_hermitianForm.symm
theorem card_filter_sign_eq_one : (Finset.univ.filter fun k => sgF k = 1).card = Rank.r := by
  have e : (Finset.univ.filter fun k => sgF k = 1).card = (Finset.univ.filter fun a : EvenUnitaryIndex Rank.r => sgH a = 1).card := by
    refine Finset.card_bij (fun k _ => IwahoriModel.VH.ix4.symm k) (fun k hk => ?_) (fun _ _ _ _ h => IwahoriModel.VH.ix4.symm.injective h) (fun a ha => ⟨IwahoriModel.VH.ix4 a, ?_, by simp⟩)
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hk).2⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by
        show sgH (IwahoriModel.VH.ix4.symm (IwahoriModel.VH.ix4 a)) = 1
        rw [Equiv.symm_apply_apply]; exact (Finset.mem_filter.1 ha).2⟩
  have e2 : (Finset.univ.filter fun a : EvenUnitaryIndex Rank.r => sgH a = 1) = Finset.univ.map Function.Embedding.inl := by
    ext a
    rw [Finset.mem_filter]
    rcases a with a | a
    · exact ⟨fun _ => Finset.mem_map.2 ⟨a, Finset.mem_univ _, rfl⟩, fun _ => ⟨Finset.mem_univ _, rfl⟩⟩
    · refine ⟨fun h => absurd h.2 (by show (-1 : ℤˣ) ≠ 1; decide), fun h => ?_⟩
      obtain ⟨b, -, hb⟩ := Finset.mem_map.1 h
      exact absurd hb (by simp)
  rw [e, e2, Finset.card_map, Finset.card_univ, Fintype.card_fin]
theorem splitArchimedeanData_signature (i : (splitArchimedeanData E).I) : (splitArchimedeanData E).p i = Rank.r := card_filter_sign_eq_one
end AutomorphicCohomology.IntegralHermitianFactorization
end
end
section
open IwahoriModel (Rank)
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (EvenUnitaryIndex EvenFormMatrix)
open UnitaryBaseChange UnitaryBaseChange.MatrixAlgebraFrames
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology.IntegralHermitianFactorization
variable [Rank]
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
def alH : MatrixWithHermitianInvolution E ≃ₐ[E] Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) E := R4 E
theorem matrixEquivFin_apply (b : MatrixWithHermitianInvolution E) : alH b = R4 E b.m := rfl
def TensorMatrixAlgEquivFin (R : Type) [CommRing R] [Algebra E R] : R ⊗[E] MatrixWithHermitianInvolution E ≃ₐ[R] Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) R := (TensorMatrixAlgEquiv R).trans (R4 R)
theorem tensorMatrixAlgEquivFin_apply (R : Type) [CommRing R] [Algebra E R] (x : R ⊗[E] MatrixWithHermitianInvolution E) : TensorMatrixAlgEquivFin R x = R4 R (TensorMatrixAlgEquiv R x) := rfl
theorem tensorMatrixAlgEquivFin_eq (R : Type) [CommRing R] [Algebra E R] (t : R ⊗[E] MatrixWithHermitianInvolution E) : TensorMatrixAlgEquivFin R t = MatrixLatticeDatum.BaseChangeMatrixAlgHom alH R t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul a b =>
    rw [MatrixLatticeDatum.Ph_tmul_eq_smul_map, tensorMatrixAlgEquivFin_apply, tensorMatrixAlgEquiv_tmul, map_smul, matrixEquivFin_apply, reindexFin_map]
theorem J_sq (A : Type) [CommRing A] [StarRing A] : R4 A (EvenFormMatrix Rank.r A) * R4 A (EvenFormMatrix Rank.r A) = 1 := by rw [← map_mul, UnitaryLift.evenFormMatrix_mul_self, map_one]
def HermitianFormGL : GL (Fin (2 * Rank.r)) E := ⟨R4 E (EvenFormMatrix Rank.r E), R4 E (EvenFormMatrix Rank.r E), J_sq E, J_sq E⟩
theorem hermitianFormGL_map (A : Type) [CommRing A] [StarRing A] (f : E →+* A) : (HermitianFormGL (E := E)).val.map f = R4 A (EvenFormMatrix Rank.r A) := by
  show (R4 E (EvenFormMatrix Rank.r E)).map f = _
  rw [reindexFin_map, UnitaryLift.evenFormMatrix_map]
instance imM4 : IsModuleTopology (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) := MatrixAlgebraFrames.imM _ (2 * Rank.r)
def eX (X : SimpleTraceFormula.GF E (2 * Rank.r)) : FiniteAdelicUnits₃ E (MatrixWithHermitianInvolution E) ≃ₜ* SimpleTraceFormula.GF E (2 * Rank.r) := (MatrixAlgebraFrames.hU (TensorMatrixAlgEquivFin (AutomorphicRepresentationsGL.FiniteAdeles₄ E))).trans (UnitaryTraceFormula.HermitianFormFrame.cjT X)
theorem eX_val (X : SimpleTraceFormula.GF E (2 * Rank.r)) (x : FiniteAdelicUnits₃ E (MatrixWithHermitianInvolution E)) : (eX X x).val = X.val * TensorMatrixAlgEquivFin (AutomorphicRepresentationsGL.FiniteAdeles₄ E) x.val * (X⁻¹).val := rfl
theorem tensorMatrixAlgEquivFin_star (x : FiniteAdelicAlgebra E (MatrixWithHermitianInvolution E)) : TensorMatrixAlgEquivFin (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (star x) =
    R4 _ (EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) * (TensorMatrixAlgEquivFin (AutomorphicRepresentationsGL.FiniteAdeles₄ E) x)ᴴ * R4 _ (EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) := by
  rw [tensorMatrixAlgEquivFin_apply, tensorMatrixAlgEquivFin_apply, tensorMatrixAlgEquiv_star, map_mul, map_mul, conjTranspose_reindexFin]
theorem eX_star (X : SimpleTraceFormula.GF E (2 * Rank.r)) (hX : X.valᴴ * X.val = R4 _ (EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ E))) (x : FiniteAdelicUnits₃ E (MatrixWithHermitianInvolution E)) :
    eX X (star x) = star (eX X x) := by
  refine Units.ext ?_
  set Y := (X⁻¹).val with hY
  set J := R4 (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) with hJ
  have xy : X.val * Y = 1 := by rw [hY, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have yx : Y * X.val = 1 := by rw [hY, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hi : J = Y * Yᴴ := by
    have e : J * (Y * Yᴴ) = 1 := by
      rw [← hX, Matrix.mul_assoc, ← Matrix.mul_assoc X.val, xy, Matrix.one_mul, ← Matrix.conjTranspose_mul, yx,
        Matrix.conjTranspose_one]
    calc J = J * (J * (Y * Yᴴ)) := by rw [e, Matrix.mul_one]
      _ = Y * Yᴴ := by rw [← Matrix.mul_assoc, hJ, J_sq, Matrix.one_mul]
  show (eX X (star x)).val = star (eX X x).val
  rw [eX_val, eX_val, Matrix.star_eq_conjTranspose, show (star x).val = star x.val from rfl, tensorMatrixAlgEquivFin_star, ← hJ]
  set M := TensorMatrixAlgEquivFin (AutomorphicRepresentationsGL.FiniteAdeles₄ E) x.val
  have e : J * Mᴴ * J = (Y * Yᴴ) * Mᴴ * (X.valᴴ * X.val) := by rw [hX, ← hi]
  rw [e]
  simp only [Matrix.conjTranspose_mul]
  calc X.val * (Y * Yᴴ * Mᴴ * (X.valᴴ * X.val)) * Y = (X.val * Y) * (Yᴴ * (Mᴴ * X.valᴴ)) * (X.val * Y) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [xy, Matrix.one_mul, Matrix.mul_one]
def mfH (X : SimpleTraceFormula.GF E (2 * Rank.r)) (hX : X.valᴴ * X.val = R4 _ (EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ E))) : UnitaryTraceFormula.HermitianMatrixFrame (splitArchimedeanData E) where
  α := alH
  D := HermitianFormGL
  x₀ := X
  e := eX X
  gi _ := cFU
  herm := by show (R4 E (EvenFormMatrix Rank.r E))ᴴ = R4 E (EvenFormMatrix Rank.r E); rw [conjTranspose_reindexFin, UnitaryLift.evenFormMatrix_conjTranspose]
  adj b := by
    show R4 E (EvenFormMatrix Rank.r E * b.mᴴ * EvenFormMatrix Rank.r E) = R4 E (EvenFormMatrix Rank.r E) * (R4 E b.m)ᴴ * R4 E (EvenFormMatrix Rank.r E)
    rw [map_mul, map_mul, conjTranspose_reindexFin]
  nrm := hX.trans (hermitianFormGL_map _ _).symm
  e_val x := by rw [eX_val, tensorMatrixAlgEquivFin_eq]
  e_star := eX_star X hX
  arc i b := by
    show cF * R4 ℂ (b.m.map (AutomorphicRepresentationsGL.coE i)) * cF = cF * (R4 E b.m).map (AutomorphicRepresentationsGL.coE i) * cF
    rw [reindexFin_map]
  sgn i := by
    show cFᴴ * (splitArchimedeanData E).S i * cF = (HermitianFormGL (E := E)).val.map (AutomorphicRepresentationsGL.coE i)
    rw [splitArchimedeanData_form, conjTranspose_finDiagonalizer, hermitianFormGL_map]
    simp only [Matrix.mul_assoc, cc, finDiagonalizer_mul_self, Matrix.mul_one]
end AutomorphicCohomology.IntegralHermitianFactorization
end
end
section
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace PolynomialOperatorMap
open ArithmeticGroupCohomology (Level polyOp cosetCoef)
variable {S 𝒢 I T : Type} [CommRing S] [Group 𝒢] [CommRing T] [Algebra S T] {L : Level S 𝒢}
def comp (a : L.Act T) (s : I → T) : L.Act (MvPolynomial I S) where
  op P := a.op (MvPolynomial.aeval s P)
  mem P := a.mem _
  add P Q := by simpa only [map_add] using a.add (MvPolynomial.aeval s P) (MvPolynomial.aeval s Q)
  mul P Q := by simpa only [map_mul] using a.mul (MvPolynomial.aeval s P) (MvPolynomial.aeval s Q)
  alg c := by
    show a.op (MvPolynomial.aeval s (algebraMap S (MvPolynomial I S) c)) - _ ∈ _
    rw [AlgHom.commutes]
    exact a.alg c
theorem op_poly (a : L.Act T) (s : I → T) (o : I → MonoidAlgebra S 𝒢) (hm : ∀ i, o i ∈ L.hecke)
    (hc : ∀ i j, o i * o j - o j * o i ∈ L.ideal) (hs : ∀ i, a.op (s i) - o i ∈ L.ideal) (P : MvPolynomial I S) :
    a.op (MvPolynomial.aeval s P) - polyOp o P ∈ L.ideal := by
  obtain ⟨c, hc1, hc2⟩ := (ArithmeticGroupCohomology.actMk S 𝒢 I L).1 o hm hc
  have := (ArithmeticGroupCohomology.actMk S 𝒢 I L).2.1 (comp a s) c (fun i => by
    show a.op (MvPolynomial.aeval s (MvPolynomial.X i)) - c.op (MvPolynomial.X i) ∈ L.ideal
    rw [MvPolynomial.aeval_X, hc2]
    exact hs i) P
  rwa [hc1] at this
theorem cc_map {S' : Type} [CommRing S'] (f : S →+* S') (K : Subgroup 𝒢) (z : MonoidAlgebra S 𝒢) (x : 𝒢) :
    cosetCoef K (MonoidAlgebra.mapRingHom 𝒢 f z) x = f (cosetCoef K z x) := by
  have hc : (MonoidAlgebra.mapRingHom 𝒢 f z).coeff = z.coeff.mapRange f (map_zero f) := by
    ext h
    simp [MonoidAlgebra.coeff_mapRingHom]
  rw [ArithmeticGroupCohomology.ReversedDiagonalTranspose.cc_eq, ArithmeticGroupCohomology.ReversedDiagonalTranspose.cc_eq, hc, Finsupp.sum_mapRange_index (fun h => by simp), Finsupp.sum, Finsupp.sum,
    map_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  split_ifs <;> simp
theorem polyOp_cast {R : Type} [Ring R] [Algebra S R] (o : I → R) (P : MvPolynomial I ℤ) :
    polyOp (S := S) o (MvPolynomial.map (Int.castRingHom S) P) = polyOp (S := ℤ) o P := by
  unfold polyOp
  refine Finset.sum_subset (MvPolynomial.support_map_subset _ _) (fun e _ he => ?_) |>.trans
    (Finset.sum_congr rfl fun e _ => ?_)
  · rw [CompatibilityTheory.MvPolynomial.notMem_support_iff.1 he, zero_smul]
  · rw [CompatibilityTheory.MvPolynomial.coeff_map, eq_intCast, Int.cast_smul_eq_zsmul]
theorem map_polyOp {S' : Type} [CommRing S'] (o : I → MonoidAlgebra ℤ 𝒢) (P : MvPolynomial I ℤ) :
    MonoidAlgebra.mapRingHom 𝒢 (Int.castRingHom S') (polyOp o P) =
      polyOp (S := ℤ) (fun i => MonoidAlgebra.mapRingHom 𝒢 (Int.castRingHom S') (o i)) P :=
  ArithmeticGroupCohomology.PolynomialOperatorMap₂.polyOp_map (MonoidAlgebra.mapRingHom 𝒢 (Int.castRingHom S')).toIntAlgHom o P
end PolynomialOperatorMap
end AutomorphicCohomology
end
end
section
open scoped Classical
open ArithmeticGroupCohomology (Level coh)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace AbstractVanishingTransport

theorem trans_abs {Λ T Γ 𝒢 Γ₂ : Type} [CommRing Λ] [CommRing T] [Algebra Λ T] [Group Γ] [Group 𝒢] [Group Γ₂]
    (hSh : IntegralDuality.ShP) (ι : Γ →* 𝒢) (L L' : Level Λ 𝒢) (Γ' : Subgroup Γ) (e : 𝒢 →* 𝒢) (a : L.Act T) (a' : L'.Act T)
    (hS : IntegralDuality.SPartProjection ι L.K L'.K Γ' e) (happ : ∀ g, ∃ γ, e (ι γ * g) ∈ L.K)
    (hχ : ∀ k, L.χ k = 1) (hχ' : ∀ k, L'.χ k = 1)
    (hops : ∀ t, ∃ x : MonoidAlgebra Λ 𝒢, (∀ g ∈ x.coeff.support, e g = 1) ∧ a.op t - x ∈ L.ideal ∧ a'.op t - x ∈ L'.ideal)
    (φ : Γ₂ ≃* Γ') (ι₂ : Γ₂ →* 𝒢) (hι : ∀ g, ι₂ g = ι (φ g)) (c : T) (b : ℕ)
    (h : ∀ x : coh a Λ ι b, c • x = 0) : ∀ x : coh a' Λ ι₂ b, c • x = 0 := by
  obtain ⟨u⟩ := hSh Λ T Γ 𝒢 Λ ι L L' Γ' e a a' 1 1 hS happ (fun k hk => by rw [hχ, hχ'])
    (fun γ v hv => by rw [hχ]; simp) hops b
  have k1 := AnnihilationTransport.kills_triv a ι b c h
  have k2 := AnnihilationTransport.kills_equiv u c k1
  have k3 := AnnihilationTransport.kills_triv' a' (ι.comp Γ'.subtype) b c k2
  exact AnnihilationTransport.kills_grp a' φ ι₂ (ι.comp Γ'.subtype) (fun g => by rw [hι]; rfl) b c k3

end AbstractVanishingTransport
end AutomorphicCohomology
end
end
section
open CategoryTheory
open IntegralDuality (InvariantDownwardFamily coch dCo Hy IsCls Mor)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology.CohomologyBijectionStatements
def BijectiveCochainMapInducesBijection : Prop := ∀ (Γ Γ₂ Y Y₂ T T₂ : Type) [Group Γ] [Group Γ₂] [MulAction Γ Y] [MulAction Γ₂ Y₂] [CommRing T]
  [CommRing T₂] (𝒜 ℬ : InvariantDownwardFamily Γ Y) (𝒜₂ ℬ₂ : InvariantDownwardFamily Γ₂ Y₂) (M : Rep.{0} T Γ) (M₂ : Rep.{0} T₂ Γ₂)
  (F : ∀ k, coch 𝒜 ℬ M k →+ coch 𝒜₂ ℬ₂ M₂ k),
  (∀ k f, F (k + 1) (dCo 𝒜 ℬ M k f) = dCo 𝒜₂ ℬ₂ M₂ k (F k f)) → (∀ k, Function.Bijective (F k)) →
  ∀ n, ∃ β : Hy 𝒜 ℬ M n ≃+ Hy 𝒜₂ ℬ₂ M₂ n, ∀ f x, IsCls f x → IsCls (F n f) (β x)
def CoBij : Prop := ∀ (Γ Z T T' : Type) [Group Γ] [MulAction Γ Z] [CommRing T] [CommRing T'] (Γ' : Subgroup Γ)
  (M : Rep.{0} T Γ) (W : Rep.{0} T' Γ') (b : M.V →+ W.V) (𝒜 ℬ : InvariantDownwardFamily Γ Z),
  (∀ (γ : Γ') x, b (M.ρ γ x) = W.ρ γ (b x)) →
  (∀ F : Γ → W.V, (∀ (δ : Γ') γ, F (δ * γ) = W.ρ δ (F γ)) → ∃! x, ∀ γ, b (M.ρ γ x) = F γ) →
  ∃ F : ∀ k, coch 𝒜 ℬ M k →+ coch (𝒜.comap Γ'.subtype id fun _ _ => rfl) (ℬ.comap Γ'.subtype id fun _ _ => rfl) W k,
    (∀ k f y, (F k f).1 y = b (f.1 y)) ∧ (∀ k f, F (k + 1) (dCo 𝒜 ℬ M k f) = dCo _ _ W k (F k f)) ∧
    ∀ k, Function.Bijective (F k)
section inc
variable {Γ Y : Type} [Group Γ] [MulAction Γ Y]
def subgroupInclusionMor (Γ' : Subgroup Γ) (𝒜 ℬ : InvariantDownwardFamily Γ Y) : Mor (𝒜.comap Γ'.subtype id fun _ _ => rfl).fr
    (ℬ.comap Γ'.subtype id fun _ _ => rfl).fr (𝒜.fr.comap Γ'.subtype id fun _ _ => rfl)
    (ℬ.fr.comap Γ'.subtype id fun _ _ => rfl) where
  φ := MonoidHom.id Γ'
  ψ := Prod.map Γ'.subtype id
  eqv _ _ := rfl
  hA A h := by
    have e : Prod.snd '' (id '' (Prod.map Γ'.subtype id '' A)) = id '' (Prod.snd '' A) := by ext y; simp
    show 𝒜.mem _
    rw [e]; exact h
  hB A _ h := by
    have e : Prod.snd '' (id '' (Prod.map Γ'.subtype id '' A)) = id '' (Prod.snd '' A) := by ext y; simp
    show ℬ.mem _
    rw [e]; exact h
end inc
def SubgroupInclusionBijective : Prop := ∀ (Γ Y T' : Type) [Group Γ] [MulAction Γ Y] [CommRing T'] (Γ' : Subgroup Γ) (𝒜 ℬ : InvariantDownwardFamily Γ Y)
  (W : Rep.{0} T' Γ') (n : ℕ), Function.Bijective ((subgroupInclusionMor Γ' 𝒜 ℬ).map (𝟙 W) n)
def CoInd : Prop := ∀ (Λ T T' Γ 𝒢 M : Type) [CommRing Λ] [CommRing T] [CommRing T'] [Algebra Λ T'] [Group Γ] [Group 𝒢]
  [AddCommGroup M] [Module Λ M] (ι : Γ →* 𝒢) (K Kp : Subgroup 𝒢) (Γ' : Subgroup Γ) (e : 𝒢 →* 𝒢)
  (κ : Representation Λ K M) (𝓜 : Rep.{0} T Γ) (ev : 𝓜.V →+ (𝒢 → M)) (a : (ArithmeticGroupCohomology.Level.triv Λ Kp).Act T')
  (ρ : Representation Λ Γ' M), IntegralDuality.SPartProjection ι K Kp Γ' e → (∀ g, ∃ γ, e (ι γ * g) ∈ K) → Function.Injective ev →
  (∀ f, f ∈ Set.range ev ↔ ∀ (k : K) g, f (g * k) = κ k⁻¹ (f g)) → (∀ γ x g, ev (𝓜.ρ γ x) g = ev x ((ι γ)⁻¹ * g)) →
  (∀ k : K, e k.1 = 1 → κ k = 1) → (∀ (γ : Γ') (h : e (ι γ) ∈ K), ρ γ = κ ⟨_, h⟩) →
  ∃ b : 𝓜.V →+ ArithmeticGroupCohomology.Fn a M, (∀ x g, (b x).val g = ev x ((e g)⁻¹ * g)) ∧
    (∀ (γ : Γ') x, b (𝓜.ρ γ x) = (coefficientModule a ρ (ι.comp Γ'.subtype)).ρ γ (b x)) ∧
    ∀ F : Γ → ArithmeticGroupCohomology.Fn a M, (∀ (δ : Γ') γ, F (δ * γ) = (coefficientModule a ρ (ι.comp Γ'.subtype)).ρ δ (F γ)) →
      ∃! x, ∀ γ, b (𝓜.ρ γ x) = F γ
end AutomorphicCohomology.CohomologyBijectionStatements
end
end
section
open CategoryTheory
open IntegralDuality (InvariantDownwardFamily coch dCo Hy Hrel IsCls Mor)
open AutomorphicCohomology.CohomologyBijectionStatements
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology.CocycleClassRestriction
section cls
variable {Γ Y T : Type} [Group Γ] [MulAction Γ Y] [CommRing T] {𝒜 ℬ : InvariantDownwardFamily Γ Y} {M : Rep.{0} T Γ}
theorem cls_uniq (hE : IntegralDuality.Elem) {n : ℕ} {f : coch 𝒜 ℬ M n} {x x' : Hy 𝒜 ℬ M n} (h : IsCls f x) (h' : IsCls f x') :
    x = x' :=
  ((hE.1 Γ Y T 𝒜 ℬ M n).2.2.1 f f x x' h h').1.2 (by rw [sub_self]; exact zero_mem _)
theorem cls_smul (hE : IntegralDuality.Elem) {n : ℕ} {f : coch 𝒜 ℬ M n} {x : Hy 𝒜 ℬ M n} (h : IsCls f x) (t : T) :
    IsCls (t • f) (t • x) :=
  ((hE.1 Γ Y T 𝒜 ℬ M n).2.2.1 f f x x h h).2.2 t
theorem cls_ex (hE : IntegralDuality.Elem) {n : ℕ} (x : Hy 𝒜 ℬ M n) : ∃ f, IsCls f x := (hE.1 Γ Y T 𝒜 ℬ M n).2.1 x
end cls
section coc
variable {Γ T T' : Type} [Group Γ] [CommRing T] [CommRing T'] {Γ' : Subgroup Γ} {M : Rep.{0} T Γ}
  {W : Rep.{0} T' Γ'} (b : M.V →+ W.V)
theorem b_sign (j : ℕ) (v : M.V) : b ((-1 : T) ^ j • v) = (-1 : T') ^ j • b v := by
  rcases Nat.even_or_odd j with h | h
  · rw [h.neg_one_pow, h.neg_one_pow, one_smul, one_smul]
  · rw [h.neg_one_pow, h.neg_one_pow, neg_one_smul, neg_one_smul, map_neg]
theorem contr_coe {n : ℕ} (j : Fin (n + 1)) (g : Fin (n + 1) → Γ') :
    (Fin.contractNth j (· * ·) fun i => (g i : Γ)) = fun i => ((Fin.contractNth j (· * ·) g i : Γ') : Γ) := by
  funext i
  unfold Fin.contractNth
  split_ifs <;> simp
variable (hb : ∀ (γ : Γ') x, b (M.ρ γ x) = W.ρ γ (b x))
include hb in
theorem d_comp (n : ℕ) (f : (Fin n → Γ) → M.V) :
    (inhomogeneousCochains.d W n).hom (fun γ => b (f fun i => (γ i : Γ))) =
      fun γ => b ((inhomogeneousCochains.d M n).hom f fun i => (γ i : Γ)) := by
  funext γ
  simp only [inhomogeneousCochains.d_hom_apply, map_add, map_sum, b_sign b, hb]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [contr_coe]
def restrictedCocycle (n : ℕ) (z : groupCohomology.cocycles M n) : groupCohomology.cocycles W n :=
  groupCohomology.cocyclesMk (fun γ => b (groupCohomology.iCocycles M n z fun i => (γ i : Γ))) (by
    rw [d_comp b hb]
    funext γ
    have h := (groupCohomology.inhomogeneousCochains M).iCycles_d n (n + 1)
    rw [groupCohomology.inhomogeneousCochains.d_def] at h
    have h2 : (inhomogeneousCochains.d M n).hom (groupCohomology.iCocycles M n z) = 0 := by
      have := congrArg (fun φ => φ.hom z) h
      simpa using this
    rw [h2]; exact map_zero b)
theorem iCocycles_cocB_apply (n : ℕ) (z : groupCohomology.cocycles M n) (γ : Fin n → Γ') :
    groupCohomology.iCocycles W n (restrictedCocycle b hb n z) γ = b (groupCohomology.iCocycles M n z fun i => (γ i : Γ)) := by
  unfold restrictedCocycle
  rw [groupCohomology.iCocycles_mk]
end coc
section key
variable {Γ T T' : Type} [Group Γ] [CommRing T] [CommRing T'] {Γ' : Subgroup Γ} {M : Rep.{0} T Γ}
  {W : Rep.{0} T' Γ'} (b : M.V →+ W.V) (hb : ∀ (γ : Γ') x, b (M.ρ γ x) = W.ρ γ (b x))
  (hco : ∀ F : Γ → W.V, (∀ (δ : Γ') γ, F (δ * γ) = W.ρ δ (F γ)) → ∃! x, ∀ γ, b (M.ρ γ x) = F γ)
include hb hco in
theorem key (hE : IntegralDuality.Elem) (h1 : BijectiveCochainMapInducesBijection) (h2 : CoBij) (h3 : SubgroupInclusionBijective) (Y : Type) [MulAction Γ Y] (𝒜 ℬ : InvariantDownwardFamily Γ Y) (𝒜' ℬ' : InvariantDownwardFamily Γ' Y)
    (hA : 𝒜.comap Γ'.subtype id (fun _ _ => rfl) = 𝒜') (hB : ℬ.comap Γ'.subtype id (fun _ _ => rfl) = ℬ') (n : ℕ) :
    ∃ β : Hrel 𝒜 ℬ M n ≃+ Hrel 𝒜' ℬ' W n,
      (∀ f x, IsCls f x → ∃ f', IsCls f' (β x) ∧ ∀ y, f'.1 y =
        if 𝒜'.fr.mem (Set.range y)
        then b (f.1 fun i => Prod.map Γ'.subtype id (y i)) else 0) ∧
      ∀ (t : T) (t' : T'), (∀ v, b (t • v) = t' • b v) → ∀ x, β (t • x) = t' • β x := by
  subst hA hB
  obtain ⟨F, hFv, hFd, hFb⟩ := h2 Γ (Γ × Y) T T' Γ' M W b 𝒜.fr ℬ.fr hb hco
  obtain ⟨β1, hβ1⟩ := h1 Γ Γ' (Γ × Y) (Γ × Y) T T' 𝒜.fr ℬ.fr _ _ M W F hFd hFb n
  refine ⟨β1.trans (AddEquiv.ofBijective ((subgroupInclusionMor Γ' 𝒜 ℬ).map (𝟙 W) n).toAddMonoidHom (h3 Γ Y T' Γ' 𝒜 ℬ W n)), ?_, ?_⟩
  · intro f x hf
    refine ⟨_, hE.2 _ _ _ _ _ _ _ _ _ _ _ (subgroupInclusionMor Γ' 𝒜 ℬ) (𝟙 W) n _ _ (hβ1 f x hf), fun y => ?_⟩
    refine (Mor.pull_val _ _ _ _ _).trans ?_
    split_ifs
    · rw [hFv]; rfl
    · rfl
  · intro t t' ht x
    obtain ⟨f, hf⟩ := cls_ex hE x
    have e1 : F n (t • f) = t' • F n f := Subtype.ext (funext fun y => by
      show (F n (t • f)).1 y = t' • (F n f).1 y
      rw [hFv, hFv]; exact ht _)
    have h4 := hβ1 _ _ (cls_smul hE hf t)
    rw [e1] at h4
    have e2 : β1 (t • x) = t' • β1 x := cls_uniq hE h4 (cls_smul hE (hβ1 f x hf) t')
    show (subgroupInclusionMor Γ' 𝒜 ℬ).map (𝟙 W) n (β1 (t • x)) = t' • (subgroupInclusionMor Γ' 𝒜 ℬ).map (𝟙 W) n (β1 x)
    rw [e2, map_smul]
end key
end AutomorphicCohomology.CocycleClassRestriction
end
end
section
open CategoryTheory
open IntegralDuality (InvariantDownwardFamily coch dCo)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology.CochainBijection
variable {Γ Z T T' : Type} [Group Γ] [MulAction Γ Z] [CommRing T] [CommRing T'] {Γ' : Subgroup Γ}
  {M : Rep.{0} T Γ} {W : Rep.{0} T' Γ'} (b : M.V →+ W.V) {𝒜 ℬ : InvariantDownwardFamily Γ Z}
  (hb : ∀ (γ : Γ') x, b (M.ρ γ x) = W.ρ γ (b x))
theorem mem_comap (𝒜 : InvariantDownwardFamily Γ Z) (A : Set Z) : (𝒜.comap Γ'.subtype id fun _ _ => rfl).mem A ↔ 𝒜.mem A := by
  show 𝒜.mem (id '' A) ↔ _
  rw [Set.image_id]
include hb in
def postcompCochain (k : ℕ) :
    coch 𝒜 ℬ M k →+ coch (𝒜.comap Γ'.subtype id fun _ _ => rfl) (ℬ.comap Γ'.subtype id fun _ _ => rfl) W k where
  toFun f := ⟨fun y => b (f.1 y), fun γ y => by
      show b (f.1 ((γ : Γ) • y)) = _
      rw [f.2.1, hb],
    fun y h => by
      show b (f.1 y) = 0
      rw [f.2.2 y (by rwa [mem_comap, mem_comap] at h), map_zero]⟩
  map_zero' := Subtype.ext (funext fun y => map_zero b)
  map_add' f g := Subtype.ext (funext fun y => map_add b _ _)
theorem postcompCochain_val (k : ℕ) (f : coch 𝒜 ℬ M k) (y) : (postcompCochain b hb k f).1 y = b (f.1 y) := rfl
theorem postcompCochain_differential (k : ℕ) (f : coch 𝒜 ℬ M k) :
    postcompCochain b hb (k + 1) (dCo 𝒜 ℬ M k f) = dCo _ _ W k (postcompCochain b hb k f) := Subtype.ext (funext fun y => by
  show b ((dCo 𝒜 ℬ M k f).1 y) = (dCo _ _ W k (postcompCochain b hb k f)).1 y
  rw [IntegralDuality.dCo_val, IntegralDuality.dCo_val]
  by_cases hy : 𝒜.mem (Set.range y)
  · rw [if_pos hy, if_pos ((mem_comap 𝒜 _).2 hy)]
    simp only [IntegralDuality.alternatingFaceSum, map_sum, map_zsmul, postcompCochain_val]
  · rw [if_neg hy, if_neg (fun h => hy ((mem_comap 𝒜 _).1 h)), map_zero])
variable (hco : ∀ F : Γ → W.V, (∀ (δ : Γ') γ, F (δ * γ) = W.ρ δ (F γ)) → ∃! x, ∀ γ, b (M.ρ γ x) = F γ)
include hco in
theorem postcompCochain_injective (k : ℕ) : Function.Injective (postcompCochain b hb k (𝒜 := 𝒜) (ℬ := ℬ)) := by
  refine (injective_iff_map_eq_zero _).2 fun f hf => Subtype.ext (funext fun y => ?_)
  have h0 : ∀ γ : Γ, b (M.ρ γ (f.1 y)) = 0 := fun γ => by
    rw [← f.2.1]; exact congrArg (fun g => g.1 (γ • y)) hf
  have hu := hco (fun _ => 0) (fun δ γ => (map_zero _).symm)
  have h1 := hu.unique (y₂ := (0 : M.V)) h0 (fun γ => by rw [map_zero, map_zero])
  exact h1
include hco in
theorem postcompCochain_surjective (k : ℕ) : Function.Surjective (postcompCochain b hb k (𝒜 := 𝒜) (ℬ := ℬ)) := by
  intro g
  have hg : ∀ y, ∀ (δ : Γ') (γ : Γ), g.1 ((δ * γ) • y) = W.ρ δ (g.1 (γ • y)) := fun y δ γ => by
    rw [mul_smul]; exact g.2.1 δ (γ • y)
  choose x hx using fun y => (hco (fun γ => g.1 (γ • y)) (hg y)).exists
  refine ⟨⟨x, fun γ₀ y => ?_, fun y h => ?_⟩, Subtype.ext (funext fun y => ?_)⟩
  · refine (hco _ (hg (γ₀ • y))).unique (hx (γ₀ • y)) fun γ => ?_
    rw [← Module.End.mul_apply, ← map_mul, hx y, mul_smul]
  · refine (hco _ (hg y)).unique (hx y) fun γ => ?_
    rw [map_zero, map_zero]
    refine (g.2.2 (γ • y) ?_).symm
    rw [mem_comap, mem_comap, 𝒜.smul_iff, ℬ.smul_iff]
    exact h
  · have := hx y 1
    rw [map_one, one_smul] at this
    exact this
theorem coBij_holds : AutomorphicCohomology.CohomologyBijectionStatements.CoBij := by
  intro Γ Z T T' _ _ _ _ Γ' M W b 𝒜 ℬ hb hco
  exact ⟨postcompCochain b hb, fun _ _ _ => rfl, postcompCochain_differential b hb, fun k => ⟨postcompCochain_injective b hb hco k, postcompCochain_surjective b hb hco k⟩⟩
end AutomorphicCohomology.CochainBijection
end
end
section
open CategoryTheory
open IntegralDuality (InvariantDownwardFamily coch dCo Hy IsCls Mor boundary₂)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology.HypercohomologyEquiv
theorem map_mem_coboundaries_iff {Γ Γ₂ Y Y₂ T T₂ : Type} [Group Γ] [Group Γ₂] [MulAction Γ Y] [MulAction Γ₂ Y₂] [CommRing T]
    [CommRing T₂] {𝒜 ℬ : InvariantDownwardFamily Γ Y} {𝒜₂ ℬ₂ : InvariantDownwardFamily Γ₂ Y₂} {M : Rep.{0} T Γ} {M₂ : Rep.{0} T₂ Γ₂}
    (F : ∀ k, coch 𝒜 ℬ M k →+ coch 𝒜₂ ℬ₂ M₂ k)
    (hd : ∀ k f, F (k + 1) (dCo 𝒜 ℬ M k f) = dCo 𝒜₂ ℬ₂ M₂ k (F k f)) (hb : ∀ k, Function.Bijective (F k))
    (n : ℕ) (f : coch 𝒜 ℬ M n) : F n f ∈ boundary₂ 𝒜₂ ℬ₂ M₂ n ↔ f ∈ boundary₂ 𝒜 ℬ M n := by
  cases n with
  | zero =>
    show F 0 f ∈ (⊥ : Submodule _ _) ↔ f ∈ (⊥ : Submodule _ _)
    rw [Submodule.mem_bot, Submodule.mem_bot]
    exact ⟨fun h => (hb 0).1 (h.trans (map_zero _).symm), fun h => by rw [h, map_zero]⟩
  | succ k =>
    show F (k + 1) f ∈ LinearMap.range (dCo 𝒜₂ ℬ₂ M₂ k) ↔ f ∈ LinearMap.range (dCo 𝒜 ℬ M k)
    constructor
    · rintro ⟨g, hg⟩
      obtain ⟨g', rfl⟩ := (hb k).2 g
      exact ⟨g', (hb (k + 1)).1 (by rw [hd, hg])⟩
    · rintro ⟨g, rfl⟩
      exact ⟨F k g, (hd k g).symm⟩
theorem exists_cohomology_addEquiv_of_bijective (hE : IntegralDuality.Elem) {Γ Γ₂ Y Y₂ T T₂ : Type} [Group Γ] [Group Γ₂] [MulAction Γ Y] [MulAction Γ₂ Y₂]
    [CommRing T] [CommRing T₂] (𝒜 ℬ : InvariantDownwardFamily Γ Y) (𝒜₂ ℬ₂ : InvariantDownwardFamily Γ₂ Y₂) (M : Rep.{0} T Γ) (M₂ : Rep.{0} T₂ Γ₂)
    (F : ∀ k, coch 𝒜 ℬ M k →+ coch 𝒜₂ ℬ₂ M₂ k)
    (hd : ∀ k f, F (k + 1) (dCo 𝒜 ℬ M k f) = dCo 𝒜₂ ℬ₂ M₂ k (F k f)) (hb : ∀ k, Function.Bijective (F k))
    (n : ℕ) : ∃ β : Hy 𝒜 ℬ M n ≃+ Hy 𝒜₂ ℬ₂ M₂ n, ∀ f x, IsCls f x → IsCls (F n f) (β x) := by
  have E1 := hE.1 Γ Y T 𝒜 ℬ M n
  have E2 := hE.1 Γ₂ Y₂ T₂ 𝒜₂ ℬ₂ M₂ n
  have cyc : ∀ f x, IsCls f x → ∃ y, IsCls (F n f) y := by
    intro f x h
    apply (E2.1 _).1
    rw [← hd, (E1.1 f).2 ⟨x, h⟩, map_zero]
  choose rep hrep using E1.2.1
  let b : Hy 𝒜 ℬ M n → Hy 𝒜₂ ℬ₂ M₂ n := fun x => Classical.choose (cyc _ x (hrep x))
  have hbc : ∀ x, IsCls (F n (rep x)) (b x) := fun x => Classical.choose_spec (cyc _ x (hrep x))
  have key : ∀ f x, IsCls f x → IsCls (F n f) (b x) := by
    intro f x h
    obtain ⟨y, hy⟩ := cyc f x h
    have : y = b x := ((E2.2.2.1 _ _ _ _ hy (hbc x)).1).2 (by
      rw [← map_sub, map_mem_coboundaries_iff F hd hb]; exact ((E1.2.2.1 _ _ _ _ h (hrep x)).1).1 rfl)
    rwa [this] at hy
  have uniq : ∀ g y y', IsCls (𝒜 := 𝒜₂) (ℬ := ℬ₂) (M := M₂) (n := n) g y → IsCls g y' → y = y' :=
    fun g y y' h h' => ((E2.2.2.1 _ _ _ _ h h').1).2 (by rw [sub_self]; exact Submodule.zero_mem _)
  let bh : Hy 𝒜 ℬ M n →+ Hy 𝒜₂ ℬ₂ M₂ n := AddMonoidHom.mk' b fun x x' => by
    have h1 := key _ _ ((E1.2.2.1 _ _ _ _ (hrep x) (hrep x')).2.1)
    have h2 := (E2.2.2.1 _ _ _ _ (hbc x) (hbc x')).2.1
    rw [map_add] at h1
    exact uniq _ _ _ h1 h2
  have inj : Function.Injective bh := by
    intro x x' h
    have h1 := ((E2.2.2.1 _ _ _ _ (hbc x) (hbc x')).1).1 h
    rw [← map_sub, map_mem_coboundaries_iff F hd hb] at h1
    exact ((E1.2.2.1 _ _ _ _ (hrep x) (hrep x')).1).2 h1
  have surj : Function.Surjective bh := by
    intro y
    obtain ⟨g, hg⟩ := E2.2.1 y
    obtain ⟨f, rfl⟩ := (hb n).2 g
    have hf : dCo 𝒜 ℬ M n f = 0 :=
      (hb (n + 1)).1 (by rw [hd, (E2.1 _).2 ⟨y, hg⟩, map_zero])
    obtain ⟨x, hx⟩ := (E1.1 f).1 hf
    exact ⟨x, uniq _ _ _ (key f x hx) hg⟩
  exact ⟨AddEquiv.ofBijective bh ⟨inj, surj⟩, fun f x h => key f x h⟩
end AutomorphicCohomology.HypercohomologyEquiv
end
end
section
open CategoryTheory
open IntegralDuality (InvariantDownwardFamily coch dCo Hy IsCls Mor)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology.CochainInclusionComparison
section gen
variable {G G' G'' X X' X'' : Type} [Group G] [Group G'] [Group G''] [MulAction G X] [MulAction G' X']
  [MulAction G'' X'']
def compMorWithGroupHom {𝒜 ℬ : InvariantDownwardFamily G X} {𝒜' ℬ' : InvariantDownwardFamily G' X'} {𝒜'' ℬ'' : InvariantDownwardFamily G'' X''} (m : Mor 𝒜' ℬ' 𝒜 ℬ)
    (m' : Mor 𝒜'' ℬ'' 𝒜' ℬ') (φ : G'' →* G) (hφ : ∀ g, φ g = m.φ (m'.φ g)) : Mor 𝒜'' ℬ'' 𝒜 ℬ where
  φ := φ
  ψ y := m.ψ (m'.ψ y)
  eqv γ y := by rw [m'.eqv, m.eqv, hφ]
  hA A h := by rw [← Set.image_image]; exact m.hA _ (m'.hA _ h)
  hB A h h' := by rw [← Set.image_image]; exact m.hB _ (m'.hA _ h) (m'.hB _ h h')
theorem unionMem {Z : Type} (𝒟 : InvariantDownwardFamily G X) (π : X → Z) (hπ : ∀ A B, π '' A = π '' B → 𝒟.mem A → 𝒟.mem B)
    (ψ ψ' : X → X) (h : ∀ p, π (ψ p) = π p) (h' : ∀ p, π (ψ' p) = π p) (A : Set X) (hA : 𝒟.mem A) :
    𝒟.mem (ψ '' A ∪ ψ' '' A) := by
  have e : π '' (ψ '' A ∪ ψ' '' A) = π '' A := by
    rw [Set.image_union, Set.image_image, Set.image_image]
    simp only [h, h', Set.union_self]
  exact hπ A _ e.symm hA
end gen
section cos
variable {Γ : Type} [Group Γ]
def rightCosetClass (Γ' : Subgroup Γ) (g : Γ) : Quotient (QuotientGroup.rightRel Γ') := Quotient.mk _ g
theorem rightCosetClass_mem (Γ' : Subgroup Γ) (g : Γ) : g * (rightCosetClass Γ' g).out⁻¹ ∈ Γ' :=
  QuotientGroup.rightRel_apply.1 (Quotient.mk_out (s := QuotientGroup.rightRel Γ') g)
theorem rightCosetClass_mul (Γ' : Subgroup Γ) (δ : Γ') (g : Γ) : rightCosetClass Γ' (δ * g) = rightCosetClass Γ' g := by
  apply Quotient.sound
  show QuotientGroup.rightRel Γ' _ _
  rw [QuotientGroup.rightRel_apply, mul_inv_rev, mul_inv_cancel_left]
  exact Γ'.inv_mem δ.2
def rr (Γ' : Subgroup Γ) (g : Γ) : Γ' := ⟨g * (rightCosetClass Γ' g).out⁻¹, rightCosetClass_mem Γ' g⟩
theorem cosetRetraction_mul (Γ' : Subgroup Γ) (δ : Γ') (g : Γ) : rr Γ' (δ * g) = δ * rr Γ' g :=
  Subtype.ext (by simp only [rr, Subgroup.coe_mul, rightCosetClass_mul, mul_assoc])
end cos
section inc
variable {Γ Y : Type} [Group Γ] [MulAction Γ Y]
def subgroupRetractionMor (Γ' : Subgroup Γ) (𝒜 ℬ : InvariantDownwardFamily Γ Y) : Mor (𝒜.fr.comap Γ'.subtype id fun _ _ => rfl)
    (ℬ.fr.comap Γ'.subtype id fun _ _ => rfl) (𝒜.comap Γ'.subtype id fun _ _ => rfl).fr
    (ℬ.comap Γ'.subtype id fun _ _ => rfl).fr where
  φ := MonoidHom.id Γ'
  ψ p := (rr Γ' p.1, p.2)
  eqv δ p := Prod.ext (cosetRetraction_mul Γ' δ p.1) rfl
  hA A h := by
    have e : id '' (Prod.snd '' ((fun p : Γ × Y => (rr Γ' p.1, p.2)) '' A)) = Prod.snd '' (id '' A) := by
      rw [Set.image_id, Set.image_id, Set.image_image]
    show 𝒜.mem _
    rw [e]; exact h
  hB A _ h := by
    have e : id '' (Prod.snd '' ((fun p : Γ × Y => (rr Γ' p.1, p.2)) '' A)) = Prod.snd '' (id '' A) := by
      rw [Set.image_id, Set.image_id, Set.image_image]
    show ℬ.mem _
    rw [e]; exact h
theorem mem_comap_free_of_snd (Γ' : Subgroup Γ) (𝒜 : InvariantDownwardFamily Γ Y) (A B : Set (Γ' × Y)) (e : Prod.snd '' A = Prod.snd '' B)
    (h : (𝒜.comap Γ'.subtype id fun _ _ => rfl).fr.mem A) : (𝒜.comap Γ'.subtype id fun _ _ => rfl).fr.mem B := by
  show 𝒜.mem (id '' (Prod.snd '' B))
  rw [← e]; exact h
theorem mem_free_comap_of_snd (Γ' : Subgroup Γ) (𝒜 : InvariantDownwardFamily Γ Y) (A B : Set (Γ × Y)) (e : Prod.snd '' A = Prod.snd '' B)
    (h : (𝒜.fr.comap Γ'.subtype id fun _ _ => rfl).mem A) : (𝒜.fr.comap Γ'.subtype id fun _ _ => rfl).mem B := by
  show 𝒜.mem (Prod.snd '' (id '' B))
  have h' : 𝒜.mem (Prod.snd '' (id '' A)) := h
  rw [Set.image_id] at h'
  rw [Set.image_id, ← e]; exact h'
def idP (Γ' : Subgroup Γ) (𝒜 ℬ : InvariantDownwardFamily Γ Y) : Mor (𝒜.comap Γ'.subtype id fun _ _ => rfl).fr
    (ℬ.comap Γ'.subtype id fun _ _ => rfl).fr (𝒜.comap Γ'.subtype id fun _ _ => rfl).fr
    (ℬ.comap Γ'.subtype id fun _ _ => rfl).fr := Mor.ofLe (fun _ h => h) fun _ _ h => h
def comapIdentityMor (Γ' : Subgroup Γ) (𝒜 ℬ : InvariantDownwardFamily Γ Y) : Mor (𝒜.fr.comap Γ'.subtype id fun _ _ => rfl)
    (ℬ.fr.comap Γ'.subtype id fun _ _ => rfl) (𝒜.fr.comap Γ'.subtype id fun _ _ => rfl)
    (ℬ.fr.comap Γ'.subtype id fun _ _ => rfl) := Mor.ofLe (fun _ h => h) fun _ _ h => h
theorem subgroupInclusionMor_map_bijective (hM : IntegralDuality.MapLaw) (hH : IntegralDuality.ContiguousMapsAgree) {T' : Type} [CommRing T'] (Γ' : Subgroup Γ) (𝒜 ℬ : InvariantDownwardFamily Γ Y)
    (W : Rep.{0} T' Γ') (n : ℕ) : Function.Bijective ((AutomorphicCohomology.CohomologyBijectionStatements.subgroupInclusionMor Γ' 𝒜 ℬ).map (𝟙 W) n) := by
  have h1 : ∀ x, (AutomorphicCohomology.CohomologyBijectionStatements.subgroupInclusionMor Γ' 𝒜 ℬ).map (𝟙 W) n ((subgroupRetractionMor Γ' 𝒜 ℬ).map (𝟙 W) n x) = x := by
    intro x
    rw [← hM.2.1 _ _ _ _ _ _ _ _ _ _ _ (subgroupRetractionMor Γ' 𝒜 ℬ) (𝟙 W) _ _ _ _ _ (AutomorphicCohomology.CohomologyBijectionStatements.subgroupInclusionMor Γ' 𝒜 ℬ) (𝟙 W)
      (compMorWithGroupHom (subgroupRetractionMor Γ' 𝒜 ℬ) (AutomorphicCohomology.CohomologyBijectionStatements.subgroupInclusionMor Γ' 𝒜 ℬ) (MonoidHom.id Γ') fun _ => rfl) (𝟙 W)
      (fun _ => rfl) (fun _ => rfl) n x]
    refine (hH _ _ _ _ _ _ _ _ _ _ _ (compMorWithGroupHom (subgroupRetractionMor Γ' 𝒜 ℬ) (AutomorphicCohomology.CohomologyBijectionStatements.subgroupInclusionMor Γ' 𝒜 ℬ) (MonoidHom.id Γ') fun _ => rfl) (𝟙 W) (idP Γ' 𝒜 ℬ) (𝟙 W) rfl (fun _ => rfl)
      (fun A h => unionMem _ Prod.snd (mem_comap_free_of_snd Γ' 𝒜) (compMorWithGroupHom (subgroupRetractionMor Γ' 𝒜 ℬ) (AutomorphicCohomology.CohomologyBijectionStatements.subgroupInclusionMor Γ' 𝒜 ℬ) (MonoidHom.id Γ') fun _ => rfl).ψ (idP Γ' 𝒜 ℬ).ψ (fun _ => rfl) (fun _ => rfl) A h)
      (fun A _ h => unionMem _ Prod.snd (mem_comap_free_of_snd Γ' ℬ) (compMorWithGroupHom (subgroupRetractionMor Γ' 𝒜 ℬ) (AutomorphicCohomology.CohomologyBijectionStatements.subgroupInclusionMor Γ' 𝒜 ℬ) (MonoidHom.id Γ') fun _ => rfl).ψ (idP Γ' 𝒜 ℬ).ψ (fun _ => rfl) (fun _ => rfl) A h) n x).trans ?_
    exact hM.1 _ _ _ _ _ _ _ _ _ _ (fun _ => rfl) (fun _ => rfl)
  have h2 : ∀ x, (subgroupRetractionMor Γ' 𝒜 ℬ).map (𝟙 W) n ((AutomorphicCohomology.CohomologyBijectionStatements.subgroupInclusionMor Γ' 𝒜 ℬ).map (𝟙 W) n x) = x := by
    intro x
    rw [← hM.2.1 _ _ _ _ _ _ _ _ _ _ _ (AutomorphicCohomology.CohomologyBijectionStatements.subgroupInclusionMor Γ' 𝒜 ℬ) (𝟙 W) _ _ _ _ _ (subgroupRetractionMor Γ' 𝒜 ℬ) (𝟙 W)
      (compMorWithGroupHom (AutomorphicCohomology.CohomologyBijectionStatements.subgroupInclusionMor Γ' 𝒜 ℬ) (subgroupRetractionMor Γ' 𝒜 ℬ) (MonoidHom.id Γ') fun _ => rfl) (𝟙 W)
      (fun _ => rfl) (fun _ => rfl) n x]
    refine (hH _ _ _ _ _ _ _ _ _ _ _ (compMorWithGroupHom (AutomorphicCohomology.CohomologyBijectionStatements.subgroupInclusionMor Γ' 𝒜 ℬ) (subgroupRetractionMor Γ' 𝒜 ℬ) (MonoidHom.id Γ') fun _ => rfl) (𝟙 W) (comapIdentityMor Γ' 𝒜 ℬ) (𝟙 W) rfl (fun _ => rfl)
      (fun A h => unionMem _ Prod.snd (mem_free_comap_of_snd Γ' 𝒜) (compMorWithGroupHom (AutomorphicCohomology.CohomologyBijectionStatements.subgroupInclusionMor Γ' 𝒜 ℬ) (subgroupRetractionMor Γ' 𝒜 ℬ) (MonoidHom.id Γ') fun _ => rfl).ψ (comapIdentityMor Γ' 𝒜 ℬ).ψ (fun _ => rfl) (fun _ => rfl) A h)
      (fun A _ h => unionMem _ Prod.snd (mem_free_comap_of_snd Γ' ℬ) (compMorWithGroupHom (AutomorphicCohomology.CohomologyBijectionStatements.subgroupInclusionMor Γ' 𝒜 ℬ) (subgroupRetractionMor Γ' 𝒜 ℬ) (MonoidHom.id Γ') fun _ => rfl).ψ (comapIdentityMor Γ' 𝒜 ℬ).ψ (fun _ => rfl) (fun _ => rfl) A h) n x).trans ?_
    exact hM.1 _ _ _ _ _ _ _ _ _ _ (fun _ => rfl) (fun _ => rfl)
  exact ⟨fun x x' h => by rw [← h2 x, ← h2 x', h], fun y => ⟨_, h1 y⟩⟩
end inc
end AutomorphicCohomology.CochainInclusionComparison
end
end
section
open CategoryTheory
namespace AutomorphicCohomology
theorem bijectiveCochainMapInducesBijection_holds (hE : IntegralDuality.Elem) : AutomorphicCohomology.CohomologyBijectionStatements.BijectiveCochainMapInducesBijection := by
  intro Γ Γ₂ Y Y₂ T T₂ _ _ _ _ _ _ 𝒜 ℬ 𝒜₂ ℬ₂ M M₂ F hd hb n
  exact AutomorphicCohomology.HypercohomologyEquiv.exists_cohomology_addEquiv_of_bijective hE 𝒜 ℬ 𝒜₂ ℬ₂ M M₂ F hd hb n
theorem subgroupInclusionBijective_holds (hM : IntegralDuality.MapLaw) (hH : IntegralDuality.ContiguousMapsAgree) : AutomorphicCohomology.CohomologyBijectionStatements.SubgroupInclusionBijective := by
  intro Γ Y T' _ _ _ Γ' 𝒜 ℬ W n
  exact AutomorphicCohomology.CochainInclusionComparison.subgroupInclusionMor_map_bijective hM hH Γ' 𝒜 ℬ W n
end AutomorphicCohomology
end
section
open IntegralDuality (SPartProjection)
open AutomorphicCohomology (coefficientRepresentation coefficientModule)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology.AwayPartHomomorphism
section grp
variable {𝒢 : Type} [Group 𝒢] (e : 𝒢 →* 𝒢)
def partAwayFromIdempotent (g : 𝒢) : 𝒢 := (e g)⁻¹ * g
variable {e}
variable (hi : ∀ g, e (e g) = e g) (hc : ∀ g h, e h = 1 → e g * h = h * e g)
include hi in
theorem idempotent_partAwayFromIdempotent (g : 𝒢) : e (partAwayFromIdempotent e g) = 1 := by simp [partAwayFromIdempotent, hi]
include hi hc in
theorem partAwayFromIdempotent_mul (g h : 𝒢) : partAwayFromIdempotent e (g * h) = partAwayFromIdempotent e g * partAwayFromIdempotent e h := by
  have h1 := hc h⁻¹ _ (idempotent_partAwayFromIdempotent hi g)
  rw [map_inv] at h1
  unfold partAwayFromIdempotent at h1 ⊢
  calc (e (g * h))⁻¹ * (g * h) = (e h)⁻¹ * ((e g)⁻¹ * g) * h := by simp [map_mul, mul_assoc]
    _ = ((e g)⁻¹ * g) * (e h)⁻¹ * h := by rw [h1]
    _ = _ := by simp [mul_assoc]
include hi hc in
theorem partAwayFromIdempotent_mul_idempotent (g : 𝒢) : partAwayFromIdempotent e g * e g = g := by
  rw [← hc g _ (idempotent_partAwayFromIdempotent hi g)]; simp [partAwayFromIdempotent]
include hi hc in
theorem mul_partAwayFromIdempotent (y g : 𝒢) : y * partAwayFromIdempotent e g = partAwayFromIdempotent e (y * g) * e y := by
  rw [partAwayFromIdempotent_mul hi hc, mul_assoc, ← hc y _ (idempotent_partAwayFromIdempotent hi g), ← mul_assoc, partAwayFromIdempotent_mul_idempotent hi hc]
end grp
section main
variable {Λ T T' Γ 𝒢 M : Type} [CommRing Λ] [CommRing T] [CommRing T'] [Algebra Λ T'] [Group Γ] [Group 𝒢]
  [AddCommGroup M] [Module Λ M] {ι : Γ →* 𝒢} {K Kp : Subgroup 𝒢} {Γ' : Subgroup Γ} {e : 𝒢 →* 𝒢}
  {κ : Representation Λ K M} {𝓜 : Rep.{0} T Γ} {ev : 𝓜.V →+ (𝒢 → M)} {a : (ArithmeticGroupCohomology.Level.triv Λ Kp).Act T'}
  {ρ : Representation Λ Γ' M}
  (hS : SPartProjection ι K Kp Γ' e) (hκ1 : ∀ k : K, e k.1 = 1 → κ k = 1)
  (hran : ∀ f, f ∈ Set.range ev ↔ ∀ (k : K) g, f (g * k) = κ k⁻¹ (f g))
include hran in
theorem ev_mul (x : 𝓜.V) (g : 𝒢) (k : K) : ev x (g * k) = κ k⁻¹ (ev x g) := (hran _).1 ⟨x, rfl⟩ k g
theorem kap_inv' (k : K) (v : M) : κ k⁻¹ (κ k v) = v := by
  rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
include hκ1 hran in
theorem ev_ker (x : 𝓜.V) (g h : 𝒢) (hK : h ∈ K) (h1 : e h = 1) : ev x (g * h) = ev x g := by
  have := ev_mul hran x g ⟨h, hK⟩
  rw [hκ1 (⟨h, hK⟩⁻¹) (by simp [h1]), Module.End.one_apply] at this
  exact this
include hS hκ1 hran in
def bFn (x : 𝓜.V) : ArithmeticGroupCohomology.Fn a M := ⟨fun g => ev x (partAwayFromIdempotent e g), fun k g => by
  show ev x (partAwayFromIdempotent e (g * k)) = (1 : Λ) • ev x (partAwayFromIdempotent e g)
  rw [one_smul, partAwayFromIdempotent_mul hS.idem hS.comm]
  exact ev_ker hκ1 hran x _ _ ((hS.memP k).1 k.2) (idempotent_partAwayFromIdempotent hS.idem k)⟩
include hS hκ1 hran in
def bHom : 𝓜.V →+ ArithmeticGroupCohomology.Fn a M where
  toFun := bFn hS hκ1 hran
  map_zero' := ArithmeticGroupCohomology.Fn.ext fun g => by
    show ev 0 (partAwayFromIdempotent e g) = (0 : ArithmeticGroupCohomology.Fn a M).val g
    rw [map_zero]; rfl
  map_add' x y := ArithmeticGroupCohomology.Fn.ext fun g => by
    show ev (x + y) (partAwayFromIdempotent e g) = (bFn (a := a) hS hκ1 hran x + bFn (a := a) hS hκ1 hran y).val g
    rw [map_add]; rfl
include hS hκ1 hran in
theorem b_rho (hρ : ∀ (γ : Γ') (h : e (ι γ) ∈ K), ρ γ = κ ⟨_, h⟩)
    (hev : ∀ γ x g, ev (𝓜.ρ γ x) g = ev x ((ι γ)⁻¹ * g)) (γ : Γ') (x : 𝓜.V) :
    bFn (a := a) hS hκ1 hran (𝓜.ρ γ x) = (coefficientModule a ρ (ι.comp Γ'.subtype)).ρ γ (bFn (a := a) hS hκ1 hran x) := by
  refine ArithmeticGroupCohomology.Fn.ext fun g => ?_
  have hK : e (ι γ) ∈ K := (hS.memG γ).1 γ.2
  show ev (𝓜.ρ γ x) (partAwayFromIdempotent e g) = ρ γ (ev x (partAwayFromIdempotent e ((ι γ)⁻¹ * g)))
  rw [hev, mul_partAwayFromIdempotent hS.idem hS.comm, map_inv e, hρ γ hK]
  have := ev_mul hran x (partAwayFromIdempotent e ((ι γ)⁻¹ * g)) (⟨_, hK⟩⁻¹)
  rw [inv_inv] at this
  exact this
end main
end AutomorphicCohomology.AwayPartHomomorphism
end
end
section
open IntegralDuality (SPartProjection)
open AutomorphicCohomology (coefficientRepresentation coefficientModule)
open AutomorphicCohomology.AwayPartHomomorphism
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology.CosetFunctionRecovery
variable {Λ T T' Γ 𝒢 M : Type} [CommRing Λ] [CommRing T] [CommRing T'] [Algebra Λ T'] [Group Γ] [Group 𝒢]
  [AddCommGroup M] [Module Λ M] {ι : Γ →* 𝒢} {K Kp : Subgroup 𝒢} {Γ' : Subgroup Γ} {e : 𝒢 →* 𝒢}
  {κ : Representation Λ K M} {𝓜 : Rep.{0} T Γ} {ev : 𝓜.V →+ (𝒢 → M)} {a : (ArithmeticGroupCohomology.Level.triv Λ Kp).Act T'}
  {ρ : Representation Λ Γ' M}
  (hS : SPartProjection ι K Kp Γ' e) (hκ1 : ∀ k : K, e k.1 = 1 → κ k = 1)
  (hran : ∀ f, f ∈ Set.range ev ↔ ∀ (k : K) g, f (g * k) = κ k⁻¹ (f g))
variable (κ) in
def vAt (F : Γ → ArithmeticGroupCohomology.Fn a M) (g : 𝒢) (γ : Γ) (h : e (ι γ * g) ∈ K) : M := κ (⟨_, h⟩⁻¹) ((F γ).val (ι γ * g))
include hS hκ1 hran in
theorem recov (hev : ∀ γ x g, ev (𝓜.ρ γ x) g = ev x ((ι γ)⁻¹ * g)) (F : Γ → ArithmeticGroupCohomology.Fn a M) (x : 𝓜.V)
    (hx : ∀ γ, bFn (a := a) hS hκ1 hran (𝓜.ρ γ x) = F γ) (g : 𝒢) (γ : Γ) (h : e (ι γ * g) ∈ K) :
    vAt κ F g γ h = ev x g := by
  unfold vAt
  rw [← hx γ]
  show κ _ (ev (𝓜.ρ γ x) (partAwayFromIdempotent e (ι γ * g))) = _
  have e1 : (ι γ)⁻¹ * partAwayFromIdempotent e (ι γ * g) = g * (e (ι γ * g))⁻¹ := by
    rw [eq_mul_inv_of_mul_eq (partAwayFromIdempotent_mul_idempotent hS.idem hS.comm (ι γ * g))]; group
  have := ev_mul hran x g (⟨_, h⟩⁻¹)
  rw [inv_inv] at this
  rw [hev, e1, show g * (e (ι γ * g))⁻¹ = g * ((⟨_, h⟩⁻¹ : K) : 𝒢) from rfl, this, kap_inv']
include hS in
theorem vAt_indep (hρ : ∀ (γ : Γ') (h : e (ι γ) ∈ K), ρ γ = κ ⟨_, h⟩) (F : Γ → ArithmeticGroupCohomology.Fn a M)
    (hF : ∀ (δ : Γ') γ, F (δ * γ) = (coefficientModule a ρ (ι.comp Γ'.subtype)).ρ δ (F γ)) (g : 𝒢) (γ1 γ2 : Γ)
    (h1 : e (ι γ1 * g) ∈ K) (h2 : e (ι γ2 * g) ∈ K) : vAt κ F g γ2 h2 = vAt κ F g γ1 h1 := by
  have hd : e (ι (γ2 * γ1⁻¹)) ∈ K := by
    have : ι (γ2 * γ1⁻¹) = (ι γ2 * g) * (ι γ1 * g)⁻¹ := by simp [mul_assoc]
    rw [this, map_mul, map_inv]; exact mul_mem h2 (inv_mem h1)
  obtain ⟨δ, hδ⟩ : ∃ δ : Γ', (δ : Γ) = γ2 * γ1⁻¹ := ⟨⟨_, (hS.memG _).2 hd⟩, rfl⟩
  have hd' : e (ι δ) ∈ K := hδ ▸ hd
  have e1 : (δ : Γ) * γ1 = γ2 := by simp [hδ]
  have hψ := hF δ γ1
  rw [e1] at hψ
  have e2 : (ι δ)⁻¹ * (ι γ2 * g) = ι γ1 * g := by rw [hδ]; simp [mul_assoc]
  have hv : (F γ2).val (ι γ2 * g) = κ ⟨_, hd'⟩ ((F γ1).val (ι γ1 * g)) := by
    rw [hψ]
    show ρ δ ((F γ1).val ((ι δ)⁻¹ * (ι γ2 * g))) = _
    rw [e2, hρ δ hd']
  have hk : (⟨_, h2⟩ : K)⁻¹ * ⟨_, hd'⟩ = (⟨_, h1⟩ : K)⁻¹ := Subtype.ext (by
    show (e (ι γ2 * g))⁻¹ * e (ι δ) = (e (ι γ1 * g))⁻¹
    rw [hδ]; simp only [map_mul, map_inv]; group)
  unfold vAt
  rw [hv, ← Module.End.mul_apply, ← map_mul, hk]
variable (κ) in
def fAt (hW : ∀ g, ∃ γ, e (ι γ * g) ∈ K) (F : Γ → ArithmeticGroupCohomology.Fn a M) (g : 𝒢) : M :=
  vAt κ F g (hW g).choose (hW g).choose_spec
include hS hκ1 hran in
theorem fAt_mem (hρ : ∀ (γ : Γ') (h : e (ι γ) ∈ K), ρ γ = κ ⟨_, h⟩) (hW : ∀ g, ∃ γ, e (ι γ * g) ∈ K)
    (F : Γ → ArithmeticGroupCohomology.Fn a M) (hF : ∀ (δ : Γ') γ, F (δ * γ) = (coefficientModule a ρ (ι.comp Γ'.subtype)).ρ δ (F γ)) :
    fAt κ hW F ∈ Set.range ev := by
  refine (hran _).2 fun k g => ?_
  have h0 := (hW g).choose_spec
  have h' : e (ι (hW g).choose * (g * k)) ∈ K := by
    rw [← mul_assoc, map_mul]; exact mul_mem h0 (hS.eK _ k.2)
  show vAt κ F (g * k) _ (hW (g * k)).choose_spec = κ k⁻¹ (vAt κ F g _ h0)
  rw [vAt_indep hS hρ F hF (g * k) _ _ h' _]
  have hk' : (k : 𝒢) ∈ Kp := (hS.memP k).2 (mul_mem (inv_mem (hS.eK _ k.2)) k.2)
  have hpk : partAwayFromIdempotent e k ∈ K := (hS.memP k).1 hk'
  have hv : (F (hW g).choose).val (ι (hW g).choose * (g * k)) = (F (hW g).choose).val (ι (hW g).choose * g) := by
    have := (F (hW g).choose).2 ⟨k, hk'⟩ (ι (hW g).choose * g)
    rw [← mul_assoc]; refine this.trans ?_
    show (1 : Λ) • _ = _
    exact one_smul _ _
  have hk2 : (⟨_, h'⟩ : K)⁻¹ = ⟨partAwayFromIdempotent e k, hpk⟩ * (k⁻¹ * (⟨_, h0⟩ : K)⁻¹) := Subtype.ext (by
    show (e (ι (hW g).choose * (g * k)))⁻¹ = partAwayFromIdempotent e (k : 𝒢) * ((k : 𝒢)⁻¹ * (e (ι (hW g).choose * g))⁻¹)
    simp only [partAwayFromIdempotent, map_mul, mul_inv_rev]; group)
  unfold vAt
  rw [hv, hk2, map_mul, hκ1 ⟨_, hpk⟩ (idempotent_partAwayFromIdempotent hS.idem _), one_mul, map_mul, Module.End.mul_apply]
include hS hκ1 hran in
theorem b_fAt (hev : ∀ γ x g, ev (𝓜.ρ γ x) g = ev x ((ι γ)⁻¹ * g))
    (hρ : ∀ (γ : Γ') (h : e (ι γ) ∈ K), ρ γ = κ ⟨_, h⟩) (hW : ∀ g, ∃ γ, e (ι γ * g) ∈ K)
    (F : Γ → ArithmeticGroupCohomology.Fn a M) (hF : ∀ (δ : Γ') γ, F (δ * γ) = (coefficientModule a ρ (ι.comp Γ'.subtype)).ρ δ (F γ))
    (x : 𝓜.V) (hx : ev x = fAt κ hW F) (γ : Γ) : bFn (a := a) hS hκ1 hran (𝓜.ρ γ x) = F γ := by
  refine ArithmeticGroupCohomology.Fn.ext fun g => ?_
  have h0 : e (ι γ * ((ι γ)⁻¹ * partAwayFromIdempotent e g)) ∈ K := by
    rw [mul_inv_cancel_left, idempotent_partAwayFromIdempotent hS.idem]; exact one_mem _
  show ev (𝓜.ρ γ x) (partAwayFromIdempotent e g) = (F γ).val g
  rw [hev, hx]
  show vAt κ F _ _ (hW _).choose_spec = _
  rw [vAt_indep hS hρ F hF _ γ _ h0 _]
  unfold vAt
  have h1 : (⟨_, h0⟩ : K) = 1 := Subtype.ext (by simp [idempotent_partAwayFromIdempotent hS.idem])
  rw [h1, inv_one, map_one, Module.End.one_apply, mul_inv_cancel_left]
  have hk : e g ∈ Kp := (hS.memP _).2 (by rw [hS.idem, inv_mul_cancel]; exact one_mem _)
  have := (F γ).2 ⟨e g, hk⟩ (partAwayFromIdempotent e g)
  calc (F γ).val (partAwayFromIdempotent e g) = (1 : Λ) • (F γ).val (partAwayFromIdempotent e g) := by
        rw [one_smul]
    _ = (F γ).val (partAwayFromIdempotent e g * e g) := this.symm
    _ = (F γ).val g := by rw [partAwayFromIdempotent_mul_idempotent hS.idem hS.comm]
end AutomorphicCohomology.CosetFunctionRecovery
end
end
section
open AutomorphicCohomology.AwayPartHomomorphism AutomorphicCohomology.CosetFunctionRecovery
set_option linter.unusedVariables false
theorem AutomorphicCohomology.CohomologyBijectionStatements.coInd_holds : AutomorphicCohomology.CohomologyBijectionStatements.CoInd := by
  intro Λ T T' Γ 𝒢 M _ _ _ _ _ _ _ _ ι K Kp Γ' e κ 𝓜 ev a ρ hS hW hinj hran hev hκ1 hρ
  refine ⟨bHom (a := a) hS hκ1 hran, fun x g => rfl, fun γ x => b_rho hS hκ1 hran hρ hev γ x, fun F hF => ?_⟩
  obtain ⟨x, hx⟩ := fAt_mem hS hκ1 hran hρ hW F hF
  refine ⟨x, fun γ => b_fAt hS hκ1 hran hev hρ hW F hF x hx γ, fun y hy => hinj (funext fun g => ?_)⟩
  obtain ⟨γ, h⟩ := hW g
  rw [← recov hS hκ1 hran hev F y hy g γ h, ← recov hS hκ1 hran hev F x (b_fAt hS hκ1 hran hev hρ hW F hF x hx) g γ h]
end
