import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.StarRingDefs
import Gln.Reciprocity.RegularWeight.Analysis.HermitianMatrices.ConvexitySublevelSets
import Gln.Reciprocity.RegularWeight.Heights.UnitaryReduction.CellsAndHeights
import Gln.Reciprocity.RegularWeight.Statements.ArithmeticCohomology.GeometricData
import Gln.Functoriality.SmallRank.GroupTheory.ArithmeticGroups.NeatCongruenceSubgroups
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.AdelicGroup
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.FiniteAdeles
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.DoubleCosetCount
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.GeometricSums
section
open Matrix
open scoped ComplexOrder
noncomputable section
namespace UnitaryCusps.InverseQuadraticConcavity
variable {n : ℕ}

abbrev DoubledBlockMatrix (n : ℕ) : Type := Matrix (UnitaryLift.EvenUnitaryIndex n) (UnitaryLift.EvenUnitaryIndex n) ℂ

def mkBlk (A X : Msq n) : DoubledBlockMatrix n := fromBlocks A (A * X) (Xᴴ * A) (A⁻¹ + Xᴴ * A * X)

theorem cont_inv {Y : Type} [TopologicalSpace Y] {f : Y → Msq n} (hf : Continuous f)
    (h : ∀ y, (f y).det ≠ 0) : Continuous fun y => (f y)⁻¹ := by
  simp only [inv_def, Ring.inverse_eq_inv']
  exact (hf.matrix_det.inv₀ h).smul hf.matrix_adjugate

theorem det_inv_ne {Y : Msq n} (h : Y.det ≠ 0) : (Y⁻¹).det ≠ 0 := by
  rw [det_nonsing_inv, Ring.inverse_eq_inv']
  exact inv_ne_zero h

theorem cont_mkBlk {Y : Type} [TopologicalSpace Y] {f g : Y → Msq n} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ y, (f y).det ≠ 0) : Continuous fun y => mkBlk (f y) (g y) :=
  Continuous.matrix_fromBlocks hf (hf.matrix_mul hg) (hg.matrix_conjTranspose.matrix_mul hf)
    ((cont_inv hf h).add ((hg.matrix_conjTranspose.matrix_mul hf).matrix_mul hg))

theorem posDef_diagBlk {A D : Msq n} (hA : A.PosDef) (hD : D.PosDef) :
    (fromBlocks A 0 0 D : DoubledBlockMatrix n).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · refine IsHermitian.fromBlocks hA.isHermitian (by simp) hD.isHermitian
  · have key : star x ⬝ᵥ ((fromBlocks A 0 0 D : DoubledBlockMatrix n) *ᵥ x) =
        star (x ∘ Sum.inl) ⬝ᵥ (A *ᵥ (x ∘ Sum.inl)) + star (x ∘ Sum.inr) ⬝ᵥ (D *ᵥ (x ∘ Sum.inr)) := by
      rw [fromBlocks_mulVec]
      simp [dotProduct, Fintype.sum_sum_type]
    rw [key]
    by_cases h1 : x ∘ Sum.inl = (0 : Fin n → ℂ)
    · have h2 : x ∘ Sum.inr ≠ (0 : Fin n → ℂ) := fun h2 => hx (by
        funext i
        rcases i with i | i
        · exact congrFun h1 i
        · exact congrFun h2 i)
      rw [h1]
      simpa using hD.dotProduct_mulVec_pos h2
    · by_cases h2 : x ∘ Sum.inr = (0 : Fin n → ℂ)
      · rw [h2]
        simpa using hA.dotProduct_mulVec_pos h1
      · exact add_pos (hA.dotProduct_mulVec_pos h1) (hD.dotProduct_mulVec_pos h2)

theorem posDef_mkBlk {A X : Msq n} (hA : A.PosDef) : (mkBlk A X).PosDef := by
  have hu : IsUnit A.det := (isUnit_iff_isUnit_det _).1 hA.isUnit
  have hD := posDef_diagBlk hA hA.inv
  have hL : Function.Injective (fromBlocks 1 X 0 1 : DoubledBlockMatrix n).mulVec :=
    mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 (by simp))
  have := hD.conjTranspose_mul_mul_same hL
  convert this using 1
  simp [mkBlk, fromBlocks_multiply, fromBlocks_conjTranspose, add_comm]

theorem mkBlk_sq {A X : Msq n} (hA : A.PosDef) (hX : Xᴴ = -X) :
    mkBlk A X * UnitaryLift.EvenFormMatrix n ℂ * mkBlk A X = UnitaryLift.EvenFormMatrix n ℂ := by
  have hu : IsUnit A.det := (isUnit_iff_isUnit_det _).1 hA.isUnit
  have hi : A * A⁻¹ = 1 := mul_nonsing_inv A hu
  have hj : A⁻¹ * A = 1 := nonsing_inv_mul A hu
  rw [mkBlk, hX, UnitaryLift.EvenFormMatrix]
  generalize A⁻¹ = Ai at hi hj
  simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.mul_one, zero_add, add_zero]
  have e1 : A * X * A + A * (-X * A) = 0 := by noncomm_ring
  have e2 : A * X * (A * X) + A * (Ai + -X * A * X) = 1 := by
    have : A * (Ai + -X * A * X) = A * Ai - A * X * (A * X) := by noncomm_ring
    rw [this, hi]; abel
  have e3 : (Ai + -X * A * X) * A + -X * A * (-X * A) = 1 := by
    have : (Ai + -X * A * X) * A = Ai * A - X * A * X * A := by noncomm_ring
    rw [this, hj]
    have : -X * A * (-X * A) = X * A * X * A := by noncomm_ring
    rw [this]; abel
  have e4 : (Ai + -X * A * X) * (A * X) + -X * A * (Ai + -X * A * X) = 0 := by
    have h1 : (Ai + -X * A * X) * (A * X) = (Ai * A) * X - X * A * X * A * X := by noncomm_ring
    have h2 : -X * A * (Ai + -X * A * X) = -X * (A * Ai) + X * A * X * A * X := by noncomm_ring
    rw [h1, h2, hi, hj]; noncomm_ring
  rw [e1, e2, e3, e4]

theorem blk_eq {Q : DoubledBlockMatrix n} (hP : Q.PosDef) (hS : Q * UnitaryLift.EvenFormMatrix n ℂ * Q = UnitaryLift.EvenFormMatrix n ℂ) :
    Q.toBlocks₁₁.PosDef ∧ (Q.toBlocks₁₁⁻¹ * Q.toBlocks₁₂)ᴴ = -(Q.toBlocks₁₁⁻¹ * Q.toBlocks₁₂) ∧
      Q = mkBlk Q.toBlocks₁₁ (Q.toBlocks₁₁⁻¹ * Q.toBlocks₁₂) := by
  have hA : Q.toBlocks₁₁.PosDef := hP.submatrix Sum.inl_injective
  have hQ : Q = fromBlocks Q.toBlocks₁₁ Q.toBlocks₁₂ Q.toBlocks₁₂ᴴ Q.toBlocks₂₂ := by
    conv_lhs => rw [← fromBlocks_toBlocks Q]
    congr 1
    ext i j
    exact (congrFun (congrFun hP.isHermitian (.inr i)) (.inl j)).symm
  generalize Q.toBlocks₁₁ = A at hA hQ ⊢
  generalize Q.toBlocks₁₂ = B at hQ ⊢
  generalize Q.toBlocks₂₂ = D at hQ ⊢
  have hu : IsUnit A.det := (isUnit_iff_isUnit_det _).1 hA.isUnit
  have hi : A * A⁻¹ = 1 := mul_nonsing_inv A hu
  have hj : A⁻¹ * A = 1 := nonsing_inv_mul A hu
  have hh : (A⁻¹)ᴴ = A⁻¹ := hA.inv.isHermitian
  rw [hQ, UnitaryLift.EvenFormMatrix] at hS
  simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.mul_one, zero_add, add_zero] at hS
  obtain ⟨e1, e2, -, -⟩ := fromBlocks_inj.1 hS
  have hX : (A⁻¹ * B)ᴴ = -(A⁻¹ * B) := by
    rw [conjTranspose_mul, hh, eq_neg_iff_add_eq_zero]
    have : A⁻¹ * (B * A + A * Bᴴ) * A⁻¹ = A⁻¹ * B * (A * A⁻¹) + (A⁻¹ * A) * (Bᴴ * A⁻¹) := by noncomm_ring
    rw [e1, hi, hj] at this
    simpa [add_comm] using this.symm
  refine ⟨hA, hX, ?_⟩
  rw [hQ, mkBlk, hX]
  have hD : D = A⁻¹ - A⁻¹ * B * B := by
    have : A⁻¹ * (B * B + A * D) = A⁻¹ * B * B + (A⁻¹ * A) * D := by noncomm_ring
    rw [e2, hj] at this
    simp only [Matrix.mul_one, Matrix.one_mul] at this
    exact eq_sub_of_add_eq' this.symm
  have h1 : A * (A⁻¹ * B) = B := by rw [← Matrix.mul_assoc, hi, Matrix.one_mul]
  have h2 : -(A⁻¹ * B) * A = Bᴴ := by
    rw [← hX, conjTranspose_mul, hh, Matrix.mul_assoc, hj, Matrix.mul_one]
  have h3 : A⁻¹ + Bᴴ * (A⁻¹ * B) = D := by
    have : Bᴴ = -(A⁻¹ * B) * A := h2.symm
    rw [this, hD]
    have : -(A⁻¹ * B) * A * (A⁻¹ * B) = -(A⁻¹ * B) * (A * A⁻¹) * B := by noncomm_ring
    rw [this, hi]; noncomm_ring
  rw [h1, h2, h3]

end UnitaryCusps.InverseQuadraticConcavity
end
end
section
open Matrix Topology NumberField
open IwahoriModel (Rank)
open scoped ComplexOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryCusps.InverseQuadraticConcavity

variable [Rank] {E : Type} [Field E] [NumberField E] [IsCMField E]

def chartY (Q : DoubledBlockMatrix Rank.r) : Msq Rank.r := Q.toBlocks₁₁⁻¹
def chartX (Q : DoubledBlockMatrix Rank.r) : Msq Rank.r := Q.toBlocks₁₁⁻¹ * Q.toBlocks₁₂

def chartU (Q : UnitarySymmetricSpace₂.MajorantCell E) : AutomorphicRepresentationsGL.CP E → Msq Rank.r × Msq Rank.r := fun w => (chartY (Q.1 w), chartX (Q.1 w))

def posSet (ι : Type) : Set (ι → Msq Rank.r × Msq Rank.r) := {p | ∀ w, (p w).1.PosDef ∧ (p w).2ᴴ = -(p w).2}

theorem inv_inv_sq {A : Msq Rank.r} (hA : A.PosDef) : A⁻¹⁻¹ = A :=
  nonsing_inv_nonsing_inv A ((isUnit_iff_isUnit_det _).1 hA.isUnit)

theorem chartU_mem (Q : UnitarySymmetricSpace₂.MajorantCell E) : chartU Q ∈ posSet (AutomorphicRepresentationsGL.CP E) := fun w => by
  obtain ⟨hA, hX, -⟩ := blk_eq (Q.2 w).1 (Q.2 w).2
  exact ⟨hA.inv, hX⟩

theorem chartU_surj {p : AutomorphicRepresentationsGL.CP E → Msq Rank.r × Msq Rank.r} (hp : p ∈ posSet (AutomorphicRepresentationsGL.CP E)) : ∃ Q : UnitarySymmetricSpace₂.MajorantCell E, chartU Q = p := by
  refine ⟨⟨fun w => mkBlk (p w).1⁻¹ (p w).2, fun w => ⟨posDef_mkBlk (hp w).1.inv, mkBlk_sq (hp w).1.inv (hp w).2⟩⟩, ?_⟩
  funext w
  have hu : IsUnit ((p w).1⁻¹).det := (isUnit_iff_isUnit_det _).1 (hp w).1.inv.isUnit
  refine Prod.ext ?_ ?_
  · show chartY (mkBlk _ _) = _
    simp [chartY, mkBlk, inv_inv_sq (hp w).1]
  · show chartX (mkBlk _ _) = _
    simp only [chartX, mkBlk, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂]
    rw [← Matrix.mul_assoc, nonsing_inv_mul _ hu, Matrix.one_mul]

theorem convex_posSet (ι : Type) : Convex ℝ (posSet ι) := fun p hp q hq a b ha hb hab w => by
  refine ⟨posDef_comb (hp w).1 (hq w).1 ha hb hab, ?_⟩
  have e1 := (hp w).2
  have e2 := (hq w).2
  show (a • (p w).2 + b • (q w).2)ᴴ = -(a • (p w).2 + b • (q w).2)
  rw [conjTranspose_add, conjTranspose_smul, conjTranspose_smul, e1, e2]
  simp [add_comm]

theorem chartU_cont : Continuous (chartU : UnitarySymmetricSpace₂.MajorantCell E → _) := by
  refine continuous_pi fun w => ?_
  have hq : Continuous fun Q : UnitarySymmetricSpace₂.MajorantCell E => Q.1 w := (continuous_apply w).comp continuous_subtype_val
  have h1 : Continuous fun Q : UnitarySymmetricSpace₂.MajorantCell E => (Q.1 w).toBlocks₁₁ :=
    continuous_matrix fun i j => hq.matrix_elem (.inl i) (.inl j)
  have h2 : Continuous fun Q : UnitarySymmetricSpace₂.MajorantCell E => (Q.1 w).toBlocks₁₂ :=
    continuous_matrix fun i j => hq.matrix_elem (.inl i) (.inr j)
  have h3 := cont_inv h1 fun Q => (Q.1 w).toBlocks₁₁ |> fun _ =>
    ((isUnit_iff_isUnit_det _).1 (blk_eq (Q.2 w).1 (Q.2 w).2).1.isUnit).ne_zero
  exact h3.prodMk (h3.matrix_mul h2)

theorem chartU_emb : IsEmbedding (chartU : UnitarySymmetricSpace₂.MajorantCell E → _) := by
  let W := {p : AutomorphicRepresentationsGL.CP E → Msq Rank.r × Msq Rank.r // ∀ w, (p w).1.det ≠ 0}
  let G : W → (AutomorphicRepresentationsGL.CP E → DoubledBlockMatrix Rank.r) := fun p w => mkBlk (p.1 w).1⁻¹ (p.1 w).2
  let F : UnitarySymmetricSpace₂.MajorantCell E → W := fun Q => ⟨chartU Q, fun w => ((isUnit_iff_isUnit_det _).1 (chartU_mem Q w).1.isUnit).ne_zero⟩
  have cF : Continuous F := chartU_cont.subtype_mk _
  have cG : Continuous G := by
    refine continuous_pi fun w => ?_
    have h1 : Continuous fun p : W => (p.1 w).1 :=
      continuous_fst.comp ((continuous_apply w).comp continuous_subtype_val)
    have h2 : Continuous fun p : W => (p.1 w).2 :=
      continuous_snd.comp ((continuous_apply w).comp continuous_subtype_val)
    exact cont_mkBlk (cont_inv h1 fun p => p.2 w) h2 fun p => det_inv_ne (p.2 w)
  have hgf : G ∘ F = Subtype.val := by
    funext Q w
    obtain ⟨hA, -, e⟩ := blk_eq (Q.2 w).1 (Q.2 w).2
    show mkBlk (chartY (Q.1 w))⁻¹ (chartX (Q.1 w)) = Q.1 w
    rw [chartY, inv_inv_sq hA, chartX, ← e]
  have hE : IsEmbedding (G ∘ F) := by rw [hgf]; exact IsEmbedding.subtypeVal
  exact IsEmbedding.subtypeVal.comp (IsEmbedding.of_comp cF cG hE)

theorem quad_elim (Q : DoubledBlockMatrix Rank.r) (y : Fin Rank.r → ℂ) :
    star (Sum.elim y 0 : UnitaryLift.EvenUnitaryIndex Rank.r → ℂ) ⬝ᵥ (Q *ᵥ Sum.elim y 0) = star y ⬝ᵥ (Q.toBlocks₁₁ *ᵥ y) := by
  simp [dotProduct, mulVec, Fintype.sum_sum_type, toBlocks₁₁]

def atPlace (w : AutomorphicRepresentationsGL.CP E) (x : Fin Rank.r → E) : Fin Rank.r → ℂ := fun i => AutomorphicRepresentationsGL.coE w (x i)

theorem archHeightUnitary_eq (Q : UnitarySymmetricSpace₂.MajorantCell E) (x : Fin Rank.r → E) :
    UnitarySymmetricSpace₂.archimedeanHeight Q.1 (Sum.elim x (0 : Fin Rank.r → E)) = ∏ w, invQuadraticValue (atPlace w x) (chartU Q w).1 := by
  refine Finset.prod_congr rfl fun w _ => ?_
  have hv : (fun i => AutomorphicRepresentationsGL.coE w (Sum.elim x (0 : Fin Rank.r → E) i)) = (Sum.elim (atPlace w x) 0 : UnitaryLift.EvenUnitaryIndex Rank.r → ℂ) := by
    funext i
    rcases i with i | i <;> simp [atPlace]
  rw [hv, quad_elim, invQuadraticValue]
  show _ = (_ ⬝ᵥ ((chartY (Q.1 w))⁻¹ *ᵥ _)).re
  rw [chartY, inv_inv_sq (blk_eq (Q.2 w).1 (Q.2 w).2).1]

theorem image_eq (x : Fin Rank.r → E) (c : ℝ) : chartU '' {Q : UnitarySymmetricSpace₂.MajorantCell E | UnitarySymmetricSpace₂.archimedeanHeight Q.1 (Sum.elim x (0 : Fin Rank.r → E)) < c} =
    {p | p ∈ posSet (AutomorphicRepresentationsGL.CP E) ∧ ∏ w, invQuadraticValue (atPlace w x) (p w).1 < c} := by
  ext p
  constructor
  · rintro ⟨Q, hQ, rfl⟩
    refine ⟨chartU_mem Q, ?_⟩
    rw [← archHeightUnitary_eq]
    exact hQ
  · rintro ⟨hp, h⟩
    obtain ⟨Q, rfl⟩ := chartU_surj hp
    refine ⟨Q, ?_, rfl⟩
    show UnitarySymmetricSpace₂.archimedeanHeight Q.1 _ < c
    rw [archHeightUnitary_eq]
    exact h

theorem conv_img (x : Fin Rank.r → E) {c : ℝ} (c0 : 0 < c) :
    Convex ℝ (chartU '' {Q : UnitarySymmetricSpace₂.MajorantCell E | UnitarySymmetricSpace₂.archimedeanHeight Q.1 (Sum.elim x (0 : Fin Rank.r → E)) < c}) := by
  rw [image_eq]
  by_cases hx : x = 0
  · have h0 : ∀ (w : AutomorphicRepresentationsGL.CP E) (Y : Msq Rank.r), invQuadraticValue (atPlace w x) Y = 0 := fun w Y => by
      have : atPlace w x = 0 := by funext i; simp [atPlace, hx]
      simp [invQuadraticValue, this]
    simp only [h0]
    by_cases h : ∏ _w : AutomorphicRepresentationsGL.CP E, (0 : ℝ) < c
    · convert convex_posSet (AutomorphicRepresentationsGL.CP E) using 1
      ext p
      exact and_iff_left h
    · convert convex_empty (𝕜 := ℝ) (E := AutomorphicRepresentationsGL.CP E → Msq Rank.r × Msq Rank.r) using 1
      ext p
      exact ⟨fun q => h q.2, False.elim⟩
  · have hw : ∀ w : AutomorphicRepresentationsGL.CP E, atPlace w x ≠ 0 := fun w h => hx (by
      funext i
      have := congrFun h i
      simpa [atPlace] using this)
    refine conv_prod (C := posSet (AutomorphicRepresentationsGL.CP E)) (fun w p => invQuadraticValue (atPlace w x) (p w).1) (fun w p hp => qvalue_pos (hp w).1 (hw w))
      (fun w => ⟨convex_posSet _, fun p hp q hq a b ha hb hab => ?_⟩) (convex_posSet _) c0
    exact concave_inv_invQuadraticValue (hw w) (hp w).1 (hq w).1 ha hb hab

end UnitaryCusps.InverseQuadraticConcavity
end
end
section
open Matrix Topology Filter NumberField
open IwahoriModel (Rank)
open scoped ComplexOrder
noncomputable section
namespace UnitaryCusps
namespace InverseQuadraticConcavity

theorem nonempty_complex_place_of_isCMField (E : Type) [Field E] [NumberField E] [IsCMField E] : Nonempty (AutomorphicRepresentationsGL.CP E) :=
  ⟨⟨Classical.arbitrary _, NumberField.IsTotallyComplex.isComplex _⟩⟩

theorem small_t {ι S : Type} [Fintype ι] [Nonempty ι] (s : Finset S) (n : S → ι → ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ t : ℝ, 0 < t ∧ ∀ x ∈ s, ∏ w, (t * n x w) < c := by
  have h : ∀ x ∈ s, ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∏ w, (t * n x w) < c := fun x _ => by
    have hk : Fintype.card ι ≠ 0 := Fintype.card_ne_zero
    have ht : Tendsto (fun t : ℝ => ∏ w, (t * n x w)) (nhds 0) (nhds 0) := by
      have hcont : Continuous fun t : ℝ => ∏ w, (t * n x w) := by fun_prop
      have h0 := hcont.tendsto 0
      simpa [Finset.prod_mul_distrib, hk] using h0
    exact (ht.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hc)
  obtain ⟨t, h1, h2⟩ := (((eventually_all_finset s).2 h).and self_mem_nhdsWithin).exists
  exact ⟨t, h2, h1⟩

theorem exists_lin (V : Type) [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V] : ∃ r : ℕ, Nonempty (V ≃L[ℝ] (Fin r → ℝ)) :=
  ⟨Module.finrank ℝ V, ⟨ContinuousLinearEquiv.ofFinrankEq (by simp)⟩⟩

theorem qvalue_scalar {n : ℕ} {t : ℝ} (ht : 0 < t) (x : Fin n → ℂ) :
    invQuadraticValue x (((t⁻¹ : ℝ) : ℂ) • (1 : Msq n)) = t * (star x ⬝ᵥ x).re := by
  have hc : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have e : (((t⁻¹ : ℝ) : ℂ) • (1 : Msq n))⁻¹ = (t : ℂ) • (1 : Msq n) := by
    refine inv_eq_left_inv ?_
    rw [smul_mul_smul_comm, Matrix.mul_one, Complex.ofReal_inv, mul_inv_cancel₀ hc, one_smul]
  rw [invQuadraticValue, e, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]

end InverseQuadraticConcavity

namespace UnitarySymmetricSpace₂
open InverseQuadraticConcavity IwahoriModel

theorem unitaryConvexity_holds : UnitaryConvexity := by
  intro _ E _ _ _
  obtain ⟨r, ⟨ψ⟩⟩ := exists_lin (AutomorphicRepresentationsGL.CP E → Msq Rank.r × Msq Rank.r)
  refine ⟨r, ψ ∘ chartU, ψ.toHomeomorph.isEmbedding.comp chartU_emb, fun c hc => ⟨fun x => ?_, fun s => ?_⟩⟩
  · rw [Set.image_comp]
    exact (conv_img x hc).linear_image ψ.toLinearEquiv.toLinearMap
  · have := nonempty_complex_place_of_isCMField E
    obtain ⟨t, ht, h⟩ := small_t s (fun x w => (star (atPlace w x) ⬝ᵥ atPlace w x).re) hc
    have hp : (fun _ : AutomorphicRepresentationsGL.CP E => ((((t⁻¹ : ℝ) : ℂ) • (1 : Msq Rank.r), (0 : Msq Rank.r)) : Msq Rank.r × Msq Rank.r)) ∈ posSet (AutomorphicRepresentationsGL.CP E) :=
      fun w => ⟨PosDef.one.smul (Complex.zero_lt_real.2 (inv_pos.2 ht)), by simp⟩
    obtain ⟨Q, hQ⟩ := chartU_surj hp
    refine ⟨Q, fun x hx => ?_⟩
    rw [archHeightUnitary_eq, hQ]
    simpa only [qvalue_scalar ht] using h x hx

end UnitarySymmetricSpace₂
end UnitaryCusps
end
end
section
open NumberField Matrix IsDedekindDomain
open AdelicSymplecticBasics (Pl Fv)
open ModularityOverCMFields.CongruenceSubgroupTorsion (Bd nat_le val_ne expand)
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryCusps.GeneralLinearApproximation
variable {F Γ₀ ι : Type} [Field F] [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation F Γ₀}
  [Fintype ι] [DecidableEq ι]

theorem core_small {y : Matrix ι ι F} {n : ℕ} {s : Γ₀} (hn : (1 + y) ^ n = 1) (hy : ∀ i j, v (y i j) ≤ s)
    (hs : s < v (n : F)) : y = 0 := by
  by_contra hne
  obtain ⟨i1, j1, hij⟩ : ∃ i j, y i j ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (Matrix.ext h)
  obtain ⟨⟨i, j⟩, -, hm⟩ := Finset.exists_max_image (Finset.univ : Finset (ι × ι)) (fun q => v (y q.1 q.2))
    ⟨(i1, j1), Finset.mem_univ _⟩
  set r := v (y i j) with hrdef
  have hB : Bd v r y := fun a b => hm (a, b) (Finset.mem_univ _)
  have hr0 : 0 < r := lt_of_lt_of_le (zero_lt_iff.2 ((v.ne_zero_iff).2 hij)) (hB i1 j1)
  have hrn : r < v (n : F) := lt_of_le_of_lt (hy i j) hs
  have hr1 : r < 1 := lt_of_lt_of_le hrn (nat_le v n)
  have hB1 : Bd v 1 y := fun a b => (lt_of_le_of_lt (hB a b) hr1).le
  obtain ⟨W, hW, e⟩ := expand hB1 n
  rw [hn] at e
  have e2 : n • y = -((n.choose 2) • (y * y) + y * y * y * W) := by
    rw [eq_neg_iff_add_eq_zero]
    have h0 : (1 : Matrix ι ι F) + (n • y + ((n.choose 2) • (y * y) + y * y * y * W)) = 1 := by
      rw [← add_assoc, ← add_assoc]; exact e.symm
    exact add_eq_left.1 h0
  have e3 := congrFun (congrFun e2 i) j
  simp only [Matrix.smul_apply, Matrix.neg_apply, Matrix.add_apply] at e3
  simp only [nsmul_eq_mul] at e3
  have hrr' : r * r ≤ r := mul_le_of_le_one_right' hr1.le
  have hrr : r * r < v (n : F) := lt_of_le_of_lt hrr' hrn
  have l1 : v ((n.choose 2 : ℕ) : F) * v ((y * y) i j) < v (n : F) * r := by
    calc _ ≤ 1 * (r * r) := mul_le_mul' (nat_le v _) ((hB.mul hB) i j)
      _ = r * r := one_mul _
      _ < v (n : F) * r := mul_lt_mul_of_pos_right hrn hr0
  have l2 : v ((y * y * y * W) i j) < v (n : F) * r := by
    calc _ ≤ r * r * r * 1 := (((hB.mul hB).mul hB).mul hW) i j
      _ = (r * r) * r := mul_one _
      _ < v (n : F) * r := mul_lt_mul_of_pos_right hrr hr0
  have : v (n : F) * r < v (n : F) * r := by
    conv_lhs => rw [hrdef, ← map_mul, e3, Valuation.map_neg]
    refine lt_of_le_of_lt (v.map_add _ _) (max_lt ?_ l2)
    rwa [map_mul]
  exact lt_irrefl _ this

theorem cong_mul {s : Γ₀} (hs : s ≤ 1) {x y : Matrix ι ι F} (hx : Bd v s (x - 1)) (hy : Bd v s (y - 1)) :
    Bd v s (x * y - 1) := by
  have e : x * y - 1 = (x - 1) + (y - 1) + (x - 1) * (y - 1) := by noncomm_ring
  rw [e]
  refine (hx.add hy).add fun i j => ((hx.mul hy) i j).trans ?_
  exact mul_le_of_le_one_right' hs

theorem cong_pow {s : Γ₀} (hs : s ≤ 1) {x : Matrix ι ι F} (hx : Bd v s (x - 1)) (n : ℕ) : Bd v s (x ^ n - 1) := by
  induction n with
  | zero => intro i j; simp
  | succ n ih => rw [pow_succ]; exact cong_mul hs ih hx

theorem prime_pow {G : Type} [Group G] {g : G} (hf : IsOfFinOrder g) (hne : g ≠ 1) :
    ∃ d q : ℕ, q.Prime ∧ (g ^ d) ^ q = 1 ∧ g ^ d ≠ 1 := by
  have hm0 : 0 < orderOf g := hf.orderOf_pos
  have hm1 : orderOf g ≠ 1 := fun e => hne (orderOf_eq_one_iff.1 e)
  have hl := Nat.minFac_prime hm1
  obtain ⟨d, hd⟩ := Nat.minFac_dvd (orderOf g)
  refine ⟨d, _, hl, ?_, ?_⟩
  · rw [← pow_mul, mul_comm, ← hd, pow_orderOf_eq_one]
  · intro h1
    have hd0 : 0 < d := by
      rcases Nat.eq_zero_or_pos d with rfl | h0
      · rw [mul_zero] at hd; omega
      · exact h0
    have h2 := Nat.le_of_dvd hd0 (orderOf_dvd_of_pow_eq_one h1)
    have h3 := hl.two_le
    nlinarith

theorem congruenceTorsionFree_holds : IntegralDuality.CongruenceTorsionFree := by
  intro E ι _ _ _ _ w p g hp hpw hg hfin
  by_contra hne
  obtain ⟨d, q, hq, hpow, hne'⟩ := prime_pow hfin hne
  set c := Valued.v ((p : ℕ) : Fv E w) with hcdef
  have hc1 : c < 1 := by
    have e : ((p : ℕ) : Fv E w) = algebraMap (𝓞 E) (Fv E w) (p : 𝓞 E) := by simp
    have e2 := w.valuedAdicCompletion_eq_valuation (K := E) (p : 𝓞 E)
    rw [HeightOneSpectrum.valuation_of_algebraMap] at e2
    rw [hcdef, e]
    refine lt_of_eq_of_lt e2 ?_
    exact (w.intValuation_lt_one_iff_mem _).2 hpw
  have hp0 : ((p : ℕ) : Fv E w) ≠ 0 := by
    rw [← map_natCast (algebraMap E (Fv E w))]
    exact (map_ne_zero _).2 (Nat.cast_ne_zero.2 hp.ne_zero)
  have hc0 : 0 < c := zero_lt_iff.2 ((Valued.v).ne_zero_iff.2 hp0)
  have hcc : c * c < c := by simpa using mul_lt_mul_of_pos_left hc1 hc0
  have hs1 : c * c ≤ 1 := (hcc.trans hc1).le
  have hBg : Bd Valued.v (c * c) (g.val - 1) := fun i j => by
    rw [Matrix.sub_apply]
    simpa [map_pow, pow_two, hcdef] using hg i j
  have hB := cong_pow hs1 hBg d
  rw [← Units.val_pow_eq_pow_val] at hB
  have hy : (1 + ((g ^ d).val - 1)) ^ q = 1 := by
    rw [add_sub_cancel, ← Units.val_pow_eq_pow_val, hpow, Units.val_one]
  have hs : c * c < Valued.v ((q : ℕ) : Fv E w) := by
    by_cases hqp : q = p
    · subst hqp; exact hcc
    · rw [val_ne hp hq hqp hc1 hcdef.symm]; exact hcc.trans hc1
  have h0 := core_small hy hB hs
  exact hne' (Units.ext (by rw [Units.val_one]; exact sub_eq_zero.1 h0))
end UnitaryCusps.GeneralLinearApproximation
end
end
section
open NumberField Matrix IsDedekindDomain Topology
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (GLa rationalToAdelicGL₅ localComponentGL prodGL)
open Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryCusps.GeneralLinearApproximation
section idem
variable {A ι : Type} [CommRing A] [Fintype ι] [DecidableEq ι]
def idempotentMatrixHom (ε : A) (h : ε * ε = ε) : Matrix ι ι A →* Matrix ι ι A where
  toFun M := ε • M + (1 - ε) • 1
  map_one' := by rw [← add_smul, add_sub_cancel, one_smul]
  map_mul' M N := by
    have h1 : ε * (1 - ε) = 0 := by rw [mul_sub, mul_one, h, sub_self]
    have h2 : (1 - ε) * ε = 0 := by rw [mul_comm, h1]
    have h3 : (1 - ε) * (1 - ε) = 1 - ε := by rw [sub_mul, one_mul, h1, sub_zero]
    simp only [Matrix.add_mul, Matrix.mul_add, smul_mul_smul_comm, Matrix.mul_one, Matrix.one_mul, h, h1, h2, h3,
      zero_smul, add_zero, zero_add]
theorem idempotentMatrixHom_apply (ε : A) (h : ε * ε = ε) (M : Matrix ι ι A) : idempotentMatrixHom ε h M = ε • M + (1 - ε) • 1 := rfl
end idem
variable {E : Type} [Field E] [NumberField E] {ι : Type} [Fintype ι] [DecidableEq ι]
def finiteAdeleIdempotent (S : Finset (Pl E)) : AutomorphicRepresentationsGL.FiniteAdeles₄ E :=
  AutomorphicRepresentationsGL.FiniteAdeles₄.mk' (fun v => if v ∈ S then 1 else 0) (Filter.Eventually.of_forall fun v => by split_ifs <;> simp)
theorem ev_eps (S : Finset (Pl E)) (v : Pl E) : AutomorphicRepresentationsGL.ev v (finiteAdeleIdempotent S) = if v ∈ S then 1 else 0 := rfl
theorem eps_idem (S : Finset (Pl E)) : finiteAdeleIdempotent S * finiteAdeleIdempotent S = finiteAdeleIdempotent S :=
  AutomorphicRepresentationsGL.ext_ev fun v => by rw [map_mul, ev_eps]; split_ifs <;> simp
def generalLinearSPart₂ (S : Finset (Pl E)) : GL ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E) →* GL ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E) := Units.map (idempotentMatrixHom (finiteAdeleIdempotent S) (eps_idem S))
theorem component_generalLinearSPart (S : Finset (Pl E)) (g : GL ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) (w : Pl E) :
    localComponentGL w (generalLinearSPart₂ S g) = if w ∈ S then localComponentGL w g else 1 := by
  apply Units.ext
  ext i j
  by_cases hw : w ∈ S
  · rw [if_pos hw]
    simp [localComponentGL, generalLinearSPart₂, idempotentMatrixHom_apply, ev_eps, hw, Matrix.one_apply]
    split_ifs <;> simp [map_sub, ev_eps, hw]
  · rw [if_neg hw]
    simp [localComponentGL, generalLinearSPart₂, idempotentMatrixHom_apply, ev_eps, hw, Matrix.one_apply]
    split_ifs <;> simp [map_sub, ev_eps, hw]
theorem gl_ext {x y : GL ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E)} (h : ∀ w, localComponentGL w x = localComponentGL w y) : x = y :=
  Units.ext (Matrix.ext fun i j => AutomorphicRepresentationsGL.ext_ev fun w => by
    have := congrArg (fun u : GL ι (Fv E w) => u.val i j) (h w)
    simpa [localComponentGL] using this)

section approx
variable {E : Type} [Field E] [NumberField E] {ι : Type} [Fintype ι] [DecidableEq ι]
theorem gl_emb_v (w : Pl E) : IsEmbedding (Units.val : GL ι (Fv E w) → Matrix ι ι (Fv E w)) :=
  Units.isEmbedding_val_mk' (f := Inv.inv) (fun A hA => (continuousAt_matrix_inv A (by
    have h0 : A.det ≠ 0 := ((isUnit_iff_isUnit_det A).1 hA).ne_zero
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ h0)).continuousWithinAt) fun u => (coe_units_inv u).symm
theorem nbhd_v (w : Pl E) (J : Subgroup (GL ι (Fv E w))) (hJ : IsOpen (J : Set (GL ι (Fv E w))))
    (h : GL ι (Fv E w)) : ∃ V : Set (Matrix ι ι (Fv E w)), IsOpen V ∧ (h⁻¹).val ∈ V ∧
      ∀ M ∈ V, ∃ u : GL ι (Fv E w), u.val = M ∧ u * h ∈ J := by
  have hT : IsOpen ((fun u => u * h) ⁻¹' (J : Set (GL ι (Fv E w)))) := hJ.preimage (continuous_mul_const h)
  obtain ⟨V', hV', e⟩ := (gl_emb_v w).isOpen_iff.1 hT
  have hD : IsOpen {M : Matrix ι ι (Fv E w) | M.det ≠ 0} :=
    isOpen_compl_singleton.preimage (continuous_id.matrix_det)
  refine ⟨V' ∩ {M | M.det ≠ 0}, hV'.inter hD, ⟨?_, ?_⟩, ?_⟩
  · have : h⁻¹ ∈ (fun u => u * h) ⁻¹' (J : Set (GL ι (Fv E w))) := by
      simp only [Set.mem_preimage, inv_mul_cancel, SetLike.mem_coe]; exact one_mem _
    rw [← e] at this; exact this
  · exact ((isUnit_iff_isUnit_det _).1 (h⁻¹).isUnit).ne_zero
  · rintro M ⟨hM, hd⟩
    refine ⟨GeneralLinearGroup.mkOfDetNeZero M hd, rfl, ?_⟩
    have : GeneralLinearGroup.mkOfDetNeZero M hd ∈ (Units.val ⁻¹' V' : Set (GL ι (Fv E w))) := hM
    rw [e] at this; exact this
theorem approx (S : Finset (Pl E)) (J : ∀ w, Subgroup (GL ι (Fv E w))) (hJ : ∀ w, IsOpen (J w : Set (GL ι (Fv E w))))
    (g : GL ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) : ∃ γ : GL ι E,
      ∀ w ∈ S, localComponentGL w (GeneralLinearGroup.map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) γ * g) ∈ J w := by
  choose V hVo hVm hVu using fun w => nbhd_v w (J w) (hJ w) (localComponentGL w g)
  let U : Set (ι → ι → AutomorphicRepresentationsGL.FiniteAdeles₄ E) := ⋂ w ∈ S, (fun M => (Matrix.of M).map (AutomorphicRepresentationsGL.ev w)) ⁻¹' V w
  have hU : IsOpen U := isOpen_biInter_finset fun w _ =>
    (hVo w).preimage (continuous_id.matrix_map (AutomorphicRepresentationsGL.ev_cont w))
  have hgU : (fun i j => (g⁻¹).val i j) ∈ U := by
    refine Set.mem_iInter₂.2 fun w _ => ?_
    have : (Matrix.of fun i j => (g⁻¹).val i j).map (AutomorphicRepresentationsGL.ev w) = ((localComponentGL w g)⁻¹).val := by
      rw [← map_inv]; rfl
    simp only [Set.mem_preimage]; rw [this]; exact hVm w
  have hd : DenseRange (fun M : ι → ι → E => fun i j => algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (M i j)) :=
    DenseRange.piMap fun _ => DenseRange.piMap fun _ => AutomorphicRepresentationsGL.strongApproximation_finiteAdeles
  obtain ⟨M0, hM0⟩ := hd.exists_mem_open hU ⟨_, hgU⟩
  refine ⟨if h0 : (Matrix.of M0).det = 0 then 1 else GeneralLinearGroup.mkOfDetNeZero (Matrix.of M0) h0, fun w hw => ?_⟩
  obtain ⟨u, hu, huJ⟩ := hVu w _ (Set.mem_iInter₂.1 hM0 w hw)
  have hdu : u.val.det ≠ 0 := ((isUnit_iff_isUnit_det _).1 u.isUnit).ne_zero
  have hM : ((AutomorphicRepresentationsGL.ev w).comp (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E))).mapMatrix (Matrix.of M0) = u.val := hu.symm
  have h0 : (Matrix.of M0).det ≠ 0 := fun h0 => hdu (by
    rw [← hM, ← RingHom.map_det, h0, map_zero])
  rw [dif_neg h0, map_mul]
  convert huJ using 2
  exact Units.ext hM
end approx

theorem partGL_holds : IntegralDuality.PartGL := by
  intro E _ _ N S
  refine ⟨generalLinearSPart₂ S, fun g w => component_generalLinearSPart S g w, fun g => gl_ext fun w => ?_, fun g h he => gl_ext fun w => ?_, ?_⟩
  · by_cases hw : w ∈ S <;> simp [component_generalLinearSPart, hw]
  · rw [map_mul, map_mul, component_generalLinearSPart]
    by_cases hw : w ∈ S
    · have := congrArg (localComponentGL w) he
      rw [component_generalLinearSPart, if_pos hw, map_one] at this
      rw [if_pos hw, this, mul_one, one_mul]
    · rw [if_neg hw, one_mul, mul_one]
  · rintro K ⟨-, J, hJ, hJK⟩ g
    obtain ⟨γ, hγ⟩ := approx S J (fun w => (hJ.1 w).1) g
    refine ⟨γ, hJK (Subgroup.mem_iInf.2 fun w => ?_)⟩
    rw [Subgroup.mem_comap, component_generalLinearSPart]
    split_ifs with hw
    · exact hγ w hw
    · exact one_mem _
end UnitaryCusps.GeneralLinearApproximation
end
end
section
namespace UnitaryCusps.UnitarySymmetricSpace₂
theorem partGL : IntegralDuality.PartGL := UnitaryCusps.GeneralLinearApproximation.partGL_holds
theorem congruenceTorsionFree_holds₃ : IntegralDuality.CongruenceTorsionFree := UnitaryCusps.GeneralLinearApproximation.congruenceTorsionFree_holds
end UnitaryCusps.UnitarySymmetricSpace₂
end
section
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUq UUa rationalToAdelicUnitary₂ unitaryLocalComponent unitaryProductLevel₂)
set_option linter.unusedSectionVars false
noncomputable section
open Classical
namespace UnitaryCusps.UnitarySymmetricSpace₂.UnitaryWeakApproximation
variable {E : Type} [Field E] [NumberField E]
def indicatorAdele (S : Finset (Pl E)) : AutomorphicRepresentationsGL.FiniteAdeles₄ E :=
  AutomorphicRepresentationsGL.FiniteAdeles₄.mk' (fun w => if w ∈ S then 1 else 0) (.of_forall fun w => by split_ifs <;> simp)
theorem ev_indicatorAdele (S : Finset (Pl E)) (w : Pl E) : AutomorphicRepresentationsGL.ev w (indicatorAdele S) = if w ∈ S then 1 else 0 := rfl
theorem indicatorAdele_mul_self (S : Finset (Pl E)) : indicatorAdele S * indicatorAdele S = indicatorAdele S :=
  AutomorphicRepresentationsGL.ext_ev fun w => by rw [map_mul, ev_indicatorAdele]; split_ifs <;> simp
theorem idem_cases {F : Type} [Field F] {z : F} (h : z * z = z) : z = 0 ∨ z = 1 := by
  rcases mul_eq_zero.1 (show z * (z - 1) = 0 by rw [mul_sub, h, mul_one, sub_self]) with h | h
  · exact .inl h
  · exact .inr (sub_eq_zero.1 h)
theorem star_indicatorAdele [IsCMField E] (S : Finset (Pl E)) (hS : ∀ w, UnitaryLift.cP w ∈ S ↔ w ∈ S) : star (indicatorAdele S) = indicatorAdele S := by
  apply AutomorphicRepresentationsGL.ext_ev fun u => ?_
  have hv := (UnitaryLift.cA E).val (indicatorAdele S) (UnitaryLift.cP u)
  rw [show AutomorphyLiftingStatement.conjPlace E (UnitaryLift.cP u) = u from AutomorphyLiftingStatement.cPl_cPl u] at hv
  have hs : star (indicatorAdele S) = (UnitaryLift.cA E).c (indicatorAdele S) := rfl
  have hid : AutomorphicRepresentationsGL.ev u (star (indicatorAdele S)) * AutomorphicRepresentationsGL.ev u (star (indicatorAdele S)) = AutomorphicRepresentationsGL.ev u (star (indicatorAdele S)) := by
    rw [← map_mul, ← star_mul', indicatorAdele_mul_self]
  change Valued.v (AutomorphicRepresentationsGL.ev u (star (indicatorAdele S))) = Valued.v (AutomorphicRepresentationsGL.ev (UnitaryLift.cP u) (indicatorAdele S)) at hv
  rw [ev_indicatorAdele]
  rw [ev_indicatorAdele] at hv
  have hu := hS u
  rcases idem_cases hid with h | h <;> rw [h] at hv ⊢ <;> split_ifs at hv ⊢ <;> simp_all
end UnitaryCusps.UnitarySymmetricSpace₂.UnitaryWeakApproximation

namespace UnitaryCusps.UnitarySymmetricSpace₂.UnitaryWeakApproximation
variable {E : Type} [Field E] [NumberField E] [IsCMField E] [Rank]
theorem indicatorAdele_mul_one_sub (S : Finset (Pl E)) : indicatorAdele S * (1 - indicatorAdele S) = 0 := by rw [mul_sub, mul_one, indicatorAdele_mul_self, sub_self]
theorem one_sub_mul_indicatorAdele (S : Finset (Pl E)) : (1 - indicatorAdele S) * indicatorAdele S = 0 := by rw [mul_comm, indicatorAdele_mul_one_sub]
theorem one_sub_indicatorAdele_mul_self (S : Finset (Pl E)) : (1 - indicatorAdele S) * (1 - indicatorAdele S) = 1 - indicatorAdele S := by
  rw [sub_mul, one_mul, indicatorAdele_mul_one_sub, sub_zero]
def unitarySPartMatrix (S : Finset (Pl E)) (g : UUa E) : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ E) :=
  indicatorAdele S • UnitaryLift.mat g + (1 - indicatorAdele S) • (1 : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))
theorem unitarySPartMatrix_mul (S : Finset (Pl E)) (g h : UUa E) : unitarySPartMatrix S g * unitarySPartMatrix S h = unitarySPartMatrix S (g * h) := by
  simp only [unitarySPartMatrix, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul, Matrix.mul_one,
    indicatorAdele_mul_self, indicatorAdele_mul_one_sub, one_sub_mul_indicatorAdele, one_sub_indicatorAdele_mul_self, zero_smul, add_zero, zero_add]
  rfl
theorem unitarySPartMatrix_unitary (S : Finset (Pl E)) (hS : ∀ w, UnitaryLift.cP w ∈ S ↔ w ∈ S) (g : UUa E) :
    unitarySPartMatrix S g * UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ E) * (unitarySPartMatrix S g)ᴴ = UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ E) := by
  have hM : UnitaryLift.mat g * UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ E) * (UnitaryLift.mat g)ᴴ = UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ E) := g.2
  have h1 : star (indicatorAdele S) = indicatorAdele S := star_indicatorAdele S hS
  have h2 : star (1 - indicatorAdele S) = 1 - indicatorAdele S := by rw [star_sub, star_one, h1]
  simp only [unitarySPartMatrix, conjTranspose_add, conjTranspose_smul, conjTranspose_one, h1, h2, add_mul, mul_add, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, Matrix.one_mul, Matrix.mul_one, indicatorAdele_mul_self, indicatorAdele_mul_one_sub, one_sub_mul_indicatorAdele, one_sub_indicatorAdele_mul_self,
    zero_smul, add_zero, zero_add, hM, ← add_smul, add_sub_cancel, one_smul]
def unitarySPart₂ (S : Finset (Pl E)) (hS : ∀ w, UnitaryLift.cP w ∈ S ↔ w ∈ S) : UUa E →* UUa E where
  toFun g := UnitaryLift.mkU UnitaryLift.evenFormMatrix_mul_self (unitarySPartMatrix S g) (unitarySPartMatrix_unitary S hS g)
  map_one' := Subtype.ext (Units.ext (by
    show unitarySPartMatrix S 1 = 1
    simp only [unitarySPartMatrix]
    rw [show UnitaryLift.mat (1 : UUa E) = 1 from rfl, ← add_smul, add_sub_cancel, one_smul]))
  map_mul' g h := Subtype.ext (Units.ext (unitarySPartMatrix_mul S g h).symm)
theorem unitarySPart_val (S : Finset (Pl E)) (hS) (g : UUa E) : UnitaryLift.mat (unitarySPart₂ S hS g) = unitarySPartMatrix S g := rfl
end UnitaryCusps.UnitarySymmetricSpace₂.UnitaryWeakApproximation

namespace UnitaryCusps.UnitarySymmetricSpace₂.UnitaryWeakApproximation
variable {E : Type} [Field E] [NumberField E] [IsCMField E] [Rank]
theorem component_unitarySPart (S : Finset (Pl E)) (hS) (w : Pl E) (g : UUa E) :
    ArithmeticGroupCohomology.localComponentGL w (unitarySPart₂ S hS g).1 = if w ∈ S then ArithmeticGroupCohomology.localComponentGL w g.1 else 1 := by
  split_ifs with h
  · apply Units.ext; refine Matrix.ext fun i j => ?_
    change AutomorphicRepresentationsGL.ev w (unitarySPartMatrix S g i j) = AutomorphicRepresentationsGL.ev w (UnitaryLift.mat g i j)
    simp [unitarySPartMatrix, ev_indicatorAdele, h]
  · apply Units.ext; refine Matrix.ext fun i j => ?_
    change AutomorphicRepresentationsGL.ev w (unitarySPartMatrix S g i j) = (1 : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) (Fv E w)) i j
    simp [unitarySPartMatrix, ev_indicatorAdele, h, Matrix.one_apply, apply_ite (AutomorphicRepresentationsGL.ev w)]
theorem cmpUU_projS (S : Finset (Pl E)) (hS) (w : Pl E) (g : UUa E) :
    unitaryLocalComponent w (unitarySPart₂ S hS g) = if w ∈ S then unitaryLocalComponent w g else 1 := by
  have e : unitaryLocalComponent w (unitarySPart₂ S hS g) = IwahoriModel.VH.reindexGL₃ (ArithmeticGroupCohomology.localComponentGL w (unitarySPart₂ S hS g).1) := rfl
  have e' : unitaryLocalComponent w g = IwahoriModel.VH.reindexGL₃ (ArithmeticGroupCohomology.localComponentGL w g.1) := rfl
  rw [e, e', component_unitarySPart]
  split_ifs <;> simp
theorem unitarySPart_idem (S : Finset (Pl E)) (hS) (g : UUa E) : unitarySPart₂ S hS (unitarySPart₂ S hS g) = unitarySPart₂ S hS g :=
  Subtype.ext (Units.ext (by
    show unitarySPartMatrix S (unitarySPart₂ S hS g) = unitarySPartMatrix S g
    simp only [unitarySPartMatrix, unitarySPart_val, smul_add, smul_smul, indicatorAdele_mul_self, indicatorAdele_mul_one_sub, zero_smul, add_zero]))
theorem unitarySPart_commute_of_eq_one (S : Finset (Pl E)) (hS) (g h : UUa E) (hh : unitarySPart₂ S hS h = 1) :
    unitarySPart₂ S hS g * h = h * unitarySPart₂ S hS g := by
  have h0 : unitarySPartMatrix S h = 1 := congrArg UnitaryLift.mat hh
  have e1 : indicatorAdele S • UnitaryLift.mat h = indicatorAdele S • (1 : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) := by
    have := congrArg (indicatorAdele S • ·) h0
    simpa only [unitarySPartMatrix, smul_add, smul_smul, indicatorAdele_mul_self, indicatorAdele_mul_one_sub, zero_smul, add_zero] using this
  apply Subtype.ext; apply Units.ext
  show unitarySPartMatrix S g * UnitaryLift.mat h = UnitaryLift.mat h * unitarySPartMatrix S g
  simp only [unitarySPartMatrix, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  congr 1
  calc indicatorAdele S • (UnitaryLift.mat g * UnitaryLift.mat h) = UnitaryLift.mat g * (indicatorAdele S • UnitaryLift.mat h) := (Matrix.mul_smul _ _ _).symm
    _ = indicatorAdele S • UnitaryLift.mat g := by rw [e1, Matrix.mul_smul, Matrix.mul_one]
    _ = (indicatorAdele S • UnitaryLift.mat h) * UnitaryLift.mat g := by rw [e1, Matrix.smul_mul, Matrix.one_mul]
    _ = indicatorAdele S • (UnitaryLift.mat h * UnitaryLift.mat g) := Matrix.smul_mul _ _ _
end UnitaryCusps.UnitarySymmetricSpace₂.UnitaryWeakApproximation
end
end
section
open NumberField Matrix Filter Topology
open AdelicSymplecticBasics (Pl Fv)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUq UUa rationalToAdelicUnitary₂ unitaryLocalComponent unitaryProductLevel₂)
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryCusps.UnitarySymmetricSpace₂.UnitaryWeakApproximation
section an
variable {K : Type} [Field K] [TopologicalSpace K] [IsTopologicalRing K] [ContinuousInv₀ K]
  {ι : Type} [Fintype ι] [DecidableEq ι] {X : Type} {F : Filter X}
theorem tendsto_matrix_inv {f : X → Matrix ι ι K} {M : Matrix ι ι K} (hf : Tendsto f F (𝓝 M)) (hM : M.det ≠ 0) :
    Tendsto (fun x => (f x)⁻¹) F (𝓝 M⁻¹) := by
  have hd : Tendsto (fun x => (f x).det) F (𝓝 M.det) := ((continuous_id.matrix_det).tendsto M).comp hf
  have ha : Tendsto (fun x => (f x).adjugate) F (𝓝 M.adjugate) := ((continuous_id.matrix_adjugate).tendsto M).comp hf
  simp only [Matrix.inv_def, Ring.inverse_eq_inv']
  exact (hd.inv₀ hM).smul ha
theorem tendsto_generalLinear_of_tendsto_val {f : X → GL ι K} {x : GL ι K} (hf : Tendsto (fun q => (f q).val) F (𝓝 x.val)) :
    Tendsto f F (𝓝 x) := by
  rw [Units.isInducing_embedProduct.tendsto_nhds_iff]
  have h2 : Tendsto (fun q => ((f q)⁻¹ : GL ι K).val) F (𝓝 (x⁻¹ : GL ι K).val) := by
    simp only [Matrix.coe_units_inv]
    exact tendsto_matrix_inv hf (Matrix.isUnits_det_units x).ne_zero
  exact hf.prodMk_nhds ((MulOpposite.continuous_op.tendsto _).comp h2)
end an

theorem matrix_map_smul_ringHom₆ {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {ι : Type} (c : A) (M : Matrix ι ι A) :
    (c • M).map f = f c • M.map f := by
  ext i j; simp
section main
variable {E : Type} [Field E] [NumberField E] [IsCMField E] [Rank]
def unitaryLieAlgebraProj {A : Type} [CommRing A] [StarRing A] (h : A) (B : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) A) :
    Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) A := h • (B - UnitaryLift.EvenFormMatrix Rank.r A * Bᴴ * UnitaryLift.EvenFormMatrix Rank.r A)
abbrev halfFiniteAdele (E : Type) [Field E] [NumberField E] : AutomorphicRepresentationsGL.FiniteAdeles₄ E := algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) 2⁻¹
def cayleyParam {A : Type} [Field A] (M : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) A) : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) A :=
  (1 - M)⁻¹ + (1 - M)⁻¹ - 1
theorem mapMatrix_inv₂ {A B : Type} [Field A] [Field B] (f : A →+* B) {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι A) : f.mapMatrix M⁻¹ = (f.mapMatrix M)⁻¹ := by
  rcases eq_or_ne M.det 0 with h | h
  · have h' : (f.mapMatrix M).det = 0 := by rw [← RingHom.map_det, h, map_zero]
    rw [Matrix.nonsing_inv_apply_not_isUnit _ (by simp [h]), Matrix.nonsing_inv_apply_not_isUnit _ (by rw [isUnit_iff_ne_zero, not_not]; exact h'),
      map_zero]
  · exact (Matrix.inv_eq_right_inv (by rw [← map_mul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 h), map_one])).symm
theorem cayleyParam_unitary {A : Type} [Field A] [StarRing A] (M : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) A)
    (hd : (1 - unitaryLieAlgebraProj 2⁻¹ M).det ≠ 0) : cayleyParam (unitaryLieAlgebraProj 2⁻¹ M) * UnitaryLift.EvenFormMatrix Rank.r A * (cayleyParam (unitaryLieAlgebraProj 2⁻¹ M))ᴴ = UnitaryLift.EvenFormMatrix Rank.r A := by
  have s2 : UnitaryLift.EvenFormMatrix Rank.r A * UnitaryLift.EvenFormMatrix Rank.r A = 1 := UnitaryLift.evenFormMatrix_mul_self
  have ss : (UnitaryLift.EvenFormMatrix Rank.r A)ᴴ = UnitaryLift.EvenFormMatrix Rank.r A := UnitaryLift.evenFormMatrix_conjTranspose
  have st : star (2⁻¹ : A) = 2⁻¹ := by rw [star_inv₀, star_ofNat]
  have lie : unitaryLieAlgebraProj 2⁻¹ M * UnitaryLift.EvenFormMatrix Rank.r A + UnitaryLift.EvenFormMatrix Rank.r A * (unitaryLieAlgebraProj 2⁻¹ M)ᴴ = 0 := by
    simp only [unitaryLieAlgebraProj, conjTranspose_smul, conjTranspose_sub, conjTranspose_mul, conjTranspose_conjTranspose, ss, st,
      Matrix.smul_mul, Matrix.mul_smul, ← smul_add]
    have s2' : ∀ X, UnitaryLift.EvenFormMatrix Rank.r A * (UnitaryLift.EvenFormMatrix Rank.r A * X) = X := fun X => by
      rw [← Matrix.mul_assoc, s2, Matrix.one_mul]
    convert smul_zero (2⁻¹ : A) using 2
    simp only [sub_mul, mul_sub, Matrix.mul_assoc, s2, Matrix.mul_one, s2']
    abel
  set P := 1 - unitaryLieAlgebraProj 2⁻¹ M with hP
  set R := P⁻¹
  have hu : IsUnit P.det := isUnit_iff_ne_zero.2 hd
  have hRP : R * P = 1 := Matrix.nonsing_inv_mul _ hu
  have hPR : Pᴴ * Rᴴ = 1 := by rw [← conjTranspose_mul, hRP, conjTranspose_one]
  have k2 : P * UnitaryLift.EvenFormMatrix Rank.r A + UnitaryLift.EvenFormMatrix Rank.r A * Pᴴ = UnitaryLift.EvenFormMatrix Rank.r A + UnitaryLift.EvenFormMatrix Rank.r A := by
    rw [hP, conjTranspose_sub, conjTranspose_one, sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one]
    rw [show UnitaryLift.EvenFormMatrix Rank.r A - unitaryLieAlgebraProj 2⁻¹ M * UnitaryLift.EvenFormMatrix Rank.r A + (UnitaryLift.EvenFormMatrix Rank.r A - UnitaryLift.EvenFormMatrix Rank.r A * (unitaryLieAlgebraProj 2⁻¹ M)ᴴ) =
      UnitaryLift.EvenFormMatrix Rank.r A + UnitaryLift.EvenFormMatrix Rank.r A - (unitaryLieAlgebraProj 2⁻¹ M * UnitaryLift.EvenFormMatrix Rank.r A + UnitaryLift.EvenFormMatrix Rank.r A * (unitaryLieAlgebraProj 2⁻¹ M)ᴴ) by abel, lie,
      sub_zero]
  have k : R * (P * UnitaryLift.EvenFormMatrix Rank.r A + UnitaryLift.EvenFormMatrix Rank.r A * Pᴴ) * Rᴴ = UnitaryLift.EvenFormMatrix Rank.r A * Rᴴ + R * UnitaryLift.EvenFormMatrix Rank.r A := by
    rw [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc R P, hRP, Matrix.one_mul, Matrix.mul_assoc R,
      Matrix.mul_assoc (UnitaryLift.EvenFormMatrix Rank.r A), hPR, Matrix.mul_one]
  rw [k2] at k
  have h3 : R * UnitaryLift.EvenFormMatrix Rank.r A * Rᴴ + R * UnitaryLift.EvenFormMatrix Rank.r A * Rᴴ = UnitaryLift.EvenFormMatrix Rank.r A * Rᴴ + R * UnitaryLift.EvenFormMatrix Rank.r A := by
    rw [← k]; noncomm_ring
  show (R + R - 1) * UnitaryLift.EvenFormMatrix Rank.r A * (R + R - 1)ᴴ = UnitaryLift.EvenFormMatrix Rank.r A
  rw [conjTranspose_sub, conjTranspose_add, conjTranspose_one]
  calc _ = (R * UnitaryLift.EvenFormMatrix Rank.r A * Rᴴ + R * UnitaryLift.EvenFormMatrix Rank.r A * Rᴴ) + (R * UnitaryLift.EvenFormMatrix Rank.r A * Rᴴ + R * UnitaryLift.EvenFormMatrix Rank.r A * Rᴴ) -
        R * UnitaryLift.EvenFormMatrix Rank.r A - R * UnitaryLift.EvenFormMatrix Rank.r A - UnitaryLift.EvenFormMatrix Rank.r A * Rᴴ - UnitaryLift.EvenFormMatrix Rank.r A * Rᴴ + UnitaryLift.EvenFormMatrix Rank.r A := by
        noncomm_ring
    _ = UnitaryLift.EvenFormMatrix Rank.r A := by rw [h3]; abel
theorem prj_cont : Continuous (unitaryLieAlgebraProj (halfFiniteAdele E) (A := AutomorphicRepresentationsGL.FiniteAdeles₄ E)) := by
  unfold unitaryLieAlgebraProj
  have c : Continuous fun B : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ E) => B := continuous_id
  exact (c.sub ((continuous_const.matrix_mul c.matrix_conjTranspose).matrix_mul
    continuous_const)).const_smul (halfFiniteAdele E)
theorem prj_map (q : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) E) :
    unitaryLieAlgebraProj (halfFiniteAdele E) (q.map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E))) = (unitaryLieAlgebraProj 2⁻¹ q).map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) := by
  have h1 : (q.map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)))ᴴ = qᴴ.map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) := by
    ext i j; simp [conjTranspose_apply]
  have h2 : UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ E) = (UnitaryLift.EvenFormMatrix Rank.r E).map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) := (UnitaryLift.evenFormMatrix_map _).symm
  rw [unitaryLieAlgebraProj, unitaryLieAlgebraProj, h1, h2, matrix_map_smul_ringHom₆]
  congr 1
  change _ = (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)).mapMatrix (q - UnitaryLift.EvenFormMatrix Rank.r E * qᴴ * UnitaryLift.EvenFormMatrix Rank.r E)
  rw [map_sub, map_mul, map_mul]
  rfl
end main

section cons
variable {E : Type} [Field E] [NumberField E] [IsCMField E] [Rank]
open Classical
theorem mat_ext_ev {M N : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)}
    (h : ∀ w, M.map (AutomorphicRepresentationsGL.ev w) = N.map (AutomorphicRepresentationsGL.ev w)) : M = N :=
  Matrix.ext fun i j => AutomorphicRepresentationsGL.ext_ev fun w => congrFun (congrFun (h w) i) j
theorem map_unitarySPartMatrix (S : Finset (Pl E)) (g : UUa E) (w : Pl E) :
    (unitarySPartMatrix S g).map (AutomorphicRepresentationsGL.ev w) = if w ∈ S then (UnitaryLift.mat g).map (AutomorphicRepresentationsGL.ev w) else 1 := by
  split_ifs with h <;> refine Matrix.ext fun i j => ?_
  · change AutomorphicRepresentationsGL.ev w (unitarySPartMatrix S g i j) = AutomorphicRepresentationsGL.ev w (UnitaryLift.mat g i j)
    simp [unitarySPartMatrix, ev_indicatorAdele, h]
  · change AutomorphicRepresentationsGL.ev w (unitarySPartMatrix S g i j) = (1 : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) (Fv E w)) i j
    simp [unitarySPartMatrix, ev_indicatorAdele, h, Matrix.one_apply, apply_ite (AutomorphicRepresentationsGL.ev w)]
def resolventOnS (S : Finset (Pl E)) (c : E) (y : UUa E) : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ E) :=
  Matrix.of fun i j => AutomorphicRepresentationsGL.FiniteAdeles₄.mk' (fun w => if w ∈ S then
    ((1 + AutomorphicRepresentationsGL.ev w (algebraMap E _ c) • (UnitaryLift.mat y).map (AutomorphicRepresentationsGL.ev w))⁻¹) i j else 0) (by
      filter_upwards [S.finite_toSet.eventually_cofinite_notMem] with w hw
      rw [if_neg (by simpa using hw)]; simp)
theorem map_resolventOnS (S : Finset (Pl E)) (c : E) (y : UUa E) (w : Pl E) : (resolventOnS S c y).map (AutomorphicRepresentationsGL.ev w) =
    if w ∈ S then (1 + AutomorphicRepresentationsGL.ev w (algebraMap E _ c) • (UnitaryLift.mat y).map (AutomorphicRepresentationsGL.ev w))⁻¹ else 0 := by
  split_ifs with h <;> refine Matrix.ext fun i j => ?_
  · rw [Matrix.map_apply]; simp only [resolventOnS, Matrix.of_apply]; exact (AutomorphicRepresentationsGL.ev_mk' _ _ w).trans (if_pos h)
  · rw [Matrix.map_apply]; simp only [resolventOnS, Matrix.of_apply]; exact (AutomorphicRepresentationsGL.ev_mk' _ _ w).trans (if_neg h)
theorem exists_At_of (S : Finset (Pl E)) (hS : ∀ w, UnitaryLift.cP w ∈ S ↔ w ∈ S) (y : UUa E) (l : E)
    (hl : l * star l = 1) (hl1 : l ≠ -1)
    (hdet : ∀ w ∈ S, (1 + AutomorphicRepresentationsGL.ev w (algebraMap E _ (star l)) • (UnitaryLift.mat y).map (AutomorphicRepresentationsGL.ev w)).det ≠ 0) :
    ∃ At : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ E), unitaryLieAlgebraProj (halfFiniteAdele E) At = At ∧ ∀ w ∈ S,
      (1 - At.map (AutomorphicRepresentationsGL.ev w)).det ≠ 0 ∧
      cayleyParam (At.map (AutomorphicRepresentationsGL.ev w)) = AutomorphicRepresentationsGL.ev w (algebraMap E _ (star l)) • (UnitaryLift.mat y).map (AutomorphicRepresentationsGL.ev w) := by
  set c := algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (star l) with hc
  set u := c • unitarySPartMatrix S y with hu
  have hcs : c * star c = 1 := by
    rw [hc, ← ArithmeticGroupCohomology.alg_star, star_star, ← map_mul, mul_comm, hl, map_one]
  have hU : u * UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ E) * uᴴ = UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ E) := by
    rw [hu, conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hcs, one_smul,
      unitarySPartMatrix_unitary S hS y]
  set Dinv := indicatorAdele S • resolventOnS S (star l) y + (1 - indicatorAdele S) • (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (1 + star l)⁻¹ •
    (1 : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))) with hDi
  have hDD : (1 + u) * Dinv = 1 := mat_ext_ev fun w => by
    have e1 : (1 + u).map (AutomorphicRepresentationsGL.ev w) = 1 + AutomorphicRepresentationsGL.ev w c • (unitarySPartMatrix S y).map (AutomorphicRepresentationsGL.ev w) := by
      change (AutomorphicRepresentationsGL.ev w).mapMatrix (1 + c • unitarySPartMatrix S y) = _
      rw [map_add, map_one]
      exact congrArg (1 + ·) (matrix_map_smul_ringHom₆ (AutomorphicRepresentationsGL.ev w) c (unitarySPartMatrix S y))
    have e2 : Dinv.map (AutomorphicRepresentationsGL.ev w) = AutomorphicRepresentationsGL.ev w (indicatorAdele S) • (resolventOnS S (star l) y).map (AutomorphicRepresentationsGL.ev w) +
        AutomorphicRepresentationsGL.ev w (1 - indicatorAdele S) • (AutomorphicRepresentationsGL.ev w (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (1 + star l)⁻¹) • 1) := by
      change (AutomorphicRepresentationsGL.ev w).mapMatrix Dinv = _
      rw [hDi, map_add]
      refine congrArg₂ (· + ·) (matrix_map_smul_ringHom₆ (AutomorphicRepresentationsGL.ev w) _ _) ?_
      exact (matrix_map_smul_ringHom₆ (AutomorphicRepresentationsGL.ev w) _ _).trans (by rw [matrix_map_smul_ringHom₆, Matrix.map_one _ (map_zero _) (map_one _)])
    have e3 : (1 : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)).map (AutomorphicRepresentationsGL.ev w) = 1 :=
      Matrix.map_one _ (map_zero _) (map_one _)
    rw [Matrix.map_mul, e1, e2, e3, map_unitarySPartMatrix, map_resolventOnS, map_sub, map_one, ev_indicatorAdele]
    split_ifs with h
    · simp only [one_smul, sub_self, zero_smul, add_zero]
      exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (hdet w h))
    · have hne : (1 : Fv E w) + AutomorphicRepresentationsGL.ev w c ≠ 0 := by
        rw [hc, AutomorphicRepresentationsGL.ev_alg, ← map_one (AdelicSymplecticBasics.toV w), ← map_add]
        refine (map_ne_zero _).2 fun h0 => hl1 ?_
        have : star l = -1 := by linear_combination h0
        simpa using congrArg star this
      have hk : AutomorphicRepresentationsGL.ev w (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (1 + star l)⁻¹) = (1 + AutomorphicRepresentationsGL.ev w c)⁻¹ := by
        rw [AutomorphicRepresentationsGL.ev_alg, map_inv₀, map_add, map_one, hc, AutomorphicRepresentationsGL.ev_alg]
      simp only [zero_smul, sub_zero, zero_add, hk, Matrix.mul_smul, Matrix.mul_one, smul_smul]
      rw [show (1 : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) (Fv E w)) + AutomorphicRepresentationsGL.ev w c • 1 = (1 + AutomorphicRepresentationsGL.ev w c) • 1 by
        rw [add_smul, one_smul], smul_smul, one_mul, inv_mul_cancel₀ hne, one_smul]
  set Sa := UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ E) with hSa
  have s2 : Sa * Sa = 1 := UnitaryLift.evenFormMatrix_mul_self
  have hV : u * (Sa * uᴴ * Sa) = 1 := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hU, s2]
  have hV' : (Sa * uᴴ * Sa) * u = 1 := mul_eq_one_comm.1 hV
  have hX1 : (Sa * Dinvᴴ * Sa) * (Sa * (1 + u)ᴴ * Sa) = 1 := by
    calc _ = Sa * (Dinvᴴ * (Sa * Sa) * (1 + u)ᴴ) * Sa := by noncomm_ring
      _ = 1 := by rw [s2, Matrix.mul_one, ← conjTranspose_mul, hDD, conjTranspose_one, Matrix.mul_one, s2]
  have hX2 : (Sa * (1 + u)ᴴ * Sa) * (u * Dinv) = 1 := by
    calc _ = ((Sa * Sa) * u + (Sa * uᴴ * Sa) * u) * Dinv := by
          rw [conjTranspose_add, conjTranspose_one]; noncomm_ring
      _ = (1 + u) * Dinv := by rw [s2, Matrix.one_mul, hV', add_comm]
      _ = 1 := hDD
  have hX : Sa * Dinvᴴ * Sa = 1 - Dinv := by
    calc Sa * Dinvᴴ * Sa = (Sa * Dinvᴴ * Sa) * ((Sa * (1 + u)ᴴ * Sa) * (u * Dinv)) := by rw [hX2, Matrix.mul_one]
      _ = u * Dinv := by rw [← Matrix.mul_assoc, hX1, Matrix.one_mul]
      _ = (1 + u) * Dinv - Dinv := by noncomm_ring
      _ = 1 - Dinv := by rw [hDD]
  refine ⟨1 - (2 : AutomorphicRepresentationsGL.FiniteAdeles₄ E) • Dinv, ?_, fun w hw => ?_⟩
  · have h2 : star (2 : AutomorphicRepresentationsGL.FiniteAdeles₄ E) = 2 := star_ofNat 2
    have hA : Sa * (1 - (2 : AutomorphicRepresentationsGL.FiniteAdeles₄ E) • Dinv)ᴴ * Sa = -(1 - (2 : AutomorphicRepresentationsGL.FiniteAdeles₄ E) • Dinv) := by
      rw [conjTranspose_sub, conjTranspose_one, conjTranspose_smul, h2]
      calc Sa * (1 - (2 : AutomorphicRepresentationsGL.FiniteAdeles₄ E) • Dinvᴴ) * Sa = Sa * Sa - (2 : AutomorphicRepresentationsGL.FiniteAdeles₄ E) • (Sa * Dinvᴴ * Sa) := by
            simp only [mul_sub, sub_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul]
        _ = _ := by rw [s2, hX, smul_sub, two_smul, two_smul]; abel
    show halfFiniteAdele E • (_ - Sa * _ * Sa) = _
    rw [hA, sub_neg_eq_add, ← two_smul (AutomorphicRepresentationsGL.FiniteAdeles₄ E), smul_smul, show halfFiniteAdele E * 2 = 1 by
      rw [halfFiniteAdele, ← map_ofNat (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) 2, ← map_mul, inv_mul_cancel₀ two_ne_zero, map_one], one_smul]
  · have hw1 : (1 + u).map (AutomorphicRepresentationsGL.ev w) * Dinv.map (AutomorphicRepresentationsGL.ev w) = 1 := by
      rw [← Matrix.map_mul, hDD]; exact Matrix.map_one _ (map_zero _) (map_one _)
    have hw2 := mul_eq_one_comm.1 hw1
    have hAt : (1 - (2 : AutomorphicRepresentationsGL.FiniteAdeles₄ E) • Dinv).map (AutomorphicRepresentationsGL.ev w) = 1 - (2 : Fv E w) • Dinv.map (AutomorphicRepresentationsGL.ev w) := by
      change (AutomorphicRepresentationsGL.ev w).mapMatrix (1 - (2 : AutomorphicRepresentationsGL.FiniteAdeles₄ E) • Dinv) = _
      rw [map_sub, map_one]
      exact congrArg (1 - ·) ((matrix_map_smul_ringHom₆ (AutomorphicRepresentationsGL.ev w) _ _).trans (by rw [map_ofNat]))
    have h1A : 1 - (1 - (2 : AutomorphicRepresentationsGL.FiniteAdeles₄ E) • Dinv).map (AutomorphicRepresentationsGL.ev w) = (2 : Fv E w) • Dinv.map (AutomorphicRepresentationsGL.ev w) := by
      rw [hAt, sub_sub_cancel]
    have hr : (2 : Fv E w) • Dinv.map (AutomorphicRepresentationsGL.ev w) * ((2⁻¹ : Fv E w) • (1 + u).map (AutomorphicRepresentationsGL.ev w)) = 1 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul, hw2]
    refine ⟨by rw [h1A]; exact Matrix.det_ne_zero_of_right_inverse hr, ?_⟩
    have hD : (1 + u).map (AutomorphicRepresentationsGL.ev w) = 1 + AutomorphicRepresentationsGL.ev w c • (UnitaryLift.mat y).map (AutomorphicRepresentationsGL.ev w) := by
      change (AutomorphicRepresentationsGL.ev w).mapMatrix (1 + c • unitarySPartMatrix S y) = _
      rw [map_add, map_one]
      exact congrArg (1 + ·) ((matrix_map_smul_ringHom₆ (AutomorphicRepresentationsGL.ev w) c (unitarySPartMatrix S y)).trans (by rw [map_unitarySPartMatrix, if_pos hw]))
    rw [cayleyParam, h1A, Matrix.inv_eq_right_inv hr, ← add_smul, show (2⁻¹ : Fv E w) + 2⁻¹ = 1 by
      rw [← two_mul, mul_inv_cancel₀ two_ne_zero], one_smul, hD, add_sub_cancel_left]
theorem exists_lam (S : Finset (Pl E)) (y : UUa E) : ∃ l : E, l * star l = 1 ∧ l ≠ -1 ∧
    ∀ w ∈ S, (1 + AutomorphicRepresentationsGL.ev w (algebraMap E _ (star l)) • (UnitaryLift.mat y).map (AutomorphicRepresentationsGL.ev w)).det ≠ 0 := by
  obtain ⟨τ, hτ⟩ : ∃ τ : E, star τ ≠ τ := by
    by_contra h
    push Not at h
    exact IsCMField.complexConj_ne_one E (AlgEquiv.ext fun x => h x)
  have hk1 : ∀ k : ℕ, (k : E) + τ ≠ 0 := fun k h => hτ (by
    have e : τ = -k := by linear_combination h
    rw [e, star_neg, star_natCast])
  have hk2 : ∀ k : ℕ, (k : E) + star τ ≠ 0 := fun k h => hτ (by
    have e : star τ = -k := by linear_combination h
    have e2 := congrArg star e
    rw [star_star, star_neg, star_natCast] at e2
    rw [e, e2])
  set lam : ℕ → E := fun k => ((k : E) + τ) / ((k : E) + star τ) with hlam
  have hst : ∀ k, star (lam k) = ((k : E) + star τ) / ((k : E) + τ) := fun k => by
    simp only [hlam, star_div₀, star_add, star_natCast, star_star]
  have hn : ∀ k, lam k * star (lam k) = 1 := fun k => by
    rw [hst, hlam]; field_simp [hk1 k, hk2 k]
  have hinj : Function.Injective lam := fun k m h => by
    simp only [hlam] at h
    rw [div_eq_div_iff (hk2 k) (hk2 m)] at h
    have e : ((k : E) - m) * (star τ - τ) = 0 := by linear_combination h
    rcases mul_eq_zero.1 e with e | e
    · exact_mod_cast sub_eq_zero.1 e
    · exact absurd (sub_eq_zero.1 e) hτ
  have hfin : ∀ w ∈ S, {k : ℕ | (1 + AutomorphicRepresentationsGL.ev w (algebraMap E _ (star (lam k))) •
      (UnitaryLift.mat y).map (AutomorphicRepresentationsGL.ev w)).det = 0}.Finite := by
    intro w _
    set Y := (UnitaryLift.mat y).map (AutomorphicRepresentationsGL.ev w)
    have hp : (-Y).charpoly ≠ 0 := (Matrix.charpoly_monic _).ne_zero
    refine ((((-Y).charpoly.roots.toFinset).finite_toSet).preimage
      (f := fun k => AdelicSymplecticBasics.toV w (lam k)) ((AdelicSymplecticBasics.toV w).injective.comp hinj).injOn).subset ?_
    intro k hk
    simp only [Set.mem_ofPred_eq] at hk
    show AdelicSymplecticBasics.toV w (lam k) ∈ (-Y).charpoly.roots.toFinset
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp, Polynomial.IsRoot, Matrix.eval_charpoly]
    have e : Matrix.scalar _ (AdelicSymplecticBasics.toV w (lam k)) - -Y =
        AdelicSymplecticBasics.toV w (lam k) • (1 + AutomorphicRepresentationsGL.ev w (algebraMap E _ (star (lam k))) • Y) := by
      rw [sub_neg_eq_add, smul_add, smul_smul, AutomorphicRepresentationsGL.ev_alg, ← map_mul, hn, map_one, one_smul, Matrix.scalar_apply,
        Matrix.smul_one_eq_diagonal]
    rw [e, det_smul, hk, mul_zero]
  have hfin2 : {k : ℕ | lam k = -1 ∨ ∃ w ∈ S, (1 + AutomorphicRepresentationsGL.ev w (algebraMap E _ (star (lam k))) •
      (UnitaryLift.mat y).map (AutomorphicRepresentationsGL.ev w)).det = 0}.Finite := by
    have h1 : {k : ℕ | lam k = -1}.Finite := Set.Subsingleton.finite fun a ha b hb => hinj (ha.trans hb.symm)
    refine (h1.union (S.finite_toSet.biUnion hfin)).subset ?_
    rintro k (h | ⟨w, hw, h⟩)
    · exact .inl h
    · exact .inr (Set.mem_biUnion hw h)
  obtain ⟨k, hk⟩ := hfin2.infinite_compl.nonempty
  exact ⟨lam k, hn k, fun h => hk (.inl h), fun w hw h => hk (.inr ⟨w, hw, h⟩)⟩
end cons
section main2
variable {E : Type} [Field E] [NumberField E] [IsCMField E] [Rank]
theorem exists_At (S : Finset (Pl E)) (g : UUa E) : ∃ (l : E) (At : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)),
    l * star l = 1 ∧ unitaryLieAlgebraProj (halfFiniteAdele E) At = At ∧ ∀ w ∈ S, (1 - At.map (AutomorphicRepresentationsGL.ev w)).det ≠ 0 ∧
      AutomorphicRepresentationsGL.ev w (algebraMap E _ l) • cayleyParam (At.map (AutomorphicRepresentationsGL.ev w)) * (UnitaryLift.mat g).map (AutomorphicRepresentationsGL.ev w) = 1 := by
  classical
  set S' := S ∪ S.image UnitaryLift.cP
  have hS' : ∀ w, UnitaryLift.cP w ∈ S' ↔ w ∈ S' := fun w => by
    have hc : UnitaryLift.cP (UnitaryLift.cP w) = w := AutomorphyLiftingStatement.cPl_cPl w
    simp only [S', Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (h | ⟨v, hv, e⟩)
      · exact .inr ⟨_, h, hc⟩
      · rw [← e, show UnitaryLift.cP (UnitaryLift.cP v) = v from AutomorphyLiftingStatement.cPl_cPl v] at hc; exact .inl (hc ▸ hv)
    · rintro (h | ⟨v, hv, rfl⟩)
      · exact .inr ⟨w, h, rfl⟩
      · rw [show UnitaryLift.cP (UnitaryLift.cP v) = v from AutomorphyLiftingStatement.cPl_cPl v]; exact .inl hv
  obtain ⟨l, hl, hl1, hd⟩ := exists_lam S' g⁻¹
  obtain ⟨At, hfix, hA⟩ := exists_At_of S' hS' g⁻¹ l hl hl1 hd
  refine ⟨l, At, hl, hfix, fun w hw => ?_⟩
  have hw' : w ∈ S' := Finset.mem_union_left _ hw
  refine ⟨(hA w hw').1, ?_⟩
  have hg : (UnitaryLift.mat g⁻¹).map (AutomorphicRepresentationsGL.ev w) * (UnitaryLift.mat g).map (AutomorphicRepresentationsGL.ev w) = 1 := by
    rw [← Matrix.map_mul]
    exact (congrArg (fun M => M.map (AutomorphicRepresentationsGL.ev w)) (show UnitaryLift.mat g⁻¹ * UnitaryLift.mat g = 1 from
      congrArg (fun x : UUa E => x.1.val) (inv_mul_cancel g))).trans (Matrix.map_one _ (map_zero _) (map_one _))
  rw [(hA w hw').2, smul_smul, ← map_mul, ← map_mul, hl, map_one, map_one, one_smul, hg]
end main2
def WeakAppU : Prop := ∀ [Rank] (E : Type) [Field E] [NumberField E] [IsCMField E] (S : Finset (Pl E))
  (J : ∀ w : Pl E, Subgroup (GL (Fin (2 * Rank.r)) (Fv E w))), (∀ w, IsOpen (J w : Set (GL (Fin (2 * Rank.r)) (Fv E w)))) →
  ∀ g : UUa E, ∃ γ : UUq E, ∀ w ∈ S, unitaryLocalComponent w (rationalToAdelicUnitary₂ E γ * g) ∈ J w
def approximatingMatrixAt {E : Type} [Field E] [NumberField E] [IsCMField E] [Rank] (l : E) (g : UUa E) (w : Pl E)
    (B : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (Fv E w) :=
  reindex IwahoriModel.VH.ix4 IwahoriModel.VH.ix4 (AutomorphicRepresentationsGL.ev w (algebraMap E _ l) • cayleyParam ((unitaryLieAlgebraProj (halfFiniteAdele E) B).map (AutomorphicRepresentationsGL.ev w)) * (UnitaryLift.mat g).map (AutomorphicRepresentationsGL.ev w))
open Classical in
def approximatingUnitAt {E : Type} [Field E] [NumberField E] [IsCMField E] [Rank] (l : E) (g : UUa E) (w : Pl E)
    (B : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) : GL (Fin (2 * Rank.r)) (Fv E w) :=
  if h : (approximatingMatrixAt l g w B).det ≠ 0 then GeneralLinearGroup.mkOfDetNeZero _ h else 1
theorem tendsto_approximatingMatrixAt {E : Type} [Field E] [NumberField E] [IsCMField E] [Rank] (l : E) (g : UUa E) (w : Pl E)
    (At : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) (hfix : unitaryLieAlgebraProj (halfFiniteAdele E) At = At)
    (hd : (1 - At.map (AutomorphicRepresentationsGL.ev w)).det ≠ 0)
    (he : AutomorphicRepresentationsGL.ev w (algebraMap E _ l) • cayleyParam (At.map (AutomorphicRepresentationsGL.ev w)) * (UnitaryLift.mat g).map (AutomorphicRepresentationsGL.ev w) = 1) :
    Tendsto (approximatingMatrixAt l g w) (𝓝 At) (𝓝 1) ∧ ∀ᶠ B in 𝓝 At, (1 - (unitaryLieAlgebraProj (halfFiniteAdele E) B).map (AutomorphicRepresentationsGL.ev w)).det ≠ 0 := by
  have c1 : Continuous fun B => 1 - (unitaryLieAlgebraProj (halfFiniteAdele E) B).map (AutomorphicRepresentationsGL.ev w) :=
    continuous_const.sub (prj_cont.matrix_map (AutomorphicRepresentationsGL.ev_cont w))
  have h1 : Tendsto (fun B => 1 - (unitaryLieAlgebraProj (halfFiniteAdele E) B).map (AutomorphicRepresentationsGL.ev w)) (𝓝 At) (𝓝 (1 - At.map (AutomorphicRepresentationsGL.ev w))) := by
    simpa only [hfix] using c1.tendsto At
  refine ⟨?_, ?_⟩
  · have h2 := tendsto_matrix_inv h1 hd
    have c3 : Continuous fun M : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) (Fv E w) =>
        reindex IwahoriModel.VH.ix4 IwahoriModel.VH.ix4 (AutomorphicRepresentationsGL.ev w (algebraMap E _ l) • (M + M - 1) * (UnitaryLift.mat g).map (AutomorphicRepresentationsGL.ev w)) := by
      have c : Continuous fun M : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) (Fv E w) => M := continuous_id
      refine continuous_matrix fun i j => ?_
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
      exact ((((c.add c).sub continuous_const).const_smul (AutomorphicRepresentationsGL.ev w (algebraMap E _ l))).matrix_mul
        continuous_const).matrix_elem _ _
    have := (c3.tendsto (1 - At.map (AutomorphicRepresentationsGL.ev w))⁻¹).comp h2
    simp only [cayleyParam] at he
    rw [he] at this
    rw [Matrix.reindex_apply, Matrix.submatrix_one_equiv] at this
    exact this
  · have hd' := ((continuous_id.matrix_det).tendsto _).comp h1
    exact hd'.eventually_ne hd
theorem cayleyParam_map [Rank] {A B : Type} [Field A] [Field B] (f : A →+* B) (M : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) A) :
    (cayleyParam M).map f = cayleyParam (M.map f) := by
  change f.mapMatrix ((1 - M)⁻¹ + (1 - M)⁻¹ - 1) = (1 - f.mapMatrix M)⁻¹ + (1 - f.mapMatrix M)⁻¹ - 1
  rw [map_sub, map_add, map_one, mapMatrix_inv₂, map_sub, map_one]
theorem weakAppU : WeakAppU := by
  intro _ E _ _ _ S J hJ g
  obtain ⟨l, At, hl, hfix, hw⟩ := exists_At S g
  have hev : ∀ᶠ B in 𝓝 At, ∀ w ∈ S, (1 - (unitaryLieAlgebraProj (halfFiniteAdele E) B).map (AutomorphicRepresentationsGL.ev w)).det ≠ 0 ∧ (approximatingMatrixAt l g w B).det ≠ 0 ∧
      approximatingUnitAt l g w B ∈ J w := by
    refine (Filter.eventually_all_finset S).2 fun w hwS => ?_
    obtain ⟨t1, t2⟩ := tendsto_approximatingMatrixAt l g w At hfix (hw w hwS).1 (hw w hwS).2
    have hdet : ∀ᶠ B in 𝓝 At, (approximatingMatrixAt l g w B).det ≠ 0 :=
      (((continuous_id.matrix_det).tendsto _).comp t1).eventually_ne (by simp)
    have hx : Tendsto (approximatingUnitAt l g w) (𝓝 At) (𝓝 1) := by
      apply tendsto_generalLinear_of_tendsto_val
      refine t1.congr' ?_
      filter_upwards [hdet] with B hB
      simp only [approximatingUnitAt, dif_pos hB]
      rfl
    filter_upwards [t2, hdet, hx.eventually (IsOpen.mem_nhds (hJ w) (one_mem _))] with B h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨t, ht, hto, hAt⟩ := eventually_nhds_iff.1 hev
  have hd : DenseRange fun q : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) E => q.map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) :=
    DenseRange.piMap fun _ => DenseRange.piMap fun _ => AutomorphicRepresentationsGL.strongApproximation_finiteAdeles
  obtain ⟨q, hq⟩ := hd.exists_mem_open hto ⟨At, hAt⟩
  have hP := ht _ hq
  rcases S.eq_empty_or_nonempty with rfl | ⟨w0, hw0⟩
  · exact ⟨1, by simp⟩
  have hc : ∀ (w : Pl E) (M : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) E),
      (M.map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E))).map (AutomorphicRepresentationsGL.ev w) = M.map ((AutomorphicRepresentationsGL.ev w).comp (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E))) :=
    fun w M => by ext; rfl
  have hdq : (1 - unitaryLieAlgebraProj 2⁻¹ q).det ≠ 0 := by
    intro h0
    apply (hP w0 hw0).1
    rw [prj_map, hc]
    show (1 - (((AutomorphicRepresentationsGL.ev w0).comp (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E))).mapMatrix (unitaryLieAlgebraProj 2⁻¹ q))).det = 0
    rw [← map_one (((AutomorphicRepresentationsGL.ev w0).comp (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E))).mapMatrix), ← map_sub, ← RingHom.map_det, h0, map_zero]
  have hγ : (l • cayleyParam (unitaryLieAlgebraProj 2⁻¹ q)) * UnitaryLift.EvenFormMatrix Rank.r E * (l • cayleyParam (unitaryLieAlgebraProj 2⁻¹ q))ᴴ = UnitaryLift.EvenFormMatrix Rank.r E := by
    rw [conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hl, one_smul, cayleyParam_unitary q hdq]
  refine ⟨UnitaryLift.mkU UnitaryLift.evenFormMatrix_mul_self _ hγ, fun w hwS => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hP w hwS
  convert h3 using 1
  apply Units.ext
  simp only [approximatingUnitAt, dif_pos h2]
  show reindex IwahoriModel.VH.ix4 IwahoriModel.VH.ix4 (((l • cayleyParam (unitaryLieAlgebraProj 2⁻¹ q)).map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) * UnitaryLift.mat g).map (AutomorphicRepresentationsGL.ev w)) =
    approximatingMatrixAt l g w (q.map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)))
  rw [approximatingMatrixAt, prj_map, hc, Matrix.map_mul, hc, matrix_map_smul_ringHom₆, cayleyParam_map]
  rfl
end UnitaryCusps.UnitarySymmetricSpace₂.UnitaryWeakApproximation
end
end
section
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUq UUa rationalToAdelicUnitary₂ unitaryLocalComponent unitaryProductLevel₂)
noncomputable section
namespace UnitaryCusps.UnitarySymmetricSpace₂
open UnitaryWeakApproximation in
theorem unitarySPartExists_holds₂ : IntegralDuality.UnitarySPartExists := by
  intro _ E _ _ _ S hS
  refine ⟨unitarySPart₂ S hS, fun g w => ?_, unitarySPart_idem S hS, fun g h hh => unitarySPart_commute_of_eq_one S hS g h hh, ?_⟩
  · rw [cmpUU_projS]
  rintro K ⟨-, J, hJ, hK⟩ g
  obtain ⟨γ, hγ⟩ := weakAppU E S J (fun w => (hJ.1 w).1) g
  refine ⟨γ, hK ?_⟩
  simp only [IwahoriModel.VH.unitaryProductLevel₂, Subgroup.mem_iInf, Subgroup.mem_comap]
  intro w
  rw [cmpUU_projS]
  split_ifs with h
  · exact hγ w h
  · exact one_mem _
end UnitaryCusps.UnitarySymmetricSpace₂
end
end
