import Gln.Reciprocity.RegularWeight.ModuliSpaces.Uniformisation.PELDatum
import Gln.Reciprocity.RegularWeight.AbelianVarieties.LocalTheory.Defs
import Gln.Functoriality.SmallRank.AbelianVarieties.ComplexUniformization.UniformizationData
import Gln.Functoriality.SmallRank.ModuliSpaces.PELDatum.Statements
import Gln.Reciprocity.RegularWeight.ModuliSpaces.Uniformisation.MajorantPositivity
import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.UniformizationSurjectivity
import Gln.Functoriality.SmallRank.AbelianVarieties.ComplexUniformization.RiemannForms
import Gln.Functoriality.SmallRank.AbelianVarieties.ComplexUniformization.PeriodFibres
import Gln.Functoriality.SmallRank.AbelianVarieties.ComplexUniformization.ContinuousFamiliesWeilPairing
import Gln.Functoriality.SmallRank.ModuliSpaces.PeriodMap.ProjectiveModules
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix Complex CategoryTheory AlgebraicGeometry
open scoped ComplexOrder
noncomputable section
namespace IwahoriModel
namespace ComplexPointsUniformised
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
theorem emb_star (φ : F →+* ℂ) (a : F) : φ (star a) = (starRingEnd ℂ) (φ a) :=
  IsCMField.complexEmbedding_complexConj F φ a
def Eig {g : ℕ} (ρ : F →+* Module.End ℂ (Fin g → ℂ)) (φ : F →+* ℂ) : Submodule ℂ (Fin g → ℂ) :=
  ⨅ a : F, LinearMap.ker (ρ a - φ a • (1 : Module.End ℂ (Fin g → ℂ)))
def trF (ξ : F) (β : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) F) (y y' : UnitaryLift.EvenUnitaryIndex Rank.r → F) : ℚ :=
  Algebra.trace ℚ F (ξ * (star y ⬝ᵥ (β *ᵥ y')))
structure PointAnalyticData (c : UnitaryPELSetting F) (p : IwahoriModel.SG.InfiniteLevelPoint c.D c.sC) where
  Γ : Submodule ℤ (Fin c.D.g → ℂ)
  e : NeronModelInfra.SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) p.X.f ≃ ((Fin c.D.g → ℂ) ⧸ Γ.toAddSubgroup)
  h : UnitarySimilitudeShimura.Unif p.X.f p.X.L c.D.g Γ e
  E : (Fin c.D.g → ℂ) →ₗ[ℝ] (Fin c.D.g → ℂ) →ₗ[ℝ] ℝ
  rf : UnitarySimilitudeShimura.RForm Γ E
  s : ℝ
  hs : s = 1 ∨ s = -1
  ζ : Multiplicative UnitaryShimuraModels.RatModInt →* ℂˣ
  hζ : Function.Injective ζ
  ρ : F →+* Module.End ℂ (Fin c.D.g → ℂ)
  kott : ∀ φ : F →+* ℂ, Module.finrank ℂ (Eig ρ φ) = Rank.r
  j : (UnitaryLift.EvenUnitaryIndex Rank.r → F) →+ (Fin c.D.g → ℂ)
  j_smul₂ : ∀ (a : F) y, j (a • y) = ρ a (j y)
  tor : ∀ y, ∃ n : ℕ, 0 < n ∧ n • j y ∈ Γ
  surj : ∀ z ∈ Γ, ∃ y, j y = z
  W : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)
  eta : ∀ y, p.μ.η (c.eV.symm (W *ᵥ rationalToAdelicVector y)) = UnitaryShimuraModels.Un.pt h (j y)
  weil : ∀ y y', (ζ (Multiplicative.ofAdd (c.D.ψ (c.eV.symm (W *ᵥ rationalToAdelicVector y)) (c.eV.symm (W *ᵥ rationalToAdelicVector y')))) : ℂ) =
    exp (2 * Real.pi * I * (s * E (j y) (j y') : ℝ))
def FrameComplexStructure₃ (B : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) ℂ) (Z : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (Fin Rank.r) ℂ) : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) ℂ :=
  I • ((2 : ℂ) • (Z * (Zᴴ * B * Z)⁻¹ * Zᴴ * B) - 1)
def AnalyticDataExists : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (c : UnitaryPELSetting F) (p : IwahoriModel.SG.InfiniteLevelPoint c.D c.sC),
  UnitaryLift.Unr F → Nonempty (PointAnalyticData c p)
def RiemannFormIsTraceForm : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (c : UnitaryPELSetting F) (p : IwahoriModel.SG.InfiniteLevelPoint c.D c.sC)
  (u : PointAnalyticData c p), ∃ β : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) F, βᴴ = β ∧ ∀ y y', u.E (u.j y) (u.j y') = (trF c.ξ β y y' : ℝ)
def FormSimilitudeCondition : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (c : UnitaryPELSetting F) (p : IwahoriModel.SG.InfiniteLevelPoint c.D c.sC)
  (u : PointAnalyticData c p) (β : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) F), βᴴ = β → (∀ y y', u.E (u.j y) (u.j y') = (trF c.ξ β y y' : ℝ)) →
  ∃ ν : (UnitarySimilitudeShimura.RationalFiniteAdeles F)ˣ, u.Wᴴ * UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ F) * u.W = ((ν : UnitarySimilitudeShimura.RationalFiniteAdeles F) : AutomorphicRepresentationsGL.FiniteAdeles₄ F) • β.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F))
def RealExtensionExists : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (c : UnitaryPELSetting F) (p : IwahoriModel.SG.InfiniteLevelPoint c.D c.sC)
  (u : PointAnalyticData c p), ∃ jR : (InfinitePlace F → UnitaryLift.EvenUnitaryIndex Rank.r → ℂ) ≃ₗ[ℝ] (Fin c.D.g → ℂ), ∀ y, jR (archimedeanEmbeddingVector y) = u.j y
def HermitianSignatureCondition : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (c : UnitaryPELSetting F) (p : IwahoriModel.SG.InfiniteLevelPoint c.D c.sC)
  (u : PointAnalyticData c p) (β : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) F) (jR : (InfinitePlace F → UnitaryLift.EvenUnitaryIndex Rank.r → ℂ) ≃ₗ[ℝ] (Fin c.D.g → ℂ)),
  βᴴ = β → (∀ y y', u.E (u.j y) (u.j y') = (trF c.ξ β y y' : ℝ)) → (∀ y, jR (archimedeanEmbeddingVector y) = u.j y) → β.det ≠ 0 ∧
  (∀ φ : F →+* ℂ, ∃ P N : Submodule ℂ (UnitaryLift.EvenUnitaryIndex Rank.r → ℂ), Module.finrank ℂ P = Rank.r ∧ Module.finrank ℂ N = Rank.r ∧
    (∀ v ∈ P, v ≠ 0 → 0 < (star v ⬝ᵥ (β.map φ *ᵥ v)).re) ∧ (∀ v ∈ N, v ≠ 0 → (star v ⬝ᵥ (β.map φ *ᵥ v)).re < 0)) ∧
  ∃ Z : InfinitePlace F → Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (Fin Rank.r) ℂ, (∀ w, (-((Z w)ᴴ * β.map w.embedding * Z w)).PosDef) ∧
    ∀ v, jR (fun w => FrameComplexStructure₃ (β.map w.embedding) (Z w) *ᵥ v w) = -(I • jR v)
end ComplexPointsUniformised
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix Complex CategoryTheory AlgebraicGeometry
open scoped ComplexOrder
noncomputable section
namespace IwahoriModel
namespace ComplexPointsUniformised
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
theorem splitHermitianMatrix_map {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) : (UnitaryLift.EvenFormMatrix Rank.r A).map f = UnitaryLift.EvenFormMatrix Rank.r B := by
  simp [UnitaryLift.EvenFormMatrix, fromBlocks_map]
theorem conjTranspose_map_complexEmbedding (φ : F →+* ℂ) (M : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) F) : (Mᴴ).map φ = (M.map φ)ᴴ :=
  conjTranspose_map (A := M) φ fun a => emb_star φ a
theorem conjTranspose_map_finiteAdele (M : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) F) :
    (Mᴴ).map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) = (M.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)))ᴴ :=
  conjTranspose_map (A := M) _ fun a => ArithmeticGroupCohomology.alg_star F a
def gR (γ : GL (UnitaryLift.EvenUnitaryIndex Rank.r) F) : (InfinitePlace F → UnitaryLift.EvenUnitaryIndex Rank.r → ℂ) ≃ₗ[ℝ] (InfinitePlace F → UnitaryLift.EvenUnitaryIndex Rank.r → ℂ) where
  toFun v w := γ.val.map w.embedding *ᵥ v w
  invFun v w := (γ⁻¹).val.map w.embedding *ᵥ v w
  map_add' v v' := by funext w; simp [mulVec_add]
  map_smul' r v := by funext w; exact mulVec_smul _ r (v w)
  left_inv v := by funext w; simp [mulVec_mulVec, ← Matrix.map_mul]
  right_inv v := by funext w; simp [mulVec_mulVec, ← Matrix.map_mul]
theorem realAction_archEmbedding (γ : GL (UnitaryLift.EvenUnitaryIndex Rank.r) F) (y : UnitaryLift.EvenUnitaryIndex Rank.r → F) : gR γ (archimedeanEmbeddingVector y) = archimedeanEmbeddingVector (γ.val *ᵥ y) := by
  funext w i; simp [gR, archimedeanEmbeddingVector, RingHom.map_mulVec]; rfl
theorem rat_mulVec (γ : GL (UnitaryLift.EvenUnitaryIndex Rank.r) F) (y : UnitaryLift.EvenUnitaryIndex Rank.r → F) : (rationalToAdelicGL₂ γ).val *ᵥ rationalToAdelicVector y = rationalToAdelicVector (γ.val *ᵥ y) := by
  funext i; simp [rationalToAdelicVector, RingHom.map_mulVec]; rfl
theorem J_conj {B S G D : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) ℂ} (Z : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (Fin Rank.r) ℂ) (hGD : G * D = 1)
    (h1 : Dᴴ * S * D = B) (h2 : Dᴴ * S = B * G) : G * FrameComplexStructure₃ S (D * Z) = FrameComplexStructure₃ B Z * G := by
  have e1 : (D * Z)ᴴ * S * (D * Z) = Zᴴ * B * Z := by rw [conjTranspose_mul, ← h1]; simp only [Matrix.mul_assoc]
  have e2 : (D * Z)ᴴ * S = Zᴴ * B * G := by rw [conjTranspose_mul, Matrix.mul_assoc, h2, Matrix.mul_assoc]
  unfold FrameComplexStructure₃
  rw [e1, Matrix.mul_assoc (D * Z * _) _ S, e2]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul,
    ← Matrix.mul_assoc, hGD]
theorem frame_neg {B S D : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) ℂ} (Z : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (Fin Rank.r) ℂ) (h1 : Dᴴ * S * D = B) :
    (D * Z)ᴴ * S * (D * Z) = Zᴴ * B * Z := by rw [conjTranspose_mul, ← h1]; simp only [Matrix.mul_assoc]
theorem complexPointsUniformised_of_analyticData (land : LandherrSplitUnitary) (ex : AnalyticDataExists) (fo : RiemannFormIsTraceForm) (si : FormSimilitudeCondition) (re : RealExtensionExists) (sg : HermitianSignatureCondition) : IwahoriModel.ComplexPointsUniformised := by
  intro F _ _ _ c p hF
  obtain ⟨u⟩ := ex F c p hF
  obtain ⟨β, hβ, hf⟩ := fo F c p u
  obtain ⟨ν, hν⟩ := si F c p u β hβ hf
  obtain ⟨jR, hjR⟩ := re F c p u
  obtain ⟨d0, sgn, Z, hZ, hJ⟩ := sg F c p u β jR hβ hf hjR
  have hW : IsUnit u.W.det := by
    have : IsUnit (u.Wᴴ * UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ F) * u.W).det := by
      rw [hν, det_smul, show (β.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F))).det = algebraMap F _ β.det from (RingHom.map_det _ β).symm]
      exact ((ν.isUnit.map (UnitarySimilitudeShimura.RationalFiniteAdeles F).subtype).pow _).mul ((isUnit_iff_ne_zero.2 d0).map _)
    rw [det_mul] at this
    exact isUnit_of_mul_isUnit_right this
  let Wg : GL (UnitaryLift.EvenUnitaryIndex Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ F) := Matrix.nonsingInvUnit u.W hW
  have hWW : u.W * (Wg⁻¹).val = 1 := Units.mul_inv Wg
  have hb : β.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) =
      (((ν⁻¹ : (UnitarySimilitudeShimura.RationalFiniteAdeles F)ˣ) : UnitarySimilitudeShimura.RationalFiniteAdeles F) : AutomorphicRepresentationsGL.FiniteAdeles₄ F) • (u.Wᴴ * UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ F) * u.W) := by
    rw [hν, smul_smul, ← Subring.coe_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one]; simp
  obtain ⟨γ, hγ⟩ := land F β hF hβ sgn ⟨Wg⁻¹, ((ν⁻¹ : (UnitarySimilitudeShimura.RationalFiniteAdeles F)ˣ) : UnitarySimilitudeShimura.RationalFiniteAdeles F), by
    rw [hb, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    calc _ = (u.W * (Wg⁻¹).val)ᴴ * UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ F) * (u.W * (Wg⁻¹).val) := by
          rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hWW, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]⟩
  set δ := (γ⁻¹ : GL (UnitaryLift.EvenUnitaryIndex Rank.r) F).val with hδ
  have hγδ : γ.val * δ = 1 := Units.mul_inv γ
  have k1 : δᴴ * UnitaryLift.EvenFormMatrix Rank.r F * δ = β := by
    rw [← hγ]
    calc δᴴ * (γ.valᴴ * β * γ.val) * δ = (γ.val * δ)ᴴ * β * (γ.val * δ) := by
          rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = β := by rw [hγδ, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  have k2 : δᴴ * UnitaryLift.EvenFormMatrix Rank.r F = β * γ.val := by
    rw [← hγ]
    calc δᴴ * (γ.valᴴ * β * γ.val) = (γ.val * δ)ᴴ * β * γ.val := by
          rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = β * γ.val := by rw [hγδ, conjTranspose_one, Matrix.one_mul]
  have m1 : ∀ φ : F →+* ℂ, (δ.map φ)ᴴ * UnitaryLift.EvenFormMatrix Rank.r ℂ * δ.map φ = β.map φ := fun φ => by
    rw [← conjTranspose_map_complexEmbedding, ← splitHermitianMatrix_map φ, ← Matrix.map_mul, ← Matrix.map_mul, k1]
  have m2 : ∀ φ : F →+* ℂ, (δ.map φ)ᴴ * UnitaryLift.EvenFormMatrix Rank.r ℂ = β.map φ * γ.val.map φ := fun φ => by
    rw [← conjTranspose_map_complexEmbedding, ← splitHermitianMatrix_map φ, ← Matrix.map_mul, ← Matrix.map_mul, k2]
  have m3 : ∀ φ : F →+* ℂ, γ.val.map φ * δ.map φ = 1 := fun φ => by
    rw [← Matrix.map_mul, hγδ, Matrix.map_one _ (map_zero φ) (map_one φ)]
  have memx : Wg * rationalToAdelicGL₂ γ ∈ GUa F := ⟨ν, by
    show (u.W * γ.val.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)))ᴴ * _ * (u.W * γ.val.map _) = _
    rw [conjTranspose_mul, ← conjTranspose_map_finiteAdele]
    calc _ = (γ.valᴴ).map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) * (u.Wᴴ * UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ F) * u.W) *
          γ.val.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hν, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.map_mul, ← Matrix.map_mul, hγ, splitHermitianMatrix_map]⟩
  refine ⟨fun w => δ.map w.embedding * Z w, (⟨_, memx⟩ : GUa F)⁻¹, fun w => ?_, u.Γ, u.e, (gR γ).trans jR, u.h,
    fun v => ?_, fun y => ?_, fun z hz => ?_, fun y => ?_⟩
  · have := frame_neg (S := UnitaryCusps.Sfm ℂ) (Z w) (m1 w.embedding)
    show (-((δ.map w.embedding * Z w)ᴴ * UnitaryCusps.Sfm ℂ * (δ.map w.embedding * Z w))).PosDef
    rw [this]; exact hZ w
  · have e : gR γ (fun w => FrameComplexStructure₂ (fun w => δ.map w.embedding * Z w) w *ᵥ v w) =
        fun w => FrameComplexStructure₃ (β.map w.embedding) (Z w) *ᵥ (gR γ v w) := funext fun w => by
      show γ.val.map w.embedding *ᵥ (FrameComplexStructure₃ (UnitaryLift.EvenFormMatrix Rank.r ℂ) (δ.map w.embedding * Z w) *ᵥ v w) =
        FrameComplexStructure₃ _ (Z w) *ᵥ (γ.val.map w.embedding *ᵥ v w)
      rw [mulVec_mulVec, mulVec_mulVec, J_conj (Z w) (m3 _) (m1 _) (m2 _)]
    rw [LinearEquiv.trans_apply, e, hJ]; rfl
  · rw [inv_inv, LinearEquiv.trans_apply, realAction_archEmbedding, hjR]
    show _ ↔ c.eV.symm ((u.W * (rationalToAdelicGL₂ γ).val) *ᵥ rationalToAdelicVector y) ∈ _
    rw [← mulVec_mulVec, rat_mulVec, ← p.μ.ker, u.eta, UnitaryShimuraModels.Un.pt_zero]
  · obtain ⟨y, rfl⟩ := u.surj z hz
    refine ⟨δ *ᵥ y, ?_⟩
    rw [LinearEquiv.trans_apply, realAction_archEmbedding, hjR, mulVec_mulVec, hγδ, one_mulVec]
  · rw [inv_inv, LinearEquiv.trans_apply, realAction_archEmbedding, hjR, ← UnitaryShimuraModels.Un.pt_val u.h, ← u.eta]
    show (p.μ.η (c.eV.symm ((u.W * (rationalToAdelicGL₂ γ).val) *ᵥ rationalToAdelicVector y))).1 = _
    rw [← mulVec_mulVec, rat_mulVec]
end ComplexPointsUniformised
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix Complex
noncomputable section
namespace IwahoriModel
namespace ComplexPointsUniformised
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
theorem int_mult (x : F) : ∃ (n : ℕ) (o : 𝓞 F), 0 < n ∧ n • x = (o : F) := by
  obtain ⟨y, hy, hi⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ F).2
    (Algebra.IsAlgebraic.isAlgebraic x)).exists_integral_multiple
  rcases Int.natAbs_eq y with e | e
  · refine ⟨y.natAbs, ⟨_, hi⟩, Int.natAbs_pos.2 hy, ?_⟩
    show _ = y • x
    rw [nsmul_eq_mul, zsmul_eq_mul]; congr 1; rw [← Int.cast_natCast, ← e]
  · refine ⟨y.natAbs, -⟨_, hi⟩, Int.natAbs_pos.2 hy, ?_⟩
    show _ = -(y • x)
    have : (y : F) = -(y.natAbs : F) := by rw [← Int.cast_natCast, ← Int.cast_neg, ← e]
    rw [nsmul_eq_mul, zsmul_eq_mul, this, neg_mul, neg_neg]
section
variable {g : ℕ} (ρ : F →+* Module.End ℂ (Fin g → ℂ))
theorem rho_rat (q : ℚ) (z : Fin g → ℂ) : ρ (q : F) z = (q : ℂ) • z := by
  have hn : (q.den : ℂ) ≠ 0 := Nat.cast_ne_zero.2 q.den_nz
  have e : (q.den : F) * q = q.num := by
    rw [mul_comm]; exact_mod_cast Rat.mul_den_eq_num q
  have := congrArg (fun f => f z) (congrArg ρ e)
  simp only [map_mul, map_natCast, map_intCast, Module.End.mul_apply, Module.End.natCast_apply,
    Module.End.intCast_apply] at this
  rw [← Nat.cast_smul_eq_nsmul ℂ, ← Int.cast_smul_eq_zsmul ℂ] at this
  rw [← inv_smul_smul₀ hn (ρ _ z), this, smul_smul, Rat.cast_def, div_eq_inv_mul]
theorem ex_j (Γ : Submodule ℤ (Fin g → ℂ)) (hΓ : UnitarySimilitudeShimura.IsLat Γ) (hρ : ∀ (o : 𝓞 F), ∀ z ∈ Γ, ρ (o : F) z ∈ Γ)
    (hg : g = Rank.r * Module.finrank ℚ F) : ∃ j : (UnitaryLift.EvenUnitaryIndex Rank.r → F) →+ (Fin g → ℂ), (∀ (a : F) y, j (a • y) = ρ a (j y)) ∧
      (∀ y, ∃ n : ℕ, 0 < n ∧ n • j y ∈ Γ) ∧ (∀ z ∈ Γ, ∃ y, j y = z) := by
  let _ : Module F (Fin g → ℂ) := Module.compHom _ ρ
  have sm : ∀ (a : F) z, a • z = ρ a z := fun _ _ => rfl
  have _ : IsScalarTower ℚ F (Fin g → ℂ) := ⟨fun q a z => by
    rw [sm, sm, Rat.smul_def, map_mul, Module.End.mul_apply, rho_rat, Rat.cast_smul_eq_qsmul]⟩
  obtain ⟨b₀, hb⟩ := hΓ
  set V := Submodule.span ℚ (Γ : Set (Fin g → ℂ)) with hV
  have torV : ∀ z ∈ V, ∃ n : ℕ, 0 < n ∧ n • z ∈ Γ := fun z hz => by
    induction hz using Submodule.span_induction with
    | mem x hx => exact ⟨1, one_pos, by simpa using hx⟩
    | zero => exact ⟨1, one_pos, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨n, hn, hx⟩ := hx
      obtain ⟨m, hm, hy⟩ := hy
      refine ⟨n * m, Nat.mul_pos hn hm, ?_⟩
      rw [smul_add, mul_comm, mul_smul, mul_comm, mul_smul]
      exact Γ.add_mem (Γ.nsmul_mem hx _) (Γ.nsmul_mem hy _)
    | smul q x _ hx =>
      obtain ⟨n, hn, hx⟩ := hx
      refine ⟨n * q.den, Nat.mul_pos hn q.den_pos, ?_⟩
      have : (n * q.den) • (q • x) = q.num • (n • x) := by
        rw [← Nat.cast_smul_eq_nsmul ℚ, ← Nat.cast_smul_eq_nsmul ℚ n, ← Int.cast_smul_eq_zsmul ℚ, smul_smul, smul_smul]
        congr 1; push_cast; rw [mul_assoc, mul_comm (q.den : ℚ) q, Rat.mul_den_eq_num]; ring
      rw [this]; exact Γ.smul_mem _ hx
  have pres : ∀ (a : F), ∀ z ∈ V, ρ a z ∈ V := fun a z hz => by
    obtain ⟨n, o, hn, ho⟩ := int_mult a
    have ea : a = (((n : ℚ)⁻¹ : ℚ) : F) * o := by
      rw [← ho, nsmul_eq_mul, ← mul_assoc]; push_cast
      rw [inv_mul_cancel₀ (Nat.cast_ne_zero.2 hn.ne'), one_mul]
    have ho' : ρ (o : F) z ∈ V := (Submodule.map_span_le ((ρ (o : F)).restrictScalars ℚ) _ V).2
      (fun m hm => Submodule.subset_span (hρ o m hm)) ⟨z, hz, rfl⟩
    rw [ea, map_mul, Module.End.mul_apply, rho_rat, Rat.cast_smul_eq_qsmul]
    exact V.smul_mem _ ho'
  let VF : Submodule F (Fin g → ℂ) := { V with smul_mem' := fun a z hz => pres a z hz }
  set W := Submodule.span F (Γ : Set (Fin g → ℂ))
  have WV : ∀ z ∈ W, z ∈ V := fun z hz => (Submodule.span_le (p := VF)).2 (fun x hx => Submodule.subset_span hx) hz
  have eqV : W.restrictScalars ℚ = V := le_antisymm (fun z hz => WV z hz) (Submodule.span_le_restrictScalars ℚ F _)
  have dV : Module.finrank ℚ V = 2 * g := by
    rw [hV, hb, Submodule.span_span_of_tower ℤ ℚ,
      finrank_span_eq_card (b₀.linearIndependent.restrict_scalars' ℚ), Fintype.card_fin]
  have dW : Module.finrank ℚ F * Module.finrank F W = 2 * g := by
    rw [Module.finrank_mul_finrank ℚ F W, ← dV, ← eqV]; rfl
  have pF : 0 < Module.finrank ℚ F := Module.finrank_pos
  have hc : Fintype.card (UnitaryLift.EvenUnitaryIndex Rank.r) = 2 * Rank.r := (Fintype.card_congr IwahoriModel.VH.ix4).trans (Fintype.card_fin _)
  have d4 : Module.finrank F W = Fintype.card (UnitaryLift.EvenUnitaryIndex Rank.r) := by
    have : Module.finrank ℚ F * Module.finrank F W = Module.finrank ℚ F * Fintype.card (UnitaryLift.EvenUnitaryIndex Rank.r) := by rw [dW, hg, hc]; ring
    exact Nat.eq_of_mul_eq_mul_left pF this
  have _ : Module.Finite F W := Module.finite_of_finrank_pos (by rw [d4, hc]; have := Rank.pos; omega)
  let bI : Module.Basis (UnitaryLift.EvenUnitaryIndex Rank.r) F W := (Module.finBasisOfFinrankEq F W d4).reindex (Fintype.equivFin (UnitaryLift.EvenUnitaryIndex Rank.r)).symm
  refine ⟨W.subtype.toAddMonoidHom.comp bI.equivFun.symm.toLinearMap.toAddMonoidHom, fun a y => ?_,
    fun y => torV _ (WV _ (Subtype.property _)), fun z hz => ⟨bI.equivFun ⟨z, Submodule.subset_span hz⟩, by simp⟩⟩
  show ((bI.equivFun.symm (a • y) : W) : Fin g → ℂ) = ρ a ((bI.equivFun.symm y : W) : _)
  rw [map_smul]; rfl
end
theorem eig_eq {g : ℕ} (ρ : F →+* Module.End ℂ (Fin g → ℂ)) (α₀ : 𝓞 F)
    (hα : ∀ b : 𝓞 F, ∃ (d : ℤ) (Q : Polynomial ℤ), d ≠ 0 ∧ d • b = Polynomial.aeval α₀ Q) (φ : F →+* ℂ) :
    Eig ρ φ = LinearMap.ker (ρ (α₀ : F) - φ α₀ • (1 : Module.End ℂ (Fin g → ℂ))) := by
  refine le_antisymm (iInf_le _ (α₀ : F)) fun z hz => ?_
  simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, sub_eq_zero] at hz
  let S : Subring (𝓞 F) :=
    { carrier := {b | ρ (b : F) z = φ b • z}
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        rw [show ((a * b : 𝓞 F) : F) = a * b from rfl, map_mul, Module.End.mul_apply, hb, map_smul, ha, smul_smul, map_mul, mul_comm]
      one_mem' := by simp
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        simp [map_add, ha, hb, add_smul]
      zero_mem' := by simp
      neg_mem' := fun {a} ha => by
        simp only [Set.mem_ofPred_eq] at ha ⊢
        simp [map_neg, ha, neg_smul] }
  have cancel : ∀ (d : ℂ) (u v : Fin g → ℂ), d ≠ 0 → d • u = d • v → u = v := fun d u v hd h =>
    smul_right_injective _ hd h
  have hS : ∀ b : 𝓞 F, ρ (b : F) z = φ b • z := fun b => by
    obtain ⟨d, Q, hd, e⟩ := hα b
    have adj : Algebra.adjoin ℤ {α₀} ≤ subalgebraOfSubring S := Algebra.adjoin_le (Set.singleton_subset_iff.2 hz)
    have := adj (Polynomial.aeval_mem_adjoin_singleton ℤ (p := Q) α₀)
    rw [← e] at this
    change ρ ((d • b : 𝓞 F) : F) z = φ ((d • b : 𝓞 F) : F) • z at this
    refine cancel (d : ℂ) _ _ (Int.cast_ne_zero.2 hd) ?_
    simpa [zsmul_eq_mul, Module.End.mul_apply, mul_smul, Int.cast_smul_eq_zsmul] using this
  simp only [Eig, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
    Module.End.one_apply, sub_eq_zero]
  intro a
  obtain ⟨n, o, hn, ho⟩ := int_mult a
  refine cancel (n : ℂ) _ _ (Nat.cast_ne_zero.2 hn.ne') ?_
  have := hS o
  rw [← ho] at this
  simpa [nsmul_eq_mul, Module.End.mul_apply, mul_smul, Nat.cast_smul_eq_nsmul] using this
theorem ex_rho {g : ℕ} {O : Type} [CommRing O] (eO : O ≃+* 𝓞 F) (T : O →+* Module.End ℂ (Fin g → ℂ)) :
    ∃ ρ : F →+* Module.End ℂ (Fin g → ℂ), ∀ o, ρ ((eO o : 𝓞 F) : F) = T o :=
  UnitaryShimuraModels.Un.UniformisationLinearAlgebra.ext_hom (e := (algebraMap (𝓞 F) F).comp eO.toRingHom)
    (RingOfIntegers.coe_injective.comp eO.injective) (fun x => by
      obtain ⟨n, o, hn, h⟩ := int_mult x
      exact ⟨n, eO.symm o, hn, by simp [h]⟩) T
end ComplexPointsUniformised
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian NumberField
open Complex Multiplicative
noncomputable section
namespace IwahoriModel
namespace ComplexPointsUniformised
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.UnitaryShimuraModels.Un _root_.UnitaryShimuraModels.Cl _root_.UnitaryShimuraModels.Lvc
variable {F : Type} [Field F] [NumberField F] [IsCMField F] (c : UnitaryPELSetting F) (p : IwahoriModel.SG.InfiniteLevelPoint c.D c.sC)
def etV : (UnitaryLift.EvenUnitaryIndex Rank.r → AutomorphicRepresentationsGL.FiniteAdeles₄ F) →+ p.X.P ℂ := p.μ.η.comp c.eV.symm.toAddMonoidHom
theorem adelicMarking_apply (y) : etV c p y = p.μ.η (c.eV.symm y) := rfl
theorem adelicMarking_eq_zero_iff {y} : etV c p y = 0 ↔ y ∈ c.eV '' (c.D.Λ : Set c.D.V) := by
  rw [adelicMarking_apply, p.μ.ker]
  constructor
  · intro h; exact ⟨_, h, by simp⟩
  · rintro ⟨x, hx, rfl⟩; simpa using hx
theorem adelicMarking_smul (o : c.D.O) (y) :
    etV c p (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (c.eO o : F) • y) = orderActionOnPoints p.i o (etV c p y) := by
  obtain ⟨x, rfl⟩ := c.eV.surjective y
  rw [← c.eV_lin, adelicMarking_apply, adelicMarking_apply, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply, p.μ.lin]
theorem ex_col (f : F →+ p.X.P ℂ) (tor : ∀ a, ∃ n : ℕ, 0 < n ∧ n • f a = 0)
    (lin : ∀ (o : c.D.O) (a : F), f ((c.eO o : F) * a) = orderActionOnPoints p.i o (f a)) :
    ∃ w : UnitaryLift.EvenUnitaryIndex Rank.r → AutomorphicRepresentationsGL.FiniteAdeles₄ F, ∀ a, etV c p (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) a • w) = f a := by
  have sj : ∀ a, ∃ w, etV c p w = f a := fun a => by
    obtain ⟨n, hn, h⟩ := tor a
    obtain ⟨w, hw⟩ := p.μ.surj _ n hn h
    exact ⟨c.eV w, by rw [adelicMarking_apply, AddEquiv.symm_apply_apply, hw]⟩
  choose s hs using sj
  obtain ⟨w, -, hw⟩ := UnitaryShimuraModels.Un.lim c.Λ_cpt (fun m => m • s (m : F)⁻¹) fun m n hm hn =>
    ⟨n • s ((m * n : ℕ) : F)⁻¹ - s (m : F)⁻¹, (adelicMarking_eq_zero_iff c p).1 (by
      have : (m : F) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
      have : (n : F) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
      rw [map_sub, map_nsmul, hs, hs, ← map_nsmul, Nat.cast_mul, mul_inv_rev, nsmul_eq_mul, mul_inv_cancel_left₀ this,
        sub_self]), by rw [smul_sub, mul_smul]; abel⟩
  refine ⟨w, fun a => ?_⟩
  obtain ⟨n, o, hn, ho⟩ := int_mult a
  obtain ⟨z, hz, e⟩ := hw n hn
  have hinv : ∀ v : UnitaryLift.EvenUnitaryIndex Rank.r → AutomorphicRepresentationsGL.FiniteAdeles₄ F, algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (n : F)⁻¹ • (n • v) = v := fun v => by
    rw [← Nat.cast_smul_eq_nsmul (AutomorphicRepresentationsGL.FiniteAdeles₄ F), smul_smul, ← map_natCast (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)), ← map_mul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 hn.ne'), map_one, one_smul]
  have e1 : algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (n : F)⁻¹ • w = s (n : F)⁻¹ + z := by rw [e, smul_add, hinv, hinv]
  have ea : a = ((c.eO (c.eO.symm o) : 𝓞 F) : F) * (n : F)⁻¹ := by
    rw [RingEquiv.apply_symm_apply, ← ho, nsmul_eq_mul, mul_comm, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 hn.ne')]
  rw [ea, map_mul, mul_smul, adelicMarking_smul, e1, map_add, hs, (adelicMarking_eq_zero_iff c p).2 hz, _root_.add_zero, ← lin]
variable {Γ : Submodule ℤ (Fin c.D.g → ℂ)}
  {e : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) p.X.f ≃ ((Fin c.D.g → ℂ) ⧸ Γ.toAddSubgroup)}
  (h : UnitarySimilitudeShimura.Unif p.X.f p.X.L c.D.g Γ e)
include h in
theorem exists_riemannForm_pairing (un0 : DifferentialInducesHom) {s : ℝ} (hs : s = 1 ∨ s = -1) (un1 : UnitarySimilitudeShimura.WeilPairingFromForm s) (ent : IwahoriModel.SG.Entry) :
    ∃ E, UnitarySimilitudeShimura.RForm Γ E ∧ UnitarySimilitudeShimura.HasWeilPairingOfForm s p.X.f p.X.L Γ e p.L E := by
  obtain ⟨E, h1, h2, -⟩ := un1 _ _ _ _ _ h p.L p.inv
  refine ⟨E, ⟨h1, fun z hz => ?_⟩, h2⟩
  obtain ⟨u, θ, iso, -, li, -⟩ := ent c.k c.D ℂ c.sC ⟨3, 4, 0, 1, Fin.elim0, le_rfl, le_rfl, one_pos, fun s => s.elim0⟩ p
  obtain ⟨Γ', e', h'⟩ := ex_unif u.X
  obtain ⟨E', -, h3, h4⟩ := un1 _ _ _ _ _ h' u.u.pol u.u.pol_isInvertible
  obtain ⟨T, hT⟩ := ex_ind h h' un0 θ
  have hi := invertible_pullback (Hom.m θ) u.u.pol_isInvertible
  have cl : SameCl p.X (tp (pb (Hom.m θ) u.u.pol) 1) (tp p.L 4) := by
    rw [sameCl_iff_mum_cl_eq (invertible_tensorPower hi 1) (invertible_tensorPower p.inv 4), cl_tensorPower hi, one_nsmul,
      cl_eq.2 ((Polarisation.locIsoOnBase_iff_nonempty_iso_of_field _ _ _).1 li)]
  have f := form_of_cl h hs p.inv hi h2 (pairing_pullback u.u.pol_isInvertible h3 hT) (by norm_num) one_pos cl (I • z) z
  have T0 : T z ≠ 0 := fun c0 => hz (UnitaryShimuraModels.Un.add_zero h.lat (LinearMap.ker T).subtype.toAddMonoidHom (fun y => by
    rw [← pt_zero h]
    have : Hom.app θ _ (pt h y.1) = Hom.app θ _ 0 := by rw [hT, y.2, map_zero, map_zero]
    exact Subtype.ext ((cancel_mono (Hom.m θ)).1 (congrArg Subtype.val this))) ⟨z, c0⟩)
  have := (h4 u.u.pol_veryAmple).2 _ T0
  simp only [LinearMap.compl₁₂_apply, LinearMap.coe_restrictScalars, map_smul] at f
  push_cast at f
  linarith
theorem exists_weilPairing_eq_exp_riemannForm {s : ℝ} {E} (pe : UnitarySimilitudeShimura.HasWeilPairingOfForm s p.X.f p.X.L Γ e p.L E) : ∃ ζ : Multiplicative RatModInt →* ℂˣ,
    Function.Injective ζ ∧ ∀ (a a' : c.D.V) (z z' : Fin c.D.g → ℂ), p.μ.η a = pt h z → p.μ.η a' = pt h z' →
      ∀ n : ℕ, 0 < n → n • z ∈ Γ → n • z' ∈ Γ →
      (ζ (ofAdd (c.D.ψ (n • a) a')) : ℂ) = exp (2 * Real.pi * I * (s * (n * E z z') : ℝ)) := by
  obtain ⟨ζ, h1, h2⟩ := p.μ.weil
  refine ⟨ζ, h1, fun a a' z z' ha ha' n hn hz hz' => ?_⟩
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have k : ∀ z : Fin c.D.g → ℂ, (n : ℂ)⁻¹ • n • z = z := fun z => by
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hn', one_smul]
  have t : ∀ {z}, n • z ∈ Γ → n • pt h z = 0 := fun hz => by rw [← map_nsmul, pt_zero]; exact hz
  have w1 := pair_W h pe hn hz hz'
  rw [k, k] at w1
  have w2 : W p.X p.L n (p.μ.η a) (p.μ.η a') _ := h2 n a a' hn
    (by rw [← p.μ.ker, map_nsmul]; exact (congrArg _ ha).trans (t hz))
    (by rw [← p.μ.ker, map_nsmul]; exact (congrArg _ ha').trans (t hz'))
  rw [ha, ha'] at w2
  have := (W.existsUnique_weilPairing_value p.inv hn (t hz) (t hz')).unique w2 w1
  rw [one_mul] at this
  refine this.trans ?_
  congr 3
  rw [map_nsmul, map_nsmul, LinearMap.smul_apply, nsmul_eq_mul, nsmul_eq_mul]
  field_simp
end ComplexPointsUniformised
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian NumberField Matrix
open Complex Multiplicative
noncomputable section
namespace IwahoriModel
namespace ComplexPointsUniformised
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.UnitaryShimuraModels.Un
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
theorem finrank_eigenspace_of_kottwitz (c : UnitaryPELSetting F) {g : ℕ} {d : Type} [AddCommGroup d] [Module ℂ d] [Module.Free ℂ d] [Module.Finite ℂ d]
    (Dv : c.D.O →+* Module.End ℂ d) (ℓ : d ≃ₗ[ℂ] (Fin g → ℂ)) (ρ : F →+* Module.End ℂ (Fin g → ℂ))
    (hρ : ∀ o z, ρ ((c.eO o : 𝓞 F) : F) (ℓ z) = ℓ (Dv o z))
    (hr : ∀ j, Module.finrank ℂ (LinearMap.ker (Dv c.D.α - c.sC (c.D.τ j c.D.α) • (1 : Module.End ℂ d))) = Rank.r)
    (φ : F →+* ℂ) : Module.finrank ℂ (Eig ρ φ) = Rank.r := by
  have hα : ∀ b : 𝓞 F, ∃ (n : ℤ) (Q : Polynomial ℤ), n ≠ 0 ∧ n • b = Polynomial.aeval (c.eO c.D.α) Q := fun b => by
    obtain ⟨Q, hQ⟩ := c.D.gen (c.eO.symm b)
    refine ⟨c.D.dZ, Q, c.D.dZ_ne_zero, ?_⟩
    have := congrArg c.eO hQ
    rw [map_zsmul, RingEquiv.apply_symm_apply] at this
    rw [this]
    exact (Polynomial.aeval_algHom_apply (c.eO : c.D.O →+* 𝓞 F).toIntAlgHom c.D.α Q).symm
  rw [eig_eq ρ _ hα φ, ← hr (c.emb.symm φ)]
  have e : c.sC (c.D.τ (c.emb.symm φ) c.D.α) = φ (c.eO c.D.α : F) := by rw [c.emb_eq, Equiv.apply_symm_apply]
  rw [e]
  have : LinearMap.ker (ρ (c.eO c.D.α : F) - φ (c.eO c.D.α : F) • (1 : Module.End ℂ (Fin g → ℂ))) =
      (LinearMap.ker (Dv c.D.α - φ (c.eO c.D.α : F) • (1 : Module.End ℂ d))).map ℓ.toLinearMap := by
    ext z
    obtain ⟨z, rfl⟩ := ℓ.surjective z
    rw [Submodule.mem_map_equiv]
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, sub_eq_zero,
      LinearEquiv.symm_apply_apply, hρ, ← map_smul, ℓ.injective.eq_iff]
  rw [this, LinearEquiv.finrank_map_eq]
set_option maxHeartbeats 1000000 in
theorem analyticDataExists_of_uniformisation (un0 : DifferentialInducesHom) (un : UnitarySimilitudeShimura.AbelianUniformisation) (ent : IwahoriModel.SG.Entry) : AnalyticDataExists := by
  intro F _ _ _ c p _
  obtain ⟨s, hs, un1, -⟩ := un
  obtain ⟨Γ, e, h⟩ := ex_unif p.X
  obtain ⟨d, Dv, hD, hr⟩ := p.kott
  obtain ⟨ℓ, l⟩ := un0.1 _ p.X d Γ e h
  let T : c.D.O →+* Module.End ℂ (Fin c.D.g → ℂ) := ℓ.conjRingEquiv.toRingHom.comp Dv
  have hT : ∀ o z, T o (ℓ z) = ℓ (Dv o z) := fun o z => by simp [T]
  have ind : ∀ o, Ind h h (T o) (End.h (p.i o)) := fun o z => ind_of h h un0 l l (hD o) z
  obtain ⟨ρ, hρ⟩ := ex_rho c.eO T
  have hρΓ : ∀ (o : 𝓞 F), ∀ z ∈ Γ, ρ (o : F) z ∈ Γ := fun o z hz => by
    rw [← c.eO.apply_symm_apply o, hρ]; exact (ind _).mem hz
  have hg : c.D.g = Rank.r * Module.finrank ℚ F := by
    rw [← c.D.rk, ← RingOfIntegers.rank]; congr 1; exact c.eO.toAddEquiv.toIntLinearEquiv.finrank_eq
  obtain ⟨j, j_smul₂, tor, surj⟩ := ex_j ρ Γ h.lat hρΓ hg
  have col : ∀ i : UnitaryLift.EvenUnitaryIndex Rank.r, ∃ w : UnitaryLift.EvenUnitaryIndex Rank.r → AutomorphicRepresentationsGL.FiniteAdeles₄ F, ∀ a,
      etV c p (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) a • w) = pt h (j (Pi.single i a)) := fun i =>
    ex_col c p ((pt h).comp (j.comp (AddMonoidHom.single (fun _ : UnitaryLift.EvenUnitaryIndex Rank.r => F) i))) (fun a => by
      obtain ⟨n, hn, k⟩ := tor (Pi.single i a)
      exact ⟨n, hn, by rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, ← map_nsmul, pt_zero]; exact k⟩) fun o a => by
        have : (Pi.single i ((c.eO o : F) * a) : UnitaryLift.EvenUnitaryIndex Rank.r → F) = (c.eO o : F) • Pi.single i a := by
          funext k; rcases eq_or_ne k i with rfl | hk <;> simp [*]
        simp only [AddMonoidHom.comp_apply]
        rw [show ∀ x, AddMonoidHom.single (fun _ : UnitaryLift.EvenUnitaryIndex Rank.r => F) i x = Pi.single i x from fun _ => rfl, this, j_smul₂, hρ]
        exact (ind o _).symm
  choose wc hwc using col
  let W : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ F) := Matrix.of fun k i => wc i k
  have eta : ∀ y, p.μ.η (c.eV.symm (W *ᵥ rationalToAdelicVector y)) = pt h (j y) := fun y => by
    have : W *ᵥ rationalToAdelicVector y = ∑ i, algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (y i) • wc i := by
      funext k; simp [W, mulVec, dotProduct, rationalToAdelicVector, Algebra.smul_def, mul_comm]
    rw [← adelicMarking_apply, this, map_sum]
    simp_rw [hwc]
    rw [← map_sum, ← map_sum, Finset.univ_sum_single y]
  obtain ⟨E, rf, pe⟩ := exists_riemannForm_pairing c p h un0 hs un1 ent
  obtain ⟨ζ, hζ, hz⟩ := exists_weilPairing_eq_exp_riemannForm c p h pe
  have hA : ∀ (m : ℕ) y, c.eV.symm (W *ᵥ rationalToAdelicVector (m • y)) = m • c.eV.symm (W *ᵥ rationalToAdelicVector y) := fun m y => by
    rw [← map_nsmul, ← mulVec_smul]; congr 2; funext k; simp [rationalToAdelicVector]
  refine ⟨⟨Γ, e, h, E, rf, s, hs, ζ, hζ, ρ, fun φ => finrank_eigenspace_of_kottwitz c Dv ℓ ρ (fun o z => by rw [hρ]; exact hT o z)
    (fun j0 => by have := hr j0 ⟨⊥, Ideal.isPrime_bot⟩; rwa [Module.rankAtStalk_eq_finrank_of_free] at this) φ,
    j, j_smul₂, tor, surj, W, eta, fun y y' => ?_⟩⟩
  obtain ⟨n, hn, k⟩ := tor y
  obtain ⟨n', hn', k'⟩ := tor y'
  have hm := Nat.mul_pos hn hn'
  replace k : (n * n') • j y ∈ Γ := by rw [mul_comm, mul_smul]; exact Γ.nsmul_mem k _
  replace k' : (n * n') • j y' ∈ Γ := by rw [mul_smul]; exact Γ.nsmul_mem k' _
  generalize n * n' = m at *
  have dv : ∀ y : UnitaryLift.EvenUnitaryIndex Rank.r → F, ∃ y₁, m • y₁ = y := fun y =>
    ⟨(m : F)⁻¹ • y, by rw [← Nat.cast_smul_eq_nsmul F, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hm.ne'), one_smul]⟩
  obtain ⟨y, rfl⟩ := dv y
  obtain ⟨y', rfl⟩ := dv y'
  rw [map_nsmul, ← mul_smul] at k k'
  have := hz _ _ _ _ (eta y) (eta y') _ (Nat.mul_pos hm hm) k k'
  rw [hA, hA]
  simp only [map_nsmul, AddMonoidHom.nsmul_apply, LinearMap.smul_apply, mul_smul] at this ⊢
  rw [this]; congr 1; simp only [nsmul_eq_mul]; push_cast; ring
end ComplexPointsUniformised
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
set_option backward.isDefEq.respectTransparency.types false
open NumberField Matrix Complex Multiplicative
noncomputable section
namespace IwahoriModel
namespace ComplexPointsUniformised
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
theorem tr_star (x : F) : Algebra.trace ℚ F (star x) = Algebra.trace ℚ F x :=
  Algebra.trace_eq_of_algEquiv ((IsCMField.complexConj F).restrictScalars ℚ) x
theorem ex_rep (G : F →ₗ[ℚ] ℚ) : ∃ γ : F, ∀ x, G x = Algebra.trace ℚ F (γ * x) := by
  refine ⟨((Algebra.traceForm ℚ F).toDual (traceForm_nondegenerate ℚ F)).symm G, fun x => ?_⟩
  rw [← Algebra.traceForm_apply, ← LinearMap.BilinForm.toDual_def (traceForm_nondegenerate ℚ F), LinearEquiv.apply_symm_apply]
theorem tr_inj {a : F} (h : ∀ x, Algebra.trace ℚ F (a * x) = 0) : a = 0 :=
  (traceForm_nondegenerate ℚ F).1 a fun x => by rw [Algebra.traceForm_apply]; exact h x
theorem form_core (ξ : F) (hξ : star ξ = -ξ) (h0 : ξ ≠ 0) (B : (UnitaryLift.EvenUnitaryIndex Rank.r → F) →+ (UnitaryLift.EvenUnitaryIndex Rank.r → F) →+ ℚ)
    (sk : ∀ y y', B y y' = -B y' y) (adj : ∀ (a : F) y y', B (a • y) y' = B y (star a • y')) :
    ∃ β : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) F, βᴴ = β ∧ ∀ y y', B y y' = trF ξ β y y' := by
  have G : ∀ k l : UnitaryLift.EvenUnitaryIndex Rank.r, ∃ γ : F, ∀ a, B (Pi.single k 1) (Pi.single l a) = Algebra.trace ℚ F (γ * a) := fun k l =>
    ex_rep ((B (Pi.single k 1)).comp (AddMonoidHom.single (fun _ : UnitaryLift.EvenUnitaryIndex Rank.r => F) l)).toRatLinearMap
  choose γ hγ using G
  have ps : ∀ (k : UnitaryLift.EvenUnitaryIndex Rank.r) (a : F), (Pi.single k a : UnitaryLift.EvenUnitaryIndex Rank.r → F) = a • Pi.single k 1 := fun k a => by
    funext i; rcases eq_or_ne i k with rfl | hi <;> simp [*]
  have hγs : ∀ k l, γ k l = -star (γ l k) := fun k l => by
    rw [← sub_eq_zero, sub_neg_eq_add]
    refine tr_inj fun a => ?_
    have e1 := hγ k l a
    have e2 := hγ l k (star a)
    have e : Algebra.trace ℚ F (γ k l * a) = -Algebra.trace ℚ F (γ l k * star a) := by
      rw [← hγ, ← hγ, sk, ps l a, adj, ← ps]
    rw [add_mul, map_add, e, ← tr_star (γ l k * star a), star_mul, star_star, mul_comm a, neg_add_cancel]
  refine ⟨Matrix.of fun k l => ξ⁻¹ * γ k l, ?_, fun y y' => ?_⟩
  · ext k l
    rw [conjTranspose_apply, of_apply, of_apply, star_mul', star_inv₀, hξ, hγs k l, inv_neg]; ring
  have term : ∀ k l, B (Pi.single k (y k)) (Pi.single l (y' l)) = Algebra.trace ℚ F (γ k l * (star (y k) * y' l)) :=
    fun k l => by rw [ps k (y k), adj, ps l (y' l), smul_smul, ← ps, hγ]
  conv_lhs => rw [← Finset.univ_sum_single y, ← Finset.univ_sum_single y']
  simp only [map_sum, AddMonoidHom.finsetSum_apply, term, trF, dotProduct, mulVec, Finset.mul_sum, Pi.star_apply,
    of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  congr 1; field_simp
theorem riemannFormIsTraceForm_holds : RiemannFormIsTraceForm := by
  intro F _ _ _ c p u
  have rat : ∀ y y', ∃ r : ℚ, (r : ℝ) = u.E (u.j y) (u.j y') := fun y y' => by
    obtain ⟨n, hn, h⟩ := u.tor y
    obtain ⟨m, hm, h'⟩ := u.tor y'
    obtain ⟨i, hi⟩ := u.rf.1.int _ h _ h'
    rw [map_nsmul, map_nsmul, LinearMap.smul_apply, nsmul_eq_mul, nsmul_eq_mul] at hi
    exact ⟨i / (m * n), by push_cast; rw [← hi]; field_simp⟩
  choose f hf using rat
  let B : (UnitaryLift.EvenUnitaryIndex Rank.r → F) →+ (UnitaryLift.EvenUnitaryIndex Rank.r → F) →+ ℚ := AddMonoidHom.mk' (fun y => AddMonoidHom.mk' (f y) fun a b =>
    Rat.cast_injective (α := ℝ) (by simp [hf])) fun a b => AddMonoidHom.ext fun y =>
      Rat.cast_injective (α := ℝ) (by simp [hf])
  have hB : ∀ y y', (B y y' : ℝ) = u.E (u.j y) (u.j y') := hf
  have dv : ∀ (n : ℕ), 0 < n → ∀ y : UnitaryLift.EvenUnitaryIndex Rank.r → F, ∃ y₁, n • y₁ = y := fun n hn y =>
    ⟨(n : F)⁻¹ • y, by rw [← Nat.cast_smul_eq_nsmul F, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hn.ne'), one_smul]⟩
  have hO : ∀ (o : c.D.O) y, c.eV.symm (u.W *ᵥ rationalToAdelicVector ((c.eO o : F) • y)) = o • c.eV.symm (u.W *ᵥ rationalToAdelicVector y) := fun o y => by
    apply c.eV.injective
    rw [c.eV_lin, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, ← mulVec_smul]
    congr 1; funext k; simp [rationalToAdelicVector, Algebra.smul_def]
  have a1 : ∀ (o : c.D.O) y y', u.E (u.j ((c.eO o : F) • y)) (u.j y') =
      u.E (u.j y) (u.j (star (c.eO o : F) • y')) := by
    intro o y y'
    rw [← sub_eq_zero]
    refine UnitaryShimuraModels.Un.real_zero fun n hn => ?_
    obtain ⟨y, rfl⟩ := dv n hn y
    have h1 := u.weil ((c.eO o : F) • y) y'
    have h2 := u.weil y (star (c.eO o : F) • y')
    rw [hO, c.D.ψ_adj, ← hO, c.orderEquiv_star, h2] at h1
    obtain ⟨m, hm⟩ := UnitaryShimuraModels.Un.exp_eq h1
    rw [smul_comm (_ : F) n y]
    simp only [map_nsmul, LinearMap.smul_apply]
    rw [nsmul_eq_mul, nsmul_eq_mul]
    rcases u.hs with s | s <;> rw [s] at hm
    · exact ⟨-m, by push_cast; rw [← hm]; ring⟩
    · exact ⟨m, by rw [← hm]; ring⟩
  have adj : ∀ (a : F) y y', B (a • y) y' = B y (star a • y') := fun a y y' => by
    obtain ⟨n, o, hn, ho⟩ := int_mult a
    have h := a1 (c.eO.symm o) y y'
    rw [RingEquiv.apply_symm_apply, ← ho, star_nsmul, smul_assoc, smul_assoc] at h
    simp only [map_nsmul, LinearMap.smul_apply] at h
    rw [nsmul_eq_mul, nsmul_eq_mul] at h
    refine Rat.cast_injective (α := ℝ) ?_
    rw [hB, hB]
    exact mul_left_cancel₀ (Nat.cast_ne_zero.2 hn.ne') h
  have h0 : c.ξ ≠ 0 := fun h => by
    have := c.ξ_im (Classical.arbitrary _)
    simp [h] at this
  obtain ⟨β, hβ, h⟩ := form_core c.ξ c.ξ_star h0 B
    (fun y y' => Rat.cast_injective (α := ℝ) (by push_cast; rw [hB, hB]; exact UnitaryShimuraModels.Un.skew u.rf.1.alt _ _)) adj
  exact ⟨β, hβ, fun y y' => by rw [← hB, h]⟩
end ComplexPointsUniformised
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
set_option backward.isDefEq.respectTransparency.types false
open NumberField Matrix Complex Multiplicative IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
noncomputable section
namespace IwahoriModel
namespace ComplexPointsUniformised
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
theorem chi_of (c : UnitaryPELSetting F) : UnitaryShimuraModels.PELDatumExistence.IsChi c.χ := ⟨c.χ_rat, fun z hz => c.χ_int z hz⟩
theorem adele_eq_zero_of_divisible {a : Ad F} (h : ∀ n : ℕ, 0 < n → ∃ r ∈ finiteIntegralAdeles F, a = n • r) : a = 0 := by
  refine FiniteAdeleRing.ext _ fun u => ?_
  by_contra c
  have p0 : 0 < Ideal.absNorm u.asIdeal := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 u.ne_bot)
  have p1 : Valued.v ((Ideal.absNorm u.asIdeal : ℕ) : Ew F u) < 1 := by
    rw [← map_natCast (algebraMap F (Ew F u)), v_alg, ← map_natCast (algebraMap (𝓞 F) F),
      HeightOneSpectrum.valuation_lt_one_iff_mem]
    exact Ideal.absNorm_mem _
  obtain ⟨n, hn⟩ := exists_pow_lt₀ p1 (Units.mk0 (Valued.v (a u)) ((Valuation.ne_zero_iff _).2 c))
  obtain ⟨r, hr, rfl⟩ := h _ (pow_pos p0 n)
  refine hn.not_ge ?_
  rw [Units.val_mk0, ← ev_apply, map_nsmul, nsmul_eq_mul, map_mul, Nat.cast_pow, map_pow]
  exact mul_le_of_le_one_right' (hr u)
theorem chi_zero {χ : Ad F →+ UnitaryShimuraModels.RatModInt} (hχ : UnitaryShimuraModels.PELDatumExistence.IsChi χ) {x : Ad F}
    (h : ∀ a : F, χ (algebraMap F (Ad F) a * x) = 0) : x = 0 := by
  obtain ⟨D, hD, den⟩ := hχ.den
  have all : ∀ t : Ad F, (∀ a : F, χ (algebraMap F (Ad F) a * t) = 0) → ∀ z, χ (z * t) = 0 := fun t ht z => by
    obtain ⟨M, hM, hMt⟩ := den_ad t
    obtain ⟨a, w, hw, rfl⟩ := UnitaryShimuraModels.PELDatumExistence.approx z M hM
    rw [add_mul, map_add, ht, zero_add, smul_mul_assoc, ← mul_smul_comm]
    exact hχ.int _ (mul_mem hw hMt)
  have hD0 : D • x = 0 := adele_eq_zero_of_divisible fun n hn => by
    have hn' : (n : F) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    have hn1 : n • (algebraMap F (Ad F) (n : F)⁻¹ * x) = x := by
      rw [nsmul_eq_mul, ← mul_assoc, ← map_natCast (algebraMap F (Ad F)), ← map_mul, mul_inv_cancel₀ hn', map_one, one_mul]
    refine ⟨D • (algebraMap F (Ad F) (n : F)⁻¹ * x), den _ fun z _ => all _ (fun a => ?_) z, ?_⟩
    · rw [← mul_assoc, ← map_mul]; exact h _
    · rw [smul_comm, hn1]
  have e : x = algebraMap F (Ad F) (D : F)⁻¹ * (D • x) := by
    rw [nsmul_eq_mul, ← mul_assoc, ← map_natCast (algebraMap F (Ad F)), ← map_mul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 hD.ne'), map_one, one_mul]
  rw [e, hD0, mul_zero]
open UnitaryShimuraModels.Un in
theorem exists_multiplier_character_eq (c : UnitaryPELSetting F) (ζ ζ' : Multiplicative UnitaryShimuraModels.RatModInt →* ℂˣ) (h : Function.Injective ζ) :
    ∃ ν ∈ UnitarySimilitudeShimura.RationalFiniteAdeles F, ∀ a, ζ (ofAdd (c.χ (ν * a))) = ζ' (ofAdd (c.χ a)) := by
  classical
  choose! n hn using fun (m : ℕ) (hm : 0 < m) => zeta_cmp ζ ζ' h hm
  obtain ⟨ν, h1, h2⟩ := lim (hat_cpt (E := F)) (fun m => (n m : Ad F)) fun m l hm hl => by
    have e := h ((hn (m * l) (Nat.mul_pos hm hl) _ (by rw [mul_comm, mul_smul, ratModInt_nsmul_inv hm, smul_zero])).trans
      (hn m hm _ (ratModInt_nsmul_inv hm)).symm)
    obtain ⟨d, hd⟩ := ratModInt_dvd_of_zsmul_inv_eq_zero hm (i := n (m * l) - n m) (by rw [sub_smul, ofAdd.injective e, sub_self])
    exact ⟨d, intCast_mem (finiteIntegralAdeles F) d, by rw [sub_eq_iff_eq_add'.1 hd]; simp⟩
  refine ⟨ν, closure_mono ?_ h1, fun a => ?_⟩
  · rintro _ ⟨m, rfl⟩; exact intCast_mem (RingHom.range _) _
  obtain ⟨m, hm, ha⟩ := den_ad a
  obtain ⟨r, hr, rfl⟩ := h2 m hm
  rw [← hn m hm _ (by rw [← map_nsmul]; exact c.χ_int _ ha), add_mul, map_add, smul_mul_assoc, ← mul_smul_comm,
    c.χ_int _ (mul_mem (show r ∈ finiteIntegralAdeles F from hr) ha), _root_.add_zero, ← zsmul_eq_mul, map_zsmul]
theorem col_dot (N : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) (k l : UnitaryLift.EvenUnitaryIndex Rank.r) (t : F) :
    star (rationalToAdelicVector (Pi.single k (1 : F))) ⬝ᵥ (N *ᵥ rationalToAdelicVector (Pi.single l t)) = N k l * algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) t := by
  have a1 : star (rationalToAdelicVector (Pi.single k (1 : F) : UnitaryLift.EvenUnitaryIndex Rank.r → F)) = Pi.single k 1 := by
    funext i; rcases eq_or_ne i k with rfl | hi <;> simp [rationalToAdelicVector, *]
  have a2 : rationalToAdelicVector (Pi.single l t : UnitaryLift.EvenUnitaryIndex Rank.r → F) = Pi.single l (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) t) := by
    funext i; rcases eq_or_ne i l with rfl | hi <;> simp [rationalToAdelicVector, *]
  rw [a1, a2, single_one_dotProduct]
  simp [Matrix.mulVec_single]
theorem formSimilitudeCondition_holds : FormSimilitudeCondition := by
  intro F _ _ _ c p u β hβ hf
  have hχ := chi_of c
  obtain ⟨ζ', hζ', h'⟩ := UnitaryShimuraModels.Un.ex_std u.hs
  obtain ⟨ν, n1, h1⟩ := exists_multiplier_character_eq c u.ζ ζ' u.hζ
  obtain ⟨ν', n2, h2⟩ := exists_multiplier_character_eq c ζ' u.ζ hζ'
  have e1 : ν * ν' = 1 := by
    rw [← sub_eq_zero]
    refine chi_zero hχ fun a => ?_
    rw [mul_sub, map_sub, sub_eq_zero, mul_one, mul_comm _ (ν * ν'), mul_assoc]
    exact ofAdd.injective (u.hζ ((h1 _).trans (h2 _)))
  set M := u.Wᴴ * UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ F) * u.W with hM
  set Bm := β.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) with hBm
  have dot1 : ∀ v v' : UnitaryLift.EvenUnitaryIndex Rank.r → AutomorphicRepresentationsGL.FiniteAdeles₄ F,
      star (u.W *ᵥ v) ⬝ᵥ (UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ F) *ᵥ (u.W *ᵥ v')) = star v ⬝ᵥ (M *ᵥ v') := fun v v' => by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec]
  have dot2 : ∀ y y' : UnitaryLift.EvenUnitaryIndex Rank.r → F, star (rationalToAdelicVector y) ⬝ᵥ (Bm *ᵥ rationalToAdelicVector y') =
      algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (star y ⬝ᵥ (β *ᵥ y')) := fun y y' => by
    simp only [dotProduct, mulVec, rationalToAdelicVector, Pi.star_apply, Bm, Matrix.map_apply, map_sum, map_mul, ArithmeticGroupCohomology.alg_star]
  have key : ∀ y y', c.χ (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) c.ξ * (star (rationalToAdelicVector y) ⬝ᵥ ((M - ν • Bm) *ᵥ rationalToAdelicVector y'))) = 0 := fun y y' => by
    have z1 : u.ζ (ofAdd (c.D.ψ (c.eV.symm (u.W *ᵥ rationalToAdelicVector y)) (c.eV.symm (u.W *ᵥ rationalToAdelicVector y')))) =
        ζ' (ofAdd ((trF c.ξ β y y' : ℚ) : UnitaryShimuraModels.RatModInt)) := Units.ext (by rw [u.weil, hf, h'])
    have z2 := h1 (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (c.ξ * (star y ⬝ᵥ (β *ᵥ y'))))
    rw [c.χ_rat] at z2
    have z3 := ofAdd.injective (u.hζ (z1.trans z2.symm))
    rw [c.ψ_eq, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, dot1] at z3
    rw [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, dot2, mul_sub, map_sub, z3,
      sub_eq_zero, map_mul (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F))]
    congr 1; ring
  have h0 : c.ξ ≠ 0 := fun h => by
    have := c.ξ_im (Classical.arbitrary _)
    simp [h] at this
  have N0 : M - ν • Bm = 0 := by
    refine Matrix.ext fun k l => ?_
    show (M - ν • Bm) k l = 0
    refine chi_zero hχ fun a => ?_
    have := key (Pi.single k 1) (Pi.single l (c.ξ⁻¹ * a))
    rw [col_dot, mul_left_comm, ← map_mul, mul_inv_cancel_left₀ h0, mul_comm] at this
    exact this
  refine ⟨⟨⟨ν, n1⟩, ⟨ν', n2⟩, Subtype.ext e1, Subtype.ext (by rw [mul_comm]; exact e1)⟩, ?_⟩
  exact sub_eq_zero.1 N0
end ComplexPointsUniformised
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix Complex
noncomputable section
namespace IwahoriModel
namespace ComplexPointsUniformised
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
theorem isC (w : InfinitePlace F) : w.IsComplex := IsTotallyComplex.isComplex w
theorem span_place : ⊤ ≤ Submodule.span ℝ
    (Set.range fun i => (fun w : InfinitePlace F => w.embedding (integralBasis F i))) := by
  let T : mixedEmbedding.mixedSpace F →ₗ[ℝ] (InfinitePlace F → ℂ) :=
    LinearMap.pi fun w => (LinearMap.proj ⟨w, isC w⟩) ∘ₗ (LinearMap.snd ℝ _ _)
  have hT : ∀ i, T (mixedEmbedding.latticeBasis F i) = fun w : InfinitePlace F => w.embedding (integralBasis F i) :=
    fun i => by
      funext w
      simp only [T, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.snd_apply,
        mixedEmbedding.latticeBasis_apply, mixedEmbedding.mixedEmbedding_apply_isComplex]
  have sT : Function.Surjective T := fun t => ⟨(0, fun w => t w.1), by funext w; rfl⟩
  have e : Submodule.span ℝ (Set.range fun i => (fun w : InfinitePlace F => w.embedding (integralBasis F i))) =
      (⊤ : Submodule ℝ _).map T := by
    rw [← (mixedEmbedding.latticeBasis F).span_eq, Submodule.map_span, ← Set.range_comp]
    congr 2; funext i; exact (hT i).symm
  rw [e, Submodule.map_top, LinearMap.range_eq_top.2 sT]
theorem card_places : 2 * Fintype.card (InfinitePlace F) = Module.finrank ℚ F := by
  have h0 : InfinitePlace.nrRealPlaces F = 0 := nrRealPlaces_eq_zero_iff.2 inferInstance
  have h1 := InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces F
  have := InfinitePlace.card_add_two_mul_card_eq_rank F
  rw [h0, zero_add] at h1 this
  rw [h1, this]
abbrev bq : Module.Basis (Σ _ : UnitaryLift.EvenUnitaryIndex Rank.r, Module.Free.ChooseBasisIndex ℤ (𝓞 F)) ℚ (UnitaryLift.EvenUnitaryIndex Rank.r → F) :=
  Pi.basis fun _ => integralBasis F
theorem archEmbedding_map_add (y y' : UnitaryLift.EvenUnitaryIndex Rank.r → F) : archimedeanEmbeddingVector (y + y') = archimedeanEmbeddingVector y + archimedeanEmbeddingVector y' := by
  funext w i; simp [archimedeanEmbeddingVector]
theorem archEmbedding_zero : archimedeanEmbeddingVector (0 : UnitaryLift.EvenUnitaryIndex Rank.r → F) = 0 := by funext w i; simp [archimedeanEmbeddingVector]
theorem archEmbedding_rat_smul (q : ℚ) (y : UnitaryLift.EvenUnitaryIndex Rank.r → F) : archimedeanEmbeddingVector (q • y) = q • archimedeanEmbeddingVector y := by
  funext w i; simp only [archimedeanEmbeddingVector, Pi.smul_apply]; exact map_rat_smul w.embedding q (y i)
theorem top_le_span_archEmbedding_basis : ⊤ ≤ Submodule.span ℝ (Set.range fun x => archimedeanEmbeddingVector (bq (F := F) x)) := by
  set S := Submodule.span ℝ (Set.range fun x => archimedeanEmbeddingVector (bq (F := F) x))
  let L : UnitaryLift.EvenUnitaryIndex Rank.r → (InfinitePlace F → ℂ) →ₗ[ℝ] (InfinitePlace F → UnitaryLift.EvenUnitaryIndex Rank.r → ℂ) := fun k =>
    LinearMap.pi fun w => (LinearMap.single ℝ (fun _ : UnitaryLift.EvenUnitaryIndex Rank.r => ℂ) k) ∘ₗ LinearMap.proj w
  have hL : ∀ k t, L k t ∈ S := fun k t => by
    have ht : t ∈ Submodule.span ℝ (Set.range fun i => (fun w : InfinitePlace F => w.embedding (integralBasis F i))) :=
      span_place trivial
    refine (Submodule.map_span_le (L k) _ S).2 ?_ ⟨t, ht, rfl⟩
    rintro _ ⟨i, rfl⟩
    refine Submodule.subset_span ⟨⟨k, i⟩, ?_⟩
    funext w l
    rcases eq_or_ne l k with rfl | hl <;> simp [L, archimedeanEmbeddingVector, bq, Pi.basis_apply, *]
  intro v _
  have e : v = ∑ k, L k (fun w => v w k) := by
    funext w l
    simp [L, Finset.sum_apply, Pi.single_apply]
  rw [e]
  exact S.sum_mem fun k _ => hL k _
theorem realExtensionExists_holds : RealExtensionExists := by
  intro F _ _ _ c p u
  have hg : c.D.g = Rank.r * Module.finrank ℚ F := by
    rw [← c.D.rk, ← RingOfIntegers.rank]; congr 1; exact c.eO.toAddEquiv.toIntLinearEquiv.finrank_eq
  have c4 : Fintype.card (UnitaryLift.EvenUnitaryIndex Rank.r) = 2 * Rank.r := (Fintype.card_congr IwahoriModel.VH.ix4).trans (Fintype.card_fin _)
  have cκ : Fintype.card (Σ _ : UnitaryLift.EvenUnitaryIndex Rank.r, Module.Free.ChooseBasisIndex ℤ (𝓞 F)) = 2 * Rank.r * Module.finrank ℚ F := by
    rw [Fintype.card_sigma, Finset.sum_const, Finset.card_univ, ← Module.finrank_eq_card_chooseBasisIndex,
      RingOfIntegers.rank, smul_eq_mul, c4]
  have cP : Module.finrank ℝ (InfinitePlace F → UnitaryLift.EvenUnitaryIndex Rank.r → ℂ) = 2 * Rank.r * Module.finrank ℚ F := by
    rw [Module.finrank_pi_fintype ℝ]
    simp only [Module.finrank_pi_fintype ℝ, Complex.finrank_real_complex, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, c4]
    rw [← card_places]; ring
  have cG : Module.finrank ℝ (Fin c.D.g → ℂ) = 2 * Rank.r * Module.finrank ℚ F := by
    rw [Module.finrank_pi_fintype ℝ]
    simp only [Complex.finrank_real_complex, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [hg]; ring
  have top : ∀ y : UnitaryLift.EvenUnitaryIndex Rank.r → F, y ∈ Submodule.span ℚ (Set.range (bq (F := F))) := fun y => by
    rw [Module.Basis.span_eq]; trivial
  have spG : ⊤ ≤ Submodule.span ℝ (Set.range fun x => u.j (bq (F := F) x)) := by
    set S := Submodule.span ℝ (Set.range fun x => u.j (bq (F := F) x))
    have jy : ∀ y : UnitaryLift.EvenUnitaryIndex Rank.r → F, u.j y ∈ S := fun y => by
      induction top y using Submodule.span_induction with
      | mem x hx => obtain ⟨i, rfl⟩ := hx; exact Submodule.subset_span ⟨i, rfl⟩
      | zero => simp
      | add x y _ _ hx hy => rw [map_add]; exact S.add_mem hx hy
      | smul q x _ hx => rw [map_rat_smul]; exact S.smul_of_tower_mem q hx
    obtain ⟨b₀, hb⟩ := u.h.lat
    rw [← b₀.span_eq]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    obtain ⟨y, hy⟩ := u.surj (b₀ i) (by rw [hb]; exact Submodule.subset_span ⟨i, rfl⟩)
    rw [← hy]; exact jy y
  let bP := basisOfTopLeSpanOfCardEqFinrank (fun x => archimedeanEmbeddingVector (bq (F := F) x)) top_le_span_archEmbedding_basis (by rw [cκ, cP])
  let bG := basisOfTopLeSpanOfCardEqFinrank (fun x => u.j (bq (F := F) x)) spG (by rw [cκ, cG])
  have hP : ∀ x, bP x = archimedeanEmbeddingVector (bq (F := F) x) := fun x =>
    congrFun (coe_basisOfTopLeSpanOfCardEqFinrank _ _ _) x
  have hG : ∀ x, bG x = u.j (bq (F := F) x) := fun x =>
    congrFun (coe_basisOfTopLeSpanOfCardEqFinrank _ _ _) x
  refine ⟨bP.equiv bG (Equiv.refl _), fun y => ?_⟩
  induction top y using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    rw [← hP, Module.Basis.equiv_apply, Equiv.refl_apply, hG]
  | zero => rw [archEmbedding_zero]; simp
  | add x y _ _ hx hy => rw [archEmbedding_map_add, map_add, map_add, hx, hy]
  | smul q x _ hx => rw [archEmbedding_rat_smul, map_rat_smul, hx, map_rat_smul]
end ComplexPointsUniformised
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix Complex
open scoped ComplexOrder ComplexConjugate
noncomputable section
namespace IwahoriModel.UnIff
open _root_.UnitaryCusps
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
abbrev HSp (F : Type) [Field F] [NumberField F] : Type := InfinitePlace F → BlockIndex₅ → ℂ
def frameComplexStructure (Z : InfiniteFrame F) : Module.End ℝ (HSp F) where
  toFun Y w := planeComplexStructure (Z w) *ᵥ Y w
  map_add' Y Y' := by funext w; simp [mulVec_add]
  map_smul' r Y := by funext w; simp [mulVec_smul]
theorem frameComplexStructure_apply (Z : InfiniteFrame F) (Y : HSp F) (w) : frameComplexStructure Z Y w = planeComplexStructure (Z w) *ᵥ Y w := rfl
theorem frameComplexStructure_sq {Z : InfiniteFrame F} (hZ : IsNeg Z) : frameComplexStructure Z * frameComplexStructure Z = -1 := by
  refine LinearMap.ext fun Y => funext fun w => ?_
  change planeComplexStructure (Z w) *ᵥ (planeComplexStructure (Z w) *ᵥ Y w) = -(Y w)
  rw [mulVec_mulVec, planeComplexStructure_sq (det_unit (hZ w)), neg_mulVec, one_mulVec]
def mulH (a : F) : Module.End ℝ (HSp F) where
  toFun Y w := w.embedding a • Y w
  map_add' Y Y' := by funext w; simp [smul_add]
  map_smul' r Y := by funext w; exact smul_comm (w.embedding a) r (Y w)
theorem archMul_apply (a : F) (Y : HSp F) (w) : mulH a Y w = w.embedding a • Y w := rfl
theorem mulH_frameComplexStructure (a : F) (Z : InfiniteFrame F) (Y : HSp F) : mulH a (frameComplexStructure Z Y) = frameComplexStructure Z (mulH a Y) := by
  funext w; simp [archMul_apply, frameComplexStructure_apply, mulVec_smul]
theorem emb_star (w : InfinitePlace F) (a : F) : w.embedding (star a) = conj (w.embedding a) :=
  IsCMField.complexEmbedding_complexConj F _ a
def placePairing (ξ : ℂ) (y y' : BlockIndex₅ → ℂ) : ℝ := 2 * (ξ * (star y ⬝ᵥ (Sfm ℂ *ᵥ y'))).re
theorem placePairing_smul_left (ξ : ℂ) (r : ℝ) (y y' : BlockIndex₅ → ℂ) : placePairing ξ (r • y) y' = r * placePairing ξ y y' := by
  unfold placePairing
  rw [star_smul, star_trivial, smul_dotProduct, mul_smul_comm, Complex.smul_re]; ring
theorem placePairing_smul_right (ξ : ℂ) (r : ℝ) (y y' : BlockIndex₅ → ℂ) : placePairing ξ y (r • y') = r * placePairing ξ y y' := by
  unfold placePairing
  rw [mulVec_smul, dotProduct_smul, mul_smul_comm, Complex.smul_re]; ring
theorem placePairing_add_left (ξ : ℂ) (y y'' y' : BlockIndex₅ → ℂ) : placePairing ξ (y + y'') y' = placePairing ξ y y' + placePairing ξ y'' y' := by
  unfold placePairing
  rw [star_add, add_dotProduct, mul_add, Complex.add_re]; ring
theorem placePairing_add_right (ξ : ℂ) (y y' y'' : BlockIndex₅ → ℂ) : placePairing ξ y (y' + y'') = placePairing ξ y y' + placePairing ξ y y'' := by
  unfold placePairing
  rw [mulVec_add, dotProduct_add, mul_add, Complex.add_re]; ring
def archRiemannForm (c : UnitaryPELSetting F) : HSp F →ₗ[ℝ] HSp F →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun Y Y' => ∑ w, placePairing (w.embedding c.ξ) (Y w) (Y' w))
    (fun Y Y'' Y' => by simp only [Pi.add_apply, placePairing_add_left, Finset.sum_add_distrib])
    (fun r Y Y' => by simp only [Pi.smul_apply, placePairing_smul_left, smul_eq_mul, Finset.mul_sum])
    (fun Y Y' Y'' => by simp only [Pi.add_apply, placePairing_add_right, Finset.sum_add_distrib])
    (fun r Y Y' => by simp only [Pi.smul_apply, placePairing_smul_right, smul_eq_mul, Finset.mul_sum])
theorem archRiemannForm_apply (c : UnitaryPELSetting F) (Y Y' : HSp F) : archRiemannForm c Y Y' = ∑ w, placePairing (w.embedding c.ξ) (Y w) (Y' w) := rfl
end IwahoriModel.UnIff
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix Complex
open scoped ComplexOrder ComplexConjugate
noncomputable section
namespace IwahoriModel.UnIff
open _root_.UnitaryCusps
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
theorem splitFormMatrix_mulVec (y : BlockIndex₅ → ℂ) : Sfm ℂ *ᵥ y = Sum.elim (y ∘ Sum.inr) (y ∘ Sum.inl) := by
  rw [Sfm, fromBlocks_mulVec]; simp only [zero_mulVec, one_mulVec, zero_add, add_zero]
theorem splitFormMatrix_form_eq_sum (y y' : BlockIndex₅ → ℂ) :
    star y ⬝ᵥ (Sfm ℂ *ᵥ y') = ∑ i, (conj (y (Sum.inl i)) * y' (Sum.inr i) + conj (y (Sum.inr i)) * y' (Sum.inl i)) := by
  rw [splitFormMatrix_mulVec, dotProduct, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  rfl
theorem splitFormMatrix_form_self_im (y : BlockIndex₅ → ℂ) : (star y ⬝ᵥ (Sfm ℂ *ᵥ y)).im = 0 := by
  rw [splitFormMatrix_form_eq_sum, Complex.im_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  simp only [Complex.add_im, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
theorem xi_re (c : UnitaryPELSetting F) (w : InfinitePlace F) : (w.embedding c.ξ).re = 0 := by
  have h := congrArg Complex.re (emb_star w c.ξ)
  rw [c.ξ_star, map_neg, Complex.neg_re, Complex.conj_re] at h
  linarith
theorem archRiemannForm_self_eq_zero (c : UnitaryPELSetting F) (Y : HSp F) : archRiemannForm c Y Y = 0 := by
  rw [archRiemannForm_apply]
  refine Finset.sum_eq_zero fun w _ => ?_
  rw [placePairing, Complex.mul_re, xi_re, splitFormMatrix_form_self_im]; ring
theorem archRiemannForm_frameComplexStructure {Z : InfiniteFrame F} (hZ : IsNeg Z) (c : UnitaryPELSetting F) (Y Y' : HSp F) :
    archRiemannForm c (frameComplexStructure Z Y) (frameComplexStructure Z Y') = archRiemannForm c Y Y' := by
  simp only [archRiemannForm_apply, frameComplexStructure_apply, placePairing, splitForm_planeComplexStructure (det_unit (hZ _))]
theorem archRiemannForm_neg_complexStructure_pos {Z : InfiniteFrame F} (hZ : IsNeg Z) (c : UnitaryPELSetting F) {Y : HSp F} (hY : Y ≠ 0) :
    0 < archRiemannForm c (-(frameComplexStructure Z Y)) Y := by
  have key : ∀ w, placePairing (w.embedding c.ξ) ((-(frameComplexStructure Z Y)) w) (Y w) =
      2 * (w.embedding c.ξ).im * majorantNormSq (Z w) (Y w) := fun w => by
    rw [placePairing, Pi.neg_apply, frameComplexStructure_apply, star_neg, neg_dotProduct, form_J, majorantNormSq]
    have e : w.embedding c.ξ = ((w.embedding c.ξ).im : ℂ) * I := by
      apply Complex.ext <;> simp [xi_re]
    rw [e]
    simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  obtain ⟨w₀, hw₀⟩ : ∃ w, Y w ≠ 0 := by
    by_contra hc; exact hY (funext fun w => not_not.1 fun h => hc ⟨w, h⟩)
  rw [archRiemannForm_apply]
  simp only [key]
  refine Finset.sum_pos' (fun w _ => ?_) ⟨w₀, Finset.mem_univ _, ?_⟩
  · exact mul_nonneg (mul_nonneg zero_le_two (c.ξ_im w).le) (majorant_nonneg₃ (Z w) (hZ w) _)
  · exact mul_pos (mul_pos two_pos (c.ξ_im w₀)) (majorant_pos₂ (Z w₀) (hZ w₀) hw₀)
theorem archRiemannForm_archMul_left (c : UnitaryPELSetting F) (a : F) (Y Y' : HSp F) : archRiemannForm c (mulH a Y) Y' = archRiemannForm c Y (mulH (star a) Y') := by
  simp only [archRiemannForm_apply, archMul_apply, placePairing, star_smul, smul_dotProduct, mulVec_smul, dotProduct_smul, emb_star,
    smul_eq_mul, RCLike.star_def]
end IwahoriModel.UnIff
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix Complex
open scoped Real
noncomputable section
namespace IwahoriModel
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
def twistedAdelicEmbedding (c : UnitaryPELSetting F) (x : GUa F) (y : UnitaryLift.EvenUnitaryIndex Rank.r → F) : c.D.V := c.eV.symm ((x⁻¹ : GUa F).1.val *ᵥ rationalToAdelicVector y)
def trS (c : UnitaryPELSetting F) (y y' : UnitaryLift.EvenUnitaryIndex Rank.r → F) : ℚ := Algebra.trace ℚ F (c.ξ * (star y ⬝ᵥ (UnitaryLift.EvenFormMatrix Rank.r F *ᵥ y')))
structure Pres (c : UnitaryPELSetting F) {i : IwahoriModel.SG.Lev c.D} (o : IwahoriModel.SG.NaiveModuliObject i ℂ) (d : o.X.Lie) (ex : d.V →+ o.X.P ℂ)
    (x : GUa F) (K : (InfinitePlace F → UnitaryLift.EvenUnitaryIndex Rank.r → ℂ) →ₗ[ℝ] d.V) (q : ℚ) : Prop where
  exp : UnitaryShimuraModels.PeriodMap₃.IsExp o.X d ex
  bij : Function.Bijective K
  ker : ∀ y, ex (K (archimedeanEmbeddingVector y)) = 0 ↔ twistedAdelicEmbedding c x y ∈ c.D.Λ
  onto : ∀ v, ex v = 0 → ∃ y, K (archimedeanEmbeddingVector y) = v
  lin : ∀ (b : c.D.O) (y : UnitaryLift.EvenUnitaryIndex Rank.r → F), ex (K (archimedeanEmbeddingVector fun j => (c.eO b : F) * y j)) = UnitaryShimuraModels.orderActionOnPoints o.ι b (ex (K (archimedeanEmbeddingVector y)))
  P : ∀ j y, twistedAdelicEmbedding c x y - (i.n : ℚ)⁻¹ • c.D.e j ∈ c.D.Λ → (ex (K (archimedeanEmbeddingVector y))).1 = (o.u.P j).1
  Q : ∀ s y, twistedAdelicEmbedding c x y - i.x s ∈ c.D.Λ → (ex (K (archimedeanEmbeddingVector y))).1 = (o.Q s).1
  weil : ∀ (m : ℕ) y y', 0 < m → m • twistedAdelicEmbedding c x y ∈ c.D.Λ → m • twistedAdelicEmbedding c x y' ∈ c.D.Λ →
    UnitaryShimuraModels.Lvc.W o.X o.u.pol m (ex (K (archimedeanEmbeddingVector y))) (ex (K (archimedeanEmbeddingVector y')))
      (Complex.exp (2 * π * I * ((m * (q * trS c y y') : ℚ) : ℂ)))
def PresOf : Prop := ∃ s : ℚ, s ≠ 0 ∧ ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (c : UnitaryPELSetting F)
  (i : IwahoriModel.SG.Lev c.D) (p : IwahoriModel.SG.InfiniteLevelPoint c.D c.sC) (o : IwahoriModel.SG.NaiveModuliObject i ℂ) (Z : UnitaryCusps.InfiniteFrame F) (x : GUa F) (d : o.X.Lie)
  (ex : d.V →+ o.X.P ℂ), UnitaryCusps.IsNeg Z → IsUniformisedBy c p Z x → IwahoriModel.SG.IsImageAtLevel i p o → UnitaryShimuraModels.PeriodMap₃.IsExp o.X d ex →
  ∃ K q, 0 < q * s ∧ Pres c o d ex x K q ∧ ∀ u, K (fun w => FrameComplexStructure₂ Z w *ᵥ u w) = -(I • K u)
def PresCmp : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (c : UnitaryPELSetting F) (i : IwahoriModel.SG.Lev c.D)
  (o : IwahoriModel.SG.NaiveModuliObject i ℂ) (d : o.X.Lie) (ex : d.V →+ o.X.P ℂ) (x x' : GUa F) K K' (q q' : ℚ),
  Pres c o d ex x K q → Pres c o d ex x' K' q' → 0 < q * q' →
  ∃ γ ∈ GUq F, ∃ δ ∈ i.K, x.1 = rationalToAdelicGL₂ γ * x'.1 * (c.eG δ).1 ∧
    ∀ u, K (fun w => γ.val.map w.embedding *ᵥ u w) = K' u
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory AlgebraicGeometry NumberField Matrix Complex Filter Topology
open scoped Real
noncomputable section
namespace IwahoriModel
namespace «un-hol»
open _root_.UnitaryShimuraModels (AbS Sp spm Chart UniformisationInFamilies)
open _root_.UnitaryShimuraModels.AbS
open _root_.UnitaryShimuraModels.PeriodMap₃ (CF val mkExp psh psh_val fib_ext P_over LL LL_bijective_of_linearIndependent linearCombination_mem_span_iff)
variable {F : Type} [Field F] [NumberField F] [IsCMField F] {c : UnitaryPELSetting F} {i : IwahoriModel.SG.Lev c.D}
theorem embVNsmul (n : ℕ) (y : UnitaryLift.EvenUnitaryIndex Rank.r → F) : archimedeanEmbeddingVector (n • y) = n • archimedeanEmbeddingVector y := by ext w j; simp [archimedeanEmbeddingVector]
theorem embXNsmul (x : GUa F) (n : ℕ) (y : UnitaryLift.EvenUnitaryIndex Rank.r → F) : twistedAdelicEmbedding c x (n • y) = n • twistedAdelicEmbedding c x y := by
  simp only [twistedAdelicEmbedding]
  rw [← map_nsmul, ← Matrix.mulVec_smul]; congr 2; ext j; simp [rationalToAdelicVector]
structure Fib {T : Type} [CommRing T] (o : IwahoriModel.SG.NaiveModuliObject i T) (σ : T →+* ℂ) (lam : Fin (2 * c.D.g) → Fin c.D.g → ℂ)
    (exz : (Fin c.D.g → ℂ) → (Sp ℂ ⟶ o.X.A)) : Type 1 where
  o' : IwahoriModel.SG.NaiveModuliObject i ℂ
  g : o'.X.A ⟶ o.X.A
  bc : o.IsNaiveObjectBaseChange σ o' g
  d' : o'.X.Lie
  ℓ : d'.V ≃ₗ[ℂ] (Fin c.D.g → ℂ)
  ex : d'.V →+ o'.X.P ℂ
  exp : UnitaryShimuraModels.PeriodMap₃.IsExp o'.X d' ex
  ker : ∀ v, ex v = 0 ↔ ℓ v ∈ Submodule.span ℤ (Set.range lam)
  ind : LinearIndependent ℝ lam
  val : ∀ v, (ex v).1 ≫ g = exz (ℓ v)
theorem exists_periodFamily_fibres (per : UniformisationInFamilies) (hob : IwahoriModel.SG.ObjectBaseChange₂) {T : Type} [CommRing T] [Algebra ℂ T] [Algebra.FiniteType ℂ T] (n : ℕ)
    [Algebra.IsStandardSmoothOfRelativeDimension n ℂ T] (o : IwahoriModel.SG.NaiveModuliObject i T) (d : o.X.Lie)
    (b : Module.Basis (Fin c.D.g) T d.V) (σ₀ : T →ₐ[ℂ] ℂ) :
    ∃ (ch : Chart T n σ₀) (exz : (Fin n → ℂ) → (Fin c.D.g → ℂ) → (Sp ℂ ⟶ o.X.A))
      (lam : Fin (2 * c.D.g) → (Fin n → ℂ) → Fin c.D.g → ℂ),
      (∀ r, DifferentiableOn ℂ (lam r) (Metric.ball 0 ch.r)) ∧
      (∀ w : Metric.ball (0 : Fin n → ℂ) ch.r → Fin c.D.g → ℂ, Continuous w → CF fun z => exz z.1 (w z)) ∧
      ∀ z ∈ Metric.ball 0 ch.r, Nonempty (Fib o (ch.σ z).toRingHom (fun r => lam r z) (exz z)) := by
  obtain ⟨ch, exz, lam, h1, h2, h3⟩ := per T n _ o.X d b σ₀
  refine ⟨ch, exz, lam, h1, fun w hw z₀ U h0 => ?_, fun z hz => ?_⟩
  · have hc : Continuous fun z : Metric.ball (0 : Fin n → ℂ) ch.r => (z.1, w z) := continuous_subtype_val.prodMk hw
    have ho := (h2 U 0).1
    have he : ∀ᶠ z in 𝓝 z₀, ⊤ ≤ exz z.1 (w z) ⁻¹ᵁ U :=
      (hc.continuousAt.eventually_mem (ho.mem_nhds ⟨z₀.2, h0⟩)).mono fun z h => h.2
    refine ⟨he, fun φ => ?_⟩
    obtain ⟨G, hG, hv⟩ := (h2 U φ).2
    have := ContinuousAt.comp (f := fun z : Metric.ball (0 : Fin n → ℂ) ch.r => (z.1, w z))
      (hG.continuousOn.continuousAt (ho.mem_nhds ⟨z₀.2, h0⟩)) hc.continuousAt
    refine this.congr (he.mono fun z h => ?_)
    show G (z.1, w z) = val _ U φ
    rw [val, dif_pos h, hv z.1 _ h z.2]
  · obtain ⟨o', g, bc⟩ := (hob c.k c.D T ℂ (ch.σ z).toRingHom).1 i o
    obtain ⟨⟨d'⟩, -⟩ := _root_.UnitaryShimuraModels.lieEx_holds ℂ _ o'.X
    obtain ⟨b', tan⟩ := _root_.UnitaryShimuraModels.Om.tan_ex bc.1 d d' b
    obtain ⟨e, ℓ, hU, hL, h4, h5, h6⟩ := h3 z hz o'.X g d' b' bc.1 fun j => tan _ _ _ _ j
    obtain ⟨ex, e1, e2, e3⟩ := mkExp hU hL
    exact ⟨⟨o', g, bc, d', ℓ, ex, e1, e3, h5, fun v => by rw [e2, h6]⟩⟩
theorem torsionSection_eq_of_eq_at_point {Z : Type} [TopologicalSpace Z] [PreconnectedSpace Z] {T : Type} [CommRing T] [Algebra ℂ T]
    {g : ℕ} {X : AbS T g} {σ : Z → (T →+* ℂ)} (s s' : ∀ z, X.Pt (spm (σ z))) {m m' : ℕ} (hm : 0 < m) (hm' : 0 < m')
    (h : ∀ z, m • s z = 0) (h' : ∀ z, m' • s' z = 0) (hs : CF fun z => (s z).1) (hs' : CF fun z => (s' z).1)
    (z₀ : Z) (h0 : (s z₀).1 = (s' z₀).1) (z : Z) : (s z).1 = (s' z).1 :=
  congrArg Subtype.val (_root_.UnitaryShimuraModels.PeriodMap₃.torsion_continuity Z T g X σ s s' (m * m') (Nat.mul_pos hm hm')
    (fun z => by rw [mul_comm, mul_smul, h, smul_zero]) (fun z => by rw [mul_smul, h', smul_zero]) hs hs' z₀
    (Subtype.ext h0) z)
theorem presentation_spreads_over_connected_family {T : Type} [CommRing T] [Algebra ℂ T] [IsNoetherianRing T] {Z : Type} [TopologicalSpace Z]
    [PreconnectedSpace Z] {o : IwahoriModel.SG.NaiveModuliObject i T} {σ : Z → (T →ₐ[ℂ] ℂ)} (hσ : ∀ t, Continuous fun z => σ z t)
    {lam : Z → Fin (2 * c.D.g) → Fin c.D.g → ℂ} (hl : ∀ r, Continuous fun z => lam z r)
    {exz : Z → (Fin c.D.g → ℂ) → (Sp ℂ ⟶ o.X.A)} (hx : ∀ w : Z → Fin c.D.g → ℂ, Continuous w → CF fun z => exz z (w z))
    (Fb : ∀ z, Fib o (σ z).toRingHom (lam z) (exz z)) (z₀ : Z) {x : GUa F} {K₀ q}
    (h : Pres c (Fb z₀).o' (Fb z₀).d' (Fb z₀).ex x K₀ q) :
    ∃ cr : (InfinitePlace F → UnitaryLift.EvenUnitaryIndex Rank.r → ℂ) →ₗ[ℝ] (Fin (2 * c.D.g) → ℝ), ∀ z, ∃ K,
      Pres c (Fb z).o' (Fb z).d' (Fb z).ex x K q ∧ ∀ u, (Fb z).ℓ (K u) = LL (lam z) (cr u) := by
  let L₀ := LinearEquiv.ofBijective _ (LL_bijective_of_linearIndependent (Fb z₀).ind)
  let cr := L₀.symm.toLinearMap ∘ₗ ((Fb z₀).ℓ.restrictScalars ℝ).toLinearMap ∘ₗ K₀
  let K : ∀ z, (InfinitePlace F → UnitaryLift.EvenUnitaryIndex Rank.r → ℂ) →ₗ[ℝ] (Fb z).d'.V := fun z =>
    ((Fb z).ℓ.restrictScalars ℝ).symm.toLinearMap ∘ₗ (LL (lam z)) ∘ₗ cr
  have hJ : ∀ z u, (Fb z).ℓ (K z u) = LL (lam z) (cr u) := fun z u => (Fb z).ℓ.apply_symm_apply _
  have h0 : ∀ u, K z₀ u = K₀ u := fun u => (Fb z₀).ℓ.injective ((hJ z₀ u).trans (L₀.apply_symm_apply _))
  have hk : ∀ z y, (Fb z).ex (K z (archimedeanEmbeddingVector y)) = 0 ↔ twistedAdelicEmbedding c x y ∈ c.D.Λ := fun z y => by
    rw [← h.ker, ← h0, (Fb z).ker, (Fb z₀).ker, hJ, hJ, linearCombination_mem_span_iff (Fb z).ind, linearCombination_mem_span_iff (Fb z₀).ind]
  have ht : ∀ z {n : ℕ} {y}, n • twistedAdelicEmbedding c x y ∈ c.D.Λ → n • (Fb z).ex (K z (archimedeanEmbeddingVector y)) = 0 := fun z n y hn => by
    rw [← map_nsmul, ← map_nsmul, ← embVNsmul, hk, embXNsmul]; exact hn
  have hc : ∀ y, CF fun z => ((Fb z).ex (K z (archimedeanEmbeddingVector y))).1 ≫ (Fb z).g := fun y => by
    simp only [Fib.val, hJ]
    refine hx _ ?_
    simp only [Fintype.linearCombination_apply]
    exact continuous_finsetSum _ fun r _ => (hl r).const_smul (cr (archimedeanEmbeddingVector y) r)
  have hc' : ∀ y, CF fun z => (psh (Fb z).bc.1 ((Fb z).ex (K z (archimedeanEmbeddingVector y)))).1 := fun y => by
    simp only [psh_val]; exact hc y
  have hsec : ∀ (P : o.X.Pt (𝟙 _)) (n : ℕ) y, 0 < n → n • P = 0 →
      ((Fb z₀).ex (K z₀ (archimedeanEmbeddingVector y))).1 ≫ (Fb z₀).g = spm (σ z₀).toRingHom ≫ P.1 →
      ∀ z, ((Fb z).ex (K z (archimedeanEmbeddingVector y))).1 ≫ (Fb z).g = spm (σ z).toRingHom ≫ P.1 := fun P n y hn hP e z => by
    obtain ⟨m, hm, hm'⟩ := c.D.tors (twistedAdelicEmbedding c x y)
    have := torsionSection_eq_of_eq_at_point (fun z => psh (Fb z).bc.1 ((Fb z).ex (K z (archimedeanEmbeddingVector y))))
      (fun z => Pt.res o.X (spm (σ z).toRingHom) (Category.comp_id _) P) hm hn
      (fun z => by rw [← map_nsmul, ht z hm', map_zero]) (fun z => by rw [← map_nsmul, hP, map_zero]) (hc' y)
      ((_root_.UnitaryShimuraModels.PeriodMap₃.continuousFamilyCalculus_holds Z).1 _ _ P.1 _ ((_root_.UnitaryShimuraModels.PeriodMap₃.continuousFamilyCalculus_holds Z).2 T (fun z => (σ z).toRingHom) hσ)) z₀
      ((psh_val _ _).trans e) z
    exact (psh_val _ _).symm.trans this
  have hcr : Function.Bijective cr := L₀.symm.bijective.comp (((Fb z₀).ℓ.restrictScalars ℝ).bijective.comp h.bij)
  refine ⟨cr, fun z => ⟨K z, ⟨(Fb z).exp, ((Fb z).ℓ.restrictScalars ℝ).symm.bijective.comp
    ((LL_bijective_of_linearIndependent (Fb z).ind).comp hcr), hk z, fun v hv => ?_, fun a y => ?_, fun j y e => ?_, fun s y e => ?_,
    fun m y y' hm e e' => ?_⟩, hJ z⟩⟩
  · obtain ⟨t, ht'⟩ := (LL_bijective_of_linearIndependent (Fb z).ind).2 ((Fb z).ℓ v)
    rw [(Fb z).ker, ← ht', linearCombination_mem_span_iff (Fb z).ind, ← linearCombination_mem_span_iff (Fb z₀).ind] at hv
    obtain ⟨y, hy'⟩ := h.onto ((Fb z₀).ℓ.symm (LL (lam z₀) t)) (by
      rw [(Fb z₀).ker, LinearEquiv.apply_symm_apply]; exact hv)
    refine ⟨y, (Fb z).ℓ.injective ?_⟩
    rw [hJ, ← ht']
    congr 1
    apply (LL_bijective_of_linearIndependent (Fb z₀).ind).1
    rw [← hJ, h0, hy', LinearEquiv.apply_symm_apply]
  · obtain ⟨m, hm, hm'⟩ := c.D.tors (twistedAdelicEmbedding c x y)
    obtain ⟨n, hn, hn'⟩ := c.D.tors (twistedAdelicEmbedding c x fun j => (c.eO a : F) * y j)
    have hv : ∀ z (p : (Fb z).o'.X.P ℂ), (_root_.UnitaryShimuraModels.orderActionOnPoints (Fb z).o'.ι a p).1 ≫ (Fb z).g =
        (p.1 ≫ (Fb z).g) ≫ Hom.m (End.h (o.ι a)) :=
      fun z p => by rw [Hom.app_val, Category.assoc, (Fb z).bc.2.1, Category.assoc]
    have := torsionSection_eq_of_eq_at_point (fun z => psh (Fb z).bc.1 ((Fb z).ex (K z (archimedeanEmbeddingVector fun j => (c.eO a : F) * y j))))
      (fun z => psh (Fb z).bc.1 (_root_.UnitaryShimuraModels.orderActionOnPoints (Fb z).o'.ι a ((Fb z).ex (K z (archimedeanEmbeddingVector y))))) hn hm
      (fun z => by rw [← map_nsmul, ht z hn', map_zero])
      (fun z => by rw [← map_nsmul, ← map_nsmul, ht z hm', map_zero, map_zero]) (hc' _)
      (by simp only [psh_val, hv]; exact (_root_.UnitaryShimuraModels.PeriodMap₃.continuousFamilyCalculus_holds Z).1 _ _ _ _ (hc y)) z₀
      (by rw [h0, h0, h.lin]) z
    rw [psh_val, psh_val] at this
    exact Subtype.ext (fib_ext (Fb z).bc.1 (P_over _) (P_over _) this)
  · have := hsec (o.u.P j) i.n y (by have := i.hn; omega) (o.u.P_torsion j)
      (by rw [h0, h.P j y e]; exact (Fb z₀).bc.2.2.2.1 j) z
    exact fib_ext (Fb z).bc.1 (P_over _) ((Fb z).o'.u.P j).2 (this.trans ((Fb z).bc.2.2.2.1 j).symm)
  · have := hsec (o.Q s) i.m y i.hm (o.Q_tors s) (by rw [h0, h.Q s y e]; exact (Fb z₀).bc.2.2.2.2 s) z
    exact fib_ext (Fb z).bc.1 (P_over _) ((Fb z).o'.Q s).2 (this.trans ((Fb z).bc.2.2.2.2 s).symm)
  · exact _root_.UnitaryShimuraModels.PeriodMap₃.weilPairing_continuity Z T _ o.X o.u.pol σ (fun z => (Fb z).o'.X) (fun z => (Fb z).g)
      (fun z => (Fb z).o'.u.pol) (fun z => (Fb z).ex (K z (archimedeanEmbeddingVector y))) (fun z => (Fb z).ex (K z (archimedeanEmbeddingVector y'))) m hm
      o.u.pol_isInvertible (fun z => (Fb z).bc.1) (fun z => (Fb z).bc.2.2.1) (fun z => ht z e) (fun z => ht z e')
      (hc y) (hc y') z₀ _ (by rw [h0, h0]; exact h.weil m y y' hm e e') z
end «un-hol»
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory AlgebraicGeometry NumberField Matrix Complex
open scoped ComplexOrder TensorProduct
noncomputable section
namespace IwahoriModel
namespace «un-hol»
section
open _root_.UnitaryShimuraModels (Sp spm)
variable {F : Type} [Field F] [NumberField F] [IsCMField F] {c : UnitaryPELSetting F} {i : IwahoriModel.SG.Lev c.D}
theorem isUnit_discriminant₂ (c : UnitaryPELSetting F) : IsUnit (c.sC c.D.dis) := by
  refine isUnit_iff_ne_zero.2 fun h => ?_
  have h1 : c.D.dis = 0 := c.sC_inj (by rw [h, map_zero])
  simp only [IwahoriModel.SG.Dat.dis, mul_eq_zero, Int.cast_eq_zero, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and,
    Finset.mem_erase] at h1
  rcases h1 with h1 | ⟨j, j', ⟨hne, -⟩, h1⟩
  · exact c.D.dZ_ne_zero h1
  · exact hne (c.D.sep (sub_eq_zero.1 h1)).symm
theorem exists_towerPoint_over_complexPoint (lv : IwahoriModel.SG.LevelStructureCalculus) (S : IwahoriModel.SG.Sh i c.sC) {o' : IwahoriModel.SG.NaiveModuliObject i ℂ} {yz : Sp ℂ ⟶ S.X}
    (hc : yz ≫ S.c = S.pt (RingHom.id ℂ) o') : ∃ p : IwahoriModel.SG.InfiniteLevelPoint c.D c.sC, IwahoriModel.SG.IsImageAtLevel i p o' := by
  have h1 : o'.Adm ((RingHom.id ℂ).comp c.sC) := (S.adm (RingHom.id ℂ) o' Function.injective_id).1 ⟨yz, hc⟩
  exact ((lv c.k c.D ℂ c.sC i (isUnit_discriminant₂ c)).1 o').1 (by simpa using h1)
theorem unitMap (γ : GL (UnitaryLift.EvenUnitaryIndex Rank.r) F) (w : InfinitePlace F) : IsUnit (γ.val.map w.embedding).det := by
  have h : IsUnit γ.val.det := (Matrix.isUnit_iff_isUnit_det _).1 γ.isUnit
  have := h.map w.embedding
  rwa [RingHom.map_det] at this
theorem complexStructure_translated_frame {V : Type} [AddCommGroup V] [Module ℂ V] {Z' : UnitaryCusps.InfiniteFrame F} (hZ' : UnitaryCusps.IsNeg Z') {γ : GL (UnitaryLift.EvenUnitaryIndex Rank.r) F}
    (hγ : γ ∈ GUq F) {K K' : (InfinitePlace F → UnitaryLift.EvenUnitaryIndex Rank.r → ℂ) →ₗ[ℝ] V}
    (hK : ∀ u, K (fun w => γ.val.map w.embedding *ᵥ u w) = K' u)
    (hJ : ∀ u, K' (fun w => FrameComplexStructure₂ Z' w *ᵥ u w) = -(I • K' u)) (u : InfinitePlace F → UnitaryLift.EvenUnitaryIndex Rank.r → ℂ) :
    K (fun w => FrameComplexStructure₂ (UnitaryCusps.actF γ.val Z') w *ᵥ u w) = -(I • K u) := by
  obtain ⟨c₀, hc0, hcf⟩ := hγ
  have hG : ∀ w : InfinitePlace F, γ.val.map w.embedding * (γ.val.map w.embedding)⁻¹ = 1 := fun w =>
    Matrix.mul_nonsing_inv _ (unitMap γ w)
  let u' : InfinitePlace F → UnitaryLift.EvenUnitaryIndex Rank.r → ℂ := fun w => (γ.val.map w.embedding)⁻¹ *ᵥ u w
  have e1 : (fun w => FrameComplexStructure₂ (UnitaryCusps.actF γ.val Z') w *ᵥ u w) =
      fun w => γ.val.map w.embedding *ᵥ (FrameComplexStructure₂ Z' w *ᵥ u' w) := by
    funext w
    rw [complexStructure_smul_eq_conj Z' w hc0.ne' hcf (unitMap γ w) (isUnitForm hZ' w), ← mulVec_mulVec, ← mulVec_mulVec]
  have e2 : u = fun w => γ.val.map w.embedding *ᵥ u' w := by
    funext w
    simp only [u']
    rw [mulVec_mulVec, hG, one_mulVec]
  rw [e1, hK, hJ, ← hK]
  conv_rhs => rw [e2]
theorem fibPt (uniformisationExists₄ : ComplexPointsUniformised) (unsurj : UniformisationSurjective) (uniff : UnIff) (ent : IwahoriModel.SG.Entry) (lv : IwahoriModel.SG.LevelStructureCalculus) (pcmp : PresCmp)
    {s : ℚ} (hs : s ≠ 0) (pof : ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (c : UnitaryPELSetting F)
      (i : IwahoriModel.SG.Lev c.D) (p : IwahoriModel.SG.InfiniteLevelPoint c.D c.sC) (o : IwahoriModel.SG.NaiveModuliObject i ℂ) (Z : UnitaryCusps.InfiniteFrame F) (x : GUa F) (d : o.X.Lie)
      (ex : d.V →+ o.X.P ℂ), UnitaryCusps.IsNeg Z → IsUniformisedBy c p Z x → IwahoriModel.SG.IsImageAtLevel i p o → UnitaryShimuraModels.PeriodMap₃.IsExp o.X d ex →
      ∃ K q, 0 < q * s ∧ Pres c o d ex x K q ∧ ∀ u, K (fun w => FrameComplexStructure₂ Z w *ᵥ u w) = -(I • K u))
    (hU : UnitaryLift.Unr F) (S : IwahoriModel.SG.Sh i c.sC) {o' : IwahoriModel.SG.NaiveModuliObject i ℂ} {yz : Sp ℂ ⟶ S.X} (h1 : yz ≫ S.f = 𝟙 _)
    (hc : yz ≫ S.c = S.pt (RingHom.id ℂ) o') {d' : o'.X.Lie} {ex : d'.V →+ o'.X.P ℂ} {x₀ : GUa F} {K q₀}
    (hP : Pres c o' d' ex x₀ K q₀) (hq : 0 < q₀ * s) :
    ∃ Zc : UnitaryCusps.InfiniteFrame F, UnitaryCusps.IsNeg Zc ∧ (∀ u, K (fun w => FrameComplexStructure₂ Zc w *ᵥ u w) = -(I • K u)) ∧
      ∀ h : UnitaryCusps.PlacewiseMatrix F, (∀ w, IsUnit (h w).det) → PtOf c i S (UnitaryCusps.changeFrame₂ Zc h) x₀ yz := by
  obtain ⟨p, hp⟩ := exists_towerPoint_over_complexPoint lv S hc
  obtain ⟨Z', x', hZ', hUn'⟩ := uniformisationExists₄ F c p hU
  obtain ⟨K', q', hq', hP', hJ'⟩ := pof F c i p o' Z' x' d' ex hZ' hUn' hp hP.exp
  have hqq : 0 < q₀ * q' := by
    have h2 := mul_pos hq hq'
    rw [show q₀ * s * (q' * s) = q₀ * q' * (s * s) by ring] at h2
    exact (mul_pos_iff_of_pos_right (mul_self_pos.2 hs)).1 h2
  obtain ⟨γ, hγ, δ, hδ, hx, hK⟩ := pcmp F c i o' d' ex x₀ x' K K' q₀ q' hP hP' hqq
  refine ⟨UnitaryCusps.actF γ.val Z', ?_, complexStructure_translated_frame hZ' hγ hK hJ', fun h hh => ?_⟩
  · have e : UnitaryCusps.changeFrame₂ (UnitaryCusps.actF γ.val Z') (fun _ => 1) = UnitaryCusps.actF γ.val Z' := by
      funext w; simp only [UnitaryCusps.changeFrame₂, Matrix.mul_one]
    rw [← e]
    exact negAct hZ' hγ fun _ => by simp
  · have hneg := negAct hZ' hγ hh
    obtain ⟨p'', hUn''⟩ := unsurj F c _ x₀ hneg
    obtain ⟨u'', hu''⟩ := ent c.k c.D ℂ c.sC i p''
    have rel : IwahoriModel.SG.Rel δ p p'' := (uniff F c p p'' Z' _ x' x₀ δ hZ' hneg hUn' hUn'').2
      ⟨γ, hγ, ⟨h, Finset.prod_ne_zero_iff.2 fun w _ => (hh w).ne_zero, rfl⟩, hx⟩
    have iso := ((lv c.k c.D ℂ c.sC i (isUnit_discriminant₂ c)).2.2 p p'' o' u'' hp hu'').2 ⟨δ, hδ, rel⟩
    exact ⟨h1, p'', u'', hu'', hUn'', hc.trans ((S.pt_iff (RingHom.id ℂ) o' u'').2 iso)⟩
end
section
open _root_.UnitaryShimuraModels (AbS Sp spm Chart UniformisationInFamilies)
open _root_.UnitaryShimuraModels.PeriodMap₃ (CF LL)
variable {F : Type} [Field F] [NumberField F] [IsCMField F] {c : UnitaryPELSetting F} {i : IwahoriModel.SG.Lev c.D}
theorem specMap_comp₂ {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (φ : A →+* B) (ψ : B →+* C) :
    spm (ψ.comp φ) = spm ψ ≫ spm φ := by
  simp only [spm]; rw [← Spec.map_comp]; rfl
theorem spmId {R : Type} [CommRing R] : spm (RingHom.id R) = 𝟙 (Sp R) := by simp [spm]
theorem negChg {Z : UnitaryCusps.InfiniteFrame F} (hZ : UnitaryCusps.IsNeg Z) {h : UnitaryCusps.PlacewiseMatrix F} (hh : ∀ w, IsUnit (h w).det) :
    UnitaryCusps.IsNeg (UnitaryCusps.changeFrame₂ Z h) := by
  have e : UnitaryCusps.actF (1 : GL (UnitaryLift.EvenUnitaryIndex Rank.r) F).val Z = Z := by
    funext w; simp [UnitaryCusps.actF]
  have := negAct hZ (one_mem (GUq F)) hh
  rwa [e] at this
theorem ptFib {S : IwahoriModel.SG.Sh i c.sC} {T : Type} [CommRing T] [Algebra ℂ T] {y : Sp T ⟶ S.X}
    (hy : y ≫ S.f = spm (algebraMap ℂ T)) {o : IwahoriModel.SG.NaiveModuliObject i T} (ho : y ≫ S.c = S.pt (algebraMap ℂ T) o)
    (σ : T →ₐ[ℂ] ℂ) {o' g} (bc : o.IsNaiveObjectBaseChange σ.toRingHom o' g) :
    (spm σ.toRingHom ≫ y) ≫ S.f = 𝟙 _ ∧ (spm σ.toRingHom ≫ y) ≫ S.c = S.pt (RingHom.id ℂ) o' := by
  have e : σ.toRingHom.comp (algebraMap ℂ T) = RingHom.id ℂ := RingHom.ext fun a => σ.commutes a
  refine ⟨?_, ?_⟩
  · rw [Category.assoc, hy, ← specMap_comp₂, e, spmId]
  · have h2 := S.pt_bc (algebraMap ℂ T) σ.toRingHom o o' g bc
    rw [e] at h2
    rw [h2, Category.assoc, ho]
theorem chartEx (per : UniformisationInFamilies) {T : Type} [CommRing T] [Algebra ℂ T] [Algebra.FiniteType ℂ T] (n : ℕ)
    [Algebra.IsStandardSmoothOfRelativeDimension n ℂ T] {g : ℕ} (X : AbS ℂ g) (σ₀ : T →ₐ[ℂ] ℂ) :
    Nonempty (Chart T n σ₀) := by
  obtain ⟨⟨d⟩, hd⟩ := _root_.UnitaryShimuraModels.lieEx_holds ℂ _ X
  obtain ⟨X', gA, hb⟩ := _root_.UnitaryShimuraModels.bcEx_holds ℂ T (algebraMap ℂ T) g X
  obtain ⟨⟨d'⟩, -⟩ := _root_.UnitaryShimuraModels.lieEx_holds T _ X'
  obtain ⟨e, -⟩ := _root_.UnitaryShimuraModels.Om.tan_e hb d d'
  have h1 : Module.finrank ℂ d.V = g := by
    have := hd d ⟨⊥, Ideal.isPrime_bot⟩
    rwa [Module.rankAtStalk_eq_finrank_of_free] at this
  obtain ⟨ch, -⟩ := per T n g X' d' ((Algebra.TensorProduct.basis T (Module.finBasisOfFinrankEq ℂ d.V h1)).map e) σ₀
  exact ⟨ch⟩
theorem core (per : UniformisationInFamilies) (hob : IwahoriModel.SG.ObjectBaseChange₂) (uniformisationExists₄ : ComplexPointsUniformised) (unsurj : UniformisationSurjective) (uniff : UnIff) (ent : IwahoriModel.SG.Entry)
    (lv : IwahoriModel.SG.LevelStructureCalculus) (pof : PresOf) (pcmp : PresCmp) (hU : UnitaryLift.Unr F) (S : IwahoriModel.SG.Sh i c.sC) {T : Type} [CommRing T]
    [Algebra ℂ T] [Algebra.FiniteType ℂ T] (n : ℕ) [Algebra.IsStandardSmoothOfRelativeDimension n ℂ T]
    {y : Sp T ⟶ S.X} (hy : y ≫ S.f = spm (algebraMap ℂ T)) {o : IwahoriModel.SG.NaiveModuliObject i T}
    (ho : y ≫ S.c = S.pt (algebraMap ℂ T) o) (d : o.X.Lie) (b : Module.Basis (Fin c.D.g) T d.V) (σ₀ : T →ₐ[ℂ] ℂ) :
    ∃ (ch : Chart T n σ₀) (x : GUa F) (v : (Fin n → ℂ) → UnitaryCusps.InfiniteFrame F), DifferentiableOn ℂ v (Metric.ball 0 ch.r) ∧
      ∀ z ∈ Metric.ball 0 ch.r, UnitaryCusps.IsNeg (v z) ∧ PtOf c i S (v z) x (spm (ch.σ z).toRingHom ≫ y) := by
  obtain ⟨s, hs, pof'⟩ := pof
  have : IsNoetherianRing T := Algebra.FiniteType.isNoetherianRing ℂ T
  obtain ⟨ch, exz, lam, h1, h2, h3⟩ := exists_periodFamily_fibres per hob n o d b σ₀
  let Zb := Metric.ball (0 : Fin n → ℂ) ch.r
  have : PreconnectedSpace Zb := Subtype.preconnectedSpace (convex_ball _ _).isPreconnected
  let Fb := fun z : Zb => (h3 z.1 z.2).some
  let z₀ : Zb := ⟨0, Metric.mem_ball_self ch.pos⟩
  obtain ⟨-, e2⟩ := ptFib hy ho (ch.σ 0) (Fb z₀).bc
  obtain ⟨p, hp⟩ := exists_towerPoint_over_complexPoint lv S e2
  obtain ⟨Z₀, x₀, hZ₀, hUn₀⟩ := uniformisationExists₄ F c p hU
  obtain ⟨K₀, q₀, hq, hP₀, -⟩ := pof' F c i p _ Z₀ x₀ (Fb z₀).d' (Fb z₀).ex hZ₀ hUn₀ hp (Fb z₀).exp
  obtain ⟨cr, hcr⟩ := presentation_spreads_over_connected_family (σ := fun z : Zb => ch.σ z) (lam := fun z r => lam r z.1) (exz := fun z => exz z.1)
    (fun t => (ch.hol t).continuousOn.domRestrict) (fun r => (h1 r).continuousOn.domRestrict) h2 Fb z₀ hP₀
  let jR : (Fin n → ℂ) → (InfinitePlace F → UnitaryLift.EvenUnitaryIndex Rank.r → ℂ) →ₗ[ℝ] (Fin c.D.g → ℂ) := fun z => (LL fun r => lam r z) ∘ₗ cr
  have hjR : ∀ u, DifferentiableOn ℂ (fun z => jR z u) (Metric.ball 0 ch.r) := fun u => by
    simp only [jR, LinearMap.comp_apply, Fintype.linearCombination_apply]
    exact DifferentiableOn.fun_sum fun r _ => (h1 r).const_smul (cr u r)
  have key : ∀ z, z ∈ Metric.ball 0 ch.r → ∃ Zc : UnitaryCusps.InfiniteFrame F, UnitaryCusps.IsNeg Zc ∧
      (∀ u, jR z (fun w => FrameComplexStructure₂ Zc w *ᵥ u w) = -(I • jR z u)) ∧ Function.Injective (jR z) ∧
      ∀ h : UnitaryCusps.PlacewiseMatrix F, (∀ w, IsUnit (h w).det) → PtOf c i S (UnitaryCusps.changeFrame₂ Zc h) x₀ (spm (ch.σ z).toRingHom ≫ y) := by
    intro z hz
    obtain ⟨K, hP, hJ⟩ := hcr ⟨z, hz⟩
    obtain ⟨f1, f2⟩ := ptFib hy ho (ch.σ z) (Fb ⟨z, hz⟩).bc
    obtain ⟨Zc, n1, n2, n3⟩ := fibPt uniformisationExists₄ unsurj uniff ent lv pcmp hs pof' hU S f1 f2 hP hq
    have hjk : ∀ u, jR z u = (Fb ⟨z, hz⟩).ℓ (K u) := fun u => (hJ u).symm
    refine ⟨Zc, n1, fun u => ?_, fun u u' e => ?_, n3⟩
    · rw [hjk, hjk, n2, map_neg, map_smul]
    · rw [hjk, hjk] at e
      exact hP.bij.1 ((Fb ⟨z, hz⟩).ℓ.injective e)
  choose! Zf hZ1 hZ2 hZ3 hZ4 using key
  obtain ⟨r', hr', hle, hD⟩ := frameHol ch.pos hjR hZ3 hZ1 hZ2
  obtain ⟨ch₁, c1, c2⟩ := _root_.UnitaryShimuraModels.PeriodMap₃.shrink_holds T n σ₀ ch r' hr' hle
  have hh : ∀ z, z ∈ Metric.ball 0 ch.r → ∀ w, IsUnit (((frameBottomBlock (Zf z) w)⁻¹ : Matrix (Fin Rank.r) (Fin Rank.r) ℂ).det) :=
    fun z hz w => (Matrix.isUnit_nonsing_inv_det_iff).2 (botUnit (hZ1 z hz) w)
  refine ⟨ch₁, x₀, _, c1 ▸ hD, fun z hz => ?_⟩
  rw [c1] at hz
  have hz' := Metric.ball_subset_ball hle hz
  rw [c2]
  exact ⟨negChg (hZ1 z hz') (hh z hz'), hZ4 z hz' _ (hh z hz')⟩
end
end «un-hol»
open _root_.UnitaryShimuraModels (AbS Sp spm Chart UniformisationInFamilies)
open «un-hol»
theorem frame_differentiableOn_comp {F : Type} [Field F] [NumberField F] [IsCMField F] {n m : ℕ} {v : (Fin m → ℂ) → UnitaryCusps.InfiniteFrame F}
    {w : (Fin n → ℂ) → Fin m → ℂ} {s : Set (Fin n → ℂ)} {t : Set (Fin m → ℂ)} (h1 : DifferentiableOn ℂ v t)
    (h2 : DifferentiableOn ℂ w s) (h : ∀ z ∈ s, w z ∈ t) : DifferentiableOn ℂ (v ∘ w) s := by
  let _ : NormedAddCommGroup (Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (Fin Rank.r) ℂ) := Matrix.normedAddCommGroup
  let _ : NormedSpace ℂ (Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (Fin Rank.r) ℂ) := Matrix.normedSpace
  exact DifferentiableOn.comp h1 h2 h
theorem unHol (per : UniformisationInFamilies) (hob : IwahoriModel.SG.ObjectBaseChange₂) (uniformisationExists₄ : ComplexPointsUniformised) (unsurj : UniformisationSurjective) (uniff : UnIff) (ent : IwahoriModel.SG.Entry)
    (lv : IwahoriModel.SG.LevelStructureCalculus) (pof : PresOf) (pcmp : PresCmp) : UniformisationHolomorphicLift := by
  intro F _ _ _ c i S T _ _ _ e _ y σ₀ hy hU
  obtain ⟨o, ho⟩ := S.pt_surj (algebraMap ℂ T) (y ≫ S.c) (by rw [Category.assoc]; exact hy)
  obtain ⟨⟨d⟩, hd⟩ := _root_.UnitaryShimuraModels.lieEx_holds T _ o.X
  obtain ⟨f, hf, ⟨b⟩⟩ := _root_.UnitaryShimuraModels.PeriodMap₃.projective_free_after_localisation T d.V _ σ₀.toRingHom (hd d)
  let T' := Localization.Away f
  have i0 := Algebra.IsStandardSmoothOfRelativeDimension.localization_away (S := T') f
  have i1 : Algebra.IsStandardSmoothOfRelativeDimension e ℂ T' := by
    have := Algebra.IsStandardSmoothOfRelativeDimension.trans e 0 ℂ T T'
    rwa [zero_add] at this
  have i2 := Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth e (R := ℂ) (S := T')
  let σ' : T' →ₐ[ℂ] ℂ := IsLocalization.Away.liftAlgHom f (f := σ₀) (Ne.isUnit hf)
  have hσ : ∀ t, σ' (algebraMap T T' t) = σ₀ t := fun t => IsLocalization.Away.lift_eq f (Ne.isUnit hf) t
  obtain ⟨o', g, bc⟩ := (hob c.k c.D T T' (algebraMap T T')).1 i o
  obtain ⟨⟨d'⟩, -⟩ := _root_.UnitaryShimuraModels.lieEx_holds T' _ o'.X
  obtain ⟨e', -⟩ := _root_.UnitaryShimuraModels.Om.tan_e bc.1 d d'
  have hy' : (spm (algebraMap T T') ≫ y) ≫ S.f = spm (algebraMap ℂ T') := by
    rw [Category.assoc, hy, ← specMap_comp₂, ← IsScalarTower.algebraMap_eq]
  have ho' : (spm (algebraMap T T') ≫ y) ≫ S.c = S.pt (algebraMap ℂ T') o' := by
    rw [IsScalarTower.algebraMap_eq ℂ T T', S.pt_bc _ _ o o' g bc, Category.assoc, ho]
  obtain ⟨ch', x, v, h1, h2⟩ := core per hob uniformisationExists₄ unsurj uniff ent lv pof pcmp hU S e hy' ho' d' (b.map e') σ'
  obtain ⟨X₀, -⟩ := _root_.UnitaryShimuraModels.bcEx_holds T ℂ σ₀.toRingHom _ o.X
  obtain ⟨ch₀⟩ := chartEx per e X₀ σ₀
  obtain ⟨ch, w, h3, h4⟩ := _root_.UnitaryShimuraModels.PeriodMap₃.chart_localisation_holds T T' f e σ₀ σ' hσ ch₀ ch'
  refine ⟨ch, x, v ∘ w, frame_differentiableOn_comp h1 h3 fun z hz => (h4 z hz).1, fun z hz => ?_⟩
  have e2 : spm (ch.σ z).toRingHom = spm (ch'.σ (w z)).toRingHom ≫ spm (algebraMap T T') := by
    rw [← specMap_comp₂]; congr 1; exact RingHom.ext fun t => ((h4 z hz).2 t).symm
  have := h2 _ (h4 z hz).1
  rw [← Category.assoc, ← e2] at this
  exact this
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix Complex Module
open scoped ComplexConjugate
noncomputable section
namespace IwahoriModel.UnIff
open _root_.UnitaryCusps
variable {F : Type} [Field F] [NumberField F] [IsCMField F] {g : ℕ} {Z : InfiniteFrame F}
  (ι : HSp F ≃ₗ[ℝ] (Fin g → ℂ)) (hι : ∀ v, ι (frameComplexStructure Z v) = -(I • ι v))
include hι in
theorem iota_smul (l : ℂ) (Y : HSp F) : l • ι Y = ι (l.re • Y - l.im • frameComplexStructure Z Y) := by
  rw [map_sub, map_smul, map_smul, hι, smul_neg, sub_neg_eq_add, RCLike.real_smul_eq_coe_smul (K := ℂ),
    RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul, ← add_smul]
  congr 1
  simp [Complex.ext_iff]
def opT (a : F) : Module.End ℂ (Fin g → ℂ) where
  toFun z := ι (mulH a (ι.symm z))
  map_add' z z' := by simp
  map_smul' l z := by
    obtain ⟨Y, rfl⟩ := ι.surjective z
    rw [iota_smul ι hι, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, map_sub, map_smul, map_smul,
      mulH_frameComplexStructure, RingHom.id_apply, iota_smul ι hι]
theorem transportedArchMul_apply (a : F) (Y : HSp F) : opT ι hι a (ι Y) = ι (mulH a Y) := by
  simp [opT]
theorem archMul_one (Y : HSp F) : mulH (1 : F) Y = Y := by funext w; simp [archMul_apply]
theorem archMul_mul (a b : F) (Y : HSp F) : mulH (a * b) Y = mulH a (mulH b Y) := by
  funext w; simp [archMul_apply, smul_smul]
theorem archMul_add (a b : F) (Y : HSp F) : mulH (a + b) Y = mulH a Y + mulH b Y := by
  funext w; simp [archMul_apply, add_smul]
def orderActionRingHom (c : UnitaryPELSetting F) : c.D.O →+* Module.End ℂ (Fin g → ℂ) :=
  RingHom.mk' { toFun := fun b => opT ι hι ((c.eO b : 𝓞 F) : F)
                map_one' := LinearMap.ext fun z => by
                  obtain ⟨Y, rfl⟩ := ι.surjective z
                  simp [transportedArchMul_apply, archMul_one]
                map_mul' := fun a b => LinearMap.ext fun z => by
                  obtain ⟨Y, rfl⟩ := ι.surjective z
                  simp [transportedArchMul_apply, archMul_mul] }
    fun a b => LinearMap.ext fun z => by
      obtain ⟨Y, rfl⟩ := ι.surjective z
      simp [transportedArchMul_apply, archMul_add]
theorem orderActionRingHom_apply (c : UnitaryPELSetting F) (b : c.D.O) (Y : HSp F) :
    orderActionRingHom ι hι c b (ι Y) = ι (mulH ((c.eO b : 𝓞 F) : F) Y) := transportedArchMul_apply ι hι _ Y
theorem mem_ker_iff (a : F) (l : ℂ) (Y : HSp F) :
    ι Y ∈ LinearMap.ker (opT ι hι a - l • (1 : Module.End ℂ (Fin g → ℂ))) ↔
      ∀ w, w.embedding a • Y w = l.re • Y w - l.im • (planeComplexStructure (Z w) *ᵥ Y w) := by
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, sub_eq_zero, transportedArchMul_apply,
    iota_smul ι hι, ι.injective.eq_iff, funext_iff]
  rfl
end IwahoriModel.UnIff
end
end
