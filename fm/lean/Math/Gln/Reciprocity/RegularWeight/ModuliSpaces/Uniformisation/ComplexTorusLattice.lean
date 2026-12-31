import Gln.Reciprocity.RegularWeight.ModuliSpaces.Uniformisation.PELDatum
import Gln.Functoriality.SmallRank.AbelianVarieties.ComplexUniformization.Surjectivity
import Gln.Reciprocity.RegularWeight.ModuliSpaces.Uniformisation.AnalyticData
import Gln.Functoriality.SmallRank.AbelianVarieties.ComplexUniformization.LatticeBasis
import Gln.Functoriality.SmallRank.Lattices.ClassNumberFiniteness.AdelicLatticeFiniteness
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
set_option backward.isDefEq.respectTransparency.types false
open NumberField Matrix CategoryTheory AlgebraicGeometry Complex
noncomputable section
namespace IwahoriModel.UnIff
open _root_.UnitaryShimuraModels.AbS
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
theorem adelicEmbedding_add (a b : UnitaryLift.EvenUnitaryIndex Rank.r → F) : rationalToAdelicVector (a + b) = rationalToAdelicVector a + rationalToAdelicVector b := by funext i; simp [rationalToAdelicVector]
theorem adelicEmbedding_zero : rationalToAdelicVector (0 : UnitaryLift.EvenUnitaryIndex Rank.r → F) = 0 := by funext i; simp [rationalToAdelicVector]
theorem adelicEmbedding_smul (a : F) (y : UnitaryLift.EvenUnitaryIndex Rank.r → F) : rationalToAdelicVector (a • y) = algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) a • rationalToAdelicVector y := by
  funext i; simp [rationalToAdelicVector]
def thetaX (c : UnitaryPELSetting F) (x : GUa F) : (UnitaryLift.EvenUnitaryIndex Rank.r → F) →+ c.D.V where
  toFun y := c.eV.symm ((x⁻¹ : GUa F).1.val *ᵥ rationalToAdelicVector y)
  map_zero' := by rw [adelicEmbedding_zero, Matrix.mulVec_zero, map_zero]
  map_add' a b := by rw [adelicEmbedding_add, Matrix.mulVec_add, map_add]
def scaledHermitianForm (c : UnitaryPELSetting F) (y y' : UnitaryLift.EvenUnitaryIndex Rank.r → F) : F := c.ξ * (star y ⬝ᵥ (UnitaryLift.EvenFormMatrix Rank.r F *ᵥ y'))
def archEmbeddingAddHom : (UnitaryLift.EvenUnitaryIndex Rank.r → F) →+ (InfinitePlace F → UnitaryLift.EvenUnitaryIndex Rank.r → ℂ) where
  toFun := archimedeanEmbeddingVector
  map_zero' := by funext w i; simp [archimedeanEmbeddingVector]
  map_add' a b := by funext w i; simp [archimedeanEmbeddingVector]
theorem archEmbeddingAddHom_apply (y : UnitaryLift.EvenUnitaryIndex Rank.r → F) : archEmbeddingAddHom y = archimedeanEmbeddingVector y := rfl
structure Torus (c : UnitaryPELSetting F) (Z : UnitaryCusps.InfiniteFrame F) (x : GUa F) where
  jR : (InfinitePlace F → UnitaryLift.EvenUnitaryIndex Rank.r → ℂ) ≃ₗ[ℝ] (Fin c.D.g → ℂ)
  hJ : ∀ v, jR (fun w => FrameComplexStructure₂ Z w *ᵥ v w) = -(I • jR v)
  T : c.D.O →+* Module.End ℂ (Fin c.D.g → ℂ)
  Γ : Submodule ℤ (Fin c.D.g → ℂ)
  E : (Fin c.D.g → ℂ) →ₗ[ℝ] (Fin c.D.g → ℂ) →ₗ[ℝ] ℝ
  q : ℚ
  u : _root_.UnitaryShimuraModels.RatModInt ≃+ _root_.UnitaryShimuraModels.RatModInt
  lat : UnitarySimilitudeShimura.IsLat Γ
  rf : UnitarySimilitudeShimura.RForm Γ E
  mem : ∀ y, jR (archimedeanEmbeddingVector y) ∈ Γ ↔ thetaX c x y ∈ c.D.Λ
  all : ∀ z ∈ Γ, ∃ y, jR (archimedeanEmbeddingVector y) = z
  RiemannFormOnEmbedding : ∀ y y', E (jR (archimedeanEmbeddingVector y)) (jR (archimedeanEmbeddingVector y')) = ((q * Algebra.trace ℚ F (scaledHermitianForm c y y') : ℚ) : ℝ)
  ActionOnEmbedding : ∀ b y, T b (jR (archimedeanEmbeddingVector y)) = jR (archimedeanEmbeddingVector (((c.eO b : 𝓞 F) : F) • y))
  FormAdjoint : ∀ b z w, E (T b z) w = E z (T (star b) w)
  form : ∀ y y', c.D.ψ (thetaX c x y) (thetaX c x y') =
    u (((q * Algebra.trace ℚ F (scaledHermitianForm c y y') : ℚ) : ℚ) : _root_.UnitaryShimuraModels.RatModInt)
  dn : ∀ z : c.D.V, ∃ y, z - thetaX c x y ∈ c.D.Λ
  kt : ∀ j : c.D.I, Module.finrank ℂ (LinearMap.ker (T c.D.α - c.sC (c.D.τ j c.D.α) • (1 : Module.End ℂ _))) = Rank.r
variable {c : UnitaryPELSetting F} {Z : UnitaryCusps.InfiniteFrame F} {x : GUa F} (C : Torus c Z x)
def Torus.torusLatticeMap : (UnitaryLift.EvenUnitaryIndex Rank.r → F) →+ (Fin c.D.g → ℂ) := C.jR.toLinearMap.toAddMonoidHom.comp archEmbeddingAddHom
theorem Torus.torusLatticeMap_apply (y) : C.torusLatticeMap y = C.jR (archimedeanEmbeddingVector y) := rfl
theorem thetaX_lin (b : c.D.O) (y : UnitaryLift.EvenUnitaryIndex Rank.r → F) : thetaX c x (((c.eO b : 𝓞 F) : F) • y) = b • thetaX c x y := by
  apply c.eV.injective
  rw [c.eV_lin]
  simp only [thetaX, AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddEquiv.apply_symm_apply]
  rw [adelicEmbedding_smul, Matrix.mulVec_smul]
theorem T_mem (b : c.D.O) {z} (hz : z ∈ C.Γ) : C.T b z ∈ C.Γ := by
  obtain ⟨y, rfl⟩ := C.all z hz
  rw [C.ActionOnEmbedding, C.mem, thetaX_lin]
  exact c.D.Λ.smul_mem b ((C.mem y).1 hz)
end IwahoriModel.UnIff
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix Complex
open scoped ComplexOrder ComplexConjugate Classical
noncomputable section
namespace IwahoriModel.UnIff
open _root_.UnitaryCusps
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
def IsChosen (φ : F →+* ℂ) : Prop := (InfinitePlace.mk φ).embedding = φ
theorem chosen_conj (φ : F →+* ℂ) : IsChosen (ComplexEmbedding.conjugate φ) ↔ ¬ IsChosen φ := by
  unfold IsChosen
  rw [InfinitePlace.mk_conjugate_eq]
  have hr : ComplexEmbedding.conjugate φ ≠ φ := fun h =>
    IsTotallyComplex.complexEmbedding_not_isReal φ h
  rcases InfinitePlace.embedding_mk_eq φ with h | h <;> rw [h]
  · exact ⟨fun e => absurd e.symm hr, fun e => absurd rfl e⟩
  · exact ⟨fun _ => hr, fun _ => rfl⟩
def chosenEquiv : {φ : F →+* ℂ // IsChosen φ} ≃ InfinitePlace F where
  toFun φ := InfinitePlace.mk φ.1
  invFun w := ⟨w.embedding, by unfold IsChosen; rw [InfinitePlace.mk_embedding]⟩
  left_inv φ := Subtype.ext φ.2
  right_inv w := InfinitePlace.mk_embedding w
theorem trace_places (t : F) : ((Algebra.trace ℚ F t : ℚ) : ℝ) = ∑ w : InfinitePlace F, 2 * (w.embedding t).re := by
  rw [_root_.UnitaryShimuraModels.UsS.trace_pair IsChosen chosen_conj t]
  exact Fintype.sum_equiv chosenEquiv _ _ fun φ => by
    change _ = 2 * ((InfinitePlace.mk φ.1).embedding t).re
    rw [φ.2]
theorem finrank_places : Module.finrank ℚ F = 2 * Fintype.card (InfinitePlace F) := by
  rw [_root_.UnitaryShimuraModels.UsS.card_pair IsChosen chosen_conj, Fintype.card_congr chosenEquiv]
theorem sh_map (w : InfinitePlace F) : (UnitaryLift.EvenFormMatrix Rank.r F).map w.embedding = Sfm ℂ := by
  rw [UnitaryLift.EvenFormMatrix, Sfm, fromBlocks_map]; simp
theorem emb_form (y y' : UnitaryLift.EvenUnitaryIndex Rank.r → F) (w : InfinitePlace F) :
    star (archimedeanEmbeddingVector y w) ⬝ᵥ (Sfm ℂ *ᵥ archimedeanEmbeddingVector y' w) = w.embedding (star y ⬝ᵥ (UnitaryLift.EvenFormMatrix Rank.r F *ᵥ y')) := by
  rw [RingHom.map_dotProduct]
  congr 1
  · funext i; simp [archimedeanEmbeddingVector, emb_star]
  · funext i; rw [Function.comp_apply, RingHom.map_mulVec, sh_map]; rfl
theorem archRiemannForm_archEmbedding (c : UnitaryPELSetting F) (y y' : UnitaryLift.EvenUnitaryIndex Rank.r → F) :
    archRiemannForm c (archimedeanEmbeddingVector y) (archimedeanEmbeddingVector y') = ((Algebra.trace ℚ F (scaledHermitianForm c y y') : ℚ) : ℝ) := by
  rw [archRiemannForm_apply, trace_places]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [placePairing, emb_form, ← map_mul]; rfl
theorem finrank_H : Module.finrank ℝ (HSp F) = 4 * Rank.r * Fintype.card (InfinitePlace F) := by
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Module.finrank_pi_fintype, Finset.sum_const,
    Finset.card_univ, Complex.finrank_real_complex, Fintype.card_congr IwahoriModel.VH.ix4, Fintype.card_fin]
  simp; ring
theorem g_eq (c : UnitaryPELSetting F) : c.D.g = 2 * Rank.r * Fintype.card (InfinitePlace F) := by
  have h1 : Module.finrank ℤ c.D.O = Module.finrank ℤ (𝓞 F) :=
    LinearEquiv.finrank_eq c.eO.toAddEquiv.toIntLinearEquiv
  rw [← c.D.rk, h1, RingOfIntegers.rank, finrank_places]; ring
theorem finrank_H_g (c : UnitaryPELSetting F) : Module.finrank ℝ (HSp F) = 2 * c.D.g := by
  rw [finrank_H, g_eq]; ring
end IwahoriModel.UnIff
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix Complex Module
noncomputable section
namespace IwahoriModel.UnIff
open _root_.UnitaryCusps
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
def mixedSpaceToPlaces : mixedEmbedding.mixedSpace F →ₗ[ℝ] (InfinitePlace F → ℂ) where
  toFun p w := p.2 ⟨w, IsTotallyComplex.isComplex w⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
theorem mixedSpaceToPlaces_surjective : Function.Surjective (mixedSpaceToPlaces (F := F)) := fun f => ⟨(0, fun w => f w.1), rfl⟩
theorem span_range_placeEmbedding_eq_top : Submodule.span ℝ (Set.range fun a : F => fun w : InfinitePlace F => w.embedding a) = ⊤ := by
  have h1 : Submodule.span ℝ (Set.range (mixedEmbedding F)) = ⊤ := by
    refine eq_top_iff.2 ((mixedEmbedding.latticeBasis F).span_eq.symm.le.trans (Submodule.span_mono ?_))
    rintro _ ⟨i, rfl⟩
    exact ⟨_, (mixedEmbedding.latticeBasis_apply F i).symm⟩
  have h2 := congrArg (Submodule.map mixedSpaceToPlaces) h1
  rw [Submodule.map_span, Submodule.map_top, LinearMap.range_eq_top.2 mixedSpaceToPlaces_surjective] at h2
  refine eq_top_iff.2 (h2.symm.le.trans (Submodule.span_mono ?_))
  rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
  exact ⟨a, funext fun w => by simp [mixedSpaceToPlaces]⟩
def insertCoord (i : BlockIndex₅) : (InfinitePlace F → ℂ) →ₗ[ℝ] HSp F where
  toFun g w := Pi.single i (g w)
  map_add' g g' := by funext w j; by_cases h : j = i <;> simp [Pi.single_apply, h]
  map_smul' r g := by funext w j; by_cases h : j = i <;> simp [Pi.single_apply, h]
theorem insertCoord_emb (i : BlockIndex₅) (a : F) : insertCoord i (fun w => w.embedding a) = archimedeanEmbeddingVector (Pi.single i a) := by
  funext w j
  simp only [insertCoord, LinearMap.coe_mk, AddHom.coe_mk, archimedeanEmbeddingVector, Pi.single_apply]
  split_ifs <;> simp
theorem span_range_archEmbedding_eq_top : Submodule.span ℝ (Set.range (archimedeanEmbeddingVector : (UnitaryLift.EvenUnitaryIndex Rank.r → F) → HSp F)) = ⊤ := by
  refine eq_top_iff.2 fun Y _ => ?_
  have hY : Y = ∑ i, insertCoord i (fun w => Y w i) := by
    funext w j; simp [insertCoord, Finset.sum_apply, Pi.single_apply]
  rw [hY]
  refine Submodule.sum_mem _ fun i _ => ?_
  have h := congrArg (Submodule.map (insertCoord (F := F) i)) (span_range_placeEmbedding_eq_top (F := F))
  rw [Submodule.map_span, Submodule.map_top] at h
  have : insertCoord i (fun w => Y w i) ∈ LinearMap.range (insertCoord (F := F) i) := ⟨_, rfl⟩
  rw [← h] at this
  refine Submodule.span_mono ?_ this
  rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
  exact ⟨_, (insertCoord_emb i a).symm⟩
theorem archEmbedding_add (y y' : UnitaryLift.EvenUnitaryIndex Rank.r → F) : archimedeanEmbeddingVector (y + y') = archimedeanEmbeddingVector y + archimedeanEmbeddingVector y' := by funext w i; simp [archimedeanEmbeddingVector]
theorem archEmbedding_rat_smul_real (q : ℚ) (y : UnitaryLift.EvenUnitaryIndex Rank.r → F) : archimedeanEmbeddingVector (q • y) = (q : ℝ) • archimedeanEmbeddingVector y := by
  funext w i; simp [archimedeanEmbeddingVector, Rat.smul_def]
theorem archEmbedding_sum {ι : Type} (s : Finset ι) (f : ι → UnitaryLift.EvenUnitaryIndex Rank.r → F) : archimedeanEmbeddingVector (∑ l ∈ s, f l) = ∑ l ∈ s, archimedeanEmbeddingVector (f l) := by
  funext w i; simp [archimedeanEmbeddingVector, Finset.sum_apply]
theorem finrank_rat_eq_finrank_real_archSpace : finrank ℚ (UnitaryLift.EvenUnitaryIndex Rank.r → F) = finrank ℝ (HSp F) := by
  have h : finrank ℝ (HSp F) = Fintype.card (InfinitePlace F) * (Fintype.card BlockIndex₅ * 2) := by
    change finrank ℝ (InfinitePlace F → BlockIndex₅ → ℂ) = _
    rw [finrank_pi_fintype, Finset.sum_const, Finset.card_univ, finrank_pi_fintype, Finset.sum_const,
      Finset.card_univ, Complex.finrank_real_complex]
    simp
  rw [h, finrank_pi_fintype, Finset.sum_const, Finset.card_univ, finrank_places]
  simp; ring
theorem linearIndependent_archEmbedding_basis {ι : Type} [Fintype ι] (u : Basis ι ℚ (UnitaryLift.EvenUnitaryIndex Rank.r → F)) :
    LinearIndependent ℝ (fun l => archimedeanEmbeddingVector (u l) : ι → HSp F) := by
  refine linearIndependent_of_top_le_span_of_card_eq_finrank ?_ ?_
  · rw [← span_range_archEmbedding_eq_top]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨y, rfl⟩
    rw [← u.sum_repr y, archEmbedding_sum]
    refine Submodule.sum_mem _ fun l _ => ?_
    rw [archEmbedding_rat_smul_real]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  · rw [← finrank_rat_eq_finrank_real_archSpace, finrank_eq_card_basis u]
end IwahoriModel.UnIff
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix Complex Module
open scoped ComplexOrder ComplexConjugate Classical
noncomputable section
namespace IwahoriModel.ModuliPoints.TorusRiemannForm
open _root_.IwahoriModel _root_.IwahoriModel.UnIff _root_.UnitaryCusps
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
def mulC (c : InfinitePlace F → ℂ) : Module.End ℝ (HSp F) where
  toFun Y w := c w • Y w
  map_add' Y Y' := by funext w; simp [smul_add]
  map_smul' r Y := by funext w; exact smul_comm (c w) r (Y w)
theorem mulC_apply (c : InfinitePlace F → ℂ) (Y : HSp F) (w) : mulC c Y w = c w • Y w := rfl
theorem mulC_add (c c' : InfinitePlace F → ℂ) (Y : HSp F) : mulC (c + c') Y = mulC c Y + mulC c' Y := by
  funext w; simp [mulC_apply, add_smul]
theorem mulC_smul (r : ℝ) (c : InfinitePlace F → ℂ) (Y : HSp F) : mulC (r • c) Y = r • mulC c Y := by
  funext w i; simp only [mulC_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul]; ring
theorem comm_all {J : Module.End ℝ (HSp F)} (h : ∀ (a : F) Y, J (mulH a Y) = mulH a (J Y))
    (c : InfinitePlace F → ℂ) (Y : HSp F) : J (mulC c Y) = mulC c (J Y) := by
  have hm : c ∈ Submodule.span ℝ (Set.range fun a : F => fun w : InfinitePlace F => w.embedding a) :=
    span_range_placeEmbedding_eq_top (F := F) ▸ Submodule.mem_top
  induction hm using Submodule.span_induction with
  | mem x hx => obtain ⟨a, rfl⟩ := hx; exact h a Y
  | zero =>
    have e : ∀ Y : HSp F, mulC 0 Y = 0 := fun Y => by funext w; simp [mulC_apply]
    rw [e, e, map_zero]
  | add x y _ _ hx hy => rw [mulC_add, map_add, hx, hy, mulC_add]
  | smul r x _ hx => rw [mulC_smul, map_smul, hx, mulC_smul]
theorem mulC_single (w : InfinitePlace F) (Y : HSp F) : mulC (Pi.single w 1) Y = Pi.single w (Y w) := by
  funext u
  by_cases h : u = w
  · subst h; simp [mulC_apply]
  · simp [mulC_apply, h]
theorem mulC_const (w : InfinitePlace F) (c : ℂ) (v : BlockIndex₅ → ℂ) :
    mulC (fun _ => c) (Pi.single w v : HSp F) = Pi.single w (c • v) := by
  funext u
  by_cases h : u = w
  · subst h; simp [mulC_apply]
  · simp [mulC_apply, h]
def Tm (J : Module.End ℝ (HSp F)) (h : ∀ (a : F) Y, J (mulH a Y) = mulH a (J Y)) (w : InfinitePlace F) :
    (BlockIndex₅ → ℂ) →ₗ[ℂ] (BlockIndex₅ → ℂ) where
  toFun v := J (Pi.single w v) w
  map_add' v v' := by rw [Pi.single_add, map_add]; rfl
  map_smul' c v := by
    rw [← mulC_const, comm_all h]; rfl
theorem placeComponentMap_apply (J : Module.End ℝ (HSp F)) (h) (w : InfinitePlace F) (v) : Tm J h w v = J (Pi.single w v) w := rfl
theorem J_at {J : Module.End ℝ (HSp F)} (h) (Y : HSp F) (w) : J Y w = Tm J h w (Y w) := by
  rw [placeComponentMap_apply, ← mulC_single, comm_all h, mulC_apply]; simp
theorem J_single {J : Module.End ℝ (HSp F)} (h) (w) (v : BlockIndex₅ → ℂ) :
    J (Pi.single w v : HSp F) = Pi.single w (Tm J h w v) := by
  funext u
  by_cases e : u = w
  · subst e; simp [placeComponentMap_apply]
  · rw [J_at h]; simp [e]
theorem placeComponentMap_sq_eq_neg {J : Module.End ℝ (HSp F)} (h) (hJ : ∀ Y, J (J Y) = -Y) (w) (v : BlockIndex₅ → ℂ) :
    Tm J h w (Tm J h w v) = -v := by
  have := congrFun (hJ (Pi.single w v)) w
  rw [J_at h, J_at h] at this
  simpa using this
def TransportedComplexStructure {g : ℕ} (jR : HSp F ≃ₗ[ℝ] (Fin g → ℂ)) : Module.End ℝ (HSp F) where
  toFun Y := jR.symm (I • jR Y)
  map_add' Y Y' := by simp [smul_add]
  map_smul' r Y := by simp [smul_comm I r]
theorem map_transportedComplexStructure {g : ℕ} (jR : HSp F ≃ₗ[ℝ] (Fin g → ℂ)) (Y) : jR (TransportedComplexStructure jR Y) = I • jR Y := by simp [TransportedComplexStructure]
theorem transportedComplexStructure_sq_eq_neg {g : ℕ} (jR : HSp F ≃ₗ[ℝ] (Fin g → ℂ)) (Y) : TransportedComplexStructure jR (TransportedComplexStructure jR Y) = -Y := by
  apply jR.injective
  rw [map_transportedComplexStructure, map_transportedComplexStructure, smul_smul, I_mul_I]; simp
theorem rho_lin {g : ℕ} (jR : HSp F ≃ₗ[ℝ] (Fin g → ℂ)) (ρ : F →+* Module.End ℂ (Fin g → ℂ))
    (hl : ∀ (a : F) y, jR (archimedeanEmbeddingVector (a • y)) = ρ a (jR (archimedeanEmbeddingVector y))) (a : F) (Y : HSp F) : jR (mulH a Y) = ρ a (jR Y) := by
  have hm : Y ∈ Submodule.span ℝ (Set.range (archimedeanEmbeddingVector : (UnitaryLift.EvenUnitaryIndex Rank.r → F) → HSp F)) := span_range_archEmbedding_eq_top (F := F) ▸ Submodule.mem_top
  induction hm using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨y, rfl⟩ := hx
    rw [← hl]; congr 1; funext w i; simp [archMul_apply, archimedeanEmbeddingVector]
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | smul r x _ hx => rw [map_smul, map_smul, hx, map_smul jR, LinearMap.map_smul_of_tower]
theorem transportedComplexStructure_comm_archMul {g : ℕ} (jR : HSp F ≃ₗ[ℝ] (Fin g → ℂ)) (ρ : F →+* Module.End ℂ (Fin g → ℂ))
    (hl : ∀ (a : F) y, jR (archimedeanEmbeddingVector (a • y)) = ρ a (jR (archimedeanEmbeddingVector y))) (a : F) (Y : HSp F) :
    TransportedComplexStructure jR (mulH a Y) = mulH a (TransportedComplexStructure jR Y) := by
  apply jR.injective
  rw [map_transportedComplexStructure, rho_lin jR ρ hl, rho_lin jR ρ hl, map_transportedComplexStructure, map_smul]
end IwahoriModel.ModuliPoints.TorusRiemannForm
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix Complex Module
open scoped ComplexOrder ComplexConjugate Classical
noncomputable section
namespace IwahoriModel.ModuliPoints.TorusRiemannForm
open _root_.IwahoriModel _root_.IwahoriModel.UnIff _root_.UnitaryCusps
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
theorem fin_le {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module ℂ M] [Module ℂ N] [Module ℝ M] [Module ℝ N]
    [IsScalarTower ℝ ℂ M] [IsScalarTower ℝ ℂ N] [Module.Finite ℝ N] (A : Submodule ℂ M) (B : Submodule ℂ N)
    (f : M →ₗ[ℝ] N) (hf : Function.Injective f) (h : ∀ v ∈ A, f v ∈ B) : finrank ℂ A ≤ finrank ℂ B := by
  let f' : A.restrictScalars ℝ →ₗ[ℝ] B.restrictScalars ℝ := (f.domRestrict _).codRestrict _ fun v => h v v.2
  have hi : Function.Injective f' := fun x y e => Subtype.ext (hf (congrArg Subtype.val e))
  have h0 := LinearMap.finrank_le_finrank_of_injective hi
  have e1 : finrank ℝ ℂ * finrank ℂ A = finrank ℝ (A.restrictScalars ℝ) := Module.finrank_mul_finrank ℝ ℂ A
  have e2 : finrank ℝ ℂ * finrank ℂ B = finrank ℝ (B.restrictScalars ℝ) := Module.finrank_mul_finrank ℝ ℂ B
  rw [← e1, ← e2, Complex.finrank_real_complex] at h0
  omega
def ImaginaryEigenspace (T : (BlockIndex₅ → ℂ) →ₗ[ℂ] (BlockIndex₅ → ℂ)) (ε : ℝ) : Submodule ℂ (BlockIndex₅ → ℂ) :=
  LinearMap.ker (T - ((ε : ℂ) * I) • LinearMap.id)
theorem mem_imaginaryEigenspace_iff {T : (BlockIndex₅ → ℂ) →ₗ[ℂ] (BlockIndex₅ → ℂ)} {ε : ℝ} {v} : v ∈ ImaginaryEigenspace T ε ↔ T v = ((ε : ℂ) * I) • v := by
  simp [ImaginaryEigenspace, sub_eq_zero]
theorem sum_ge {T : (BlockIndex₅ → ℂ) →ₗ[ℂ] (BlockIndex₅ → ℂ)} (hT : ∀ v, T (T v) = -v) : 2 * Rank.r ≤ finrank ℂ (ImaginaryEigenspace T 1) + finrank ℂ (ImaginaryEigenspace T (-1)) := by
  have h := LinearMap.finrank_range_add_finrank_ker (T - (((-1 : ℝ) : ℂ) * I) • LinearMap.id)
  have h4 : finrank ℂ (BlockIndex₅ → ℂ) = 2 * Rank.r := by
    rw [Module.finrank_fintype_fun_eq_card]; simp [BlockIndex₅, two_mul]
  have hle : LinearMap.range (T - (((-1 : ℝ) : ℂ) * I) • LinearMap.id) ≤ ImaginaryEigenspace T 1 := by
    rintro _ ⟨v, rfl⟩
    rw [mem_imaginaryEigenspace_iff]
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, map_sub, map_smul, hT]
    ext i; simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; push_cast
    linear_combination (-(v i)) * I_mul_I
  have := Submodule.finrank_mono hle
  rw [h4] at h
  unfold ImaginaryEigenspace at *
  omega
theorem dec {T : (BlockIndex₅ → ℂ) →ₗ[ℂ] (BlockIndex₅ → ℂ)} (hT : ∀ v, T (T v) = -v) (v) : ∃ p ∈ ImaginaryEigenspace T 1, ∃ m ∈ ImaginaryEigenspace T (-1), v = p + m := by
  refine ⟨(1 / 2 : ℂ) • (v - I • T v), mem_imaginaryEigenspace_iff.2 ?_, (1 / 2 : ℂ) • (v + I • T v), mem_imaginaryEigenspace_iff.2 ?_, ?_⟩
  · simp only [map_smul, map_sub, hT]
    ext i; simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; push_cast
    linear_combination ((1 / 2 : ℂ) * T v i) * I_mul_I
  · simp only [map_smul, map_add, hT]
    ext i; simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; push_cast
    linear_combination ((1 / 2 : ℂ) * T v i) * I_mul_I
  · ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
section
variable {g : ℕ} (jR : HSp F ≃ₗ[ℝ] (Fin g → ℂ)) (ρ : F →+* Module.End ℂ (Fin g → ℂ))
  (hl : ∀ (a : F) y, jR (archimedeanEmbeddingVector (a • y)) = ρ a (jR (archimedeanEmbeddingVector y)))
include hl
theorem j_smul (w : InfinitePlace F) {ε : ℝ} (hε : ε * ε = 1) {v : BlockIndex₅ → ℂ}
    (hv : v ∈ ImaginaryEigenspace (Tm (TransportedComplexStructure jR) (transportedComplexStructure_comm_archMul jR ρ hl) w) ε) (c : ℂ) :
    jR (Pi.single w (c • v)) = ((c.re : ℂ) + c.im * ε * I) • jR (Pi.single w v) := by
  have hc : ((ε : ℂ) * ε) = 1 := by exact_mod_cast hε
  have e : (Pi.single w (c • v) : HSp F) = c.re • (Pi.single w v : HSp F) + (c.im * ε) • TransportedComplexStructure jR (Pi.single w v) := by
    rw [J_single (transportedComplexStructure_comm_archMul jR ρ hl), mem_imaginaryEigenspace_iff.1 hv]
    funext u i
    by_cases h : u = w
    · subst h
      simp only [Pi.single_eq_same, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul]
      push_cast
      nth_rw 1 [← re_add_im c]
      linear_combination (-(c.im : ℂ) * I * v i) * hc
    · simp [h]
  rw [e, map_add, map_smul, map_smul, map_transportedComplexStructure]
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul]; push_cast; ring
theorem eig_mem (w : InfinitePlace F) {ε : ℝ} (hε : ε * ε = 1) (φ : F →+* ℂ)
    (hφ : ∀ a, φ a = ((w.embedding a).re : ℂ) + (w.embedding a).im * ε * I) {v : BlockIndex₅ → ℂ}
    (hv : v ∈ ImaginaryEigenspace (Tm (TransportedComplexStructure jR) (transportedComplexStructure_comm_archMul jR ρ hl) w) ε) : jR (Pi.single w v) ∈ ComplexPointsUniformised.Eig ρ φ := by
  refine Submodule.mem_iInf _ |>.2 fun a => ?_
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, sub_eq_zero,
    ← rho_lin jR ρ hl, hφ, ← j_smul jR ρ hl w hε hv]
  congr 1
  funext u
  by_cases h : u = w
  · subst h; simp [archMul_apply]
  · simp [archMul_apply, h]
theorem rank_le (w : InfinitePlace F) {ε : ℝ} (hε : ε * ε = 1) (φ : F →+* ℂ)
    (hφ : ∀ a, φ a = ((w.embedding a).re : ℂ) + (w.embedding a).im * ε * I) :
    finrank ℂ (ImaginaryEigenspace (Tm (TransportedComplexStructure jR) (transportedComplexStructure_comm_archMul jR ρ hl) w) ε) ≤ finrank ℂ (ComplexPointsUniformised.Eig ρ φ) :=
  fin_le _ _ (jR.toLinearMap ∘ₗ LinearMap.single ℝ (fun _ => BlockIndex₅ → ℂ) w)
    (fun _ _ e => Pi.single_injective w (jR.injective e)) fun _ hv => eig_mem jR ρ hl w hε φ hφ hv
theorem rank_two (hk : ∀ φ : F →+* ℂ, finrank ℂ (ComplexPointsUniformised.Eig ρ φ) = Rank.r) (w : InfinitePlace F) :
    finrank ℂ (ImaginaryEigenspace (Tm (TransportedComplexStructure jR) (transportedComplexStructure_comm_archMul jR ρ hl) w) 1) = Rank.r ∧
    finrank ℂ (ImaginaryEigenspace (Tm (TransportedComplexStructure jR) (transportedComplexStructure_comm_archMul jR ρ hl) w) (-1)) = Rank.r := by
  have h1 := rank_le jR ρ hl w (ε := 1) (by norm_num) w.embedding fun a => by
    simp [re_add_im]
  have h2 := rank_le jR ρ hl w (ε := -1) (by norm_num) (ComplexEmbedding.conjugate w.embedding) fun a => by
    apply Complex.ext <;> simp [ComplexEmbedding.conjugate_coe_eq]
  rw [hk] at h1 h2
  have := sum_ge (placeComponentMap_sq_eq_neg (transportedComplexStructure_comm_archMul jR ρ hl) (transportedComplexStructure_sq_eq_neg jR) w)
  omega
end
end IwahoriModel.ModuliPoints.TorusRiemannForm
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix Complex Module
open scoped ComplexOrder ComplexConjugate Classical
noncomputable section
namespace IwahoriModel.ModuliPoints.TorusRiemannForm
open _root_.IwahoriModel _root_.IwahoriModel.UnIff _root_.UnitaryCusps
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
def tB (c : ℂ) (B : Matrix BlockIndex₅ BlockIndex₅ ℂ) (v v' : BlockIndex₅ → ℂ) : ℝ := 2 * (c * (star v ⬝ᵥ (B *ᵥ v'))).re
theorem dp_smul_left (B : Matrix BlockIndex₅ BlockIndex₅ ℂ) (a : ℂ) (v v' : BlockIndex₅ → ℂ) :
    star (a • v) ⬝ᵥ (B *ᵥ v') = conj a * (star v ⬝ᵥ (B *ᵥ v')) := by
  rw [star_smul, smul_dotProduct]; rfl
theorem dp_smul_right (B : Matrix BlockIndex₅ BlockIndex₅ ℂ) (a : ℂ) (v v' : BlockIndex₅ → ℂ) :
    star v ⬝ᵥ (B *ᵥ (a • v')) = a * (star v ⬝ᵥ (B *ᵥ v')) := by
  rw [mulVec_smul, dotProduct_smul]; rfl
def ArchimedeanTraceForm (ξ : F) (β : Matrix BlockIndex₅ BlockIndex₅ F) : HSp F →ₗ[ℝ] HSp F →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x x' => ∑ w, tB (w.embedding ξ) (β.map w.embedding) (x w) (x' w))
    (fun x x' z => by
      simp only [tB, Pi.add_apply, star_add, add_dotProduct, mul_add, Complex.add_re, ← Finset.sum_add_distrib])
    (fun r x z => by
      simp only [tB, Pi.smul_apply, smul_eq_mul, ← Complex.coe_smul, dp_smul_left, Complex.conj_ofReal, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [mul_left_comm _ (r : ℂ), Complex.re_ofReal_mul]; ring)
    (fun x z z' => by
      simp only [tB, Pi.add_apply, mulVec_add, dotProduct_add, mul_add, Complex.add_re, ← Finset.sum_add_distrib])
    (fun r x z => by
      simp only [tB, Pi.smul_apply, smul_eq_mul, ← Complex.coe_smul, dp_smul_right, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [mul_left_comm _ (r : ℂ), Complex.re_ofReal_mul]; ring)
theorem archimedeanTraceForm_apply (ξ : F) (β : Matrix BlockIndex₅ BlockIndex₅ F) (x x' : HSp F) :
    ArchimedeanTraceForm ξ β x x' = ∑ w, tB (w.embedding ξ) (β.map w.embedding) (x w) (x' w) := rfl
theorem archimedeanTraceForm_single (ξ : F) (β : Matrix BlockIndex₅ BlockIndex₅ F) (w) (v v' : BlockIndex₅ → ℂ) :
    ArchimedeanTraceForm ξ β (Pi.single w v) (Pi.single w v') = tB (w.embedding ξ) (β.map w.embedding) v v' := by
  rw [archimedeanTraceForm_apply, Finset.sum_eq_single w (fun u _ h => by simp [tB, h]) (by simp)]
  simp
theorem archimedeanTraceForm_archEmbedding (ξ : F) (β : Matrix BlockIndex₅ BlockIndex₅ F) (y y' : UnitaryLift.EvenUnitaryIndex Rank.r → F) :
    ArchimedeanTraceForm ξ β (archimedeanEmbeddingVector y) (archimedeanEmbeddingVector y') = (ComplexPointsUniformised.trF ξ β y y' : ℝ) := by
  rw [archimedeanTraceForm_apply, ComplexPointsUniformised.trF, trace_places]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [tB, map_mul, RingHom.map_dotProduct]
  congr 4
  · funext i; simp [archimedeanEmbeddingVector, ComplexPointsUniformised.emb_star]
  · funext i; rw [Function.comp_apply, RingHom.map_mulVec]; rfl
theorem E_eq {g : ℕ} (jR : HSp F ≃ₗ[ℝ] (Fin g → ℂ)) (E : (Fin g → ℂ) →ₗ[ℝ] (Fin g → ℂ) →ₗ[ℝ] ℝ) (ξ : F)
    (β : Matrix BlockIndex₅ BlockIndex₅ F) (hE : ∀ y y', E (jR (archimedeanEmbeddingVector y)) (jR (archimedeanEmbeddingVector y')) = (ComplexPointsUniformised.trF ξ β y y' : ℝ)) (x x' : HSp F) :
    E (jR x) (jR x') = ArchimedeanTraceForm ξ β x x' := by
  have h : E.compl₁₂ jR.toLinearMap jR.toLinearMap = ArchimedeanTraceForm ξ β := by
    refine LinearMap.ext_on (span_range_archEmbedding_eq_top (F := F)) ?_
    rintro _ ⟨y, rfl⟩
    refine LinearMap.ext_on (span_range_archEmbedding_eq_top (F := F)) ?_
    rintro _ ⟨y', rfl⟩
    simpa [archimedeanTraceForm_archEmbedding] using hE y y'
  exact congrArg (fun L => L x x') h
theorem placeTraceForm_eq_im {c : ℂ} (hc : c.re = 0) (B) (v v') : tB c B v v' = -2 * c.im * (star v ⬝ᵥ (B *ᵥ v')).im := by
  simp [tB, Complex.mul_re, hc]; ring
theorem herm_swap {B : Matrix BlockIndex₅ BlockIndex₅ ℂ} (hB : Bᴴ = B) (v v' : BlockIndex₅ → ℂ) :
    star (star v ⬝ᵥ (B *ᵥ v')) = star v' ⬝ᵥ (B *ᵥ v) := by
  rw [← star_dotProduct_star, star_mulVec, star_star, hB, ← dotProduct_mulVec]
theorem herm_im {B : Matrix BlockIndex₅ BlockIndex₅ ℂ} (hB : Bᴴ = B) (v : BlockIndex₅ → ℂ) : (star v ⬝ᵥ (B *ᵥ v)).im = 0 :=
  Complex.conj_eq_iff_im.1 (herm_swap hB v v)
theorem xi_re (c : UnitaryPELSetting F) (w : InfinitePlace F) : (w.embedding c.ξ).re = 0 := by
  have h := ComplexPointsUniformised.emb_star w.embedding c.ξ
  rw [c.ξ_star, map_neg] at h
  have := congrArg Complex.re h
  simp at this
  linarith
section
variable {g : ℕ} (jR : HSp F ≃ₗ[ℝ] (Fin g → ℂ)) (E : (Fin g → ℂ) →ₗ[ℝ] (Fin g → ℂ) →ₗ[ℝ] ℝ)
  (ρ : F →+* Module.End ℂ (Fin g → ℂ)) (hl : ∀ (a : F) y, jR (archimedeanEmbeddingVector (a • y)) = ρ a (jR (archimedeanEmbeddingVector y)))
  (c : UnitaryPELSetting F) (β : Matrix BlockIndex₅ BlockIndex₅ F)
  (hE : ∀ y y', E (jR (archimedeanEmbeddingVector y)) (jR (archimedeanEmbeddingVector y')) = (ComplexPointsUniformised.trF c.ξ β y y' : ℝ))
include hE
theorem E_I (w : InfinitePlace F) (v v' : BlockIndex₅ → ℂ) : E (I • jR (Pi.single w v)) (jR (Pi.single w v')) =
    tB (w.embedding c.ξ) (β.map w.embedding) (Tm (TransportedComplexStructure jR) (transportedComplexStructure_comm_archMul jR ρ hl) w v) v' := by
  rw [← map_transportedComplexStructure, J_single (transportedComplexStructure_comm_archMul jR ρ hl), E_eq jR E c.ξ β hE, archimedeanTraceForm_single]
theorem placeTraceForm_complexStructure_invariant (w : InfinitePlace F) (v v' : BlockIndex₅ → ℂ) : E (I • jR (Pi.single w v)) (I • jR (Pi.single w v')) =
    tB (w.embedding c.ξ) (β.map w.embedding) (Tm (TransportedComplexStructure jR) (transportedComplexStructure_comm_archMul jR ρ hl) w v) (Tm (TransportedComplexStructure jR) (transportedComplexStructure_comm_archMul jR ρ hl) w v') := by
  rw [← map_transportedComplexStructure, ← map_transportedComplexStructure, J_single (transportedComplexStructure_comm_archMul jR ρ hl), J_single (transportedComplexStructure_comm_archMul jR ρ hl), E_eq jR E c.ξ β hE, archimedeanTraceForm_single]
theorem sign_of (hP : ∀ z, z ≠ 0 → 0 < E (I • z) z) {w : InfinitePlace F} (hB : (β.map w.embedding)ᴴ = β.map w.embedding) {ε : ℝ}
    {v : BlockIndex₅ → ℂ} (hv : v ∈ ImaginaryEigenspace (Tm (TransportedComplexStructure jR) (transportedComplexStructure_comm_archMul jR ρ hl) w) ε) (h0 : v ≠ 0) :
    0 < ε * (star v ⬝ᵥ (β.map w.embedding *ᵥ v)).re := by
  have hs : jR (Pi.single w v) ≠ 0 := fun e => h0 (by simpa using jR.injective (e.trans jR.map_zero.symm))
  have h := hP _ hs
  rw [E_I jR E ρ hl c β hE, mem_imaginaryEigenspace_iff.1 hv, placeTraceForm_eq_im (xi_re c w), dp_smul_left] at h
  have ht := c.ξ_im w
  have e : (conj ((ε : ℂ) * I) * (star v ⬝ᵥ (β.map w.embedding *ᵥ v))).im = -(ε * (star v ⬝ᵥ (β.map w.embedding *ᵥ v)).re) := by
    simp [Complex.mul_im, herm_im hB]
  rw [e] at h
  nlinarith
theorem orth (hJ : ∀ a b, E (I • a) (I • b) = E a b) (w : InfinitePlace F) {z v : BlockIndex₅ → ℂ}
    (hz : z ∈ ImaginaryEigenspace (Tm (TransportedComplexStructure jR) (transportedComplexStructure_comm_archMul jR ρ hl) w) (-1)) (hv : v ∈ ImaginaryEigenspace (Tm (TransportedComplexStructure jR) (transportedComplexStructure_comm_archMul jR ρ hl) w) 1) :
    star z ⬝ᵥ (β.map w.embedding *ᵥ v) = 0 := by
  have ht := (c.ξ_im w).ne'
  have key : ∀ v' ∈ ImaginaryEigenspace (Tm (TransportedComplexStructure jR) (transportedComplexStructure_comm_archMul jR ρ hl) w) 1, (star z ⬝ᵥ (β.map w.embedding *ᵥ v')).im = 0 := fun v' hv' => by
    have h := hJ (jR (Pi.single w z)) (jR (Pi.single w v'))
    rw [placeTraceForm_complexStructure_invariant jR E ρ hl c β hE, mem_imaginaryEigenspace_iff.1 hz, mem_imaginaryEigenspace_iff.1 hv', E_eq jR E c.ξ β hE, archimedeanTraceForm_single, placeTraceForm_eq_im (xi_re c w),
      placeTraceForm_eq_im (xi_re c w), dp_smul_left, dp_smul_right] at h
    have e : (conj (((-1 : ℝ) : ℂ) * I) * ((((1 : ℝ) : ℂ) * I) * (star z ⬝ᵥ (β.map w.embedding *ᵥ v')))).im =
        -(star z ⬝ᵥ (β.map w.embedding *ᵥ v')).im := by
      simp [Complex.mul_im, Complex.mul_re]
    rw [e] at h
    have : (w.embedding c.ξ).im * (star z ⬝ᵥ (β.map w.embedding *ᵥ v')).im = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left ht
  have h1 := key v hv
  have h2 := key (I • v) ((ImaginaryEigenspace _ 1).smul_mem I hv)
  rw [dp_smul_right] at h2
  apply Complex.ext
  · simpa [Complex.mul_im, h1] using h2
  · simpa using h1
include hl in
theorem det_ne (hP : ∀ z, z ≠ 0 → 0 < E (I • z) z) (w : InfinitePlace F) : β.det ≠ 0 := by
  intro h0
  have hd : (β.map w.embedding).det = 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero]
  obtain ⟨v, hv, hBv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hd
  have hs : jR (Pi.single w v) ≠ 0 := fun e => hv (by simpa using jR.injective (e.trans jR.map_zero.symm))
  have h := hP _ hs
  rw [E_I jR E ρ hl c β hE, tB, hBv] at h
  simp at h
end
end IwahoriModel.ModuliPoints.TorusRiemannForm
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix Complex Module
open scoped ComplexOrder ComplexConjugate Classical
noncomputable section
namespace IwahoriModel.ModuliPoints.TorusRiemannForm
open _root_.IwahoriModel _root_.IwahoriModel.UnIff _root_.UnitaryCusps
theorem frame {B : Matrix BlockIndex₅ BlockIndex₅ ℂ} (hB : Bᴴ = B) {T : (BlockIndex₅ → ℂ) →ₗ[ℂ] (BlockIndex₅ → ℂ)} (hT : ∀ v, T (T v) = -v)
    (hneg : ∀ v ∈ ImaginaryEigenspace T (-1), v ≠ 0 → (star v ⬝ᵥ (B *ᵥ v)).re < 0)
    (hort : ∀ z ∈ ImaginaryEigenspace T (-1), ∀ v ∈ ImaginaryEigenspace T 1, star z ⬝ᵥ (B *ᵥ v) = 0) (hr : finrank ℂ (ImaginaryEigenspace T (-1)) = Rank.r) :
    ∃ Z : Matrix BlockIndex₅ (Fin Rank.r) ℂ, (-(Zᴴ * B * Z)).PosDef ∧ ∀ v, ComplexPointsUniformised.FrameComplexStructure₃ B Z *ᵥ v = -(T v) := by
  let b := Module.finBasisOfFinrankEq ℂ (ImaginaryEigenspace T (-1)) hr
  let Z : Matrix BlockIndex₅ (Fin Rank.r) ℂ := Matrix.of fun i k => (b k : BlockIndex₅ → ℂ) i
  have hZc : ∀ c, Z *ᵥ c = ((b.equivFun.symm c : ImaginaryEigenspace T (-1)) : BlockIndex₅ → ℂ) := fun c => by
    ext i
    simp [Z, mulVec, dotProduct, Basis.equivFun_symm_apply, mul_comm]
  have hmem : ∀ c, Z *ᵥ c ∈ ImaginaryEigenspace T (-1) := fun c => by rw [hZc]; exact Subtype.property _
  have hne : ∀ c, c ≠ 0 → Z *ᵥ c ≠ 0 := fun c hc e => hc <| by
    rw [hZc] at e
    exact b.equivFun.symm.injective (by rw [map_zero]; exact Subtype.ext e)
  have hsur : ∀ v ∈ ImaginaryEigenspace T (-1), ∃ c, Z *ᵥ c = v := fun v hv => ⟨b.equivFun ⟨v, hv⟩, by rw [hZc]; simp⟩
  have hform : ∀ c, star c ⬝ᵥ ((Zᴴ * B * Z) *ᵥ c) = star (Z *ᵥ c) ⬝ᵥ (B *ᵥ (Z *ᵥ c)) := fun c => by
    rw [star_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec (star c) Zᴴ]
  have hpd : (-(Zᴴ * B * Z)).PosDef := by
    refine Matrix.posDef_iff_dotProduct_mulVec.2 ⟨?_, fun c hc => ?_⟩
    · simp [IsHermitian, conjTranspose_mul, hB, Matrix.mul_assoc]
    · rw [neg_mulVec, dotProduct_neg, hform, Complex.lt_def]
      have := hneg _ (hmem c) (hne c hc)
      have h2 := herm_im hB (Z *ᵥ c)
      exact ⟨by simpa only [Complex.zero_re, Complex.neg_re, Left.neg_pos_iff] using this,
        by simp only [Complex.zero_im, Complex.neg_im, h2, neg_zero]⟩
  refine ⟨Z, hpd, ?_⟩
  have hdet : IsUnit (Zᴴ * B * Z).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 (IsUnit.neg_iff _ |>.1 hpd.isUnit)
  have hZZ : Z * (Zᴴ * B * Z)⁻¹ * Zᴴ * B * Z = Z := by
    calc _ = Z * ((Zᴴ * B * Z)⁻¹ * (Zᴴ * B * Z)) := by simp only [Matrix.mul_assoc]
      _ = Z := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]
  have hm : ∀ v ∈ ImaginaryEigenspace T (-1), ComplexPointsUniformised.FrameComplexStructure₃ B Z *ᵥ v = -(T v) := fun v hv => by
    obtain ⟨c, rfl⟩ := hsur v hv
    have e : (Z * (Zᴴ * B * Z)⁻¹ * Zᴴ * B) *ᵥ (Z *ᵥ c) = Z *ᵥ c := by rw [mulVec_mulVec, hZZ]
    rw [mem_imaginaryEigenspace_iff.1 (hmem c), ComplexPointsUniformised.FrameComplexStructure₃, smul_mulVec, sub_mulVec, smul_mulVec, e, one_mulVec]
    ext i; simp only [Pi.smul_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul]; push_cast; ring
  have hp : ∀ v ∈ ImaginaryEigenspace T 1, ComplexPointsUniformised.FrameComplexStructure₃ B Z *ᵥ v = -(T v) := fun v hv => by
    have e0 : Zᴴ *ᵥ (B *ᵥ v) = 0 := by
      funext k
      have := hort _ (b k).2 v hv
      simpa [Z, mulVec, dotProduct, conjTranspose_apply] using this
    have e : (Z * (Zᴴ * B * Z)⁻¹ * Zᴴ * B) *ᵥ v = 0 := by
      rw [← mulVec_mulVec, ← mulVec_mulVec, e0, mulVec_zero]
    rw [mem_imaginaryEigenspace_iff.1 hv, ComplexPointsUniformised.FrameComplexStructure₃, smul_mulVec, sub_mulVec, smul_mulVec, e, one_mulVec]
    ext i; simp only [Pi.smul_apply, Pi.sub_apply, Pi.neg_apply, Pi.zero_apply, smul_eq_mul]; push_cast; ring
  intro v
  obtain ⟨p, hp', m, hm', rfl⟩ := dec hT v
  rw [mulVec_add, hm m hm', hp p hp', map_add]; abel
def conjugateSubspace₃ (A : Submodule ℂ (BlockIndex₅ → ℂ)) : Submodule ℂ (BlockIndex₅ → ℂ) where
  carrier := {v | star v ∈ A}
  add_mem' {a b} ha hb := by simpa [star_add] using A.add_mem ha hb
  zero_mem' := by simp
  smul_mem' c v hv := by
    simpa [star_smul] using A.smul_mem (star c) hv
def starRealLinearMap : (BlockIndex₅ → ℂ) →ₗ[ℝ] (BlockIndex₅ → ℂ) where
  toFun v := star v
  map_add' := star_add
  map_smul' r v := by simp [star_smul]
theorem starRealLinearMap_injective : Function.Injective starRealLinearMap := fun _ _ e => star_injective e
theorem finrank_conjugateSubspace₂ (A : Submodule ℂ (BlockIndex₅ → ℂ)) : finrank ℂ (conjugateSubspace₃ A) = finrank ℂ A :=
  le_antisymm (fin_le _ _ starRealLinearMap starRealLinearMap_injective fun _ h => h)
    (fin_le _ _ starRealLinearMap starRealLinearMap_injective fun v h => by simpa [conjugateSubspace₃, starRealLinearMap] using h)
theorem conj_form (B : Matrix BlockIndex₅ BlockIndex₅ ℂ) (v : BlockIndex₅ → ℂ) :
    (star v ⬝ᵥ (B.map (starRingEnd ℂ) *ᵥ v)).re = (v ⬝ᵥ (B *ᵥ star v)).re := by
  have : star v ⬝ᵥ (B.map (starRingEnd ℂ) *ᵥ v) = conj (v ⬝ᵥ (B *ᵥ star v)) := by
    simp [dotProduct, mulVec, map_mul]
  rw [this, Complex.conj_re]
end IwahoriModel.ModuliPoints.TorusRiemannForm
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix Complex Module
open scoped ComplexOrder ComplexConjugate Classical
noncomputable section
namespace IwahoriModel.ComplexPointsUniformised
open _root_.IwahoriModel.ModuliPoints.TorusRiemannForm _root_.IwahoriModel.UnIff _root_.UnitaryCusps
theorem hermitianSignatureCondition_holds : IwahoriModel.ComplexPointsUniformised.HermitianSignatureCondition := by
  intro F _ _ _ c p u β jR hβ hE hj
  have hl : ∀ (a : F) y, jR (archimedeanEmbeddingVector (a • y)) = u.ρ a (jR (archimedeanEmbeddingVector y)) := fun a y => by rw [hj, hj, u.j_smul₂]
  have hE' : ∀ y y', u.E (jR (archimedeanEmbeddingVector y)) (jR (archimedeanEmbeddingVector y')) = (trF c.ξ β y y' : ℝ) := fun y y' => by rw [hj, hj, hE]
  have hP := u.rf.2
  have hB : ∀ w : InfinitePlace F, (β.map w.embedding)ᴴ = β.map w.embedding := fun w => by
    rw [← conjTranspose_map (A := β) w.embedding fun a => emb_star w.embedding a, hβ]
  have hr := rank_two jR u.ρ hl u.kott
  have hpos : ∀ w, ∀ v ∈ ImaginaryEigenspace (Tm (TransportedComplexStructure jR) (transportedComplexStructure_comm_archMul jR u.ρ hl) w) 1, v ≠ 0 → 0 < (star v ⬝ᵥ (β.map w.embedding *ᵥ v)).re :=
    fun w v hv h0 => by simpa using sign_of jR u.E u.ρ hl c β hE' hP (hB w) hv h0
  have hneg : ∀ w, ∀ v ∈ ImaginaryEigenspace (Tm (TransportedComplexStructure jR) (transportedComplexStructure_comm_archMul jR u.ρ hl) w) (-1), v ≠ 0 → (star v ⬝ᵥ (β.map w.embedding *ᵥ v)).re < 0 :=
    fun w v hv h0 => by simpa using sign_of jR u.E u.ρ hl c β hE' hP (hB w) hv h0
  refine ⟨det_ne jR u.E u.ρ hl c β hE' hP (Classical.arbitrary _), fun φ => ?_, ?_⟩
  · rcases InfinitePlace.embedding_mk_eq φ with e | e
    · rw [← e]
      exact ⟨_, _, (hr _).1, (hr _).2, hpos _, hneg _⟩
    · obtain ⟨w, hw⟩ : ∃ w : InfinitePlace F, w.embedding = ComplexEmbedding.conjugate φ := ⟨_, e⟩
      have hφ : β.map φ = (β.map w.embedding).map (starRingEnd ℂ) := by
        ext i j; simp [hw, ComplexEmbedding.conjugate_coe_eq]
      have hc : ∀ v, (star v ⬝ᵥ (β.map φ *ᵥ v)).re = (star (star v) ⬝ᵥ (β.map w.embedding *ᵥ star v)).re := fun v => by
        rw [hφ, conj_form, star_star]
      refine ⟨conjugateSubspace₃ _, conjugateSubspace₃ _, (finrank_conjugateSubspace₂ _).trans (hr w).1, (finrank_conjugateSubspace₂ _).trans (hr w).2, fun v hv h0 => ?_,
        fun v hv h0 => ?_⟩
      · rw [hc]; exact hpos w _ hv (by simpa using h0)
      · rw [hc]; exact hneg w _ hv (by simpa using h0)
  · have hT := fun w => placeComponentMap_sq_eq_neg (transportedComplexStructure_comm_archMul jR u.ρ hl) (transportedComplexStructure_sq_eq_neg jR) w
    choose Z hZ hJ using fun w => frame (hB w) (hT w) (hneg w)
      (fun z hz v hv => orth jR u.E u.ρ hl c β hE' u.rf.1.J w hz hv) (hr w).2
    refine ⟨Z, hZ, fun v => ?_⟩
    have e : (fun w => FrameComplexStructure₃ (β.map w.embedding) (Z w) *ᵥ v w) = -(TransportedComplexStructure jR v) := by
      funext w
      rw [hJ, Pi.neg_apply, J_at (transportedComplexStructure_comm_archMul jR u.ρ hl)]
    rw [e, map_neg, map_transportedComplexStructure]
end IwahoriModel.ComplexPointsUniformised
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
noncomputable section
namespace IwahoriModel
theorem complexPointsUniformised_of_landherr (land : LandherrSplitUnitary) (un0 : _root_.UnitaryShimuraModels.DifferentialInducesHom) (un : UnitarySimilitudeShimura.AbelianUniformisation) (ent : IwahoriModel.SG.Entry) : IwahoriModel.ComplexPointsUniformised :=
  ComplexPointsUniformised.complexPointsUniformised_of_analyticData land (ComplexPointsUniformised.analyticDataExists_of_uniformisation un0 un ent) ComplexPointsUniformised.riemannFormIsTraceForm_holds ComplexPointsUniformised.formSimilitudeCondition_holds ComplexPointsUniformised.realExtensionExists_holds ComplexPointsUniformised.hermitianSignatureCondition_holds
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix Topology
noncomputable section
namespace IwahoriModel.UnIff
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
def adelicPullbackLattice (c : UnitaryPELSetting F) (x : GUa F) : Submodule ℤ (UnitaryLift.EvenUnitaryIndex Rank.r → F) :=
  (c.D.Λ.toAddSubgroup.comap (thetaX c x)).toIntSubmodule
theorem mem_adelicPullbackLattice {c : UnitaryPELSetting F} {x : GUa F} {y} : y ∈ adelicPullbackLattice c x ↔ thetaX c x y ∈ c.D.Λ := Iff.rfl
theorem torsion_exists_nsmul_mem_adelicPullbackLattice (c : UnitaryPELSetting F) (x : GUa F) (y : UnitaryLift.EvenUnitaryIndex Rank.r → F) : ∃ n : ℕ, 0 < n ∧ n • y ∈ adelicPullbackLattice c x := by
  obtain ⟨n, hn, h⟩ := c.D.tors (thetaX c x y)
  exact ⟨n, hn, by rw [mem_adelicPullbackLattice, map_nsmul]; exact h⟩
theorem adelicEmbedding_eq_mulVec (c : UnitaryPELSetting F) (x : GUa F) (y : UnitaryLift.EvenUnitaryIndex Rank.r → F) :
    rationalToAdelicVector y = (x : GUa F).1.val *ᵥ c.eV (thetaX c x y) := by
  simp only [thetaX, AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddEquiv.apply_symm_apply, mulVec_mulVec]
  rw [show (x⁻¹ : GUa F).1 = (x : GUa F).1⁻¹ from rfl, Units.mul_inv, one_mulVec]
theorem denseRange_adelicEmbedding : DenseRange (rationalToAdelicVector : (UnitaryLift.EvenUnitaryIndex Rank.r → F) → UnitaryLift.EvenUnitaryIndex Rank.r → AutomorphicRepresentationsGL.FiniteAdeles₄ F) :=
  DenseRange.piMap fun _ => AutomorphicRepresentationsGL.strongApproximation_finiteAdeles (K := F)
theorem exists_rational_sub_mem_lattice (c : UnitaryPELSetting F) (x : GUa F) (hop : IsOpen (c.eV '' c.D.Λ)) (z : c.D.V) :
    ∃ y, z - thetaX c x y ∈ c.D.Λ := by
  set M := (x⁻¹ : GUa F).1.val
  have hc : Continuous fun v : UnitaryLift.EvenUnitaryIndex Rank.r → AutomorphicRepresentationsGL.FiniteAdeles₄ F => c.eV z - M *ᵥ v :=
    continuous_const.sub (Continuous.matrix_mulVec continuous_const continuous_id)
  obtain ⟨y, hy⟩ := denseRange_adelicEmbedding.exists_mem_open (hop.preimage hc) ⟨(x : GUa F).1.val *ᵥ c.eV z, by
    refine ⟨0, c.D.Λ.zero_mem, ?_⟩
    show c.eV 0 = c.eV z - M *ᵥ ((x : GUa F).1.val *ᵥ c.eV z)
    rw [map_zero, mulVec_mulVec, show M = ((x : GUa F).1⁻¹).val from rfl, Units.inv_mul, one_mulVec, sub_self]⟩
  obtain ⟨l, hl, e⟩ := hy
  refine ⟨y, ?_⟩
  have : z - thetaX c x y = l := by
    apply c.eV.injective
    rw [e, map_sub]
    simp [thetaX, M]
  rw [this]; exact hl
def omH (F : Type) [Field F] [NumberField F] : AddSubgroup (UnitaryLift.EvenUnitaryIndex Rank.r → AutomorphicRepresentationsGL.FiniteAdeles₄ F) :=
  AddSubgroup.pi Set.univ fun _ => (DefiniteUnitaryGroup.finiteIntegralAdeles F).toAddSubgroup
theorem isOpen_integralAdelicVectors : IsOpen (omH F : Set (UnitaryLift.EvenUnitaryIndex Rank.r → AutomorphicRepresentationsGL.FiniteAdeles₄ F)) := by
  rw [omH, AddSubgroup.coe_pi]
  exact isOpen_set_pi Set.finite_univ fun _ _ => DefiniteUnitaryGroup.isOpen_finiteIntegralAdeles
theorem exists_nsmul_mem_integralAdelicVectors (v : UnitaryLift.EvenUnitaryIndex Rank.r → AutomorphicRepresentationsGL.FiniteAdeles₄ F) : ∃ M : ℕ, 0 < M ∧ M • v ∈ omH F := by
  choose M h h' using fun i => DefiniteUnitaryGroup.den_ad (v i)
  refine ⟨∏ i, M i, Finset.prod_pos fun i _ => h i, fun i _ => ?_⟩
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Pi.smul_apply, mul_smul]
  exact nsmul_mem (h' i) _
theorem adelicPullbackLattice_fg (c : UnitaryPELSetting F) (x : GUa F) (hcp : IsCompact (c.eV '' c.D.Λ)) : (adelicPullbackLattice c x).FG := by
  obtain ⟨N, hN, hK⟩ := DefiniteUnitaryGroup.den_cpt (omH F) isOpen_integralAdelicVectors exists_nsmul_mem_integralAdelicVectors
    (hcp.image (Continuous.matrix_mulVec (continuous_const (y := (x : GUa F).1.val)) continuous_id))
  have hint : ∀ y ∈ adelicPullbackLattice c x, ∀ i, IsIntegral ℤ ((N : F) * y i) := fun y hy i => by
    have := hK (rationalToAdelicVector y) ⟨_, ⟨_, hy, rfl⟩, (adelicEmbedding_eq_mulVec c x y).symm⟩ i (Set.mem_univ _)
    rw [← DefiniteUnitaryGroup.algebraMap_mem_finiteIntegralAdeles_iff, map_mul, map_natCast, ← nsmul_eq_mul]
    exact this
  let f : adelicPullbackLattice c x →ₗ[ℤ] (UnitaryLift.EvenUnitaryIndex Rank.r → 𝓞 F) := AddMonoidHom.toIntLinearMap
    { toFun := fun y i => ⟨(N : F) * y.1 i, hint y.1 y.2 i⟩
      map_zero' := funext fun i => Subtype.ext (by simp; rfl)
      map_add' := fun a b => funext fun i => Subtype.ext (by simp [mul_add]; rfl) }
  have hN' : (N : F) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hf : Function.Injective f := fun a b hab => Subtype.ext (funext fun i => by
    have := congrArg (fun v : UnitaryLift.EvenUnitaryIndex Rank.r → 𝓞 F => ((v i : 𝓞 F) : F)) hab
    exact mul_left_cancel₀ hN' this)
  exact Module.Finite.iff_fg.1 (Module.Finite.of_injective f hf)
end IwahoriModel.UnIff
end
end
