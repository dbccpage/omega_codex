import Gln.Reciprocity.RegularWeight.ModuliSpaces.AutomorphyFactor.ComponentAction
import Gln.Reciprocity.RegularWeight.ModuliSpaces.Uniformisation.AnalyticData
import Gln.Reciprocity.RegularWeight.Lattices.GeometryOfNumbers.ShortVectorsTheorem
import Gln.Functoriality.SmallRank.AutomorphicForms.HermitianDomainU22.MajorantNorms
import Gln.Reciprocity.RegularWeight.ModuliSpaces.Uniformisation.CoverContext
import Gln.Reciprocity.RegularWeight.Adeles.UnitaryGroup.IntegralAdelesLattice
import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryCusps.StabiliserUnit
import Gln.Functoriality.SmallRank.AutomorphicForms.HermitianDomainU22.BorelElements
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.HodgeBundleFrames
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix Complex
open _root_.IwahoriModel
noncomputable section
namespace IwahoriModel.UnitaryUniformisation.UniformizationStabilizerGroups
open _root_.UnitaryCusps
def tMat (A' : Matrix BlockIndex₅ BlockIndex₅ ℂ) (z : Matrix BlockIndex₅ (Fin Rank.r) ℂ) : Matrix BlockIndex₅ BlockIndex₅ ℂ := fromBlocks (cMat A' z)ᵀ 0 0 1
theorem det_tMat (A' : Matrix BlockIndex₅ BlockIndex₅ ℂ) (z : Matrix BlockIndex₅ (Fin Rank.r) ℂ) (t : ℂ) :
    (t • tMat A' z).det = t ^ (2 * Rank.r) * (cMat A' z).det := by
  rw [det_smul, tMat, det_fromBlocks_zero₂₁, det_transpose, det_one, mul_one]
  simp [BlockIndex₅, two_mul]
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
theorem uni_place {A : GL (UnitaryLift.EvenUnitaryIndex Rank.r) F} (ha : UnitaryCusps.IsUni A) (w : InfinitePlace F) :
    (A.val.map w.embedding)ᵀ * Sfm ℂ * (A.val.map w.embedding).map (starRingEnd ℂ) = Sfm ℂ := by
  have h1 := congrArg (fun M => M.map w.embedding) ha
  simp only [Matrix.map_mul] at h1
  have hS : (Sfm F).map w.embedding = Sfm ℂ := IwahoriModel.ComplexPointsUniformised.splitHermitianMatrix_map _
  have hc : ((A.val.map (cmConjugation F))ᵀ).map w.embedding = ((A.val.map w.embedding).map (starRingEnd ℂ))ᵀ := by
    ext a b; exact UnitaryCusps.FrameStability.conj_place w _
  rw [hS, hc] at h1
  have h2 := congrArg (fun M => M.map (starRingEnd ℂ)) h1
  simp only [Matrix.map_mul, map_star_S] at h2
  have hm : (((A.val.map w.embedding).map (starRingEnd ℂ))ᵀ).map (starRingEnd ℂ) = (A.val.map w.embedding)ᵀ := by
    ext a b; simp
  rwa [hm] at h2
theorem q_act {A' : Matrix BlockIndex₅ BlockIndex₅ ℂ} (hS : A'ᵀ * Sfm ℂ * A'.map (starRingEnd ℂ) = Sfm ℂ)
    (z : Matrix BlockIndex₅ (Fin Rank.r) ℂ) : qMat (A' * z) * A'.map (starRingEnd ℂ) = qMat z := by
  rw [qMat, qMat, transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc A'ᵀ, hS]
theorem left_act {A' : Matrix BlockIndex₅ BlockIndex₅ ℂ} {z : Matrix BlockIndex₅ (Fin Rank.r) ℂ} (hz : IsUnit z.toRows₂.det)
    (hz' : IsUnit (A' * z).toRows₂.det) (t : ℂ) (v : BlockIndex₅ → ℂ) :
    pMat (A' * z) *ᵥ (t • (A' *ᵥ v)) = t • (cMat A' z *ᵥ (pMat z *ᵥ v)) := by
  rw [mulVec_smul, mulVec_mulVec, pMat_act hz hz', mulVec_mulVec]
theorem right_act {A' : Matrix BlockIndex₅ BlockIndex₅ ℂ} (hS : A'ᵀ * Sfm ℂ * A'.map (starRingEnd ℂ) = Sfm ℂ)
    (z : Matrix BlockIndex₅ (Fin Rank.r) ℂ) (t : ℝ) (v : BlockIndex₅ → ℂ) :
    qMat (A' * z) *ᵥ star ((t : ℂ) • (A' *ᵥ v)) = (t : ℂ) • (qMat z *ᵥ star v) := by
  rw [star_smul, star_mv, mulVec_smul, mulVec_mulVec, q_act hS]
  simp
end IwahoriModel.UnitaryUniformisation.UniformizationStabilizerGroups
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix Complex
open _root_.IwahoriModel
noncomputable section
namespace IwahoriModel.UnitaryUniformisation.UniformizationStabilizerGroups
open _root_.UnitaryCusps
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
theorem coFr_act {Z : UnitaryCusps.InfiniteFrame F} {A : GL (UnitaryLift.EvenUnitaryIndex Rank.r) F} (hZ : UnitaryCusps.IsNeg Z) (ha : UnitaryCusps.IsUni A) (t : ℝ)
    (v : InfinitePlace F → UnitaryLift.EvenUnitaryIndex Rank.r → ℂ) (w : InfinitePlace F) (b : UnitaryLift.EvenUnitaryIndex Rank.r) :
    coFr (UnitaryCusps.actF A.val Z) (actV A (t : ℂ) v) (w, b) =
      ∑ a, coFr Z v (w, a) * ((t : ℂ) • tMat (A.val.map w.embedding) (Z w)) a b := by
  have hz := UnitaryCusps.DiscMajorantBound.det_unit _ (hZ w)
  have hz' : IsUnit ((A.val.map w.embedding) * Z w).toRows₂.det := UnitaryCusps.DiscMajorantBound.det_unit _ (UnitaryCusps.SectionsAsForms.neg_act ha hZ w)
  rw [Fintype.sum_sum_type]
  rcases b with s | s
  · rw [coFr_left]
    show (pMat ((A.val.map w.embedding) * Z w) *ᵥ (((t : ℂ)) • ((A.val.map w.embedding) *ᵥ v w))) s = _
    rw [left_act hz hz']
    simp only [coFr_left, tMat, Matrix.smul_apply, fromBlocks_apply₁₁, fromBlocks_apply₂₁, transpose_apply,
      Matrix.zero_apply, smul_zero, mul_zero, Finset.sum_const_zero, add_zero, Pi.smul_apply, smul_eq_mul]
    generalize pMat (Z w) *ᵥ v w = pv
    simp only [mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  · rw [coFr_right]
    show (qMat ((A.val.map w.embedding) * Z w) *ᵥ star (((t : ℂ)) • ((A.val.map w.embedding) *ᵥ v w))) s = _
    rw [right_act (uni_place ha w)]
    simp only [coFr_right, tMat, Matrix.smul_apply, fromBlocks_apply₁₂, fromBlocks_apply₂₂, Matrix.zero_apply,
      smul_zero, mul_zero, Finset.sum_const_zero, zero_add, Pi.smul_apply, smul_eq_mul, Matrix.one_apply]
    generalize qMat (Z w) *ᵥ star (v w) = qv
    simp [mul_comm]
theorem coFrAct : CoFrAct := by
  intro F _ _ _ n ε Z A t v hZ ha
  classical
  set e' : Fin n ≃ UnitaryLift.EvenUnitaryIndex Rank.r × InfinitePlace F := ε.trans (Equiv.prodComm _ _) with he'
  set TT : InfinitePlace F → Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) ℂ :=
    fun w => (t : ℂ) • tMat (A.val.map w.embedding) (Z w) with hTT
  have hM : (Matrix.of fun r r' => coFr (UnitaryCusps.actF A.val Z) (actV A (t : ℂ) (v r)) (ε r')) =
      (Matrix.of fun r r' => coFr Z (v r) (ε r')) * (blockDiagonal TT).submatrix e' e' := by
    ext r r'
    rw [Matrix.mul_apply]
    obtain ⟨w0, b0, hε⟩ : ∃ w0 b0, ε r' = (w0, b0) := ⟨_, _, rfl⟩
    have e1 : e' r' = (b0, w0) := by simp [he', hε]
    simp only [of_apply, submatrix_apply]
    rw [hε, coFr_act hZ ha, e1, show (∑ k, coFr Z (v r) (ε k) * blockDiagonal TT (e' k) (b0, w0)) =
      ∑ p : UnitaryLift.EvenUnitaryIndex Rank.r × InfinitePlace F, coFr Z (v r) (p.2, p.1) * blockDiagonal TT p (b0, w0) from
      Equiv.sum_comp e' (fun p => coFr Z (v r) (p.2, p.1) * blockDiagonal TT p (b0, w0)), Fintype.sum_prod_type]
    simp only [blockDiagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rfl
  have hdetB : ((blockDiagonal TT).submatrix e' e').det =
      ∏ w, (t : ℂ) ^ (2 * Rank.r) * (cMat (A.val.map w.embedding) (Z w)).det := by
    rw [det_submatrix_equiv_self, det_blockDiagonal]
    exact Finset.prod_congr rfl fun w _ => det_tMat _ _ _
  have hn : n = 2 * Rank.r * Fintype.card (InfinitePlace F) := by
    have := Fintype.card_congr ε
    simp only [Fintype.card_fin, Fintype.card_prod, Fintype.card_sum] at this
    rw [this]; ring
  have hpl : ∀ w, ((UnitaryCusps.actF A.val Z w).toRows₂).det * (cMat (A.val.map w.embedding) (Z w)).det =
      (A.val.map w.embedding).det * (Z w).toRows₂.det := fun w =>
    det_cMat (UnitaryCusps.DiscMajorantBound.det_unit _ (UnitaryCusps.SectionsAsForms.neg_act ha hZ w))
  have hprod := Finset.prod_congr (rfl : (Finset.univ : Finset (InfinitePlace F)) = _) (fun w _ => hpl w)
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib] at hprod
  have hpw : (t : ℂ) ^ n = ((t : ℂ) ^ (2 * Rank.r)) ^ Fintype.card (InfinitePlace F) := by rw [← pow_mul, ← hn]
  unfold frameCoframeDeterminant
  rw [hM, det_mul, hdetB, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hpw]
  linear_combination ((Matrix.of fun r r' => coFr Z (v r) (ε r')).det * ((t : ℂ) ^ (2 * Rank.r)) ^ Fintype.card (InfinitePlace F)) * hprod
end IwahoriModel.UnitaryUniformisation.UniformizationStabilizerGroups
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix CategoryTheory AlgebraicGeometry
open EtaleCohomologyTheory (Sp specMapOfRingHom₂)
noncomputable section
namespace IwahoriModel
namespace MarkingTwist
section tw
variable {k : Type} [Field k] [NumberField k] {D : IwahoriModel.SG.Dat k} {Ω : Type} [Field Ω] {s : 𝓞 k →+* Ω}
def twist (p : IwahoriModel.SG.InfiniteLevelPoint D s) (κ : D.G) (h1 : ∀ y, κ • y ∈ D.Λ ↔ y ∈ D.Λ)
    (h2 : ∀ y y', D.ψ (κ • y) (κ • y') = D.ψ y y') : IwahoriModel.SG.InfiniteLevelPoint D s :=
  { p with
    μ :=
      { η := p.μ.η.comp (DistribSMul.toAddMonoidHom D.V κ)
        lin := fun b y => by
          show p.μ.η (κ • b • y) = _
          rw [D.G_lin]; exact p.μ.lin b _
        ker := fun y => by
          show p.μ.η (κ • y) = 0 ↔ _
          rw [p.μ.ker, h1]
        surj := fun x n hn hx => by
          obtain ⟨y, hy⟩ := p.μ.surj x n hn hx
          exact ⟨κ⁻¹ • y, by show p.μ.η (κ • κ⁻¹ • y) = x; rw [smul_inv_smul, hy]⟩
        weil := by
          obtain ⟨ζ, hζ, h⟩ := p.μ.weil
          have hm : ∀ (n : ℕ) y, n • κ • y = κ • n • y := fun n y =>
            (map_nsmul (DistribSMul.toAddMonoidHom D.V κ) n y).symm
          refine ⟨ζ, hζ, fun m y y' h0 hy hy' => ?_⟩
          have := h m (κ • y) (κ • y') h0 (by rw [hm, h1]; exact hy) (by rw [hm, h1]; exact hy')
          rwa [hm, h2] at this } }
theorem isLevelImageBy_twist {p : IwahoriModel.SG.InfiniteLevelPoint D s} {κ : D.G} (h1 : ∀ y, κ • y ∈ D.Λ ↔ y ∈ D.Λ)
    (h2 : ∀ y y', D.ψ (κ • y) (κ • y') = D.ψ y y') {i : IwahoriModel.SG.Lev D} (hK : κ ∈ i.K) {v : IwahoriModel.SG.NaiveModuliObject i Ω}
    {t : _root_.UnitaryShimuraModels.AbS.Hom p.X v.X} (h : IwahoriModel.SG.IsLevelImageBy i p v t) : IwahoriModel.SG.IsLevelImageBy i (twist p κ h1 h2) v t := by
  have e : ∀ y, κ • y - y ∈ D.Λ → p.μ.η (κ • y) = p.μ.η y := fun y hy => by
    have := (p.μ.ker _).2 hy
    rwa [map_sub, sub_eq_zero] at this
  refine ⟨h.1, h.2.1, h.2.2.1, fun j => ?_, fun r => ?_⟩
  · show (p.μ.η (κ • _)).1 ≫ _ = _
    rw [e _ (hK.2.1 j)]; exact h.2.2.2.1 j
  · show (p.μ.η (κ • _)).1 ≫ _ = _
    rw [e _ (hK.2.2 r)]; exact h.2.2.2.2 r
end tw
variable {F : Type} [Field F] [NumberField F] [IsCMField F] {c : UnitaryPELSetting F}
open AdelicSimilitudeCharacter in
theorem psi_of_adelicSimilitude {κ : c.D.G} (hs : adelicSimilitude (c.eG κ) = 1) (y y' : c.D.V) :
    c.D.ψ (κ • y) (κ • y') = c.D.ψ y y' := by
  have hg : (c.eG κ).1.valᴴ * UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ F) * (c.eG κ).1.val = UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ F) := by
    rw [adelicSimilitude_spec, hs]; simp
  rw [c.ψ_eq, c.ψ_eq, c.groupEquiv_smul, c.groupEquiv_smul]
  congr 2
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, hg]
theorem unitary_and_prod_det_eq_one_of_mem_stabiliser {i : IwahoriModel.SG.Lev c.D} {x : GUa F} (hU : UnitaryLift.Unr F) (hn : 4 * Rank.r + 10 ≤ i.n) (hr : i.r = 0)
    {γ : GL (UnitaryLift.EvenUnitaryIndex Rank.r) F} (hγ : γ ∈ arithmeticStabilizer c i x) :
    UnitaryCusps.IsUni γ ∧ ∏ w : InfinitePlace F, (γ.val.map w.embedding).det = 1 := by
  have A := stabiliserIsCongruence_holds F c i x hU hn hr
  have hd : γ.val.det = 1 := UnitaryCusps.StabiliserUnitReal.det_one_of A (UnitaryCusps.stabiliserUnit_integrality _ _ _ A).1 γ hγ
  refine ⟨A.uni γ hγ, Finset.prod_eq_one fun w _ => ?_⟩
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, hd, map_one]
open AdelicSimilitudeCharacter in
theorem adelicSimilitude_of_gam {x : GUa F} {γ : GL (UnitaryLift.EvenUnitaryIndex Rank.r) F} (hq : γ ∈ GUq F) (hu : UnitaryCusps.IsUni γ)
    {k : GUa F} (e : rationalToAdelicGL₂ γ * x.1 = x.1 * k.1) : adelicSimilitude k = 1 := by
  have e1 : adelicSimilitude (iotaMap ⟨γ, hq⟩) = 1 := adelicSimilitude_eq _ _ (by
    have := rat_sim γ 1 (by simpa using (AdelicLatticeRationalPoints.uni_iff γ).1 hu)
    show (rationalToAdelicGL₂ γ).valᴴ * UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ F) * (rationalToAdelicGL₂ γ).val = _
    simpa using this)
  have e2 : iotaMap ⟨γ, hq⟩ * x = x * k := Subtype.ext e
  have e3 := congrArg adelicSimilitude e2
  rw [map_mul, map_mul, mul_comm, e1, mul_one] at e3
  exact mul_left_cancel (a := adelicSimilitude x) (by rw [mul_one]; exact e3.symm)
theorem map_inv_mul (A : GL (UnitaryLift.EvenUnitaryIndex Rank.r) F) (w : InfinitePlace F) :
    (A⁻¹).val.map w.embedding * A.val.map w.embedding = 1 := by
  rw [← Matrix.map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.map_one _ (map_zero _) (map_one _)]
theorem map_mul_inv (A : GL (UnitaryLift.EvenUnitaryIndex Rank.r) F) (w : InfinitePlace F) :
    A.val.map w.embedding * (A⁻¹).val.map w.embedding = 1 := by
  rw [← Matrix.map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.map_one _ (map_zero _) (map_one _)]
def archimedeanActionEquiv (A : GL (UnitaryLift.EvenUnitaryIndex Rank.r) F) : (InfinitePlace F → UnitaryLift.EvenUnitaryIndex Rank.r → ℂ) ≃ₗ[ℝ] (InfinitePlace F → UnitaryLift.EvenUnitaryIndex Rank.r → ℂ) where
  toFun v := fun w => A.val.map w.embedding *ᵥ v w
  invFun v := fun w => (A⁻¹).val.map w.embedding *ᵥ v w
  map_add' u v := by funext w; simp [mulVec_add]
  map_smul' r v := by funext w; simp [mulVec_smul]
  left_inv v := by
    funext w
    show (A⁻¹).val.map w.embedding *ᵥ (A.val.map w.embedding *ᵥ v w) = v w
    rw [mulVec_mulVec, map_inv_mul, one_mulVec]
  right_inv v := by
    funext w
    show A.val.map w.embedding *ᵥ ((A⁻¹).val.map w.embedding *ᵥ v w) = v w
    rw [mulVec_mulVec, map_mul_inv, one_mulVec]
theorem archimedeanActionEquiv_embedding (A : GL (UnitaryLift.EvenUnitaryIndex Rank.r) F) (z : UnitaryLift.EvenUnitaryIndex Rank.r → F) : archimedeanActionEquiv A (archimedeanEmbeddingVector z) = archimedeanEmbeddingVector (A.val *ᵥ z) := by
  funext w b
  exact (RingHom.map_mulVec w.embedding A.val z b).symm
theorem action_one_archimedeanActionEquiv_symm (A : GL (UnitaryLift.EvenUnitaryIndex Rank.r) F) (z : InfinitePlace F → UnitaryLift.EvenUnitaryIndex Rank.r → ℂ) :
    IwahoriModel.UnitaryUniformisation.actV A ((1 : ℝ) : ℂ) ((archimedeanActionEquiv A).symm z) = z := by
  have : ∀ u, IwahoriModel.UnitaryUniformisation.actV A ((1 : ℝ) : ℂ) u = archimedeanActionEquiv A u := fun u => by
    funext w; simp [IwahoriModel.UnitaryUniformisation.actV]; rfl
  rw [this, LinearEquiv.apply_symm_apply]
open scoped ComplexOrder in
theorem unit_M {Z : UnitaryCusps.InfiniteFrame F} (hZ : UnitaryCusps.IsNeg Z) (w : InfinitePlace F) :
    IsUnit ((Z w)ᴴ * UnitaryCusps.Sfm ℂ * Z w).det := by
  have h2 : IsUnit ((Z w)ᴴ * UnitaryCusps.Sfm ℂ * Z w) := by simpa using (hZ w).isUnit.neg
  exact (Matrix.isUnit_iff_isUnit_det _).1 h2
theorem mulVec_frameComplexStructure_equivariant {Z : UnitaryCusps.InfiniteFrame F} (hZ : UnitaryCusps.IsNeg Z) {A : GL (UnitaryLift.EvenUnitaryIndex Rank.r) F} (hu : UnitaryCusps.IsUni A) (w : InfinitePlace F)
    (v : UnitaryLift.EvenUnitaryIndex Rank.r → ℂ) : A.val.map w.embedding *ᵥ (FrameComplexStructure₂ Z w *ᵥ v) =
      FrameComplexStructure₂ (UnitaryCusps.actF A.val Z) w *ᵥ (A.val.map w.embedding *ᵥ v) := by
  have hg : IsUnit (A.val.map w.embedding).det := by
    refine isUnit_iff_ne_zero.2 fun e => ?_
    have := congrArg Matrix.det (map_mul_inv A w)
    rw [det_mul, e, zero_mul, det_one] at this
    exact zero_ne_one this
  rw [«un-hol».complexStructure_smul_eq_conj Z w (c := 1) one_ne_zero (by simpa using (AdelicLatticeRationalPoints.uni_iff A).1 hu) hg (unit_M hZ w),
    mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, nonsing_inv_mul _ hg, Matrix.mul_one]
variable {ε : Fin c.D.g ≃ InfinitePlace F × UnitaryLift.EvenUnitaryIndex Rank.r} {i : IwahoriModel.SG.Lev c.D} {R : Type} [CommRing R]
  {s₀ : 𝓞 c.k →+* R} {S : IwahoriModel.SG.Sh i s₀} {ω : UnitaryShimuraModels.Coc S.X} {o : IwahoriModel.SG.HodgeBundleLieFrames S ω} {a : ω.I} {y : Sp ℂ ⟶ S.X}
  {Z : UnitaryCusps.InfiniteFrame F} {x : GUa F}
theorem phiAt_act {γ : GL (UnitaryLift.EvenUnitaryIndex Rank.r) F} (hγ : γ ∈ arithmeticStabilizer c i x) (hu : UnitaryCusps.IsUni γ)
    (hd : ∏ w : InfinitePlace F, (γ.val.map w.embedding).det = 1) (hZ : UnitaryCusps.IsNeg Z) {φ : ℂ}
    (h : PhiAt c ε o a y Z x φ) : PhiAt c ε o a y (UnitaryCusps.actF γ.val Z) x φ := by
  obtain ⟨hq, k, hk, e⟩ := hγ
  have hs := adelicSimilitude_of_gam hq hu e
  obtain ⟨κ, hκ, rfl⟩ := Subgroup.mem_map.1 hk
  have hs' : AdelicSimilitudeCharacter.adelicSimilitude (c.eG κ) = 1 := hs
  have m : (x⁻¹ : GUa F).1 * rationalToAdelicGL₂ γ = (c.eG κ).1 * (x⁻¹ : GUa F).1 := by
    rw [Subgroup.coe_inv, eq_mul_inv_iff_mul_eq, mul_assoc, e, inv_mul_cancel_left]; rfl
  have hv : ∀ z, κ • c.eV.symm ((x⁻¹ : GUa F).1.val *ᵥ rationalToAdelicVector z) =
      c.eV.symm ((x⁻¹ : GUa F).1.val *ᵥ rationalToAdelicVector (γ.val *ᵥ z)) := fun z => by
    apply c.eV.injective
    rw [c.groupEquiv_smul, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, AdelicLatticeRationalPoints.rationalVector_mulVec, mulVec_mulVec, mulVec_mulVec]
    exact congrArg (· *ᵥ rationalToAdelicVector z) (congrArg Units.val m).symm
  intro χ v e₁ g bs p t Γ e₂ jR d ℓ Dt bs' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have j6 : ∀ z, ((archimedeanActionEquiv γ).trans jR) (fun w => FrameComplexStructure₂ Z w *ᵥ z w) = -(Complex.I • ((archimedeanActionEquiv γ).trans jR) z) := fun z => by
    have := h6 (archimedeanActionEquiv γ z)
    show jR (archimedeanActionEquiv γ _) = -(Complex.I • jR (archimedeanActionEquiv γ z))
    rw [← this]; congr 1; funext w; exact mulVec_frameComplexStructure_equivariant hZ hu w (z w)
  have j7 : ∀ z, ((twist p κ hκ.1 (psi_of_adelicSimilitude hs')).μ.η (c.eV.symm ((x⁻¹ : GUa F).1.val *ᵥ rationalToAdelicVector z))).1 =
      (e₂.symm (((archimedeanActionEquiv γ).trans jR (archimedeanEmbeddingVector z)) : (Fin c.D.g → ℂ) ⧸ Γ.toAddSubgroup)).1 := fun z => by
    show (p.μ.η (κ • _)).1 = _
    have e3 : ((archimedeanActionEquiv γ).trans jR) (archimedeanEmbeddingVector z) = jR (archimedeanEmbeddingVector (γ.val *ᵥ z)) := congrArg jR (archimedeanActionEquiv_embedding γ z)
    rw [e3, ← h7, hv z]
  have E := h χ v e₁ g bs (twist p κ hκ.1 (psi_of_adelicSimilitude hs')) t Γ e₂ ((archimedeanActionEquiv γ).trans jR) d ℓ Dt bs' h1 h2 h3
    (isLevelImageBy_twist hκ.1 (psi_of_adelicSimilitude hs') hκ h4) h5 j6 j7 h8 h9 h10
  have C := IwahoriModel.UnitaryUniformisation.UniformizationStabilizerGroups.coFrAct F c.D.g ε Z γ 1 (fun r => (archimedeanActionEquiv γ).symm (jR.symm (ℓ (bs' r)))) hZ hu
  simp only [action_one_archimedeanActionEquiv_symm, hd] at C
  have C' : IwahoriModel.UnitaryUniformisation.frameCoframeDeterminant ε (UnitaryCusps.actF γ.val Z) (fun r => jR.symm (ℓ (bs' r))) =
      IwahoriModel.UnitaryUniformisation.frameCoframeDeterminant ε Z (fun r => (archimedeanActionEquiv γ).symm (jR.symm (ℓ (bs' r)))) := by simpa using C
  exact E.trans C'.symm
theorem frameAction_inv_frameAction (γ : GL (UnitaryLift.EvenUnitaryIndex Rank.r) F) (Z : UnitaryCusps.InfiniteFrame F) : UnitaryCusps.actF (γ⁻¹).val (UnitaryCusps.actF γ.val Z) = Z := by
  funext w
  show (γ⁻¹).val.map w.embedding * (γ.val.map w.embedding * Z w) = Z w
  rw [← Matrix.mul_assoc, map_inv_mul, Matrix.one_mul]
theorem phiAt_eq (hok : ∀ γ ∈ arithmeticStabilizer c i x, UnitaryCusps.IsUni γ ∧ ∏ w : InfinitePlace F, (γ.val.map w.embedding).det = 1)
    {γ : GL (UnitaryLift.EvenUnitaryIndex Rank.r) F} (hγ : γ ∈ arithmeticStabilizer c i x) (hZ : UnitaryCusps.IsNeg Z) :
    PhiAt c ε o a y (UnitaryCusps.actF γ.val Z) x = PhiAt c ε o a y Z x := by
  funext φ
  have hi := (arithmeticStabilizer c i x).inv_mem hγ
  refine propext ⟨fun h => ?_, phiAt_act hγ (hok γ hγ).1 (hok γ hγ).2 hZ⟩
  have := phiAt_act hi (hok _ hi).1 (hok _ hi).2 (UnitaryCusps.SectionsAsForms.neg_act (hok γ hγ).1 hZ) h
  rwa [frameAction_inv_frameAction] at this
end MarkingTwist
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix CategoryTheory AlgebraicGeometry
open EtaleCohomologyTheory (Sp specMapOfRingHom₂)
open UnitaryShimuraModels (evalAt)
noncomputable section
namespace IwahoriModel
namespace MarkingTwist
theorem nonempty_iso_of_pullback_iso {A B : EtaleCohomologyTheory.SmallScheme₂} (ι : B ⟶ A) [IsIso ι] {M N : A.Modules}
    (e : (Scheme.Modules.pullback ι).obj M ≅ (Scheme.Modules.pullback ι).obj N) : Nonempty (M ≅ N) := by
  have c : ∀ K : A.Modules, Nonempty ((Scheme.Modules.pullback (inv ι)).obj ((Scheme.Modules.pullback ι).obj K) ≅ K) :=
    fun K => ⟨(Scheme.Modules.pullbackComp (inv ι) ι).app K ≪≫
      eqToIso (by rw [IsIso.inv_hom_id]) ≪≫ (Scheme.Modules.pullbackId A).app K⟩
  obtain ⟨c1⟩ := c M
  obtain ⟨c2⟩ := c N
  exact ⟨c1.symm ≪≫ (Scheme.Modules.pullback (inv ι)).mapIso e ≪≫ c2⟩
theorem nonempty_iso_of_locIsoOnBase {A : EtaleCohomologyTheory.SmallScheme₂} (f : A ⟶ Sp ℂ) {M N : A.Modules} (h : Polarisation.LocIsoOnBase f M N) :
    Nonempty (M ≅ N) := by
  obtain ⟨U, hs, ⟨e⟩⟩ := h (IsLocalRing.closedPoint ℂ)
  have hU : U = ⊤ := top_unique fun x _ => by
    have : x = IsLocalRing.closedPoint ℂ := Subsingleton.elim (α := PrimeSpectrum ℂ) _ _
    rw [this]; exact hs
  subst hU
  have : IsIso (f ⁻¹ᵁ ⊤).ι := isIso_of_isOpenImmersion_of_opensRange_eq_top _ (by simp)
  exact nonempty_iso_of_pullback_iso _ e
variable {k : Type} [Field k] [NumberField k] {D : IwahoriModel.SG.Dat k} {i : IwahoriModel.SG.Lev D} {T : Type} [CommRing T]
theorem baseChange_of_baseChange_upToIso_complex {φ : T →+* ℂ} {u : IwahoriModel.SG.NaiveModuliObject i T} {v : IwahoriModel.SG.NaiveModuliObject i ℂ} {g : v.X.A ⟶ u.X.A}
    (h : IwahoriModel.SG.Md.NaiveObjectBaseChange φ u v g) : u.IsNaiveObjectBaseChange φ v g :=
  ⟨h.b.bc, h.ι, nonempty_iso_of_locIsoOnBase _ ((_root_.UnitaryShimuraModels.Cl.locIso_iff _ (_root_.UnitaryShimuraModels.Cl.invertible_pullback _ u.u.pol_isInvertible)
    v.u.pol_isInvertible).2 h.b.li), h.b.P, h.Q⟩
theorem comb {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) (h : A * B = 1)
    (f : Fin n → V) (r : Fin n) : ∑ l, A r l • ∑ q, B l q • f q = f r := by
  simp_rw [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, ← Matrix.mul_apply, h, Matrix.one_apply]
  simp
theorem eval_ne {X : EtaleCohomologyTheory.SmallScheme₂} (x : Sp ℂ ⟶ X) (U : X.Opens) (h : ⊤ ≤ x ⁻¹ᵁ U) (u : Γ(X, U)ˣ) :
    evalAt x U h (u : Γ(X, U)) ≠ 0 :=
  (((u.isUnit.map (x.appLE U ⊤ h).hom).map (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom.hom)).ne_zero
variable {F : Type} [Field F] [NumberField F] [IsCMField F] {c : UnitaryPELSetting F}
  {ε : Fin c.D.g ≃ InfinitePlace F × UnitaryLift.EvenUnitaryIndex Rank.r} {i : IwahoriModel.SG.Lev c.D} {R : Type} [CommRing R]
  {s₀ : 𝓞 c.k →+* R} {S : IwahoriModel.SG.Sh i s₀} {ω : UnitaryShimuraModels.Coc S.X} {o : IwahoriModel.SG.HodgeBundleLieFrames S ω} {a a' : ω.I} {y : Sp ℂ ⟶ S.X}
  {Z : UnitaryCusps.InfiniteFrame F} {x : GUa F}
theorem exists_baseChange_chart_object_complex_point (h : ¬ (PhiAt c ε o a y Z x 0 ∧ PhiAt c ε o a y Z x 1)) :
    ∃ (χ : Γ(S.X, ω.U a) →+* ℂ) (v : IwahoriModel.SG.NaiveModuliObject i ℂ) (g : v.X.A ⟶ (o.u a).X.A),
      y = specMapOfRingHom₂ χ ≫ (ω.aff a).fromSpec ∧ (o.u a).IsNaiveObjectBaseChange χ v g := by
  by_contra hn
  refine h ⟨?_, ?_⟩ <;>
    exact fun χ v _ g _ _ _ _ _ _ _ _ _ _ h1 h2 => (hn ⟨χ, v, g, h1, h2⟩).elim
theorem pt_iso {χ : Γ(S.X, ω.U a) →+* ℂ} {χ' : Γ(S.X, ω.U a') →+* ℂ} {v v' : IwahoriModel.SG.NaiveModuliObject i ℂ}
    {g : v.X.A ⟶ (o.u a).X.A} {g' : v'.X.A ⟶ (o.u a').X.A}
    (e : specMapOfRingHom₂ χ ≫ (ω.aff a).fromSpec = specMapOfRingHom₂ χ' ≫ (ω.aff a').fromSpec) (h : (o.u a).IsNaiveObjectBaseChange χ v g)
    (h' : (o.u a').IsNaiveObjectBaseChange χ' v' g') : v.Iso v' := by
  have e1 : specMapOfRingHom₂ χ ≫ (ω.aff a).fromSpec ≫ S.c = S.pt (χ.comp (o.str a)) v := by
    rw [o.hu a, S.pt_bc (o.str a) χ (o.u a) v g h]
  have e2 : specMapOfRingHom₂ χ' ≫ (ω.aff a').fromSpec ≫ S.c = S.pt (χ'.comp (o.str a')) v' := by
    rw [o.hu a', S.pt_bc (o.str a') χ' (o.u a') v' g' h']
  have e3 : S.pt (χ.comp (o.str a)) v = S.pt (χ'.comp (o.str a')) v' := by
    rw [← e1, ← e2, ← Category.assoc, e, Category.assoc]
  have e4 : χ.comp (o.str a) = χ'.comp (o.str a') :=
    _root_.UnitaryShimuraModels.Md.eq_of_specMap_eq₄ (by rw [← S.pt_over _ v, ← S.pt_over _ v', e3])
  rw [e4] at e3
  exact (S.pt_iff _ v v').1 e3
theorem chg_core (hZ : UnitaryCusps.IsNeg Z) (h : ⊤ ≤ y ⁻¹ᵁ (ω.U a ⊓ ω.U a'))
    (hv : ¬ (PhiAt c ε o a' y Z x 0 ∧ PhiAt c ε o a' y Z x 1)) {φ' : ℂ} (P' : PhiAt c ε o a' y Z x φ') :
    PhiAt c ε o a y Z x (evalAt _ _ h (ω.c a a' : Γ(S.X, ω.U a ⊓ ω.U a')) * φ') := by
  obtain ⟨χ', v', g', hy', hb'⟩ := exists_baseChange_chart_object_complex_point hv
  intro χ v e₁ g bs p t Γ e jR d ℓ Dt bs' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  subst h1
  obtain ⟨θ, hθ⟩ := IwahoriModel.SG.Md.NaiveObjectBaseChange.iso_iff.1 (pt_iso hy' h2 hb')
  have hB := baseChange_of_baseChange_upToIso_complex ((IwahoriModel.SG.Om.baseChange_upToIso_of_baseChange hb').comp hθ (RingHom.id_comp _))
  obtain ⟨b₂, hT⟩ := _root_.UnitaryShimuraModels.Om.tan_ex hB.1 (o.d a') e₁ (o.f a')
  obtain ⟨m, hm, hdet⟩ := o.chg a a' ℂ χ χ' v e₁ g (θ ≫ g') bs b₂ h h2 hB hy' h3 hT
  have hd0 : IsUnit m.det := isUnit_iff_ne_zero.2 (hdet ▸ eval_ne _ _ h _)
  have d3 : ∀ r, Dt (∑ l, m⁻¹ r l • bs' l) = b₂ r := fun r => by
    simp only [map_sum, map_smul, h10, hm]
    exact comb m⁻¹ m (Matrix.nonsing_inv_mul _ hd0) b₂ r
  have E' := P' χ' v e₁ (θ ≫ g') b₂ p t Γ e jR d ℓ Dt _ hy' hB hT h4 h5 h6 h7 h8 h9 d3
  have L := IwahoriModel.UnitaryUniformisation.UniformizationStabilizerGroups.coFrLin F c.D.g ε Z jR (fun l => ℓ (∑ q, m⁻¹ l q • bs' q)) mᵀ hZ h6
  have e5 : ∀ r, ∑ l, mᵀ l r • ℓ (∑ q, m⁻¹ l q • bs' q) = ℓ (bs' r) := fun r => by
    simp only [transpose_apply, ← map_smul, ← map_sum]
    exact congrArg ℓ (comb m m⁻¹ (Matrix.mul_nonsing_inv _ hd0) bs' r)
  simp only [e5] at L
  rw [L, det_transpose, ← hdet, E']
  ring
theorem phiV_zero (h : PhiAt c ε o a y Z x 0 ∧ PhiAt c ε o a y Z x 1) : phiValue c ε o a y Z x = 0 := by
  unfold phiValue
  rw [if_pos h]
end MarkingTwist
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix CategoryTheory AlgebraicGeometry
open EtaleCohomologyTheory (Sp specMapOfRingHom₂)
open UnitaryShimuraModels (evalAt)
noncomputable section
namespace IwahoriModel
open MarkingTwist in
theorem phiInvM : PhiInv := by
  intro F _ _ _ u a j Z hZ γ hγ
  have hle : arithmeticStabilizer u.c u.i' (u.x j) ≤ arithmeticStabilizer u.c u.i (u.x j) := by
    rintro γ ⟨hq, k, hk, e⟩
    exact ⟨hq, k, Subgroup.map_mono u.le hk, e⟩
  have hok := fun γ (h : γ ∈ arithmeticStabilizer u.c u.i (u.x j)) => unitary_and_prod_det_eq_one_of_mem_stabiliser u.unr u.ten u.r0 h
  have hg := hle hγ
  have hZ' := UnitaryCusps.SectionsAsForms.neg_act (hok γ hg).1 hZ
  have e2 : u.π j Z = u.π j (UnitaryCusps.actF γ.val Z) :=
    (u.eqi j j Z _ hZ hZ').2 ⟨rfl, γ, hγ, fun _ => 1, by simp [UnitaryCusps.placeDetProduct], by funext w; simp [UnitaryCusps.changeFrame₂]⟩
  show phiValue u.c u.ε u.o a (u.π j (UnitaryCusps.actF γ.val Z) ≫ u.b' ≫ u.p) (UnitaryCusps.actF γ.val Z) (u.x j) =
    phiValue u.c u.ε u.o a (u.π j Z ≫ u.b' ≫ u.p) Z (u.x j)
  rw [← e2]
  unfold phiValue
  rw [phiAt_eq hok hg hZ]
open MarkingTwist in
theorem phiChgM (wd : ValueIndependentOfDatum) (ne : PhiNe) : PhiChg := by
  intro F _ _ _ u a a' j Z h hZ
  have nz : ∀ b, ⊤ ≤ (u.pt j Z) ⁻¹ᵁ u.ω.U b → ¬ (PhiAt u.c u.ε u.o b (u.pt j Z) Z (u.x j) 0 ∧
      PhiAt u.c u.ε u.o b (u.pt j Z) Z (u.x j) 1) :=
    fun b hb hv => ne F u b j Z hZ hb (phiV_zero hv)
  have ha : ⊤ ≤ (u.pt j Z) ⁻¹ᵁ u.ω.U a := h.trans fun _ hx => hx.1
  have ha' : ⊤ ≤ (u.pt j Z) ⁻¹ᵁ u.ω.U a' := h.trans fun _ hx => hx.2
  exact PhiValueChangeOfFrame.phi_uniq (nz a ha) (PhiValueChangeOfFrame.phiValue_spec (wd F u a j Z hZ))
    (chg_core hZ h (nz a' ha') (PhiValueChangeOfFrame.phiValue_spec (wd F u a' j Z hZ)))
end IwahoriModel
end
end
