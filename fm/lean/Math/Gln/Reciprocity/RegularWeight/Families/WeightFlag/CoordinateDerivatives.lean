import Gln.Reciprocity.RegularWeight.Families.Distributions.TorusMatrices
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Reciprocity.RegularWeight.Families.DistributionModules.AnalyticKernels
import Gln.Reciprocity.RegularWeight.RigidGeometry.TateSeries.Derivatives
import Gln.Reciprocity.RegularWeight.Families.DeRhamComplex.Charts
import Gln.Reciprocity.RegularWeight.Families.Distributions.AdicSums
import Gln.Reciprocity.RegularWeight.Families.Classicality.MixedTwistedModules
import Gln.Reciprocity.RegularWeight.Families.Classicality.TwistedExponents
import Gln.Reciprocity.RegularWeight.Families.Classicality.ZeroFormQuotient
section

noncomputable section
namespace PhiModuleTheory.O.UnipotentInverseDerivation
open ChangeOfWeight Matrix ChangeOfWeight.IwahoriLUDecomposition ChangeOfWeight.LowerUpperIntegrality ChangeOfWeight.GoodLowerTriangular ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries ChangeOfWeight.RestrictedSeriesDerivative

section
variable {R : Type*} [CommRing R] {m : ℕ}

theorem map_unitriangularOfCoords_comp {S : Type*} [CommRing S] (f : R →+* S) (z : ChangeOfWeight.UnipotentCoordinates.PositiveRoot m → R) :
    f.mapMatrix (UnitriangularOfCoords z) = UnitriangularOfCoords (f ∘ z) := by
  ext i j
  simp only [RingHom.mapMatrix_apply, map_apply, UnitriangularOfCoords, of_apply]
  split_ifs <;> first | rfl | simp

theorem map_scaledUnipotentMatrix {S : Type*} [CommRing S] (f : R →+* S) (t : R) (s : ℕ) (z : ChangeOfWeight.UnipotentCoordinates.PositiveRoot m → R) :
    f.mapMatrix (ScaledUnipotentMatrix t s z) = ScaledUnipotentMatrix (f t) s (f ∘ z) := by
  rw [ScaledUnipotentMatrix, ScaledUnipotentMatrix, upperPowerConj_map, map_unitriangularOfCoords_comp]

theorem umat_apply_of_not_lt (t : R) (s : ℕ) (z : ChangeOfWeight.UnipotentCoordinates.PositiveRoot m → R) {k j : Fin m} (h : ¬ k < j) :
    ScaledUnipotentMatrix t s z k j = if k = j then 1 else 0 := by
  split_ifs with hkj
  · subst hkj; exact (isUni_umat t s z).2 k
  · exact (isUni_umat t s z).1 (show j < k from lt_of_le_of_ne (not_lt.1 h) (Ne.symm hkj))

theorem dmap_umat_algebraMap {A : Type*} [CommRing A] [Algebra R A] (D : Derivation R A A) (t : R) (s : ℕ)
    (z : ChangeOfWeight.UnipotentCoordinates.PositiveRoot m → A) : dmap D (ScaledUnipotentMatrix (algebraMap R A t) s z) = of fun k j =>
      if h : k < j then D (z ⟨(k, j), h⟩) * (algebraMap R A t) ^ (s * ((j : ℕ) - k)) else 0 := by
  ext k j
  simp only [dmap, map_apply, of_apply]
  by_cases h : k < j
  · rw [dif_pos h, umat_apply_of_lt _ _ _ h, Derivation.leibniz, ← map_pow, Derivation.map_algebraMap,
      smul_zero, zero_add, smul_eq_mul, map_pow, mul_comm]
  · rw [dif_neg h, umat_apply_of_not_lt _ _ _ h]
    split_ifs
    · exact Derivation.map_one_eq_zero D
    · exact map_zero D
end

theorem pdR_idc_eq_ite {B : Type*} [CommRing B] {I : Ideal B} {ι : Type*} [LinearOrder ι] (v w : ι) :
    pdR I w (identityCoordinates v) = if v = w then 1 else 0 :=
  congrFun (congrFun (jac_identityCoordinates (I := I) (ι := ι)) v) w

section
variable {F : Type} [Field F] {O : Subring F} [IsLocalRing O] {L : LocalDataAtP O} {s : ℕ} {S : Finset L.Emb}

def integralLowerFactor (γ : L.IntegralMatrix₂) (p : Pt L s S) (e : S) : Matrix (Fin L.m) (Fin L.m) O :=
  (ScaledUnipotentMatrix (L.τ e L.ϖp) s ((ptAct γ p).2 e))⁻¹ * ((L.τ e).mapMatrix (ptAct γ p).1.rep)⁻¹ *
    (L.τ e).mapMatrix γ * (L.τ e).mapMatrix p.1.rep * ScaledUnipotentMatrix (L.τ e L.ϖp) s (p.2 e)

theorem lo_low (hh : PhiModuleTheory.D.Hyp L s) {γ : L.IntegralMatrix₂} (hγ : γ ∈ L.IwahoriTorusMonoid) (p : Pt L s S) (e : S) :
    omap O L.m (integralLowerFactor γ p e) = lowB γ p e := by
  have key := ((monoid_action_lower_cocycle hh.hJ hh.hϖ hh.hτ hh.hτu (S := S)).2.2 γ hγ p e).1
  set N' := (L.τ e).mapMatrix (ptAct γ p).1.rep
  set U' := ScaledUnipotentMatrix (L.τ e L.ϖp) s ((ptAct γ p).2 e)
  have hN : IsUni N' := uni_map' (L.τ e) (Cos.rep_uni _)
  have hU : IsUni U' := isUni_umat _ _ _
  have h1 : omap O L.m (integralLowerFactor γ p e) = omap O L.m (U'⁻¹ * N'⁻¹) * (embeddedMatrix γ e * PointMatrix p e) := by
    rw [embeddedMatrix, PointMatrix, ← map_mul, ← map_mul, integralLowerFactor]
    simp only [Matrix.mul_assoc]
    rfl
  have h2 : PointMatrix (ptAct γ p) e = omap O L.m (N' * U') := rfl
  rw [h1, key, h2, ← Matrix.mul_assoc, ← map_mul]
  have h3 : U'⁻¹ * N'⁻¹ * (N' * U') = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc N'⁻¹, uni_inv_mul hN, Matrix.one_mul, uni_inv_mul hU]
  rw [h3, map_one, Matrix.one_mul]

theorem lo_up (hh : PhiModuleTheory.D.Hyp L s) {γ : L.IntegralMatrix₂} (hγ : γ ∈ L.IwahoriTorusMonoid) (p : Pt L s S) (e : S) {k j : Fin L.m}
    (h : k < j) : integralLowerFactor γ p e k j = 0 := by
  have hl := ((monoid_action_lower_cocycle hh.hJ hh.hϖ hh.hτ hh.hτu (S := S)).2.2 γ hγ p e).2.1 h
  rw [← lo_low hh hγ p e] at hl
  exact Subtype.ext hl

theorem lo_diag_ne (hh : PhiModuleTheory.D.Hyp L s) {γ : L.IntegralMatrix₂} (hγ : γ ∈ L.IwahoriTorusMonoid) (p : Pt L s S) (e : S) (j : Fin L.m) :
    integralLowerFactor γ p e j j ≠ 0 := by
  have hl := ((monoid_action_lower_cocycle hh.hJ hh.hϖ hh.hτ hh.hτu (S := S)).2.2 γ hγ p e).2.2 j
  rw [← lo_low hh hγ p e] at hl
  intro h0
  apply nonZeroDivisors.ne_zero hl
  show ((integralLowerFactor γ p e j j : O) : F) = 0
  rw [h0]; rfl

theorem lo_diag_val (hh : PhiModuleTheory.D.Hyp L s) {γ : L.IntegralMatrix₂} (hγ : γ ∈ L.IwahoriTorusMonoid) (p : Pt L s S) (e : S) (j : Fin L.m) :
    ((integralLowerFactor γ p e j j : O) : F) = lowB γ p e j j := by
  rw [← lo_low hh hγ p e]; rfl
end

end PhiModuleTheory.O.UnipotentInverseDerivation
end
end
section

noncomputable section
namespace PhiModuleTheory.O.UnipotentInverseDerivation
open ChangeOfWeight Matrix ChangeOfWeight.IwahoriLUDecomposition ChangeOfWeight.LowerUpperIntegrality ChangeOfWeight.GoodLowerTriangular ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries ChangeOfWeight.RestrictedSeriesDerivative PhiModuleTheory.D PhiModuleTheory.O PhiModuleTheory.O.OffsetWeightedBounds

section
variable {F : Type} [Field F] {O : Subring F} [IsLocalRing O] {L : LocalDataAtP O} {s : ℕ} {S : Finset L.Emb}
  {A : Type} [CommRing A] {ϖ : A} {B : Type} [CommRing B] [Algebra A B] [Algebra O B]

def embeddedUniformizer (e : S) : B := algebraMap O B (L.τ e L.ϖp)

def oRes : O →+* RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S) :=
  (algebraMap B (RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S))).comp (algebraMap O B)

def unipotentSeriesMatrix (y : PositiveRootVariables L S → RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S)) (e : S) :
    Matrix (Fin L.m) (Fin L.m) (RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S)) :=
  ScaledUnipotentMatrix (algebraMap B _ (embeddedUniformizer e)) s (fun q => y (e, q))

def mCst (γ : L.IntegralMatrix₂) (c c' : Cos L s) (e : S) : Matrix (Fin L.m) (Fin L.m) O :=
  ((L.τ e).mapMatrix c'.rep)⁻¹ * (L.τ e).mapMatrix γ * (L.τ e).mapMatrix c.rep

variable [LinearOrder (PositiveRootVariables L S)] [IsAdicComplete (Ideal.span {algebraMap A B ϖ}) B]

def conjugatedSeriesMatrix (y : PositiveRootVariables L S → RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S)) (γ : L.IntegralMatrix₂) (c c' : Cos L s) (e : S) :
    Matrix (Fin L.m) (Fin L.m) (RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S)) :=
  (unipotentSeriesMatrix (s := s) y e)⁻¹ * (oRes (ϖ := ϖ)).mapMatrix (mCst γ c c' e) * unipotentSeriesMatrix (s := s) identityCoordinates e

def evalRestrictedAtPoint (p : Pt L s S) : RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S) →+* B :=
  (evI (Ideal.span {algebraMap A B ϖ}) (pointCoordsInAlgebra (B := B) p)).toRingHom

theorem evalRestrictedAtPoint_apply (p : Pt L s S) (f : RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S)) :
    evalRestrictedAtPoint p f = evF (Ideal.span {algebraMap A B ϖ}) (f : MvPowerSeries (PositiveRootVariables L S) B) (pointCoordsInAlgebra p) := rfl

theorem evalRestrictedAtPoint_algebraMap (p : Pt L s S) (b : B) : evalRestrictedAtPoint (ϖ := ϖ) p (algebraMap B _ b) = b :=
  (evI (Ideal.span {algebraMap A B ϖ}) (pointCoordsInAlgebra (B := B) p)).commutes b

theorem evalRestrictedAtPoint_integralConst (p : Pt L s S) (o : O) : evalRestrictedAtPoint (ϖ := ϖ) p (oRes o) = algebraMap O B o :=
  evalRestrictedAtPoint_algebraMap p _

theorem evalRestrictedAtPoint_idc (p : Pt L s S) (v : PositiveRootVariables L S) :
    evalRestrictedAtPoint (ϖ := ϖ) p (identityCoordinates v) = algebraMap O B (p.2 v.1 v.2) := by
  rw [evalRestrictedAtPoint_apply]; exact restricted_eval_X v _

theorem evalRestrictedAtPoint_map_integralMatrix (p : Pt L s S) (M : Matrix (Fin L.m) (Fin L.m) O) :
    (evalRestrictedAtPoint (ϖ := ϖ) p).mapMatrix ((oRes (ϖ := ϖ)).mapMatrix M) = (algebraMap O B).mapMatrix M := by
  ext i j; exact evalRestrictedAtPoint_integralConst p _

theorem ev_unipotentSeries {y : PositiveRootVariables L S → RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S)} {γ : L.IntegralMatrix₂} {c c' : Cos L s}
    (hy : IsChart L s S ϖ γ c c' y) (p : Pt L s S) (hp : p.1 = c) (e : S) :
    (evalRestrictedAtPoint (ϖ := ϖ) p).mapMatrix (unipotentSeriesMatrix (s := s) y e) =
      (algebraMap O B).mapMatrix (ScaledUnipotentMatrix (L.τ e L.ϖp) s ((ptAct γ p).2 e)) := by
  rw [unipotentSeriesMatrix, map_scaledUnipotentMatrix, map_scaledUnipotentMatrix, evalRestrictedAtPoint_algebraMap]
  congr 1
  funext q
  show evalRestrictedAtPoint p (y (e, q)) = algebraMap O B ((ptAct γ p).2 e q)
  exact ((hy p hp).2 (e, q)).symm

theorem eval_unipotentSeriesMatrix_idc (p : Pt L s S) (e : S) :
    (evalRestrictedAtPoint (ϖ := ϖ) p).mapMatrix (unipotentSeriesMatrix (s := s) identityCoordinates e) =
      (algebraMap O B).mapMatrix (ScaledUnipotentMatrix (L.τ e L.ϖp) s (p.2 e)) := by
  rw [unipotentSeriesMatrix, map_scaledUnipotentMatrix, map_scaledUnipotentMatrix, evalRestrictedAtPoint_algebraMap]
  congr 1
  funext q
  exact evalRestrictedAtPoint_idc p (e, q)

theorem evalRestrictedAtPoint_bser {y : PositiveRootVariables L S → RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S)} {γ : L.IntegralMatrix₂} {c c' : Cos L s}
    (hy : IsChart L s S ϖ γ c c' y) (p : Pt L s S) (hp : p.1 = c) (e : S) :
    (evalRestrictedAtPoint (ϖ := ϖ) p).mapMatrix (conjugatedSeriesMatrix y γ c c' e) = (algebraMap O B).mapMatrix (integralLowerFactor γ p e) := by
  have hc : (ptAct γ p).1 = c' := (hy p hp).1
  have hN : IsUni ((L.τ e).mapMatrix c'.rep) := uni_map' (L.τ e) (Cos.rep_uni _)
  have hYu : IsUni (unipotentSeriesMatrix (s := s) y e) := isUni_umat _ _ _
  rw [conjugatedSeriesMatrix, map_mul, map_mul, map_inv_uni _ hYu, ev_unipotentSeries hy p hp, eval_unipotentSeriesMatrix_idc, evalRestrictedAtPoint_map_integralMatrix,
    ← map_inv_uni _ (isUni_umat _ _ _), integralLowerFactor, mCst, hc, hp]
  simp only [map_mul, Matrix.mul_assoc]
end

end PhiModuleTheory.O.UnipotentInverseDerivation
end
end
section

noncomputable section
namespace PhiModuleTheory.O.UnipotentInverseDerivation
open ChangeOfWeight Matrix ChangeOfWeight.IwahoriLUDecomposition ChangeOfWeight.LowerUpperIntegrality ChangeOfWeight.GoodLowerTriangular ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries ChangeOfWeight.RestrictedSeriesDerivative PhiModuleTheory.D PhiModuleTheory.O PhiModuleTheory.O.OffsetWeightedBounds

def scaledStrictUpperMatrix {B : Type} [CommRing B] {m : ℕ} (s : ℕ) (G : ChangeOfWeight.UnipotentCoordinates.PositiveRoot m → B) (t : B) : Matrix (Fin m) (Fin m) B :=
  of fun k j => if h : k < j then G ⟨(k, j), h⟩ * t ^ (s * ((j : ℕ) - k)) else 0

section
variable {F : Type} [Field F] {O : Subring F} [IsLocalRing O] {L : LocalDataAtP O} {s : ℕ} {S : Finset L.Emb}
  {A : Type} [CommRing A] {ϖ : A} {B : Type} [CommRing B] [Algebra A B] [Algebra O B]
  [LinearOrder (PositiveRootVariables L S)] [IsAdicComplete (Ideal.span {algebraMap A B ϖ}) B]

theorem bser_eq_zero_of_lt {β : Type} [Fintype β] [DecidableEq β] {R : L.IntegralMatrix₂ → Matrix β β B} {𝔪 : Ideal A}
    {ch : L.IntegralMatrix₂ → Cos L s → Cos L s × (PositiveRootVariables L S → RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S))}
    (hF : FHyp L s S ϖ 𝔪 R ch) {γ : L.IntegralMatrix₂} (hγ : γ ∈ L.IwahoriTorusMonoid) (c : Cos L s) (e : S) {k j : Fin L.m}
    (h : k < j) : conjugatedSeriesMatrix (ch γ c).2 γ c (ch γ c).1 e k j = 0 := by
  apply res_eq hF c _ 0 fun p hp => ?_
  have := congrFun (congrFun (evalRestrictedAtPoint_bser (hF.chart γ hγ c) p hp e) k) j
  rw [← evalRestrictedAtPoint_apply, ← evalRestrictedAtPoint_apply, map_zero]
  simp only [RingHom.mapMatrix_apply, map_apply] at this
  rw [this, lo_up hF.hyp hγ p e h, map_zero]

theorem dmap_oRes (D : Derivation B (RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S))
    (RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S))) (M : Matrix (Fin L.m) (Fin L.m) O) :
    dmap D ((oRes (ϖ := ϖ) (L := L) (S := S)).mapMatrix M) = 0 := by
  refine Matrix.ext fun i j => ?_
  exact Derivation.map_algebraMap D _

theorem eval_dmap_unipotentSeriesMatrix (y : PositiveRootVariables L S → RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S)) (p : Pt L s S) (e : S)
    (D : Derivation B (RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S)) (RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S))) :
    (evalRestrictedAtPoint (ϖ := ϖ) p).mapMatrix (dmap D (unipotentSeriesMatrix (s := s) y e)) =
      scaledStrictUpperMatrix s (fun q => evalRestrictedAtPoint p (D (y (e, q)))) (embeddedUniformizer e) := by
  rw [unipotentSeriesMatrix, dmap_umat_algebraMap]
  ext k j
  simp only [RingHom.mapMatrix_apply, map_apply, of_apply, scaledStrictUpperMatrix]
  split_ifs
  · rw [map_mul, map_pow, evalRestrictedAtPoint_algebraMap]
  · exact map_zero _

theorem unipotentSeriesMatrix_bser (y : PositiveRootVariables L S → RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S)) (γ : L.IntegralMatrix₂) (c c' : Cos L s)
    (e : S) : unipotentSeriesMatrix (s := s) y e * conjugatedSeriesMatrix y γ c c' e = (oRes (ϖ := ϖ)).mapMatrix (mCst γ c c' e) * unipotentSeriesMatrix (s := s) identityCoordinates e := by
  have hYu : IsUni (unipotentSeriesMatrix (s := s) y e) := isUni_umat _ _ _
  rw [conjugatedSeriesMatrix, ← Matrix.mul_assoc, ← Matrix.mul_assoc, uni_mul_inv hYu, Matrix.one_mul]

theorem pt_eq {β : Type} [Fintype β] [DecidableEq β] {R : L.IntegralMatrix₂ → Matrix β β B} {𝔪 : Ideal A}
    {ch : L.IntegralMatrix₂ → Cos L s → Cos L s × (PositiveRootVariables L S → RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S))}
    (hF : FHyp L s S ϖ 𝔪 R ch) {γ : L.IntegralMatrix₂} (hγ : γ ∈ L.IwahoriTorusMonoid) (p : Pt L s S) (e : S)
    (D : Derivation B (RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S)) (RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S))) :
    ∃ db : Matrix (Fin L.m) (Fin L.m) B, (∀ k j, k < j → db k j = 0) ∧
      scaledStrictUpperMatrix s (fun q => evalRestrictedAtPoint p (D ((ch γ p.1).2 (e, q)))) (embeddedUniformizer e) * (algebraMap O B).mapMatrix (integralLowerFactor γ p e) +
        (algebraMap O B).mapMatrix (ScaledUnipotentMatrix (L.τ e L.ϖp) s ((ptAct γ p).2 e)) * db =
      (algebraMap O B).mapMatrix (mCst γ p.1 (ch γ p.1).1 e) *
        scaledStrictUpperMatrix s (fun q => evalRestrictedAtPoint (ϖ := ϖ) p (D (identityCoordinates (e, q)))) (embeddedUniformizer e) ∧
      (algebraMap O B).mapMatrix (ScaledUnipotentMatrix (L.τ e L.ϖp) s ((ptAct γ p).2 e)) * (algebraMap O B).mapMatrix (integralLowerFactor γ p e) =
      (algebraMap O B).mapMatrix (mCst γ p.1 (ch γ p.1).1 e) * (algebraMap O B).mapMatrix (ScaledUnipotentMatrix (L.τ e L.ϖp) s (p.2 e)) := by
  set c := p.1 with hc
  have hy := hF.chart γ hγ c
  have h1 := unipotentSeriesMatrix_bser (s := s) (ch γ c).2 γ c (ch γ c).1 e
  have h2 := congrArg (dmap D) h1
  rw [dmap_mul_leibniz, dmap_mul_leibniz, dmap_oRes, Matrix.zero_mul, zero_add] at h2
  have h3 := congrArg (evalRestrictedAtPoint (ϖ := ϖ) p).mapMatrix h2
  have h4 := congrArg (evalRestrictedAtPoint (ϖ := ϖ) p).mapMatrix h1
  rw [map_add, map_mul, map_mul, map_mul, eval_dmap_unipotentSeriesMatrix, eval_dmap_unipotentSeriesMatrix, evalRestrictedAtPoint_bser hy p hc.symm, ev_unipotentSeries hy p hc.symm,
    evalRestrictedAtPoint_map_integralMatrix] at h3
  rw [map_mul, map_mul, evalRestrictedAtPoint_bser hy p hc.symm, ev_unipotentSeries hy p hc.symm, evalRestrictedAtPoint_map_integralMatrix, eval_unipotentSeriesMatrix_idc] at h4
  refine ⟨_, fun k j hkj => ?_, h3, h4⟩
  simp only [RingHom.mapMatrix_apply, map_apply, dmap]
  rw [bser_eq_zero_of_lt hF hγ c e hkj, map_zero, map_zero]
end

end PhiModuleTheory.O.UnipotentInverseDerivation
end
end
section

noncomputable section
namespace PhiModuleTheory.O.UnipotentInverseDerivation
open ChangeOfWeight Matrix ChangeOfWeight.IwahoriLUDecomposition ChangeOfWeight.LowerUpperIntegrality ChangeOfWeight.GoodLowerTriangular ChangeOfWeight.UnipotentCoordinates PhiModuleTheory.D

section
variable {R : Type} [CommRing R] {m : ℕ}

theorem theta_eq {Y X b M db Ey Ex : Matrix (Fin m) (Fin m) R} (hY : IsUni Y) (hX : IsUni X)
    (h1 : Ey * b + Y * db = M * Ex) (h2 : Y * b = M * X) : Y⁻¹ * Ey * b + db = b * (X⁻¹ * Ex) := by
  have hb : Y⁻¹ * M = b * X⁻¹ := by
    calc Y⁻¹ * M = Y⁻¹ * (M * X) * X⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, uni_mul_inv hX, Matrix.mul_one]
      _ = b * X⁻¹ := by rw [← h2, ← Matrix.mul_assoc, uni_inv_mul hY, Matrix.one_mul]
  have h3 := congrArg (Y⁻¹ * ·) h1
  simp only [Matrix.mul_add] at h3
  rw [← Matrix.mul_assoc Y⁻¹ Y db, uni_inv_mul hY, Matrix.one_mul, ← Matrix.mul_assoc Y⁻¹ M Ex, hb,
    ← Matrix.mul_assoc Y⁻¹ Ey b] at h3
  rw [h3, Matrix.mul_assoc]

theorem inv_em (t : R) (s : ℕ) (z : ChangeOfWeight.UnipotentCoordinates.PositiveRoot m → R) (G : ChangeOfWeight.UnipotentCoordinates.PositiveRoot m → R) (i j : Fin m) :
    ((ScaledUnipotentMatrix t s z)⁻¹ * scaledStrictUpperMatrix s G t) i j = if i < j then t ^ (s * ((j : ℕ) - i)) *
      ∑ k, (if h : k < j then (UnitriangularOfCoords z)⁻¹ i k * G ⟨(k, j), h⟩ else 0) else 0 := by
  have hW := uni_inv (isUni_unitriangularOfCoords z)
  rw [ScaledUnipotentMatrix, tconj_inv (scaledReverseExponent_antitone s) (isUni_unitriangularOfCoords z)]
  simp only [mul_apply, upperPowerConj, of_apply, scaledStrictUpperMatrix]
  split_ifs with hij
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k < j
    · rw [dif_pos hk, dif_pos hk]
      by_cases hik : i ≤ k
      · have e1 : s * ((j : ℕ) - i) = s * ((k : ℕ) - i) + s * ((j : ℕ) - k) := by
          rw [← Nat.mul_add]; congr 1
          have : (i : ℕ) ≤ k := hik
          have : (k : ℕ) < j := hk
          omega
        rw [scaledReverseExponent_sub s hik, e1, pow_add]; ring
      · rw [hW.1 (show k < i from lt_of_not_ge hik)]; ring
    · rw [dif_neg hk, dif_neg hk]; ring
  · refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : k < j
    · rw [dif_pos hk, hW.1 (show k < i from lt_of_lt_of_le hk (not_lt.1 hij))]; ring
    · rw [dif_neg hk, mul_zero]

theorem sum_lt_mul {W W' : Matrix (Fin m) (Fin m) R} (hW' : W'.IsUpperTriangular) {a j : Fin m} (ha : a < j)
    (i : Fin m) : ∑ k, (if k < j then W i k * W' k a else 0) = (W * W') i a := by
  rw [mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs with hk
  · rfl
  · rw [hW' (show a < k from lt_of_lt_of_le ha (not_lt.1 hk)), mul_zero]
end

section
variable {F : Type} [Field F] {O : Subring F} {L : LocalDataAtP O} {S : Finset L.Emb} {B : Type} [AddCommMonoid B]

theorem sum_root [Fintype (PositiveRootVariables L S)] (e : S) (j : Fin L.m) (f : PositiveRootVariables L S → B)
    (hf : ∀ v', f v' ≠ 0 → v'.1 = e ∧ v'.2.1.2 = j) :
    ∑ v', f v' = ∑ k : Fin L.m, if h : k < j then f (e, ⟨(k, j), h⟩) else 0 := by
  refine Finset.sum_bij_ne_zero (fun v' _ _ => v'.2.1.1) (fun _ _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro a _ ha b _ hb hab
    obtain ⟨ha1, ha2⟩ := hf a ha
    obtain ⟨hb1, hb2⟩ := hf b hb
    obtain ⟨a1, ⟨⟨a21, a22⟩, a3⟩⟩ := a
    obtain ⟨b1, ⟨⟨b21, b22⟩, b3⟩⟩ := b
    simp only at ha1 ha2 hb1 hb2 hab
    subst ha1 hb1 ha2 hb2 hab
    rfl
  · intro k _ hk
    by_cases h : k < j
    · rw [dif_pos h] at hk
      exact ⟨(e, ⟨(k, j), h⟩), Finset.mem_univ _, hk, rfl⟩
    · rw [dif_neg h] at hk; exact absurd rfl hk
  · intro a _ ha
    obtain ⟨ha1, ha2⟩ := hf a ha
    obtain ⟨a1, ⟨⟨a21, a22⟩, a3⟩⟩ := a
    simp only at ha1 ha2
    subst ha1 ha2
    have h : a21 < a22 := a3
    simp only [dif_pos h]
end

end PhiModuleTheory.O.UnipotentInverseDerivation
end
end
section

noncomputable section
namespace PhiModuleTheory.O
namespace FrameChangeMatrices
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries PhiModuleTheory.D

section
variable {F : Type} [Field F] {O : Subring F} {L : LocalDataAtP O} {s : ℕ} {S : Finset L.Emb}
  {B : Type} [CommRing B] [Algebra O B]

def pointCoords (p : Pt L s S) : PositiveRootVariables L S → B := fun w => algebraMap O B (p.2 w.1 w.2)

open Classical in
def mulC (q : Cos L s → MvPolynomial (PositiveRootVariables L S) B) (j l : CosetMonomialIndex L s S) : B :=
  if l.1 = j.1 then (MvPolynomial.monomial j.2 (1 : B) * q j.1).coeff l.2 else 0

open Classical in
def monomialMulRowSupport (q : Cos L s → MvPolynomial (PositiveRootVariables L S) B) (j : CosetMonomialIndex L s S) :
    Finset (CosetMonomialIndex L s S) :=
  (MvPolynomial.monomial j.2 (1 : B) * q j.1).support.image fun m => (j.1, m)

theorem mulC_out (q : Cos L s → MvPolynomial (PositiveRootVariables L S) B) (j l : CosetMonomialIndex L s S)
    (hl : l ∉ monomialMulRowSupport q j) : mulC q j l = 0 := by
  classical
  obtain ⟨c, m⟩ := l
  unfold mulC
  split_ifs with h
  · simp only at h
    subst h
    exact MvPolynomial.notMem_support_iff.1 fun hm => hl (by unfold monomialMulRowSupport; exact Finset.mem_image.2 ⟨m, hm, rfl⟩)
  · rfl

theorem mulC_ne {q : Cos L s → MvPolynomial (PositiveRootVariables L S) B} {j l : CosetMonomialIndex L s S} (h : mulC q j l ≠ 0) :
    l.1 = j.1 ∧ ∃ m ∈ (q j.1).support, l.2 = j.2 + m := by
  classical
  unfold mulC at h
  split_ifs at h with hc
  · refine ⟨hc, ?_⟩
    rw [CompatibilityTheory.MvPolynomial.coeff_monomial_mul', one_mul] at h
    split_ifs at h with hle
    · exact ⟨l.2 - j.2, CompatibilityTheory.MvPolynomial.mem_support_iff.2 h, by rw [add_tsub_cancel_of_le hle]⟩
    · exact absurd rfl h
  · exact absurd rfl h

theorem evm_eq_eval_monomial (j : CosetMonomialIndex L s S) (p : Pt L s S) (hp : p.1 = j.1) :
    cosetMonomialValue L s S B j p = MvPolynomial.eval (pointCoords p) (MvPolynomial.monomial j.2 (1 : B)) := by
  classical
  rw [MvPolynomial.eval_monomial, one_mul]
  simp only [cosetMonomialValue, hp, if_true, pointCoords]

theorem evm_eq_zero_of_fst_ne (j : CosetMonomialIndex L s S) (p : Pt L s S) (hp : p.1 ≠ j.1) : cosetMonomialValue L s S B j p = 0 := by
  classical
  simp only [cosetMonomialValue, hp, if_false]

theorem mulC_sum (q : Cos L s → MvPolynomial (PositiveRootVariables L S) B) (j : CosetMonomialIndex L s S)
    (p : Pt L s S) :
    ∑ l ∈ monomialMulRowSupport q j, mulC q j l * cosetMonomialValue L s S B l p =
      MvPolynomial.eval (pointCoords p) (q j.1) * cosetMonomialValue L s S B j p := by
  classical
  unfold monomialMulRowSupport
  rw [Finset.sum_image (fun m _ m' _ h => (Prod.ext_iff.1 h).2)]
  by_cases hp : p.1 = j.1
  · rw [evm_eq_eval_monomial j p hp, mul_comm (MvPolynomial.eval (pointCoords p) (q j.1)), ← map_mul, MvPolynomial.eval_eq]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [mulC, if_true]
    congr 1
    rw [evm_eq_eval_monomial (j.1, m) p hp, MvPolynomial.eval_monomial, one_mul]
    rfl
  · rw [evm_eq_zero_of_fst_ne j p hp, mul_zero]
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [evm_eq_zero_of_fst_ne (j.1, m) p hp, mul_zero]
end

end FrameChangeMatrices
end PhiModuleTheory.O
end
end
section

noncomputable section
namespace PhiModuleTheory.O
namespace FrameChangeMatrices
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries PhiModuleTheory.D

theorem wdeg_add_finsupp {ι : Type} (w : ι → ℕ) (a b : ι →₀ ℕ) : weightedDegree w (a + b) = weightedDegree w a + weightedDegree w b := by
  unfold weightedDegree
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by ring)

section
variable {F : Type} [Field F] {O : Subring F} {L : LocalDataAtP O} {s : ℕ} {S : Finset L.Emb}
  {B : Type} [CommRing B] [Algebra O B] {κ κ' : Type} [Fintype κ] [Fintype κ']

def polynomialMulMatrix (qU : Cos L s → κ → κ' → MvPolynomial (PositiveRootVariables L S) B) (J : CosetMonomialIndex L s S × κ') (Lk : CosetMonomialIndex L s S × κ) : B :=
  mulC (fun c => qU c Lk.2 J.2) J.1 Lk.1

open Classical in
def polynomialMulMatrixRowSupport (qU : Cos L s → κ → κ' → MvPolynomial (PositiveRootVariables L S) B) (J : CosetMonomialIndex L s S × κ') : Finset (CosetMonomialIndex L s S × κ) :=
  Finset.univ.biUnion fun k => (monomialMulRowSupport (fun c => qU c k J.2) J.1).image fun l => (l, k)

theorem polynomialMulMatrix_eq_zero_of_notMem (qU : Cos L s → κ → κ' → MvPolynomial (PositiveRootVariables L S) B) (J : CosetMonomialIndex L s S × κ') (Lk : CosetMonomialIndex L s S × κ)
    (h : Lk ∉ polynomialMulMatrixRowSupport qU J) : polynomialMulMatrix qU J Lk = 0 := by
  classical
  refine mulC_out _ _ _ fun hl => h ?_
  unfold polynomialMulMatrixRowSupport
  exact Finset.mem_biUnion.2 ⟨Lk.2, Finset.mem_univ _, Finset.mem_image.2 ⟨Lk.1, hl, rfl⟩⟩

theorem index_eq_of_polynomialMulMatrix_ne_zero {qU : Cos L s → κ → κ' → MvPolynomial (PositiveRootVariables L S) B} {J : CosetMonomialIndex L s S × κ'} {Lk : CosetMonomialIndex L s S × κ}
    (h : polynomialMulMatrix qU J Lk ≠ 0) : Lk.1.1 = J.1.1 ∧ ∃ m ∈ (qU J.1.1 Lk.2 J.2).support, Lk.1.2 = J.1.2 + m :=
  mulC_ne h

theorem polynomialMulMatrix_col_finite (qU : Cos L s → κ → κ' → MvPolynomial (PositiveRootVariables L S) B) (Lk : CosetMonomialIndex L s S × κ) :
    {J | polynomialMulMatrix qU J Lk ≠ 0}.Finite := by
  classical
  refine (((Finset.HasAntidiagonal.antidiagonal Lk.1.2).image fun x => ((Lk.1.1, x.1) : CosetMonomialIndex L s S)) ×ˢ
    (Finset.univ : Finset κ')).finite_toSet.subset fun J hJ => ?_
  obtain ⟨h1, m, -, h2⟩ := index_eq_of_polynomialMulMatrix_ne_zero hJ
  refine Finset.mem_coe.2 (Finset.mem_product.2 ⟨Finset.mem_image.2 ⟨(J.1.2, m),
    Finset.HasAntidiagonal.mem_antidiagonal.2 h2.symm, ?_⟩, Finset.mem_univ _⟩)
  rw [h1]

variable (I : Ideal B)

theorem isNull_polynomialMulMatrix (qU : Cos L s → κ → κ' → MvPolynomial (PositiveRootVariables L S) B) (J : CosetMonomialIndex L s S × κ') :
    IsNull I (polynomialMulMatrix qU J) := IsNull.of_support (polynomialMulMatrixRowSupport qU J) fun Lk h => polynomialMulMatrix_eq_zero_of_notMem qU J Lk h

theorem isNull_polynomialMulMatrix_mul (qU : Cos L s → κ → κ' → MvPolynomial (PositiveRootVariables L S) B) (J : CosetMonomialIndex L s S × κ')
    (μ : CosetMonomialIndex L s S × κ → B) : IsNull I (fun Lk => polynomialMulMatrix qU J Lk * μ Lk) :=
  IsNull.of_support (polynomialMulMatrixRowSupport qU J) fun Lk h => by rw [polynomialMulMatrix_eq_zero_of_notMem qU J Lk h, zero_mul]

theorem isLimSum_polynomialMulMatrix (U : Pt L s S → Matrix κ κ' B) (qU : Cos L s → κ → κ' → MvPolynomial (PositiveRootVariables L S) B)
    (hU : ∀ p k k', U p k k' = MvPolynomial.eval (pointCoords p) (qU p.1 k k')) (j : CosetMonomialIndex L s S) (k' : κ') (k : κ)
    (p : Pt L s S) : IsLimSum I (fun l => polynomialMulMatrix qU (j, k') (l, k) * cosetMonomialValue L s S B l p) (U p k k' * cosetMonomialValue L s S B j p) := by
  classical
  have e : U p k k' * cosetMonomialValue L s S B j p =
      ∑ l ∈ monomialMulRowSupport (fun c => qU c k k') j, polynomialMulMatrix qU (j, k') (l, k) * cosetMonomialValue L s S B l p := by
    rw [show (∑ l ∈ monomialMulRowSupport (fun c => qU c k k') j, polynomialMulMatrix qU (j, k') (l, k) * cosetMonomialValue L s S B l p) =
      ∑ l ∈ monomialMulRowSupport (fun c => qU c k k') j, mulC (fun c => qU c k k') j l * cosetMonomialValue L s S B l p from rfl, mulC_sum]
    by_cases hp : p.1 = j.1
    · rw [hU, hp]
    · rw [evm_eq_zero_of_fst_ne j p hp, mul_zero, mul_zero]
  rw [e]
  exact isLimSum_of_support _ fun l hl => by
    rw [show polynomialMulMatrix qU (j, k') (l, k) = mulC (fun c => qU c k k') j l from rfl, mulC_out _ j l hl, zero_mul]

theorem rows_polynomialMulMatrix {A : Type} [CommRing A] [Algebra A B] (ϖ : A) (U : Pt L s S → Matrix κ κ' B)
    (qU : Cos L s → κ → κ' → MvPolynomial (PositiveRootVariables L S) B)
    (hU : ∀ p k k', U p k k' = MvPolynomial.eval (pointCoords p) (qU p.1 k k')) (j : CosetMonomialIndex L s S) (k' : κ') :
    Rows ϖ (cosetMonomialValue L s S B) (fun p k => U p k k' * cosetMonomialValue L s S B j p) (polynomialMulMatrix qU (j, k')) :=
  ⟨isNull_polynomialMulMatrix _ qU (j, k'), fun p k => isLimSum_polynomialMulMatrix _ U qU hU j k' k p⟩

theorem degBound (qU : Cos L s → κ → κ' → MvPolynomial (PositiveRootVariables L S) B) (hfin : Finite (Cos L s × κ × κ')) :
    ∃ C, ∀ c k k', ∀ m ∈ (qU c k k').support, weightedDegree (wv L S) m ≤ C := by
  obtain ⟨C, hC⟩ := Finite.exists_le (fun x : Cos L s × κ × κ' => (qU x.1 x.2.1 x.2.2).support.sup (weightedDegree (wv L S)))
  exact ⟨C, fun c k k' m hm => (Finset.le_sup (f := weightedDegree (wv L S)) hm).trans (hC (c, k, k'))⟩

theorem degree_bounds_of_polynomialMulMatrix_ne_zero {qU : Cos L s → κ → κ' → MvPolynomial (PositiveRootVariables L S) B} {C : ℕ}
    (hC : ∀ c k k', ∀ m ∈ (qU c k k').support, weightedDegree (wv L S) m ≤ C) {J : CosetMonomialIndex L s S × κ'} {Lk : CosetMonomialIndex L s S × κ}
    (h : polynomialMulMatrix qU J Lk ≠ 0) : monomialWeightedDegree₂ L s S J.1 ≤ monomialWeightedDegree₂ L s S Lk.1 ∧ monomialWeightedDegree₂ L s S Lk.1 ≤ monomialWeightedDegree₂ L s S J.1 + C := by
  obtain ⟨-, m, hm, h2⟩ := index_eq_of_polynomialMulMatrix_ne_zero h
  have := hC _ _ _ m hm
  simp only [monomialWeightedDegree₂, h2, wdeg_add_finsupp]
  omega
end

end FrameChangeMatrices
end PhiModuleTheory.O
end
end
section

noncomputable section
namespace PhiModuleTheory.O.UnipotentInverseDerivation
open ChangeOfWeight Matrix ChangeOfWeight.IwahoriLUDecomposition ChangeOfWeight.LowerUpperIntegrality ChangeOfWeight.GoodLowerTriangular ChangeOfWeight.UnipotentCoordinates PhiModuleTheory.D PhiModuleTheory.O

section
variable {F : Type} [Field F] {O : Subring F} {L : LocalDataAtP O} {s : ℕ} {S : Finset L.Emb}
  {B : Type} [CommRing B] [Algebra O B]

def RootBlockMatrix (W : S → Matrix (Fin L.m) (Fin L.m) B) : Matrix (PositiveRootVariables L S) (PositiveRootVariables L S) B :=
  of fun v v' => if v.1 = v'.1 ∧ v.2.1.2 = v'.2.1.2 then W v.1 v.2.1.1 v'.2.1.1 else 0

def pointCoordinatesIn (p : Pt L s S) (e : S) : ChangeOfWeight.UnipotentCoordinates.PositiveRoot L.m → B := fun q => algebraMap O B (p.2 e q)

def gaussInverseUnitriangularBlockMatrix (p : Pt L s S) : Matrix (PositiveRootVariables L S) (PositiveRootVariables L S) B := RootBlockMatrix fun e => (UnitriangularOfCoords (pointCoordinatesIn p e))⁻¹

def gaussUnitriangularBlockMatrixAtPoint (p : Pt L s S) : Matrix (PositiveRootVariables L S) (PositiveRootVariables L S) B := RootBlockMatrix fun e => UnitriangularOfCoords (pointCoordinatesIn p e)

theorem hgen_eq_zero_of_fst_ne (W : S → Matrix (Fin L.m) (Fin L.m) B) {v w : PositiveRootVariables L S} (h : v.1 ≠ w.1) : RootBlockMatrix W v w = 0 := by
  simp [RootBlockMatrix, h]

theorem hgen_mul_apply [Fintype (PositiveRootVariables L S)] (W : S → Matrix (Fin L.m) (Fin L.m) B) (G : Matrix (PositiveRootVariables L S) (PositiveRootVariables L S) B)
    (e : S) {i j : Fin L.m} (hij : i < j) (u : PositiveRootVariables L S) :
    (RootBlockMatrix W * G) (e, ⟨(i, j), hij⟩) u = ∑ k : Fin L.m, if h : k < j then W e i k * G (e, ⟨(k, j), h⟩) u else 0 := by
  rw [mul_apply, sum_root e j]
  · refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs with h
    · simp [RootBlockMatrix]
    · rfl
  · intro v' hv'
    by_contra hc
    apply hv'
    have : ¬ ((e, (⟨(i, j), hij⟩ : ChangeOfWeight.UnipotentCoordinates.PositiveRoot L.m)).1 = v'.1 ∧
        (e, (⟨(i, j), hij⟩ : ChangeOfWeight.UnipotentCoordinates.PositiveRoot L.m)).2.1.2 = v'.2.1.2) := fun h => hc ⟨h.1.symm, h.2.symm⟩
    simp only [RootBlockMatrix, of_apply, if_neg this, zero_mul]

theorem hgen_mul_hgen_eq_one [LinearOrder (PositiveRootVariables L S)] [Fintype (PositiveRootVariables L S)] (W W' : S → Matrix (Fin L.m) (Fin L.m) B) (h1 : ∀ e, W e * W' e = 1)
    (hu : ∀ e, (W' e).IsUpperTriangular) : RootBlockMatrix W * RootBlockMatrix W' = 1 := by
  ext v u
  obtain ⟨e, ⟨⟨i, j⟩, hij⟩⟩ := v
  rw [hgen_mul_apply W _ e hij]
  by_cases hc : e = u.1 ∧ j = u.2.1.2
  · obtain ⟨u1, ⟨⟨a, j'⟩, hau⟩⟩ := u
    obtain ⟨rfl, rfl⟩ := hc
    have e1 : ∀ k, (if h : k < j then W e i k * RootBlockMatrix W' (e, ⟨(k, j), h⟩) (e, ⟨(a, j), hau⟩) else 0) =
        if k < j then W e i k * W' e k a else 0 := fun k => by
      split_ifs <;> simp [RootBlockMatrix]
    simp only [e1]
    rw [sum_lt_mul (hu e) hau, h1 e]
    by_cases hia : i = a
    · subst hia; simp
    · rw [one_apply_ne hia, one_apply_ne]
      intro h; apply hia
      have := congrArg (fun x : PositiveRootVariables L S => x.2.1.1) h
      exact this
  · rw [Finset.sum_eq_zero, one_apply_ne]
    · intro h; apply hc; subst h; exact ⟨rfl, rfl⟩
    · intro k _
      split_ifs with h
      · have : ¬ ((e, (⟨(k, j), h⟩ : ChangeOfWeight.UnipotentCoordinates.PositiveRoot L.m)).1 = u.1 ∧
            (e, (⟨(k, j), h⟩ : ChangeOfWeight.UnipotentCoordinates.PositiveRoot L.m)).2.1.2 = u.2.1.2) := hc
        simp only [RootBlockMatrix, of_apply, if_neg this, mul_zero]
      · rfl

theorem hg_inv [LinearOrder (PositiveRootVariables L S)] [Fintype (PositiveRootVariables L S)] (p : Pt L s S) : gaussInverseUnitriangularBlockMatrix (B := B) p * gaussUnitriangularBlockMatrixAtPoint p = 1 ∧ gaussUnitriangularBlockMatrixAtPoint (B := B) p * gaussInverseUnitriangularBlockMatrix p = 1 :=
  ⟨hgen_mul_hgen_eq_one _ _ (fun e => uni_inv_mul (isUni_unitriangularOfCoords _)) (fun e => (isUni_unitriangularOfCoords _).1),
    hgen_mul_hgen_eq_one _ _ (fun e => uni_mul_inv (isUni_unitriangularOfCoords _)) (fun e => (uni_inv (isUni_unitriangularOfCoords _)).1)⟩

def PolynomialUnipotentMatrix (e : S) : Matrix (Fin L.m) (Fin L.m) (MvPolynomial (PositiveRootVariables L S) B) :=
  UnitriangularOfCoords fun q => MvPolynomial.X (e, q)

theorem eval_polynomialUnipotentMatrix (p : Pt L s S) (e : S) :
    (MvPolynomial.eval fun w : PositiveRootVariables L S => algebraMap O B (p.2 w.1 w.2)).mapMatrix (PolynomialUnipotentMatrix e) = UnitriangularOfCoords (pointCoordinatesIn p e) := by
  rw [PolynomialUnipotentMatrix, map_unitriangularOfCoords_comp]
  congr 1
  funext q
  simp [pointCoordinatesIn]

theorem hg_poly (v w : PositiveRootVariables L S) : IsPolynomialOnCosets L s S (fun p => gaussInverseUnitriangularBlockMatrix (B := B) p v w) ∧ IsPolynomialOnCosets L s S fun p => gaussUnitriangularBlockMatrixAtPoint (B := B) p v w := by
  constructor
  · intro c
    refine ⟨if v.1 = w.1 ∧ v.2.1.2 = w.2.1.2 then (PolynomialUnipotentMatrix v.1)⁻¹ v.2.1.1 w.2.1.1 else 0, fun p _ => ?_⟩
    simp only [gaussInverseUnitriangularBlockMatrix, RootBlockMatrix, of_apply]
    split_ifs
    · have := congrFun (congrFun (map_inv_uni
        (MvPolynomial.eval fun w : PositiveRootVariables L S => algebraMap O B (p.2 w.1 w.2)) (isUni_unitriangularOfCoords (fun q => MvPolynomial.X (v.1, q)))) v.2.1.1) w.2.1.1
      rw [← PolynomialUnipotentMatrix, eval_polynomialUnipotentMatrix] at this
      exact this.symm
    · simp
  · intro c
    refine ⟨if v.1 = w.1 ∧ v.2.1.2 = w.2.1.2 then PolynomialUnipotentMatrix v.1 v.2.1.1 w.2.1.1 else 0, fun p _ => ?_⟩
    simp only [gaussUnitriangularBlockMatrixAtPoint, RootBlockMatrix, of_apply]
    split_ifs
    · have := congrFun (congrFun (eval_polynomialUnipotentMatrix (B := B) p v.1) v.2.1.1) w.2.1.1
      exact this.symm
    · simp
end

end PhiModuleTheory.O.UnipotentInverseDerivation
end
end
section

noncomputable section
namespace PhiModuleTheory.O.UnipotentInverseDerivation
open ChangeOfWeight Matrix ChangeOfWeight.IwahoriLUDecomposition ChangeOfWeight.LowerUpperIntegrality ChangeOfWeight.GoodLowerTriangular ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries ChangeOfWeight.RestrictedSeriesDerivative PhiModuleTheory.D PhiModuleTheory.O PhiModuleTheory.O.OffsetWeightedBounds

section
variable {F : Type} [Field F] {O : Subring F} [IsLocalRing O] {L : LocalDataAtP O} {s : ℕ} {S : Finset L.Emb}
  {A : Type} [CommRing A] {ϖ : A} {B : Type} [CommRing B] [Algebra A B] [Algebra O B]
  [LinearOrder (PositiveRootVariables L S)] [Fintype (PositiveRootVariables L S)] [IsAdicComplete (Ideal.span {algebraMap A B ϖ}) B]

def FrameDerivation (p : Pt L s S) (u : PositiveRootVariables L S) :
    Derivation B (RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S)) (RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S)) :=
  ∑ w, gaussUnitriangularBlockMatrixAtPoint (B := B) p w u • pdR (Ideal.span {algebraMap A B ϖ}) w

theorem evalRestrictedAtPoint_dsum (p p' : Pt L s S) (u : PositiveRootVariables L S) (f : RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S)) :
    evalRestrictedAtPoint (ϖ := ϖ) p' (FrameDerivation p u f) = ∑ w, gaussUnitriangularBlockMatrixAtPoint (B := B) p w u * evalRestrictedAtPoint (ϖ := ϖ) p' (pdR _ w f) := by
  have h := congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := B))
    (fun w => gaussUnitriangularBlockMatrixAtPoint (B := B) p w u • pdR (Ideal.span {algebraMap A B ϖ}) w) Finset.univ) f
  simp only [Derivation.coeFnAddMonoidHom_apply, Finset.sum_apply] at h
  rw [FrameDerivation, h, map_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Derivation.smul_apply, Algebra.smul_def, map_mul, evalRestrictedAtPoint_algebraMap]

def jMat {β : Type} [Fintype β] [DecidableEq β] {R : L.IntegralMatrix₂ → Matrix β β B} {𝔪 : Ideal A}
    (ch : L.IntegralMatrix₂ → Cos L s → Cos L s × (PositiveRootVariables L S → RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S)))
    (_hF : FHyp L s S ϖ 𝔪 R ch) (γ : L.IntegralMatrix₂) (p : Pt L s S) : Matrix (PositiveRootVariables L S) (PositiveRootVariables L S) B :=
  Matrix.of fun x y => evP L s S ϖ (jac (Ideal.span {algebraMap A B ϖ}) (ch γ p.1).2 x y) p

theorem evalRestrictedAtPoint_secondMatrix {β : Type} [Fintype β] [DecidableEq β] {R : L.IntegralMatrix₂ → Matrix β β B} {𝔪 : Ideal A}
    {ch : L.IntegralMatrix₂ → Cos L s → Cos L s × (PositiveRootVariables L S → RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S))}
    (hF : FHyp L s S ϖ 𝔪 R ch) (γ : L.IntegralMatrix₂) (p : Pt L s S) (u v : PositiveRootVariables L S) :
    evalRestrictedAtPoint (ϖ := ϖ) p (FrameDerivation p u ((ch γ p.1).2 v)) = (jMat ch hF γ p * gaussUnitriangularBlockMatrixAtPoint (B := B) p : Matrix (PositiveRootVariables L S) (PositiveRootVariables L S) B) v u := by
  rw [evalRestrictedAtPoint_dsum, mul_apply]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [mul_comm]; rfl

theorem evalRestrictedAtPoint_firstMatrix (p : Pt L s S) (u v : PositiveRootVariables L S) :
    evalRestrictedAtPoint (ϖ := ϖ) p (FrameDerivation p u (identityCoordinates v)) = gaussUnitriangularBlockMatrixAtPoint (B := B) p v u := by
  rw [evalRestrictedAtPoint_dsum]
  simp only [pdR_idc_eq_ite, apply_ite (evalRestrictedAtPoint (ϖ := ϖ) p), map_one, map_zero, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]; simp
end

end PhiModuleTheory.O.UnipotentInverseDerivation
end
end
section

noncomputable section
namespace PhiModuleTheory.O.UnipotentInverseDerivation
open ChangeOfWeight Matrix ChangeOfWeight.IwahoriLUDecomposition ChangeOfWeight.LowerUpperIntegrality ChangeOfWeight.GoodLowerTriangular ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries ChangeOfWeight.RestrictedSeriesDerivative PhiModuleTheory.D PhiModuleTheory.O PhiModuleTheory.O.OffsetWeightedBounds

section
variable {F : Type} [Field F] {O : Subring F} [IsLocalRing O] {L : LocalDataAtP O} {s : ℕ} {S : Finset L.Emb}
  {A : Type} [CommRing A] {ϖ : A} {B : Type} [CommRing B] [Algebra A B] [Algebra O B]
  [LinearOrder (PositiveRootVariables L S)] [Fintype (PositiveRootVariables L S)] [IsAdicComplete (Ideal.span {algebraMap A B ϖ}) B]
  {β : Type} [Fintype β] [DecidableEq β] {R : L.IntegralMatrix₂ → Matrix β β B} {𝔪 : Ideal A}
  {ch : L.IntegralMatrix₂ → Cos L s → Cos L s × (PositiveRootVariables L S → RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S))}

theorem row_eq (hF : FHyp L s S ϖ 𝔪 R ch) {γ : L.IntegralMatrix₂} (hγ : γ ∈ L.IwahoriTorusMonoid) (p : Pt L s S) (e : S) (u : PositiveRootVariables L S)
    {i j : Fin L.m} (hij : i < j) :
    ∑ k, (if h : i < k then embeddedUniformizer e ^ (s * ((k : ℕ) - i)) *
        (gaussInverseUnitriangularBlockMatrix (B := B) (ptAct γ p) * jMat ch hF γ p * gaussUnitriangularBlockMatrixAtPoint (B := B) p) (e, ⟨(i, k), h⟩) u else 0) *
      (algebraMap O B).mapMatrix (integralLowerFactor γ p e) k j =
    ∑ k, (algebraMap O B).mapMatrix (integralLowerFactor γ p e) i k *
      (if h : k < j then embeddedUniformizer e ^ (s * ((j : ℕ) - k)) * (1 : Matrix (PositiveRootVariables L S) (PositiveRootVariables L S) B) (e, ⟨(k, j), h⟩) u else 0) := by
  obtain ⟨db, hdb, h1, h2⟩ := pt_eq hF hγ p e (FrameDerivation p u)
  have hY := uni_map' (algebraMap O B) (isUni_umat (L.τ e L.ϖp) s ((ptAct γ p).2 e))
  have hX := uni_map' (algebraMap O B) (isUni_umat (L.τ e L.ϖp) s (p.2 e))
  have h4 := congrFun (congrFun (theta_eq hY hX h1 h2) i) j
  rw [Matrix.add_apply, hdb i j hij, add_zero, mul_apply, mul_apply] at h4
  rw [map_scaledUnipotentMatrix, map_scaledUnipotentMatrix, show (algebraMap O B) (L.τ e L.ϖp) = embeddedUniformizer e from rfl] at h4
  refine Eq.trans ?_ (h4.trans ?_)
  · refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    rw [inv_em]
    split_ifs with hik
    · congr 1
      rw [Matrix.mul_assoc, gaussInverseUnitriangularBlockMatrix, hgen_mul_apply _ _ e hik]
      refine Finset.sum_congr rfl fun k' _ => ?_
      split_ifs
      · rw [evalRestrictedAtPoint_secondMatrix hF γ p u]; rfl
      · rfl
    · rfl
  · refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    rw [inv_em]
    split_ifs with hkj
    · congr 1
      rw [← (hg_inv (B := B) p).1, gaussInverseUnitriangularBlockMatrix, hgen_mul_apply _ _ e hkj]
      refine Finset.sum_congr rfl fun k' _ => ?_
      split_ifs
      · rw [evalRestrictedAtPoint_firstMatrix p u]; rfl
      · rfl
    · rfl
end

end PhiModuleTheory.O.UnipotentInverseDerivation
end
end
section

noncomputable section
namespace PhiModuleTheory.O.UnipotentInverseDerivation
open ChangeOfWeight Matrix ChangeOfWeight.IwahoriLUDecomposition ChangeOfWeight.LowerUpperIntegrality ChangeOfWeight.GoodLowerTriangular ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries ChangeOfWeight.RestrictedSeriesDerivative PhiModuleTheory.D PhiModuleTheory.O PhiModuleTheory.O.OffsetWeightedBounds

section
variable {F : Type} [Field F] {O : Subring F} [IsLocalRing O] {L : LocalDataAtP O} {s : ℕ} {S : Finset L.Emb}
  {A : Type} [CommRing A] {ϖ : A} {B : Type} [CommRing B] [IsDomain B] [Algebra A B] [Algebra O B]
  [LinearOrder (PositiveRootVariables L S)] [Fintype (PositiveRootVariables L S)] [IsAdicComplete (Ideal.span {algebraMap A B ϖ}) B]
  {β : Type} [Fintype β] [DecidableEq β] {R : L.IntegralMatrix₂ → Matrix β β B} {𝔪 : Ideal A}
  {ch : L.IntegralMatrix₂ → Cos L s → Cos L s × (PositiveRootVariables L S → RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S))}

def aMat (hF : FHyp L s S ϖ 𝔪 R ch) (γ : L.IntegralMatrix₂) (p : Pt L s S) : Matrix (PositiveRootVariables L S) (PositiveRootVariables L S) B :=
  gaussInverseUnitriangularBlockMatrix (B := B) (ptAct γ p) * jMat ch hF γ p * gaussUnitriangularBlockMatrixAtPoint (B := B) p

def scaledRowMatrix (hF : FHyp L s S ϖ 𝔪 R ch) (γ : L.IntegralMatrix₂) (p : Pt L s S) (e : S) (u : PositiveRootVariables L S) :
    Matrix (Fin L.m) (Fin L.m) B :=
  of fun i k => if h : i < k then embeddedUniformizer e ^ (s * ((k : ℕ) - i)) * aMat hF γ p (e, ⟨(i, k), h⟩) u else 0

def exMat (e : S) (u : PositiveRootVariables L S) : Matrix (Fin L.m) (Fin L.m) B :=
  of fun k j => if h : k < j then embeddedUniformizer e ^ (s * ((j : ℕ) - k)) * (1 : Matrix (PositiveRootVariables L S) (PositiveRootVariables L S) B) (e, ⟨(k, j), h⟩) u
    else 0

variable (hF : FHyp L s S ϖ 𝔪 R ch) (hinj : Function.Injective (algebraMap O B)) {γ : L.IntegralMatrix₂} (hγ : γ ∈ L.IwahoriTorusMonoid)
  (p : Pt L s S)
include hF hinj hγ

theorem embeddedUniformizer_ne_zero (e : S) : embeddedUniformizer (B := B) e ≠ 0 := fun h =>
  hF.hyp.hτ e (hinj (by rw [map_zero]; exact h))

theorem b_low (e : S) : ∀ k j, k < j → (algebraMap O B).mapMatrix (integralLowerFactor γ p e) k j = 0 := fun k j h => by
  simp [lo_up hF.hyp hγ p e h]

theorem b_diag (e : S) : ∀ j, (algebraMap O B).mapMatrix (integralLowerFactor γ p e) j j ≠ 0 := fun j h => by
  apply lo_diag_ne hF.hyp hγ p e j
  apply hinj
  rw [map_zero]; exact h

theorem hrow (e : S) (u : PositiveRootVariables L S) : ∀ i j, i < j →
    ∑ k, scaledRowMatrix hF γ p e u i k * (algebraMap O B).mapMatrix (integralLowerFactor γ p e) k j =
      ∑ k, (algebraMap O B).mapMatrix (integralLowerFactor γ p e) i k * exMat (s := s) e u k j :=
  fun _ _ h => row_eq hF hγ p e u h

theorem pt_off (v u : PositiveRootVariables L S) (h : v.1 ≠ u.1) : aMat hF γ p v u = 0 := by
  obtain ⟨e, ⟨⟨i, k⟩, hik⟩⟩ := v
  have hE : exMat (s := s) (B := B) e u = 0 := by
    ext k' j'
    simp only [exMat, of_apply, Matrix.zero_apply]
    split_ifs with hkj
    · rw [one_apply_ne, mul_zero]
      intro h'; exact h (by rw [← h'])
    · rfl
  have := tri_off (b_low hF hinj hγ p e) (b_diag hF hinj hγ p e) (hrow hF hinj hγ p e u) hE i k hik
  simp only [scaledRowMatrix, of_apply, dif_pos hik] at this
  exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero _ (embeddedUniformizer_ne_zero hF hinj hγ e))

theorem pt_on (e : S) {a c : Fin L.m} (hac : a < c) :
    (∀ i k : Fin L.m, i < k → (c : ℕ) - a ≤ (k : ℕ) - i → (i, k) ≠ (a, c) →
      scaledRowMatrix hF γ p e (e, ⟨(a, c), hac⟩) i k = 0) ∧
    scaledRowMatrix hF γ p e (e, ⟨(a, c), hac⟩) a c * (algebraMap O B).mapMatrix (integralLowerFactor γ p e) c c =
      (algebraMap O B).mapMatrix (integralLowerFactor γ p e) a a * exMat (s := s) e (e, ⟨(a, c), hac⟩) a c := by
  refine tri_on (b_low hF hinj hγ p e) (b_diag hF hinj hγ p e) (hrow hF hinj hγ p e _) hac fun k j hz => ?_
  simp only [exMat, of_apply] at hz
  split_ifs at hz with hkj
  · rw [Matrix.one_apply] at hz
    split_ifs at hz with hq
    · have h1 : ((k, j) : Fin L.m × Fin L.m) = (a, c) := congrArg (fun x : PositiveRootVariables L S => x.2.1) hq
      exact Prod.mk.inj h1
    · simp at hz
  · simp at hz

theorem pt_low (v u : PositiveRootVariables L S) (hvu : v ≠ u) (hw : ¬ wv L S v < wv L S u) : aMat hF γ p v u = 0 := by
  by_cases h : v.1 = u.1
  · obtain ⟨e, ⟨⟨i, k⟩, hik⟩⟩ := v
    obtain ⟨e', ⟨⟨a, c⟩, hac⟩⟩ := u
    simp only at h
    subst h
    have := (pt_on hF hinj hγ p e hac).1 i k hik (not_lt.mp hw)
      (fun h => hvu (by simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rfl))
    simp only [scaledRowMatrix, of_apply, dif_pos hik] at this
    exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero _ (embeddedUniformizer_ne_zero hF hinj hγ e))
  · exact pt_off hF hinj hγ p v u h

theorem pt_diag (e : S) {a c : Fin L.m} (hac : a < c) :
    aMat hF γ p (e, ⟨(a, c), hac⟩) (e, ⟨(a, c), hac⟩) * (algebraMap O B).mapMatrix (integralLowerFactor γ p e) c c =
      (algebraMap O B).mapMatrix (integralLowerFactor γ p e) a a := by
  have := (pt_on hF hinj hγ p e hac).2
  simp only [scaledRowMatrix, exMat, of_apply, dif_pos hac, one_apply_eq, mul_one] at this
  apply mul_left_cancel₀ (pow_ne_zero (s * ((c : ℕ) - a)) (embeddedUniformizer_ne_zero hF hinj hγ e))
  rw [← mul_assoc, this, mul_comm]
end

end PhiModuleTheory.O.UnipotentInverseDerivation
end
end
section

noncomputable section
namespace PhiModuleTheory.O.UnipotentInverseDerivation
open ChangeOfWeight Matrix ChangeOfWeight.IwahoriLUDecomposition ChangeOfWeight.LowerUpperIntegrality ChangeOfWeight.GoodLowerTriangular ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.LoFn PhiModuleTheory.D PhiModuleTheory.O PhiModuleTheory.O.UniformizerExponentSign PhiModuleTheory.O.DiagonalExponent PhiModuleTheory.O.TwistedExponentWeight

section
variable {F : Type} [Field F] {O : Subring F} [IsLocalRing O] {L : LocalDataAtP O} {s : ℕ} {S : Finset L.Emb}
  {B : Type} [CommRing B] [Algebra O B]

theorem lo_diag_up (hh : Hyp L s) (hU : LowUp L s S) {γ : L.IntegralMatrix₂} (hγ : γ ∈ L.IwahoriTorusMonoid) (p : Pt L s S) (e : S)
    (j : Fin L.m) : integralLowerFactor γ p e j j = (upt γ p (e, j) : O) * (L.τ e L.ϖp) ^ (kDiag γ p e j) := by
  obtain ⟨u, k, hk⟩ := hU γ hγ p e j
  have h1 : upt γ p (e, j) = u := by
    show upart (L.τ e L.ϖp) (lowB γ p e j j) = u
    rw [hk]; exact upart_eq (embedding_uniformizer_ne_zero hh e) (hh.hτu e) u k
  have h2 : kDiag γ p e j = k := by
    show uniformizerExponent (L.τ e L.ϖp) (lowB γ p e j j) = k
    rw [hk]; exact uniformizerExponent_eq (embedding_uniformizer_ne_zero hh e) (hh.hτu e) u k
  apply Subtype.ext
  rw [lo_diag_val hh hγ p e j, hk, h1, h2]
  push_cast; rfl

theorem rootWeight_rev (e : S) {a c : Fin L.m} (hac : a < c) (q : S × Fin L.m) :
    rtW L S (e, ⟨(a, c), hac⟩) q.1 q.2.rev =
      (if q = (e, a) then 1 else 0) - (if q = (e, c) then 1 else 0) := by
  obtain ⟨q1, q2⟩ := q
  by_cases h : q1 = e
  · subst h
    simp [rtW, Fin.rev_inj]
  · have h' : (q1 : L.Emb) ≠ (e : L.Emb) := fun h'' => h (Subtype.ext h'')
    simp [rtW, h, h']

theorem kap_diag (e : S) {a c : Fin L.m} (hac : a < c) (U : S × Fin L.m → Oˣ) :
    ((kapPow (A := B) fun q : S × Fin L.m => rtW L S (e, ⟨(a, c), hac⟩) q.1 q.2.rev) U : B) *
      algebraMap O B (U (e, c)) = algebraMap O B (U (e, a)) := by
  have hne : (e, a) ≠ (e, c) := fun h => (ne_of_lt hac) (Prod.mk.inj h).2
  have key : (kapPow (A := B) fun q : S × Fin L.m => rtW L S (e, ⟨(a, c), hac⟩) q.1 q.2.rev) U *
      Units.map (algebraMap O B).toMonoidHom (U (e, c)) = Units.map (algebraMap O B).toMonoidHom (U (e, a)) := by
    simp only [kapPow, MonoidHom.coe_mk, OneHom.coe_mk, rootWeight_rev e hac]
    have hq : ∀ q : S × Fin L.m, Units.map (algebraMap O B).toMonoidHom (U q) ^
        ((if q = (e, a) then (1 : ℤ) else 0) - (if q = (e, c) then 1 else 0)) =
        (if q = (e, a) then Units.map (algebraMap O B).toMonoidHom (U q) else 1) *
          (if q = (e, c) then (Units.map (algebraMap O B).toMonoidHom (U q))⁻¹ else 1) := fun q => by
      split_ifs with h1 h2 <;> simp
    simp only [hq, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, if_true]
    simp
  have := congrArg (fun x : Bˣ => (x : B)) key
  simpa using this

theorem tw_diag (hh : Hyp L s) (hU : LowUp L s S) {γ : L.IntegralMatrix₂} (hγ : γ ∈ L.IwahoriTorusMonoid) (p : Pt L s S) (e : S)
    {a c : Fin L.m} (hac : a < c) :
    twW L s S B 0 (rtW L S (e, ⟨(a, c), hac⟩)) γ p * (algebraMap O B).mapMatrix (integralLowerFactor γ p e) c c =
      (algebraMap O B).mapMatrix (integralLowerFactor γ p e) a a := by
  have hex : ∀ e', twExp 0 (rtW L S (e, ⟨(a, c), hac⟩)) γ p e' =
      if e' = e then (kDiag γ p e a : ℤ) - kDiag γ p e c else 0 := fun e' => by
    unfold twExp
    have h := fun k : Fin L.m => rootWeight_rev (L := L) e hac (e', k)
    simp only at h
    simp only [Pi.zero_apply, sub_zero, h]
    split_ifs with he
    · subst he
      simp only [Prod.mk.injEq, true_and, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rfl
    · simp [he]
  have hle : kDiag γ p e c ≤ kDiag γ p e a := kDiag_anti hh hU hγ p e (le_of_lt hac)
  have hprod : ∏ e' : S, algebraMap O B (L.τ e' L.ϖp) ^ (twExp 0 (rtW L S (e, ⟨(a, c), hac⟩)) γ p e').toNat =
      algebraMap O B (L.τ e L.ϖp) ^ (kDiag γ p e a - kDiag γ p e c) := by
    rw [Finset.prod_eq_single e]
    · rw [hex e, if_pos rfl]; congr 1; omega
    · intro e' _ he; rw [hex e', if_neg he]; simp
    · intro h; exact absurd (Finset.mem_univ e) h
  rw [twistedWeight_eq_kappaPow, hprod]
  simp only [RingHom.mapMatrix_apply, map_apply]
  rw [lo_diag_up hh hU hγ p e c, lo_diag_up hh hU hγ p e a, map_mul, map_mul, map_pow, map_pow]
  have hk := kap_diag (B := B) e hac (upt γ p)
  calc _ = ((kapPow (A := B) fun q : S × Fin L.m => rtW L S (e, ⟨(a, c), hac⟩) q.1 q.2.rev) (upt γ p) : B) *
        algebraMap O B (upt γ p (e, c)) * (algebraMap O B (L.τ e L.ϖp) ^ (kDiag γ p e a - kDiag γ p e c) *
          algebraMap O B (L.τ e L.ϖp) ^ kDiag γ p e c) := by ring
    _ = _ := by rw [hk, ← pow_add, Nat.sub_add_cancel hle]
end

end PhiModuleTheory.O.UnipotentInverseDerivation
end
end
section

noncomputable section
namespace PhiModuleTheory.O
open ChangeOfWeight Matrix ChangeOfWeight.UnipotentCoordinates PhiModuleTheory.D PhiModuleTheory.O.UnipotentInverseDerivation

theorem jGauge : JGauge := by
  intro F _ O _ L s S D _ _ A _ ϖ 𝔪 B _ _ _ _ β _ _ R g ch hD hdom hinj hU
  have := hdom
  refine ⟨fun p => gaussInverseUnitriangularBlockMatrix (B := B) p, fun p => gaussUnitriangularBlockMatrixAtPoint (B := B) p, fun v w => hg_poly v w, fun p => hg_inv p,
    fun p v w h => ⟨hgen_eq_zero_of_fst_ne _ h, hgen_eq_zero_of_fst_ne _ h⟩, fun γ hγ p v w => ⟨fun hvw hw => ?_, ?_⟩⟩
  · exact pt_low hD.base hinj hγ p v w hvw hw
  · obtain ⟨e, ⟨⟨a, c⟩, hac⟩⟩ := v
    have h1 := pt_diag hD.base hinj hγ p e hac
    have h2 := tw_diag (B := B) hD.base.hyp hU hγ p e hac
    exact mul_right_cancel₀ (b_diag hD.base hinj hγ p e c) (h1.trans h2.symm)

end PhiModuleTheory.O
end
end
section

noncomputable section
namespace PhiModuleTheory.O
namespace FrameChangeMatrices
open ChangeOfWeight ChangeOfWeight.TateRestrictedSeries PhiModuleTheory.D

section
variable {B : Type} [CommRing B] (I : Ideal B)

theorem nsum_eq_of_isLimSum [IsAdicComplete I B] {X : Type} {g : X → B} {x : B} (h : IsLimSum I g x) :
    adicSum₂ I g = x :=
  nsum_eq_of_isNull_of_isLimSum (PhiModuleTheory.D.NullFamilyProducts.IsLimSum.null I h) h

theorem adicSum_mul_right₂ [IsAdicComplete I B] {X : Type} {g : X → B} (hg : IsNull I g) (c : B) :
    adicSum₂ I (fun j => g j * c) = adicSum₂ I g * c := by
  rw [mul_comm, ← nsum_mul_left_of_isNull hg c]
  exact congrArg _ (funext fun j => mul_comm _ _)

theorem nsum_prod_fintype [IsAdicComplete I B] {X κ : Type} [Fintype κ] (a : X × κ → B) (ha : IsNull I a) :
    adicSum₂ I a = ∑ k, adicSum₂ I (fun l => a (l, k)) := by
  rw [← PhiModuleTheory.D.NullFamilyProducts.nsum_nsum_cols_eq I ha, nsum_eq_sum_of_support_subset Finset.univ (fun k hk => absurd (Finset.mem_univ k) hk)]

theorem null_comp [IsAdicComplete I B] {X Y : Type} {A : X → B} (hA : IsNull I A) (T : X → Y → B)
    (hrow : ∀ x, {y | T x y ≠ 0}.Finite) :
    IsNull I (fun y => adicSum₂ I (fun x => A x * T x y)) := by
  intro N
  refine ((hA N).biUnion fun x _ => hrow x).subset fun y hy => ?_
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion] at hy ⊢
  by_contra hc
  push Not at hc
  refine hy (nsum_mem_pow (PhiModuleTheory.D.NullFamilyProducts.null_mul_right I hA _) fun x => ?_)
  by_cases hx : A x ∈ I ^ N
  · exact Ideal.mul_mem_right _ _ hx
  · rw [hc x hx, mul_zero]
    exact zero_mem _

theorem isNull_adicSum_finiteSupport_mul [IsAdicComplete I B] {X Y : Type} {A : X → B} (s : Finset X)
    (hA : ∀ x ∉ s, A x = 0) (T : X → Y → B) (hT : ∀ x, IsNull I (T x)) :
    IsNull I (fun y => adicSum₂ I (fun x => A x * T x y)) := by
  have e : (fun y => adicSum₂ I (fun x => A x * T x y)) = fun y => ∑ x ∈ s, A x * T x y := funext fun y =>
    nsum_eq_sum_of_support_subset s fun x hx => by rw [hA x hx, zero_mul]
  rw [e]
  intro N
  refine (s.finite_toSet.biUnion fun x _ => hT x N).subset fun y hy => ?_
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion] at hy ⊢
  by_contra hc
  push Not at hc
  exact hy (Ideal.sum_mem _ fun x hx => Ideal.mul_mem_left _ _ (by simpa using hc x hx))
end
end FrameChangeMatrices
end PhiModuleTheory.O
end
end
section

noncomputable section
namespace PhiModuleTheory.O
namespace FrameChangeMatrices
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries PhiModuleTheory.D

section
variable {A : Type} [CommRing A] (ϖ : A) {B : Type} [CommRing B] [Algebra A B]
  [IsAdicComplete (Ideal.span {algebraMap A B ϖ}) B]

theorem rows_comp {J P κ κ' : Type} [Fintype κ] (ev : J → P → B) (a : P → P) {Af : J × κ → B}
    {g : P → κ → B} (hA : Rows ϖ ev g Af) (T : J × κ → J × κ' → B) (V : P → κ' → κ → B)
    (hT : ∀ p Lk k'', IsLimSum (Ideal.span {algebraMap A B ϖ}) (fun l => T Lk (l, k'') * ev l p)
      (V p k'' Lk.2 * ev Lk.1 (a p)))
    (hC : IsNull (Ideal.span {algebraMap A B ϖ})
      (fun J' => adicSum₂ (Ideal.span {algebraMap A B ϖ}) (fun Lk => Af Lk * T Lk J'))) :
    Rows ϖ ev (fun p k'' => ∑ k, V p k'' k * g (a p) k)
      (fun J' => adicSum₂ (Ideal.span {algebraMap A B ϖ}) (fun Lk => Af Lk * T Lk J')) := by
  set I := Ideal.span {algebraMap A B ϖ}
  refine ⟨hC, fun p k'' => ?_⟩
  have h2 : IsNull I (fun q : (J × κ) × J => Af q.1 * (T q.1 (q.2, k'') * ev q.2 p)) :=
    PhiModuleTheory.D.NullFamilyProducts.prod_null I hA.1 fun Lk => PhiModuleTheory.D.NullFamilyProducts.IsLimSum.null I (hT p Lk k'')
  have e1 : ∀ l, adicSum₂ I (fun Lk => Af Lk * T Lk (l, k'')) * ev l p =
      adicSum₂ I (fun Lk => Af Lk * (T Lk (l, k'') * ev l p)) := fun l => by
    rw [← adicSum_mul_right₂ I (PhiModuleTheory.D.NullFamilyProducts.null_mul_right I hA.1 _)]
    exact congrArg _ (funext fun Lk => by ring)
  have hnull : IsNull I (fun l => adicSum₂ I (fun Lk => Af Lk * T Lk (l, k'')) * ev l p) :=
    PhiModuleTheory.D.NullFamilyProducts.null_mul_right I (MonomialIdentityTheorem.null_sec hC k'') _
  refine MonomialIdentityTheorem.lim_congr (isLimSum_nsum hnull) (fun _ => rfl) ?_
  calc adicSum₂ I (fun l => adicSum₂ I (fun Lk => Af Lk * T Lk (l, k'')) * ev l p)
      = adicSum₂ I (fun l => adicSum₂ I (fun Lk => Af Lk * (T Lk (l, k'') * ev l p))) := congrArg _ (funext e1)
    _ = adicSum₂ I (fun Lk => adicSum₂ I (fun l => Af Lk * (T Lk (l, k'') * ev l p))) := by
      rw [PhiModuleTheory.D.NullFamilyProducts.nsum_nsum_cols_eq I h2, PhiModuleTheory.D.NullFamilyProducts.nsum_nsum_rows_eq I h2]
    _ = adicSum₂ I (fun Lk => Af Lk * (V p k'' Lk.2 * ev Lk.1 (a p))) := congrArg _ (funext fun Lk => by
      rw [nsum_mul_left_of_isNull (PhiModuleTheory.D.NullFamilyProducts.IsLimSum.null I (hT p Lk k'')), nsum_eq_of_isLimSum I (hT p Lk k'')])
    _ = ∑ k, adicSum₂ I (fun l => Af (l, k) * (V p k'' k * ev l (a p))) :=
      nsum_prod_fintype I _ (PhiModuleTheory.D.NullFamilyProducts.null_mul_right I hA.1 _)
    _ = ∑ k, V p k'' k * g (a p) k := Finset.sum_congr rfl fun k _ => by
      rw [← nsum_eq_of_isLimSum I (hA.2 (a p) k),
        ← nsum_mul_left_of_isNull (PhiModuleTheory.D.NullFamilyProducts.null_mul_right I (MonomialIdentityTheorem.null_sec hA.1 k) (fun l => ev l (a p)))]
      exact congrArg _ (funext fun l => by ring)
end

end FrameChangeMatrices
end PhiModuleTheory.O
end
end
