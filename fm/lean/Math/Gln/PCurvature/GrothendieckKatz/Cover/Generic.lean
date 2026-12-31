import Gln.PCurvature.GrothendieckKatz.Cover.Frames
import Gln.PCurvature.GrothendieckKatz.Cover.Quasicoherent
import Gln.PCurvature.GrothendieckKatz.Model.Affine
import Gln.PCurvature.GrothendieckKatz.Basic.Matrix
import Gln.PCurvature.GrothendieckKatz.Cover.Generic.Coordinates
import Gln.PCurvature.GrothendieckKatz.Cover.Generic.Fundamental

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Module
open scoped Matrix

namespace GrothendieckKatz

namespace Generic

variable {k : Type} [Field k] {X : Scheme.{0}} [X.Over (Spec (.of k))] [IsIntegral X]
  {E : X.Modules} {C : BundleConnection k E} {U₀ U : X.Opens} [Nonempty U₀] [Nonempty U]
  {hU₀ : IsAffineOpen U₀} {n : ℕ} {e : Basis (Fin n) Γ(X, U₀) Γ(E, U₀)} (he : IsFrame e)
  {A : Derivation k X.functionField X.functionField → Matrix (Fin n) (Fin n) X.functionField}
  (hA : IsGenericFibre ((C.onAffine U₀ hU₀).matrix e) A)

include hA

theorem algebraMap_matrix (hU : IsAffineOpen U) (h : U ≤ U₀) {D : Derivation k Γ(X, U) Γ(X, U)}
    {δ : Derivation k X.functionField X.functionField} (hδ : Extends D δ) (i j : Fin n) :
    algebraMap Γ(X, U) X.functionField ((C.onAffine U hU).matrix (frameBasis he h) D i j) =
      A δ i j := by
  obtain ⟨f, D₀, hf, hD₀, hAD₀⟩ := hA δ
  have := functionField_isFractionRing_of_isAffineOpen X U hU
  have hres := C.restrict U₀ U hU₀ hU h D₀ (X.presheaf.map (homOfLE h).op f • D) fun g => by
    apply IsFractionRing.injective Γ(X, U) X.functionField
    rw [Derivation.smul_apply, smul_eq_mul, map_mul, ← hδ]
    simp only [algebraMap_restrict]
    exact hD₀ g
  have hcoord := congrFun (congrArg (coord he) (hres (e j))) i
  rw [coord_restrict, LinearMap.map_smul, AddMonoidHom.smul_apply, coord_smul, algebraMap_restrict,
    coord_of_le he h, coord_of_le he le_rfl, frameBasis_self, ← frameBasis_apply he h] at hcoord
  exact mul_left_cancel₀ hf (hcoord.trans (hAD₀ i j))

theorem coord_nabla_of_le (hU : IsAffineOpen U) (h : U ≤ U₀) {D : Derivation k Γ(X, U) Γ(X, U)}
    {δ : Derivation k X.functionField X.functionField} (hδ : Extends D δ) (m : Γ(E, U)) :
    coord he ((C.onAffine U hU).nabla D m) = δ ∘ coord he m + A δ *ᵥ coord he m := by
  funext i
  simp only [Pi.add_apply, Function.comp_apply, Matrix.mulVec, dotProduct, coord_of_le he h,
    Connection.repr_nabla, map_add, map_sum, map_mul, algebraMap_matrix he hA hU h hδ, hδ _]

theorem exists_coord_nabla (hU : IsAffineOpen U) (D : Derivation k Γ(X, U) Γ(X, U)) :
    ∃ δ : Derivation k X.functionField X.functionField, Extends D δ ∧
      ∀ m, coord he ((C.onAffine U hU).nabla D m) = δ ∘ coord he m + A δ *ᵥ coord he m := by
  obtain ⟨f, hle, hmem⟩ :=
    hU.exists_basicOpen_le (V := U₀) ⟨genericPoint X, genericPoint_mem U₀⟩ (genericPoint_mem U)
  have : Nonempty (X.basicOpen f) := ⟨⟨_, hmem⟩⟩
  obtain ⟨D', hD'⟩ := exists_derivation_basicOpen hU f D
  obtain ⟨δ, hδ⟩ := exists_derivation_functionField (hU.basicOpen f) D'
  refine ⟨δ, fun g => ?_, fun m => ?_⟩
  · rw [← algebraMap_restrict (X.basicOpen_le f) g, hδ, hD', algebraMap_restrict]
  · rw [← coord_restrict he (X.basicOpen_le f) m,
      ← coord_nabla_of_le he hA (hU.basicOpen f) hle hδ,
      C.restrict U _ hU (hU.basicOpen f) (X.basicOpen_le f) D D' hD', coord_restrict]

variable {M : Type} [Field M] [Algebra k M] [Algebra X.functionField M]
  [IsScalarTower k X.functionField M] {Z : Matrix (Fin n) (Fin n) M}

def solutions [SheafOfModules.IsLocallyFree E] [SheafOfModules.IsFiniteType E]
    (hZ : IsFundamental A Z) (hgen : EntriesGenerate X.functionField Z) :
    GenericSolutions C M n where
  form U _ := AddMonoidHom.mk' (fun m => Z *ᵥ (algebraMap X.functionField M ∘ coord he m))
    fun m m' => by
      rw [← Matrix.mulVec_add]
      exact congrArg _ (funext fun i => by simp [coord_add])
  smul U _ f m i := by
    simp only [AddMonoidHom.mk'_apply, Matrix.mulVec, dotProduct, Function.comp_apply, coord_smul,
      map_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
  restrict U V _ _ h m := by simp only [AddMonoidHom.mk'_apply, coord_restrict]
  horizontal U _ hU D D' hD' m i := by
    have := functionField_isFractionRing_of_isAffineOpen X U hU
    obtain ⟨δ, hδ, hcoord⟩ := exists_coord_nabla he hA hU D
    obtain ⟨δ', hδ', hcoe⟩ := exists_extends_coe_eq hδ D' hD'
    simp only [AddMonoidHom.mk'_apply]
    rw [hcoord, ← hcoe, derivation_mulVec hZ hδ']
  frame x := by
    obtain ⟨V, n', e', hx, hV, he'⟩ := exists_frame E x
    have hne : Nonempty V := ⟨⟨x, hx⟩⟩
    obtain rfl := rank_eq he he'
    have hP := isUnit_det_coord he he'
    have hdet := hZ.1.mul (hP.map (algebraMap X.functionField M))
    rw [RingHom.map_det, ← Matrix.det_mul] at hdet
    exact ⟨V, hne, e', hx, hV, he', hdet.ne_zero, hgen.mul_map hP⟩

end Generic

variable {k : Type} [Field k] [CharZero k] {X : Scheme.{0}} [X.Over (Spec (.of k))]
  [Smooth (X ↘ Spec (.of k))] [IsIntegral X] {E : X.Modules} {C : BundleConnection k E}

open Generic in
theorem BundleConnection.ZeroPCurvatures.exists_genericSolutions [SheafOfModules.IsLocallyFree E]
    [SheafOfModules.IsFiniteType E] (h : C.ZeroPCurvatures) (hG : CoordinateForm) :
    ∃ (M : Type) (_ : Field M) (_ : Algebra X.functionField M) (n : ℕ),
      FiniteDimensional X.functionField M ∧ Nonempty (GenericSolutions C M n) := by
  obtain ⟨U, hU, n, e, _, hp⟩ := h
  have := smooth_sections k hU
  have := functionField_isFractionRing_of_isAffineOpen X U hU
  obtain ⟨Z, hZ⟩ := (((C.onAffine U hU).pCurvaturesIn_iff e _).1 hp).exists_fundamental
    X.functionField hG ((C.onAffine U hU).isConnection_matrix e)
  obtain ⟨A, hA⟩ := exists_isGenericFibre X.functionField ((C.onAffine U hU).matrix e)
  obtain ⟨M, _, _, _, _, Y, hM, hY, hgen⟩ := exists_entriesGenerate (hA.isFundamental hZ)
  exact ⟨M, inferInstance, inferInstance, n, hM, ⟨solutions (isFrame_of_basis hU e) hA hY hgen⟩⟩

end GrothendieckKatz
