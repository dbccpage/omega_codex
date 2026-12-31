import Gln.PCurvature.GrothendieckKatz.Basic.Derivations
import Gln.PCurvature.GrothendieckKatz.Cover.Frames
import Gln.PCurvature.GrothendieckKatz.Cover.PullbackFrame
import Gln.PCurvature.GrothendieckKatz.Model.Converse
import Gln.PCurvature.GrothendieckKatz.Basic.Matrix

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Module
open scoped Matrix

namespace GrothendieckKatz

private theorem exists_isUnit_det_submatrix {K : Type} [Field K] {n r : ℕ}
    {Q : Matrix (Fin r) (Fin n) K} {Z : Matrix (Fin n) (Fin r) K} (h : Q * Z = 1) :
    ∃ s : Fin r → Fin n, IsUnit (Z.submatrix s id).det := by
  have hspan : Submodule.span K (Set.range Z.row) = ⊤ := by
    rw [← range_vecMulLinear, LinearMap.range_eq_top]
    exact Matrix.vecMul_surjective_iff_exists_left_inverse.2 ⟨Q, h⟩
  have hrank : finrank K (Submodule.span K (Set.range Z.row)) = r := by
    rw [hspan, finrank_top, finrank_fin_fun]
  have hrows := Submodule.exists_fun_fin_finrank_span_eq K (Set.range Z.row)
  rw [hrank] at hrows
  obtain ⟨v, hv, -, hindep⟩ := hrows
  choose s hs using hv
  obtain rfl : (Z.submatrix s id).row = v := funext hs
  exact ⟨s, (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_rows_iff_isUnit.1 hindep)⟩

section Rings

variable {k S T M : Type} [Field k] [CommRing S] [CommRing T] [Field M] [Algebra k S] {n r : ℕ}
  {A : Derivation k S S → Matrix (Fin r) (Fin r) S} {Q : Matrix (Fin r) (Fin n) T}
  {Z : Matrix (Fin n) (Fin r) T}

variable (S T) in
private theorem exists_residueField_isAlgebraic [IsDomain S] [Algebra S T] [Algebra.IsIntegral S T]
    (h : Function.Injective (algebraMap S T)) : ∃ (P : Ideal T) (_ : P.IsPrime),
      FaithfulSMul S P.ResidueField ∧ Algebra.IsAlgebraic S P.ResidueField := by
  obtain ⟨P, -, hP, hunder⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (⊥ : Ideal S)
    (⊥ : Ideal T) (Ideal.comap_bot_le_of_injective _ h)
  refine ⟨P, hP, ?_, Algebra.IsIntegral.trans_isAlgebraic (R := S) (S := T ⧸ P)
    (A := P.ResidueField)⟩
  rw [faithfulSMul_iff_algebraMap_injective, injective_iff_map_eq_zero]
  intro s hs
  rw [IsScalarTower.algebraMap_apply S T, Ideal.algebraMap_residueField_eq_zero] at hs
  exact Ideal.mem_bot.1 (hunder.le hs)

section Tower

variable [Algebra k T] [Algebra k M] [Algebra S T] [Algebra S M] [Algebra T M]
  [IsScalarTower k S T] [IsScalarTower k T M] [IsScalarTower S T M] [Algebra.FormallyEtale S T]

private theorem extends_of_formallyEtale {D : Derivation k S S} {δ : Derivation k T T}
    {D' : Derivation k M M} (hδ : Extends D δ) (hD' : Extends D D') : Extends δ D' := by
  let d : Derivation k T M := D'.compAlgebraMap T - (Algebra.linearMap T M).compDer δ
  have hd (t : T) : d t = D' (algebraMap T M t) - algebraMap T M (δ t) := rfl
  have hzero (s : S) : d (algebraMap S T s) = 0 := by
    rw [hd, hδ s, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply, hD' s,
      sub_self]
  let d' : Derivation S T M := Derivation.mk'
    { toFun := d
      map_add' := d.map_add
      map_smul' := fun s t => by
        rw [Algebra.smul_def s t, d.leibniz, hzero, smul_zero, add_zero, algebraMap_smul,
          RingHom.id_apply] } d.leibniz
  intro t
  have ht : d' t = 0 := by
    rw [← d'.liftKaehlerDifferential_comp_D, Subsingleton.elim (KaehlerDifferential.D S T t) 0,
      map_zero]
  exact sub_eq_zero.1 ((hd t).symm.trans ht)

variable (M) in
private theorem exists_isFundamental_of_left_inverse (hQ : Q * Z = 1)
    (hZ : ∀ (D : Derivation k S S) (δ : Derivation k T T), Extends D δ →
      ∀ i j, δ (Z i j) = ∑ l, Z i l * algebraMap S T (A D l j)) :
    ∃ W : Matrix (Fin r) (Fin r) M, IsFundamental A W := by
  have hmap : Q.map (algebraMap T M) * Z.map (algebraMap T M) = 1 := by
    rw [← Matrix.map_mul, hQ, Matrix.map_one _ (map_zero _) (map_one _)]
  obtain ⟨s, hs⟩ := exists_isUnit_det_submatrix hmap
  refine ⟨_, hs, fun D D' hD' => ?_⟩
  obtain ⟨δ, hδ⟩ := exists_extension T D
  ext i j
  refine (extends_of_formallyEtale hδ hD' (Z (s i) j)).trans ?_
  simp only [hZ D δ hδ, map_sum, map_mul, Matrix.mul_apply, Matrix.submatrix_apply,
    Matrix.map_apply, id_eq, IsScalarTower.algebraMap_apply S T M]

end Tower

private theorem matrixPCurvaturesIn_of_finite_etale [CharZero k] [IsDomain S] [Algebra.Smooth k S]
    {f : S →+* T} (hfinite : f.Finite) (hetale : f.Etale) (hinj : Function.Injective f)
    (hA : IsConnection A) (hQ : Q * Z = 1)
    (hZ : ∀ (D : Derivation k S S) (δ : Derivation ℤ T T), (∀ s, δ (f s) = f (D s)) →
      ∀ i j, δ (Z i j) = ∑ l, Z i l * f (A D l j)) : MatrixPCurvaturesIn A {0} := by
  let _ : Algebra S T := f.toAlgebra
  let _ : Algebra k T := (f.comp (algebraMap k S)).toAlgebra
  have : IsScalarTower k S T := .of_algebraMap_eq' rfl
  have : Module.Finite S T := hfinite
  have : Algebra.Etale S T := hetale
  obtain ⟨P, _, _, _⟩ := exists_residueField_isAlgebraic S T hinj
  obtain ⟨W, hW⟩ := exists_isFundamental_of_left_inverse (A := A) P.ResidueField hQ
    fun D δ hδ => hZ D (δ.restrictScalars ℤ) hδ
  exact hW.matrixPCurvaturesIn hA

end Rings

private theorem evalPullback_eq_sum_repr {X Y : Scheme.{0}} {E : X.Modules} {π : Y ⟶ X}
    (ℓ : (Scheme.Modules.pullback π).obj E ⟶ structureModule Y) {U : X.Opens} {r : ℕ}
    (e : Basis (Fin r) Γ(X, U) Γ(E, U)) (m : Γ(E, U)) :
    evalPullback ℓ U m = ∑ j, evalPullback ℓ U (e j) * π.app U (e.repr m j) := by
  let ψ := (Scheme.Modules.pullbackPushforwardAdjunction π).homEquiv _ _ ℓ
  have hsum (v : Fin r → Γ(E, U)) : evalPullback ℓ U (∑ j, v j) = ∑ j, evalPullback ℓ U (v j) :=
    map_sum (Scheme.Modules.Hom.app ψ U).hom v Finset.univ
  have hsmul (a : Γ(X, U)) (v : Γ(E, U)) :
      evalPullback ℓ U (a • v) = π.app U a * evalPullback ℓ U v :=
    Scheme.Modules.Hom.app_smul ψ a v
  conv_lhs => rw [← e.sum_repr m, hsum]
  exact Finset.sum_congr rfl fun j _ => (hsmul _ _).trans (mul_comm _ _)

variable {k : Type} [Field k] [CharZero k] {X : Scheme.{0}} [X.Over (Spec (.of k))]
  [Smooth (X ↘ Spec (.of k))] [IsIntegral X] {E : X.Modules} {C : BundleConnection k E}

theorem BundleConnection.IsTrivialOn.zeroPCurvatures [SheafOfModules.IsLocallyFree E]
    [SheafOfModules.IsFiniteType E] {Y : Scheme.{0}} {π : Y ⟶ X} [IsFinite π] [Etale π]
    [Surjective π] (h : C.IsTrivialOn π) : C.ZeroPCurvatures := by
  obtain ⟨n, φ, hφ⟩ := h
  obtain ⟨U, r, e, hx, hU, he⟩ := exists_frame E (genericPoint X)
  obtain ⟨Q, hQ⟩ := he.exists_left_inverse φ
  have hne : Nonempty U := ⟨⟨_, hx⟩⟩
  have := smooth_sections k hU
  have := IsSchemeTheoreticallyDominant.of_isDominant π
  have hetale : (π.app U).hom.Etale := by
    rw [Scheme.Hom.app_eq_appLE]
    exact Etale.etale_appLE π hU (hU.preimage π) le_rfl
  refine ⟨U, hU, r, e, hne, ((C.onAffine U hU).pCurvaturesIn_iff e _).2 ?_⟩
  refine matrixPCurvaturesIn_of_finite_etale (π.finite_app U hU) hetale (π.app_injective U)
    ((C.onAffine U hU).isConnection_matrix e) hQ fun D δ hδ i j => ?_
  exact (hφ U hU D δ hδ (e j) i).symm.trans (evalPullback_eq_sum_repr _ e _)

end GrothendieckKatz
