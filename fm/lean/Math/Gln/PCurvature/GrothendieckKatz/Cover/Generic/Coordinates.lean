import Gln.PCurvature.GrothendieckKatz.Cover.Defs

noncomputable section

open AlgebraicGeometry CategoryTheory Module

namespace GrothendieckKatz.Generic

variable {X : Scheme.{0}} {E : X.Modules} {U₀ U V W : X.Opens} {n : ℕ}
  {e : Basis (Fin n) Γ(X, U₀) Γ(E, U₀)}

theorem restrict_restrict (h : V ≤ U) (h' : W ≤ V) (m : Γ(E, U)) :
    E.presheaf.map (homOfLE h').op (E.presheaf.map (homOfLE h).op m) =
      E.presheaf.map (homOfLE (h'.trans h)).op m := by
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

def frameBasis (he : IsFrame e) (h : U ≤ U₀) : Basis (Fin n) Γ(X, U) Γ(E, U) :=
  (he U h).choose

theorem frameBasis_apply (he : IsFrame e) (h : U ≤ U₀) (i : Fin n) :
    frameBasis he h i = E.presheaf.map (homOfLE h).op (e i) :=
  (he U h).choose_spec i

theorem frameBasis_self (he : IsFrame e) : frameBasis he le_rfl = e :=
  Basis.eq_of_apply_eq fun i => by simp [frameBasis_apply]

theorem repr_frameBasis_restrict (he : IsFrame e) (hU : U ≤ U₀) (h : V ≤ U) (m : Γ(E, U))
    (i : Fin n) : (frameBasis he (h.trans hU)).repr (E.presheaf.map (homOfLE h).op m) i =
      X.presheaf.map (homOfLE h).op ((frameBasis he hU).repr m i) := by
  have hm : E.presheaf.map (homOfLE h).op m = ∑ j,
      X.presheaf.map (homOfLE h).op ((frameBasis he hU).repr m j) •
        frameBasis he (h.trans hU) j := by
    conv_lhs => rw [← (frameBasis he hU).sum_repr m]
    simp only [map_sum, Scheme.Modules.map_smul, frameBasis_apply, restrict_restrict]
  rw [hm, Basis.repr_sum_self]

section Constants

variable {k : Type} [Field k] [X.Over (Spec (.of k))]

theorem restrict_algebraMap (h : V ≤ U) (c : k) :
    X.presheaf.map (homOfLE h).op (algebraMap k Γ(X, U) c) = algebraMap k Γ(X, V) c :=
  ConcreteCategory.congr_hom
    ((X ↘ Spec (.of k)).appLE_map (U := ⊤) (V := U) le_top (homOfLE h).op)
    ((Scheme.ΓSpecIso (.of k)).inv c)

theorem exists_derivation_basicOpen (hU : IsAffineOpen U) (f : Γ(X, U))
    (D : Derivation k Γ(X, U) Γ(X, U)) :
    ∃ D' : Derivation k Γ(X, X.basicOpen f) Γ(X, X.basicOpen f), ∀ g,
      D' (X.presheaf.map (homOfLE (X.basicOpen_le f)).op g) =
        X.presheaf.map (homOfLE (X.basicOpen_le f)).op (D g) := by
  have := hU.isLocalization_basicOpen f
  have : Algebra.FormallyEtale Γ(X, U) Γ(X, X.basicOpen f) := .of_isLocalization (.powers f)
  have : IsScalarTower k Γ(X, U) Γ(X, X.basicOpen f) :=
    .of_algebraMap_eq fun c => (restrict_algebraMap (X.basicOpen_le f) c).symm
  exact exists_extension Γ(X, X.basicOpen f) D

variable [IsIntegral X]

scoped instance functionFieldAlgebra : Algebra k X.functionField :=
  ((X.presheaf.germ ⊤ (genericPoint X) trivial).hom.comp (algebraMap k Γ(X, ⊤))).toAlgebra

scoped instance isScalarTower_functionField [Nonempty U] :
    IsScalarTower k Γ(X, U) X.functionField :=
  .of_algebraMap_eq fun c => by
    rw [← restrict_algebraMap (le_top : U ≤ ⊤) c]
    exact (X.presheaf.germ_res_apply (homOfLE (le_top : U ≤ ⊤)) (genericPoint X) _
      (algebraMap k Γ(X, ⊤) c)).symm

theorem exists_derivation_functionField [Nonempty U] (hU : IsAffineOpen U)
    (D : Derivation k Γ(X, U) Γ(X, U)) :
    ∃ δ : Derivation k X.functionField X.functionField, Extends D δ := by
  have := functionField_isFractionRing_of_isAffineOpen X U hU
  have : Algebra.FormallyEtale Γ(X, U) X.functionField :=
    .of_isLocalization (nonZeroDivisors Γ(X, U))
  exact exists_extension X.functionField D

end Constants

variable [IsIntegral X] [Nonempty U₀] [Nonempty U] [Nonempty V]

variable (U) in
theorem genericPoint_mem : genericPoint X ∈ U :=
  ((genericPoint_spec X).mem_open_set_iff U.isOpen).2 (by simpa using ‹Nonempty U›)

scoped instance nonempty_inf : Nonempty (U ⊓ V : X.Opens) :=
  ⟨⟨genericPoint X, genericPoint_mem U, genericPoint_mem V⟩⟩

theorem algebraMap_restrict (h : V ≤ U) (f : Γ(X, U)) :
    algebraMap Γ(X, V) X.functionField (X.presheaf.map (homOfLE h).op f) =
      algebraMap Γ(X, U) X.functionField f :=
  X.presheaf.germ_res_apply (homOfLE h) (genericPoint X) (genericPoint_mem V) f

def coord (he : IsFrame e) (m : Γ(E, U)) (i : Fin n) : X.functionField :=
  algebraMap Γ(X, U ⊓ U₀) X.functionField
    ((frameBasis he inf_le_right).repr (E.presheaf.map (homOfLE inf_le_left).op m) i)

variable (he : IsFrame e)

theorem coord_add (m m' : Γ(E, U)) (i : Fin n) :
    coord he (m + m') i = coord he m i + coord he m' i := by
  simp only [coord, map_add, Finsupp.add_apply]

theorem coord_smul (f : Γ(X, U)) (m : Γ(E, U)) (i : Fin n) :
    coord he (f • m) i = algebraMap Γ(X, U) X.functionField f * coord he m i := by
  rw [coord, coord, Scheme.Modules.map_smul, LinearEquiv.map_smul, Finsupp.smul_apply, smul_eq_mul,
    map_mul, algebraMap_restrict]

theorem coord_restrict (h : V ≤ U) (m : Γ(E, U)) :
    coord he (E.presheaf.map (homOfLE h).op m) = coord he m := by
  funext i
  rw [coord, coord, ← algebraMap_restrict (inf_le_inf_right U₀ h), ← repr_frameBasis_restrict,
    restrict_restrict, restrict_restrict]

theorem coord_of_le (h : U ≤ U₀) (m : Γ(E, U)) (i : Fin n) :
    coord he m i = algebraMap Γ(X, U) X.functionField ((frameBasis he h).repr m i) := by
  rw [coord, repr_frameBasis_restrict he h inf_le_left, algebraMap_restrict]

include he in
theorem rank_eq {n' : ℕ} {e' : Basis (Fin n') Γ(X, U) Γ(E, U)} (he' : IsFrame e') : n' = n :=
  Fin.equiv_iff_eq.1
    ⟨(frameBasis he' (inf_le_left : U ⊓ U₀ ≤ U)).indexEquiv (frameBasis he inf_le_right)⟩

theorem isUnit_det_coord {e' : Basis (Fin n) Γ(X, U) Γ(E, U)} (he' : IsFrame e') :
    IsUnit (Matrix.of fun i j => coord he (e' j) i).det := by
  have h := ((frameBasis he inf_le_right).isUnit_det (frameBasis he' inf_le_left)).map
    (algebraMap Γ(X, U ⊓ U₀) X.functionField)
  rw [Basis.det_apply, RingHom.map_det, funext (frameBasis_apply he' inf_le_left)] at h
  exact h

end GrothendieckKatz.Generic
