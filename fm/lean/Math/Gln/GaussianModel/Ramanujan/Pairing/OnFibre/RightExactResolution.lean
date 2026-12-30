import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Algebra.Homology.SingleHomology

noncomputable section
namespace RamanujanBound.Pairing.Value
open CategoryTheory Limits HomologicalComplex

variable {A A' : Type*} [Category A] [Abelian A] [Category A'] [Abelian A'] {P : CochainComplex A ℤ} {N : A}

structure Resolves (ε : P.X 0 ⟶ N) : Prop where
  le : P.IsStrictlyLE 0
  exactAt {j : ℤ} : j ≠ 0 → P.ExactAt j
  zero : P.d (-1) 0 ≫ ε = 0
  exact : (ShortComplex.mk _ _ zero).Exact
  epi : Epi ε

theorem exists_resolves (f : P ⟶ (single A (.up ℤ) 0).obj N) [QuasiIso f] [P.IsStrictlyLE 0] : ∃ ε : P.X 0 ⟶ N, Resolves ε :=
  have i : P.opcycles 0 ≅ N := (P.isoHomologyι 0 1 (by simp) ((P.isZero_of_isStrictlyLE 0 1).eq_of_tgt ..)).symm ≪≫ isoOfQuasiIsoAt f 0 ≪≫
    singleObjHomologySelfIso ..
  ⟨P.pOpcycles 0 ≫ i.hom, ‹_›, fun {j} n => (exactAt_iff_of_quasiIsoAt f j).2 (exactAt_single_obj _ _ _ _ n), by simp,
    ShortComplex.exact_of_g_is_cokernel _ ((P.opcyclesIsCokernel (-1) 0 (by simp)).ofIsoColimit (Cofork.ext i)), inferInstance⟩

namespace Resolves

variable {ε : P.X 0 ⟶ N} (h : Resolves ε) (F : A ⥤ A') [F.Additive] {F₁ F₂ F₃ : A ⥤ A'} [F₁.Additive] [F₂.Additive] [F₃.Additive]

def toObj : ((F.mapHomologicalComplex _).obj P).homology 0 ⟶ F.obj N :=
  homologyι _ 0 ≫ descOpcycles _ (F.map ε) (-1) (by simp) ((ShortComplex.mk _ _ h.zero).map F).zero

instance [PreservesFiniteColimits F] : IsIso (h.toObj F) := by
  have := h.le; have := h.epi
  have := isIso_homologyι ((F.mapHomologicalComplex _).obj P) 0 1 (by simp) ((F.map_isZero (P.isZero_of_isStrictlyLE 0 1)).eq_of_tgt ..)
  have : Epi ((ShortComplex.mk _ _ h.zero).map F).g := F.map_epi ε
  obtain ⟨g, e⟩ := (h.exact.map_of_epi_of_preservesCokernel F h.epi inferInstance).desc' _ (d_pOpcycles ((F.mapHomologicalComplex _).obj P) (-1) 0)
  change F.map ε ≫ g = _ at e
  exact IsIso.comp_isIso' ‹_› ⟨g, by rw [← cancel_epi (pOpcycles ..), p_descOpcycles_assoc, Category.comp_id]; exact e,
    (cancel_epi (F.map ε)).1 (((reassoc_of% e) _).trans ((p_descOpcycles ..).trans (Category.comp_id _).symm))⟩

theorem toObj_natural (u : F₁ ⟶ F₂) : homologyMap ((u.mapHomologicalComplex _).app P) 0 ≫ h.toObj F₂ = h.toObj F₁ ≫ u.app N := by
  simp only [toObj, homologyι_naturality_assoc, Category.assoc]
  congr 1
  rw [← cancel_epi (pOpcycles ..), p_opcyclesMap_assoc, p_descOpcycles, p_descOpcycles_assoc]
  exact (u.naturality ε).symm

include h

theorem isZero [F.PreservesHomology] {j : ℤ} (n : j ≠ 0) : IsZero (((F.mapHomologicalComplex _).obj P).homology j) :=
  ExactAt.isZero_homology (ShortComplex.Exact.map (h.exactAt n) F)

variable [F₂.PreservesHomology] {u : F₁ ⟶ F₂} {v : F₂ ⟶ F₃} {w : ∀ M, u.app M ≫ v.app M = 0} (s : ∀ n, (ShortComplex.mk _ _ (w (P.X n))).ShortExact)
include s

omit h in
theorem short : (ShortComplex.mk ((u.mapHomologicalComplex _).app P) ((v.mapHomologicalComplex _).app P) (hom_ext _ _ fun _ => w _)).ShortExact :=
  shortExact_of_degreewise_shortExact _ s

def shiftIso {i j : ℤ} (e : i + 1 = j) (l : j < 0) :
    ((F₃.mapHomologicalComplex _).obj P).homology i ≅ ((F₁.mapHomologicalComplex _).obj P).homology j :=
  (short s).δIso i j e (h.isZero F₂ (by omega)) (h.isZero F₂ l.ne)

theorem nonempty_iso_kernel [PreservesFiniteColimits F₁] [PreservesFiniteColimits F₂] :
    Nonempty (((F₃.mapHomologicalComplex _).obj P).homology (-1) ≅ kernel (u.app N)) :=
  have e : (ComplexShape.up ℤ).Rel (-1) 0 := neg_add_cancel _
  have := ((short s).homology_exact₃ (-1) 0 e).mono_g ((h.isZero F₂ (by omega)).eq_of_src ..)
  ⟨((short s).homology_exact₁ (-1) 0 e).fIsKernel.conePointUniqueUpToIso (kernelIsKernel _) ≪≫
    kernel.mapIso _ _ (asIso (h.toObj F₁)) (asIso (h.toObj F₂)) (h.toObj_natural u)⟩

end Resolves
end RamanujanBound.Pairing.Value
