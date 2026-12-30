import Mathlib

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace GrothendieckKatz

namespace Normalization

section Points

variable {R : CommRingCat.{0}} {X Y : Scheme.{0}}

def evalAt (f : Spec R ⟶ X) (U : X.Opens) (h : ⊤ ≤ f ⁻¹ᵁ U) : Γ(X, U) ⟶ R :=
  f.appLE U ⊤ h ≫ (Scheme.ΓSpecIso R).hom

theorem map_evalAt (f : Spec R ⟶ X) {U V : X.Opens} (i : V ⟶ U) (hU : ⊤ ≤ f ⁻¹ᵁ U)
    (hV : ⊤ ≤ f ⁻¹ᵁ V) : X.presheaf.map i.op ≫ evalAt f V hV = evalAt f U hU :=
  f.map_appLE_assoc hV i.op _

theorem app_evalAt {f : Spec R ⟶ X} {g : Spec R ⟶ Y} {π : Y ⟶ X} (h : g ≫ π = f) {U : X.Opens}
    (hf : ⊤ ≤ f ⁻¹ᵁ U) (hg : ⊤ ≤ g ⁻¹ᵁ π ⁻¹ᵁ U) :
    π.app U ≫ evalAt g (π ⁻¹ᵁ U) hg = evalAt f U hf := by
  subst h
  rfl

theorem bijective_map_ΓSpecIso {W : (Spec R).Opens} (h : ⊤ ≤ W) :
    Function.Bijective ((Spec R).presheaf.map (homOfLE h).op ≫ (Scheme.ΓSpecIso R).hom) := by
  have : IsIso (homOfLE h) := homOfLE_isIso_of_eq h (top_le_iff.1 h).symm
  exact ConcreteCategory.bijective_of_isIso _

theorem evalAt_injective (f : Spec R ⟶ X) [IsSchemeTheoreticallyDominant f] [QuasiCompact f]
    (U : X.Opens) (h : ⊤ ≤ f ⁻¹ᵁ U) : Function.Injective (evalAt f U h) :=
  (bijective_map_ΓSpecIso h).1.comp (f.app_injective U)

theorem top_le_preimage_fromSpecStalk {x : X} (φ : X.presheaf.stalk x ⟶ R) {U : X.Opens}
    (hx : x ∈ U) : ⊤ ≤ (Spec.map φ ≫ X.fromSpecStalk x) ⁻¹ᵁ U := fun p _ => by
  have h := Set.mem_range_self (f := X.fromSpecStalk x) (Spec.map φ p)
  rw [Scheme.range_fromSpecStalk] at h
  exact Specializes.mem_open (X := X) h U.isOpen hx

theorem evalAt_fromSpecStalk {x : X} (φ : X.presheaf.stalk x ⟶ R) {U : X.Opens} (hx : x ∈ U) :
    evalAt (Spec.map φ ≫ X.fromSpecStalk x) U (top_le_preimage_fromSpecStalk φ hx) =
      X.presheaf.germ U x hx ≫ φ := by
  have hU : ⊤ ≤ Spec.map φ ⁻¹ᵁ X.fromSpecStalk x ⁻¹ᵁ U := top_le_preimage_fromSpecStalk φ hx
  have htop : ⊤ ≤ Spec.map φ ⁻¹ᵁ ⊤ := le_rfl
  have h : evalAt (Spec.map φ) ⊤ htop = (Scheme.ΓSpecIso _).hom ≫ φ :=
    ((Spec.map φ).appLE_eq_app (U := ⊤) =≫ (Scheme.ΓSpecIso R).hom).trans
      (Scheme.ΓSpecIso_naturality φ)
  rw [← app_evalAt rfl _ hU, Scheme.fromSpecStalk_app hx, Category.assoc, Category.assoc,
    map_evalAt _ _ htop, h, Iso.inv_hom_id_assoc]

theorem exists_appLE_toNormalization_eq (f : Y ⟶ X) [QuasiCompact f] [QuasiSeparated f]
    {U : X.Opens} (hU : IsAffineOpen U)
    (h : f ⁻¹ᵁ U ≤ f.toNormalization ⁻¹ᵁ f.fromNormalization ⁻¹ᵁ U) {b : Γ(Y, f ⁻¹ᵁ U)}
    (hb : (f.app U).hom.IsIntegralElem b) :
    ∃ a, f.toNormalization.appLE (f.fromNormalization ⁻¹ᵁ U) (f ⁻¹ᵁ U) h a = b := by
  rw [← f.normalizationObjIso_hom_val hU]
  generalize f.normalizationObjIso hU = e
  obtain ⟨a, ha⟩ := (ConcreteCategory.bijective_of_isIso e.hom).2 ⟨b, hb⟩
  exact ⟨a, congrArg Subtype.val ha⟩

theorem exists_evalAt_eq (f : Spec R ⟶ X) [QuasiCompact f] [QuasiSeparated f] {U : X.Opens}
    (hU : IsAffineOpen U) (hf : ⊤ ≤ f ⁻¹ᵁ U)
    (hg : ⊤ ≤ f.toNormalization ⁻¹ᵁ f.fromNormalization ⁻¹ᵁ U) {z : R}
    (hz : (evalAt f U hf).hom.IsIntegralElem z) :
    ∃ a, evalAt f.toNormalization (f.fromNormalization ⁻¹ᵁ U) hg a = z := by
  obtain ⟨b, rfl⟩ := (bijective_map_ΓSpecIso hf).2 z
  rw [evalAt, Scheme.Hom.appLE, Category.assoc, CommRingCat.hom_comp] at hz
  obtain ⟨a, ha⟩ := exists_appLE_toNormalization_eq f hU (le_top.trans hg)
    (hz.of_map (bijective_map_ΓSpecIso hf).1)
  refine ⟨a, ?_⟩
  rw [← ha, ← CommRingCat.comp_apply, Scheme.Hom.appLE_map_assoc, evalAt]

end Points

variable {X : Scheme.{0}} [IsIntegral X] (M : Type) [Field M] [Algebra X.functionField M]
  (U : X.Opens) [Nonempty U]

theorem genericPoint_mem : genericPoint X ∈ U :=
  ((genericPoint_spec X).mem_open_set_iff U.isOpen).2 (by simpa using ‹Nonempty U›)

scoped instance (priority := low) extensionAlgebra : Algebra Γ(X, U) M :=
  ((algebraMap X.functionField M).comp (X.germToFunctionField U).hom).toAlgebra

scoped instance isScalarTower_extension : IsScalarTower Γ(X, U) X.functionField M :=
  .of_algebraMap_eq' rfl

end Normalization

open Normalization

variable (X : Scheme.{0}) [IsIntegral X] (M : Type) [Field M] [Algebra X.functionField M]

structure Normalization where
  Y : Scheme.{0}
  π : Y ⟶ X
  isIntegralHom : IsIntegralHom π
  isDominant : IsDominant π
  embed : ∀ (U : X.Opens) [Nonempty U], Γ(Y, π ⁻¹ᵁ U) →+* M
  embed_injective : ∀ (U : X.Opens) [Nonempty U], Function.Injective (embed U)
  embed_map : ∀ (U V : X.Opens) [Nonempty U] [Nonempty V] (i : π ⁻¹ᵁ V ⟶ π ⁻¹ᵁ U)
    (a : Γ(Y, π ⁻¹ᵁ U)), embed V (Y.presheaf.map i.op a) = embed U a
  embed_app : ∀ (U : X.Opens) [Nonempty U] (f : Γ(X, U)),
    embed U (π.app U f) = algebraMap Γ(X, U) M f
  mem_range : ∀ (U : X.Opens) [Nonempty U], IsAffineOpen U →
    ∀ z : M, _root_.IsIntegral Γ(X, U) z → z ∈ (embed U).range

attribute [instance] Normalization.isIntegralHom Normalization.isDominant

theorem Normalization.nonempty : Nonempty (Normalization X M) := by
  let φ : X.functionField ⟶ .of M := CommRingCat.ofHom (algebraMap X.functionField M)
  obtain ⟨f, hf, heval⟩ : ∃ (f : Spec (.of M) ⟶ X) (hf : ∀ (U : X.Opens) [Nonempty U], ⊤ ≤ f ⁻¹ᵁ U),
      ∀ (U : X.Opens) [Nonempty U], evalAt f U (hf U) = X.germToFunctionField U ≫ φ :=
    ⟨_, fun U _ => top_le_preimage_fromSpecStalk φ (genericPoint_mem U),
      fun U _ => evalAt_fromSpecStalk φ (genericPoint_mem U)⟩
  have hg (U : X.Opens) [Nonempty U] : ⊤ ≤ f.toNormalization ⁻¹ᵁ f.fromNormalization ⁻¹ᵁ U := by
    rw [← Scheme.Hom.comp_preimage, f.toNormalization_fromNormalization]
    exact hf U
  have : IsSchemeTheoreticallyDominant f.toNormalization := ⟨f.ker_toNormalization⟩
  have hdense : DenseRange f.fromNormalization := dense_iff_inter_open.2 fun U hU ⟨x, hx⟩ => by
    obtain ⟨p⟩ : Nonempty (Spec (.of M)) := inferInstance
    exact ⟨f.fromNormalization (f.toNormalization p), @hg ⟨U, hU⟩ ⟨⟨x, hx⟩⟩ p trivial, _, rfl⟩
  exact ⟨{
    Y := f.normalization
    π := f.fromNormalization
    isIntegralHom := inferInstance
    isDominant := ⟨hdense⟩
    embed := fun U _ => (evalAt f.toNormalization _ (hg U)).hom
    embed_injective := fun U _ => evalAt_injective _ _ (hg U)
    embed_map := fun U V _ _ i => ConcreteCategory.congr_hom (map_evalAt _ i (hg U) (hg V))
    embed_app := fun U _ => ConcreteCategory.congr_hom
      ((app_evalAt f.toNormalization_fromNormalization (hf U) (hg U)).trans (heval U))
    mem_range := fun U _ hU z hz => exists_evalAt_eq f hU (hf U) (hg U) (by rwa [heval U]) }⟩

end GrothendieckKatz
