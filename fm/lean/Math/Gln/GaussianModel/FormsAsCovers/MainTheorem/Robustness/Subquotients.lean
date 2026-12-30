import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Basic

noncomputable section
namespace FormsAsCovers.Summit.Robustness
open CategoryTheory GaussianFoundations.Laurent QuaternionForms RamanujanBound
open scoped ENNReal
variable {G B S : Type} [AddCommGroup G] [Ring B] [SetLike S B] (𝒜 : G → S) {R V V' : Type} [Ring R] [AddCommGroup V] [Module R V] [AddCommGroup V'] [Module R V']

@[ext] structure Sub (φ : B →+* Module.End R V) where
  row : G → Submodule R V
  stable ⦃a b : G⦄ ⦃x : B⦄ : x ∈ 𝒜 (b - a) → row a ≤ (row b).comap (φ x)

@[simps] def onColumns (Ω : Type) (φ : B →+* Module.End R V) : B →+* Module.End R (Ω → V) where
  toFun x := (φ x).compLeft Ω
  map_one' := by rw [map_one]; rfl
  map_mul' _ _ := by rw [map_mul]; rfl
  map_zero' := by rw [map_zero]; rfl
  map_add' _ _ := by rw [map_add]; rfl

variable {𝒜} {φ : B →+* Module.End R V} {φ' : B →+* Module.End R V'}

variable (φ φ') in
def IsMap (u : V →ₗ[R] V') : Prop := ∀ x ξ, u (φ x ξ) = φ' x (u ξ)

namespace Sub
variable (A C : Sub 𝒜 φ)

instance : PartialOrder (Sub 𝒜 φ) := .lift Sub.row fun _ _ => Sub.ext

instance : Lattice (Sub 𝒜 φ) where
  sup A C := ⟨A.row ⊔ C.row, fun _ _ _ m => sup_le ((A.stable m).trans (Submodule.comap_mono le_sup_left)) ((C.stable m).trans (Submodule.comap_mono le_sup_right))⟩
  inf A C := ⟨A.row ⊓ C.row, fun _ _ _ m => inf_le_inf (A.stable m) (C.stable m)⟩
  le_sup_left _ _ _ := le_sup_left
  le_sup_right _ _ _ := le_sup_right
  sup_le _ _ _ a b D := sup_le (a D) (b D)
  inf_le_left _ _ _ := inf_le_left
  inf_le_right _ _ _ := inf_le_right
  le_inf _ _ _ a b D := le_inf (a D) (b D)

@[simp] theorem row_sup (D) : (A ⊔ C).row D = A.row D ⊔ C.row D := rfl
@[simp] theorem row_inf (D) : (A ⊓ C).row D = A.row D ⊓ C.row D := rfl

@[simps] def sum {ι : Type*} (I : Set ι) (A : ι → Sub 𝒜 φ) : Sub 𝒜 φ :=
  ⟨fun D => ⨆ i ∈ I, (A i).row D, fun _ _ _ m => iSup₂_le fun i h => ((A i).stable m).trans (Submodule.comap_mono (le_iSup₂_of_le i h le_rfl))⟩

@[simps] def map {u : V →ₗ[R] V'} (h : IsMap φ φ' u) : Sub 𝒜 φ' :=
  ⟨fun D => (A.row D).map u, fun _ _ _ m => Submodule.map_le_iff_le_comap.2 fun _ i => ⟨_, A.stable m i, h ..⟩⟩

@[simps] def twist (g : G) : Sub 𝒜 φ := ⟨fun D => A.row (D - g), fun _ _ _ m => A.stable (by rwa [sub_sub_sub_cancel_right])⟩

variable [DecidableEq G] [AddSubgroupClass S B] [GradedRing 𝒜]

def mod : GrMod 𝒜 (ModuleCat.{0} R) := .mk' (fun D => .of R (A.row D ⧸ (C.row D).comap (A.row D).subtype))
  (fun _ _ x m => ModuleCat.ofHom (Submodule.mapQ _ _ ((φ x).restrict (A.stable m)) fun _ i => C.stable m i))
  (fun _ _ _ _ _ _ => by ext ξ; exact congrArg (Submodule.mkQ _) (Subtype.ext (DFunLike.congr_fun (map_add φ ..) ξ.1)))
  (fun _ _ => by ext ξ; exact congrArg (Submodule.mkQ _) (Subtype.ext (DFunLike.congr_fun (map_one φ) ξ.1)))
  fun _ _ _ _ _ _ _ _ => by ext ξ; exact congrArg (Submodule.mkQ _) (Subtype.ext (DFunLike.congr_fun (map_mul φ ..) ξ.1))

variable {A C} {A' C' : Sub 𝒜 φ'} {u : V →ₗ[R] V'}

def cls (D : G) : A.row D →ₗ[R] (A.mod C).obj D := Submodule.mkQ _

theorem cls_surjective (D) : Function.Surjective (cls (A := A) (C := C) D) := Submodule.mkQ_surjective _
@[simp] theorem cls_eq_zero {D} {ξ : A.row D} : cls (C := C) D ξ = 0 ↔ ξ.1 ∈ C.row D := Submodule.Quotient.mk_eq_zero _

end Sub
end FormsAsCovers.Summit.Robustness
