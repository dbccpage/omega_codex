import Gln.GaussianModel.Ramanujan.Variety.Cohomology

noncomputable section
namespace RamanujanBound.Variety
open CategoryTheory TensorProduct
variable {k : Type} [CommRing k] {X : Variety k} {M N P : Type} [AddCommGroup M] [Module X.A M] [AddCommGroup N] [Module X.A N]
  [AddCommGroup P] [Module X.A P] {i : ℕ}

theorem cls_surjective : Function.Surjective (X.cls i M) := Submodule.mkQ_surjective _
theorem cls_eq_zero {z : X.cocycles i M} : X.cls i M z = 0 ↔ z.1 ∈ X.coboundaries M i := Submodule.Quotient.mk_eq_zero _
theorem cls_eq {z w : X.cocycles i M} : X.cls i M z = X.cls i M w ↔ z.1 - w.1 ∈ X.coboundaries M i := Submodule.Quotient.eq _

theorem mapH_cls {f : M →ₗ[X.A] N} {z : X.cocycles i M} {w : X.cocycles i N} (h : f.lTensor _ z.1 = w.1) :
    X.mapH i f (X.cls i M z) = X.cls i N w := congrArg (X.cls i N) (Subtype.ext h)

@[simp] theorem mapH_id : X.mapH i (.id : M →ₗ[X.A] M) = .id := by
  ext c; obtain ⟨z, rfl⟩ := cls_surjective c; exact mapH_cls (by simp)

theorem mapH_comp (g : N →ₗ[X.A] P) (f : M →ₗ[X.A] N) : X.mapH i (g ∘ₗ f) = X.mapH i g ∘ₗ X.mapH i f := by
  ext c; obtain ⟨z, rfl⟩ := cls_surjective c; exact mapH_cls (LinearMap.lTensor_comp_apply ..)

theorem mapH_mapH (g : N →ₗ[X.A] P) (f : M →ₗ[X.A] N) (c : X.H i M) : X.mapH i g (X.mapH i f c) = X.mapH i (g ∘ₗ f) c := by simp [mapH_comp]
@[simp] theorem mapH_add (f g : M →ₗ[X.A] N) : X.mapH i (f + g) = X.mapH i f + X.mapH i g := by
  ext c; obtain ⟨z, rfl⟩ := cls_surjective c; exact mapH_cls (LinearMap.congr_fun (LinearMap.lTensor_add ..) _)

@[simp] theorem mapH_smul (a : X.A) (f : M →ₗ[X.A] N) : X.mapH i (a • f) = a • X.mapH i f := by
  ext c; obtain ⟨z, rfl⟩ := cls_surjective c; exact mapH_cls (LinearMap.congr_fun (LinearMap.lTensor_smul ..) _)

variable (X i M N) in
@[simps] def mapHₗ : (M →ₗ[X.A] N) →ₗ[X.A] X.H i M →ₗ[X.A] X.H i N := ⟨⟨X.mapH i, mapH_add⟩, mapH_smul⟩

@[simp] theorem mapH_zero : X.mapH i (0 : M →ₗ[X.A] N) = 0 := map_zero (X.mapHₗ M N i)
@[simp] theorem mapH_neg (f : M →ₗ[X.A] N) : X.mapH i (-f) = -X.mapH i f := map_neg (X.mapHₗ M N i) f
@[simp] theorem mapH_sub (f g : M →ₗ[X.A] N) : X.mapH i (f - g) = X.mapH i f - X.mapH i g := map_sub (X.mapHₗ M N i) f g
@[simp] theorem mapH_sum {ι : Type*} (s : Finset ι) (f : ι → M →ₗ[X.A] N) : X.mapH i (∑ j ∈ s, f j) = ∑ j ∈ s, X.mapH i (f j) :=
  map_sum (X.mapHₗ M N i) f s
@[simp] theorem mapH_lsmul (a : X.A) (c : X.H i M) : X.mapH i (LinearMap.lsmul X.A M a) c = a • c := by
  simp [show LinearMap.lsmul X.A M a = a • .id from rfl]

variable (X i) in
def congrH (e : M ≃ₗ[X.A] N) : X.H i M ≃ₗ[X.A] X.H i N :=
  { X.mapH i e.toLinearMap with
    invFun := X.mapH i e.symm.toLinearMap
    left_inv c := by simp [mapH_mapH]
    right_inv c := by simp [mapH_mapH] }

@[simp] theorem congrH_apply (e : M ≃ₗ[X.A] N) (c : X.H i M) : X.congrH i e c = X.mapH i e.toLinearMap c := rfl
@[simp] theorem congrH_symm (e : M ≃ₗ[X.A] N) : (X.congrH i e).symm = X.congrH i e.symm := rfl

theorem smul_H_eq_zero {a : X.A} (h : ∀ m : M, a • m = 0) (c : X.H i M) : a • c = 0 := by
  simp [← mapH_lsmul, show LinearMap.lsmul X.A M a = 0 from LinearMap.ext h]

namespace Mod
variable {M N P : X.Mod} {g e : X.G}

theorem mapH_mem {f : M →ₗ[X.A] N} (hf : f ∈ M.homDeg N e) {c : X.H i M} (hc : c ∈ (M.H i).deg g) : X.mapH i f c ∈ (N.H i).deg (g + e) := by
  obtain ⟨z, hz, rfl⟩ := hc
  refine ⟨_, (?_ : f.lTensor _ z.1 ∈ (X.cech.K i).tensorDeg N (g + e)), rfl⟩
  refine (Submodule.span_le (p := ((X.cech.K i).tensorDeg N (g + e)).comap ((f.lTensor _).restrictScalars k))).2 ?_ hz
  rintro _ ⟨a, b, x, hx, m, hm, rfl, rfl⟩
  exact tmul_mem _ _ hx (hf _ _ hm) (add_assoc ..).symm

@[simp] theorem cohomologyDegreePart_twist (M : X.Mod) (e : X.G) (i : ℕ) (g : X.G) : (M.twist e).cohomologyDegreePart i g = M.cohomologyDegreePart i (g + e) := by
  refine le_antisymm (fun c h => ?_) fun c h => ?_
  · simpa using mapH_mem (M := M.twist e) (N := M) (f := .id) (e := e) (fun _ _ h => h) h
  · simpa using mapH_mem (M := M) (N := M.twist e) (f := .id) (e := -e) (fun _ _ h => by simpa) h

@[simp] theorem h_twist (M : X.Mod) (e : X.G) (i : ℕ) (g : X.G) : (M.twist e).h i g = M.h i (g + e) :=
  (LinearEquiv.ofEq _ _ (cohomologyDegreePart_twist M e i g)).finrank_eq

@[simp] theorem euler_twist (M : X.Mod) (e g : X.G) : (M.twist e).euler g = M.euler (g + e) := by simp [euler]

@[simp] theorem mapH_id : mapH (𝟙 M) i = 𝟙 _ := by ext; simp
theorem mapH_comp (f : M ⟶ N) (g : N ⟶ P) : mapH (f ≫ g) i = mapH f i ≫ mapH g i := by ext; simp [mapH_mapH]
theorem toH_mapH (f : M ⟶ N) : M.toH ≫ mapH f 0 = f ≫ N.toH := rfl

variable (X i) in
@[simps] def functorH : X.Mod ⥤ X.Mod where
  obj M := M.H i
  map f := mapH f i
  map_comp := mapH_comp

end Mod
end RamanujanBound.Variety
