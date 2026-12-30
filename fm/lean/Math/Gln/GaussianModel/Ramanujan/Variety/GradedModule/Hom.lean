import Gln.GaussianModel.Ramanujan.Variety.GradedModule.TensorProduct

noncomputable section
namespace RamanujanBound.Variety.Mod
open CategoryTheory Function TensorProduct
variable {k : Type} [CommRing k] {X : Variety k} {M N P Q : X.Mod} {g : X.G} {ι : Type} [Module.Finite X.A M]

local notation:60 f " ⬝ " x:60 => @DFunLike.coe (no_index _) (no_index _) (no_index _) _ f (no_index x)

theorem mem_ihom {u : M →ₗ[X.A] N} : u ∈ (M.ihom N).deg g ↔ ∀ h, ∀ m ∈ M.deg h, u m ∈ N.deg (h + g) := .rfl

def ihomMap [Module.Finite X.A P] (u : P ⟶ M) (v : N ⟶ Q) : M.ihom N ⟶ P.ihom Q :=
  ⟨LinearMap.llcomp X.A P N Q v.hom ∘ₗ LinearMap.lcomp X.A N u.hom, fun h _ _ hm => v.map_mem (h _ _ (u.map_mem hm))⟩

@[simp] theorem ihomMap_apply [Module.Finite X.A P] (u : P ⟶ M) (v : N ⟶ Q) (w : M →ₗ[X.A] N) : (ihomMap u v).hom ⬝ w = v.hom ∘ₗ w ∘ₗ u.hom := rfl

@[simps] def ihomCongr [Module.Finite X.A P] (e : M ≅ P) (e' : N ≅ Q) : M.ihom N ≅ P.ihom Q where
  hom := ihomMap e.inv e'.hom
  inv := ihomMap e.hom e'.inv
  hom_inv_id := hom_ext fun u => LinearMap.ext fun m => (inv_hom_apply e' _).trans (congrArg u (inv_hom_apply e m))
  inv_hom_id := hom_ext fun u => LinearMap.ext fun m => (hom_inv_apply e' _).trans (congrArg u (hom_inv_apply e m))

variable (M N P)

abbrev ihomFunctor : X.Mod ⥤ X.Mod where
  obj N := M.ihom N
  map := ihomMap (𝟙 M)

instance : M.ihomFunctor.Additive where
instance : M.ihomFunctor.Linear k where

@[simps] def homTwistEquiv (g : X.G) : (M ⟶ N.twist g) ≃ₗ[k] M.homDeg N g where
  toFun u := ⟨u.hom, fun _ _ => u.map_mem⟩
  invFun u := ⟨u.1, u.2 _ _⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simps] def homEquiv : (M ⟶ N) ≃ₗ[k] M.homDeg N 0 where
  toFun u := ⟨u.hom, fun _ _ h => by simpa using u.map_mem h⟩
  invFun u := ⟨u.1, fun h => by simpa using u.2 _ _ h⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

abbrev eval : (M.ihom N).tensor M ⟶ N := tensorDesc (M.ihom N) M N .id fun _ _ _ h _ hm => N.mem_of_eq (h _ _ hm)

@[simps] def curry : (P.tensor M ⟶ N) ≃ₗ[k] (P ⟶ M.ihom N) where
  toFun u := ⟨TensorProduct.curry u.hom, fun hp _ _ hm => u.map_mem (P.tmul_mem M hp hm)⟩
  invFun u := tensorDesc P M N u.hom fun _ _ _ hp _ hm => N.mem_of_eq (u.map_mem hp _ _ hm)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := tensor_ext fun _ _ => rfl

def ihomAdjunction : M.tensorRight ⊣ M.ihomFunctor :=
  .mkOfHomEquiv ⟨fun P N => (curry M N P).toEquiv, fun _ _ => tensor_ext fun _ _ => rfl, fun _ _ => rfl⟩

@[simps!] def ihomTensor [Module.Finite X.A N] : (M.tensor N).ihom P ≅ M.ihom (N.ihom P) :=
  isoOf _ _ (lift.equiv (.id X.A) M N P).symm fun _ _ h _ _ hm _ _ hn => P.mem_of_eq (h _ _ (M.tmul_mem N hm hn rfl))

@[simps!] def ihomStructureSheafIso : X.O.ihom N ≅ N := isoOf _ _ (LinearMap.ringLmapEquivSelf X.A X.A N) fun _ _ h => by simpa using h _ _ X.one_mem

@[simps!] def ihomTwist (g : X.G) : M.ihom (N.twist g) ≅ (M.ihom N).twist g :=
  isoOf _ _ (.refl _ _) fun _ _ h _ _ hm => N.mem_of_eq (h _ _ hm)

@[simps!] def twistIhom (g : X.G) : (M.twist g).ihom N ≅ (M.ihom N).twist (-g) :=
  isoOf _ _ (.refl _ _) fun _ _ h l m hm => N.mem_of_eq (h (l - g) m (M.mem_of_eq hm (sub_add_cancel ..).symm))

@[simps!] def ihomProd : (M.ihom N).prod (M.ihom P) ≅ M.ihom (N.prod P) :=
  isoOf _ _ (LinearMap.prodEquiv X.A) fun _ _ h _ _ hm => ⟨h.1 _ _ hm, h.2 _ _ hm⟩

@[simps!] def prodIhom [Module.Finite X.A N] : (M.ihom P).prod (N.ihom P) ≅ (M.prod N).ihom P :=
  isoOf _ _ (LinearMap.coprodEquiv X.A) fun _ _ h _ _ hm => add_mem (h.1 _ _ hm.1) (h.2 _ _ hm.2)

def freeIhom [Finite ι] (d : ι → X.G) : (X.free d).ihom N ≅ pi fun i => N.twist (-d i) :=
  isoOf _ _ (Finsupp.llift N X.A X.A ι).symm fun _ _ h => mem_pi.2 fun i => N.mem_of_eq (h _ _ (single_one_mem d i))

@[simp] theorem freeIhom_apply [Finite ι] (d : ι → X.G) (u : (ι →₀ X.A) →ₗ[X.A] N) (i : ι) : ((N.freeIhom d).hom.hom ⬝ u) i = u (.single i 1) := rfl

abbrev dual : X.Mod := M.ihom X.O

variable {M N} in
@[simps] def dualMap [Module.Finite X.A N] (u : M ⟶ N) : N.dual ⟶ M.dual := ⟨u.hom.dualMap, fun h _ _ hm => h _ _ (u.map_mem hm)⟩

variable {M N} in
@[simps] def dualCongr [Module.Finite X.A N] (e : M ≅ N) : M.dual ≅ N.dual where
  hom := dualMap e.inv
  inv := dualMap e.hom

@[simps] def dualTensor : M.dual.tensor N ⟶ M.ihom N :=
  ⟨dualTensorHom X.A M N, tensor_map_mem M.dual N (M.ihom N) _ (fun _ _ _ h _ hn _ _ hm => N.smul_mem' (h _ _ hm) hn) _ _⟩

@[simps] def toBidual [Module.Finite X.A M.dual] : M ⟶ M.dual.dual := ⟨Module.Dual.eval X.A M, fun hm _ _ h => X.O.mem_of_eq (h _ _ hm)⟩

def dualFree [Finite ι] (d : ι → X.G) : (X.free d).dual ≅ X.free fun i => -d i := X.O.freeIhom d ≪≫ (freeIsoPi _).symm

@[simp] theorem dualFree_apply [Finite ι] (d : ι → X.G) (u : (ι →₀ X.A) →ₗ[X.A] X.A) (i : ι) : (dualFree d).hom.hom u i = u (.single i 1) := rfl

end RamanujanBound.Variety.Mod
