import Gln.GaussianModel.Ramanujan.Variety.GradedModule.Free

noncomputable section
namespace RamanujanBound.Variety.Mod
open CategoryTheory Function TensorProduct
variable {k : Type} [CommRing k] {X : Variety k} {M N P Q : X.Mod} {g : X.G} {ι κ : Type}

local notation:60 f " ⬝ " x:60 => @DFunLike.coe (no_index _) (no_index _) (no_index _) _ f (no_index x)

@[elab_as_elim] theorem tensor_induction {C : M ⊗[X.A] N → Prop} {x : M ⊗[X.A] N} (hx : x ∈ (M.tensor N).deg g)
    (tmul : ∀ a b, ∀ m ∈ M.deg a, ∀ n ∈ N.deg b, a + b = g → C (m ⊗ₜ n)) (add : ∀ x y, C x → C y → C (x + y)) : C x := by
  refine Submodule.closure_induction (p := fun x _ => C x) (by simpa using tmul g 0 0 (zero_mem _) 0 (zero_mem _) (add_zero g))
    (fun x y _ _ => add x y) ?_ hx
  rintro c _ ⟨a, b, m, hm, n, hn, e, rfl⟩
  exact tmul a b _ (Submodule.smul_mem _ c hm) n hn e

theorem tensor_map_mem (M N P : X.Mod) (u : M ⊗[X.A] N →ₗ[X.A] P) (h : ∀ a b, ∀ m ∈ M.deg a, ∀ n ∈ N.deg b, u (m ⊗ₜ n) ∈ P.deg (a + b))
    (g : X.G) (x : M ⊗[X.A] N) (hx : x ∈ (M.tensor N).deg g) : u x ∈ P.deg g :=
  tensor_induction hx (fun a b m hm n hn e => e ▸ h a b m hm n hn) fun _ _ a b => by simpa using add_mem a b

@[simps] def tensorDesc (M N P : X.Mod) (u : M →ₗ[X.A] N →ₗ[X.A] P) (h : ∀ a b, ∀ m ∈ M.deg a, ∀ n ∈ N.deg b, u m n ∈ P.deg (a + b)) :
    M.tensor N ⟶ P := ⟨TensorProduct.lift u, tensor_map_mem M N P _ h _ _⟩

abbrev tensorIsoOf (M N P : X.Mod) (e : M ⊗[X.A] N ≃ₗ[X.A] P) (h : ∀ a b, ∀ m ∈ M.deg a, ∀ n ∈ N.deg b, e (m ⊗ₜ n) ∈ P.deg (a + b)) :
    M.tensor N ≅ P := isoOf _ _ e (tensor_map_mem M N P e h)

theorem tensor_ext {u v : M.tensor N ⟶ P} (e : ∀ m n, u (m ⊗ₜ n) = v (m ⊗ₜ n)) : u = v := hom_injective (ext' e)

@[simp] theorem tensorMap_id : tensorMap (𝟙 M) (𝟙 N) = 𝟙 _ := tensor_ext fun _ _ => rfl

@[reassoc] theorem tensorMap_comp {M' N' P' : X.Mod} (u : M ⟶ N) (v : N ⟶ P) (u' : M' ⟶ N') (v' : N' ⟶ P') :
    tensorMap u u' ≫ tensorMap v v' = tensorMap (u ≫ v) (u' ≫ v') := tensor_ext fun _ _ => rfl

abbrev tensorLeft (M : X.Mod) : X.Mod ⥤ X.Mod where
  obj := M.tensor
  map := tensorMap (𝟙 M)
  map_id _ := tensorMap_id
  map_comp _ _ := tensor_ext fun _ _ => rfl

abbrev tensorRight (N : X.Mod) : X.Mod ⥤ X.Mod where
  obj M := M.tensor N
  map u := tensorMap u (𝟙 N)
  map_id _ := tensorMap_id
  map_comp _ _ := tensor_ext fun _ _ => rfl

instance : M.tensorLeft.Additive := ⟨tensor_ext fun _ _ => tmul_add ..⟩
instance : M.tensorRight.Additive := ⟨tensor_ext fun _ _ => add_tmul ..⟩
instance : M.tensorLeft.Linear k := ⟨fun _ _ => tensor_ext fun _ _ => by simp⟩
instance : M.tensorRight.Linear k := ⟨fun _ _ => tensor_ext fun _ _ => rfl⟩

@[simps] def tensorCongr (e : M ≅ P) (e' : N ≅ Q) : M.tensor N ≅ P.tensor Q where
  hom := tensorMap e.hom e'.hom
  inv := tensorMap e.inv e'.inv
  hom_inv_id := by simp [tensorMap_comp]
  inv_hom_id := by simp [tensorMap_comp]

variable (M N P)

@[simps!] def tensorComm : M.tensor N ≅ N.tensor M := tensorIsoOf M N _ (TensorProduct.comm ..) fun _ _ _ hm _ hn => N.tmul_mem M hn hm
@[simps!] def tensorLid : X.O.tensor M ≅ M := tensorIsoOf X.O M M (TensorProduct.lid ..) fun _ _ _ ha _ => M.smul_mem ha
@[simps!] def tensorRid : M.tensor X.O ≅ M := tensorIsoOf M X.O M (TensorProduct.rid ..) fun _ _ _ hm _ ha => M.smul_mem' ha hm

@[simps!] def tensorAssoc : (M.tensor N).tensor P ≅ M.tensor (N.tensor P) :=
  tensorIsoOf (M.tensor N) P _ (TensorProduct.assoc ..) fun _ _ _ hx _ hp => tensor_induction hx
    (fun _ _ _ hm _ hn e => M.tmul_mem (N.tensor P) hm (N.tmul_mem P hn hp rfl) (by rw [← e, add_assoc]))
    fun _ _ a b => by simpa [add_tmul] using add_mem a b

@[simps!] def twistTensor (g : X.G) : (M.twist g).tensor N ≅ (M.tensor N).twist g :=
  tensorIsoOf (M.twist g) N _ (.refl _ _) fun _ _ _ hm _ hn => M.tmul_mem N hm hn

@[simps!] def tensorTwist (g : X.G) : M.tensor (N.twist g) ≅ (M.tensor N).twist g :=
  tensorIsoOf M (N.twist g) _ (.refl _ _) fun _ _ _ hm _ hn => M.tmul_mem N hm hn

@[simps!] def lineTensor (g : X.G) : (X.O.twist g).tensor M ≅ M.twist g :=
  tensorIsoOf (X.O.twist g) M _ (TensorProduct.lid ..) fun _ _ _ ha _ hm => M.smul_mem' ha hm

@[simps!] def tensorLine (g : X.G) : M.tensor (X.O.twist g) ≅ M.twist g :=
  tensorIsoOf M (X.O.twist g) _ (TensorProduct.rid ..) fun _ _ _ hm _ ha => M.smul_mem' ha hm

@[simps!] def quotTensor (I : Ideal X.A) [X.Homog I] : (X.O.quot I).tensor M ≅ M.modIdeal I :=
  tensorIsoOf (X.O.quot I) M _ (quotTensorEquivQuotSMul M I) <| by
    rintro _ _ _ ⟨a, ha, rfl⟩ m hm
    exact ⟨_, M.smul_mem ha hm, (quotTensorEquivQuotSMul_mk_tmul I a m).symm⟩

def tensorQuot (I : Ideal X.A) [X.Homog I] : M.tensor (X.O.quot I) ≅ M.modIdeal I := tensorComm .. ≪≫ M.quotTensor I

@[simps!] def tensorProd : M.tensor (N.prod P) ≅ (M.tensor N).prod (M.tensor P) :=
  tensorIsoOf M (N.prod P) _ (prodRight X.A X.A ..) fun _ _ _ hm _ h => ⟨M.tmul_mem N hm h.1, M.tmul_mem P hm h.2⟩

@[simps!] def prodTensor : (M.prod N).tensor P ≅ (M.tensor P).prod (N.tensor P) :=
  tensorIsoOf (M.prod N) P _ (prodLeft X.A X.A ..) fun _ _ _ h _ hp => ⟨M.tmul_mem P h.1 hp, N.tmul_mem P h.2 hp⟩

@[simps!] def tensorPi [Fintype ι] [DecidableEq ι] (F : ι → X.Mod) : M.tensor (pi F) ≅ pi fun i => M.tensor (F i) :=
  tensorIsoOf M (pi F) _ (piRight X.A X.A M fun i => F i) fun _ _ _ hm _ h => mem_pi.2 fun i => M.tmul_mem (F i) hm (mem_pi.1 h i)

@[simps!] def tensorSum [DecidableEq ι] (F : ι → X.Mod) : M.tensor (sum F) ≅ sum fun i => M.tensor (F i) :=
  tensorIsoOf M (sum F) _ (directSumRight X.A X.A M fun i => F i) fun _ _ _ hm _ h => mem_sum.2 fun i => by
    simpa using M.tmul_mem (F i) hm (mem_sum.1 h i) rfl

def freeTensor [Finite ι] (d : ι → X.G) : (X.free d).tensor M ≅ pi fun i => M.twist (d i) :=
  open Classical in tensorIsoOf (X.free d) M _ (finsuppScalarLeft X.A M ι ≪≫ₗ Finsupp.linearEquivFunOnFinite X.A M ι) fun a b _ h _ hm =>
    mem_pi.2 fun i => by simpa using M.smul_mem' (l := a + b + d i) (mem_free.1 h i) hm

@[simp] theorem freeTensor_tmul [Finite ι] (d : ι → X.G) (x : ι →₀ X.A) (m : M) (i : ι) : ((M.freeTensor d).hom.hom ⬝ x ⊗ₜ m) i = x i • m := by
  simp [freeTensor]

@[simps!] def freeTensorFree (d : ι → X.G) (d' : κ → X.G) : (X.free d).tensor (X.free d') ≅ X.free fun i : ι × κ => d i.1 + d' i.2 :=
  tensorIsoOf (X.free d) (X.free d') _ (finsuppTensorFinsupp' X.A ι κ) fun _ _ _ h _ h' => mem_free.2 fun ⟨i, j⟩ => by
    rw [finsuppTensorFinsupp'_apply_apply]
    exact X.mul_mem (mem_free.1 h i) (mem_free.1 h' j)

end RamanujanBound.Variety.Mod
