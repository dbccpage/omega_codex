import Gln.GaussianModel.Ramanujan.Variety.GradedModule.InverseImage
import Gln.GaussianModel.Ramanujan.Variety.Constructions

noncomputable section
namespace RamanujanBound.Variety.Mod
open CategoryTheory Function TensorProduct
variable {k : Type} [CommRing k] {X Y : Variety k} (M : X.Mod) (N : Y.Mod) {M' M'' : X.Mod} {N' N'' : Y.Mod} {g : X.G} {h : Y.G}

local notation:60 f " ⬝ " x:60 => @DFunLike.coe (no_index _) (no_index _) (no_index _) _ f (no_index x)

abbrev box : (X.prod Y).Mod := ((X.fst Y).pull M).tensor ((X.snd Y).pull N)

def toBox : M ⊗[k] N →ₗ[k] M.box N :=
  TensorProduct.lift <| .mk₂ k (fun m n => (X.fst Y).toPull M m ⊗ₜ (X.snd Y).toPull N n) (fun _ _ _ => by rw [map_add, add_tmul])
    (fun c m _ => by rw [(X.fst Y).toPull_smul]; rfl) (fun _ _ _ => by rw [map_add, tmul_add]) fun c _ n => by rw [(X.snd Y).toPull_smul, tmul_smul]; rfl

theorem toBox_tmul (m : M) (n : N) : M.toBox N (m ⊗ₜ n) = (X.fst Y).toPull M m ⊗ₜ (X.snd Y).toPull N n := rfl

theorem toBox_smul_left (a : X.A) (m : M) (n : N) : M.toBox N ((a • m) ⊗ₜ n) = (X.fst Y).ring a • M.toBox N (m ⊗ₜ n) := by
  rw [toBox_tmul, LinearMap.map_smulₛₗ]; rfl

theorem toBox_smul_right (b : Y.A) (m : M) (n : N) : M.toBox N (m ⊗ₜ (b • n)) = (X.snd Y).ring b • M.toBox N (m ⊗ₜ n) := by
  rw [toBox_tmul, LinearMap.map_smulₛₗ, tmul_smul]; rfl

theorem toBox_mem {m : M} {n : N} (hm : m ∈ M.deg g) (hn : n ∈ N.deg h) : M.toBox N (m ⊗ₜ n) ∈ (M.box N).deg (g, h) :=
  tmul_mem ((X.fst Y).pull M) ((X.snd Y).pull N) (Map.toPull_mem _ hm) (Map.toPull_mem _ hn) (Prod.fst_add_snd (g, h))

theorem toBox_bijective : Bijective (M.toBox N) := by
  let φ : (X.prod Y).A →+* Module.End k (M ⊗[k] N) :=
    ((Module.endTensorEndAlgHom (S := k)).comp (Algebra.TensorProduct.map (Algebra.lsmul k k M (A := X.A)) (Algebra.lsmul k k N (A := Y.A)))).toRingHom
  have act (c : (X.prod Y).A) (x) : M.toBox N (φ c x) = c • M.toBox N x := by
    refine x.inductionOn (fun m n => ?_) fun _ _ a b => by rw [map_add, map_add, a, b, map_add, smul_add]
    refine TensorProduct.inductionOn (R := k) (M := X.A) (N := Y.A) c (fun a b => ?_) fun (c : (X.prod Y).A) (d : (X.prod Y).A) a b =>
      show M.toBox N (φ (c + d) _) = (c + d) • _ by rw [map_add, LinearMap.add_apply, map_add, a, b, add_smul]
    refine (M.toBox_smul_left N a m (b • n)).trans ?_
    rw [toBox_smul_right, smul_smul]
    congr 1
    exact show a ⊗ₜ[k] 1 * 1 ⊗ₜ[k] b = a ⊗ₜ[k] b by simp
  let _ := Module.compHom (M ⊗[k] N) φ
  let u : M →ₛₗ[(X.fst Y).ring] N →ₛₗ[(X.snd Y).ring] M ⊗[k] N := .mk₂'ₛₗ _ _ (· ⊗ₜ ·) add_tmul
    (fun a m n => congrArg ((a • m) ⊗ₜ[k] ·) (show n = (1 : Y.A) • n by simp)) tmul_add fun b m n => congrArg (· ⊗ₜ[k] (b • n)) (show m = (1 : X.A) • m by simp)
  let v := TensorProduct.lift ((X.snd Y).descLin ((X.fst Y).descLin u).flip).flip
  have e (m n) : v (M.toBox N (m ⊗ₜ n)) = m ⊗ₜ n := by rw [toBox_tmul, show m ⊗ₜ[k] n = u m n from rfl]; simp [v]
  let w : M ⊗[k] N →ₗ[(X.prod Y).A] M.box N := ⟨(M.toBox N).toAddHom, act⟩
  have : w ∘ₗ v = .id := TensorProduct.ext (Map.Pull.ext _ fun m => Map.Pull.ext _ fun n => congrArg w (e m n))
  exact bijective_iff_has_inverse.2 ⟨v, fun x => x.inductionOn e (by simp +contextual only [map_add, implies_true]), LinearMap.congr_fun this⟩

def boxEquiv : M ⊗[k] N ≃ₗ[k] M.box N := .ofBijective _ (M.toBox_bijective N)

@[simp] theorem boxEquiv_apply (x : M ⊗[k] N) : M.boxEquiv N ⬝ x = M.toBox N x := rfl

variable {M N}

abbrev boxMap (u : M ⟶ M') (v : N ⟶ N') : M.box N ⟶ M'.box N' := tensorMap ((X.fst Y).pullMap u) ((X.snd Y).pullMap v)

theorem boxMap_toBox (u : M ⟶ M') (v : N ⟶ N') :
    (boxMap u v).hom.restrictScalars k ∘ₗ M.toBox N = M'.toBox N' ∘ₗ map (u.hom.restrictScalars k) (v.hom.restrictScalars k) := ext' fun _ _ => rfl

theorem boxMap_surjective {u : M ⟶ M'} {v : N ⟶ N'} (hu : Surjective u.hom) (hv : Surjective v.hom) : Surjective (boxMap u v).hom :=
  map_surjective (Map.pullLin_surjective _ hu) (Map.pullLin_surjective _ hv)

theorem boxMap_injective [Module.Flat k M'] [Module.Flat k N] {u : M ⟶ M'} {v : N ⟶ N'} (hu : Function.Injective u.hom) (hv : Function.Injective v.hom) :
    Function.Injective (boxMap u v).hom := by
  refine .of_comp_right (g := M.toBox N) ?_ (M.toBox_bijective N).2
  rw [show (boxMap u v).hom ∘ M.toBox N = _ from congrArg DFunLike.coe (boxMap_toBox u v)]
  exact (M'.toBox_bijective N').1.comp (map_injective_of_flat_flat (u.hom.restrictScalars k) (v.hom.restrictScalars k) hu hv)

theorem boxMap_exact_left (N : Y.Mod) [Module.Flat k N] {u : M ⟶ M'} {v : M' ⟶ M''} (e : Exact u.hom v.hom) :
    Exact (boxMap u (𝟙 N)).hom (boxMap v (𝟙 N)).hom :=
  (Module.Flat.rTensor_exact N (f := u.hom.restrictScalars k) (g := v.hom.restrictScalars k) e).of_ladder_linearEquiv_of_exact
    (e₁ := M.boxEquiv N) (e₂ := M'.boxEquiv N) (e₃ := M''.boxEquiv N) (g₁₂ := (boxMap u (𝟙 N)).hom.restrictScalars k)
    (g₂₃ := (boxMap v (𝟙 N)).hom.restrictScalars k) (by exact boxMap_toBox u (𝟙 N)) (by exact boxMap_toBox v (𝟙 N))

theorem boxMap_exact_right (M : X.Mod) [Module.Flat k M] {u : N ⟶ N'} {v : N' ⟶ N''} (e : Exact u.hom v.hom) :
    Exact (boxMap (𝟙 M) u).hom (boxMap (𝟙 M) v).hom :=
  (Module.Flat.lTensor_exact M (f := u.hom.restrictScalars k) (g := v.hom.restrictScalars k) e).of_ladder_linearEquiv_of_exact
    (e₁ := M.boxEquiv N) (e₂ := M.boxEquiv N') (e₃ := M.boxEquiv N'') (g₁₂ := (boxMap (𝟙 M) u).hom.restrictScalars k)
    (g₂₃ := (boxMap (𝟙 M) v).hom.restrictScalars k) (by exact boxMap_toBox (𝟙 M) u) (by exact boxMap_toBox (𝟙 M) v)

variable (M N)

def boxStructureSheafIso : M.box Y.O ≅ (X.fst Y).pull M := tensorCongr (.refl _) (X.snd Y).pullStructureSheafIso ≪≫ tensorRid _
def oBox : X.O.box N ≅ (X.snd Y).pull N := tensorCongr (X.fst Y).pullStructureSheafIso (.refl _) ≪≫ tensorLid _

def boxTwist (g : X.G) (h : Y.G) : (M.twist g).box (N.twist h) ≅ (M.box N).twist (g, h) :=
  tensorCongr ((X.fst Y).pullTwist M g) ((X.snd Y).pullTwist N h) ≪≫ tensorTwist _ ((X.snd Y).pull N) _ ≪≫
    (twistFunctor _).mapIso (twistTensor ((X.fst Y).pull M) _ _) ≪≫ (M.box N).twistTwist ((X.fst Y).deg g) ((X.snd Y).deg h) _ (Prod.fst_add_snd (g, h))

end RamanujanBound.Variety.Mod
