import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.Pullback
import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.GoodDegrees
import Gln.GaussianModel.Ramanujan.Variety.GradedModule.InverseImage
import Gln.GaussianModel.Ramanujan.Variety.Constructions

noncomputable section
namespace RamanujanBound.Variety
open CategoryTheory Function TensorProduct
variable {k : Type} [CommRing k] {X : Variety k}

namespace Map
variable {K : Type} [CommRing K] {Y : Variety K} (f : Map Y X)

section
variable (i : ℕ) (M : Type) [AddCommGroup M] [Module X.A M]

def cohomologyBaseChange : f.Pull (X.H i M) →ₗ[Y.A] Y.H i (f.Pull M) := f.descLin (f.mapH i (f.toPull M))

@[simp] theorem cohomologyBaseChange_toPull (c : X.H i M) : f.cohomologyBaseChange i M (f.toPull _ c) = f.mapH i (f.toPull M) c := f.descLin_toPull ..

theorem cohomologyBaseChange_bijective (flat : f.ring.Flat) (hf : X.irr.map f.ring ≤ Y.irr.radical) : Bijective (f.cohomologyBaseChange i M) := by
  let := f.ring.toAlgebra
  have : Module.Flat X.A Y.A := flat
  let v (L : Type) [AddCommGroup L] [Module X.A L] : L ⊗[X.A] Y.A →ₛₗ[f.ring] f.Pull L :=
    ⟨(TensorProduct.comm X.A L Y.A).toAddHom, fun a x => ((TensorProduct.comm X.A L Y.A).map_smul a x).trans (algebraMap_smul Y.A a _).symm⟩
  have b (L : Type) [AddCommGroup L] [Module X.A L] : Bijective (v L) := (TensorProduct.comm X.A L Y.A).bijective
  have e (L : Type) [AddCommGroup L] [Module X.A L] (m : L) (b : Y.A) : v L (m ⊗ₜ b) = b • f.toPull L m := tmul_eq_smul_one_tmul b m
  clear_value v
  rw [← Bijective.of_comp_iff _ (b _)]
  convert (f.mapH_bijective hf _ (b M) i).comp (X.tensorH M i X.A Y.A).bijective using 1
  ext x
  dsimp only [Function.comp_apply]
  induction x with
  | add x y h h' => simp only [map_add, h, h']
  | tmul c x =>
    rw [tensorH_apply, toTensorH_tmul, f.mapH_natural (f.toPull M) _ _ (x • .id) fun m => e M m x]
    simp [e]
end

variable [Algebra k K] [f.Linear]

section
variable {M N : Type} [AddCommGroup M] [Module X.A M] [Module k M] [IsScalarTower k X.A M] [AddCommGroup N] [Module Y.A N] [Module K N]
  [IsScalarTower K Y.A N] (u : M →ₛₗ[f.ring] N)

def scalars : K ⊗[k] M →ₗ[K] N :=
  letI := Module.compHom N (algebraMap k K)
  have : IsScalarTower k K N := .of_algebraMap_smul fun _ _ => rfl
  LinearMap.liftBaseChange (R := k) K ⟨u.toAddHom, fun c m =>
    show u (c • m) = algebraMap k K c • u m by rw [← algebraMap_smul X.A, map_smulₛₗ, Linear.commutes, algebraMap_smul]⟩

@[simp] theorem scalars_tmul (a : K) (m : M) : f.scalars u (a ⊗ₜ m) = a • u m := rfl

theorem scalars_mapH_bijective [Module.Flat k K] (hf : X.irr.map f.ring ≤ Y.irr.radical) (b : Bijective (f.scalars u)) (i : ℕ) :
    Bijective (f.scalars (f.mapH i u)) := by
  let v : M ⊗[k] K →ₛₗ[f.ring] N := ⟨⟨fun x => f.scalars u (TensorProduct.comm k M K x), by simp⟩, fun a x => by
    induction x with
    | add x y h h' => simp_all
    | tmul m c => simp [smul_tmul', smul_comm c]⟩
  rw [← Bijective.of_comp_iff _ (TensorProduct.comm k _ K).bijective]
  convert (f.mapH_bijective hf v (b.comp (TensorProduct.comm k M K).bijective) i).comp (X.tensorH M i k K).bijective using 1
  ext x
  dsimp only [Function.comp_apply]
  induction x with
  | add x y h h' => simp only [map_add, h, h']
  | tmul c x =>
    rw [tensorH_apply, toTensorH_tmul, f.mapH_natural u _ _ (algebraMap K Y.A x • .id) fun m => (algebraMap_smul Y.A x (u m)).symm,
      Variety.mapH_smul]
    simp
end

structure Extends (M : X.Mod) (N : Y.Mod) where
  map : M →ₛₗ[f.ring] N
  mem (g : X.G) : ∀ m ∈ M.deg g, map m ∈ N.deg (f.deg g)
  bijective : Bijective (f.scalars map)
  irr_le : X.irr.map f.ring ≤ Y.irr.radical
  injective : Injective f.deg

namespace Extends
variable {f} {M : X.Mod} {N : Y.Mod} (E : f.Extends M N) {g : X.G} {i : ℕ}

theorem scalars_mem (x : K ⊗[k] M.deg g) : f.scalars E.map ((M.deg g).subtype.baseChange K x) ∈ N.deg (f.deg g) := by
  induction x with
  | add x y h h' => simpa using add_mem h h'
  | tmul a m => exact Submodule.smul_mem _ a (E.mem g m m.2)

def part (g : X.G) : K ⊗[k] M.deg g ≃ₗ[K] N.deg (f.deg g) :=
  .ofBijective ((f.scalars E.map ∘ₗ (M.deg g).subtype.baseChange K).codRestrict _ E.scalars_mem) <| by
    let p := (M.proj g).codRestrict _ (M.proj_mem g)
    have inv : p.baseChange K ∘ₗ (M.deg g).subtype.baseChange K = .id := by
      rw [← LinearMap.baseChange_comp, show p ∘ₗ (M.deg g).subtype = .id from LinearMap.ext fun m => Subtype.ext (M.proj_of_mem m.2),
        LinearMap.baseChange_id]
    refine ⟨fun x y e => LinearMap.injective_of_comp_eq_id _ _ inv (E.bijective.1 (congrArg Subtype.val e)), fun n => ?_⟩
    obtain ⟨x, e⟩ := E.bijective.2 n
    refine ⟨p.baseChange K x, Subtype.ext ?_⟩
    rw [← N.proj_of_mem n.2, ← e, LinearMap.codRestrict_apply]
    clear e
    induction x with
    | add x y h h' => simp only [map_add, h, h']
    | tmul a m => simp [p, M.proj_comm N E.map E.injective E.mem]

@[simp] theorem part_tmul (a : K) (m : M.deg g) : (E.part g (a ⊗ₜ m)).1 = a • E.map m := rfl

protected def H [Module.Flat k K] (i : ℕ) : f.Extends (M.H i) (N.H i) :=
  ⟨f.mapH i E.map, fun _ _ => f.mapH_mem _ E.mem, f.scalars_mapH_bijective _ E.irr_le E.bijective i, E.irr_le, E.injective⟩

@[simp] theorem H_map [Module.Flat k K] : (E.H i).map = f.mapH i E.map := rfl

include E

theorem eq_bot (h : M.deg g = ⊥) : N.deg (f.deg g) = ⊥ := by
  rw [← Submodule.subsingleton_iff_eq_bot] at h ⊢
  exact (E.part g).symm.toEquiv.subsingleton

theorem eq_bot_iff [Module.FaithfullyFlat k K] : N.deg (f.deg g) = ⊥ ↔ M.deg g = ⊥ := by
  simp only [← Submodule.subsingleton_iff_eq_bot, ← (E.part g).toEquiv.subsingleton_congr, Module.FaithfullyFlat.subsingleton_tensorProduct_iff_right]

theorem bijective_toH_part_iff_lTensor [Module.Flat k K] : Bijective (N.toH.part (f.deg g)) ↔ Bijective ((M.toH.part g).lTensor K) := by
  rw [← Bijective.of_comp_iff _ (E.part g).bijective, ← ((E.H 0).part g).bijective.of_comp_iff' ((M.toH.part g).lTensor K)]
  refine iff_of_eq (congrArg _ (funext fun x => ?_))
  dsimp only [Function.comp_apply]
  induction x with
  | add x y h h' => simp only [map_add, h, h']
  | tmul a m => exact Subtype.ext (show Y.toH N (a • E.map m) = a • f.mapH 0 E.map (X.toH M m) by simp)

theorem good [Module.Flat k K] (h : M.Good g) : N.Good (f.deg g) :=
  Mod.good_iff_part.2 ⟨E.bijective_toH_part_iff_lTensor.2 ((LinearEquiv.ofBijective _ (Mod.good_iff_part.1 h).1).lTensor K).bijective,
    fun i => (E.H _).eq_bot (h.higher i)⟩

theorem good_iff [Module.FaithfullyFlat k K] : N.Good (f.deg g) ↔ M.Good g := by
  simp only [Mod.good_iff_part, E.bijective_toH_part_iff_lTensor, Module.FaithfullyFlat.lTensor_bijective_iff_bijective]
  exact and_congr_right' (forall_congr' fun i => (E.H _).eq_bot_iff)

omit E
variable {k K : Type} [Field k] [Field K] [Algebra k K] {X : Variety k} {Y : Variety K} {f : Map Y X} [f.Linear] {M : X.Mod} {N : Y.Mod}

theorem h_eq (E : f.Extends M N) (i : ℕ) (g : X.G) : N.h i (f.deg g) = M.h i g := ((E.H i).part g).symm.finrank_eq.trans Module.finrank_baseChange
theorem euler (E : f.Extends M N) (g : X.G) : N.euler (f.deg g) = M.euler g := by simp only [Mod.euler, E.h_eq]

end Extends
end Map

variable (K : Type) [CommRing K] [Algebra k K]

theorem scalars_toPull (M : Type) [AddCommGroup M] [Module X.A M] [Module k M] [IsScalarTower k X.A M] :
    Bijective ((X.extendMap K).scalars ((X.extendMap K).toPull M)) := by
  let A : Algebra X.A (K ⊗[k] X.A) := (X.extendMap K).ring.toAlgebra
  have : IsScalarTower k X.A (K ⊗[k] X.A) := .of_algebraMap_eq fun c => (Algebra.TensorProduct.includeRight.commutes c).symm
  have : Algebra.IsPushout k K X.A (K ⊗[k] X.A) := ⟨isBaseChange k X.A K⟩
  let e : K ⊗[k] M ≃+ (X.extendMap K).Pull M := (Algebra.IsPushout.cancelBaseChange k K X.A (K ⊗[k] X.A) M).symm.toAddEquiv
  convert e.bijective using 1
  ext x
  induction x with
  | add x y h h' => simp only [map_add, h, h']
  | tmul a m => exact ((Algebra.IsPushout.cancelBaseChange_symm_tmul k K X.A (K ⊗[k] X.A) M a m).trans (tmul_eq_smul_one_tmul _ m)).symm

variable (X) in
def extends_O : (X.extendMap K).Extends X.O (X.extend K).O where
  map := (X.extendMap K).ring.toSemilinearMap
  mem _ _ := (X.extendMap K).map_mem
  bijective := by
    have : (X.extendMap K).scalars (X.extendMap K).ring.toSemilinearMap = (LinearMap.id : K ⊗[k] X.A →ₗ[K] _) :=
      AlgebraTensorModule.ext fun a m => (tmul_eq_smul_one_tmul a m).symm
    exact this ▸ bijective_id
  irr_le := Ideal.le_radical
  injective := injective_id

def Mod.extends_pull (M : X.Mod) : (X.extendMap K).Extends M ((X.extendMap K).pull M) :=
  ⟨(X.extendMap K).toPull M, fun _ _ => (X.extendMap K).toPull_mem, scalars_toPull K M, Ideal.le_radical, injective_id⟩

variable [Module.Flat k K] (i : ℕ)

variable (X) in
def extendH (M : Type) [AddCommGroup M] [Module X.A M] : K ⊗[k] X.H i M ≃ₗ[K] (X.extend K).H i ((X.extendMap K).Pull M) :=
  .ofBijective ((X.extendMap K).scalars ((X.extendMap K).mapH i ((X.extendMap K).toPull M))) <|
    letI := Module.compHom M (algebraMap k X.A)
    have : IsScalarTower k X.A M := .of_algebraMap_smul fun _ _ => rfl
    Map.scalars_mapH_bijective _ _ Ideal.le_radical (scalars_toPull K M) i

theorem extendH_tmul (M : Type) [AddCommGroup M] [Module X.A M] (a : K) (c : X.H i M) :
    X.extendH K i M (a ⊗ₜ c) = a • (X.extendMap K).mapH i ((X.extendMap K).toPull M) c := rfl

namespace Mod
variable (M : X.Mod) (g : X.G)

def extendH : K ⊗[k] (M.H i).deg g ≃ₗ[K] (((X.extendMap K).pull M).H i).deg g := ((M.extends_pull K).H i).part g

theorem extendH_tmul (a : K) (c : (M.H i).deg g) :
    (M.extendH K i g (a ⊗ₜ c)).1 = a • (X.extendMap K).mapH i ((X.extendMap K).toPull M) c := rfl

variable {M g} in
theorem Good.extend (h : M.Good g) : ((X.extendMap K).pull M).Good g := (M.extends_pull K).good h

variable {k : Type} [Field k] {X : Variety k} (K : Type) [Field K] [Algebra k K] (M : X.Mod)

theorem h_extend (i : ℕ) (g : X.G) : ((X.extendMap K).pull M).h i g = M.h i g := (M.extends_pull K).h_eq i g
theorem euler_extend (g : X.G) : ((X.extendMap K).pull M).euler g = M.euler g := (M.extends_pull K).euler g

end Mod
end RamanujanBound.Variety
