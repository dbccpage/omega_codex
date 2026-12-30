import Gln.GaussianModel.Ramanujan.Variety.GradedModule.InverseImage
import Gln.GaussianModel.Ramanujan.Variety.GradedModule.GradedPieces

noncomputable section
namespace RamanujanBound.Variety.Map
open CategoryTheory Function TensorProduct Variety.Mod
variable {k k' k'' : Type} [CommRing k] [CommRing k'] [CommRing k''] {X : Variety k} {Y : Variety k'} {W : Variety k''} (f : Map Y X)
  (N : Y.Mod) {N' N'' : Y.Mod} {M : X.Mod} {g h : X.G}

local notation:60 f " ⬝ " x:60 => @DFunLike.coe (no_index _) (no_index _) (no_index _) _ f (no_index x)

def PushPart (g : X.G) : Type := N.deg (f.deg g)

instance : AddCommGroup (f.PushPart N g) := (N.deg (f.deg g)).addCommGroup

instance : Module k (f.PushPart N g) :=
  letI := Module.compHom N (f.ring.comp (algebraMap k X.A))
  Submodule.module (⟨(N.deg (f.deg g)).toAddSubmonoid, fun c _ h =>
    N.smul_mem' (f.map_mem (SetLike.algebraMap_mem_graded X.deg c)) h (by simp)⟩ : Submodule k N)

def pushParts : X.Parts (f.PushPart N) where
  act e := .mk₂ k (fun a n => ⟨f.ring a • n.1, N.smul_mem' (f.map_mem a.2) n.2 (by rw [← e, map_add])⟩)
    (fun a b n => Subtype.ext ((congrArg (· • n.1) (f.ring.map_add a b)).trans (add_smul ..)))
    (fun c a n => Subtype.ext (show f.ring (c • a.1) • n.1 = f.ring (algebraMap k _ c) • f.ring a • n.1 by rw [Algebra.smul_def, map_mul, mul_smul]))
    (fun a m n => Subtype.ext (smul_add _ m.1 n.1)) fun c a n => Subtype.ext (smul_comm (f.ring a) (f.ring (algebraMap k _ c)) n.1)
  one_act n := Subtype.ext (show f.ring 1 • n.1 = n.1 by simp)
  mul_act _ _ a b n := Subtype.ext (show f.ring (a * b) • n.1 = f.ring a • f.ring b • n.1 by rw [map_mul, mul_smul])

def push : X.Mod := ofParts (f.pushParts N)

def toPush (g : X.G) : N.deg (f.deg g) →+ f.push N := ((f.pushParts N).of g).toAddMonoidHom

theorem mem_push {x : f.push N} : x ∈ (f.push N).deg g ↔ ∃ n, f.toPush N g n = x := .rfl
@[simp] theorem toPush_mem (n : N.deg (f.deg g)) : f.toPush N g ⬝ n ∈ (f.push N).deg g := ⟨n, rfl⟩

theorem exists_fromPush : ∃ u : f.push N →ₛₗ[f.ring] N, ∀ g n, u (f.toPush N g n) = n := by
  obtain ⟨u, e⟩ : ∃ u : f.push N →+ N, ∀ g n, u (f.toPush N g n) = n :=
    ⟨_, DirectSum.toAddMonoid_of fun g => (N.deg (f.deg g)).subtype.toAddMonoidHom⟩
  refine ⟨(f.push N).linearOf f.ring u ?_, e⟩
  rintro g h a ha _ ⟨n, rfl⟩
  exact (congrArg u ((f.pushParts N).smul_of rfl ha n)).trans ((e _ _).trans (congrArg (f.ring a • ·) (e h n).symm))

def fromPush : f.push N →ₛₗ[f.ring] N := (f.exists_fromPush N).choose

@[simp] theorem fromPush_toPush (n : N.deg (f.deg g)) : f.fromPush N ⬝ f.toPush N g n = n.1 := (f.exists_fromPush N).choose_spec g n

attribute [irreducible] push toPush

variable {N}

theorem fromPush_mem {x : f.push N} (hx : x ∈ (f.push N).deg g) : f.fromPush N x ∈ N.deg (f.deg g) := by
  obtain ⟨n, rfl⟩ := (f.mem_push N).1 hx
  simp

theorem toPush_fromPush {x : f.push N} (hx : x ∈ (f.push N).deg g) : f.toPush N g ⟨_, f.fromPush_mem hx⟩ = x := by
  obtain ⟨n, rfl⟩ := (f.mem_push N).1 hx
  simp

theorem push_eq {x y : f.push N} (hx : x ∈ (f.push N).deg g) (hy : y ∈ (f.push N).deg g) (e : f.fromPush N x = f.fromPush N y) : x = y := by
  rw [← f.toPush_fromPush hx, ← f.toPush_fromPush hy]
  simp only [e]

theorem push_ext {u v : M ⟶ f.push N} (e : ∀ m, f.fromPush N (u m) = f.fromPush N (v m)) : u = v :=
  hom_ext' fun _ m h => f.push_eq (u.map_mem h) (v.map_mem h) (e m)

theorem fromPush_smul [Algebra k k'] [f.Linear] (c : k) (x : f.push N) : f.fromPush N (c • x) = algebraMap k k' c • f.fromPush N x := by
  rw [← algebraMap_smul X.A c x, LinearMap.map_smulₛₗ, Linear.commutes, algebraMap_smul]

variable (N)

theorem fromPush_injective (i : Function.Injective f.deg) : Function.Injective (f.fromPush N) := (injective_iff_map_eq_zero _).2 fun x e =>
  (f.push N).mem_of_proj_mem (S := ⊥) fun g => f.push_eq (proj_mem ..) (zero_mem _) <| by
    simp [← (f.push N).proj_comm N (f.fromPush N) i fun _ _ => f.fromPush_mem, e]

theorem fromPush_surjective (s : Surjective f.deg) : Surjective (f.fromPush N) :=
  N.induction (s.forall.2 fun g n h => ⟨f.toPush N g ⟨n, h⟩, by simp⟩) fun _ _ ⟨x, a⟩ ⟨y, b⟩ => ⟨x + y, by simp [a, b]⟩

@[simps] def pushEquiv (g : X.G) : (f.push N).deg g ≃+ N.deg (f.deg g) where
  toFun x := ⟨f.fromPush N x, f.fromPush_mem x.2⟩
  invFun n := ⟨f.toPush N g n, by simp⟩
  left_inv x := Subtype.ext (f.toPush_fromPush x.2)
  right_inv n := by simp
  map_add' := by simp

@[simps!] def pushLinearEquiv {Y : Variety k} (f : Map Y X) [f.Linear] (N : Y.Mod) (g : X.G) : (f.push N).deg g ≃ₗ[k] N.deg (f.deg g) :=
  (f.pushEquiv N g).toLinearEquiv fun c x => Subtype.ext (f.fromPush_smul c x.1)

variable (M)

theorem exists_pushLift (u : M →ₛₗ[f.ring] N) (h : ∀ g, ∀ m ∈ M.deg g, u m ∈ N.deg (f.deg g)) :
    ∃ v : M ⟶ f.push N, ∀ m, f.fromPush N (v m) = u m := by
  let v (g) : M.deg g →+ (f.push N).deg g := (f.pushEquiv N g).symm.toAddMonoidHom.comp (.mk' (fun m => ⟨u m, h g m m.2⟩) (by simp))
  have e (g m) : f.fromPush N (v g m) = u m := f.fromPush_toPush N _
  refine ⟨homOfParts v fun g l a ha m => f.push_eq (v _ _).2 (smul_mem _ ha (v _ _).2) (by simp [e]), M.induction (fun g m hm => ?_) (by simp +contextual)⟩
  rw [homOfParts_apply _ _ hm, e]

def pushLift (u : M →ₛₗ[f.ring] N) (h : ∀ g, ∀ m ∈ M.deg g, u m ∈ N.deg (f.deg g)) : M ⟶ f.push N := (f.exists_pushLift N M u h).choose

@[simp] theorem fromPush_pushLift (u h) (m : M) : f.fromPush N ⬝ f.pushLift N M u h m = u m := (f.exists_pushLift N M u h).choose_spec m

abbrev unit : M ⟶ f.push (f.pull M) := f.pushLift _ M (f.toPull M) fun _ _ => f.toPull_mem
abbrev counit : f.pull (f.push N) ⟶ N := f.pullDesc _ N (f.fromPush N) fun _ _ => f.fromPush_mem

variable {M N}

def pushMap (u : N ⟶ N') : f.push N ⟶ f.push N' := f.pushLift N' _ (u.hom.comp (f.fromPush N)) fun _ _ h => u.map_mem (f.fromPush_mem h)

@[simp] theorem fromPush_pushMap (u : N ⟶ N') (x : f.push N) : f.fromPush N' ⬝ f.pushMap u x = u (f.fromPush N x) := fromPush_pushLift ..

@[simp] theorem pushMap_toPush (u : N ⟶ N') (n) : (f.pushMap u).hom ⬝ f.toPush N g n = f.toPush N' g (u.part _ n) :=
  f.push_eq (Hom.map_mem _ (f.toPush_mem N n)) (by simp) (by simp)

abbrev pushFunctor : Y.Mod ⥤ X.Mod where
  obj := f.push
  map := f.pushMap
  map_id _ := f.push_ext (by simp)
  map_comp _ _ := f.push_ext (by simp)

instance : f.pushFunctor.Additive := ⟨f.push_ext (by simp)⟩
instance {Y : Variety k} (f : Map Y X) [f.Linear] : f.pushFunctor.Linear k := ⟨fun _ _ => f.push_ext (by simp [fromPush_smul])⟩

abbrev pushCongr (e : N ≅ N') : f.push N ≅ f.push N' := f.pushFunctor.mapIso e

theorem pushMap_injective {u : N ⟶ N'} (i : Function.Injective u.hom) : Function.Injective (f.pushMap u).hom :=
  (injective_iff _).2 fun _ _ h e => f.push_eq h (zero_mem _) (i (by simpa using congrArg (f.fromPush N') e))

theorem exists_pushMap (u : N ⟶ N') {y : f.push N'} (h : y ∈ (f.push N').deg g) (e : ∃ n, u n = f.fromPush N' y) : ∃ x, f.pushMap u x = y := by
  obtain ⟨n, hn, e⟩ := exists_preimage u (f.fromPush_mem h) e
  exact ⟨f.toPush N g ⟨n, hn⟩, f.push_eq (by simp) h (by simpa)⟩

theorem pushMap_surjective {u : N ⟶ N'} (s : Surjective u.hom) : Surjective (f.pushMap u).hom :=
  (surjective_iff _).2 fun _ _ h => f.exists_pushMap u h (s _)

theorem pushMap_exact {u : N ⟶ N'} {v : N' ⟶ N''} (e : Exact u.hom v.hom) : Exact (f.pushMap u).hom (f.pushMap v).hom :=
  (exact_iff _ _).2 ⟨f.push_ext (by simp [e.apply_apply_eq_zero]), fun _ _ h z =>
    f.exists_pushMap u h ((e _).1 (by simpa using congrArg (f.fromPush N'') z))⟩

@[simps] def adjunction : f.pullFunctor ⊣ f.pushFunctor where
  unit := ⟨f.unit, fun _ _ _ => f.push_ext (by simp)⟩
  counit := ⟨f.counit, fun _ _ _ => f.pull_ext (by simp)⟩
  left_triangle_components _ := f.pull_ext (by simp)
  right_triangle_components _ := f.push_ext (by simp)

instance : f.pullFunctor.IsLeftAdjoint := f.adjunction.isLeftAdjoint
instance : f.pushFunctor.IsRightAdjoint := f.adjunction.isRightAdjoint

variable (M N)

def isoPushOf (u : M →ₛₗ[f.ring] N) (h : ∀ g, Set.BijOn u (M.deg g) (N.deg (f.deg g))) : M ≅ f.push N :=
  isoOfBijective (f.pushLift N M u (by exact fun g m hm => (h g).1 hm))
    ⟨(injective_iff _).2 fun g _ hm e => (h g).injOn hm (zero_mem _) (by rw [← f.fromPush_pushLift N M u fun g => (h g).1, e]; simp),
      (surjective_iff _).2 fun g _ hx => let ⟨m, hm, e⟩ := (h g).surjOn (f.fromPush_mem hx); ⟨m, f.push_eq (Hom.map_mem _ hm) hx ((f.fromPush_pushLift ..).trans e)⟩⟩

@[simp] theorem fromPush_isoPushOf (u h) (m : M) : f.fromPush N ⬝ (f.isoPushOf N M u h).hom m = u m := f.fromPush_pushLift N M u (fun g => (h g).1) m

theorem bijOn_fromPush (g : X.G) : Set.BijOn (f.fromPush N) ((f.push N).deg g) (N.deg (f.deg g)) :=
  ⟨fun _ => f.fromPush_mem, fun _ a _ b => f.push_eq a b, fun n h => ⟨f.toPush N g ⟨n, h⟩, by simp⟩⟩

def pushId : M ≅ (Map.id X).push M := isoPushOf _ M M (LinearMap.id (R := X.A)) fun _ => Set.bijOn_id _

def pushComp (f' : Map W Y) (N : W.Mod) {c : Map W X} (e : f.comp f' = c := by rfl) : f.push (f'.push N) ≅ c.push N :=
  haveI : RingHomCompTriple f.ring f'.ring c.ring := ⟨congr(($e).ring)⟩
  c.isoPushOf N _ ((f'.fromPush N).comp (f.fromPush _)) fun g => by subst e; exact (f'.bijOn_fromPush N _).comp (f.bijOn_fromPush _ g)

@[simp] theorem fromPush_pushComp (f' : Map W Y) (N : W.Mod) {c : Map W X} (e : f.comp f' = c) (x) :
    c.fromPush N ⬝ (f.pushComp f' N e).hom x = f'.fromPush N (f.fromPush _ x) := fromPush_isoPushOf ..

def pushTwist (g : X.G) : (f.push N).twist g ≅ f.push (N.twist (f.deg g)) :=
  f.isoPushOf _ _ (f.fromPush N) fun h => by simpa only [map_add] using f.bijOn_fromPush N (h + g)

@[simp] theorem fromPush_pushTwist (g : X.G) (x) : f.fromPush (no_index (N.twist (f.deg g))) ⬝ (f.pushTwist N g).hom x = f.fromPush N x := fromPush_isoPushOf ..

def projection : M.tensor (f.push N) ⟶ f.push ((f.pull M).tensor N) :=
  f.unit _ ≫ f.pushMap ((f.pullTensor M _).hom ≫ tensorMap (𝟙 _) (f.counit N))

@[simp] theorem fromPush_projection (m : M) (x : f.push N) :
    f.fromPush (no_index ((f.pull M).tensor N)) ⬝ f.projection N M (m ⊗ₜ x) = f.toPull M m ⊗ₜ f.fromPush N x := by
  simp [projection]

theorem exists_projection_inverse (g : X.G) : ∃ v : f.Pull M ⊗[Y.A] N →+ M ⊗[X.A] f.push N,
    ∀ {a b m x}, m ∈ M.deg a → x ∈ (f.push N).deg b → a + b = g → v (f.toPull M m ⊗ₜ f.fromPush N x) = m ⊗ₜ x := by
  let q (l) : N →+ f.push N := (f.toPush N l).comp ((N.proj _).codRestrict _ (N.proj_mem _)).toAddMonoidHom
  have mem (l n) : q l n ∈ (f.push N).deg l := f.toPush_mem ..
  have val (l n) : f.fromPush N (q l n) = N.proj (f.deg l) n := f.fromPush_toPush ..
  clear_value q
  obtain ⟨v, hv⟩ := M.exists_addHom fun a => (LinearMap.toAddMonoidHom'.comp (TensorProduct.mk X.A M (f.push N)).toAddMonoidHom).compl₂ (q (g - a))
  replace hv {a m} (hm : m ∈ M.deg a) (n) : v m n = m ⊗ₜ q (g - a) n := congr($(hv hm) n)
  have bal (a : X.A) (n : N) (m : M) : v m (f.ring a • n) = v (a • m) n := by
    refine X.O.induction (fun c a ha => M.induction (fun l m hm => ?_) (by simp +contextual) m) (by simp +contextual [add_smul]) a
    rw [hv hm, hv (M.smul_mem ha hm), smul_tmul]
    congr 1
    refine f.push_eq (mem ..) (smul_mem' _ ha (mem ..)) ?_
    rw [LinearMap.map_smulₛₗ, val, val, N.proj_smul (f.map_mem ha), ← map_sub, sub_add_eq_sub_sub_swap]
  let _ := f.ring.toAlgebra
  let _ := Module.compHom N f.ring
  have : IsScalarTower X.A Y.A N := .of_algebraMap_smul fun _ _ => rfl
  refine ⟨(liftAddHom v.flip bal).comp ((AlgebraTensorModule.cancelBaseChange X.A Y.A Y.A N M).toAddMonoidHom.comp
    (TensorProduct.comm Y.A (Y.A ⊗[X.A] M) N).toAddMonoidHom), fun {a b m x} hm hx e => (hv hm ((1 : Y.A) • f.fromPush N x)).trans ?_⟩
  rw [one_smul, ← e, add_sub_cancel_left, f.push_eq (mem ..) hx ((val ..).trans (N.proj_of_mem (f.fromPush_mem hx)))]

theorem projection_bijective : Bijective (f.projection N M).hom := by
  refine ⟨(injective_iff _).2 fun g x hx z => ?_, (surjective_iff _).2 fun g y hy => ?_⟩
  · obtain ⟨v, hv⟩ := f.exists_projection_inverse N M g
    suffices v (f.fromPush _ (f.projection N M x)) = x by rw [← this, z, map_zero, map_zero]
    refine tensor_induction hx (fun a b m hm n hn e => ?_) (by simp +contextual only [map_add, implies_true])
    rw [fromPush_projection, hv hm hn e]
  · suffices f.fromPush _ y ∈ ((M.tensor (f.push N)).deg g).toAddSubmonoid.map ((f.fromPush _).comp (f.projection N M).hom) from
      this.imp fun x h => f.push_eq (Hom.map_mem _ h.1) hy h.2
    refine tensor_induction (M := f.pull M) (f.fromPush_mem hy) (fun a b x hx n hn e => ?_) fun _ _ => add_mem
    refine f.pull_induction hx (fun c l s hs m hm q => ?_) fun _ _ a b => by rw [add_tmul]; exact add_mem a b
    refine ⟨m ⊗ₜ f.toPush N (g - l) ⟨s • n, N.smul_mem' hs hn (by rw [map_sub, ← e, ← q]; abel)⟩, M.tmul_mem _ hm (f.toPush_mem ..), ?_⟩
    rw [LinearMap.comp_apply, fromPush_projection, fromPush_toPush, smul_tmul]

end RamanujanBound.Variety.Map
