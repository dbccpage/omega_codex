import Gln.GaussianModel.Ramanujan.Module.Large.Defs

noncomputable section
namespace RamanujanBound.Axes.Hom
open CategoryTheory

variable {G B σ : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike σ B] [AddSubgroupClass σ B] {𝒜 : G → σ} [GradedRing 𝒜]
  {G' B' σ' : Type} [AddCommGroup G'] [Ring B'] [SetLike σ' B'] {𝒜' : G' → σ'}
  {r : ℕ} {𝔸 : Axes 𝒜 r} {𝔸' : Axes 𝒜' r} (φ : Hom 𝔸' 𝔸) {R : Type} [Ring R] (E : GrMod 𝒜' (ModuleCat.{0} R))

def coindPart (a : G) : Submodule R (∀ n, 𝒜 (φ.deg n - a) →+ E.obj n) where
  carrier := {u | ∀ n m, ∀ s ∈ 𝒜' (m - n), ∀ t t', t'.1 = φ.ring s * t.1 → u m t' = E.act n m s (u n t)}
  zero_mem' := by simp
  add_mem' p q n m s h t t' e := by simp [p n m s h t t' e, q n m s h t t' e]
  smul_mem' c _ p n m s h t t' e := by simp [p n m s h t t' e]

def coindAct (a b : G) (x : B) (h : x ∈ 𝒜 (b - a)) : φ.coindPart E a →ₗ[R] φ.coindPart E b where
  toFun u := ⟨fun n => (u.1 n).comp (.mk' (fun t => ⟨t * x, sub_add_sub_cancel _ b a ▸ SetLike.mul_mem_graded t.2 h⟩)
    fun _ _ => Subtype.ext (add_mul ..)), fun n m s hs t t' e => u.2 n m s hs _ _ (by simp [e, mul_assoc])⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

abbrev coindObj : GrMod 𝒜 (ModuleCat.{0} R) :=
  .mk' (fun a => .of R (φ.coindPart E a)) (fun a b x h => ModuleCat.ofHom (φ.coindAct E a b x h))
    (fun a b x y _ _ => by ext u n t; exact (congrArg (u.1 n) (Subtype.ext (mul_add ..))).trans (map_add (u.1 n) _ _))
    (fun a _ => by ext u n t; exact congrArg (u.1 n) (Subtype.ext (mul_one _)))
    fun a b c x y _ _ _ => by ext u n t; exact congrArg (u.1 n) (Subtype.ext (mul_assoc ..).symm)

variable (R) in
abbrev coind : GrMod 𝒜' (ModuleCat.{0} R) ⥤ GrMod 𝒜 (ModuleCat.{0} R) where
  obj := φ.coindObj
  map f := ⟨fun a => ModuleCat.ofHom
    { toFun u := ⟨fun n => (f.app n).hom.toAddMonoidHom.comp (u.1 n), fun n m s h t t' e =>
        (congrArg (f.app m) (u.2 n m s h t t' e)).trans congr($(f.comm n m s) (u.1 n t))⟩
      map_add' _ _ := by ext; simp
      map_smul' _ _ := by ext; simp }, fun _ _ _ => rfl⟩

instance : (φ.coind R).Additive where

variable {E} in
theorem coind_act {a b : G} {x : B} (h : x ∈ 𝒜 (b - a)) (u : φ.coindPart E a) (n t t') (e : t'.1 = t.1 * x) :
    ((φ.coindObj E).act a b x u).1 n t = u.1 n t' := by
  rw [GrMod.mk'_act h]; exact congrArg (u.1 n) (Subtype.ext e.symm)

variable [DecidableEq G'] [AddSubgroupClass σ' B'] [GradedRing 𝒜']

def coindUnit (F : GrMod 𝒜 (ModuleCat.{0} R)) : F ⟶ φ.coindObj (F.restrict φ.deg φ.ring φ.mem) :=
  GrMod.homMk (fun a => ModuleCat.ofHom
    { toFun v := ⟨fun n => .mk' (fun t => F.act a (φ.deg n) t v) (by simp), fun n m s h t t' e => by
        rw [F.restrict_act _ _ _ h]; simp [e, ← F.act_comp t.2]⟩
      map_add' _ _ := by ext; simp
      map_smul' _ _ := by ext; simp }) fun a b x h => by
    ext v n t
    exact congr($(F.act_comp h (φ.deg n) t) v).trans
      (Eq.symm (φ.coind_act h _ n t ⟨t * x, sub_add_sub_cancel _ b a ▸ SetLike.mul_mem_graded t.2 h⟩ rfl))

def coindCounit : (φ.coindObj E).restrict φ.deg φ.ring φ.mem ⟶ E :=
  GrMod.homMk (fun n => ModuleCat.ofHom
    { toFun u := u.1 n ⟨1, (sub_self (φ.deg n)).symm ▸ SetLike.one_mem_graded 𝒜⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }) fun n m s h => by
    have k := map_sub φ.deg m n ▸ φ.mem _ _ h
    rw [GrMod.restrict_act _ _ _ _ h]
    ext u
    exact (φ.coind_act k u m _ ⟨_, k⟩ (one_mul _).symm).trans (u.2 n m s h _ _ (mul_one _).symm)

variable (R) in
def coindAdj : GrMod.restrictF _ φ.deg φ.ring φ.mem ⊣ φ.coind R where
  unit := ⟨φ.coindUnit, fun _ _ f => by
    ext a v; exact Subtype.ext (funext fun n => AddMonoidHom.ext fun t => congr($(f.comm a (φ.deg n) t) v).symm)⟩
  counit.app E := φ.coindCounit E
  counit.naturality _ _ _ := rfl
  left_triangle_components F := by ext n v; exact congr($(F.act_one (φ.deg n)) v)
  right_triangle_components E := by
    ext a u n t; exact φ.coind_act t.2 u n ⟨1, (sub_self (φ.deg n)).symm ▸ SetLike.one_mem_graded 𝒜⟩ t (one_mul _).symm

end RamanujanBound.Axes.Hom
