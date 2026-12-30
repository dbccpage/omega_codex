import Gln.GaussianModel.Ramanujan.Variety.GradedModule.Basic

noncomputable section
namespace RamanujanBound.Variety
open CategoryTheory Function
variable {k : Type} [CommRing k] {X : Variety k} {g h l : X.G}

local notation:60 f " ⬝ " x:60 => @DFunLike.coe (no_index _) (no_index _) (no_index _) _ f (no_index x)

structure Parts (X : Variety k) (V : X.G → Type) [∀ g, AddCommGroup (V g)] [∀ g, Module k (V g)] where
  act {g h l : X.G} : g + h = l → X.deg g →ₗ[k] V h →ₗ[k] V l
  one_act {h : X.G} (v : V h) : act (zero_add h) ⟨1, X.one_mem⟩ v = v
  mul_act {g g' h l n : X.G} (e' : g' + h = l) (e : g + l = n) (a : X.deg g) (b : X.deg g') (v : V h) :
    act (by rw [add_assoc, e', e]) ⟨a * b, X.mul_mem a.2 b.2 rfl⟩ v = act e a (act e' b v)

namespace Parts
variable {V : X.G → Type} [∀ g, AddCommGroup (V g)] [∀ g, Module k (V g)] (P : X.Parts V)

theorem of_act (e : g + h = l) (a : X.deg g) (v : V h) : DirectSum.lof k _ V l (P.act e a v) = DirectSum.lof k _ V (g + h) (P.act rfl a v) := by
  subst e; rfl

def actSum (g : X.G) : X.deg g →ₗ[k] Module.End k (DirectSum X.G V) :=
  (DirectSum.toModule k _ _ fun h => ((P.act (h := h) rfl).compr₂ (DirectSum.lof k _ V (g + h))).flip).flip

theorem actSum_of (a : X.deg g) (v : V h) : P.actSum g a (DirectSum.lof k _ V h v) = DirectSum.lof k _ V (g + h) (P.act rfl a v) := by
  simp [actSum]

def action : X.A →ₐ[k] Module.End k (DirectSum X.G V) :=
  (DirectSum.toAlgebra k (fun g => X.deg g) P.actSum
    (DirectSum.linearMap_ext _ fun h => LinearMap.ext fun v =>
      (P.actSum_of _ v).trans <| (P.of_act (zero_add h) _ v).symm.trans (congrArg _ (P.one_act v)))
    fun a b => DirectSum.linearMap_ext _ fun h => LinearMap.ext fun v => by
      simp only [LinearMap.comp_apply, Module.End.mul_apply, actSum_of, ← P.mul_act]
      exact (P.of_act _ _ v).symm).comp (DirectSum.decomposeAlgEquiv X.deg).toAlgHom

theorem action_coe (a : X.deg g) : P.action a = P.actSum g a := by
  simp only [action, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, DirectSum.decomposeAlgEquiv_apply, DirectSum.decompose_coe]
  exact DirectSum.toAddMonoid_of (fun g => (P.actSum g).toAddMonoidHom) g a

def Total (_ : X.Parts V) : Type := DirectSum X.G V

instance : AddCommGroup P.Total := inferInstanceAs (AddCommGroup (DirectSum X.G V))
instance : Module k P.Total := inferInstanceAs (Module k (DirectSum X.G V))
instance : Module X.A P.Total := Module.compHom (DirectSum X.G V) P.action.toRingHom
instance : IsScalarTower k X.A P.Total := .of_algebraMap_smul fun c x => LinearMap.congr_fun (P.action.commutes c) x

def of (g : X.G) : V g →ₗ[k] P.Total := DirectSum.lof k _ V g

def component (g : X.G) : P.Total →ₗ[k] V g := DirectSum.component k _ V g

@[simp] theorem component_of (v : V g) : P.component g (P.of g v) = v := DirectSum.component.lof_self k (M := V) g v
theorem component_of_ne (v : V h) (n : h ≠ g) : P.component g (P.of h v) = 0 := DirectSum.of_eq_of_ne (β := V) _ _ _ n.symm
theorem of_injective (g : X.G) : Injective (P.of g) := LeftInverse.injective P.component_of

theorem smul_of (e : g + h = l) {a : X.A} (ha : a ∈ X.deg g) (v : V h) : a • P.of h v = P.of l (P.act e ⟨a, ha⟩ v) := by
  subst e
  exact (LinearMap.congr_fun (P.action_coe ⟨a, ha⟩) _).trans (P.actSum_of _ v)

@[elab_as_elim] theorem induction {C : P.Total → Prop} (of : ∀ g v, C (P.of g v)) (add : ∀ x y, C x → C y → C (x + y)) (x : P.Total) : C x :=
  DirectSum.induction_on (β := V) x (map_zero (P.of 0) ▸ of 0 0 : C 0) of add

end Parts

namespace Mod
variable {V : X.G → Type} [∀ g, AddCommGroup (V g)] [∀ g, Module k (V g)] {M N : X.Mod}

abbrev ofParts (P : X.Parts V) : X.Mod where
  carrier := P.Total
  deg g := (P.of g).range
  internal := isInternal_of_proj
    (Submodule.eq_top_iff'.2 (P.induction (fun g v => Submodule.mem_iSup_of_mem g ⟨v, rfl⟩) fun _ _ => add_mem))
    fun g => ⟨(P.of g ∘ₗ P.component g).toAddMonoidHom, by
      rintro h _ ⟨v, rfl⟩
      obtain rfl | n := eq_or_ne h g <;> simp [P.component_of_ne, *]⟩
  smul_mem := by
    rintro g h a _ ha ⟨v, rfl⟩
    exact ⟨_, (P.smul_of rfl ha v).symm⟩

def addOfParts (M : X.Mod) {T : Type*} [AddCommMonoid T] (u : ∀ g, M.deg g →+ T) : M →+ T :=
  (DirectSum.toAddMonoid u).comp (DirectSum.decomposeAddEquiv M.deg).toAddMonoidHom

theorem addOfParts_apply {T : Type*} [AddCommMonoid T] (u : ∀ g, M.deg g →+ T) {m : M} (hm : m ∈ M.deg g) : M.addOfParts u m = u g ⟨m, hm⟩ := by
  simp [addOfParts, DirectSum.decompose_of_mem M.deg hm]

@[simps] def linearOf (M : X.Mod) {B T : Type*} [Semiring B] [AddCommMonoid T] [Module B T] (σ : X.A →+* B) (u : M →+ T)
    (e : ∀ g h, ∀ a ∈ X.deg g, ∀ m ∈ M.deg h, u (a • m) = σ a • u m) : M →ₛₗ[σ] T where
  toFun := u
  map_add' := u.map_add
  map_smul' a m := by
    induction a using X.O.induction with
    | add a b ha hb => simp only [add_smul, map_add, ha, hb]
    | mem g a ha => exact M.induction (fun h m => e g h a ha m) (by simp +contextual) m

def homOfParts (u : ∀ g, M.deg g →+ N.deg g)
    (e : ∀ g h a (ha : a ∈ X.deg g) (m : M.deg h), u (g + h) ⟨a • m.1, M.smul_mem ha m.2⟩ = a • (u h m).1) : M ⟶ N where
  hom := M.linearOf (.id _) (M.addOfParts fun g => (N.deg g).subtype.toAddMonoidHom.comp (u g)) fun g h a ha m hm => by
    rw [addOfParts_apply _ hm, addOfParts_apply _ (M.smul_mem ha hm)]
    exact e g h a ha ⟨m, hm⟩
  map_mem hm := by rw [linearOf_apply, addOfParts_apply _ hm]; exact (u _ _).2

theorem homOfParts_apply (u : ∀ g, M.deg g →+ N.deg g) (e) {m : M} (hm : m ∈ M.deg g) : homOfParts u e m = u g ⟨m, hm⟩ :=
  addOfParts_apply (fun g => (N.deg g).subtype.toAddMonoidHom.comp (u g)) hm

end Mod

namespace Parts
open Variety.Mod
variable {V W : X.G → Type} [∀ g, AddCommGroup (V g)] [∀ g, Module k (V g)] [∀ g, AddCommGroup (W g)] [∀ g, Module k (W g)]
  (P : X.Parts V) (Q : X.Parts W) {M : X.Mod}

theorem of_mem (v : V g) : P.of g v ∈ (ofParts P).deg g := ⟨v, rfl⟩

def equiv (g : X.G) : V g ≃ₗ[k] (ofParts P).deg g := .ofInjective _ (P.of_injective g)

@[simp] theorem equiv_apply (v : V g) : P.equiv g v = P.of g v := rfl
@[simp] theorem equiv_symm_of (v : V g) (h) : (P.equiv g).symm ⬝ ⟨P.of g v, h⟩ = v := (P.equiv g).symm_apply_apply v

theorem hom_ext {u v : ofParts P ⟶ M} (e : ∀ g x, u (P.of g x) = v (P.of g x)) : u = v := hom_ext' fun g _ ⟨x, h⟩ => h ▸ e g x

def desc (M : X.Mod) (u : ∀ g, V g →+ M) (mem : ∀ g v, u g v ∈ M.deg g) (e : ∀ g h (a : X.deg g) v, u (g + h) (P.act rfl a v) = a.1 • u h v) :
    ofParts P ⟶ M :=
  homOfParts (fun g => ((u g).codRestrict _ (mem g)).comp (P.equiv g).symm.toAddMonoidHom) <| by
    rintro g h a ha ⟨_, v, rfl⟩
    refine (congrArg (u _) ?_).trans ((e g h ⟨a, ha⟩ v).trans congr(a • u h $((P.equiv_symm_of v ⟨v, rfl⟩).symm)))
    exact (P.equiv _).symm_apply_eq.2 (Subtype.ext (P.smul_of rfl ha v))

@[simp] theorem desc_of (u : ∀ g, V g →+ M) (mem e) (v : V g) : (P.desc M u mem e).hom ⬝ P.of g v = u g v :=
  (homOfParts_apply _ _ (P.of_mem v)).trans (congrArg (u g) (P.equiv_symm_of v _))

def lift (M : X.Mod) (u : ∀ g, M.deg g →+ V g)
    (e : ∀ g h (a : X.deg g) (m : M.deg h), u (g + h) ⟨a.1 • m.1, M.smul_mem a.2 m.2⟩ = P.act rfl a (u h m)) : M ⟶ ofParts P :=
  homOfParts (fun g => (P.equiv g).toAddMonoidHom.comp (u g)) fun g h a ha m =>
    (congrArg (P.of _) (e g h ⟨a, ha⟩ m)).trans (P.smul_of rfl ha _).symm

theorem lift_apply (u : ∀ g, M.deg g →+ V g) (e) {m : M} (hm : m ∈ M.deg g) : P.lift M u e m = P.of g (u g ⟨m, hm⟩) := homOfParts_apply _ _ hm

def map (u : ∀ g, V g →+ W g) (e : ∀ g h (a : X.deg g) v, u (g + h) (P.act rfl a v) = Q.act rfl a (u h v)) : ofParts P ⟶ ofParts Q :=
  P.desc _ (fun g => (Q.of g).toAddMonoidHom.comp (u g)) (fun _ _ => Q.of_mem _) fun g h a v =>
    (congrArg (Q.of _) (e g h a v)).trans (Q.smul_of rfl a.2 _).symm

@[simp] theorem map_of (u : ∀ g, V g →+ W g) (e) (v : V g) : P.map Q u e (P.of g v) = Q.of g (u g v) := P.desc_of ..

end Parts
end RamanujanBound.Variety
