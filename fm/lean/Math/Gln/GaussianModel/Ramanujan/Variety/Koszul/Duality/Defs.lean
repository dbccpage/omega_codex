import Gln.GaussianModel.Ramanujan.Variety.GradedModules

noncomputable section
namespace RamanujanBound.Variety.Mod
open CategoryTheory Function

variable {k : Type} [Field k] {X : Variety k} (M : X.Mod) {N P : X.Mod} {g h e : X.G}

def functionals (g : X.G) : Submodule k (M →ₗ[k] k) where
  carrier := {f | ∀ h, ∀ m ∈ M.deg h, h + g ≠ 0 → f m = 0}
  zero_mem' := by simp
  add_mem' a b h m hm n := by simp [a h m hm n, b h m hm n]
  smul_mem' c _ a h m hm n := by simp [a h m hm n]

def Shifts (N : X.Mod) (u : M →ₗ[X.A] N) : Prop := ∃ e, u ∈ M.homDeg N e

theorem lsmul_mem_homDeg {a : X.A} (ha : a ∈ X.deg g) : LinearMap.lsmul X.A M a ∈ M.homDeg M g := fun _ _ hm => M.smul_mem' ha hm

theorem shifts_lsmul (t : X.Form) : M.Shifts M (LinearMap.lsmul X.A M t.val) := ⟨_, M.lsmul_mem_homDeg t.mem⟩

def Functional : Type := ↥(⨆ g, M.functionals g)

instance : AddCommGroup M.Functional := inferInstanceAs (AddCommGroup ↥(⨆ g, M.functionals g))
instance : Module k M.Functional := inferInstanceAs (Module k ↥(⨆ g, M.functionals g))

def Functional.lin {M : X.Mod} : M.Functional →ₗ[k] M →ₗ[k] k := Submodule.subtype _

variable {M} {u : M →ₗ[X.A] N} {v : N →ₗ[X.A] P}

@[ext] theorem Functional.ext {f f' : M.Functional} (h : ∀ m, f.lin m = f'.lin m) : f = f' := Subtype.ext (LinearMap.ext h)

theorem Hom.shifts (f : M ⟶ N) : M.Shifts N f.hom := ⟨0, fun _ _ h => by simpa using f.map_mem h⟩

theorem comp_mem_functionals (hu : u ∈ M.homDeg N e) {f : N →ₗ[k] k} (hf : f ∈ N.functionals g) :
    f ∘ₗ u.restrictScalars k ∈ M.functionals (e + g) := fun h m hm n => hf _ _ (hu h m hm) (by rwa [add_assoc])

theorem Shifts.comp_mem (hu : M.Shifts N u) (f : N.Functional) : f.lin ∘ₗ u.restrictScalars k ∈ ⨆ g, M.functionals g :=
  hu.elim fun _ hu => Submodule.iSup_induction _ (motive := fun f => f ∘ₗ u.restrictScalars k ∈ ⨆ g, M.functionals g) f.2
    (fun _ _ hf => Submodule.mem_iSup_of_mem _ (comp_mem_functionals hu hf)) (zero_mem _) fun _ _ => add_mem

instance : SMul X.A M.Functional where
  smul a f := ⟨f.lin ∘ₗ (LinearMap.lsmul X.A M a).restrictScalars k, by
    induction a using X.O.induction with
    | mem g a ha => exact (M.shifts_lsmul ⟨g, a, ha⟩).comp_mem f
    | add a b ha hb => simpa [LinearMap.comp_add] using add_mem ha hb⟩

@[simp] theorem Functional.lin_smul (a : X.A) (f : M.Functional) (m : M) : (a • f).lin m = f.lin (a • m) := rfl

instance : Module X.A M.Functional where
  one_smul _ := by ext; simp
  mul_smul a b _ := by ext; simp [← mul_smul, mul_comm]
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
  add_smul _ _ _ := by ext; simp [add_smul]
  zero_smul _ := by ext; simp

instance : IsScalarTower k X.A M.Functional := .of_algebraMap_smul fun _ _ => by ext; simp

variable (M) in
abbrev kDual : X.Mod where
  carrier := M.Functional
  deg g := (M.functionals g).comap Functional.lin
  internal := by
    refine isInternal_of_proj (Submodule.eq_top_iff'.2 fun ⟨f, hf⟩ => ?_) fun g => ?_
    · induction hf using Submodule.iSup_induction' with
      | mem g f hf => exact Submodule.mem_iSup_of_mem g hf
      | zero => exact Submodule.zero_mem _
      | add _ _ _ _ a b => exact Submodule.add_mem _ a b
    · let p (f : M.Functional) : M.Functional := ⟨f.lin ∘ₗ M.proj (-g), Submodule.mem_iSup_of_mem g fun h m hm n => by
        simp [M.proj_of_ne hm (mt eq_neg_iff_add_eq_zero.1 n)]⟩
      refine ⟨.mk' p fun _ _ => rfl, fun h f hf => Functional.ext fun m => ?_⟩
      change f.lin (M.proj (-g) m) = _
      split_ifs with n
      · induction m using M.induction with
        | add a b ha hb => simp only [map_add, ha, hb]
        | mem l m hm =>
          rw [M.proj_eq_ite hm]
          split_ifs with n'
          exacts [rfl, by rw [map_zero, hf l m hm (n ▸ mt eq_neg_iff_add_eq_zero.2 n')]]
      · exact hf _ _ (M.proj_mem _ _) (mt neg_add_eq_zero.1 (Ne.symm n))
  smul_mem ha hf := comp_mem_functionals (M.lsmul_mem_homDeg ha) hf

theorem Functional.ext_deg {f f' : M.Functional} (hf : f ∈ M.kDual.deg g) (hf' : f' ∈ M.kDual.deg g) (e : h + g = 0)
    (H : ∀ m ∈ M.deg h, f.lin m = f'.lin m) : f = f' := by
  ext m
  induction m using M.induction with
  | add a b ha hb => simp only [map_add, ha, hb]
  | mem l m hm =>
    by_cases n : l + g = 0
    · exact H m (add_right_cancel (n.trans e.symm) ▸ hm)
    · rw [hf l m hm n, hf' l m hm n]

theorem exists_functional (e : h + g = 0) (l : M.deg h →ₗ[k] k) : ∃ f ∈ M.kDual.deg g, ∀ m : M.deg h, Functional.lin f m = l m := by
  have H : l ∘ₗ (M.proj h).codRestrict _ (M.proj_mem h) ∈ M.functionals g := fun d m hm n =>
    (congrArg l (Subtype.ext (M.proj_of_ne hm (by rintro rfl; exact n e)))).trans l.map_zero
  exact ⟨⟨_, Submodule.mem_iSup_of_mem g H⟩, H, fun m => congrArg l (Subtype.ext (M.proj_of_mem m.2))⟩

theorem eq_zero_of_functionals (e : h + g = 0) {m : M} (hm : m ∈ M.deg h) (H : ∀ f ∈ M.kDual.deg g, Functional.lin f m = 0) : m = 0 := by
  refine congrArg Subtype.val ((Module.forall_dual_apply_eq_zero_iff k (⟨m, hm⟩ : M.deg h)).1 fun l => ?_)
  obtain ⟨f, hf, E⟩ := exists_functional e l
  rw [← E, H f hf]

theorem fg_kDual (H : Module.Finite k (M.deg (-g))) : (M.kDual.deg g).FG :=
  Module.Finite.iff_fg.1 <| .of_injective ((M.deg (-g)).dualRestrict ∘ₗ Functional.lin ∘ₗ (M.kDual.deg g).subtype) fun f f' e =>
    Subtype.ext (Functional.ext_deg f.2 f'.2 (neg_add_cancel g) fun m hm => LinearMap.congr_fun e ⟨m, hm⟩)

namespace Shifts

def dual (hu : M.Shifts N u) : N.Functional →ₗ[X.A] M.Functional where
  toFun f := ⟨_, hu.comp_mem f⟩
  map_add' _ _ := rfl
  map_smul' a f := Functional.ext fun m => congrArg f.lin (u.map_smul a m).symm

@[simp] theorem lin_dual (hu : M.Shifts N u) (f : N.Functional) (m : M) : (hu.dual f).lin m = f.lin (u m) := rfl

theorem dual_mem (hu : M.Shifts N u) (he : u ∈ M.homDeg N e) {f : N.Functional} (hf : f ∈ N.kDual.deg g) : hu.dual f ∈ M.kDual.deg (g + e) :=
  add_comm e g ▸ comp_mem_functionals he hf

theorem shifts_dual (hu : M.Shifts N u) : N.kDual.Shifts M.kDual hu.dual := hu.imp fun _ he _ _ => hu.dual_mem he

@[simp] theorem dual_lsmul (t : X.Form) : (M.shifts_lsmul t).dual = LinearMap.lsmul X.A _ t.val := rfl

theorem exists_dual (hu : M.Shifts N u) (he : u ∈ M.homDeg N e) {f : M.Functional} (hf : f ∈ M.kDual.deg g) (z : h + g = 0)
    (H : ∀ m ∈ M.deg h, u m = 0 → f.lin m = 0) : ∃ f' ∈ N.kDual.deg (g - e), hu.dual f' = f := by
  let w : M.deg h →ₗ[k] N.deg (h + e) := (u.restrictScalars k).restrict (he h)
  obtain ⟨l, hl⟩ : f.lin ∘ₗ (M.deg h).subtype ∈ w.dualMap.range := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    exact fun m hm => H m m.2 (congrArg Subtype.val hm)
  obtain ⟨f', hf', E⟩ := exists_functional (g := g - e) (by rw [← z]; abel) l
  exact ⟨f', hf', Functional.ext_deg (sub_add_cancel g e ▸ hu.dual_mem he hf') hf z fun m hm =>
    (E (w ⟨m, hm⟩)).trans (LinearMap.congr_fun hl ⟨m, hm⟩)⟩

theorem surjective (hu : M.Shifts N u) (i : Injective u) : Surjective hu.dual := fun f => by
  change f ∈ hu.dual.range
  have ⟨e, he⟩ := hu
  induction f using M.kDual.induction with
  | add a b ha hb => exact add_mem ha hb
  | mem g f hf => exact (hu.exists_dual he hf (neg_add_cancel g) fun m _ z => by rw [(map_eq_zero_iff u i).1 z, map_zero]).imp fun _ => And.right

theorem proj_eq_zero (hu : M.Shifts N u) {m : M} (z : u m = 0) (g : X.G) : u (M.proj g m) = 0 :=
  hu.elim fun e he => by rw [← M.proj_comm N u (add_left_injective e) he, z, map_zero]

theorem exact (hu : M.Shifts N u) (hv : N.Shifts P v) (E : Function.Exact u v) : Function.Exact hv.dual hu.dual := fun f => by
  refine ⟨fun z => ?_, by rintro ⟨f, rfl⟩; ext; simp [E.apply_apply_eq_zero]⟩
  have ⟨e, he⟩ := hv
  refine N.kDual.mem_of_proj_mem (S := hv.dual.range) fun g =>
    (hv.exists_dual he (N.kDual.proj_mem g f) (neg_add_cancel g) fun n _ hn => ?_).imp fun _ => And.right
  obtain ⟨m, rfl⟩ := (E n).1 hn
  exact congr(Functional.lin $(hu.shifts_dual.proj_eq_zero z g) m)

end Shifts
end RamanujanBound.Variety.Mod
