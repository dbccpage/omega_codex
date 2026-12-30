import Gln.GaussianModel.Ramanujan.Variety.GradedModules

noncomputable section
namespace RamanujanBound.Variety.Mod
open CategoryTheory Function
variable {k : Type} [CommRing k] {X : Variety k} {M N P Q : X.Mod} {g h : X.G} {ι : Type}

local notation:60 f " ⬝ " x:60 => @DFunLike.coe (no_index _) (no_index _) (no_index _) _ f (no_index x)

instance : Zero (M ⟶ N) := ⟨0, fun _ => zero_mem _⟩
instance : Add (M ⟶ N) := ⟨fun u v => ⟨u.hom + v.hom, fun h => add_mem (u.map_mem h) (v.map_mem h)⟩⟩
instance : Neg (M ⟶ N) := ⟨fun u => ⟨-u.hom, fun h => neg_mem (u.map_mem h)⟩⟩
instance : Sub (M ⟶ N) := ⟨fun u v => ⟨u.hom - v.hom, fun h => sub_mem (u.map_mem h) (v.map_mem h)⟩⟩
instance : SMul k (M ⟶ N) := ⟨fun c u => ⟨c • u.hom, fun h => Submodule.smul_mem _ c (u.map_mem h)⟩⟩
instance : SMul ℕ (M ⟶ N) := ⟨fun c u => ⟨c • u.hom, fun h => nsmul_mem (u.map_mem h) c⟩⟩
instance : SMul ℤ (M ⟶ N) := ⟨fun c u => ⟨c • u.hom, fun h => zsmul_mem (u.map_mem h) c⟩⟩

instance : AddCommGroup (M ⟶ N) :=
  Injective.addCommGroup (fun u : M ⟶ N => u.hom) hom_injective rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl

@[simp] theorem hom_zero : (0 : M ⟶ N).hom = 0 := rfl
@[simp] theorem hom_add (u v : M ⟶ N) : (u + v).hom = u.hom + v.hom := rfl
@[simp] theorem hom_neg (u : M ⟶ N) : (-u).hom = -u.hom := rfl
@[simp] theorem hom_sub (u v : M ⟶ N) : (u - v).hom = u.hom - v.hom := rfl
@[simp] theorem hom_smul (c : k) (u : M ⟶ N) : (c • u).hom = c • u.hom := rfl
@[simp] theorem hom_nsmul (c : ℕ) (u : M ⟶ N) : (c • u).hom = c • u.hom := rfl
@[simp] theorem hom_zsmul (c : ℤ) (u : M ⟶ N) : (c • u).hom = c • u.hom := rfl
@[simp] theorem hom_sum {ι : Type*} (s : Finset ι) (u : ι → (M ⟶ N)) : (∑ i ∈ s, u i).hom = ∑ i ∈ s, (u i).hom := by
  induction s using Finset.cons_induction <;> simp [*]

instance : Module k (M ⟶ N) := Injective.module k (AddMonoidHom.mk' (fun u : M ⟶ N => u.hom) hom_add) hom_injective hom_smul
instance instPreadditive : Preadditive X.Mod where
instance instLinear : Linear k X.Mod where

theorem hom_ext' {u v : M ⟶ N} (e : ∀ g, ∀ m ∈ M.deg g, u m = v m) : u = v :=
  hom_ext (M.induction e (by simp +contextual))

theorem mem_of_eq (M : X.Mod) {m : M} (hm : m ∈ M.deg g) (e : g = h := by first | rfl | abel | module) : m ∈ M.deg h := e ▸ hm

def Hom.part (u : M ⟶ N) (g : X.G) : M.deg g →ₗ[k] N.deg g := (u.hom.restrictScalars k).restrict fun _ => u.map_mem

@[simp] theorem part_apply (u : M ⟶ N) (m : M.deg g) : (u.part g ⬝ m).1 = u m := rfl

theorem injective_iff (u : M ⟶ N) : Injective u.hom ↔ ∀ g, ∀ m ∈ M.deg g, u m = 0 → m = 0 :=
  ⟨fun i _ m _ => (map_eq_zero_iff _ i).1, fun e => LinearMap.ker_eq_bot.1 (le_bot_iff.1 (M.le_of_homog e))⟩

theorem surjective_iff (u : M ⟶ N) : Surjective u.hom ↔ ∀ g, ∀ n ∈ N.deg g, ∃ m, u m = n :=
  ⟨fun s _ n _ => s n, fun e => LinearMap.range_eq_top.1 (top_le_iff.1 (N.le_of_homog fun g n hn _ => e g n hn))⟩

theorem exact_iff (u : M ⟶ N) (v : N ⟶ P) : Exact u.hom v.hom ↔ u ≫ v = 0 ∧ ∀ g, ∀ n ∈ N.deg g, v n = 0 → ∃ m, u m = n :=
  ⟨fun e => ⟨hom_ext e.apply_apply_eq_zero, fun _ n _ => (e n).1⟩, fun e =>
    LinearMap.exact_of_comp_eq_zero_of_ker_le_range (congrArg Hom.hom e.1) (N.le_of_homog e.2)⟩

theorem mem_of_injective {u : M ⟶ N} (i : Injective u.hom) {m : M} (hm : u m ∈ N.deg g) : m ∈ M.deg g :=
  M.mem_iff_proj.2 (i (by rw [← proj_hom, N.proj_of_mem hm]))

@[simps] def isoOf (M N : X.Mod) (e : M ≃ₗ[X.A] N) (h : ∀ g, ∀ m ∈ M.deg g, e m ∈ N.deg g) : M ≅ N where
  hom := ⟨e, h _ _⟩
  inv := ⟨e.symm, fun hn => mem_of_injective (u := ofHom M N e h) e.injective (by simpa)⟩

def isoOfBijective (u : M ⟶ N) (h : Bijective u.hom) : M ≅ N := isoOf M N (.ofBijective u.hom h) fun _ _ => u.map_mem

@[simp] theorem isoOfBijective_hom (u : M ⟶ N) (h : Bijective u.hom) : (isoOfBijective u h).hom = u := rfl
@[simp] theorem inv_hom_apply (e : M ≅ N) (m : M) : e.inv.hom ⬝ e.hom m = m := congr($(e.hom_inv_id) m)
@[simp] theorem hom_inv_apply (e : M ≅ N) (n : N) : e.hom.hom ⬝ e.inv n = n := congr($(e.inv_hom_id) n)

def equiv (e : M ≅ N) : M ≃ₗ[X.A] N := { e.hom.hom with invFun := e.inv.hom, left_inv := inv_hom_apply e, right_inv := hom_inv_apply e }

@[simp] theorem equiv_apply (e : M ≅ N) (m : M) : equiv e ⬝ m = e.hom m := rfl
@[simp] theorem equiv_symm_apply (e : M ≅ N) (n : N) : (equiv e).symm ⬝ n = e.inv n := rfl

def partEquiv (e : M ≅ N) (g : X.G) : M.deg g ≃ₗ[k] N.deg g := .ofLinearMap (e.hom.part g) (e.inv.part g) (by ext; simp) (by ext; simp)

@[simp] theorem partEquiv_apply (e : M ≅ N) (m : M.deg g) : (partEquiv e g ⬝ m).1 = e.hom m := rfl
@[simp] theorem partEquiv_symm_apply (e : M ≅ N) (n : N.deg g) : ((partEquiv e g).symm ⬝ n).1 = e.inv n := rfl

theorem isIso_iff (u : M ⟶ N) : IsIso u ↔ Bijective u.hom :=
  ⟨fun _ => (equiv (asIso u)).bijective, fun h => (isoOfBijective u h).isIso_hom⟩

@[simps] def lift (u : M ⟶ N) (S : Submodule X.A N) [N.Homog S] (h : ∀ m, u m ∈ S) : M ⟶ N.sub S := ⟨u.hom.codRestrict S h, u.map_mem⟩

@[simps] def desc (u : M ⟶ N) (S : Submodule X.A M) [M.Homog S] (h : S ≤ u.hom.ker) : M.quot S ⟶ N :=
  ⟨S.liftQ u.hom h, by rintro g _ ⟨m, hm, rfl⟩; exact u.map_mem hm⟩

section
variable (u : M ⟶ N) (S : Submodule X.A M) [M.Homog S] (T : Submodule X.A N) [N.Homog T]

@[reassoc (attr := simp)] theorem lift_incl (h) : lift u T h ≫ N.incl T = u := rfl
@[reassoc (attr := simp)] theorem toQuot_desc (h) : M.toQuot S ≫ desc u S h = u := rfl

@[simps] def subMap (h : ∀ m ∈ S, u m ∈ T) : M.sub S ⟶ N.sub T := ⟨u.hom.restrict h, u.map_mem⟩

@[simps] def quotMap (h : S ≤ T.comap u.hom) : M.quot S ⟶ N.quot T :=
  ⟨S.mapQ T u.hom h, by rintro g _ ⟨m, hm, rfl⟩; exact ⟨_, u.map_mem hm, rfl⟩⟩

abbrev toImage : M ⟶ image u := lift u _ fun m => ⟨m, rfl⟩

theorem toImage_surjective : Surjective (toImage u).hom := u.hom.surjective_rangeRestrict

abbrev modIdealMap (I : Ideal X.A) [X.Homog I] : M.modIdeal I ⟶ N.modIdeal I := quotMap u _ _ (Submodule.smul_top_le_comap_smul_top I u.hom)

theorem mem_sub {m : S} : m ∈ (M.sub S).deg g ↔ m.1 ∈ M.deg g := .rfl
theorem mem_quot {x : M ⧸ S} : x ∈ (M.quot S).deg g ↔ ∃ m ∈ M.deg g, Submodule.Quotient.mk m = x := .rfl
theorem mk_mem {m : M} (hm : m ∈ M.deg g) : Submodule.Quotient.mk m ∈ (M.quot S).deg g := ⟨m, hm, rfl⟩
end

theorem exists_lift (u : M ⟶ P) {i : N ⟶ P} (hi : Injective i.hom) (h : ∀ m, ∃ n, i n = u m) : ∃ v, v ≫ i = u :=
  let e := isoOfBijective (toImage i) ⟨fun _ _ e => hi congr($e.1), toImage_surjective i⟩
  ⟨lift u i.hom.range h ≫ e.inv, hom_ext fun m => congr($(hom_inv_apply e ⟨u m, h m⟩).1)⟩

theorem exists_desc (u : M ⟶ P) {p : M ⟶ N} (hp : Surjective p.hom) (h : ∀ m, p m = 0 → u m = 0) : ∃ v, p ≫ v = u :=
  let e := isoOfBijective (desc p p.hom.ker le_rfl) (p.hom.quotKerEquivOfSurjective hp).bijective
  ⟨e.inv ≫ desc u p.hom.ker h, hom_ext fun m => congr(desc u p.hom.ker h $(inv_hom_apply e (Submodule.Quotient.mk m)))⟩

@[simps] def twistMap (u : M ⟶ N) (g : X.G) : M.twist g ⟶ N.twist g := ⟨u.hom, u.map_mem⟩

abbrev twistFunctor (g : X.G) : X.Mod ⥤ X.Mod where
  obj M := M.twist g
  map u := twistMap u g

instance : (twistFunctor g).Additive where
instance : (twistFunctor g).Linear k where

@[simps!] def twistCongr (M : X.Mod) (e : g = h) : M.twist g ≅ M.twist h := isoOf _ _ (.refl _ _) fun _ _ hm => e ▸ hm
@[simps!] def twistZero (M : X.Mod) : M.twist 0 ≅ M := isoOf _ _ (.refl _ _) fun _ _ hm => M.mem_of_eq hm (add_zero _)

@[simps!] def twistTwist (M : X.Mod) (g h l : X.G) (e : g + h = l := by first | rfl | abel | module) : (M.twist g).twist h ≅ M.twist l :=
  isoOf _ _ (.refl _ _) fun _ _ hm => M.mem_of_eq hm (by rw [← e]; abel)

@[simps!] def twistCancel (M : X.Mod) (g h : X.G) (e : g + h = 0 := by first | abel | module) : (M.twist g).twist h ≅ M :=
  isoOf _ _ (.refl _ _) fun _ _ hm => M.mem_of_eq hm (by rw [add_assoc, add_comm h, e, add_zero])

def twistEquivalence (g : X.G) : X.Mod ≌ X.Mod :=
  .mk (twistFunctor g) (twistFunctor (-g)) (NatIso.ofComponents (fun M => (M.twistCancel g (-g)).symm) fun _ => rfl)
    (NatIso.ofComponents (fun M => M.twistCancel (-g) g) fun _ => rfl)

instance : (twistFunctor g).IsEquivalence := (twistEquivalence g).isEquivalence_functor

instance (S : Submodule X.A M) [M.Homog S] : (M.twist g).Homog S := (M.twist g).homog_of_le fun _ e =>
  M.le_of_homog fun l m hm => e (l - g) m (M.mem_of_eq hm (sub_add_cancel ..).symm)

theorem proj_twist (m : M) : (M.twist g).proj h m = M.proj (h + g) m :=
  ((M.twist g).proj_comm M (LinearMap.id (R := X.A)) (add_left_injective g) (fun _ _ => id) h m).symm

@[simps] def mulTwist (M : X.Mod) (s : X.Form) (g h : X.G) (e : g + s.deg = h := by first | rfl | abel | module) : M.twist g ⟶ M.twist h :=
  ⟨LinearMap.lsmul X.A M s.val, fun hm => M.smul_mem' s.mem hm (by rw [← e]; abel)⟩

@[reassoc] theorem mul_twistMap (u : M ⟶ N) (s : X.Form) : M.mul s ≫ twistMap u s.deg = u ≫ N.mul s := by ext; simp

@[simps] def ofElement (M : X.Mod) {m : M} (hm : m ∈ M.deg g) : X.O ⟶ M.twist g := ⟨.toSpanSingleton X.A M m, fun ha => M.smul_mem ha hm⟩

@[simps] def fst (M N : X.Mod) : M.prod N ⟶ M := ⟨.fst .., And.left⟩
@[simps] def snd (M N : X.Mod) : M.prod N ⟶ N := ⟨.snd .., And.right⟩
@[simps] def inl (M N : X.Mod) : M ⟶ M.prod N := ⟨.inl .., fun h => ⟨h, zero_mem (N.deg _)⟩⟩
@[simps] def inr (M N : X.Mod) : N ⟶ M.prod N := ⟨.inr .., fun h => ⟨zero_mem (M.deg _), h⟩⟩
@[simps] def pair (u : P ⟶ M) (v : P ⟶ N) : P ⟶ M.prod N := ⟨u.hom.prod v.hom, fun h => ⟨u.map_mem h, v.map_mem h⟩⟩
@[simps] def copair (u : M ⟶ P) (v : N ⟶ P) : M.prod N ⟶ P := ⟨u.hom.coprod v.hom, fun h => add_mem (u.map_mem h.1) (v.map_mem h.2)⟩
@[simps] def prodMap (u : M ⟶ P) (v : N ⟶ Q) : M.prod N ⟶ P.prod Q := ⟨u.hom.prodMap v.hom, fun h => ⟨u.map_mem h.1, v.map_mem h.2⟩⟩

theorem mem_prod {x : M × N} : x ∈ (M.prod N).deg g ↔ x.1 ∈ M.deg g ∧ x.2 ∈ N.deg g := .rfl

section
variable {F F' : ι → X.Mod}

theorem mem_pi [Finite ι] {x : ∀ i, F i} : x ∈ (pi F).deg g ↔ ∀ i, x i ∈ (F i).deg g := by simp
theorem mem_sum {x : DirectSum ι fun i => F i} : x ∈ (sum F).deg g ↔ ∀ i, x i ∈ (F i).deg g := Submodule.mem_iInf _

@[simps] def piProj [Finite ι] (F : ι → X.Mod) (i : ι) : pi F ⟶ F i := ⟨.proj i, fun h => mem_pi.1 h i⟩
@[simps] def piLift [Finite ι] (u : ∀ i, M ⟶ F i) : M ⟶ pi F := ⟨.pi fun i => (u i).hom, fun h => mem_pi.2 fun i => (u i).map_mem h⟩
abbrev piMap [Finite ι] (u : ∀ i, F i ⟶ F' i) : pi F ⟶ pi F' := piLift fun i => piProj F i ≫ u i
abbrev piDesc [Fintype ι] (u : ∀ i, F i ⟶ M) : pi F ⟶ M := ∑ i, piProj F i ≫ u i

@[simps] def piIncl [Finite ι] [DecidableEq ι] (F : ι → X.Mod) (i : ι) : F i ⟶ pi F :=
  ⟨.single X.A (fun i => F i) i, fun h => mem_pi.2 fun j => by obtain rfl | n := eq_or_ne j i <;> simp [*]⟩

@[simps] def sumProj (F : ι → X.Mod) (i : ι) : sum F ⟶ F i := ⟨DirectSum.component X.A ι (fun i => F i) i, fun h => mem_sum.1 h i⟩

@[simps] def sumIncl [DecidableEq ι] (F : ι → X.Mod) (i : ι) : F i ⟶ sum F :=
  ⟨DirectSum.lof X.A ι (fun i => F i) i, fun h => mem_sum.2 fun j => by
    obtain rfl | n := eq_or_ne j i <;> simp [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne, *]⟩

@[simps] def sumMap (u : ∀ i, F i ⟶ F' i) : sum F ⟶ sum F' :=
  ⟨DirectSum.lmap fun i => (u i).hom, fun h => mem_sum.2 fun i => (u i).map_mem (mem_sum.1 h i)⟩

@[elab_as_elim] theorem sum_induction [DecidableEq ι] {C : sum F → Prop} {x : sum F} (hx : x ∈ (sum F).deg g) (zero : C 0)
    (of : ∀ i, ∀ m ∈ (F i).deg g, C (DirectSum.lof X.A ι (fun i => F i) i m)) (add : ∀ x y, C x → C y → C (x + y)) : C x := by
  classical
  rw [← DirectSum.sum_support_of x]
  exact Finset.sum_induction _ C add zero fun i _ => of i _ (mem_sum.1 hx i)

@[simps] def sumDesc [DecidableEq ι] (u : ∀ i, F i ⟶ M) : sum F ⟶ M :=
  ⟨DirectSum.toModule X.A ι M fun i => (u i).hom, fun h =>
    sum_induction h (by simp) (fun i m hm => by simpa using (u i).map_mem hm) fun _ _ a b => by simpa using add_mem a b⟩

theorem sum_ext [DecidableEq ι] {u v : sum F ⟶ M} (e : ∀ i, sumIncl F i ≫ u = sumIncl F i ≫ v) : u = v :=
  hom_injective (DirectSum.linearMap_ext _ fun i => congrArg Hom.hom (e i))

@[simps!] def sumIsoPi [Fintype ι] (F : ι → X.Mod) : sum F ≅ pi F :=
  isoOf _ _ (DirectSum.linearEquivFunOnFintype X.A ι fun i => F i) fun _ _ h => mem_pi.2 (mem_sum.1 h)
end

end RamanujanBound.Variety.Mod
