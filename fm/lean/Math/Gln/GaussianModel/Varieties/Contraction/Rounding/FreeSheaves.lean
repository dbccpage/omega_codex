import Gln.GaussianModel.Varieties.Rounding.Main
import Gln.GaussianModel.Varieties.Contraction.Defect

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianVarieties.Contract
open CategoryTheory Limits RamanujanBound Finset Round Function
open Jets (rlen)

structure Toric (r : ℕ) (R : Type) [Ring R] [Algebra ℚ R] where
  deg : ℚ → Submodule ℚ R
  mul_mem {a b x y} : x ∈ deg a → y ∈ deg b → y * x ∈ deg (a + b)
  x : (Fin (r + 1) → ℚ≥0) → R
  x_zero : x 0 = 1
  x_add (m n) : x (m + n) = x m * x n
  x_mem (m) : x m ∈ deg (∑ j, (m j : ℚ))
  central (m y) : Commute (x m) y
  narrow (a) : ∀ δ > 0, ∀ f ∈ deg a, f ∈ AddSubgroup.closure {h | ∃ m b, |b| ≤ δ ∧ b + ∑ j, (m j : ℚ≥0) = a ∧ ∃ g ∈ deg b, x m * g = h}

@[reducible] def Shape : List ℕ → Jets.Idx
  | [] => .of Unit
  | n :: s => .of (Shape s × Fin n)

namespace Toric
variable {r : ℕ} {R σ ι κ : Type} [Ring R] [Algebra ℚ R] (T : Toric r R) {tw : σ → ℚ}

theorem cast_mem {T : Toric r R} {a b x} (h : x ∈ T.deg a) (e : a = b := by first | ring1 | simp) : x ∈ T.deg b := e ▸ h
theorem one_mem : 1 ∈ T.deg 0 := cast_mem (T.x_zero ▸ T.x_mem 0)

structure Obj where
  shape : List ℕ
  e : Matrix (Shape shape) (Shape shape) R
  idem : e * e = e
  mem (i j) : e i j ∈ T.deg 0

variable {T}

def homs (V W : T.Obj) : Submodule ℚ (Matrix (Shape W.shape) (Shape V.shape) R) where
  carrier := {f | W.e * f = f ∧ f * V.e = f}
  zero_mem' := by simp
  add_mem' a b := by simp [Matrix.mul_add, Matrix.add_mul, a.1, a.2, b.1, b.2]
  smul_mem' _ _ a := by simp [a.1, a.2]

instance : SmallCategory T.Obj where
  Hom V W := homs V W
  id V := ⟨V.e, V.idem, V.idem⟩
  comp f g := ⟨g.1 * f.1, by rw [← Matrix.mul_assoc, g.2.1], by rw [Matrix.mul_assoc, f.2.2]⟩
  id_comp f := Subtype.ext f.2.2
  comp_id f := Subtype.ext f.2.1
  assoc _ _ _ := Subtype.ext (Matrix.mul_assoc ..).symm

instance : Preadditive T.Obj where
  homGroup V W := inferInstanceAs (AddCommGroup (homs V W))
  add_comp _ _ _ _ _ _ := Subtype.ext (Matrix.mul_add ..)
  comp_add _ _ _ _ _ _ := Subtype.ext (Matrix.add_mul ..)

instance : Linear ℚ T.Obj where
  homModule V W := inferInstanceAs (Module ℚ (homs V W))
  smul_comp _ _ _ _ _ _ := Subtype.ext (Matrix.mul_smul ..)
  comp_smul _ _ _ _ _ _ := Subtype.ext (Matrix.smul_mul ..)

variable {U V W : T.Obj}

def entry (j : Shape W.shape) (i : Shape V.shape) : (V ⟶ W) →+ R := .mk' (·.1 j i) fun _ _ => rfl

@[ext] theorem hom_ext {f g : V ⟶ W} (h : ∀ j i, entry j i f = entry j i g) : f = g := Subtype.ext (Matrix.ext h)
@[simp] theorem entry_comp (f : U ⟶ V) (g : V ⟶ W) (k i) : entry k i (f ≫ g) = ∑ j, entry k j g * entry j i f := rfl
@[simp] theorem entry_id (j i) : entry j i (𝟙 V) = V.e j i := rfl
@[simp] theorem e_entry (f : V ⟶ W) (k i) : ∑ j, W.e k j * entry j i f = entry k i f := congrFun₂ f.2.1 k i
@[simp] theorem entry_e (f : V ⟶ W) (k i) : ∑ j, entry k j f * V.e j i = entry k i f := congrFun₂ f.2.2 k i
@[simp] theorem e_e (k i) : ∑ j, V.e k j * V.e j i = V.e k i := congrFun₂ V.idem k i

variable (T)

def center {z : R} (h : ∀ y, Commute z y) : CatCenter T.Obj where
  app V := ⟨.of fun j i => z * V.e j i, by constructor <;> ext <;> simp [Matrix.mul_apply, ← (h _).left_comm, mul_assoc, ← mul_sum]⟩
  naturality V W f := hom_ext fun k i => show ∑ j, z * W.e k j * entry j i f = ∑ j, entry k j f * (z * V.e j i) by simp [← (h _).left_comm, mul_assoc, ← mul_sum]

@[simp] theorem entry_center {z} (h : ∀ y, Commute z y) (j i) : entry (V := V) (W := V) j i ((T.center h).app V) = z * V.e j i := rfl

abbrev unit : T.Obj := ⟨[], .of fun _ _ => 1, by ext; simp [Matrix.mul_apply], fun _ _ => T.one_mem⟩

def elt : R →+ (T.unit ⟶ T.unit) := .mk' (fun x => ⟨.of fun _ _ => x, by constructor <;> ext <;> simp [Matrix.mul_apply]⟩) fun _ _ => rfl

variable {T} (V)

def row (j : Shape V.shape) : V ⟶ T.unit := ⟨.of fun _ => V.e j, by constructor <;> ext <;> simp [Matrix.mul_apply]⟩
def col (i : Shape V.shape) : T.unit ⟶ V := ⟨.of fun j _ => V.e j i, by constructor <;> ext <;> simp [Matrix.mul_apply]⟩

@[simp] theorem entry_elt_unit (x) (j i : Unit) : entry (V := T.unit) (W := T.unit) j i (T.elt x) = x := rfl
@[simp] theorem entry_row (k : Unit) (j i) : entry (W := T.unit) k i (row V j) = V.e j i := rfl
@[simp] theorem entry_col (k : Unit) (j i) : entry (V := T.unit) j k (col V i) = V.e j i := rfl
theorem entry_through {U W : T.Obj} (f : U ⟶ T.unit) (g : T.unit ⟶ W) (k i) : entry k i (f ≫ g) = entry (V := T.unit) k () g * entry (W := T.unit) () i f :=
  (entry_comp f g k i).trans (Fintype.sum_unique (ι := Unit) _)
theorem sum_row_col : ∑ i, row V i ≫ col V i = 𝟙 V := hom_ext fun j i => (map_sum ..).trans ((sum_congr rfl fun _ _ => entry_through ..).trans (e_e j i))

variable (T) {V}

abbrev graded : Graded r where
  Space := T.Obj
  deg V W a := ⟨⟨⟨{f | ∀ j i, entry j i f ∈ T.deg a}, fun h k j i => add_mem (h j i) (k j i)⟩, fun _ _ => zero_mem _⟩, fun c _ h j i => Submodule.smul_mem _ c (h j i)⟩
  comp_mem h k _ _ := Submodule.sum_mem _ fun _ _ => T.mul_mem (h _ _) (k _ _)
  x m := (T.center (T.central m)).app
  x_zero V := by ext; simp [T.x_zero]
  x_add m n V := by ext; simp [add_comm m, T.x_add, mul_assoc, ← (T.central m (V.e _ _)).left_comm, ← mul_sum]
  x_mem m V j i := cast_mem (T.mul_mem (V.mem j i) (T.x_mem m))
  central m _ _ f := ((T.center (T.central m)).naturality f).symm
  unit := T.unit
  retract V := sum_row_col V ▸ sum_mem fun i _ => AddSubgroup.subset_closure ⟨_, fun _ _ => V.mem _ _, _, fun _ _ => V.mem _ _, rfl⟩
  narrow a δ p f h := by
    change entry (V := T.unit) (W := T.unit) () () f ∈ AddSubgroup.comap T.elt (.closure _)
    refine (AddSubgroup.closure_le _).2 ?_ (T.narrow a δ p _ (h () ()))
    rintro _ ⟨m, b, l, e, g, k, rfl⟩
    exact AddSubgroup.subset_closure ⟨m, b, l, e, T.elt g, fun _ _ => k, hom_ext fun _ _ => (entry_through ..).trans (congrArg (· * g) (mul_one _))⟩

abbrev line (tw : σ → ℚ) (a : σ) : T.graded.Free tw := ⟨T.unit, a⟩

variable {T} {a b c : σ} {x y : R}

def arrow (h : x ∈ T.deg (tw b - tw a)) : T.line tw a ⟶ T.line tw b := ⟨T.elt x, fun _ _ => h⟩
def out (P : T.graded.Free tw) (i : Shape P.V.shape) : P ⟶ T.line tw P.a := ⟨row P.V i, fun _ _ => cast_mem (P.V.mem _ _)⟩
def into (P : T.graded.Free tw) (i : Shape P.V.shape) : T.line tw P.a ⟶ P := ⟨col P.V i, fun _ _ => cast_mem (P.V.mem _ _)⟩

theorem free_ext {P Q : T.graded.Free tw} {f g : P ⟶ Q} (h : ∀ j i, entry j i (Graded.forget.map f) = entry j i (Graded.forget.map g)) : f = g := Graded.hom_ext (hom_ext h)

theorem sum_out_into (P : T.graded.Free tw) : ∑ i, out P i ≫ into P i = 𝟙 P := Graded.hom_ext ((Graded.forget.map_sum ..).trans (sum_row_col P.V))

theorem comp_out {P Q : T.graded.Free tw} (f : P ⟶ Q) (j) : f ≫ out Q j = ∑ i, out P i ≫ arrow (f.2 j i) := free_ext fun _ _ => by
  rw [Graded.forget.map_sum, map_sum]
  exact (e_entry f.1 ..).trans ((entry_e f.1 ..).symm.trans (sum_congr rfl fun i _ => (entry_through (row P.V i) (T.elt _) ..).symm))

section
variable {Λ M : Type} [Ring Λ] [AddCommGroup M] [Module Λ M] [Fintype ι] (ρ : R →+* Module.End Λ M) (N : σ → Submodule Λ M)

def block (m : κ → ι → Module.End Λ M) : (ι → M) →ₗ[Λ] κ → M := .pi fun j => ∑ i, m j i ∘ₗ .proj i

@[simp] theorem block_apply (m : κ → ι → Module.End Λ M) (s j) : block m s j = ∑ i, m j i (s i) := LinearMap.sum_apply ..

def apply (f : V ⟶ W) := block fun j i => ρ (entry j i f)

theorem on_apply (f : V ⟶ W) (s j) : apply ρ f s j = ∑ i, ρ (entry j i f) (s i) := block_apply ..
theorem on_comp (f : U ⟶ V) (g : V ⟶ W) (s) : apply ρ (f ≫ g) s = apply ρ g (apply ρ f s) := by ext; simpa [on_apply] using sum_comm

def space (P : T.graded.Free tw) : Submodule Λ (Shape P.V.shape → M) := .pi .univ (fun _ => N P.a) ⊓ (apply ρ (𝟙 P.V)).eqLocus .id

variable [BigLength Λ] (T tw)

structure Acts : Prop where
  fin : ∀ a, FinLen Λ (N a)
  mem : ∀ {a b x m}, x ∈ T.deg (tw b - tw a) → m ∈ N a → ρ x m ∈ N b

def ranks : Ranks (T.graded.Free tw) := fun m =>
  rlen Λ ((Submodule.pi .univ fun i => space ρ N (m.src i)).map (.pi fun j => ∑ i, apply ρ (m.entry i j).1 ∘ₗ .proj i))

variable {T tw ρ N} in
theorem Acts.on_mem (h : T.Acts tw ρ N) {P Q : T.graded.Free tw} (f : P ⟶ Q) (s) (m : s ∈ space ρ N P) : apply ρ f.1 s ∈ space ρ N Q :=
  ⟨fun j _ => (on_apply ρ f.1 s j).symm.subst (motive := (· ∈ N Q.a)) (sum_mem fun i _ => h.mem (f.2 j i) (m.1 i trivial)), (on_comp ..).symm.trans (by rw [Category.comp_id]; rfl)⟩

end

variable {v : Values} {M : Type} [AddCommGroup M] [Module v.R M] {ρ : R →+* Module.End v.R M} {N : σ → Submodule v.R M} (h : T.Acts tw ρ N)

abbrev lin {X Y : v.C} (f : X ⟶ Y) : X.obj →ₗ[v.R] Y.obj := f.hom.hom
abbrev ofLin {X Y : v.C} (f : X.obj →ₗ[v.R] Y.obj) : X ⟶ Y := ObjectProperty.homMk (ModuleCat.ofHom f)

theorem lin_ext {X Y : v.C} {f g : X ⟶ Y} (h : ∀ x, lin f x = lin g x) : f = g := ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext h))

theorem lin_sum {X Y : v.C} (s : Finset ι) (f : ι → (X ⟶ Y)) (x) : lin (∑ i ∈ s, f i) x = ∑ i ∈ s, lin (f i) x := map_sum (AddMonoidHom.mk' (lin · x) fun _ _ => rfl) f s

theorem rank_lin {X Y : v.C} (f : X ⟶ Y) : rank f = rlen v.R (lin f).range := BigLength.rank_eq f

theorem rank_hom (m : Round.Mat v.C) {A B : Type} [AddCommGroup A] [Module v.R A] [AddCommGroup B] [Module v.R B] (i : (∀ i, (m.src i).obj) →ₗ[v.R] A)
    (j : (∀ i, (m.tgt i).obj) →ₗ[v.R] B) (inj : Function.Injective j) (f : A →ₗ[v.R] B) (h : ∀ s, f (i s) = j fun k => ∑ i, lin (m.entry i k) (s i)) :
    rank m.hom = rlen v.R (i.range.map f) := by
  have b {ι : Type} [Fintype ι] (X : ι → v.C) : Bijective (LinearMap.pi fun i => lin (biproduct.π X i)) := by
    refine bijective_iff_has_inverse.2 ⟨fun s => ∑ i, lin (biproduct.ι X i) (s i), fun x => (lin_sum _ (fun i => biproduct.π X i ≫ biproduct.ι X i) x).symm.trans ?_,
      fun s => funext fun i => (map_sum (lin (biproduct.π X i)) ..).trans ((Fintype.sum_eq_single i fun j n => ?_).trans ?_)⟩
    exacts [congrArg (lin · x) biproduct.total, congrArg (lin · _) (biproduct.ι_π_ne X n), congrArg (lin · _) (biproduct.ι_π_self X i)]
  rw [rank_lin, ← realLength_map _ (b m.tgt).1, ← realLength_map j inj]
  refine relLength_eq ?_
  simp only [← LinearMap.range_comp]
  rw [← LinearMap.range_comp_of_range_eq_top (f ∘ₗ i) (LinearMap.range_eq_top.2 (b m.src).2)]
  refine congrArg _ (LinearMap.ext fun x => .trans (congrArg j (funext fun k => ?_)) (h _).symm)
  exact (congrArg (lin · x) ((biproduct.matrix_π ..).trans biproduct.desc_eq)).trans (lin_sum ..)

def Acts.functor : T.graded.Free tw ⥤ v.C where
  obj P := ⟨.of _ (space ρ N P), have := h.fin; (inferInstance : FinLen v.R ↥(Submodule.pi _ _ ⊓ _)).1.lt_top⟩
  map f := ofLin ((apply ρ f.1).restrict (h.on_mem f))
  map_id _ := lin_ext fun s => Subtype.ext s.2.2
  map_comp _ _ := lin_ext fun _ => Subtype.ext (on_comp ..)

instance : h.functor.Additive := ⟨fun {_ _ f g} => lin_ext fun s => Subtype.ext <|
  show apply ρ (f.1 + g.1) s.1 = apply ρ f.1 s.1 + apply ρ g.1 s.1 by ext; simp [on_apply, sum_add_distrib]⟩

theorem Acts.ranks_functor : Round.ranks h.functor = T.ranks tw ρ N := funext fun m =>
  (rank_hom (m.map h.functor) (.piMap fun i => (space ρ N (m.src i)).subtype) (.piMap fun i => (space ρ N (m.tgt i)).subtype) (.piMap fun _ => Subtype.val_injective)
    (.pi fun j => ∑ i, apply ρ (m.entry i j).1 ∘ₗ .proj i) fun s => funext fun j => (LinearMap.sum_apply ..).trans 
      (Submodule.coe_sum (space ρ N (m.tgt j)) (fun i => lin ((m.map h.functor).entry i j) (s i)) univ).symm).trans <|
  relLength_eq (congrArg _ (le_antisymm (Set.range_subset_iff.2 fun s i _ => (s i).2) fun s m => ⟨fun i => ⟨s i, m i trivial⟩, rfl⟩))

variable {F : T.graded.Free tw ⥤ v.C} [F.Additive]

variable (F ρ) in
def Intertwines (j : ∀ a, (F.obj (T.line tw a)).obj →ₗ[v.R] M) : Prop := ∀ ⦃a b x⦄ (h : x ∈ T.deg (tw b - tw a)) s, j b (lin (F.map (arrow h)) s) = ρ x (j a s)

theorem lin_comp {P Q S} (f : P ⟶ Q) (g : Q ⟶ S) (s) : lin (F.map (f ≫ g)) s = lin (F.map g) (lin (F.map f) s) := by rw [F.map_comp]; rfl

theorem Intertwines.on_eq {j} (k : Intertwines ρ F j) {P Q : T.graded.Free tw} (f : P ⟶ Q) (s) :
    apply ρ f.1 (fun i => j _ (lin (F.map (out P i)) s)) = fun i => j _ (lin (F.map (out Q i)) (lin (F.map f) s)) := funext fun i => by
  rw [← lin_comp, comp_out, F.map_sum, lin_sum, map_sum, on_apply]; exact sum_congr rfl fun _ _ => by rw [lin_comp, k]

def Intertwines.hom {j} (k : Intertwines ρ F j) (mem : ∀ a s, j a s ∈ N a) : F ⟶ h.functor where
  app P := ofLin (.codRestrict (space ρ N P) (.pi fun i => j _ ∘ₗ lin (F.map (out P i))) fun s => ⟨fun _ _ => mem _ _, (k.on_eq (𝟙 P) s).trans (by rw [F.map_id]; rfl)⟩)
  naturality _ _ f := lin_ext fun s => Subtype.ext (k.on_eq f s).symm

theorem Intertwines.rank_app {j} (k : Intertwines ρ F j) (mem : ∀ a s, j a s ∈ N a) (a) : rank ((k.hom h mem).app (T.line tw a)) = rlen v.R (j a).range := by
  refine (rank_lin _).trans ((realLength_map (M := space ρ N (T.line tw a)) (.proj () ∘ₗ Submodule.subtype _) fun _ _ e => Subtype.ext (funext fun _ => e)).symm.trans (relLength_eq ?_))
  exact (LinearMap.range_comp ..).symm.trans (congrArg _ (LinearMap.ext fun s => congrArg (j a <| lin · s) (F.map_id (T.line tw a))))

end Toric
end GaussianVarieties.Contract
