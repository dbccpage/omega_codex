import Gln.GaussianModel.Varieties.Heart.Defs
import Gln.GaussianModel.Varieties.Heart.Toric.Koszul
import Gln.GaussianModel.Ramanujan.Module.ProjectiveSpace

noncomputable section
namespace GaussianVarieties.Heart
open CategoryTheory Limits RamanujanBound GaussianCohomology Jets Function MvPolynomial
variable {R ι : Type} [Ring R] {r : ℕ}

variable (R r) in
structure Graded where
  {V : Type}
  [group : AddCommGroup V]
  [module : Module R V]
  P : Axial (Fin (r + 1)) R V

attribute [instance] Graded.group Graded.module

namespace Graded
variable (M N : Graded R r) {L : Graded R r} {a b : ℤ}

def Hom : AddSubgroup (M.V →ₗ[R] N.V) where
  carrier := {f | (∀ {a v}, v ∈ M.P.deg a → f v ∈ N.P.deg a) ∧ ∀ j v, f (M.P.axis j v) = N.P.axis j (f v)}
  zero_mem' := by simp
  add_mem' p q := ⟨fun h => add_mem (p.1 h) (q.1 h), by simp [p.2, q.2]⟩
  neg_mem' p := ⟨fun h => neg_mem (p.1 h), by simp [p.2]⟩

instance instCategory : Category (Graded R r) where
  Hom M N := Hom M N
  id _ := ⟨.id, id, fun _ _ => rfl⟩
  comp f g := ⟨g.1 ∘ₗ f.1, fun h => g.2.1 (f.2.1 h), by simp [f.2.2, g.2.2]⟩

instance instPreadditive : Preadditive (Graded R r) where
  homGroup M N := inferInstanceAs (AddCommGroup (Hom M N))
  add_comp _ _ _ _ _ _ := Subtype.ext (LinearMap.comp_add ..)
  comp_add _ _ _ _ _ _ := rfl

section
variable {M N}
def lin (f : M ⟶ N) : M.V →ₗ[R] N.V := f.1

def homMk (f : M.V →ₗ[R] N.V) (h : ∀ {a v}, v ∈ M.P.deg a → f v ∈ N.P.deg a) (k : ∀ j v, f (M.P.axis j v) = N.P.axis j (f v)) : M ⟶ N := ⟨f, h, k⟩

@[ext] theorem hom_ext {f g : M ⟶ N} (h : ∀ v, lin f v = lin g v) : f = g := Subtype.ext (LinearMap.ext h)
theorem lin_mem (f : M ⟶ N) {v} (h : v ∈ M.P.deg a) : lin f v ∈ N.P.deg a := f.2.1 h
theorem lin_axis (f : M ⟶ N) (j v) : lin f (M.P.axis j v) = N.P.axis j (lin f v) := f.2.2 j v
@[simp] theorem lin_homMk (f : M.V →ₗ[R] N.V) (h k) : lin (homMk f h k) = f := rfl
@[simp] theorem lin_id : lin (𝟙 M) = .id := rfl
@[simp] theorem lin_comp (f : L ⟶ M) (g : M ⟶ N) : lin (f ≫ g) = lin g ∘ₗ lin f := rfl
@[simp] theorem lin_zero : lin (0 : M ⟶ N) = 0 := rfl
@[simp] theorem lin_add (f g : M ⟶ N) : lin (f + g) = lin f + lin g := rfl
@[simp] theorem lin_sum (s : Finset ι) (f : ι → (M ⟶ N)) : lin (∑ i ∈ s, f i) = ∑ i ∈ s, lin (f i) := map_sum (Hom M N).subtype f s
end

abbrev pi (M : ι → Graded R r) : Graded R r :=
  ⟨⟨fun a => .pi .univ fun i => (M i).P.deg a, fun j => .pi fun i => (M i).P.axis j ∘ₗ .proj (φ := fun i => (M i).V) i, fun j _ _ h i m => (M i).P.axis_mem j (h i m),
    fun j l => LinearMap.ext fun v => funext fun i => congr($((M i).P.comm j l) (v i))⟩⟩

abbrev twist (b : ℤ) : Graded R r := ⟨⟨fun a => M.P.deg (a + b), M.P.axis, fun j _ _ h => add_right_comm _ b 1 ▸ M.P.axis_mem j h, M.P.comm⟩⟩

def poly : MvPolynomial (Fin (r + 1)) ℤ →ₐ[ℤ] Module.End R M.V := (exists_poly ℤ _ M.P.comm).choose

@[simp] theorem poly_X (j) : M.poly (X j) = M.P.axis j := (exists_poly ℤ _ M.P.comm).choose_spec j

theorem _root_.GaussianVarieties.Heart.form_induction {k σ : Type} [CommRing k] {C : ℤ → MvPolynomial σ k → Prop} (zero : ∀ a, C a 0) (const : ∀ c, C 0 (.C c))
    (add : ∀ a p q, C a p → C a q → C a (p + q)) (mul : ∀ a j p, p.IsWeightedHomogeneous (fun _ => 1) a → C a p → C (a + 1) (X j * p)) {a p}
    (h : IsWeightedHomogeneous (fun _ => 1) p a) : C a p := by
  induction h using IsWeightedHomogeneous.induction_on with
  | zero => exact zero _
  | add _ _ _ _ p q => exact add _ _ _ p q
  | monomial d c e =>
    subst e
    induction d using Finsupp.induction with
    | zero => simpa using const c
    | single_add j n d _ z h =>
      clear z
      induction n with
      | zero => simpa
      | succ n h =>
        convert mul _ j _ (isWeightedHomogeneous_monomial _ _ _ rfl) h using 1
        · simp [Finsupp.weight_single]; ring
        · simp only [monomial_single_add]; ring

theorem poly_mem {p v} (h : p ∈ Axes.spaceDeg r (b - a)) (m : v ∈ M.P.deg a) : M.poly p v ∈ M.P.deg b := by
  simpa using form_induction (C := fun c p => M.poly p v ∈ M.P.deg (a + c)) (by simp) (by simpa using zsmul_mem m) (by simp +contextual [add_mem])
    (fun _ j _ _ h => by simpa [add_assoc] using M.P.axis_mem j h) h

variable {M N} in
theorem poly_comm {f : M.V →ₗ[R] N.V} (h : ∀ j v, f (M.P.axis j v) = N.P.axis j (f v)) (p v) : f (M.poly p v) = N.poly p (f v) := by
  induction p using MvPolynomial.induction_on generalizing v <;> simp [*]

abbrev gr : GrMod (Axes.spaceDeg r) (ModuleCat.{0} R) :=
  .mk' (fun a => .of R (M.P.deg a)) (fun _ _ p h => ModuleCat.ofHom ((M.poly p).restrict fun _ => M.poly_mem h))
    (by intros; ext; simp) (by intros; ext; simp) (by intros; ext; simp)

theorem gr_act {p} (h : p ∈ Axes.spaceDeg r (b - a)) (v : M.P.deg a) : Subtype.val (M.gr.act a b p v) = M.poly p v := by
  rw [GrMod.mk'_act h]; rfl

variable (R r) in
abbrev toGr : Graded R r ⥤ GrMod (Axes.spaceDeg r) (ModuleCat.{0} R) where
  obj := gr
  map f := ⟨fun _ => ModuleCat.ofHom ((lin f).restrict fun _ => lin_mem f), fun _ _ _ => ModuleCat.hom_ext <| LinearMap.ext fun v => Subtype.ext (poly_comm (lin_axis f) _ v.1)⟩

instance : (toGr R r).Additive where

structure Short (b : ℤ) {L M N : Graded R r} (f : L ⟶ M) (g : M ⟶ N) : Prop where
  zero : ∀ a, ∀ v ∈ L.P.deg a, lin g (lin f v) = 0
  inj : ∀ a ≥ b, ∀ v ∈ L.P.deg a, lin f v = 0 → v = 0
  exact : ∀ a ≥ b, M.P.deg a ⊓ (lin g).ker ≤ (L.P.deg a).map (lin f)
  onto : ∀ a ≥ b, N.P.deg a ≤ (M.P.deg a).map (lin g)

structure Regular (b : ℤ) (M : Graded R r) : Prop where
  projective : Module.Projective R M.V
  finite (a : ℤ) : Module.Finite R (M.P.deg a)
  exact : ∀ a ≥ b, Exact M.P a

variable {M N}

theorem Regular.mono (h : M.Regular a) (l : a ≤ b) : M.Regular b := ⟨h.1, h.2, fun _ k => h.3 _ (l.trans k)⟩

theorem exact_twist : Exact (M.twist b).P a ↔ Exact M.P (a + b) := by simp only [Exact, add_right_comm a]

theorem Regular.twist (h : M.Regular a) (c) (l : a ≤ b + c) : (M.twist c).Regular b := ⟨h.1, fun _ => h.2 _, fun _ _ => exact_twist.2 (h.3 _ (by omega))⟩

theorem exact_pi {M : ι → Graded R r} (h : ∀ i, Exact (M i).P a) : Exact (pi M).P a := fun c ⟨m, z⟩ => by
  have e i := kos_comm (x := (pi M).P.axis) (y := (M i).P.axis) (f := Pi.evalAddMonoidHom _ i) fun _ _ => rfl
  choose w n k using fun i => h i (x := (c · i)) ⟨fun T t => m T t i t, (e i c).symm.trans congr(fun T => $z T i)⟩
  exact ⟨swap w, fun T t i _ => n i T t, funext₂ fun T i => congrFun ((e i (swap w)).trans (k i)) T⟩

theorem Regular.pi [Fintype ι] {M : ι → Graded R r} (h : ∀ i, (M i).Regular b) : (pi M).Regular b := by
  classical
  have := fun i => (h i).1
  have := fun i => (h i).2
  exact ⟨.of_equiv' DFinsupp.linearEquivFunOnFintype, fun a => .equiv (LinearEquiv.ofEq _ _ Submodule.iSup_map_single), fun a l => exact_pi fun i => (h i).3 a l⟩

theorem isHom (f : M ⟶ N) : M.P.Hom N.P 0 (lin f) := ⟨fun h => by simpa using lin_mem f h, lin_axis f⟩

abbrev ker (f : M ⟶ N) : Graded R r := ⟨(isHom f).ker⟩

abbrev fromKer (f : M ⟶ N) : ker f ⟶ M := homMk .id And.left fun _ _ => rfl

end Graded
end GaussianVarieties.Heart
