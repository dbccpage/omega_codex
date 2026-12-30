import Gln.GaussianModel.SteinbergRankThree.LineBundles.Curves.RankFunctions.Rank

noncomputable section
namespace SteinbergRankThree.Bundles.Curves
open CategoryTheory Limits
open scoped ENNReal
universe v u
variable {C : Type u} [Category.{v} C] [Preadditive C] {good : C → Prop} {X X' P Q : C} (ρ : Rank good)

variable (good) in
structure Kernel (X : C) where
  x : good X
  {Y : C}
  y : good Y
  d : X ⟶ Y

namespace Kernel
variable (a : Kernel good X) {b : Kernel good X'}

def null {P : C} : AddSubgroup (X ⟶ P) := (Preadditive.leftComp P a.d).range

theorem d_mem : a.d ∈ a.null := ⟨𝟙 _, Category.comp_id _⟩

variable {a} in
theorem comp_mem {f : X ⟶ P} (h : f ∈ a.null) (g : P ⟶ Q) : f ≫ g ∈ a.null := by
  obtain ⟨k, rfl⟩ := h; exact ⟨k ≫ g, (Category.assoc ..).symm⟩

variable {a} in
theorem mem_trans {f : X ⟶ X'} (h : f ≫ b.d ∈ a.null) {g : X' ⟶ P} (m : g ∈ b.null) : f ≫ g ∈ a.null := by
  obtain ⟨k, rfl⟩ := m; simpa [Preadditive.leftComp] using comp_mem h k

variable {a} in
theorem rk_le (p : good P) {f : X ⟶ P} (h : f ∈ a.null) : ρ.rk f ≤ ρ.rk a.d := by obtain ⟨k, rfl⟩ := h; exact ρ.comp_le_left a.x a.y p _ _

def size : ℝ := ρ.size X - ρ.rk a.d

variable {a} in
theorem size_mono {b : Kernel good X} (h : b.d ∈ a.null) : a.size ρ ≤ b.size ρ := sub_le_sub_left (rk_le ρ b.y h) _

variable (good) in
abbrev Space (P : C) := ∀ a : Σ X, Kernel good X, (a.1 ⟶ P) ⧸ a.2.null

def push (u : P ⟶ Q) : (X ⟶ P) ⧸ a.null →+ (X ⟶ Q) ⧸ a.null := QuotientAddGroup.map _ _ (Preadditive.rightComp X u) fun _ h => comp_mem h u

@[simp] theorem push_mk (u : P ⟶ Q) (f : X ⟶ P) : a.push u f = ↑(f ≫ u) := rfl

def map (u : P ⟶ Q) : Space good P →+ Space good Q := .mk' (fun x a => a.2.push u (x a)) fun _ _ => by ext; simp

@[simp] theorem map_apply (u : P ⟶ Q) (x : Space good P) (a) : map u x a = a.2.push u (x a) := rfl

variable (good) in
def ops : Subring (∀ P, AddMonoid.End (Space good P)) where
  carrier := {r | ∀ {P Q} (u : P ⟶ Q) x, map u (r P x) = r Q (map u x)}
  one_mem' _ _ := rfl
  zero_mem' u _ := map_zero (map u)
  mul_mem' {r _} h k _ Q u x := (h u _).trans (congrArg (r Q) (k u x))
  add_mem' h k _ _ u x := (map_add ..).trans (congrArg₂ (· + ·) (h u x) (k u x))
  neg_mem' h _ _ u x := (map_neg ..).trans (congrArg (- ·) (h u x))

variable (good) in
def Ops : Type (max u v) := ops good deriving Ring

instance : Module (Ops good) (Space good P) := .compHom _ (show Ops good →+* _ from (Pi.evalRingHom _ P).comp (ops good).subtype)

variable (good) in
abbrev functor : C ⥤ ModuleCat.{max u v} (Ops good) where
  obj P := .of _ (Space good P)
  map u := ModuleCat.ofHom ⟨(map (good := good) u).toAddHom, fun r => r.2 u⟩
  map_id P := ModuleCat.hom_ext <| LinearMap.ext fun x => funext fun a => by
    change a.2.push _ (x a) = x a; induction x a using QuotientAddGroup.induction_on; simp
  map_comp u v := ModuleCat.hom_ext <| LinearMap.ext fun x => funext fun a => by
    change a.2.push _ (x a) = a.2.push v (a.2.push u (x a)); induction x a using QuotientAddGroup.induction_on; simp

instance : (functor good).Additive where
  map_add {_ _ u v} := ModuleCat.hom_ext <| LinearMap.ext fun (x : Space good _) => funext fun a => by
    change a.2.push _ (x a) = a.2.push u (x a) + a.2.push v (x a); induction x a using QuotientAddGroup.induction_on; simp

structure Into where
  {Y : C}
  b : Kernel good Y
  f : Y ⟶ X
  mem : f ≫ a.d ∈ b.null

namespace Into
variable {a} (k : a.Into)

abbrev comp (l : k.b.Into) : a.Into := ⟨l.b, l.f ≫ k.f, by simpa using mem_trans l.mem k.mem⟩

def pull : (X ⟶ P) ⧸ a.null →+ (k.Y ⟶ P) ⧸ k.b.null := QuotientAddGroup.map _ _ (Preadditive.leftComp P k.f) fun _ => mem_trans k.mem

@[simp] theorem pull_mk (f : X ⟶ P) : k.pull (P := P) f = ↑(k.f ≫ f) := rfl

open Classical

def op : Ops good := ⟨fun P => AddMonoidHom.mk' (fun x => Pi.single ⟨_, k.b⟩ (k.pull (x ⟨_, a⟩))) (by simp [Pi.single_add]), fun u x => funext fun c =>
  (Pi.apply_single (fun c : Σ X, Kernel good X => c.2.push u) (by simp) ..).trans <| congrArg (Pi.single (M := fun c : Σ X, Kernel good X => _ ⧸ c.2.null) _ · c) <| by
    change k.b.push u (k.pull (x ⟨_, a⟩)) = k.pull (a.push u (x ⟨_, a⟩)); induction x ⟨_, a⟩ using QuotientAddGroup.induction_on; simp⟩

theorem op_smul (x : Space good P) : k.op • x = Pi.single ⟨_, k.b⟩ (k.pull (x ⟨_, a⟩)) := rfl

theorem op_smul_eq_zero {x : Space good P} {g : X ⟶ P} (h : x ⟨_, a⟩ = g) : k.op • x = 0 ↔ k.f ≫ g ∈ k.b.null := by simp [op_smul, h]

theorem op_comp (l : k.b.Into) : (k.comp l).op = l.op * k.op := Subtype.ext <| funext fun P => DFunLike.ext _ _ fun x => by
  change (k.comp l).op • x = l.op • k.op • x
  obtain ⟨g, h⟩ := QuotientAddGroup.mk_surjective (x ⟨_, a⟩)
  simp [op_smul, ← h]

theorem op_eq_zero (m : k.f ∈ k.b.null) : k.op = 0 := Subtype.ext <| funext fun P => DFunLike.ext _ _ fun x => by
  obtain ⟨g, h⟩ := QuotientAddGroup.mk_surjective (x ⟨_, a⟩)
  exact (k.op_smul_eq_zero h.symm).2 (comp_mem m _)

end Into

variable [HasSums good]

def cut (p : good P) (f : X ⟶ P) : Kernel good X :=
  ⟨a.x, (HasSums.exists_sum a.y p).choose_spec.2, a.d ≫ BinaryBicone.inl _ + f ≫ BinaryBicone.inr _⟩

theorem d_mem_cut (p : good P) (f : X ⟶ P) : a.d ∈ (a.cut p f).null := ⟨BinaryBicone.fst _, by change (_ + _) ≫ BinaryBicone.fst _ = _; simp⟩
theorem mem_cut (p : good P) (f : X ⟶ P) : f ∈ (a.cut p f).null := ⟨BinaryBicone.snd _, by change (_ + _) ≫ BinaryBicone.snd _ = _; simp⟩

variable {a} in
theorem null_cut {p : good P} {f : X ⟶ P} {g : X ⟶ Q} (h : g ∈ a.null) : g ∈ (a.cut p f).null := by
  obtain ⟨k, rfl⟩ := h; exact comp_mem (a.d_mem_cut p f) k

variable {a} in
theorem comp_cut {p : good P} {f : X ⟶ P} {g : X' ⟶ X} (h : g ≫ a.d ∈ b.null) (k : g ≫ f ∈ b.null) : g ≫ (a.cut p f).d ∈ b.null := by
  convert add_mem (comp_mem h (HasSums.exists_sum a.y p).choose.inl) (comp_mem k (BinaryBicone.inr _)) using 0
  simp only [Category.assoc, ← Preadditive.comp_add]; rfl

variable {a} in
theorem le_cut {b : Kernel good X} {p : good P} {f : X ⟶ P} (h : a.d ∈ b.null) (k : f ∈ b.null) : b.size ρ ≤ (a.cut p f).size ρ :=
  size_mono ρ (by simpa using comp_cut (a := a) (b := b) (p := p) (f := f) (g := 𝟙 X) (by simpa) (by simpa))

abbrev incl (p : good P) (f : X ⟶ P) : a.Into := ⟨a.cut p f, 𝟙 _, by simpa using a.d_mem_cut p f⟩

theorem size_le_cut (p : good P) (f : X ⟶ P) : a.size ρ ≤ (a.cut p f).size ρ + ρ.rk f := by
  have y := (a.cut p f).y
  have : ρ.rk (a.cut p f).d ≤ _ := (ρ.add_le a.x y _ _).trans (add_le_add (ρ.comp_le_left a.x a.y y a.d _) (ρ.comp_le_left a.x p y f _))
  unfold size; linarith

namespace Into
variable {a} (k : a.Into)

def gap : ℝ := a.size ρ - k.b.size ρ + (k.b.cut a.x k.f).size ρ

theorem gap_nonneg : 0 ≤ k.gap ρ := by
  obtain ⟨s, x⟩ := (HasSums.exists_sum k.b.y a.x).choose_spec
  set b := (HasSums.exists_sum k.b.y a.x).choose
  change 0 ≤ _ - _ - (_ - _) + (_ - ρ.rk (k.b.d ≫ b.inl + k.f ≫ b.inr))
  obtain ⟨c, t, y⟩ := HasSums.exists_sum k.b.y a.y
  have n := ρ.nullity k.b.x x y (k.b.d ≫ b.inl + k.f ≫ b.inr) (b.fst ≫ 𝟙 _ ≫ c.inl + b.snd ≫ a.d ≫ c.inr)
  have := rk_le ρ y (add_mem (comp_mem k.b.d_mem c.inl) (comp_mem k.mem c.inr))
  rw [ρ.rk_diag k.b.y a.x k.b.y a.y s t x y, ρ.size_sum k.b.y a.x s x] at n
  simp [Rank.size] at n this; unfold Rank.size; linarith

theorem gap_comp (l : k.b.Into) : (k.comp l).gap ρ ≤ k.gap ρ + l.gap ρ := by
  have h := gap_nonneg ρ (a := k.b.cut a.x k.f) ⟨l.b.cut a.x (l.f ≫ k.f), l.f, comp_cut (null_cut l.mem) (mem_cut ..)⟩
  have := le_cut ρ (p := k.b.x) (null_cut (l.b.d_mem_cut a.x (l.f ≫ k.f))) (mem_cut _ k.b.x l.f)
  simp only [gap] at h ⊢; linarith

end Into

theorem gap_incl (p : good P) (f : X ⟶ P) : (a.incl p f).gap ρ ≤ ρ.rk f := by
  have h := rk_le ρ a.x ((a.cut p f).mem_cut a.x (𝟙 _))
  have := a.size_le_cut ρ p f
  simp only [Into.gap, size, Rank.size] at this ⊢; linarith

variable {V V' : Type*} [AddCommGroup V] [Module (Ops good) V] [AddCommGroup V'] [Module (Ops good) V']

def excess (x : V) : ℝ≥0∞ := ⨅ k : {k : a.Into // k.op • x = 0}, .ofReal (k.1.gap ρ)

def length (A : Submodule (Ops good) V) : ℝ≥0∞ := ⨆ p : (Σ X, Kernel good X) × A, p.1.2.excess ρ p.2.1

variable {a} in
theorem excess_le {x : V} (k : a.Into) (h : k.op • x = 0) : a.excess ρ x ≤ .ofReal (k.gap ρ) := iInf_le_of_le ⟨k, h⟩ le_rfl

theorem le_length {A : Submodule (Ops good) V} {x} (h : x ∈ A) : a.excess ρ x ≤ length ρ A := le_iSup_of_le (⟨_, a⟩, ⟨x, h⟩) le_rfl

theorem length_le_add (f : V →ₗ[Ops good] V') (A) : length ρ A ≤ length ρ (A ⊓ LinearMap.ker f) + length ρ (A.map f) := by
  refine iSup_le fun ⟨⟨_, a⟩, x, m⟩ => ?_
  grw [← a.le_length ρ (Submodule.mem_map_of_mem (f := f) m)]
  refine (le_iInf fun ⟨k, h⟩ => ?_).trans ENNReal.add_iInf.ge
  grw [← k.b.le_length ρ (A := A ⊓ LinearMap.ker f) ⟨A.smul_mem k.op m, (f.map_smul ..).trans h⟩]
  refine (le_iInf fun ⟨l, z⟩ => ?_).trans ENNReal.iInf_add.ge
  grw [excess_le ρ (k.comp l) (by rwa [k.op_comp, mul_smul]), k.gap_comp, ENNReal.ofReal_add_le, add_comm]

theorem add_le_length (f : V →ₗ[Ops good] V') {A : Submodule _ V} {x y} (m : x ∈ A) (z : f x = 0) (n : y ∈ A) :
    a.excess ρ x + b.excess ρ (f y) ≤ length ρ A := by
  obtain ⟨s, i, p⟩ := HasSums.exists_sum a.x b.x
  obtain ⟨t, j, q⟩ := HasSums.exists_sum a.y b.y
  let c : Kernel good s.pt := ⟨p, q, s.fst ≫ a.d ≫ t.inl + s.snd ≫ b.d ≫ t.inr⟩
  let u : a.Into := ⟨c, s.fst, t.fst, by change (_ + _) ≫ t.fst = _; simp⟩
  let v : b.Into := ⟨c, s.snd, t.snd, by change (_ + _) ≫ t.snd = _; simp⟩
  have e : c.size ρ = a.size ρ + b.size ρ := by simp only [size, c, ρ.rk_diag a.x b.x a.y b.y i j p q, ρ.size_sum a.x b.x i p]; ring
  refine (le_iInf fun ⟨k, h⟩ => ?_).trans (c.le_length ρ (add_mem (A.smul_mem u.op m) (A.smul_mem v.op n)))
  rw [smul_add, ← mul_smul, ← mul_smul, ← u.op_comp k, ← v.op_comp k] at h
  let w := k.b.incl b.x (k.f ≫ s.snd)
  have o : w.op * (v.comp k).op = 0 := ((v.comp k).op_comp w).symm.trans (Into.op_eq_zero _ (by simpa [w, v] using k.b.mem_cut b.x _))
  refine (add_le_add (excess_le ρ ((u.comp k).comp w) ?_) (excess_le ρ (v.comp k) (by simpa [z] using congrArg f h))).trans ?_
  · simpa only [(u.comp k).op_comp w, smul_add, ← mul_smul, o, zero_smul, smul_zero, add_zero] using congrArg (w.op • ·) h
  rw [← ENNReal.ofReal_add (Into.gap_nonneg ..) (Into.gap_nonneg ..)]
  have : (w.b.cut a.x (k.f ≫ s.fst)).size ρ ≤ (k.b.cut p k.f).size ρ := le_cut ρ (null_cut (k.b.d_mem_cut b.x _)) <| by
    convert add_mem (comp_mem (w.b.mem_cut a.x (k.f ≫ s.fst)) s.inl) (comp_mem (null_cut (k.b.mem_cut b.x _)) s.inr)
    simp [← Preadditive.comp_add, show _ = _ from i]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [Into.gap, w, u, v, Category.id_comp] at this ⊢; linarith

@[reducible] def toLength : Length (Ops good) where
  len := length ρ
  len_bot := ENNReal.iSup_eq_zero.2 fun ⟨⟨_, a⟩, x, m⟩ => le_zero_iff.1 <| (excess_le ρ (a.incl a.x 0) (by simp [show x = 0 from m])).trans <| by
    simpa [ρ.rk_zero a.x a.x] using a.gap_incl ρ a.x 0
  len_ker_add_map f A := (length_le_add ρ f A).antisymm' <| by
    cases isEmpty_or_nonempty (Σ X, Kernel good X)
    · simp [length]
    exact ENNReal.iSup_add_iSup_le fun ⟨a, x, m, z⟩ ⟨b, _, y, n, e⟩ => by subst e; exact add_le_length ρ _ f m z n

theorem length_range (p : good P) (q : good Q) (u : P ⟶ Q) : length ρ (LinearMap.range ((functor good).map u).hom) = .ofReal (ρ.rk u) := by
  classical
  apply le_antisymm
  · refine iSup_le ?_; rintro ⟨⟨X, a⟩, _, x, rfl⟩
    obtain ⟨g, h⟩ := QuotientAddGroup.mk_surjective (x ⟨_, a⟩)
    refine (excess_le ρ (x := map u x) (a.incl q (g ≫ u)) ?_).trans (ENNReal.ofReal_le_ofReal ((gap_incl ..).trans (ρ.comp_le_right a.x p q _ _)))
    exact (Into.op_smul_eq_zero _ (g := g ≫ u) (by simp [← h])).2 (by simpa using a.mem_cut q _)
  let a : Kernel good P := ⟨p, p, 0⟩
  let x : Space good P := Pi.single ⟨_, a⟩ ↑(𝟙 P)
  refine (le_iInf fun ⟨k, h⟩ => ENNReal.ofReal_le_ofReal ?_).trans (a.le_length ρ (LinearMap.mem_range_self _ x))
  have := Into.gap_nonneg ρ (a := ⟨p, q, u⟩) ⟨k.b, k.f, (k.op_smul_eq_zero (x := map u x) (by simp [x])).1 h⟩
  simp only [Into.gap, size, a, ρ.rk_zero p p] at this ⊢; linarith

end Kernel

structure Rank.Model where
  R : Type (max u v)
  [ring : Ring R]
  [length : Length R]
  Φ : C ⥤ ModuleCat.{max u v} R
  [additive : Φ.Additive]
  len_range {P Q : C} : good P → good Q → ∀ u : P ⟶ Q, len (LinearMap.range (Φ.map u).hom) = .ofReal (ρ.rk u)

attribute [instance] Rank.Model.ring Rank.Model.length Rank.Model.additive

@[irreducible] def Rank.model [HasSums good] : ρ.Model := letI := Kernel.toLength ρ; ⟨_, Kernel.functor good, Kernel.length_range ρ⟩

end SteinbergRankThree.Bundles.Curves
