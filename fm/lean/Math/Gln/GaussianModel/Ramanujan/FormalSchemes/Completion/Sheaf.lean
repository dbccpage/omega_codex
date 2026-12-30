import Gln.GaussianModel.Ramanujan.FormalSchemes.Completion.ClosedPoints
import Gln.GaussianModel.Ramanujan.FormalSchemes.Defs

noncomputable section

namespace RamanujanBound.Formal.Example

open TopologicalSpace Filter Topology Variety

variable {k : Type} [Field k] {X : Variety k} {I : Ideal X.A} {s : X.Form} {a b c : X.A} {g g' : X.G} {N : ℕ} {x : Pt I} {U V : Opens (Pt I)}

section
variable {f f' : ∀ x : U, Stalk x.1}

def Near (f : ∀ x : U, Stalk x.1) (N : ℕ) (x : Pt I) (b a : X.A) : Prop :=
  ∀ᶠ y in 𝓝 x, ∀ h : y ∈ U, algebraMap X.A _ b * f ⟨y, h⟩ - algebraMap X.A _ a ∈ small y N

theorem Near.mul_left (h : Near f N x b a) (c : X.A) : Near f N x (c * b) (c * a) := h.mono fun y h m => by
  simpa [mul_sub, mul_assoc] using Ideal.mul_mem_left _ (algebraMap X.A _ c) (h m)

theorem Near.add (h : Near f N x b a) (h' : Near f' N x b c) : Near (f + f') N x b (a + c) := (h.and h').mono fun y h m => by
  simpa [mul_add, add_sub_add_comm] using add_mem (h.1 m) (h.2 m)

def IsSection (g : X.G) (f : ∀ x : U, Stalk x.1) : Prop := ∀ N, ∀ x ∈ U, ∃ s, x ∈ opens I s ∧ ∃ a ∈ X.deg (g + s.deg), Near f N x s.val a

theorem IsSection.of_mem (h : a ∈ X.deg g) : IsSection (U := U) g (algebraMap X.A _ a) := fun N x _ =>
  ⟨1, x.1.ideal.one_notMem, a, by simpa, by simp [Near]⟩

theorem IsSection.add (h : IsSection g f) (h' : IsSection g f') : IsSection g (f + f') := fun N x m => by
  obtain ⟨⟨s, hs, a, ha, e⟩, t, ht, b, hb, e'⟩ := And.intro (h N x m) (h' N x m)
  exact ⟨s * t, x.1.isPrime.mul_notMem hs ht, _, add_mem (X.mul_mem t.mem ha (by dsimp; abel)) (X.mul_mem s.mem hb (by dsimp; abel)),
    (mul_comm t.val _ ▸ e.mul_left t.val).add (e'.mul_left s.val)⟩

theorem IsSection.mul (h : IsSection g f) (h' : IsSection g' f') : IsSection (g + g') (f * f') := fun N x m => by
  obtain ⟨⟨s, hs, a, ha, e⟩, t, ht, b, hb, e'⟩ := And.intro (h N x m) (h' N x m)
  refine ⟨s * t, x.1.isPrime.mul_notMem hs ht, _, X.mul_mem ha hb (add_add_add_comm ..), (e.and e').mono fun y h m => ?_⟩
  simpa [mul_mul_mul_comm] using Ideal.mul_sub_mul_mem _ (h.1 m) (h.2 m)

end

variable (U)

def homogeneous : Submonoid (∀ x : U, Stalk x.1) where
  carrier := {f | ∃ g, IsSection g f}
  one_mem' := ⟨0, by simpa using IsSection.of_mem (U := U) X.one_mem⟩
  mul_mem' := fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, a.mul b⟩

def sections : Subalgebra X.A (∀ x : U, Stalk x.1) where
  __ := (homogeneous U).subsemiringClosure
  algebraMap_mem' := X.O.induction (fun g _ h => AddSubmonoid.subset_closure ⟨g, .of_mem h⟩) fun _ _ a b => by
    rw [map_add]; exact Subsemiring.add_mem _ a b

def Sec : Type := sections U
deriving CommRing, Algebra X.A

instance : Algebra k (Sec U) := .compHom _ (algebraMap k X.A)
instance : IsScalarTower k X.A (Sec U) := .of_algebraMap_eq fun _ => rfl

def toSec : X.A →ₐ[k] Sec U := IsScalarTower.toAlgHom ..

variable {U} {f f' : Sec U}

def germ (h : x ∈ U) : Sec U →ₐ[k] Stalk x := ⟨(Pi.evalRingHom _ (⟨x, h⟩ : U)).comp (sections U).val.toRingHom, fun _ => rfl⟩

@[simp] theorem germ_toSec (h : x ∈ U) (a : X.A) : germ h (toSec U a) = algebraMap X.A _ a := rfl

@[ext] theorem Sec.ext (h : ∀ x (h : x ∈ U), germ h f = germ h f') : f = f' := Subtype.ext (funext fun x => h x x.2)

def IsSection.sec {f : ∀ x : U, Stalk x.1} (h : IsSection g f) : Sec U := ⟨f, AddSubmonoid.subset_closure ⟨g, h⟩⟩

variable (w : X.G ≃+ ℤ) {n : ℤ}

def piece (U : Opens (Pt I)) (n : ℤ) : Submodule k (Sec U) where
  carrier := {f | IsSection (w.symm n) f.1}
  zero_mem' := show IsSection _ 0 by simpa using IsSection.of_mem (U := U) (zero_mem (X.deg (w.symm n)))
  add_mem' := IsSection.add
  smul_mem' c f h := by
    rw [Algebra.smul_def, ← zero_add (w.symm n)]
    exact (IsSection.of_mem (SetLike.algebraMap_mem_graded X.deg c)).mul h

theorem mem_piece : f ∈ piece w U n ↔ ∀ N, ∀ x ∈ U, ∃ s, x ∈ opens I s ∧ ∃ a ∈ X.deg (w.symm n + s.deg),
    ∀ᶠ y in 𝓝 x, ∀ h : y ∈ U, germ h (toSec U s.val * f - toSec U a) ∈ small y N := .rfl

theorem toSec_mem (h : a ∈ X.deg g) : toSec U a ∈ piece w U (w g) := IsSection.of_mem (by simpa)

instance : SetLike.GradedMonoid (piece w U) where
  one_mem := by simpa using toSec_mem (U := U) w X.one_mem
  mul_mem m n _ _ a b := show IsSection _ _ from map_add w.symm m n ▸ IsSection.mul a b

@[elab_as_elim] theorem Sec.induction {P : Sec U → Prop} (mem : ∀ n, ∀ f ∈ piece w U n, P f) (add : ∀ f g, P f → P g → P (f + g)) (f : Sec U) : P f := by
  obtain ⟨f, h⟩ := f
  induction h using AddSubmonoid.closure_induction with
  | mem f h => exact h.elim fun g h => mem (w g) _ (show IsSection _ f by simpa)
  | zero => exact mem 0 _ (zero_mem _)
  | add _ _ _ _ a b => exact add _ _ a b

theorem exists_numerator (h : f ∈ ⨆ (m) (_ : m ≠ n), piece w U m) (N : ℕ) (hx : x ∈ U) :
    ∃ s, x ∈ opens I s ∧ ∃ a, X.O.proj (w.symm n + s.deg) a = 0 ∧ Near f.1 N x s.val a := by
  rw [iSup_subtype'] at h
  induction h using Submodule.iSup_induction' with
  | mem m f h => obtain ⟨s, hs, a, ha, e⟩ := h N x hx; exact ⟨s, hs, a, X.O.proj_of_ne ha (by simpa using m.2), e⟩
  | zero => exact ⟨1, x.1.ideal.one_notMem, 0, map_zero _, show Near 0 _ _ _ _ by simp [Near]⟩
  | add _ _ _ _ p q =>
    obtain ⟨⟨s, hs, a, ha, e⟩, t, ht, b, hb, e'⟩ := And.intro p q
    refine ⟨s * t, x.1.isPrime.mul_notMem hs ht, t.val • a + s.val • b, ?_, (mul_comm t.val _ ▸ e.mul_left t.val).add (e'.mul_left s.val)⟩
    rw [map_add, X.O.proj_smul t.mem, X.O.proj_smul s.mem, Form.deg_mul]
    simp only [add_sub_assoc (w.symm n), add_sub_cancel_left, add_sub_cancel_right, ha, hb, smul_zero, add_zero]

instance [X.Homog I] : GradedAlgebra (piece w U) := by
  refine DirectSum.IsInternal.gradedAlgebra (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (fun n => Submodule.disjoint_def.2 fun f p q => Sec.ext fun x m => eq_zero_of_small fun N => ?_)
    (top_unique fun f _ => f.induction w (fun n _ => Submodule.mem_iSup_of_mem n) fun _ _ => add_mem))
  obtain ⟨⟨s, hs, a, ha, e⟩, t, ht, b, hb, e'⟩ := And.intro (p N x m) (exists_numerator w q N m)
  have := sub_mem ((e'.mul_left s.val).self_of_nhds m) ((e.mul_left t.val).self_of_nhds m)
  rw [mul_comm t.val, sub_sub_sub_cancel_left, ← map_sub] at this
  obtain ⟨u, hu, z⟩ := algebraMap_mem_small.1 this
  have z := X.O.proj_mem_of_mem z (u.deg + (t.deg + (w.symm n + s.deg)))
  rw [X.O.proj_add_smul u.mem, map_sub, X.O.proj_of_mem (X.mul_mem t.mem ha), ← smul_eq_mul s.val, X.O.proj_smul s.mem, ← add_assoc,
    add_sub_cancel_right, add_comm, hb, smul_zero, sub_zero] at z
  exact (Ideal.unit_mul_mem_iff_mem _ (isUnit_stalk hs)).1
    ((Submodule.sub_mem_iff_left _ (algebraMap_mem_small.2 (Point.near_of_smul ht ⟨u, hu, z⟩))).1 (e.self_of_nhds m))

theorem IsSection.res {f : ∀ x : U, Stalk x.1} (h : IsSection g f) (l : V ≤ U) : IsSection g fun x : V => f ⟨x, l x.2⟩ := fun N x m =>
  let ⟨s, hs, a, ha, e⟩ := h N x (l m); ⟨s, hs, a, ha, e.mono fun _ h m => h (l m)⟩

def res (l : V ≤ U) : Sec U →ₐ[k] Sec V :=
  let r : (∀ x : U, Stalk x.1) →+* ∀ x : V, Stalk x.1 := RingHom.pi fun x => Pi.evalRingHom _ (⟨x, l x.2⟩ : U)
  have : AddSubmonoid.closure (homogeneous U : Set (∀ x : U, Stalk x.1)) ≤ (sections V).toAddSubmonoid.comap r :=
    AddSubmonoid.closure_le.2 fun _ ⟨_, h⟩ => (h.res l).sec.2
  ⟨r.restrict (sections U) (sections V) fun _ h => this h, fun _ => rfl⟩

@[simp] theorem germ_res (l : V ≤ U) (h : x ∈ V) (f : Sec U) : germ h (res l f) = germ (l h) f := rfl
@[simp] theorem res_toSec (l : V ≤ U) (a : X.A) : res l (toSec U a) = toSec V a := rfl
theorem res_mem (l : V ≤ U) (h : f ∈ piece w U n) : res l f ∈ piece w V n := IsSection.res h l

theorem exists_glue {σ : Type} {V : σ → Opens (Pt I)} (l : ∀ i, V i ≤ U) {f : ∀ i, Sec (V i)} (c : ∀ x ∈ U, ∃ i, x ∈ V i) (m : ∀ i, f i ∈ piece w (V i) n)
    (e : ∀ i j, res (inf_le_left : V i ⊓ V j ≤ _) (f i) = res inf_le_right (f j)) : ∃ g ∈ piece w U n, ∀ i, res (l i) g = f i := by
  choose i c using c
  have e (x j) (h : x ∈ V j) : germ (c x (l j h)) (f _) = germ h (f j) := congrArg (germ (x := x) (U := V _ ⊓ V j) ⟨c x _, h⟩) (e _ j)
  have : IsSection (w.symm n) fun x : U => germ (c x x.2) (f _) := fun N x h => by
    obtain ⟨s, hs, a, ha, z⟩ := m _ N x (c x h)
    refine ⟨s, hs, a, ha, (z.and ((V _).2.eventually_mem (c x h))).mono fun y z _ => ?_⟩
    dsimp only
    rw [e y _ z.2]
    exact z.1 z.2
  exact ⟨this.sec, this, fun j => Sec.ext fun x => e x j⟩

variable [X.Projective] [IsAlgClosed k]

def ev (h : x ∈ U) : Sec U →ₐ[k] k := (exists_evaluation x).choose.comp (germ h)

@[simp] theorem ev_toSec (h : x ∈ U) (a : X.A) : ev h (toSec U a) = value x a := (exists_evaluation x).choose_spec.1 a

theorem ev_eq_zero (h : x ∈ U) (m : germ h f ∈ small x 1) : ev h f = 0 := (exists_evaluation x).choose_spec.2 _ m

variable (I) in
abbrev rings [X.Homog I] : Rings k where
  Z := Pt I
  O := Sec
  deg := piece w
  res := res
  res_self _ := rfl
  res_res _ _ _ := rfl
  res_mem l _ _ := res_mem w l
  locality _ _ _ c _ e := Sec.ext fun x h => (c x h).elim fun i m => congrArg (germ m) (e i)
  glue l _ _ := exists_glue w l
  ev := ev
  ev_res _ _ _ _ := rfl

end RamanujanBound.Formal.Example
