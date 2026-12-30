import Gln.GaussianModel.Ramanujan.Module.ProjectiveSpace
import Gln.GaussianModel.Ramanujan.Sheaf.Elements

noncomputable section
namespace RamanujanBound.Free
open CategoryTheory Axes MvPolynomial Function

variable (p r : ℕ)

abbrev Sp := Variety.space (ZMod p) (Fin (r + 1))

abbrev Poly := (Sp p r).A

abbrev GradedModules (R : Type) [Ring R] := GrMod (spaceDeg r) (ModuleCat.{0} R)

variable {r}

def red : MvPolynomial (Fin (r + 1)) ℤ →+* Poly p r := map (Int.castRingHom _)

theorem red_surjective : Surjective (red p (r := r)) := map_surjective _ ZMod.intCast_surjective

theorem red_mem {g : ℤ} {x} (h : x ∈ spaceDeg r g) : red p x ∈ (Sp p r).deg g :=
  fun d n => h fun e => n ((coeff_map _ x d).trans (by rw [e, map_zero]))

variable {R : Type} [Ring R] (M : GradedModules r R) {N P : GradedModules r R} {a b n : ℤ}

def Tot (_p : ℕ) (M : GradedModules r R) : Type := DirectSum ℤ fun n => M.obj n

namespace Tot

instance instAddCommGroup : AddCommGroup (Tot p M) := inferInstanceAs (AddCommGroup (DirectSum ℤ fun n => M.obj n))
instance instModule : Module R (Tot p M) := inferInstanceAs (Module R (DirectSum ℤ fun n => M.obj n))

def of (n : ℤ) : M.obj n →ₗ[R] Tot p M := DirectSum.lof R ℤ (fun n => M.obj n) n

def part (n : ℤ) : Tot p M →ₗ[R] M.obj n := DirectSum.component R ℤ (fun n => M.obj n) n

def desc {Z : Type} [AddCommGroup Z] (f : ∀ n, M.obj n →+ Z) : Tot p M →+ Z := DirectSum.toAddMonoid f

abbrev sheaf : (Variety.space ℤ (Fin (r + 1))).Sheaf (ModuleCat.{0} R) := M

def actInt : MvPolynomial (Fin (r + 1)) ℤ →+* AddMonoid.End (Tot p M) := GrMod.Total.actAll (sheaf M) (𝟭 _)

variable {p M}

@[simp] theorem part_of (m) : part p M n (of p M n m) = m := DirectSum.component.lof_self ..

theorem of_injective : Injective (of p M n) := LeftInverse.injective part_of

@[simp] theorem desc_of {Z : Type} [AddCommGroup Z] (f : ∀ n, M.obj n →+ Z) (m) : desc p M f (of p M n m) = f n m := DirectSum.toAddMonoid_of ..

@[elab_as_elim] theorem induction {C : Tot p M → Prop} (of : ∀ n m, C (of p M n m)) (add : ∀ x y, C x → C y → C (x + y)) (x) : C x :=
  DirectSum.induction_on x (by have := of 0 0; rwa [map_zero] at this) of add

variable [Algebra (ZMod p) R]

theorem nsmul_eq_zero (m : Tot p M) : p • m = 0 := by
  rw [← Nat.cast_smul_eq_nsmul R, ← map_natCast (algebraMap (ZMod p) R), ZMod.natCast_self, map_zero, zero_smul]

theorem ker_le : RingHom.ker (red p) ≤ RingHom.ker (actInt p M) := by
  change RingHom.ker (MvPolynomial.map (Int.castRingHom (ZMod p))) ≤ _
  rw [ker_map, ZMod.ker_intCastRingHom, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_natCast,
    map_natCast]
  exact AddMonoidHom.ext nsmul_eq_zero

variable (p M) in
@[irreducible] def act : Poly p r →+* AddMonoid.End (Tot p M) := (red p).liftOfSurjective (red_surjective p) ⟨actInt p M, ker_le⟩

instance : Module (Poly p r) (Tot p M) := .compHom _ (act p M)
instance (priority := 2000) base : Module (ZMod p) (Tot p M) := .compHom _ (algebraMap _ (Poly p r))
instance : IsScalarTower (ZMod p) (Poly p r) (Tot p M) := .of_algebraMap_smul fun _ _ => rfl

theorem red_smul (x) (m : Tot p M) : red p x • m = actInt p M x m := by
  change act p M _ m = _
  rw [act, RingHom.liftOfRightInverse_comp_apply]

theorem of_act {x} (hx : x ∈ spaceDeg r (b - a)) (m) : of p M b (M.act a b x m) = red p x • of p M a m :=
  (GrMod.Total.smul_of (sheaf M) (𝟭 _) hx (sub_add_cancel b a) m).symm.trans (red_smul x (of p M a m)).symm

theorem X_mem (i : Fin (r + 1)) (e : a + 1 = b) : X i ∈ spaceDeg r (b - a) := by
  rw [← e, add_sub_cancel_left]; exact (space r).mem i

theorem X_smul (e : a + 1 = b) (i) (m) : red p (X i) • of p M a m = of p M b (M.act a b (X i) m) := (of_act (X_mem i e) m).symm

@[simps] def _root_.RamanujanBound.Free.linearOfX {V W : Type} [AddCommGroup V] [Module (Poly p r) V] [AddCommGroup W] [Module (Poly p r) W] (f : V →+ W)
    (h : ∀ (i : Fin (r + 1)) v, f (red p (X i) • v) = red p (X i) • f v) : V →ₗ[Poly p r] W where
  toFun := f
  map_add' := f.map_add
  map_smul' x v := by
    obtain ⟨x, rfl⟩ := red_surjective p x
    rw [RingHom.id_apply]
    induction x using MvPolynomial.induction_on generalizing v with
    | C c => simp only [eq_intCast, map_intCast, Int.cast_smul_eq_zsmul, map_zsmul]
    | add x y hx hy => simp only [add_smul, map_add, hx, hy]
    | mul_X x i hx => rw [map_mul, mul_smul, mul_smul, hx, h]

def lift {V : Type} [AddCommGroup V] [Module (Poly p r) V] (f : ∀ n, M.obj n →+ V)
    (h : ∀ i n m, f (n + 1) (M.act n _ (X i) m) = red p (X i) • f n m) : Tot p M →ₗ[Poly p r] V :=
  linearOfX (desc p M f) fun i => induction (fun n m => by rw [X_smul rfl, desc_of, desc_of, h]) fun x y a b => by simp only [smul_add, map_add, a, b]

@[simp] theorem lift_of {V : Type} [AddCommGroup V] [Module (Poly p r) V] (f : ∀ n, M.obj n →+ V) (h) (m) : lift (p := p) f h (of p M n m) = f n m :=
  desc_of f m

instance : SMulCommClass (Poly p r) R (Tot p M) :=
  ⟨fun x c m => ((linearOfX (p := p) (r := r) (DistribSMul.toAddMonoidHom (Tot p M) c) fun i => induction
    (fun n m => by simp only [DistribSMul.toAddMonoidHom_apply, ← map_smul, X_smul rfl])
    fun x y a b => by simp only [smul_add, map_add, a, b]).map_smul x m).symm⟩

variable (p) in
def map (f : M ⟶ N) : Tot p M →ₗ[Poly p r] Tot p N :=
  lift (fun n => (of p N n).toAddMonoidHom.comp (f.app n).hom.toAddMonoidHom) fun i n m =>
    (congr(of p N _ ($(f.comm n (n + 1) (X i)) m))).trans (X_smul rfl i _).symm

@[simp] theorem map_of (f : M ⟶ N) (m) : map p f (of p M n m) = of p N n (f.app n m) := lift_of ..

theorem map_smul' (f : M ⟶ N) (c : R) (m) : map p f (c • m) = c • map p f m := by
  induction m using induction with
  | of n m => simp only [← map_smul, map_of]
  | add x y a b => simp only [smul_add, map_add, a, b]

theorem coe_map (f : M ⟶ N) : ⇑(map p f) = DirectSum.lmap fun n => (f.app n).hom :=
  funext <| induction (fun n m => (map_of f m).trans (DirectSum.lmap_lof (fun n => (f.app n).hom) n m).symm) fun x y a b =>
    (map_add ..).trans ((congrArg₂ (· + ·) a b).trans ((DirectSum.lmap fun n => (f.app n).hom).map_add x y).symm)

theorem shortExact {S : ShortComplex (GradedModules r R)} (h : S.ShortExact) :
    Injective (map p S.f) ∧ Function.Exact (map p S.f) (map p S.g) ∧ Surjective (map p S.g) := by
  rw [GrMod.shortExact_iff] at h
  rw [coe_map, coe_map]
  refine ⟨(DirectSum.lmap_injective _).2 fun n => (h n).moduleCat_injective_f, ?_, (DirectSum.lmap_surjective _).2 fun n => (h n).moduleCat_surjective_g⟩
  refine (LinearMap.exact_iff (f := DirectSum.lmap fun n => (S.f.app n).hom) (g := DirectSum.lmap fun n => (S.g.app n).hom)).2 ?_
  have e (n) : (S.f.app n).hom.range = (S.g.app n).hom.ker := (h n).exact.moduleCat_range_eq_ker
  simp only [DirectSum.ker_lmap, DirectSum.range_lmap, e]

variable (p M) in
def deg (n : ℤ) : Submodule (ZMod p) (Tot p M) := AddSubgroup.toZModSubmodule p (of p M n).toAddMonoidHom.range

theorem exists_red {g : ℤ} {x : Poly p r} (h : x ∈ (Sp p r).deg g) : ∃ y ∈ spaceDeg r g, red p y = x := by
  induction h using IsWeightedHomogeneous.induction_on with
  | zero => exact ⟨0, zero_mem _, map_zero _⟩
  | add _ _ _ _ a b => obtain ⟨⟨x, hx, rfl⟩, y, hy, rfl⟩ := And.intro a b; exact ⟨_, add_mem hx hy, map_add (red p) ..⟩
  | monomial d c e =>
    obtain ⟨c, rfl⟩ := ZMod.intCast_surjective c
    exact ⟨monomial d c, isWeightedHomogeneous_monomial _ _ _ e, map_monomial ..⟩

theorem exists_smul_of {x : Poly p r} (hx : x ∈ (Sp p r).deg (b - a)) (m) : ∃ n, of p M b n = x • of p M a m := by
  obtain ⟨y, hy, rfl⟩ := exists_red hx
  exact ⟨_, of_act hy m⟩

end Tot

abbrev tot [Algebra (ZMod p) R] : (Sp p r).Mod where
  carrier := Tot p M
  deg := Tot.deg p M
  internal := GrMod.Total.internal (Tot.sheaf M) (𝟭 _)
  smul_mem hx := by rintro ⟨m, rfl⟩; exact Tot.exists_smul_of (hx := by convert hx; exact add_sub_cancel_right (G := ℤ) ..) m

end RamanujanBound.Free
