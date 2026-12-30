import Gln.GaussianModel.RationalPoints.TestFunctions.Main

noncomputable section
namespace GaussianFoundations.Points.Construction
open MeasureTheory Zeros Zeros.Spectrum
open scoped RealInnerProductSpace

class ShiftRightModule {Z : outParam Flow} (S : outParam (Spectrum Z)) (E : Type*) [AddCommGroup E] [Module ℝ E] where
  rot : Z → E →ₗ[ℝ] E
  mul : E →ₗ[ℝ] S.N →ₗ[ℝ] E
  mul_mul (x a b) : mul (mul x a) b = mul x (a * b)
  rot_mul (z x a) : mul (rot z x) a = mul x (star (N.rot z⁻¹ (star a)))
  ext {x y} : (∀ a, mul x a = mul y a) → x = y

variable {Z : Flow} {S : Spectrum Z} {E F G I : Type*} [AddCommGroup E] [Module ℝ E] [ShiftRightModule S E]
  [AddCommGroup F] [Module ℝ F] [ShiftRightModule S F] [AddCommGroup G] [Module ℝ G] [ShiftRightModule S G]
  {M : I → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module ℝ (M i)] [∀ i, ShiftRightModule S (M i)]

namespace Probe
variable (z w : Z) (x : E) (a b : S.N)

def rot : E →ₗ[ℝ] E := ShiftRightModule.rot z
def shift : E →ₗ[ℝ] E := √(Z.exp z) • rot z
def mul : E →ₗ[ℝ] S.N →ₗ[ℝ] E := ShiftRightModule.mul

theorem shift_eq : shift z x = √(Z.exp z) • rot z x := rfl
theorem rot_eq : rot z x = (√(Z.exp z))⁻¹ • shift z x := (inv_smul_smul₀ (Real.sqrt_pos.2 (Z.exp_pos z)).ne' _).symm
theorem mul_mul : mul (mul x a) b = mul x (a * b) := ShiftRightModule.mul_mul x a b
theorem rot_mul : mul (rot z x) a = mul x (star (N.rot z⁻¹ (star a))) := ShiftRightModule.rot_mul z x a
theorem ext_mul {x y : E} (h : ∀ a, mul x a = mul y a) : x = y := ShiftRightModule.ext h
@[simp] theorem rot_one : rot (1 : Z) x = x := ext_mul fun a => by simp [rot_mul]
theorem rot_rot : rot w (rot z x) = rot (z * w) x := ext_mul fun a => by simp [rot_mul, N.rot_rot]
theorem mul_rot : mul x (N.rot z a) = rot z (mul x a) := ext_mul fun b => by simp [rot_mul, mul_mul, ← N.rot_mul_star]
theorem mul_shift : mul x (N.shift z a) = shift z (mul x a) := by simp [N.shift_apply, shift_eq, mul_rot]
@[simp] theorem shift_one : shift (1 : Z) x = x := by simp [shift_eq]
theorem shift_shift : shift w (shift z x) = shift (z * w) x := by simp [shift_eq, rot_rot, smul_smul, Real.sqrt_mul (Z.exp_pos z).le]

instance : ShiftRightModule S S.N where
  rot z := (N.rot z).toLinearMap
  mul := LinearMap.mul ℝ S.N
  mul_mul := mul_assoc
  rot_mul z x a := by simpa using N.rot_mul_star x (star a) z
  ext {x y} h := by
    have : (x - y) * star (x - y) = 0 := by rw [sub_mul, sub_eq_zero]; exact h _
    have k := N.norm_sq (x - y)
    rw [N.τ_comm, this] at k
    simpa [sub_eq_zero] using k

instance : ShiftRightModule S (∀ i, M i) where
  rot z := LinearMap.pi fun i => rot z ∘ₗ LinearMap.proj i
  mul := LinearMap.mk₂ ℝ (fun x a i => mul (x i) a) (by intros; ext; simp) (by intros; ext; simp) (by intros; ext; simp) (by intros; ext; simp)
  mul_mul x a b := funext fun i => mul_mul (x i) a b
  rot_mul z x a := funext fun i => rot_mul z (x i) a
  ext h := funext fun i => ext_mul fun a => congrFun (h a) i

instance : ShiftRightModule S (E × F) where
  rot z := (rot z).prodMap (rot z)
  mul := LinearMap.mk₂ ℝ (fun x a => (mul x.1 a, mul x.2 a)) (by simp) (by simp) (by simp) (by simp)
  mul_mul x a b := Prod.ext (mul_mul x.1 a b) (mul_mul x.2 a b)
  rot_mul z x a := Prod.ext (rot_mul z x.1 a) (rot_mul z x.2 a)
  ext h := Prod.ext (ext_mul fun a => congrArg Prod.fst (h a)) (ext_mul fun a => congrArg Prod.snd (h a))

@[simp] theorem rot_class : rot z a = N.rot z a := rfl
@[simp] theorem shift_class : shift z a = N.shift z a := rfl
@[simp] theorem mul_class : mul a b = a * b := rfl
@[simp] theorem rot_apply (x : ∀ i, M i) (i) : rot z x i = rot z (x i) := rfl
@[simp] theorem shift_apply (x : ∀ i, M i) (i) : shift z x i = shift z (x i) := rfl
@[simp] theorem mul_apply (x : ∀ i, M i) (i) : mul x a i = mul (x i) a := rfl
@[simp] theorem rot_prod (x : E × F) : rot z x = (rot z x.1, rot z x.2) := rfl
@[simp] theorem shift_prod (x : E × F) : shift z x = (shift z x.1, shift z x.2) := rfl
@[simp] theorem mul_prod (x : E × F) : mul x a = (mul x.1 a, mul x.2 a) := rfl

def span (s : Set E) : Submodule ℝ E := .span ℝ {y | ∃ x ∈ s, ∃ z : Z, shift z x = y}

theorem subset_span {s : Set E} : s ⊆ span s := fun x h => Submodule.subset_span ⟨x, h, 1, shift_one x⟩

theorem span_le {s : Set E} {U : Submodule ℝ E} (h : s ⊆ U) (k : ∀ z : Z, ∀ x ∈ U, shift z x ∈ U) : span s ≤ U :=
  Submodule.span_le.2 <| by rintro _ ⟨x, m, z, rfl⟩; exact k z x (h m)

theorem shift_mem_span {s : Set E} {x : E} (h : x ∈ span s) : shift z x ∈ span s := by
  refine (Submodule.span_le (p := (span s).comap (shift z))).2 ?_ h
  rintro _ ⟨x, m, w, rfl⟩
  exact Submodule.subset_span ⟨x, m, _, (shift_shift ..).symm⟩

theorem exists_central_injective (V : Submodule ℝ E) [FiniteDimensional ℝ V] : ∃ u : S.N, u.Central ∧ ∀ x ∈ V, mul x u = 0 → x = 0 := by
  let K (u : S.N) := LinearMap.ker (mul.flip u ∘ₗ V.subtype)
  obtain ⟨_, ⟨a, rfl⟩, min⟩ := IsArtinian.set_has_minimal (Set.range K) ⟨_, 0, rfl⟩
  have key (b : S.N) : ∃ u : S.N, u.Central ∧ K u = K a ∧ K u ≤ K b := by
    have := FiniteDimensional.span_of_finite ℝ (Set.toFinite {a, b})
    obtain ⟨u, c, h⟩ := N.exists_central (Submodule.span ℝ {a, b})
    have le (d) (m : d ∈ ({a, b} : Set S.N)) : K u ≤ K d := fun x (k : mul x.1 u = 0) => show mul x.1 d = 0 by
      rw [← h d (Submodule.subset_span m), ← mul_mul, k]; simp
    exact ⟨u, c, (le a (by simp)).eq_of_not_lt (min _ ⟨u, rfl⟩), le b (by simp)⟩
  obtain ⟨u, c, e, -⟩ := key 0
  refine ⟨u, c, fun x m h => ext_mul fun b => ?_⟩
  obtain ⟨v, -, e', le⟩ := key b
  rw [e', ← e] at le
  simpa [K] using @le ⟨x, m⟩ h

end Probe

open Probe

class IsProbeSpace (U : Submodule ℝ E) : Prop where
  finite : FiniteDimensional ℝ U
  shift_mem (z : Z) {x} : x ∈ U → shift z x ∈ U

namespace IsProbeSpace
variable {U V : Submodule ℝ E} [IsProbeSpace U] [IsProbeSpace V] {x : E}

instance (priority := low) : FiniteDimensional ℝ U := finite S

theorem rot_mem (z : Z) (h : x ∈ U) : rot z x ∈ U := rot_eq z x ▸ U.smul_mem _ (shift_mem z h)

theorem mul_mem (h : x ∈ U) (a : S.N) : mul x a ∈ U := by
  obtain ⟨u, -, inj⟩ := exists_central_injective (U ⊔ ℝ ∙ mul x a)
  obtain ⟨c, m, e⟩ := a.real u.support
  obtain ⟨y, hy, b, hb, k⟩ : ∃ y ∈ U, ∃ b : S.N, b.val = c * u.val ∧ mul y u = mul x b := by
    clear e
    induction m using Submodule.span_induction with
    | mem _ m => obtain ⟨z, rfl⟩ := m; exact ⟨_, rot_mem z h, _, by simp, rot_mul ..⟩
    | zero => exact ⟨0, zero_mem _, 0, by simp⟩
    | add _ _ _ _ p q => obtain ⟨y, m, b, p⟩ := p; obtain ⟨y', m', b', q⟩ := q; exact ⟨_, add_mem m m', b + b', by simp [p, q, add_mul]⟩
    | smul r _ _ p => obtain ⟨y, m, b, p⟩ := p; exact ⟨_, U.smul_mem r m, r • b, by simp [p]⟩
  obtain rfl : b = a * u := N.ext <| hb.trans <| funext fun π => by
    by_cases m : π ∈ u.support
    · simp [e π m]
    · simp [N.val_eq_zero m]
  have := inj (y - mul x a) (sub_mem (Submodule.mem_sup_left hy) (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))) (by simp [k, mul_mul])
  rwa [← sub_eq_zero.1 this]

instance : ShiftRightModule S U where
  rot z := (rot z).restrict fun _ => rot_mem z
  mul := LinearMap.mk₂ ℝ (fun x a => ⟨mul x.1 a, mul_mem x.2 a⟩) (by simp) (by simp) (by simp) (by simp)
  mul_mul x a b := Subtype.ext (mul_mul x.1 a b)
  rot_mul z x a := Subtype.ext (rot_mul z x.1 a)
  ext h := Subtype.ext (ext_mul fun a => congrArg Subtype.val (h a))

@[simp] theorem coe_rot (z : Z) (x : U) : (rot z x).1 = rot z x.1 := rfl
@[simp] theorem coe_shift (z : Z) (x : U) : (shift z x).1 = shift z x.1 := rfl
@[simp] theorem coe_mul (x : U) (a : S.N) : (mul x a).1 = mul x.1 a := rfl

instance : IsProbeSpace (⊥ : Submodule ℝ E) := ⟨inferInstance, by simp⟩
instance [FiniteDimensional ℝ E] : IsProbeSpace (⊤ : Submodule ℝ E) := ⟨inferInstance, by simp⟩
instance : IsProbeSpace (U ⊓ V) := ⟨inferInstance, fun z _ h => ⟨shift_mem z h.1, shift_mem z h.2⟩⟩
instance : IsProbeSpace (U ⊔ V) := ⟨inferInstance, fun z _ h => by
  obtain ⟨x, m, y, n, rfl⟩ := Submodule.mem_sup.1 h
  rw [map_add]; exact Submodule.add_mem_sup (shift_mem z m) (shift_mem z n)⟩
instance (e : S.N) : IsProbeSpace e.ideal := ⟨inferInstance, by rintro z _ ⟨a, rfl⟩; exact ⟨_, N.mul_shift e a z⟩⟩

theorem span {s : Set E} (f : s.Finite) (h : ∀ x ∈ s, ∃ u, mul x u = x) : IsProbeSpace (span s) := by
  refine ⟨?_, fun z _ => shift_mem_span z⟩
  choose u hu using h
  have := f.to_subtype
  refine Submodule.finiteDimensional_of_le (S₂ := ⨆ x : s, (u x x.2).ideal.map (mul x.1)) (Submodule.span_le.2 ?_)
  rintro _ ⟨x, m, z, rfl⟩
  exact Submodule.mem_iSup_of_mem ⟨x, m⟩ ⟨_, shift_mem z (N.self_mem_ideal _), (mul_shift z x (u x m)).trans (by rw [hu])⟩

theorem span_lists {s : Set (I → S.N)} (f : s.Finite) (h : ∀ x ∈ s, (Set.range x).Finite) : IsProbeSpace (Probe.span s) := span f fun x m => by
  have := FiniteDimensional.span_of_finite ℝ (h x m)
  obtain ⟨u, c, k⟩ := N.exists_central (Submodule.span ℝ (Set.range x))
  exact ⟨u, funext fun i => (c.comm _).symm.trans (k _ (Submodule.subset_span ⟨i, rfl⟩))⟩

instance pi [Finite I] (U : ∀ i, Submodule ℝ (M i)) [∀ i, IsProbeSpace (U i)] : IsProbeSpace (Submodule.pi Set.univ U) :=
  ⟨Module.Finite.iff_fg.2 (Submodule.fg_pi fun _ => Module.Finite.iff_fg.1 (finite S)), fun z _ h i m => shift_mem z (h i m)⟩

end IsProbeSpace

variable (E F) in
structure ShiftEquivariantMap extends E →ₗ[ℝ] F where
  map_shift' (z : Z) (x) : toLinearMap (shift z x) = shift z (toLinearMap x)

namespace ShiftEquivariantMap

instance instFunLike : FunLike (ShiftEquivariantMap E F) E F := ⟨(·.1), fun ⟨_, _⟩ ⟨_, _⟩ h => by congr; exact DFunLike.coe_injective h⟩
instance : LinearMapClass (ShiftEquivariantMap E F) ℝ E F where
  map_add f := f.1.map_add
  map_smulₛₗ f := f.1.map_smul

variable (f : ShiftEquivariantMap E F) (z : Z) (x : E)

@[ext] theorem ext {f g : ShiftEquivariantMap E F} (h : ∀ x, f x = g x) : f = g := DFunLike.ext _ _ h
@[simp] theorem coe_toLinearMap : ⇑f.toLinearMap = f := rfl
@[simp] theorem coe_mk (f : E →ₗ[ℝ] F) (h) : ⇑(⟨f, h⟩ : ShiftEquivariantMap E F) = f := rfl
@[simp] theorem map_shift : f (shift z x) = shift z (f x) := f.map_shift' z x
@[simp] theorem map_rot : f (rot z x) = rot z (f x) := by simp [rot_eq]

protected def id : ShiftEquivariantMap E E := ⟨.id, fun _ _ => rfl⟩
def comp (g : ShiftEquivariantMap F G) (f : ShiftEquivariantMap E F) : ShiftEquivariantMap E G := ⟨g.1 ∘ₗ f.1, by simp⟩
def fst : ShiftEquivariantMap (E × F) E := ⟨.fst .., fun _ _ => rfl⟩
def snd : ShiftEquivariantMap (E × F) F := ⟨.snd .., fun _ _ => rfl⟩
def inl : ShiftEquivariantMap E (E × F) := ⟨.inl .., by simp⟩
def inr : ShiftEquivariantMap F (E × F) := ⟨.inr .., by simp⟩
def prod (g : ShiftEquivariantMap E G) : ShiftEquivariantMap E (F × G) := ⟨f.1.prod g.1, by simp⟩
def proj (i : I) : ShiftEquivariantMap (∀ i, M i) (M i) := ⟨.proj i, fun _ _ => rfl⟩
def pi (f : ∀ i, ShiftEquivariantMap E (M i)) : ShiftEquivariantMap E (∀ i, M i) := ⟨.pi fun i => (f i).1, fun z x => funext fun i => (f i).map_shift z x⟩
def subtype (U : Submodule ℝ E) [IsProbeSpace U] : ShiftEquivariantMap U E := ⟨U.subtype, fun _ _ => rfl⟩
def codRestrict (U : Submodule ℝ F) [IsProbeSpace U] (h : ∀ x, f x ∈ U) : ShiftEquivariantMap E U := ⟨f.1.codRestrict U h, fun z x => Subtype.ext (f.map_shift z x)⟩
def inclusion {U V : Submodule ℝ E} [IsProbeSpace U] [IsProbeSpace V] (h : U ≤ V) : ShiftEquivariantMap U V := ⟨U.inclusion h, fun _ _ => rfl⟩
def mulLeft : ShiftEquivariantMap S.N E := ⟨mul x, fun z a => mul_shift z x a⟩

instance instZero : Zero (ShiftEquivariantMap E F) := ⟨0, by simp⟩
instance instAdd : Add (ShiftEquivariantMap E F) := ⟨fun f g => ⟨f.1 + g.1, by simp⟩⟩
instance : SMul ℝ (ShiftEquivariantMap E F) := ⟨fun c f => ⟨c • f.1, by simp⟩⟩
instance instSMulNat : SMul ℕ (ShiftEquivariantMap E F) := ⟨fun c f => ⟨c • f.1, by simp⟩⟩
instance instAddCommMonoid : AddCommMonoid (ShiftEquivariantMap E F) := DFunLike.coe_injective.addCommMonoid _ rfl (fun _ _ => rfl) fun _ _ => rfl
instance : Module ℝ (ShiftEquivariantMap E F) := Function.Injective.module ℝ ⟨⟨DFunLike.coe, rfl⟩, fun _ _ => rfl⟩ DFunLike.coe_injective fun _ _ => rfl

@[simp] theorem id_apply : ShiftEquivariantMap.id x = x := rfl
@[simp] theorem comp_apply (g : ShiftEquivariantMap F G) : g.comp f x = g (f x) := rfl
@[simp] theorem fst_apply (x : E × F) : fst x = x.1 := rfl
@[simp] theorem snd_apply (x : E × F) : snd x = x.2 := rfl
@[simp] theorem inl_apply : inl x = (x, (0 : F)) := rfl
@[simp] theorem inr_apply : inr x = ((0 : F), x) := rfl
@[simp] theorem prod_apply (g : ShiftEquivariantMap E G) : f.prod g x = (f x, g x) := rfl
@[simp] theorem proj_apply (i) (x : ∀ i, M i) : proj i x = x i := rfl
@[simp] theorem pi_apply (f : ∀ i, ShiftEquivariantMap E (M i)) (i) : pi f x i = f i x := rfl
@[simp] theorem subtype_apply (U : Submodule ℝ E) [IsProbeSpace U] (x : U) : subtype U x = x := rfl
@[simp] theorem codRestrict_apply (U : Submodule ℝ F) [IsProbeSpace U] (h) : (f.codRestrict U h x).1 = f x := rfl
@[simp] theorem inclusion_apply {U V : Submodule ℝ E} [IsProbeSpace U] [IsProbeSpace V] (h : U ≤ V) (x : U) : (inclusion h x).1 = x := rfl
@[simp] theorem mulLeft_apply (a : S.N) : mulLeft x a = mul x a := rfl
@[simp] theorem zero_apply : (0 : ShiftEquivariantMap E F) x = 0 := rfl
@[simp] theorem add_apply (g : ShiftEquivariantMap E F) : (f + g) x = f x + g x := rfl
@[simp] theorem smul_apply (c : ℝ) : (c • f) x = c • f x := rfl
@[simp] theorem sum_apply (s : Finset I) (f : I → ShiftEquivariantMap E F) : (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x :=
  map_sum (⟨⟨(· x), rfl⟩, fun _ _ => rfl⟩ : ShiftEquivariantMap E F →+ F) f s

instance (U : Submodule ℝ E) [IsProbeSpace U] : IsProbeSpace (U.map f.1) := ⟨inferInstance, by rintro z _ ⟨x, m, rfl⟩; exact ⟨_, IsProbeSpace.shift_mem z m, f.map_shift z x⟩⟩

variable [FiniteDimensional ℝ E]

instance : IsProbeSpace (LinearMap.range f.1) := ⟨inferInstance, by rintro z _ ⟨x, rfl⟩; exact ⟨_, f.map_shift z x⟩⟩
instance : IsProbeSpace (LinearMap.ker f.1) := ⟨inferInstance, by simp +contextual⟩

@[simp] protected theorem map_mul (a : S.N) : f (mul x a) = mul (f x) a := by
  obtain ⟨y, h⟩ := IsProbeSpace.mul_mem (U := LinearMap.range (ShiftEquivariantMap.id.prod f).1) ⟨x, rfl⟩ a
  obtain rfl : y = mul x a := congrArg Prod.fst h
  exact congrArg Prod.snd h

end ShiftEquivariantMap

theorem exists_inner_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (V : Submodule ℝ H) [FiniteDimensional ℝ V] (ℓ : H →ₗ[ℝ] ℝ) :
    ∃ k : H, ∀ a ∈ V, ⟪k, a⟫ = ℓ a :=
  let ⟨k, h⟩ := (InnerProductSpace.toDual ℝ V).surjective (ℓ ∘ₗ V.subtype).toContinuousLinearMap
  ⟨k, fun a m => DFunLike.congr_fun h ⟨a, m⟩⟩

namespace Probe
variable [FiniteDimensional ℝ E]

variable (E) in
theorem exists_unit : ∃ u : S.N, u.Central ∧ ∀ x : E, mul x u = x := by
  obtain ⟨u, c, h⟩ := exists_central_injective (⊤ : Submodule ℝ E)
  exact ⟨u, c, fun x => sub_eq_zero.1 (h _ trivial (by simp [mul_mul, c.mul_self]))⟩

theorem integral_shift {φ : Z → ℝ} (h : S.FinTest φ) (ℓ : E →ₗ[ℝ] ℝ) (x : E) :
    (Integrable fun z => φ z * ℓ (shift z x)) ∧ ∫ z, φ z * ℓ (shift z x) = ℓ (mul x (S.classOf φ)) := by
  obtain ⟨u, -, e⟩ := exists_unit E
  simpa [mul_shift, ← mul_mul, e] using N.integral_shift u h (ℓ ∘ₗ mul x)

theorem exists_class (ℓ : E →ₗ[ℝ] ℝ) (x : E) : ∃ k : S.N, ∀ a, ⟪k, a⟫ = ℓ (mul x a) := by
  obtain ⟨u, -, e⟩ := exists_unit E
  obtain ⟨k, h⟩ := exists_inner_eq u.ideal (ℓ ∘ₗ mul x)
  refine ⟨star u * k, fun a => ?_⟩
  rw [N.inner_mul_left, star_star, h (u * a) ⟨a, rfl⟩, LinearMap.comp_apply, ← mul_mul, e]

end Probe
end GaussianFoundations.Points.Construction
