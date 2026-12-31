import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Order.Filter.Ultrafilter.Basic

noncomputable section
namespace GaussianVarieties.Contract
open Filter Matrix
open scoped Kronecker

local notation "ℚ̄" => AlgebraicClosure ℚ

structure Frame {I : Type} (Ω : I → Type) (O : Type) [Ring O] [Algebra ℚ̄ O] where
  w : I → Type
  [fintype (i) : Fintype (w i)]
  [dec (i) : DecidableEq (w i)]
  head {i} : Ω i → w i
  tail {i} : Ω i → Ω i
  ext {i} {x y : Ω i} : head x = head y → tail x = tail y → x = y
  shift : O →ₐ[ℚ̄] O

attribute [instance] Frame.fintype Frame.dec

namespace Frame
variable {I O : Type} {Ω B : I → Type} [Ring O] [Algebra ℚ̄ O] (𝔣 𝔤 : Frame Ω O)

abbrev one : Frame Ω O := ⟨fun _ => Unit, fun _ => (), id, fun _ => id, .id _ _⟩

abbrev mul : Frame Ω O where
  w i := 𝔣.w i × 𝔤.w i
  head x := (𝔣.head x, 𝔤.head (𝔣.tail x))
  tail x := 𝔤.tail (𝔣.tail x)
  ext h k := 𝔣.ext (congrArg Prod.fst h) (𝔤.ext (congrArg Prod.snd h) k)
  shift := 𝔣.shift.comp 𝔤.shift

abbrev Mat (B : I → Type) := ∀ i, Matrix (𝔣.w i) (𝔣.w i) (B i)

open Classical in
def ker [∀ i, Zero (B i)] (m : 𝔣.Mat B) (i) (x y : Ω i) : B i := if 𝔣.tail x = 𝔣.tail y then m i (𝔣.head x) (𝔣.head y) else 0

theorem ext_iff {i} {x y : Ω i} : x = y ↔ 𝔣.tail x = 𝔣.tail y ∧ 𝔣.head x = 𝔣.head y := ⟨by simp +contextual, fun h => 𝔣.ext h.2 h.1⟩

theorem ker_kronecker [∀ i, Ring (B i)] (m : 𝔣.Mat B) : ((𝔣.mul 𝔤).ker fun i => m i ⊗ₖ 1) = 𝔣.ker m := by
  classical
  ext i x y
  simp only [ker, kroneckerMap_apply, one_apply]
  have := 𝔤.ext_iff (x := 𝔣.tail x) (y := 𝔣.tail y)
  split_ifs <;> first | tauto | simp

theorem ker_diagonal [∀ i, Zero (B i)] (b : ∀ i, B i) : (𝔣.ker fun i => diagonal fun _ => b i) = 𝔤.ker fun i => diagonal fun _ => b i := by
  ext i x y
  have := 𝔣.ext_iff (x := x) (y := y)
  have := 𝔤.ext_iff (x := x) (y := y)
  simp only [ker, diagonal_apply]
  split_ifs <;> tauto

end Frame

structure Local (A : Type) [CommRing A] : Type 1 where
  I : Type
  filter : Ultrafilter I
  Ω : I → Type
  O : Type
  [ring : Ring O]
  [algebra : Algebra ℚ̄ O]
  frames : Set (Frame Ω O)
  one_mem : .one ∈ frames
  mul_mem {𝔣 𝔤} : 𝔣 ∈ frames → 𝔤 ∈ frames → 𝔣.mul 𝔤 ∈ frames
  act : (∀ i, Ω i → Ω i → A) → O
  act_one {𝔣} : 𝔣 ∈ frames → act (𝔣.ker 1) = 1
  act_add {𝔣} : 𝔣 ∈ frames → ∀ m n, act (𝔣.ker (m + n)) = act (𝔣.ker m) + act (𝔣.ker n)
  act_mul {𝔣} : 𝔣 ∈ frames → ∀ m n, act (𝔣.ker (m * n)) = act (𝔣.ker m) * act (𝔣.ker n)
  act_congr {𝔣} : 𝔣 ∈ frames → ∀ m n, (∀ᶠ i in filter, m i = n i) → act (𝔣.ker m) = act (𝔣.ker n)
  act_shift {𝔣} : 𝔣 ∈ frames → ∀ m x, Commute (act (𝔣.ker m)) (𝔣.shift x)
  shift_act {𝔣 𝔤} : 𝔣 ∈ frames → 𝔤 ∈ frames → ∀ m, 𝔣.shift (act (𝔤.ker m)) = act ((𝔣.mul 𝔤).ker fun i => 1 ⊗ₖ m i)
  spare : O →ₐ[ℚ̄] O
  spare_act {𝔣} : 𝔣 ∈ frames → ∀ m, spare (act (𝔣.ker m)) = act (𝔣.ker m)
  spare_shift {𝔣} : 𝔣 ∈ frames → ∀ x, spare (𝔣.shift x) = 𝔣.shift (spare x)

attribute [instance] Local.ring Local.algebra

variable {A : Type} [CommRing A] (G : Local A) (Λ : Type) [Ring Λ]

namespace Local

abbrev Frame := Contract.Frame G.Ω G.O

class Has (𝔣 : G.Frame) : Prop where
  mem : 𝔣 ∈ G.frames

variable (𝔣 𝔤 : G.Frame) [G.Has 𝔣] [G.Has 𝔤]

instance : G.Has .one := ⟨G.one_mem⟩
instance : G.Has (𝔣.mul 𝔤) := ⟨G.mul_mem Has.mem Has.mem⟩

def mat : 𝔣.Mat (fun _ => A) →+* G.O := .mk' ⟨⟨(G.act <| 𝔣.ker ·), G.act_one Has.mem⟩, G.act_mul Has.mem⟩ (G.act_add Has.mem)

theorem mat_congr {m n} (h : ∀ᶠ i in G.filter, m i = n i) : G.mat 𝔣 m = G.mat 𝔣 n := G.act_congr Has.mem m n h
theorem mat_shift (m x) : Commute (G.mat 𝔣 m) (𝔣.shift x) := G.act_shift Has.mem m x
theorem spare_mat (m) : G.spare (G.mat 𝔣 m) = G.mat 𝔣 m := G.spare_act Has.mem m
theorem mat_left (m : 𝔣.Mat fun _ => A) : (G.mat (𝔣.mul 𝔤) fun i => m i ⊗ₖ 1) = G.mat 𝔣 m := congrArg G.act (𝔣.ker_kronecker 𝔤 m)

theorem mat_kronecker (m : 𝔣.Mat fun _ => A) (n : 𝔤.Mat fun _ => A) : (G.mat (𝔣.mul 𝔤) fun i => m i ⊗ₖ n i) = 𝔣.shift (G.mat 𝔤 n) * G.mat 𝔣 m := by
  rw [show 𝔣.shift (G.mat 𝔤 n) = G.mat (𝔣.mul 𝔤) _ from G.shift_act Has.mem Has.mem n, ← G.mat_left 𝔣 𝔤, ← map_mul]
  congr; ext1 i; simp [← mul_kronecker_mul]

structure Value : Type 1 where
  carrier : Type
  [group : AddCommGroup carrier]
  [module : Module Λ carrier]
  op : G.O →+* Module.End Λ carrier

attribute [instance] Value.group Value.module

instance : CoeSort (G.Value Λ) Type := ⟨Value.carrier⟩

namespace Value
variable {G Λ} (Q Q' Q'' : G.Value Λ)

def Hom (f : Q →ₗ[Λ] Q') : Prop := ∀ x q, f (Q.op (G.spare x) q) = Q'.op (G.spare x) (f q)

def Stable (N : Submodule Λ Q) : Prop := ∀ x, ∀ q ∈ N, Q.op (G.spare x) q ∈ N

def Whole (N : Submodule Λ Q) : Prop := ∀ x, ∀ q ∈ N, Q.op x q ∈ N

def scalar : ℚ̄ →+* Module.End Λ Q := Q.op.comp (algebraMap _ _)

def piHom (M α : Type) [AddCommGroup M] [Module Λ M] : Module.End Λ M →+* Module.End Λ (α → M) := ⟨⟨⟨(·.compLeft α), rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩

@[simp] theorem piHom_apply {M α : Type} [AddCommGroup M] [Module Λ M] (f s a) : piHom (Λ := Λ) M α f s a = f (s a) := rfl

abbrev pi (α : Type) : G.Value Λ := ⟨α → Q, (piHom Q α).comp Q.op⟩

variable {Q Q' Q''} {f : Q →ₗ[Λ] Q'} {g : Q' →ₗ[Λ] Q''} {N : Submodule Λ Q}

theorem Hom.mat (h : Q.Hom Q' f) (m q) : f (Q.op (G.mat 𝔣 m) q) = Q'.op (G.mat 𝔣 m) (f q) := G.spare_mat 𝔣 m ▸ h _ q
theorem Hom.scalar (h : Q.Hom Q' f) (c q) : f (Q.scalar c q) = Q'.scalar c (f q) := by simpa [Value.scalar] using h (algebraMap _ _ c) q
theorem Hom.comp (k : Q'.Hom Q'' g) (h : Q.Hom Q' f) : Q.Hom Q'' (g ∘ₗ f) := fun x q => (congrArg g (h x q)).trans (k x _)
theorem Stable.mat (h : Q.Stable N) (m) {q} (k : q ∈ N) : Q.op (G.mat 𝔣 m) q ∈ N := G.spare_mat 𝔣 m ▸ h _ q k
theorem Whole.stable (h : Q.Whole N) : Q.Stable N := fun _ => h _

theorem op_comm {x y} (h : Commute x y) (q : Q) : Q.op x (Q.op y q) = Q.op y (Q.op x q) := LinearMap.congr_fun (h.map Q.op) q

end Value
end Local

variable (A) in
structure Bounds {I : Type} (B : I → Type) [∀ i, Ring (B i)] [∀ i, Algebra A (B i)] where
  Adm : (∀ i, Submodule A (B i)) → Prop
  one : Adm 1
  mul {H K} : Adm H → Adm K → Adm (H * K)
  mono {H K} : Adm K → H ≤ K → Adm H

structure Bounds.Hom {I : Type} {B B' : I → Type} [∀ i, Ring (B i)] [∀ i, Algebra A (B i)] [∀ i, Ring (B' i)] [∀ i, Algebra A (B' i)] (𝓑' : Bounds A B') (𝓑 : Bounds A B) where
  map (i) : B' i →ₐ[A] B i
  adm {H} : 𝓑'.Adm H → 𝓑.Adm fun i => (H i).map (map i).toLinearMap

variable {G Λ} {B B' : G.I → Type} [∀ i, Ring (B i)] [∀ i, Algebra A (B i)] [∀ i, Ring (B' i)] [∀ i, Algebra A (B' i)]

variable (B) in
def Bounds.all : Bounds A B := ⟨fun _ => True, trivial, fun _ => id, fun h _ => h⟩

def Entries {𝔣 : G.Frame} (H : ∀ i, Submodule A (B i)) (m : 𝔣.Mat B) : Prop := ∀ i p q, m i p q ∈ H i

namespace Entries
variable {𝔣 : G.Frame} {H K : ∀ i, Submodule A (B i)} {m n : 𝔣.Mat B}

theorem mul (h : Entries H m) (k : Entries K n) : Entries (H * K) (m * n) :=
  fun i p q => Submodule.sum_mem _ fun r _ => Submodule.mul_mem_mul (h i p r) (k i r q)

theorem sum {J : Type} (s : Finset J) {m : J → 𝔣.Mat B} (h : ∀ j, Entries H (m j)) : Entries H (∑ j ∈ s, m j) := fun i p q => by
  rw [Finset.sum_apply, Matrix.sum_apply]; exact Submodule.sum_mem _ fun j _ => h j i p q

theorem scalar (m : 𝔣.Mat fun _ => A) : Entries 1 fun i => (m i).map (algebraMap A (B i)) := fun _ _ _ => Submodule.algebraMap_mem _

theorem diagonal {b : ∀ i, B i} (h : ∀ i, b i ∈ H i) : Entries (𝔣 := 𝔣) H fun i => diagonal fun _ => b i := fun i p q => by
  by_cases e : p = q <;> simp [e, h]

end Entries

variable (G Λ) in
structure Local.Mod (𝓑 : Bounds A B) : Type 1 extends G.Value Λ where
  act : (∀ i, G.Ω i → G.Ω i → B i) → Module.End Λ carrier
  act_add {𝔣} [G.Has 𝔣] {H m n} : 𝓑.Adm H → Entries H m → Entries H n → act (𝔣.ker (m + n)) = act (𝔣.ker m) + act (𝔣.ker n)
  act_mul {𝔣} [G.Has 𝔣] {H K m n} : 𝓑.Adm H → 𝓑.Adm K → Entries H m → Entries K n → act (𝔣.ker (m * n)) = act (𝔣.ker m) * act (𝔣.ker n)
  act_scalar {𝔣} [G.Has 𝔣] (m : 𝔣.Mat fun _ => A) : act (𝔣.ker fun i => (m i).map (algebraMap A (B i))) = op (G.mat 𝔣 m)
  act_shift {𝔣} [G.Has 𝔣] {H m} : 𝓑.Adm H → Entries H m → ∀ x q, act (𝔣.ker m) (op (𝔣.shift x) q) = op (𝔣.shift x) (act (𝔣.ker m) q)

namespace Local
variable {𝓑 : Bounds A B} {𝓑' : Bounds A B'}

instance : CoeSort (G.Mod Λ 𝓑) Type := ⟨fun M => M.carrier⟩

abbrev Value.toMod (Q : G.Value Λ) : G.Mod Λ (.all fun _ => A) where
  toValue := Q
  act k := Q.op (G.act k)
  act_add _ _ _ := by rw [G.act_add Has.mem, map_add]
  act_mul _ _ _ _ := by rw [G.act_mul Has.mem, map_mul]
  act_scalar _ := rfl
  act_shift _ _ _ := Q.op_comm (G.mat_shift ..)

namespace Mod
variable (M M' M'' : G.Mod Λ 𝓑) {𝔣 : G.Frame} [G.Has 𝔣] {H K : ∀ i, Submodule A (B i)} {m : 𝔣.Mat B} {b c : ∀ i, B i}

@[simp] theorem act_zero : M.act (𝔣.ker 0) = 0 := by
  simpa using M.act_add (𝔣 := 𝔣) (m := 0) (n := 0) 𝓑.one (fun _ _ _ => zero_mem _) fun _ _ _ => zero_mem _

theorem act_sum {J : Type} (s : Finset J) {m : J → 𝔣.Mat B} (a : 𝓑.Adm H) (h : ∀ j, Entries H (m j)) :
    M.act (𝔣.ker (∑ j ∈ s, m j)) = ∑ j ∈ s, M.act (𝔣.ker (m j)) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons j s n ih => rw [Finset.sum_cons, Finset.sum_cons, M.act_add a (h j) (.sum s h), ih]

theorem act_comm (a : 𝓑.Adm H) (h : Entries H m) (c q) : M.act (𝔣.ker m) (M.scalar c q) = M.scalar c (M.act (𝔣.ker m) q) := by
  simpa [Value.scalar] using M.act_shift a h (algebraMap _ _ c) q

def Maps (H : ∀ i, Submodule A (B i)) (N N' : Submodule Λ M) : Prop := ∀ ⦃𝔣⦄ [G.Has 𝔣] ⦃m⦄, Entries H m → ∀ q ∈ N, M.act (𝔣.ker m) q ∈ N'

structure Hom (f : M →ₗ[Λ] M') : Prop where
  op : M.toValue.Hom M'.toValue f
  act : ∀ {𝔣} [G.Has 𝔣] {H m}, 𝓑.Adm H → Entries H m → ∀ q, f (M.act (𝔣.ker m) q) = M'.act (𝔣.ker m) (f q)

variable {M M' M''} in
theorem Hom.comp {f g} (k : M'.Hom M'' g) (h : M.Hom M' f) : M.Hom M'' (g ∘ₗ f) :=
  ⟨k.op.comp h.op, fun a e q => (congrArg g (h.act a e q)).trans (k.act a e _)⟩

def smul (b : ∀ i, B i) : Module.End Λ M := M.act ((.one : G.Frame).ker fun i => diagonal fun _ => b i)

theorem smul_eq (𝔣 : G.Frame) (b) : M.smul b = M.act (𝔣.ker fun i => diagonal fun _ => b i) := congrArg _ (Frame.ker_diagonal ..)

@[simp] theorem smul_zero : M.smul 0 = 0 := M.act_zero (𝔣 := .one)

@[simp] theorem smul_one : M.smul 1 = 1 := by simpa [smul] using M.act_scalar (𝔣 := .one) 1

theorem smul_add (a : 𝓑.Adm H) (h : ∀ i, b i ∈ H i) (k : ∀ i, c i ∈ H i) : M.smul (b + c) = M.smul b + M.smul c := by
  rw [smul, smul, smul, ← M.act_add a (.diagonal h) (.diagonal k)]; congr 2

theorem smul_mul (a : 𝓑.Adm H) (a' : 𝓑.Adm K) (h : ∀ i, b i ∈ H i) (k : ∀ i, c i ∈ K i) : M.smul (b * c) = M.smul b * M.smul c := by
  rw [smul, smul, smul, ← M.act_mul a a' (.diagonal h) (.diagonal k)]; congr 2; ext1 i; simp

theorem smul_op (a : 𝓑.Adm H) (h : ∀ i, b i ∈ H i) (x q) : M.smul b (M.op x q) = M.op x (M.smul b q) := M.act_shift (𝔣 := .one) a (.diagonal h) x q

theorem smul_act (a : 𝓑.Adm H) (a' : 𝓑.Adm K) (h : ∀ i, b i ∈ H i) (k : Entries K m) (c : ∀ i p q, Commute (b i) (m i p q)) :
    Commute (M.smul b) (M.act (𝔣.ker m)) := by
  rw [commute_iff_eq, M.smul_eq 𝔣, ← M.act_mul a a' (.diagonal h) k, ← M.act_mul a' a k (.diagonal h)]
  congr 2; ext i p q; simpa using (c i p q).eq

variable {M} in
theorem Maps.smul {N N'} (m : M.Maps H N N') (h : ∀ i, b i ∈ H i) {q} (k : q ∈ N) : M.smul b q ∈ N' := m (.diagonal h) q k

abbrev pi (α : Type) : G.Mod Λ 𝓑 where
  toValue := M.toValue.pi α
  act k := Value.piHom M α (M.act k)
  act_add a h k := by rw [M.act_add a h k, map_add]
  act_mul a a' h k := by rw [M.act_mul a a' h k, map_mul]
  act_scalar m := by rw [M.act_scalar]; rfl
  act_shift a h x q := funext fun _ => M.act_shift a h x _

omit [G.Has 𝔣] in
theorem map_ker (φ : ∀ i, B' i →ₐ[A] B i) (m : 𝔣.Mat B') : (fun i x y => φ i (𝔣.ker m i x y)) = 𝔣.ker fun i => (m i).map (φ i) := by
  ext i x y; simp [Frame.ker, apply_ite (φ i)]

omit [G.Has 𝔣] in
theorem _root_.GaussianVarieties.Contract.Entries.map {H} {m : 𝔣.Mat B'} (h : Entries H m) (φ : ∀ i, B' i →ₐ[A] B i) :
    Entries (fun i => (H i).map (φ i).toLinearMap) fun i => (m i).map (φ i) := fun i p q => ⟨_, h i p q, rfl⟩

abbrev comap (φ : 𝓑'.Hom 𝓑) : G.Mod Λ 𝓑' where
  toValue := M.toValue
  act k := M.act fun i x y => φ.map i (k i x y)
  act_add a h k := by
    simp only [map_ker]; rw [← M.act_add (φ.adm a) (h.map _) (k.map _)]; congr 2; ext; simp
  act_mul a a' h k := by
    simp only [map_ker]; rw [← M.act_mul (φ.adm a) (φ.adm a') (h.map _) (k.map _)]; congr 2; ext; simp [mul_apply]
  act_scalar m := by rw [map_ker, ← M.act_scalar]; congr 2; ext; simp
  act_shift a h := by rw [map_ker]; exact M.act_shift (φ.adm a) (h.map _)

end Mod
end Local
end GaussianVarieties.Contract
