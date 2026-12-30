import Gln.GaussianModel.SteinbergForms.Lifting.Koszul.CentralCoordinates
import Mathlib.Analysis.Asymptotics.Lemmas

universe u v u₁ v₁

noncomputable section

namespace SteinbergForms.Lifting
open CategoryTheory Limits RamanujanBound Finset Degrees Asymptotics

def Tiny (e f : ℕ → ℝ) : Prop := f =o[.atTop] e

variable {e f g : ℕ → ℝ}

namespace Tiny

theorem zero : Tiny e fun _ => 0 := isLittleO_zero ..

theorem add (h : Tiny e f) (k : Tiny e g) : Tiny e fun i => f i + g i := IsLittleO.add h k

theorem sub (h : Tiny e f) (k : Tiny e g) : Tiny e fun i => f i - g i := IsLittleO.sub h k

theorem mul (h : Tiny e f) (c : ℝ) : Tiny e fun i => c * f i := IsLittleO.const_mul_left h c

protected theorem abs (h : Tiny e f) : Tiny e fun i => |f i| := IsLittleO.abs_left h

theorem sum {ι : Type*} {S : Finset ι} {f : ι → ℕ → ℝ} (h : ∀ j ∈ S, Tiny e (f j)) : Tiny e fun i => ∑ j ∈ S, f j i := by
  simpa only [Finset.sum_fn] using sum_induction f (Tiny e) (fun _ _ => add) zero h

theorem congr (h : Tiny e g) (k : ∀ i, f i = g i) : Tiny e f := funext k ▸ h

theorem of_abs_le (h : Tiny e g) (l : ∀ i, |f i| ≤ g i) : Tiny e f := (IsBigO.of_norm_le l).trans_isLittleO h

theorem of_le (h : Tiny e g) (p : ∀ i, 0 ≤ f i) (l : ∀ i, f i ≤ g i) : Tiny e f := h.of_abs_le fun i => (abs_of_nonneg (p i)).trans_le (l i)

theorem of_lt {d : ℕ → ℕ → ℝ} (p : ∀ i W, 0 ≤ d i W) (m : ∀ i, Monotone (d i)) (h : ∀ i : ℕ, i * d i i < e i) :
    (∀ W, Tiny e (d · W)) ∧ ¬Tiny e e := by
  refine ⟨fun W => .of_bound fun c z => ?_, isLittleO_irrefl (.of_forall fun i => ((mul_nonneg i.cast_nonneg (p i i)).trans_lt (h i)).ne')⟩
  filter_upwards [Filter.eventually_ge_atTop W, Filter.eventually_ge_atTop ⌈c⁻¹⌉₊] with i a b
  rw [Real.norm_of_nonneg (p i W), ← inv_mul_le_iff₀ z]
  exact (mul_le_mul (Nat.ceil_le.1 b) (m i a) (p i W) i.cast_nonneg).trans ((h i).le.trans (le_abs_self _))

end Tiny

namespace Nets
variable {κ : Type} [Fintype κ] [DecidableEq κ] {n : ℕ} {A : ℕ → Nets κ n} {C : ℕ → Type u} [∀ i, Category.{v} (C i)] [∀ i, Abelian (C i)]
  [∀ i, SemiLength (C i)] {D : ℕ → Type u₁} [∀ i, Category.{v₁} (D i)] [∀ i, Abelian (D i)] [∀ i, SemiLength (D i)] {M N P : ∀ i, (A i).Mod (C i)}
  {u : ∀ i, M i ⟶ N i} {v : ∀ i, N i ⟶ P i}

def Regular (e : ℕ → ℝ) (N : ∀ i, (A i).Mod (C i)) : Prop := ∀ (a : κ → ℕ) (k : κ), Tiny e fun i => (N i).homology (fun j => a + Pi.single k j) ((A i).x k)

def Null (e : ℕ → ℝ) (N : ∀ i, (A i).Mod (C i)) : Prop := ∀ a, Tiny e fun i => len ((N i).obj a)

structure NearShort (e : ℕ → ℝ) (u : ∀ i, M i ⟶ N i) (v : ∀ i, N i ⟶ P i) : Prop where
  zero (i) : u i ≫ v i = 0
  small (a) : Tiny e fun i => shortError ((u i).app a) ((v i).app a)

theorem regular_iff : Regular e N ↔ ∀ W, Tiny e fun i => (A i).defect W (N i) :=
  ⟨fun h _ => .sum fun a _ => .sum fun k _ => h a k, fun h a k => (exists_window a).elim fun W m =>
    (h W).of_le (fun i => (N i).homology_nonneg ((A i).isChain a k)) fun i => (A i).homology_le_defect _ m k⟩

theorem Regular.defect (h : Regular e N) (W) : Tiny e fun i => (A i).defect W (N i) := regular_iff.1 h W

theorem Null.size (h : Null e N) (W) : Tiny e fun i => (A i).size W (N i) := .sum fun a _ => h a

theorem regular_of_lt (h : ∀ i : ℕ, i * (A i).defect i (N i) < e i) : Regular e N ∧ ¬Tiny e e :=
  (Tiny.of_lt (fun i W => (A i).defect_nonneg W (N i)) (fun i => (A i).defect_mono _) h).imp_left regular_iff.2

omit [Fintype κ]

theorem nearShort (h : ∀ i, Mod.IsShort (u i) (v i)) : NearShort e u v := ⟨fun i => (h i).zero, fun a => Tiny.zero.congr fun i => (h i).shortError a⟩

theorem Null.regular (h : Null e N) : Regular e N := fun a k =>
  .of_le (.sum fun _ _ => h _) (fun i => (N i).homology_nonneg ((A i).isChain a k)) fun i => (N i).homology_le_sum (fun j => a + Pi.single k j) _

theorem Regular.map (h : Regular e N) (F : ∀ i, C i ⥤ D i) [∀ i, (F i).Additive] [∀ i, (F i).PreservesMonomorphisms] [∀ i, (F i).PreservesEpimorphisms]
    (c) [∀ i, Scales (F i) c] : Regular e fun i => (N i).map (F i) := fun a k => ((h a k).mul c).congr fun i => (N i).homology_map (F i) ..

namespace NearShort
variable (h : NearShort e u v)
include h

theorem left (p : Regular e N) (q : Regular e P) : Regular e M := fun a k => .of_le (((p a k).add (q a k)).add (.sum fun _ _ => h.small _))
  (fun i => Mod.homology_nonneg _ ((A i).isChain a k)) fun i => (Mod.homology_short ((A i).isChain a k) (h.zero i)).1

theorem middle (p : Regular e M) (q : Regular e P) : Regular e N := fun a k => .of_le (((p a k).add (q a k)).add (.sum fun _ _ => h.small _))
  (fun i => Mod.homology_nonneg _ ((A i).isChain a k)) fun i => (Mod.homology_short ((A i).isChain a k) (h.zero i)).2.1

theorem right (p : Regular e M) (q : Regular e N) : Regular e P := fun a k => .of_le (((p a k).add (q a k)).add (.sum fun _ _ => h.small _))
  (fun i => Mod.homology_nonneg _ ((A i).isChain a k)) fun i => (Mod.homology_short ((A i).isChain a k) (h.zero i)).2.2

end SteinbergForms.Lifting.Nets.NearShort
