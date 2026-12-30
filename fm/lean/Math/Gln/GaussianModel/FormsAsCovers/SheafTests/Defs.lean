import Mathlib.Geometry.Convex.Cone.Pointed
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Order.Filter.CountableInter
import Mathlib.Basic.Real.Basic

namespace FormsAsCovers.Tests
open Filter
variable {P : Type}

structure Objects (P : Type) where
  Ob : Type 1
  Ext : Ob → Ob → Ob → Prop
  mass : Ob → ℝ
  Kills : (P → ℝ) → Ob → Prop
  twist : (P → ℝ) → Ob → Ob
  cone : (P → ℝ) → Ob → Ob
  Nef : PointedCone ℝ (P → ℝ)
  H : P → ℝ
  C : ℕ

namespace Objects
variable (T : Objects P)

def Div : Submodule ℝ (P → ℝ) := .span ℝ T.Nef

def Eff (D : P → ℝ) : Prop := D ∈ T.Div ∧ 0 ≤ D

def Dom (R : ℝ) (u : P → ℝ) : Prop := R • T.H + u ∈ T.Nef ∧ R • T.H - u ∈ T.Nef

def LiesOn (D : P → ℝ) (M : T.Ob) : Prop := ∃ n : ℕ, T.Kills ((n : ℝ) • D) M

def cost (R : ℝ) : ℝ := (2 * R) ^ T.C

inductive Built (Q : T.Ob → Prop) : ℝ → T.Ob → Prop
  | zero {c M} : T.mass M = 0 → 0 ≤ c → Built Q c M
  | of {c M} : Q M → T.mass M ≤ c → Built Q c M
  | ext {a b c A B C} : T.Ext A B C → Built Q a A → Built Q c C → a + c ≤ b → Built Q b B

def Additive (Q : T.Ob → Prop) (t : T.Ob → ℝ) : Prop := ∀ ⦃A B C⦄, T.Ext A B C → Q A → Q B → Q C → t B = t A + t C

structure IsTest (Q : T.Ob → Prop) (c : ℝ) (t : T.Ob → ℝ) : Prop where
  additive : T.Additive Q t
  nonneg : 0 ≤ c
  le {M} : Q M → |t M| ≤ c * T.mass M

end Objects

open Objects in
structure Sheaves (P : Type) extends T : Objects P where
  one_le : 1 ≤ C
  nef : H ∈ Nef
  absorbs {u} : u ∈ Nef → ∃ R : ℝ, R • H - u ∈ Nef
  rotate {A B C} : Ext A B C → ∃ A', Ext B C A' ∧ mass A' = mass A ∧ ∀ D, Kills D A' ↔ Kills D A
  mass_nonneg (M) : 0 ≤ mass M
  mass_ext {A B C} : Ext A B C → mass B ≤ mass A + mass C
  ext_zero {A B Z} : mass Z = 0 → (Ext A B Z ↔ A = B)
  kills_zero {M} : Kills 0 M ↔ mass M = 0
  kills_mono {D D' M} : Kills D M → (∀ p, 0 < D p → D p ≤ D' p) → Kills D' M
  kills_ext {D D' A B C} : Ext A B C → 0 ≤ D → 0 ≤ D' → Kills D A → Kills D' C → Kills (D + D') B
  kills_inf {D D' M} : T.Eff D → T.Eff D' → D ⊓ D' ∈ T.Div → Kills D M → Kills D' M → Kills ((2 : ℝ) • (D ⊓ D')) M
  twist_zero (M) : twist 0 M = M
  twist_add {u v} : u ∈ T.Div → v ∈ T.Div → ∀ M, twist (u + v) M = twist u (twist v M)
  ext_twist {A B C} (u) : Ext A B C → Ext (twist u A) (twist u B) (twist u C)
  kills_twist {D M} (u) : Kills D M → Kills D (twist u M)
  koszul {u} : u ∈ Nef → ∀ M, ∃ N : ℕ → Ob, N 0 = M ∧ mass (N C) = 0 ∧ ∀ k, Ext (twist (-u) (N k)) (N k) (N (k + 1))
  mass_twist {R u v M} : 1 ≤ R → R • H + u ∈ Nef → R • H - v ∈ Nef → twist u M = twist v M → mass (twist u M) ≤ T.cost R * mass M
  ext_cone {D} : T.Eff D → ∀ M, Ext (twist (-D) M) M (cone D M)
  kills_cone {D} : T.Eff D → ∀ M, Kills ((2 : ℝ) • D) (cone D M)
  cone_add {D D'} : T.Eff D → T.Eff D' → ∀ M, Ext (twist (-D') (cone D M)) (cone (D + D') M) (cone D' M)
  cone_twist {D u} : T.Eff D → u ∈ T.Div → ∀ M, cone D (twist u M) = twist u (cone D M)
  cone_comm {D D'} : T.Eff D → T.Eff D' → ∀ M, cone D (cone D' M) = cone D' (cone D M)
  cone_ext {D A B C} : T.Eff D → Ext A B C → Ext (cone D A) (cone D B) (cone D C)
  cut {R M} {k : ℕ} {D : ℕ → P → ℝ} : 1 ≤ R → D 0 = 0 → Monotone D → (∀ i ≤ k, T.Dom R (D i)) → Kills (D k) M →
    T.Built (fun N => ∃ i < k, Kills (D (i + 1) - D i) N) (T.cost R * mass M) M
  layers {A M} : -A ∈ Nef → -A ⊔ 0 ∈ Nef → T.LiesOn A M → T.Built (Kills A) (T.cost 1 * mass M) M
  glue {D D' t t'} : T.Eff D → T.Eff D' → T.Additive (T.LiesOn D) t → T.Additive (T.LiesOn D') t' →
    (∀ M, T.LiesOn D M → T.LiesOn D' M → t M = t' M) →
    ∃ s, T.Additive (T.LiesOn (D + D')) s ∧ (∀ M, T.LiesOn D M → s M = t M) ∧ ∀ M, T.LiesOn D' M → s M = t' M

structure Space (P : Type) where
  Convex : PointedCone ℝ (P → ℝ)
  sup_mem {u v} : u ∈ Convex → v ∈ Convex → u ⊔ v ∈ Convex

namespace Space
variable (Y : Space P)

def Div : Submodule ℝ (P → ℝ) := .span ℝ Y.Convex

def Dominates (H u : P → ℝ) : Prop := H + u ∈ Y.Convex ∧ H - u ∈ Y.Convex

def ConvexOn (S : Set P) (u : P → ℝ) : Prop := ∃ v ∈ Y.Convex, S.EqOn u v

def FlatOn (S : Set P) (u : P → ℝ) : Prop := Y.ConvexOn S u ∧ Y.ConvexOn S (-u)

def rich : Filter (Sheaves P) := .countableGenerate ((fun u => {T | u ∈ T.Nef}) '' Y.Convex)

instance : CountableInterFilter Y.rich := inferInstanceAs (CountableInterFilter (.countableGenerate _))

theorem eventually_nef {Y : Space P} {u} (h : u ∈ Y.Convex) : ∀ᶠ T in Y.rich, u ∈ T.Nef := CountableGenerateSets.basic ⟨u, h, rfl⟩

end Space
end FormsAsCovers.Tests
