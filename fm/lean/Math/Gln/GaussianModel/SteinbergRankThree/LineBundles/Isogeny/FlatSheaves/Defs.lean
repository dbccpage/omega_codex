import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.FlatSheaves.ModuleLength.Defs
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.ThetaFunctions.Defs
noncomputable section
namespace SteinbergRankThree.Isogeny.Layers
open Function
open scoped UpperHalfPlane
variable {S M ι : Type} [Ring S] [Algebra ℂ S] [AddCommGroup M] [Module S M] [Module ℂ M] [IsScalarTower ℂ S M] [Fintype ι]

variable (S M) in
abbrev Line := ℤ → ℂ → Submodule S (ℂ → M)

structure IsFlat (τ : ℍ) (Γ : Line S M) : Prop where
  automorphic {d c φ} : φ ∈ Γ d c → Automorphic τ d c φ
  shift {d c φ} : φ ∈ Γ d c → ∀ a, (fun y => φ (y + a)) ∈ Γ d (c + d * a)
  mul {d c d' c' φ g} : g ∈ Sec τ d' c' → φ ∈ Γ d c → (fun y => g y • φ y) ∈ Γ (d + d') (c + c')
  eval {d : ℕ} {y : Fin d → ℂ} (c) (w : Fin d → M) : Apart τ y → ∃! φ, φ ∈ Γ d c ∧ ∀ i, φ (y i) = w i

def plane (A B : Submodule S (ℂ → M)) : Submodule S (ℂ → ℂ → M) where
  carrier := {Φ | (∀ z, (Φ · z) ∈ A) ∧ ∀ y, Φ y ∈ B}
  zero_mem' := ⟨fun _ => A.zero_mem, fun _ => B.zero_mem⟩
  add_mem' a b := ⟨fun z => A.add_mem (a.1 z) (b.1 z), fun y => B.add_mem (a.2 y) (b.2 y)⟩
  smul_mem' r _ a := ⟨fun z => A.smul_mem r (a.1 z), fun y => B.smul_mem r (a.2 y)⟩

def Compatible (f : Bool) (s : ι → ℤ) (f' : Bool) (t : ι → ℤ) : Prop :=
  if f = f' then LinearIndependent ℤ ![s, t] else s ≠ 0 ∧ t ≠ 0 ∧ s ⬝ᵥ t = 0

variable (S M ι) in
structure Sheaf (τ : Bool → ℍ) where
  Γ : Bool → (ι → ℤ) → Line S M
  flat (f) {s} : s ≠ 0 → IsFlat (τ f) (Γ f s)
  scale {f s d c φ} {n : ℤ} : s ≠ 0 → n ≠ 0 → φ ∈ Γ f s d c → (fun y => φ (n * y)) ∈ Γ f (n • s) (n ^ 2 * d) (n * c)
  exists_plane {f s f' t} : Compatible f s f' t → ∀ c c' w, ∃ Φ ∈ plane (Γ f s 1 c) (Γ f' t 1 c'), Φ 0 0 = w
  diagonal {f s t c c' Φ} : Compatible f s f t → Φ ∈ plane (Γ f s 1 c) (Γ f t 1 c') → (fun y => Φ y y) ∈ Γ f (s + t) 2 (c + c')

variable {τ : Bool → ℍ}

structure Bell (τ : Bool → ℍ) where
  (a b c : Bool → ℕ)
  e : Bool → ℕ
  side : ℕ
  grid : Bool → Fin side → ℂ
  apart (f) : Apart (τ f) (grid f)
  det (f) : a f * c f = a f * e f + 4 * b f ^ 2
  pos (f) : 0 < a f ∧ 0 < b f ∧ 0 < e f
  lt_side (f) : a f + 4 * b f < side ∧ c f + b f < side

variable [HasDim S] [DecidableEq ι] (F : Sheaf S M ι τ)

namespace Bell
variable (T : Bell τ) (e : Bool ↪ ι)

def degree (f i : Bool) : ℕ := if i = f then T.a f else T.c f

def axis (f i : Bool) : Submodule S ((Bool × Bool → Fin T.side) → M) :=
  ⨅ p, ((F.Γ f (Pi.single (e i) 1) (T.degree f i) (2 * T.b f * T.grid f (p (f, !i)))).map (.funLeft S M (T.grid f))).comap
    (.funLeft S M (update p (f, i)))

def value : ℝ :=
  realDim (T.axis F e true false ⊔ T.axis F e false true ⊔ T.axis F e true true ⊓ T.axis F e false false) -
    realDim (T.axis F e true true ⊓ T.axis F e false false)

def bound : ℝ :=
  let n : ℝ := T.side
  n ^ 3 * (T.c true + T.c false) - n ^ 2 * (T.c true * T.c false + T.a true * T.a false) + ∏ f, T.a f * (n - T.e f)

end Bell

namespace Sheaf

def Violates : Prop := ∃ (e : Bool ↪ ι) (T : Bell τ), T.value F e < T.bound * size S M

def HasHeight : Prop := ∀ r < size S M, ∃ (i : ι) (m d : ℕ) (a c : ℂ),
  m * d * r < realDim (plane (F.Γ true (Pi.single i 1) m a) (F.Γ false (Pi.single i 1) d c))

def IsValue (u : ℝ) (w : M) : Prop :=
  ∃ (s t : ι → ℤ) (m d : ℕ) (a c : ℂ), m * d < u * (s ⬝ᵥ t : ℤ) ^ 2 ∧ ∃ Φ ∈ plane (F.Γ true s m a) (F.Γ false t d c), Φ 0 0 = w

def values (u : ℝ) : Submodule S M := .span S {w | F.IsValue u w}

structure IsWindow (h u : ℝ) : Prop where
  finMod : FinMod S M
  strict : Strict S M
  size_pos : 0 < size S M
  values_bot : F.values h = ⊥
  values_top : F.values u = ⊤

structure IsSharp (b : ℕ) : Prop where
  finMod : FinMod S M
  size_pos : 0 < size S M
  eq_zero {s t : ι → ℤ} {m d : ℤ} {a c Φ} {α : Type} [Fintype α] {y : α → ℂ} : s ⬝ᵥ t ≠ 0 → Φ ∈ plane (F.Γ true s m a) (F.Γ false t d c) →
    Apart (τ true) y → (∀ j, Φ (y j) = 0) → (m - Fintype.card α) * d < (b * s ⬝ᵥ t) ^ 2 → Φ = 0
  le_dim (i : ι) (m : ℕ) {d : ℕ} (a c : ℂ) : d ^ 2 ≤ b ^ 3 →
    (m * d - (b + 2) ^ 2) * size S M ≤ realDim (plane (F.Γ true (Pi.single i 1) m a) (F.Γ false (Pi.single i 1) d c))

end Sheaf
