import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Basic
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.LimitSheaf.Dimension.Defs
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.ThetaFunctions.CurvePower
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.ThetaFunctions.DirectImage
noncomputable section
namespace SteinbergRankThree.Isogeny.Limit
open Function Finset
open scoped UpperHalfPlane BigOperators
variable {R V : Type} [Ring R] [AddCommGroup V] [Module R V] [Module ℂ V] {τ : Bool → ℍ} {ι : Type} [Fintype ι]

def along (f : Bool) (s : ι → ℤ) (y : ℂ) : Bool → ι → ℂ := Pi.single f fun i => s i * y

def Compatible (f : Bool) (s : ι → ℤ) (f' : Bool) (t : ι → ℤ) : Prop := if f = f' then ∃ i j, s i * t j ≠ s j * t i else s ≠ 0 ∧ t ≠ 0 ∧ s ⬝ᵥ t = 0

structure Test (τ : Bool → ℍ) where
  (a b c : Bool → ℕ)
  e : Bool → ℕ
  side : ℕ
  grid : Bool → Fin side → ℂ
  apart (f) : Apart (τ f) (grid f)
  det (f) : a f * c f = a f * e f + 4 * b f ^ 2
  pos (f) : 0 < a f ∧ 0 < b f ∧ 0 < e f
  lt_side (f) : a f + 4 * b f < side ∧ c f + b f < side

namespace Test
variable (T : Test τ)

def degree (f i : Bool) : ℕ := if i = f then T.a f else T.c f

def bound : ℝ :=
  let n : ℝ := T.side
  n ^ 3 * (T.c true + T.c false) - n ^ 2 * (T.c true * T.c false + T.a true * T.a false) + ∏ f, T.a f * (n - T.e f)

end Test

variable (τ) in
def Same (x x' : Bool → ι → ℂ) : Prop := ∀ f i, x' f i - x f i ∈ periods (τ f)

variable (R V τ ι) in
structure Presheaf where
  fibre : (Bool → ι → ℂ) → Submodule R V
  Γ : (f : Bool) → (x : Bool → ι → ℂ) → (s : ι → ℤ) → (d : ℤ) → (c : ℂ) → Submodule R (ℂ → V)
  fibre_eq {x x'} : Same τ x x' → fibre x' = fibre x
  periodic {x x'} (f s d c) : Same τ x x' → Γ f x' s d c = Γ f x s d c
  mem_fibre {f x s d c φ} (y) : φ ∈ Γ f x s d c → φ y ∈ fibre (x + along f s y)
  automorphic {f x s d c φ} : φ ∈ Γ f x s d c → Automorphic (τ f) d c φ
  shift {f x s d c φ} (a : ℂ) : φ ∈ Γ f x s d c → (fun y => φ (y + a)) ∈ Γ f (x + along f s a) s d (c + d * a)
  scale {f x s d c φ} {n : ℤ} : n ≠ 0 → φ ∈ Γ f x s d c → (fun y => φ (n * y)) ∈ Γ f x (n • s) (n ^ 2 * d) (n * c)
  mul {f x s d c d' c' φ g} : g ∈ Sec (τ f) d' c' → φ ∈ Γ f x s d c → (fun y => g y • φ y) ∈ Γ f x s (d + d') (c + c')

def Over (P : Submodule ℚ ℂ) (x : Bool → ι → ℂ) : Prop := ∀ f i, x f i ∈ P

variable (τ ι) in
structure Plane (f f' : Bool) where
  x : Bool → ι → ℂ
  (c c' : ℂ)
  (Y Z lines : Finset ℂ)
  apart_Y : Apart (τ f) ((↑) : Y → ℂ)
  apart_Z : Apart (τ f') ((↑) : Z → ℂ)
  Y_subset : Y ⊆ lines
  Z_subset : Z ⊆ lines

structure Plane.Fits {f f'} (p : Plane τ ι f f') (P : Submodule ℚ ℂ) (n : ℕ) : Prop where
  x : Over P p.x
  c : p.c ∈ P
  c' : p.c' ∈ P
  lines : ↑p.lines ⊆ (P : Set ℂ)
  card : #p.lines ≤ n

structure Probe where
  (a b c : Bool → ℤ)
  Pt : Type
  [fintype : Fintype Pt]
  grid : Bool → Pt → ℂ
attribute [instance] Probe.fintype

@[reducible] def Test.probe (T : Test τ) (ν : ℕ) : Probe where
  a f := ν ^ 2 * T.a f
  b f := ν ^ 2 * T.b f
  c f := ν ^ 2 * T.c f
  Pt := Fin T.side × Fin ν × Fin ν
  grid f p := (T.grid f p.1 + smallPeriod (τ f) p.2) / ν

namespace Presheaf
variable (W : Presheaf R V τ ι) {f f' : Bool}

structure OnPlane (s t : ι → ℤ) (p : Plane τ ι f f') (Φ : ℂ → ℂ → V) : Prop where
  left (z) : Automorphic (τ f) #p.Y p.c (Φ · z)
  right (y) : Automorphic (τ f') #p.Z p.c' (Φ y)
  row : ∀ z ∈ p.lines, (Φ · z) ∈ W.Γ f (p.x + along f' t z) s #p.Y p.c
  column : ∀ y ∈ p.lines, Φ y ∈ W.Γ f' (p.x + along f s y) t #p.Z p.c'
  diagonal : f = f' → ∀ a ∈ p.lines, (fun y => Φ (y + a) y) ∈ W.Γ f (p.x + along f s a) (s + t) (#p.Y + #p.Z) (p.c + #p.Y * a + p.c')

def axis [DecidableEq ι] (e : Bool ↪ ι) (T : Probe) (x : Bool → ι → ℂ) (f i : Bool) : Submodule R ((Bool × Bool → T.Pt) → V) :=
  ⨅ p : Bool × Bool → T.Pt, ((W.Γ f (x + ∑ q ∈ {(f, i)}ᶜ, along q.1 (Pi.single (e q.2) 1) (T.grid q.1 (p q))) (Pi.single (e i) 1)
    (if i = f then T.a f else T.c f) (2 * T.b f * T.grid f (p (f, !i)))).map (LinearMap.funLeft R V (T.grid f))).comap
      (LinearMap.funLeft R V (update p (f, i)))

variable [HasDim R]

def value [DecidableEq ι] (e : Bool ↪ ι) (T : Probe) (x : Bool → ι → ℂ) : ℝ :=
  excess (W.axis e T x true false ⊔ W.axis e T x false true) (W.axis e T x true true ⊓ W.axis e T x false false)

def count (s t : ι → ℤ) (p : Plane τ ι f f') : ℝ := realDim (Submodule.span R ((fun Φ (q : p.Y × p.Z) => Φ q.1 q.2) '' {Φ | W.OnPlane s t p Φ}))

structure HasRank (P : Submodule ℚ ℂ) (r : ℝ) : Prop where
  eq {x} : Over P x → dim (W.fibre x) = .ofReal r
  bot {x} : ¬Over P x → W.fibre x = ⊥

def NearlyFlat (P : Submodule ℚ ℂ) (r : ℝ) (f : Bool) (s : ι → ℤ) (ε : ℝ) : Prop :=
  ∀ {x} (d : ℤ) (c) {α : Type} [Fintype α] {y : α → ℂ}, Over P x → (∀ j, y j ∈ P) → Apart (τ f) y →
    dim (W.Γ f x s d c ⊓ LinearMap.ker (LinearMap.funLeft R V y)) ≤ .ofReal (r * max (d - Fintype.card α : ℝ) 0 + ε) ∧
      r * min (d : ℝ) (Fintype.card α) - ε ≤ realDim ((W.Γ f x s d c).map (LinearMap.funLeft R V y))

end Presheaf

variable (ι) in
structure Pair where
  (f f' : Bool)
  (s t : ι → ℤ)

variable [HasDim R] [DecidableEq ι]

variable (R τ) in
def HasNearlyFlatSheaves [Algebra ℂ R] (Free : ∀ (V : Type) [AddCommGroup V] [Module R V], Prop) (e : Bool ↪ ι) : Prop :=
  ∃ (𝒯 : Finset (Test τ)) (C : ℝ), ∃ δ > 0, ∀ (𝒮 : Finset (ι → ℤ)) (𝒬 : Finset (Pair ι)) (n : ℕ), 0 ∉ 𝒮 → (∀ q ∈ 𝒬, Compatible q.f q.s q.f' q.t) →
    ∀ ε > 0, ∃ ν > n, ν.Prime ∧ ∀ P : Submodule ℚ ℂ, (P : Set ℂ).Countable → (∀ f p, period (τ f) p ∈ P) → (∀ T ∈ 𝒯, ∀ f j, T.grid f j ∈ P) →
      ∀ (A : Type) [Fintype A] [Nonempty A] (p : A → ∀ q : 𝒬, Plane τ ι q.1.f q.1.f') (h : A → Plane τ ι true false) (x : A → Bool → ι → ℂ),
        (∀ a q, (p a q).Fits P (n * ν ^ 2)) → (∀ a, (h a).Fits P (n * ν ^ 2)) → (∀ a, Over P (x a)) →
          ∃ (V : Type) (_ : AddCommGroup V) (_ : Module R V) (_ : Module ℂ V) (_ : IsScalarTower ℂ R V) (W : Presheaf R V τ ι), ∃ r > 0, ∃ T ∈ 𝒯,
            Free V ∧ W.HasRank P r ∧ (∀ f, ∀ s ∈ 𝒮, W.NearlyFlat P r f s (r * ν ^ 2 * ε)) ∧
            (∀ q, 𝔼 a, (r * #(p a q).Y * #(p a q).Z - W.count q.1.s q.1.t (p a q)) ≤ r * ν ^ 4 * ε) ∧
            𝔼 a, (r * #(h a).Y * #(h a).Z - W.count (Pi.single (e true) 1) (Pi.single (e true) 1) (h a)) ≤ r * ν ^ 4 * C ∧
            𝔼 a, W.value e (T.probe ν) (x a) ≤ r * ν ^ 8 * (T.bound - δ)
