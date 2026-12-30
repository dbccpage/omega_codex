import Mathlib

noncomputable section
namespace QuaternionForms.Walls
open Set Filter Topology MeasureTheory
open scoped ENNReal ContDiff

variable {X X' κ : Type} [TopologicalSpace X] [TopologicalSpace X'] (H : Set (X → ℝ≥0∞)) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

def boxes (x : X) : Filter X := ⨅ h ∈ H, ⨅ _ : Continuous h, comap h (𝓝 (h x))

def IsRegion (U : Set X) : Prop := ∀ x ∈ U, U ∈ boxes H x

def linearOn (K : Set X) : Submodule ℝ (X → ℝ) :=
  .span ℝ (insert 1 ((fun h x => (h x).toReal) '' {h ∈ H | ContinuousOn h K ∧ ∀ x ∈ K, h x ≠ ⊤}))

def PolyhedralOn (f : X → ℝ) (K : Set X) : Prop :=
  ∃ (n : ℕ) (l : Fin (n + 1) → X → ℝ), (∀ a, l a ∈ linearOn H K) ∧ ∀ x ∈ K, f x = ⨅ a, l a x

def AffineOn (f : X → ℝ) (K : Set X) : Prop := ∀ ε > 0, ∃ l ∈ linearOn H K, ∀ x ∈ K, |f x - l x| ≤ ε

def PolyhedralLimitOn (f : X → ℝ) (K : Set X) : Prop := ∀ ε > 0, ∃ p, PolyhedralOn H p K ∧ ∀ x ∈ K, |f x - p x| ≤ ε

def AffineAt (f : X → ℝ) (x : X) : Prop := ∃ K ∈ boxes H x, AffineOn H f K
def ConcaveAt (f : X → ℝ) (x : X) : Prop := ∃ K ∈ boxes H x, PolyhedralLimitOn H f K

def SmoothAt (f : X → F) (x : X) : Prop := ∃ (n : ℕ) (h : Fin n → X → ℝ) (Φ : (Fin n → ℝ) → F),
  ContDiff ℝ ∞ Φ ∧ (∀ a, AffineAt H (h a) x) ∧ f =ᶠ[boxes H x] fun y => Φ (h · y)

def SmoothOn (f : X → F) (K : Set X) : Prop := ∀ x ∈ K, SmoothAt H f x

structure IsBump (φ : X → ℝ) (U : Set X) : Prop where
  smooth (x : X) : SmoothAt H φ x
  mem (x : X) : φ x ∈ Icc 0 1
  compact : ∃ K ⊆ U, IsCompact K ∧ IsRegion H Kᶜ ∧ tsupport φ ⊆ K

def pd [Fintype κ] [DecidableEq κ] (a : κ) (Φ : (κ → ℝ) → F) (y : κ → ℝ) : F := fderiv ℝ Φ y (Pi.single a 1)

inductive Form (X : Type)
  | hess (f : X → ℝ)
  | mul (f g : X → ℝ)

namespace Form

abbrev sq (f : X → ℝ) : Form X := mul f f

@[simp] def comap (π : X' → X) : Form X → Form X'
  | hess f => hess (f ∘ π)
  | mul f g => mul (f ∘ π) (g ∘ π)

@[simp] protected def SmoothAt : Form X → X → Prop
  | hess f, x => Walls.SmoothAt H f x
  | mul f g, x => Walls.SmoothAt H f x ∧ Walls.SmoothAt H g x

@[simp] def HessianAt : Form X → X → Prop
  | hess f, x => Walls.SmoothAt H f x
  | mul f g, x => AffineAt H f x ∧ AffineAt H g x

@[simp] def PosAt : Form X → X → Prop
  | hess f, x => ∃ (n : ℕ) (h : Fin n → X → ℝ) (Φ : (Fin n → ℝ) → ℝ), ContDiff ℝ ∞ Φ ∧ (∀ a, AffineAt H (h a) x) ∧
      ∀ᶠ y in boxes H x, f y = Φ (h · y) ∧ (Matrix.of fun a b => pd a (pd b Φ) (h · y)).PosSemidef
  | mul f g, x => f = g ∧ Walls.SmoothAt H f x

end Form

def IsCut (c : Multiset (Form X)) (U : Set X) : Prop := ∀ q ∈ c, ∀ x ∈ U, q.PosAt H x

def AreHessians (c : Multiset (Form X)) (U : Set X) : Prop := ∀ q ∈ c, ∀ x ∈ U, q.HessianAt H x

variable [MeasurableSpace X]

structure IsTest (φ : X → ℝ) : Prop where
  measurable : Measurable φ
  bounded : ∃ C, ∀ x, |φ x| ≤ C
  compact : HasCompactSupport φ

structure Tests (φ : X → ℝ) (c : Multiset (Form X)) : Prop extends IsTest φ where
  smooth : ∀ q ∈ c, ∀ x ∈ tsupport φ, q.SmoothAt H x

def IsMeasureOn (L : (X → ℝ) → F) (U : Set X) : Prop := ∀ K ⊆ U, IsCompact K →
  ∃ (μ : Measure X) (p : X → F), IsFiniteMeasure μ ∧ μ.Regular ∧ Integrable p μ ∧ ∀ φ, IsTest φ → tsupport φ ⊆ K → L φ = ∫ x, φ x • p x ∂μ

structure IsCurrent (I : (X → ℝ) → Multiset (Form X) → ℝ) : Prop where
  measure (c) : IsMeasureOn (I · c) {x | ∀ q ∈ c, q.SmoothAt H x}
  mul_comm {φ c f g} : Tests H φ (.mul f g ::ₘ c) → I φ (.mul f g ::ₘ c) = I φ (.mul g f ::ₘ c)
  hess_affine {φ c h} : Tests H φ c → (∀ x ∈ tsupport φ, AffineAt H h x) → I φ (.hess h ::ₘ c) = 0
  chain {κ : Type} [Fintype κ] [DecidableEq κ] {φ c} {f : X → ℝ} {h : κ → X → ℝ} {Φ : (κ → ℝ) → ℝ} : Tests H φ c →
    (∀ a, SmoothOn H (h a) (tsupport φ)) → ContDiff ℝ ∞ Φ → (∀ x ∈ tsupport φ, f =ᶠ[boxes H x] fun y => Φ (h · y)) →
      (∀ g, SmoothOn H g (tsupport φ) → I φ (.mul f g ::ₘ c) = ∑ a, I (fun x => φ x * pd a Φ (h · x)) (.mul (h a) g ::ₘ c)) ∧
      I φ (.hess f ::ₘ c) = ∑ a, I (fun x => φ x * pd a Φ (h · x)) (.hess (h a) ::ₘ c) +
        ∑ a, ∑ b, I (fun x => φ x * pd a (pd b Φ) (h · x)) (.mul (h a) (h b) ::ₘ c)

structure Carries (φ f : X → ℝ) : Prop extends IsTest φ where
  smooth : SmoothOn H f (tsupport φ)
  zero {x} : φ x ≠ 1 → f =ᶠ[boxes H x] 0

structure Rules (I : (X → ℝ) → Multiset (Form X) → ℝ) : Prop extends IsCurrent H I where
  nonneg {φ c} : IsTest φ → 0 ≤ φ → IsCut H c (tsupport φ) → 0 ≤ I φ c
  parts {φ c f g} : Carries H φ f → SmoothOn H g (tsupport φ) → AreHessians H c (tsupport φ) → I f (.hess g ::ₘ c) = I (φ * g) (.hess f ::ₘ c)
  parallel {φ c f} : Tests H φ (.sq f ::ₘ c) → I φ (.sq f ::ₘ .sq f ::ₘ c) = 0

class Boxed : Prop where
  out (x : X) : ∃ K ∈ boxes H x, IsCompact K

structure Pulls (π : X' → X) (H' : Set (X' → ℝ≥0∞)) (H : Set (X → ℝ≥0∞)) : Prop where
  continuous : Continuous π
  mem {h} : h ∈ H → h ∘ π ∈ H'

end QuaternionForms.Walls
