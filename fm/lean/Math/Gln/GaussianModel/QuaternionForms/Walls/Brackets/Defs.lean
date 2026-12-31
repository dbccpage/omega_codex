import Gln.GaussianModel.QuaternionForms.Walls.Smooth.Defs

namespace QuaternionForms.Walls
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] (H : Set (X → ℝ≥0∞))

def concaveSet (c : Multiset (X → ℝ)) : Set X := {x | ∀ f ∈ c, ConcaveAt H f x}

inductive Tented (B : Set X) : (X → ℝ) → Prop
  | conc {f} : PolyhedralLimitOn H f B → Tented B f
  | coord {t} (r R : ℝ≥0) : t ∈ H → Continuous t → Tented B fun x => r * (min (t x) R).toReal
  | add {f g} : Tented B f → Tented B g → Tented B (f + g)
  | inf {f g} : Tented B f → Tented B g → Tented B (f ⊓ g)

structure IsWalls (d : ℕ) (μ : Multiset (X → ℝ) → Measure X) : Prop where
  card {c} : c.card ≠ d → μ c = 0
  outside (c) : μ c (concaveSet H c)ᶜ = 0
  innerRegular (c) : (μ c).InnerRegular
  finite {c K} : IsCompact K → K ⊆ concaveSet H c → μ c K < ⊤
  congr {f g c S} : MeasurableSet S → (∀ x ∈ S, f =ᶠ[boxes H x] g) → μ (f ::ₘ c) S = μ (g ::ₘ c) S
  add {f g c S} : MeasurableSet S → (∀ x ∈ S, ConcaveAt H f x ∧ ConcaveAt H g x) → μ ((f + g) ::ₘ c) S = μ (f ::ₘ c) S + μ (g ::ₘ c) S
  smul {f c} {r : ℝ≥0} : 0 < r → μ ((r : ℝ) • f ::ₘ c) = r • μ (f ::ₘ c)
  wall (f c) : μ ((fun x => min (f x) 0) ::ₘ c) {x | ConcaveAt H f x ∧ 0 < f x} = 0
  tendsto {κ : Type} [Fintype κ] {f : ℕ → κ → X → ℝ} {g : κ → X → ℝ} {K c} {φ : X → ℝ} : (∀ n i, PolyhedralLimitOn H (f n i) K) →
    (∀ i, TendstoUniformlyOn (f · i) (g i) atTop K) → Continuous φ → HasCompactSupport φ → (∀ x ∈ tsupport φ, K ∈ boxes H x ∧ x ∈ concaveSet H c) →
      Tendsto (fun n => ∫ x, φ x ∂μ (Finset.univ.val.map (f n) + c)) atTop (𝓝 (∫ x, φ x ∂μ (Finset.univ.val.map g + c)))
  reciprocity {x B} : B ∈ boxes H x → ∃ B' ∈ boxes H x, ∀ K ⊆ B', IsCompact K → ∀ f f' g c, Tented H B f → Tented H B f' → (∀ k ∈ g ::ₘ c, PolyhedralLimitOn H k B) →
    (∀ y ∉ K, f =ᶠ[boxes H y] f') → ∫ y in K, (f y - f' y) ∂μ (g ::ₘ c) = (∫ y in K, g y ∂μ (f ::ₘ c)) - ∫ y in K, g y ∂μ (f' ::ₘ c)

structure IsBrackets (d : ℕ) (μ : Multiset (X → ℝ) → Measure X) (I : (X → ℝ) → Multiset (Form X) → ℝ) : Prop extends IsCurrent H I where
  card {φ c} : c.card ≠ d → I φ c = 0
  eq {φ} {c : Multiset (X → ℝ)} : IsTest φ → (∀ f ∈ c, ∀ x ∈ tsupport φ, SmoothAt H f x ∧ ConcaveAt H f x) →
    I φ (c.map fun f => .hess (-f)) = ∫ x, φ x ∂μ c

end QuaternionForms.Walls
