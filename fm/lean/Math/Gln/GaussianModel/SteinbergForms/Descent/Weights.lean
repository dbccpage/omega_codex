import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.StabilityConditions.SumsAndDistance

noncomputable section

namespace SteinbergForms.Descent
open SteinbergRankThree.Picard.Slices Filter Topology Real Finset

variable {I : Type} [DecidableEq I] {C : Type*} [Triangles C]

variable (I) in
abbrev Weight := Finset I → ℝ × ℝ

namespace Weight

variable (w w' : Weight I)

def val (S : Finset I) : ℂ := (w S).1 * Complex.exp ((w S).2 * Complex.I)

def single (S : Finset I) : Weight I := fun T => (if T = S then 1 else 0, 0)

def turn (r ψ : ℝ) : Weight I := fun S => (r * (w S).1, (w S).2 + ψ)

def face (k : I) (b : Bool) : Weight I := fun S => (if k ∈ S ↔ b then (w S).1 else 0, (w S).2)

def mul (J : Finset I) : Weight I := fun S => ((w (S ∩ J)).1 * (w' (S \ J)).1, (w (S ∩ J)).2 + (w' (S \ J)).2)

def stretch (ν : ℂ) : Weight I := fun S =>
  let z : ℂ := (cos (w S).2 + ν * sin (w S).2) * Complex.exp (-(w S).2 * Complex.I)
  ((w S).1 * ‖z‖, (w S).2 + z.arg)

def real : Weight I := fun S => ((w S).1 * |cos (w S).2|, π * round ((w S).2 / π))

def block (J : Finset I) (τ : I → ℂ) (ζ : ℂ) (a : I → ℝ) : Weight I := fun S =>
  let u (k : I) : ℂ := if k ∈ S then τ k else τ k - 1
  let z : ℂ := 1 + ζ * ∑ k ∈ J, a k / u k
  (if S ⊆ J then ‖z‖ * ∏ k ∈ J, ‖u k‖ else 0, z.arg + ∑ k ∈ J, ((u k).arg - if k ∈ S then 0 else π))

inductive IsStable : Weight I → Prop
  | single (S : Finset I) : IsStable (single S)
  | block {J : Finset I} {τ : I → ℂ} {ζ : ℂ} {a : I → ℝ} : (∀ k ∈ J, 0 ≤ (τ k).im ∧ τ k ≠ 0 ∧ τ k ≠ 1 ∧ 0 ≤ a k) → 0 < ζ.im → IsStable (block J τ ζ a)
  | turn {w : Weight I} {r : ℝ} (ψ : ℝ) : IsStable w → 0 ≤ r → IsStable (turn w r ψ)
  | scale {w : Weight I} (k : I) {r : Bool → ℝ} : IsStable w → 0 ≤ r → IsStable fun S => (r (k ∈ S) * (w S).1, (w S).2)
  | mul {w w' : Weight I} (J : Finset I) : IsStable w → IsStable w' → IsStable (mul w w' J)
  | stretch {w : Weight I} {ν : ℂ} : IsStable w → 0 < ν.im → IsStable (stretch w ν)
  | limit {w : Weight I} {v : ℕ → Weight I} : (∀ n, IsStable (v n)) →
    (∀ S, Tendsto (fun n => (v n S).1) atTop (𝓝 (w S).1) ∧ ((w S).1 ≠ 0 → Tendsto (fun n => (v n S).2) atTop (𝓝 (w S).2))) → IsStable w

end Weight

open Weight

variable (I C) in
structure Conditions [Fintype I] where
  σ : Weight I → Angles C
  gaps {w} (E θ) : IsStable w → ∀ ε > 0, ∃ A Q, Triangles.Tri A E Q ∧ (σ w).h θ A ≤ ε ∧ (σ w).h (θ - π) Q ≤ ε
  cuts_single (S) : (σ (single S)).HasCuts
  cuts_faces {w} (k) : IsStable w → (∀ S, w (insert k S) = w S) → (σ (w.face k false)).HasCuts → (σ (w.face k true)).HasCuts → (σ w).HasCuts
  real (S) (n : ℤ) (E) : ∀ t ∈ Set.Icc 0 π,
    (σ (single S)).χ (n * π + t) E = sin t * (σ (single S)).χ (n * π + π / 2) E
  Z_eq {w} (E) : IsStable w → (σ w).Z E = ∑ S, w.val S * (σ (single S)).Z E
  χ_turn {w r} (ψ θ E) : IsStable w → 0 ≤ r → (σ (w.turn r ψ)).χ θ E = r * (σ w).χ (θ - ψ) E
  χ_stretch {w ν} (θ : ℝ) (E) : IsStable w → 0 < ν.im →
    letI z : ℂ := (cos θ + ν * sin θ) * Complex.exp (-θ * Complex.I)
    ‖z‖ * (σ (w.stretch ν)).χ (θ + z.arg) E = ν.im * (σ w).χ θ E
  le_faces {w} (k) : IsStable w → σ w ≤ σ (w.face k false) + σ (w.face k true)
  eq_faces {w} (k) {r : ℝ} : IsStable w → 0 < r → (∀ S, k ∉ S → w (insert k S) = (r * (w S).1, (w S).2)) →
    σ w = σ (w.face k false) + σ (w.face k true)
  continuous {w} : IsStable w → ∀ ε > 0, ∃ δ > 0, ∀ w', IsStable w' →
    (∀ S, |(w' S).1 - (w S).1| ≤ δ ∧ ((w S).1 ≠ 0 → |(w' S).2 - (w S).2| ≤ δ)) →
      ∀ θ E, |(σ w').χ θ E - (σ w).χ θ E| ≤ ε * ∑ S, (σ (single S)).mass E

end SteinbergForms.Descent
