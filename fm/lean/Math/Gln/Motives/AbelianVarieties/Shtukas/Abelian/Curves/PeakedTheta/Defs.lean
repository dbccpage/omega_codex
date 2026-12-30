import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Curves.Defs

noncomputable section
namespace ShtukaTheory.Abelian.Peak
open Polynomial Theta Matrix Real Filter Topology

variable {ℓ : ℕ} [Fact ℓ.Prime] {g r : ℕ}

def IsPoint (C : Tower ℓ g r) {n : ℕ} (e : Qbar →+* ℂ) (χ : C.level n →+* ℂ) : Prop := ∀ c, χ (algebraMap Qbar _ c) = e c

def Cramer (C : Tower ℓ g r) (d : ℕ) : Prop :=
  ∀ (n : ℕ) (G : Germs (Tors ℓ (HomologyBasisIndex g) n)) (F : C.Frame d G) (e : Qbar →+* ℂ) (ht : C.t ∈ C.level n),
  ∃ (χ₀ : Fin G.D → C.level n →+* ℂ) (u : Fin G.D → Fin G.D → ℂ), (∀ z, IsPoint C e (χ₀ z) ∧ ‖χ₀ z ⟨_, ht⟩‖ ≤ 1) ∧
    ∀ (ψ : Fin G.D → (C.level n →+* ℂ) → ℂ) (b : ℝ), 0 ≤ b →
      (∀ z, ∃ (m : ℕ) (c : Fin m → ℂ) (f : Fin m → C.level n), (∀ i, C.PoleLE (f i) 1) ∧ ∀ χ, ψ z χ = ∑ i, c i * χ (f i)) →
      (∀ z, exp (-b) ≤ ‖ψ z (χ₀ z)‖) → (∀ z χ, IsPoint C e χ → ‖χ ⟨_, ht⟩‖ ≤ 1 → ‖ψ z χ‖ ≤ exp b) →
      ∀ᶠ j : ℕ in atTop, ∃ Θ : Matrix (Fin G.D) (Fin G.D) ℂ[X],
        (∀ z i, (Θ z i).natDegree ≤ 2 * j ∧ ∀ m, ‖(Θ z i).coeff m‖ ≤ exp ((b + 10) * j)) ∧
        (∃ m, exp (-((b + 10) * j * G.D)) ≤ ‖Θ.det.coeff m‖) ∧
        ∀ z χ, IsPoint C e χ →
          ∑ i, (Θ z i).eval (χ ⟨_, ht⟩) * χ ⟨_, F.mem i⟩ = (∑ i, u z i * χ ⟨_, F.mem i⟩) * ψ z χ ^ j

variable {X : Family ℓ g} (P : Patch X)

abbrev AnalyticStructureAt (x : Fin X.m → Qbar) (e : Qbar →+* ℂ) :=
  (P.tower x).Analytic (P.δ.map (P.ev x)) e (X.period (e ∘ x)) (X.betti x e)

variable {P} in
def Comparable {x e} (T : AnalyticStructureAt P x e) (b : ℝ) : Prop :=
  ∀ z, (∀ i, ‖T.θ i z‖ ≤ exp (3 * π * ‖z‖ ^ 2 + b)) ∧ ∃ i, exp (3 * π * ‖z‖ ^ 2 - b) ≤ ‖T.θ i z‖

def Metrics : Prop := ∃ C : ℕ, ∀ x (v : AlgebraicPrime) (e : Qbar →+* ℂ), P.In x → (∀ a, v.abs a = ‖e a‖) →
  ∃ T : AnalyticStructureAt P x e, Comparable T (C * (localHeight (P.coord x) v + 1))

variable {P} in
structure IsBranch {x e} (T : AnalyticStructureAt P x e) (b : ℝ) (γ : ℂ → EuclideanSpace ℂ (Fin g)) : Prop where
  analytic : ∀ t, ‖t‖ ≤ exp (-b) → AnalyticAt ℂ γ t
  eq : γ =ᶠ[𝓝 0] T.γ
  small : ∀ t, ‖t‖ ≤ exp (-b) → ‖γ t‖ ≤ b
  lower : ∀ t, ‖t‖ ≤ exp (-b) → exp (3 * π * ‖γ t‖ ^ 2 - b) ≤ ‖T.θ none (γ t)‖

def Branches : Prop := ∀ C : ℕ, ∃ C' : ℕ, ∀ x (v : AlgebraicPrime) (e : Qbar →+* ℂ) (T : AnalyticStructureAt P x e), P.In x → (∀ a, v.abs a = ‖e a‖) →
  Comparable T (C * (localHeight (P.coord x) v + 1)) → ∃ γ, IsBranch T (C' * (localHeight (P.coord x) v + 1)) γ

end ShtukaTheory.Abelian.Peak
