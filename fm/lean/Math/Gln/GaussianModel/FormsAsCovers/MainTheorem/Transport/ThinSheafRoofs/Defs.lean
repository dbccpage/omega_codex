import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.TransportedSheaves
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.NarrowDenominators.SiuInequality

noncomputable section
namespace FormsAsCovers.Summit.Transport
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Grand Grand.Limit

variable {P : Type} [Divisors P] {d : ℕ} (X : Model P d) {H : (convex P).Convex}

structure Polar (n e : ℕ) (w : ℝ) (h f Z : Deg H) where
  φ : X.E n
  fibre (p) : f.1 p = max 0 (X.val n p φ)
  vertices : Finset (X.E n)
  nonempty : vertices.Nonempty
  few : vertices.card ≤ e
  big : ∃ t > (0 : ℝ), ∀ G : Val (X.E n), t * (X.chart n).H G ≤ vertices.sup' nonempty G
  Q : P → ℝ
  polytope (p) : Q p = vertices.sup' nonempty (X.val n p)
  wide : 2 * X.vol Q ≤ X.vol (Q + f)
  h₀ : Deg H
  convex : IsConvex h₀.1
  dom : Dom (X.self.all.rich H) (2 • h + f) h₀
  le : Q ≤ h₀
  error : P → ℝ
  nonneg : 0 ≤ h.1 ∧ 0 ≤ Z.1 ∧ 0 ≤ error ∧ 0 ≤ w
  ge : h₀ ≤ Q + Z + error
  denominator : X.Effective (w • h.1 + f.1 - error)
  h₁ : P → ℝ
  near : h₁ ≤ h₀ ∧ h₀ ≤ h₁ + Z
  compare : X.Effective (h₁ - h + (w • h.1 + f.1)) ∧ X.Effective (h - h₁ + (w • h.1 + f.1))

variable {X} in
def HasRoof {Y : X.Over} (D : Set (P → ℝ)) (h f h' : Deg H) (K : ℝ) (q : ℕ) (η : ℝ) (E : Y.Cx H) : Prop := ∃ (Y' : X.Over) (F : Y'.Cx H), IsFine D h' F ∧
  (∀ g, F.obj.chi g = E.obj.chi g) ∧ size h' F = size h' E ∧ (∀ θ ∈ Set.Ioc 0 1, thinAt h' (θ / 2) F ≤ K * (thinAt h' θ E + θ * size h' E)) ∧
    ∃ k ≤ q, ∃ (O : _) (u : O ⟶ F ⊞ F), IsRoof h (k • f) η u

def HasRoofs (K η δ : ℝ) : Prop := ∃ T : ℕ, 0 < T ∧ ∀ n e : ℕ, ∃ C : ℕ, 0 < C ∧
  ∀ ⦃H : (convex P).Convex⦄, X.IsBig H → ∀ ℓ ≥ 2, ∀ ⦃w⦄ ⦃h f Z : Deg H⦄, Polar X n e w h f Z →
  K * w ≤ (2 ^ ℓ)⁻¹ → IsAmple (X.self.all.rich H) h → Dom (X.self.all.rich H) (K⁻¹ • h + f) Z → ∀ q : ℕ, 2 ^ ℓ ^ C ≤ q → letI h' := h + q • f
  ∀ ⦃Y : X.Over⦄ ⦃D⦄ ⦃E : Y.Cx H⦄, IsFine D (K • h') E → ∀ m > 0, size h' E ≤ m → thinAt h' (2 ^ ℓ)⁻¹ E ≤ m / T → along h' Z E ≤ δ * m → (∀ Z ∈ D, 0 ≤ Z) →
    HasRoof D h f h' K (2 ^ ℓ ^ C) (η * m) E

end FormsAsCovers.Summit.Transport
