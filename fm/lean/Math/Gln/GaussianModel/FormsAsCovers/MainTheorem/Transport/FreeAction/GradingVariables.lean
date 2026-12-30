import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Tower
import Gln.GaussianModel.FormsAsCovers.Cover.Model.SectionAlgebra.Scalars

noncomputable section
namespace FormsAsCovers.Summit.Transport
open GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology
open FormsAsCovers.Cover.Model (Independent)

variable {P : Type} [Divisors P] {d : ℕ} (X : Model P d) (n₀ : ℕ)

structure Grading where
  E : Type
  [group : AddCommGroup E]
  [module : Module ℚ E]
  [countable : Countable E]
  exp (n : ℕ) : X.E n →+ E
  exp_eq : exp n₀ = 0
  weight (n i : ℕ) : X.F → E
  lift {G : Type} [OpField G] (j : X.F →ₒ G) (t : AddChar E G) : (∀ (g : 𝔖) φ, g • t φ = t φ) → Independent j t → ∃ Δ : X.F →ₒ G,
    (∀ a, Δ (emb X.k X.F a) = j (emb X.k X.F a)) ∧ (∀ n ψ, Δ ((X.chart n).x ψ) = j ((X.chart n).x ψ) * t (exp n ψ)) ∧
      ∀ n, ∀ᶠ i in late, ∀ b ∈ (X.chart n).base i, Δ b = j b * t (weight n i b)

attribute [instance] Grading.group Grading.module Grading.countable

variable {X n₀}

structure Grading.Companion (S : Grading X n₀) (n : ℕ) where
  chart : Chart X.k X.F (X.E n₀) d
  x : chart.x = (X.chart n₀).x
  vol {Q} : IsPolytope Q → chart.variety.vol Q = X.vol (Q ∘ X.val n₀)
  maps : ∃ m ≥ n₀, Tendsto chart.base late ((X.chart m).variety.sections 0)
  unit : S.E → ℕ → X.F
  narrow (φ) : Tendsto (fun j => {unit φ j}) late ((X.chart n).variety.sections 0)
  rank (φ) : Tendsto (‖unit φ ·‖) late (𝓝 1)
  cancel : ∀ U ∈ chart.variety.sections 0, ∃ t > (0 : ℝ), ∀ᶠ i in late, ∀ (Ψ : Finset (X.E n)) (Φ : Finset S.E),
    (∀ ψ ∈ Ψ, ∀ G : Val (X.E n), G ψ ≤ t * (X.chart n).H G) → ∀ᶠ j in late,
      {z | ∃ ψ ∈ Ψ, ∃ b ∈ (X.chart n).base i, ∃ φ ∈ Φ,
        ev ((X.chart n).x ψ * b) * od (ev (unit (S.exp n ψ + S.weight n i b + φ) j) * od (unit (-φ) j)) = z} ∈ U

variable (X n₀) in
def HasCompanionCharts (p : Chart X.k X.F (X.E n₀) d → ℕ → Prop) : Prop := ∃ (S : Grading X n₀) (e : ℕ), ∀ n ≥ n₀, ∃ B : S.Companion n, p B.chart e

end FormsAsCovers.Summit.Transport
