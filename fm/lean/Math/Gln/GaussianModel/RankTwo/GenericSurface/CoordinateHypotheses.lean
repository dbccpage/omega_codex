import Gln.GaussianModel.RankTwo.GenericSurface.GenericValues

noncomputable section
namespace RankTwoForms.Planes
open GaussianFoundations GaussianFoundations.Galois Maass Lattices Filter Topology Equiv Finset

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} (Y : Rules W)

def Rules.least (x : Letter) : ℝ := ⨅ P : {P : Problem // P.α = 0}, Y.ex (x.problem P.1)

structure Rules.HasLimits : Prop where
  ratio {α : Type} [Finite α] (p : α → Perm Site) {P : α → Problem} {K t} : Neutral K → (∀ a, (P a).α = 0) →
    rk (blockOf Y.val p (fun a => (P a).scale t t) ⊓ K) = rk (blockOf Y.val p P ⊓ K)
  line {α : Type} [Finite α] (p : α → Perm Site) {m : α → Member} (B) {l : Leg × Leg} (K) :
    (∀ a, (m a).scale 1 * l.2 ≤ (m a).scale 0 * l.1) → ∃ t, Tendsto (fun ζ => rk (blockOf (Y.member (onLine B l ζ)) p m ⊓ K)) atTop (𝓝 t)
  least_moving (m) : Y.least (none, m) = 0
  ex (B) (x : Letter) : Tendsto (fun P => Y.ex (x.problem P)) (genericLimit B) (𝓝 (Y.least x))
  tests {α : Type} [Finite α] (p : α → Perm Site) (x : α → Letter) {K} : Neutral K →
    ∃ t, ∀ B, Tendsto (fun P => rk (blockOf (Y.letter P) p x ⊓ K)) (genericLimit B) (𝓝 t)
  le (α : Type) [Finite α] : ∀ ε > 0, ∃ ξ > 0, ∀ (p : α → Perm Site) (x : α → Letter) K t (P : Problem), Neutral K →
    Tendsto (fun P => rk (blockOf (Y.letter P) p x ⊓ K)) (genericLimit 1) (𝓝 t) → P.α = 0 →
    (∀ a, Y.ex ((x a).problem P) ≤ Y.least (x a) + ξ) → t ≤ rk (blockOf (Y.letter P) p x ⊓ K) + ε

def Rules.HasEntropy : Prop := ∃ C : ℕ, ∀ (α : Type) [Fintype α] (p : α → Perm Site) (m : α → Member) (D : Fin 2 → ℝ) (K : ℝ),
  (Pairwise fun a b => Disjoint (p a '' Y.sites) (p b '' Y.sites)) → 2 ≤ K → Fintype.card α ≤ K → (∀ i, 1 ≤ D i ∧ Real.log (D i) ≤ K) →
  (∀ a, Lattices.size (m a).g ≤ K ∧ ∀ i, (m a).scale i ∈ Set.Icc 1 (D i)) → ∀ n : ℕ, ∃ ξ > 0, ∀ (B : Fin n → G) (s w : Leg),
    (∀ j a, Y.ex ((m a).problem ⟨B j, s, w, 0⟩) ≤ ξ) →
    1 - rk (univ.inf fun j => univ.sup fun a => perm (p a) (Y.member ⟨B j, s, w, 0⟩ (m a))) ≤ (n / K + D 0 * D 1 * K ^ C) / 2 ^ Fintype.card α

def Rules.UniformSwaps : Prop :=
  ∀ p, ∀ ε > 0, ∃ Θ, Neutral Θ ∧ ∀ P : Problem, P.α = 0 → dist (turn Θ (Y.val P)) (perm p (Y.val P)) < ε

end RankTwoForms.Planes
