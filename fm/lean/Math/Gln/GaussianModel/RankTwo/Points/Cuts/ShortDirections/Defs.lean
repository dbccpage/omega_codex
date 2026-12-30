import Gln.GaussianModel.RankTwo.Points.FarLegs
import Gln.GaussianModel.RankTwo.Points.Line.Defs
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.TestDistance

noncomputable section
namespace RankTwoForms.Points.Knives
open GaussianFoundations Maass Lattices Planes Filter Lin.Sub
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {α : Type}

variable (W) in
structure Spread (p : RayPrime) (c : α → Qbar) : Prop where
  integral (j) : Powers (W.Integral (power W p 1)) (c j)
  distinct : Pairwise fun j k => Distinct (W.Integral (power W p 1)) (c j) (c k)
  irrational (j) (n : ℤ) : Distinct (W.Integral (power W p 1)) (c j) n

def jointRank [Finite α] (t : Tests L) (θ : ℝ) (E : α → L.Sub Unit) : ℝ := t.exc θ (Lin.Sub.map (.pull Prod.snd) ⊤) (pi E)

def Fills (Y : Rules W) (p : RayPrime) (v : L.Place) (m : Member) (k : ℕ) (d γ θ : ℝ) (B : G) : Prop :=
  ∀ S : Set Site, S.Countable → ∃ (Q : Width τ) (_ : Q.Linear) (Φ : Frame W Q), Disjoint Φ.sites S ∧ Q.scale ∈ Set.Icc (γ * (p.1 * d) / 4) (γ * (p.1 * d)) ∧
    ∀ g : Fin k → Equiv.Perm Site, (Pairwise fun a b => Disjoint (g a '' Y.sites) (g b '' Y.sites)) → (∀ a, g a '' Y.sites ⊆ S) →
      ∀ (α : Type) [Fintype α] (c : α → Qbar), Spread W p c → ∀ ε > 0, ε * Q.scale ≤ 1 → Fintype.card α * ε * Q.scale ≤ p.1 * d →
        Fintype.card α * ε * Q.scale - γ * (p.1 * d) ≤ 2 ^ k * Q.scale * jointRank (testAt (power W p 1) v) θ fun j =>
          Φ.kernel Unit 1 (c j) ε ⊔ Line.product Y g (fun _ => m) (Line.direction B (p.leg, 1) (c j))

def Far.Fills (Y : Rules W) (F : Far W) (k : ℕ) (γ : ℝ) : Prop := ∀ 𝒦 : Set G, IsCompact 𝒦 → ∀ R > (0 : ℝ), ∀ᶠ r in atTop,
  ∀ δ ∈ Set.Icc R⁻¹ R, ∀ t, ∀ θ > 0, ∀ᶠ i in F.𝒰, ∀ B ∈ 𝒦, Knives.Fills Y (F.p i) (F.v i) ((Member.of δ r).turn t) k (k * δ) γ θ B

class BlocksFill (Y : Rules W) : Prop where
  out {γ : ℝ} : 0 < γ → ∀ᶠ k in atTop, ∀ᶠ F in typicalFar W, Far.Fills Y F k γ

end RankTwoForms.Points.Knives
