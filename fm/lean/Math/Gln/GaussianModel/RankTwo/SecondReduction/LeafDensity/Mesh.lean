import Gln.GaussianModel.RankTwo.SecondReduction.LeafDensity.LineExistence
import Gln.GaussianModel.RankTwo.SecondReduction.LeafDensity.SmallErrors
import Gln.GaussianModel.RankTwo.MainComponent.ConservationLaw.FarLegs
import Gln.GaussianModel.RankTwo.MainComponent.ConservationLaw.Defs

noncomputable section
namespace RankTwoForms.Integers.Dense
open GaussianFoundations GaussianFoundations.Galois Maass Lattices Planes Points Filter Topology Finset
open Component.JetRanks (Mesh plane)
open Grid (LocalRingAtPrime)

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {F : Far W} [Countable F.I] (P : F.Polys) {Λ : Levels W}
  (d : Disjoint P.low.sites Λ.sites) (π : ∀ i, LocalRingAtPrime (F.p i)) (A : F.Pt → F.K.Sub Unit) {ρ γ : Type} {m : ℕ} (J : G → F.K.Res.Sub (Fin m))

def meshOf (M : ℕ) [NeZero M] (n : ℕ) (ε : ℝ) (b : G) (y : ρ → Slope F) (x : γ → Slope F) : Mesh (plane M P d) ρ γ n ε :=
  ⟨(π ·.1), fun r j => (y r).num j.1, fun c j => (x c).num j.1, fun r c => A (cross b (y r) (x c))⟩

structure HasWindows : Prop where
  off (g) : On Λ.sitesᶜ (J g)
  near : ∀ δ > 0, ∃ s : ℝ, ∀ D : ℝ, ∀ᶠ ε in 𝓝[>] 0, ∃ e, Small δ e ∧ ∀ (M) [NeZero M] (n c : ℕ) (κ : Type) [Finite κ] (i : ℝ), s ≤ i → i + s ≤ c * ε → c * ε ≤ D →
    D < Nat.card κ → ∀ g, Usual g → (F.slope.pow c fun x =>
      exc ((meshOf P d π A M n ε (basis g) (fun _ : Unit => .ofRat (rowOf g)) fun k => .ofNat (x k)).window κ (Fin m) i ()) (J g)) ≤ e g

def rankAt (M : ℕ) [NeZero M] (n : ℕ) (v : ℝ) (T : Finset G) : ℝ :=
  M * (meshOf P d π ⊥ M n 0 1 (fun g => .ofRat (rowOf g)) Empty.elim).rank (Fin m) J (v / M) T

def LineBezout (σ D : ℝ) : Prop := ∃ᶠ v in atTop, ∀ δ > 0, ∀ᶠ M : ℕ in atTop, ∀ [NeZero M], ∃ᶠ n : ℕ in atTop, ∃ (k : Lattices.Lat → ℝ) (β : G → ℝ),
  Small D (k ·) ∧ Small δ β ∧ ∀ (l : Lattices.Lat) (T : Finset G), (∀ g ∈ T, ↑g = l) → rankAt P d π J M n v T ≤ m * (σ * (v + k l) + M / n * ∑ g ∈ T, β g)

end RankTwoForms.Integers.Dense
