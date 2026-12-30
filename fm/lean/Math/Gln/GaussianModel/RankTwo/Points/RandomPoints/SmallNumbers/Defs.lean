import Gln.GaussianModel.RankTwo.Points.RandomPoints.Means
import Gln.GaussianModel.RankTwo.GenericSurface.GenericLimit.Defs
import Gln.GaussianModel.RankTwo.GenericSurface.GenericLimit.Transfer

noncomputable section
namespace RankTwoForms.Points
open GaussianFoundations GaussianFoundations.Galois Maass Lattices Planes Filter Real
open GaussianFoundations.Motives (Qbar)
open scoped Nat
variable {τ : Scale} {L : Lin} [World L] (W : AllFields τ L)

def Agree (V : L.Div) (p J : ℕ) (z z' : Qbar) : Prop := ∀ (B) {s w : Leg} {h : ℝ} (j : ℕ), (w : ℝ) ≤ s → 0 ≤ h →
  j + (⌊(s : ℝ) / w⌋₊ !).factorization p ≤ J → Congruent W ((h * w * j) • V) h ⟨B, s, w, z⟩ ⟨B, s, w, z'⟩

structure SmallNumbers where
  law : ℕ → Weight Qbar
  [isMean (P) : (law P).IsMean]
  [isFinite (P) : (law P).IsFinite]
  size : ∃ C > 0, ∀ᶠ P : ℕ in atTop, ∀ᶠ z in (law P).ae, ∀ B (s w : Leg), (w : ℝ) ≤ s →
    Problem.Size ⟨B, s, w, z⟩ (C * s * (log (size B) + |log (s / w / P)|))
  scattered : ∀ ε > 0, ∀ᶠ P : ℕ in atTop, ∀ z, (law P).prob {z} ≤ ε / P
  parts (J : ℕ) : ∀ ε > 0, ∀ᶠ P : ℕ in atTop, ∀ p : RayPrime, P < p → p ≤ 2 * P → ∃ (κ : Type) (_ : Fintype κ) (V : κ → L.Div),
    Moduli W .univ V ∧ ∑ k, V k = power W p 1 ∧ ∀ k, ∃ r : Qbar → Fin (p.1 ^ J),
      (∀ ρ, (law P).prob {z | r z = ρ} ≤ (1 + ε) / p.1 ^ J) ∧ ∀ᶠ z in (law P).ae, Agree W (V k) p J z (r z : ℕ)

attribute [instance] SmallNumbers.isMean SmallNumbers.isFinite

def entryAt {ι : Type} (l : Leg × Leg) (B : ι → G) (z : ι → Qbar) (x : Entry ι) : Problem :=
  x.2.problem (x.1.elim (fun a => .ofPoint a.g l.1 l.2 a.sheet) fun i => ⟨B i, l.1, l.2, z i⟩)

variable {W} (Y : Rules W)

structure Scattered : Prop where
  ex (m : Member) (R : ℝ) : ∀ ε > 0, ∃ c > 0, ∀ᶠ l in farLegs, ∀ (σ : Weight Qbar) [σ.IsMean], (∀ z, σ.prob {z} ≤ c * (l.2 / l.1)) →
    ∀ B, size B ≤ R → (σ fun z => Y.ex (m.problem ⟨B, l.1, l.2, z⟩)) ≤ ε
  test {α : Type} [Finite α] {n : ℕ} (p : α → Equiv.Perm Site) (x : α → Entry (Fin n)) {K} (R : ℝ) : Neutral K →
    ∀ ε > 0, ∃ c > 0, ∀ᶠ l in farLegs, ∀ (σ : Weight Qbar) [σ.IsMean], (∀ z, σ.prob {z} ≤ c * (l.2 / l.1)) → ∀ B, (∀ i, size (B i) ≤ R) →
      (σ.pow n fun z => |rk (blockOf (fun x => Y.val (entryAt l B z x)) p x ⊓ K) - Y.generic p x K|) ≤ ε

end RankTwoForms.Points
