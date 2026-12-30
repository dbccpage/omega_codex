import Gln.GaussianModel.RankTwo.Points.FarLegs
import Gln.GaussianModel.RankTwo.Lattices.GroupGenerators

noncomputable section
namespace RankTwoForms.Points.Separate
open GaussianFoundations Maass Lattices Planes Filter ValuedField
open GaussianFoundations.Motives (Qbar)
variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} (Y : Rules W) (X : L.Sub Unit)

variable (W) in
def Follows (B : G) (s w : Leg) (P : RayPrime → ℕ × ℕ → Problem) : Prop :=
  ∀ h > 0, ∃ θ > 0, ∀ᶠ p in cofinite, ∀ a, Congruent W (power W p θ) h ⟨B, s, w, (a.2 % p.1 : ℕ)⟩ (P p a)

section
variable [Sheaves L] [Places L]

def overlap (F : Far W) (P : F.I → Problem) : ℝ := rk (red (F.limit.lim fun i => Y.val (P i)) ⊓ red (F.limit.lim fun _ => X))

def Often (F : Far W) (P : RayPrime → ℕ × ℕ → Problem) (T : Set ℝ) : Prop :=
  ∃ᶠ a in (F.slope.prod F.slope).ae, overlap Y X F (fun i => P (F.p i) (a.1 i, a.2 i)) ∈ T

def Tells (B B' : G) : Prop := ∃ (s w : Leg) (lo hi : ℝ), (w : ℝ) ≤ s ∧ lo < hi ∧ ∀ P P', Follows W B s w P → Follows W B' s w P' →
  ∃ᶠ F in typicalFar W, Often Y X F P (.Ici hi) ∧ Often Y X F P' (.Iic lo)

end

structure _root_.RankTwoForms.Planes.Rules.Faithful : Prop where
  moves : Y.Moves
  differs (k : ModN) : k ≠ 0 → ∃ c > 0, ∀ ξ > 0, ∃ (B : G) (s w : Leg), (w : ℝ) ≤ s ∧ Y.ex ⟨B, s, w, 0⟩ ≤ ξ ∧
    Y.ex ⟨B * slide (0, k), s, w, 0⟩ ≤ ξ ∧ c ≤ dist (Y.val ⟨B, s, w, 0⟩) (Y.val ⟨B * slide (0, k), s, w, 0⟩)
  apart [Sheaves L] [Places L] : ∃ H : Finset G, (∀ h ∈ H, ∃ X B, Tells Y X (B * h) B) ∧
    ∀ S : Submonoid G, IsClosed (S : Set G) → (∀ γ, ofInt γ ∈ S) → (∀ h ∈ H, h ∉ S) → ∀ h ∈ S, h ∈ Set.range ofInt

end RankTwoForms.Points.Separate
