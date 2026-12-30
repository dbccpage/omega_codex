import Gln.GaussianModel.FormsAsCovers.PresentedModules.Heart.TwistClass
import Gln.GaussianModel.FormsAsCovers.ShearedStability.MapToLine

noncomputable section
namespace FormsAsCovers.Rate
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes GenericFibreTheory.Rational
open RamanujanBound.Descent (cone)
open FormsAsCovers.Shear (tw sec move)

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] (L : 𝔸.Line) (W : GrMod 𝒜 (Spaces R)) (U : Set B)

abbrev rows (j : ℤ) (X : 𝔸.Mod R) : GrMod 𝒜 (Spaces R) := (Ordinary.spaces 𝔸 R [] j).obj X

abbrev fibre (j : ℕ) (X : 𝔸.Mod R) : 𝔸.Mod R := cone (sec (move L j).x L.deg X)

def vert (X : 𝔸.Mod R) : ℝ := ⨅ j, ‖fibre L j X‖

inductive Over : GrMod 𝒜 (Spaces R) → Prop
  | base : Over W
  | twist {M} (a : G) : Over M → Over (M.twist a)
  | sum {M N} : Over M → Over N → Over (M ⊞ N)
  | sub {M N} (f : M ⟶ N) : Mono f → Over N → Over M
  | quot {M N} (f : M ⟶ N) : Epi f → Over M → Over N

structure IsRoof (n : ℕ) (η : ℝ) {O X : 𝔸.Mod R} (f : O ⟶ X ⊞ X) : Prop where
  graph : ‖cone (f ≫ biprod.fst)‖ ≤ η
  spans : ∃ (T : 𝔸.Mod R) (k : ℕ) (γ : Fin k → (T ⟶ O)) (z : Fin k → Subring.center B), ‖cone (∑ i, γ i ≫ f ≫ sec (z i) (n • L.deg) _)‖ ≤ η

variable [Module ℝ G]

def Near (Δ : Finset ℚ) (ε : ℝ) (M : GrMod 𝒜 (Spaces R)) : Prop := ∃ (Z N : GrMod 𝒜 (Spaces R)) (p : Z ⟶ N) (i : M ⟶ N), Over W Z ∧
  ∀ a ∈ Δ, len (cokernel (p.app ((a : ℝ) • 𝔸.h))) + len (kernel (i.app ((a : ℝ) • 𝔸.h))) ≤ ε

structure Fine (Δ : Finset ℚ) (ε : ℝ) (X : 𝔸.Mod R) : Prop where
  regular : ∀ a ∈ Δ, ∀ J : Finset ℤ, 0 ∉ J → ∑ j ∈ J, len ((rows j X).obj ((a : ℝ) • 𝔸.h)) ≤ ε
  near : Near (𝔸 := 𝔸) W Δ ε (rows 0 X)

def Thin (w : ℝ) (n : ℕ) (ω : ℝ) (X : 𝔸.Mod R) : Prop := ∀ y ≤ n, ∀ s ∈ U, s ∈ 𝒜 (w • 𝔸.h + y • L.deg) → ∀ a : ℚ, |a| ≤ r → ∀ J : Finset ℤ,
  ∑ j ∈ J, isoError ((rows j X).act ((a : ℝ) • 𝔸.h) ((a : ℝ) • 𝔸.h + (w • 𝔸.h + y • L.deg)) s) ≤ ω

def HasRoofs : Prop := ∀ c > (0 : ℚ), ∀ η > (0 : ℝ), ∃ C : ℕ, 0 < C ∧ ∀ ℓ ≥ C, ∀ p > 0, ∃ Δ : Finset ℚ, (∀ a ∈ Δ, |a| ≤ c) ∧ ∃ ε > 0,
  ∀ (X : 𝔸.Mod R), ∀ m > 0, ‖X‖ ≤ m → Fine W Δ (ε * m) X → Thin L U (2 ^ ℓ)⁻¹ (p * 2 ^ ℓ ^ C) (m / C) X → (p * 2 ^ ℓ ^ C : ℕ) * vert L X ≤ m / C →
    ∃ (O : 𝔸.Mod R) (f : O ⟶ X ⊞ X), p * vert L O ≤ m ∧ ∃ n ≤ p * 2 ^ ℓ ^ C, IsRoof L n (η * m) f

variable (𝒜) in
structure Moves where
  map : B →+* B
  mem {a x} : x ∈ 𝒜 a → map x ∈ 𝒜 a
  fix (z : Subring.center B) : map z = z
  fresh {a s} : s ∈ U → s ∈ 𝒜 a → ∃ θ ∈ 𝒜 0, ∃ θ' ∈ 𝒜 0, θ * θ' = 1 ∧ θ' * θ = 1 ∧ ∀ x, Commute (θ * s * θ') (map x)

end FormsAsCovers.Rate
