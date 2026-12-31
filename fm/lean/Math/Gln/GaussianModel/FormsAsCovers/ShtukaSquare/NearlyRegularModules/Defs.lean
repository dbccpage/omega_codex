import Gln.GaussianModel.AllRanks.Complexes.Defs

namespace FormsAsCovers.Blur.Letters
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes ZeroObject

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} (𝔸 : Axes 𝒜 r) {R : Type} [Ring R] [BigLength R]

variable (𝒜 R) in
abbrev GradedModule₂ := GrMod 𝒜 (ModuleCat.{0} R)

def IsFinite (M : GradedModule₂ 𝒜 R) : Prop := ∀ a, elen (M.obj a) ≠ ⊤

def IsRegular (M : GradedModule₂ 𝒜 R) : Prop := ∀ d : ℕ, 𝔸.Good M (d • 𝔸.h)

structure IsNear (b : ℕ) {M N : GradedModule₂ 𝒜 R} (f : M ⟶ N) (η : ℝ) : Prop where
  nonneg : 0 ≤ η
  le : ∀ d ≤ b, elen (M.obj (d • 𝔸.h)) + elen (N.obj (d • 𝔸.h)) ≤ 2 * erank (f.app (d • 𝔸.h)) + .ofReal η

def Killed (y : Subring.center B) (g : G) (M : GradedModule₂ 𝒜 R) : Prop := ∀ a b, a + g = b → M.act a b y = 0

variable {𝔸} in
structure IsTest (t : 𝔸.Mod R → ℝ) : Prop where
  additive : TriAdditive t
  bound (E) : |t E| ≤ ‖E‖

structure Rounding (P : GradedModule₂ 𝒜 R → Prop) (e b : ℕ) (C : ℝ) where
  round : GradedModule₂ 𝒜 R → 𝔸.Mod R
  irr : GradedModule₂ 𝒜 R → ℝ
  one_le : 1 ≤ C
  nonneg (M) : 0 ≤ irr M
  regular {M} : P M → IsRegular 𝔸 M → irr M = 0 ∧ Nonempty ((round M).obj ≅ (𝔸.of R).obj M)
  near {M N η} {f : M ⟶ N} : P M → P N → IsNear 𝔸 b f η →
    |irr M - irr N| ≤ C * η ∧ ∃ K, IsExt (round M) (round N) K ∧ ‖K‖ ≤ C * (η + irr M + irr N)
  sum {L M N} : P M → P N → (L ≅ M ⊞ N) → irr L = irr M + irr N
  ext {T : ShortComplex (GradedModule₂ 𝒜 R)} : T.ShortExact → P T.X₁ → P T.X₂ → P T.X₃ → irr T.X₂ ≤ irr T.X₁ + irr T.X₃
  rank {t} : IsTest t → ∃ ρ : GradedModule₂ 𝒜 R → ℝ, (∀ M, P M → |ρ M - t (round M)| ≤ C * irr M) ∧
    (∀ T : ShortComplex (GradedModule₂ 𝒜 R), T.ShortExact → P T.X₁ → P T.X₂ → P T.X₃ → ρ T.X₂ ≤ ρ T.X₁ + ρ T.X₃) ∧
      ∀ {L M N}, P L → P M → P N → (L ≅ M ⊞ N) → ρ L = ρ M + ρ N
  killed {M} {y : Subring.center B} : P M → y.1 ∈ 𝒜 (e • 𝔸.h) → Killed y (e • 𝔸.h) M → (round M).obj.times y (e • 𝔸.h) = 0

end FormsAsCovers.Blur.Letters
