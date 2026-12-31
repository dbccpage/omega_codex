import Gln.GaussianModel.RankTwo.Planes.ColouredLattices.Colouring
import Gln.GaussianModel.Foundations.Sheaves.Reduction.Defs
import Gln.GaussianModel.Foundations.Classes.GraphMaps

noncomputable section
namespace RankTwoForms.Planes.Letters
open GaussianFoundations Lin.Sub
open scoped Classical
variable {L : Lin} [World L] {n : Ideal FldInt} (Y : Place n → L.Sub Unit) (Z : Matrix (Fin 2) (Fin 2) Arch) (k : Level n) (R : ℕ)

def Sparse (κ δ : ℝ) : Prop := ∀ (u : Place n) (X : Finset (Fin 2 → FldInt)) (ι : Type) [Finite ι] (F : (Fin 2 → FldInt) → L.Map ι Unit),
  (∀ a, On ∅ (F a).graph) → (∀ a ∈ X, ∀ i, ‖toArch (a i)‖ ≤ R) → rk (X.inf fun a => (F a).preimage (Y (u + place Z k a))) ≤ κ * Nat.card ι + δ +
    ∑ e : Fin 2 → Fin fldDeg → ZMod 2, rk (({a ∈ X | ∀ j i, (intBasis.repr (a j) i : ZMod 2) = e j i} : Finset _).inf fun a => (F a).ker)

def Steady (ϱ δ : ℝ) : Prop := ∀ u u' (a : Fin 2 → FldInt), (∀ i, ‖toArch (a i)‖ ≤ R) → (u + place Z k a).2 = u'.2 → dist (u + place Z k a).1 u'.1 ≤ ϱ →
  dist (Y u) (Y u') ≤ δ

variable (L) in
def HasMarks : Prop := ∀ ε > (0 : ℝ), ∃ p > (0 : ℝ), ∃ p' : ℝ, ∀ δ > (0 : ℝ), ∀ R : ℕ, ∃ D, ∀ η > 0, ∀ (n : Ideal FldInt) [NeZero n],
  ∀ K : Set (Matrix (Fin 2) (Fin 2) Arch), IsCompact K → (∀ Z ∈ K, IsUnit Z.det) →
  ∃ (S : Set Site) (Y : Place n → L.Sub Unit) (E E' : _ → Level n → Place n → L.Sub Unit), ∃ ϱ > 0,
    S.Countable ∧ (∀ u, Neutral (Y u) ∧ On S (Y u)) ∧ (∀ u u', u.2 = u'.2 → dist u.1 u'.1 ≤ ϱ → dist (Y u) (Y u') ≤ δ) ∧ ∀ Z ∈ K, ∀ k,
      (∀ u, Neutral (E Z k u) ∧ On S (E Z k u) ∧ rk (E Z k u) = p ∧ exc (E Z k u) (Y u) ≤ ε * p) ∧
      (∀ u, Neutral (E' Z k u) ∧ On S (E' Z k u) ∧ rk (E' Z k u) = p') ∧
      Steady (E Z k) Z k R ϱ δ ∧ Steady (E' Z k) Z k R ϱ δ ∧ Sparse (Y ⊔ E' Z k) Z k R (p' + ε * p) δ ∧
      ∀ Z' ∈ K, ∀ k', Foreign D η Z Z' k k' → ∀ u, rk (E' Z k u ⊓ E' Z' k' u) ≤ ε * p

end RankTwoForms.Planes.Letters
