import Gln.GaussianModel.Foundations.PlanarCrossing.Compression.Diagonal

namespace RamanujanBound.HardFields.Seed

open GaussianFoundations.Seed

structure Whole (P : CountedTileSet) : Prop where
  count : ∀ t, P.count t 0 = 0
  start : P.start 0 = 0

def WholeAt (S : System) (h : ℕ) (x : ℕ → ℕ) : Prop := ∀ R ∈ S.runs h x, S.systemCounterSum h x R 0 = 0

lemma Whole.frameTotalCount {P : CountedTileSet} (H : Whole P) {h w : ℕ} (R : Multiset (P.Placed h w)) : P.frameTotalCount R 0 = 0 := by
  simp [CountedTileSet.frameTotalCount, Round.sum_map_apply, H.count, H.start]

def TreesClaim (p : ℕ) : Prop :=
  ∃ C ≥ 1, ∀ Q : ℕ, ∀ᶠ n : ℕ in Filter.atTop, ∀ ℓ F, 1 ≤ ℓ → IsPatch (2 ^ n) Q ℓ F →
    ∃ (s : ℕ) (N : Fin s → List ℕ → ℕ), s ≤ 2 ^ (C * n) ∧ (∀ i, Plane (2 ^ (C * n)) (C * ℓ) ℓ (N i)) ∧
      ∀ ys, Below (2 ^ n) ℓ ys → ∑ i, N i ys ≡ F ys [MOD p]

def RoundClaim (p : ℕ) : Prop :=
  ∃ C : ℕ, ∀ g : ℕ, ∃ K : ℕ, ∀ (h w r n V : ℕ) (P : CountedTileSet), 1 ≤ h → K ≤ r → r ^ 3 ≤ n →
    C * numLegs h w ≤ V → V ≤ 2 ^ r → P.Fits (numLegs h w) r n → P.Size h w (g * V) → Whole P →
    ∃ P' : CountedTileSet, P'.Fits (numLegs h w) (r + K) (C * n) ∧ P'.Size h w V ∧ Whole P' ∧
      ∀ x, P'.value h w x ≡ P.value h w x [PMOD (p : ℝ)]

end RamanujanBound.HardFields.Seed
