import Gln.GaussianModel.Foundations.Cube.Volumes.Defs
import Gln.GaussianModel.MaassForms.HardSubspace.Cost.Defs

noncomputable section
namespace Maass.HardSubspace₂
open GaussianFoundations.Cost Filter Topology
open GaussianFoundations.Cube (IsVolume Full)
variable {K A ι : Type} [Field K] [Ring A] [Fintype ι] [DecidableEq ι]

variable (A ι) in
def shorts : Subring (Entry A ι) := Subring.closure {x | ∃ (g : Matrix ι ι ℤ) (e : ℝ), x = term (g.map Int.cast) 1 e}

structure Volumes (Φ : Coeffs K A) (T : Letters ι) {P : Type} [Fintype P] (v : P → AbsoluteValue K ℝ) (D : ℝ) where
  vol : MatFun (Entry A ι)
  volAt : P → ℝ → MatFun (Entry A ι)
  isVolume : IsVolume (leftOrder ι Φ (zero K) 1) (rightOrder Φ T 1 (zero K) 1) vol
  isVolumeAt (p ε) : 0 < ε → IsVolume (leftOrder ι Φ (v p) ε) (rightOrder Φ T 1 (v p) ε) (volAt p ε)
  far : D * Fintype.card ι ≤ ∫ a in Set.Ioi 0, vol (merge A (Equiv.prodPUnit ι).symm a)
  le_mean {α β : Type} [Fintype α] [Fintype β] (m : Matrix α β (Entry A ι)) (ε) : 0 < ε → Full m → Fintype.card P * vol m ≤ ∑ p, volAt p ε m
  short {α β : Type} [Fintype α] [Fintype β] (m : Matrix α β (Entry A ι)) (p ε) : 0 < ε → Full m → (∀ i k, m i k ∈ shorts A ι) → volAt p ε m = vol m
  tendsto {α β : Type} [Fintype α] [Fintype β] (m : Matrix α β (Entry A ι)) (p) : Full m → Tendsto (fun ε => volAt p ε m) (𝓝[>] 0) (𝓝 (vol m))

class HasVolumes : Prop where
  out : ∃ c > (0 : ℝ), ∀ Z : ℕ, ∀ᶠ j : ℕ in atTop,
    ∀ (K A P ι : Type) [Field K] [CharZero K] [Ring A] [Fintype P] [Fintype ι] [DecidableEq ι] [Nonempty ι]
      (Φ : Coeffs K A) (v : P → AbsoluteValue K ℝ) (T : Letters (Bits (2 ^ j) × ι)), Φ.Covers v → T.mass ≤ Z → T.Spans →
      ∀ N > 0, Nonempty (Volumes Φ (T.power N) v (c * 2 ^ j * N))

end Maass.HardSubspace₂
