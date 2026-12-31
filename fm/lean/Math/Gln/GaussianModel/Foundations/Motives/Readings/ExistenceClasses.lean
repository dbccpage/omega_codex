import Gln.GaussianModel.Foundations.Motives.Readings.Defs
import Gln.GaussianModel.Foundations.Statement.ChargedCategory
import Gln.GaussianModel.Foundations.Limit.Defs

namespace GaussianFoundations.Motives
open Set Filter Topology MeasureTheory ProbabilityTheory

namespace Readings

structure Rough (L : Lin) [World L] (ℓ : ℕ) where
  gate : ℕ → Gate ℕ (Fin ℓ) → Aut L
  gate_mul (γ δ) : ∀ᶠ n in atTop, gate n (γ * δ) = gate n γ * gate n δ
  up : ℕ → Finset ℕ → L.SubspaceFlag
  neutral (n T) : (up n T).In (Neutral ·)
  site : ℕ × ℕ ↪ Site
  on (n i) : (up n {i}).In (On (range fun j => site (i, j)) ·)
  gaussian (i) {f : ℝ → ℝ} (C : ℝ) : Continuous f → (∀ x, |f x| ≤ C * (x ^ 2 + 1)) →
    Tendsto (fun n => ∫ x, f x ∂(up n {i}).law) atTop (𝓝 (∫ x, f x ∂gaussianReal 0 1))
  add {T T'} : Disjoint T T' → Tendsto (fun n => (up n T + up n T').d2 (up n (T ∪ T'))) atTop (𝓝 0)
  same {γ : Gate ℕ (Fin ℓ)} {T T' : Finset ℕ} : (∀ x y, EqOn x y T ↔ EqOn (γ.1 x) (γ.1 y) T') →
    Tendsto (fun n => (gate n γ • up n T).d2 (up n T')) atTop (𝓝 0)

class HasRough : Prop where
  out {L : Lin} [World L] (B : Statement.BitPermutationGraphs L) (ℓ : ℕ) [Fact (1 < ℓ)] : Nonempty (Rough L ℓ)

class HasEntropy : Prop where
  out {L : Lin} [World L] {ℓ : ℕ} [Fact (1 < ℓ)] {I : Type} [Infinite I] (R : SitedCharts L ℓ I) {α β : Type} {k : _ → α} {k' : _ → β} {n n'} :
    Reads k n → Reads k' n' → (R.flag k).d2 (R.flag k') ≤ √(condEntropy k k') + √(condEntropy k' k)

end Readings

class ChargedBitReadingsExist : Prop where
  existsChargedWorld (K : Type) [Field K] [NumberField K] : ∃ (L : Lin) (_ : World L) (_ : LargeMatrices K L) (C : ℝ),
    (∀ (β : Type) [Fintype β] (site : β → Site), site.Injective → Nonempty (Charges L site C)) ∧
      (Neutral : Class L).HasSwaps ∧ HasReadings L
  emb {L L' : Lin} [World L] [World L'] (φ : Emb L L') : (∀ {ι : Type} [Finite ι] (g) (X : L.Sub ι), φ (perm g X) = perm g (φ X)) →
    (∀ {ι : Type} [Finite ι] {X : L.Sub ι}, Neutral X → Neutral (φ X)) → HasReadings L → HasReadings L'
  limit {J : Type} {𝒰 : Ultrafilter J} {L : J → Lin} {c : J → ℝ} {L' : Lin} [∀ n, World (L n)] [World L'] :
    EquivariantLimit 𝒰 L c L' → (∀ n, HasReadings (L n)) → HasReadings L'

end GaussianFoundations.Motives
