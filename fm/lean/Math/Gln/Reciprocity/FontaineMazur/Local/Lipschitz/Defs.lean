import Gln.Reciprocity.FontaineMazur.Local.Tower
import Gln.ForMathlib.NumberField.Discriminant.Different

noncomputable section

open scoped NNReal

namespace FontaineMazurTheory.Local

open Cover

variable {K : Type} [Group K] [TowerGroup K] {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω]
  {Λ : DepthSpace} {G : Ground Λ}

def Tower.LogConductor (T : Tower K Ω G) : Prop :=
  ∃ c : ℝ, ∀ (N : Level Ω) {K' : Type} [Group K'] [SheetGroup K'] {law : FrobeniusLaw K'} {π : K →* K'}
    {V : Cover.Places T.primes law} {Q : Form K'}, T.IsCover G π V Q →
    (∀ k, π k = 1 ↔ T.gal k ∈ N ∧ T.rep k = 1) → ∀ (M : ℝ≥0) {D}, IsTestDivisor D → D ≤ 1 →
    (T.gauge N M).Lipschitz 1 (D ∘ project π) →
    -(c * (1 + NumberField.logRootDiscr N.Fixed + Real.log (1 + M))) ≤ Q D 1

end FontaineMazurTheory.Local
