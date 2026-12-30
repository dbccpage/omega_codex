import Gln.Reciprocity.FontaineMazur.Zeros.Defs
import Gln.Reciprocity.FontaineMazur.Ground.Copies
import Gln.Reciprocity.FontaineMazur.Ground.Slope.Defs

noncomputable section

open Set MetricLattice

namespace FontaineMazurTheory.Zeros

open Cover Bundle

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace}

def sections {E : Bundle Λ} (S' S : E.Sub) (e : ℝ) : ℝ := slopeExcess Sub.deg S' S (-e)

structure IsSlight (D : Pt K → ℝ) : Prop extends IsTestDivisor D where
  admissible : Admissible 2⁻¹ D

def ThinAt (η : ℝ) (x : Pt K) (ψ : Pt K → ℝ) : Prop := ∀ y, ψ y ≠ 0 → dist y x ≤ η ∧ ψ y ≤ η

def NearlyNull (Q : Form K) (ε : ℝ) (D : Pt K → ℝ) : Prop :=
  ∀ x, |x.freq * deg D + wt D - Q D x| ≤ ε * (1 + x.freq)

def HasValues {E : Bundle Λ} (far : (Pt K → ℝ) → E.Sub) (U Y : E.Sub) : Prop :=
  ∃ η > 0, ∀ ψ, IsSlight ψ → ThinAt η 1 ψ → U ≤ far ψ ⊔ Y

structure Curves (G : Ground Λ) (Q : Form K) (ι : Type) [Countable ι] where
  old : ι → (Pt K → ℝ) → G.Sub
  far : ι → (Pt K → ℝ) → G.Sub
  link : ι → ι → (Pt K → ℝ) → G.Sub
  onSingleton : ∀ j P, G.IsSupportedOnFactors {j} (old j P)
  on_far : ∀ j D, G.IsSupportedOnFactors {j} (far j D)
  on_link : ∀ i j E, G.IsSupportedOnFactors {i, j} (link i j E)
  degGE_zero_copy : ∀ j P, (old j P).DegGE 0
  degGE_link : ∀ i j E, (link i j E).DegGE 0
  finDeg_far : ∀ j {D}, IsSlight D → (far j D).FinDeg
  copy_zero_eq_top : ∀ j, old j 0 = ⊤
  far_zero : ∀ j, far j 0 = ⊤
  link_zero : ∀ i j, link i j 0 = ⊤
  link_reflect : ∀ i j E, link j i (reflect E) = link i j E
  mapSupEqInf : ∀ j {P P'}, IsTestDivisor P → IsTestDivisor P' → old j (P ⊔ P') = old j P ⊓ old j P'
  far_anti : ∀ j {D D'}, IsTestDivisor D → IsSlight D' → D ≤ D' → far j D' ≤ far j D
  val_inf : ∀ j {P D}, IsTestDivisor P → IsSlight D → val (old j P ⊓ far j D) = max (1 - deg P - deg D) 0
  slopesLE : ∀ j {P}, IsTestDivisor P → ∀ x, ∀ ε > 0, ∃ η > 0, ∀ {L ψ a}, IsTestDivisor L → IsTestDivisor ψ →
    IsSlight (L + ψ) → ThinAt η x ψ → (∀ t ∈ Icc (0 : ℝ) 1, ∀ z, 0 < ψ z → z.freq - (Q L z + t * Q ψ z) ≤ a) →
    SlopesLE Sub.deg (old j P ⊓ far j (L + ψ)) (old j P ⊓ far j L) (a - x.freq * deg P + ε)
  slopesLE_far : ∀ j {D ε}, IsSlight D → NearlyNull Q ε D → SlopesLE Sub.deg ⊥ (far j D) (ε - wt D)
  val_far_le : ∀ (s : Finset ι) {U : G.Sub} {P D : ι → Pt K → ℝ}, U.DegGE 0 → (∀ j, IsTestDivisor (P j)) →
    (∀ j ∈ s, IsSlight (D j)) →
    val (U ⊓ s.inf fun j => old j (P j) ⊓ far j (D j)) ≤ val (U ⊓ s.inf fun j => old j (P j + D j))
  exists_testDivisor_le_of_ne : ∀ {i j E}, i ≠ j → IsSlight E → ∀ x, ∀ ε > 0, ∃ E', IsTestDivisor E' ∧ E' ≤ E ∧ deg E - ε ≤ deg E' ∧
    ∃ η > 0, ∀ {L L' ψ}, IsTestDivisor L → IsTestDivisor L' → IsTestDivisor ψ → ThinAt η x ψ →
      link i j E ⊓ old i L ⊓ old j L' ≤ old i (L + ψ) ⊔ old j (L' + left x E')
  link_far : ∀ {i j E}, i ≠ j → IsSlight E → ∀ x, ∀ ε > 0, ∃ E', IsTestDivisor E' ∧ E' ≤ E ∧ deg E - ε ≤ deg E' ∧
    ∃ η > 0, ∀ {L L' ψ}, IsTestDivisor L → IsTestDivisor L' → IsTestDivisor ψ → ThinAt η x ψ →
      IsSlight (L + ψ) → IsSlight (L' + left x E') →
      link i j E ⊓ far i L ⊓ far j L' ≤ far i (L + ψ) ⊔ far j (L' + left x E')
  val_le : ∀ {j P} {U Y : G.Sub}, IsTestDivisor P → deg P < 1 → U.DegGE 0 → U ≤ old j P → G.IsSupportedOnFactors {j}ᶜ Y → Y.FinDeg →
    HasValues (far j) U Y → val U ≤ sections ⊥ Y (1 - deg P)
  relVal_link_le : ∀ {i j E} {U Y : G.Sub}, i ≠ j → IsSlight E → U.DegGE 0 → G.IsSupportedOnFactors {i}ᶜ Y → Y.FinDeg →
    far j E ≤ Y → HasValues (far i) U Y → relVal U (link i j E) ≤ sections (far j E) Y 1

end FontaineMazurTheory.Zeros
