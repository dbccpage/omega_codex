import Gln.GaussianModel.RankTwo.Congruence.Counting.Defs
import Gln.GaussianModel.RankTwo.Congruence.Rows.CellSums
import Gln.GaussianModel.RankTwo.Leaf.Columns.Defs

noncomputable section
namespace RankTwoForms.Congruence.Count
open GaussianFoundations GaussianFoundations.Galois Maass Planes Lin.Sub ValuedField Filter Topology MeasureTheory Leaf Leaf.Column Rows
open Lattices hiding move Lat
variable {I : Type} {τ : I → Scale} {F K : I → Lin} [∀ i, Tensor (F i)] [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)] {𝒜 : ∀ i, Leaf.Line (τ i) (F i)}
  {𝓛 : ∀ i, Leaf (𝒜 i)} {l : Filter I} {n₁ n₂ : ℝ}

variable (K 𝓛 l) in
structure Primes (n₁ n₂ : ℝ) where
  T (i) : Setting (K i) (𝓛 i)
  𝓕 (i) : ℝ → (Fld → (K i).Sub Unit) → Prop
  sites : I → Set Site
  R (i) : ℝ → Fld → (K i).Sub Unit
  tendsto_p : Tendsto (fun i => (T i).V.p) l cofinite
  tendsto_κ : Tendsto (fun i => (T i).κ) l (𝓝 0)

variable (K) in
structure Near where
  kernel (i) : G × Pt → (K i).Sub Unit
  [hasLim (i) : HasLim (kernel i)]
  (rank degree : ℝ)
  rank_pos : 0 < rank
  degree_pos : 0 < degree
  le : degree * rank ≤ 1

attribute [instance] Near.hasLim

structure Splits (U : Set Lattices.Lat) : Prop where
  measurable : MeasurableSet U
  pos : 0 < volume.real U
  lt : volume.real U < 1

namespace Primes
variable (S : Primes K 𝓛 l n₁ n₂) (V C : Near K) (X : ∀ i, Marked (𝓛 i)) (r κ : I → ℝ)

abbrev w (i : I) : Weight (G × Pt) := tubes (S.T i).𝒰 ((S.T i).S.point (S.T i).ρ)

abbrev part (i : I) (U : Set Lattices.Lat) : Weight (G × Pt) := (S.w i).restrict (Prod.fst ⁻¹' (neighbour (S.T i).V.p ⁻¹' U))

abbrev tube (i) : G × Pt → (K i).Sub Unit := (S.T i).V.tube (X i)

structure IsRow (θ η : ℝ) : Prop where
  sized : ∀ᶠ i in l, ∃ W, (S.T i).V.tube W = V.kernel i ∧ (S.T i).Sized W V.rank fun _ => η
  block : ∀ᶠ n in atTop, ∀ᶠ ϱ in 𝓝[>] 0, ∀ᶠ i in l,
    RowBlock (S.T i).V.p (S.T i).𝒰 ((S.T i).S.point (S.T i).ρ) (S.𝓕 i) (V.kernel i) V.rank (n₁ * V.degree) n θ ϱ (S.sites i) (S.R i ϱ) θ

structure IsColumn (U : Set Lattices.Lat) (η : ℝ) : Prop where
  rebased : ∃ B, ∀ᶠ i in l, (S.T i).Rebased (C.kernel i) C.rank B
  calibrated : ∀ᶠ δ in 𝓝[>] 0, ∀ᶠ i in l, (S.T i).HasColumnDegreeAtLeast (C.kernel i) C.rank (n₂ * C.degree) U η δ

def Rule (h : I → ℝ) : Prop := ∀ a > n₁, ∀ H, ∀ᶠ η in 𝓝[>] 0, ∀ᶠ i in l,
  PowerRule (S.T i).V.p (S.T i).𝒰 ((S.T i).S.point (S.T i).ρ) (S.𝓕 i) ⊤ (S.tube X i) (r i) ((S.T i).V.p * a) (h i + H) η

structure IsFar (M : ∀ i, Bool → (K i).Mod Unit) (s : I → Lattices.Lat → ℝ) (d : I → G → ℝ) (B δ : ℝ) : Prop where
  nonneg : 0 ≤ δ
  pos : ∀ᶠ i in l, 0 < κ i
  measurable (i) : Measurable (s i)
  types : ∀ η ∈ Set.Ioc 0 1, ∀ᶠ i in l, (S.T i).Types (X i) (r i) (M i) (s i ·) (d i) (n₂ + η) B η
  rule : ∃ h, S.Rule X r h ∧ ∀ᶠ i in l, ∀ Λ, |(S.T i).κ * s i Λ| ≤ h i
  tendsto_d : Tendsto (fun i => mean (S.T i).𝒰 (d i)) l (𝓝 0)
  flat (b) : ∀ θ > 0, ∀ η > 0, ∀ᶠ i in l, (1 - (cond b δ 0 + η)) * (κ i * r i) ≤ (S.w i).hullAt θ (κ i) (M i b) (S.tube X i)
  blocks (U) : Splits U → ∀ θ ∈ Set.Ioc 0 1, ∀ η > 0, ∀ Λ ≥ 1, ∃ V, S.IsRow V θ η ∧ ∀ U' ∈ [U, Uᶜ], ∃ C, S.IsColumn C U' η ∧ ∀ b, ∀ᶠ i in l,
    (sampledSystem₂ (span (M i b)) (S.tube X i) * sampledSystem₂ ⊤ (V.kernel i) * sampledSystem₂ ⊤ (C.kernel i)).hull (S.w i) (Λ * (κ i * V.degree * C.degree)) ≤
      (1 + η) * volume.real U' * (κ i * V.degree * C.degree * (r i * V.rank * C.rank))

structure Sides (i) (M : (K i).Mod Unit) (d : G → ℝ) (U : Set Lattices.Lat) (θ Λ ε : ℝ) : Prop where
  area : volume.real U - ε ≤ unitHull (S.part i U) (r i) (κ i) M (S.tube X i) θ 1
  row : HasHull (S.part i U) Λ (r i * V.rank) (κ i * V.degree) M (S.tube X i) (sampledSystem₂ ⊤ (V.kernel i)) θ
    (volume.real U + (S.T i).above U d / (n₁ + n₂) - ε)
  column : HasHull (S.part i U) Λ (r i * C.rank) (κ i * C.degree) M (S.tube X i) (sampledSystem₂ ⊤ (C.kernel i)) θ
    (volume.real U - (S.T i).above U d / (n₁ + n₂) - ε)
  both : HasHull (S.part i U) Λ (r i * V.rank * C.rank) (κ i * V.degree * C.degree) M (S.tube X i) (sampledSystem₂ ⊤ (V.kernel i) * sampledSystem₂ ⊤ (C.kernel i)) θ
    (volume.real U - ε)

end Primes

class Counting : Prop where
  out {n₁ n₂ B ε : ℝ} : 0 < n₁ → 0 < n₂ → 0 ≤ B → 0 < ε → ∃ Λ ≥ 1, ∃ θ ∈ Set.Ioc (0 : ℝ) 1, ∃ η > 0,
    ∀ {I : Type} {τ : I → Scale} {F K : I → Lin} [∀ i, Tensor (F i)]
    [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)] {𝒜 : ∀ i, Leaf.Line (τ i) (F i)} {𝓛 : ∀ i, Leaf (𝒜 i)} {l : Filter I} {S : Primes K 𝓛 l n₁ n₂}
    {X r κ M s d δ V C U}, S.IsFar X r κ M s d B δ → S.IsRow V θ η → S.IsColumn C .univ η → MeasurableSet U →
      ∀ e > 0, ∀ᶠ i in l, S.Sides V C X r κ i (M i true) (d i) U e Λ (6 * δ + ε)

end RankTwoForms.Congruence.Count
