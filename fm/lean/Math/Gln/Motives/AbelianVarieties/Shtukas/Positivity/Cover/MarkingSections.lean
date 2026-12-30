import Gln.Motives.AbelianVarieties.Shtukas.Positivity.Cover.StageLattice
import Gln.Motives.AbelianVarieties.Shtukas.Positivity.Cover.OneIndex
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ShtukaTheory.Positive.Cover
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory Set Filter
open AbelianMotives (Z kappa logPrime QGroup)
open ShtukaTheory.Scaling (step)

def HasCells (G₀ : QGroup) : Prop := ∃ d : ℕ, ∀ ε > (0 : ℝ), ∀ B : ℝ, ∃ c ∈ Ioc (0 : ℝ) 1,
  ∀ {Γ : Type} [Group Γ] [Finite Γ] (L : CompositumGroupData G₀ Γ) (m : Measure (Z L.G)) (J : Set ℝ) (a r : ℝ),
  MeasurableSet J → J ⊆ Icc a (a + B) → m {z | z.t ∈ J} ≠ ⊤ → r ∈ Ioc 0 1 →
  ∃ (n : ℕ) (A : Fin n → Set (Z L.G)), n * L.unit * (c * r) ^ d ≤ 1 ∧
    (∀ i, ∃ (A' : Set (ℝ × G₀)) (σ : Γ), MeasurableSet A' ∧ (∀ y ∈ A', y.1 ∈ J) ∧ A i = {z | (z.t, L.φ z.g) ∈ A' ∧ L.κ z.g = σ}) ∧
    (∀ i, MeasurableSet (A i) ∧ m (A i) ≠ 0 ∧ ∀ z ∈ A i, z.t ∈ J ∧ ∀ y ∈ A i, L.Near r y z) ∧
    (∀ i j, i ≠ j → Disjoint (L.thick (c * r) (A i)) (L.thick (c * r) (A j))) ∧
    m.real ({z | z.t ∈ J} \ ⋃ i, A i) ≤ ε * m.real {z | z.t ∈ J}

variable {𝒲 : HeightedPlaceSystem} {X : Colours 𝒲} {k : ℕ} {p : Nat.Primes} {N : OpenNormalSubgroup GalQ} {S : Stage X k p N} {Ω : Type}

variable (S) in
def Stage.Lifts (g : S.L.G) (γ : X.Γ) : Prop := S.L.φ g = γ.1 ∧ S.L.κ g = γ.2

structure Fibres (S : Stage X k p N) (Y : ℝ → X.Γ → 𝒲.Flag Ω) (D : Set ℝ) (ε : ℝ) where
  y : Z S.L.G → 𝒲.Flag Ω
  c : ℝ
  f : Z S.L.G → ℝ
  cap (z : Z S.L.G) : z.t ∈ D → (y z ∈ Set.Icc (GaussianFoundations.Flag.const (-1)) (GaussianFoundations.Flag.const 0))
  le (z : Z S.L.G) (γ) : z.t ∈ D → S.Lifts z.g γ → GaussianFoundations.Flag.mean (y z) + dist₁ (y z) (Y z.t γ) ≤ f z
  mean (ξ) : Ico ξ (ξ + logPrime p) ⊆ D → IntegrableOn f (S.L.period p ξ) (kappa S.L.G) ∧
    ∫ z in S.L.period p ξ, f z ∂kappa S.L.G ≤ logPrime p * (ε - c)

structure Fibres.Sections {Y : ℝ → X.Γ → 𝒲.Flag Ω} {D ε} (Φ : Fibres S Y D ε) (M : StageLattice S Ω) (ρ H : ℝ) (K : M.V) : Prop where
  ht : M.ht K ≤ .ofReal H
  rank : 1 - Φ.c ≤ GaussianFoundations.rk K
  upper {n : ℕ} (z : Fin n → Z S.L.G) {ξ η h w} : (∀ i, (z i).t ∈ D ∧ ξ ≤ (z i).t) → η ∈ Ioc 0 1 →
    h ∈ Ioc 0 ((η * ρ) ^ (k + 1) * ρ ^ (k + 1)) → w ∈ Icc ε 1 →
    GaussianFoundations.exc (K ⊓ M.fil w) (Finset.univ.inf fun i => M.kf h (S.L.thick ρ {z i}) w ⊔ M.right (step (Φ.y (z i)) (w + ε))) ≤
      n * η * S.L.unit * h + H / Real.exp ξ

variable (X k)

def GraphSheaves : Prop := ∃ K₁ : ℕ, ∀ p : Nat.Primes, ∀ ε ∈ Ioc (0 : ℝ) 1, ∃ ε' > 0, ∀ᶠ R : ℝ in atTop,
  ∀ {N} (S : Stage X k p N) {Ω : Type} [Finite Ω] [Nonempty Ω] (M : StageLattice S Ω) (C : ℝ → X.Γ → 𝒲.Flag Ω) (x s H : ℝ),
  S.L.E ≤ R ^ 2 → SingleIndex.Marks X R ε' H C → (∀ u, X.Simple N.toSubgroup (C u)) → 0 ≤ H → x ∈ Icc R (Real.exp R) → 0 < s →
  let H' := H / ε' + s * R ^ K₁ / x
  ∃ (Φ : Fibres S (fun ξ => X.graph x s C (Real.exp ξ / s)) (Icc (Real.log s) (Real.log s + R ^ 3)) ε) (K K' : M.V),
    Φ.Sections M (R ^ K₁)⁻¹ H' K ∧ Φ.Sections M (R ^ K₁)⁻¹ H' K' ∧ ∀ Δ > 0, ∃ e : S.Pl p → ℝ, Measurable e ∧
    ∫⁻ x, .ofReal (Δ * e x) ∂S.law p ≤ .ofReal H' ∧ ∀ (x : S.Pl p) (γ : Ω ≃ Ω) (g : GaussianFoundations.Flag.Map M.V M.V), GaussianFoundations.Flag.Map.IsEmb g →
      (∀ T, M.Left T → g T = T) → (∀ Y, g (M.right Y) = M.right (𝒲.map γ Y)) →
      (∀ Y Y', GaussianFoundations.rk (M.sp x Δ (g Y) ⊓ M.sp x Δ (g Y')) = GaussianFoundations.rk (M.sp x Δ Y ⊓ M.sp x Δ Y')) →
      (∀ u z, SingleIndex.dAt (S.pl x) Δ (C u z) (𝒲.move γ (C u z)) ≤ ε') → GaussianFoundations.exc (M.sp x Δ K) (M.sp x Δ (g K')) ≤ ε + e x

def HorizontalSheaves : Prop := ∃ K₁ : ℕ, ∀ p : Nat.Primes, ∀ ε ∈ Ioc (0 : ℝ) 1, ∃ ε' > 0, ∀ᶠ x : ℝ in atTop,
  ∀ {N} (S : Stage X k p N) {Ω : Type} [Finite Ω] [Nonempty Ω] (M : StageLattice S Ω) (C : ℝ → X.Γ → 𝒲.Flag Ω),
  S.L.E ≤ x ^ 2 → SingleIndex.Marks X x ε' 0 C → (∀ u, X.Simple N.toSubgroup (C u)) →
  ∃ (Φ : Fibres S (fun ξ => X.horizontal x (Real.exp ξ) C) univ ε) (K : M.V), Φ.Sections M (x ^ K₁)⁻¹ 0 K

end ShtukaTheory.Positive.Cover
