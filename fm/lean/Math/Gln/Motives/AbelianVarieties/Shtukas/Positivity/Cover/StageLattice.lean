import Gln.Motives.AbelianVarieties.Shtukas.Positivity.Cover.Defs
import Gln.Motives.AbelianVarieties.Shtukas.Scaling.Sections
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ShtukaTheory.Positive.Cover
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory Set
open AbelianMotives (Z kappa logPrime)
open ShtukaTheory.Scaling (Indep step)
open scoped ENNReal

variable {𝒲 : HeightedPlaceSystem} {X : Colours 𝒲} {k : ℕ} {p : Nat.Primes} {N : OpenNormalSubgroup GalQ}

structure Preloom (S : Stage X k p N) (Ω : Type) where
  V : Type
  [rankLat : CompleteLattice V]
  [rankLatRk : GaussianFoundations.RankLattice V]
  [rankLatCs : CompleteSpace V]
  total_eq : GaussianFoundations.rk (⊤ : V) = 1
  right : BoundedLatticeHom (𝒲.L Ω) V
  Left : V → Prop
  left_top : Left ⊤
  left_inf {T T'} : Left T → Left T' → Left (T ⊓ T')
  left_sup {T T'} : Left T → Left T' → Left (T ⊔ T')
  indep {T} : Left T → Indep right T
  ht : V → ℝ≥0∞
  ht_top : ht ⊤ = 0
  ht_cond {T Y} : Left T → 𝒲.ht Y ≠ ∞ → ht (T ⊔ right Y) ≤ ht T + .ofReal (1 - GaussianFoundations.rk T) * 𝒲.ht Y
  R {q} : S.Pl q → ℝ → Type
  [rankLatR : ∀ q (x : S.Pl q) Δ, CompleteLattice (R x Δ)]
  [rankLatRRk : ∀ q (x : S.Pl q) Δ, GaussianFoundations.RankLattice (R x Δ)]
  [rankLatRCs : ∀ q (x : S.Pl q) Δ, CompleteSpace (R x Δ)]
  sp {q} (x : S.Pl q) (Δ) : GaussianFoundations.Flag.Map V (R x Δ)
  rightAt {q} (x : S.Pl q) (Δ) : BoundedLatticeHom ((𝒲.R (S.pl x) Δ).L Ω) (R x Δ)
  grade {q} (x : S.Pl q) (Δ) : GaussianFoundations.Flag.Map.IsSpec (sp x Δ)
  right_stability {q} (x : S.Pl q) (Δ Y) : sp x Δ (right Y) = rightAt x Δ ((𝒲.red (S.pl x) Δ).sub Y)
  indepAt {q} (x : S.Pl q) (Δ) {T} : Left T → Indep (rightAt x Δ) (sp x Δ T)
  measurable (q Δ Y Y') : Measurable fun x : S.Pl q => GaussianFoundations.rk (sp x Δ Y ⊓ sp x Δ Y')
  antitone {q} (x : S.Pl q) (Y Y') : Antitone fun Δ => GaussianFoundations.rk (sp x Δ Y ⊓ sp x Δ Y')
  det (A : Finset Nat.Primes) {Δ} (Y Y') : 0 < Δ → ht (Y ⊓ Y') +
    ∑ q ∈ A, ∫⁻ x, .ofReal (Δ * (GaussianFoundations.rk (sp x Δ Y ⊓ sp x Δ Y') - GaussianFoundations.rk (Y ⊓ Y'))) ∂S.law q ≤ ht Y + ht Y'
  sym (γ : Ω ≃ Ω) : ∃ g : GaussianFoundations.Flag.Map V V, GaussianFoundations.Flag.Map.IsEmb g ∧ (∀ T, Left T → g T = T) ∧ (∀ Y, g (right Y) = right (𝒲.map γ Y)) ∧
    ∀ q (x : S.Pl q) Δ Y Y', GaussianFoundations.rk (sp x Δ (g Y) ⊓ sp x Δ (g Y')) = GaussianFoundations.rk (sp x Δ Y ⊓ sp x Δ Y')
  fil : ℝ → V
  left_fil (w) : Left (fil w)
  ht_fil (w) : ht (fil w) = 0
  len_fil {w} : w ∈ Icc 0 1 → GaussianFoundations.rk (fil w) = w
  fil_mono : Monotone fil
  ker : ℝ → Set (Z S.L.G) → V
  left_ker (h U) : Left (ker h U)

attribute [instance] Preloom.rankLat Preloom.rankLatRk Preloom.rankLatCs Preloom.rankLatR Preloom.rankLatRRk Preloom.rankLatRCs

namespace Preloom
variable {S : Stage X k p N} {Ω : Type} (M : Preloom S Ω)

def kf (h : ℝ) (U : Set (Z S.L.G)) (w : ℝ) : M.V := M.ker h U ⊓ M.fil w

structure Curve (K : ℝ → M.V) (μ H : ℝ) : Prop where
  left (u) : M.Left (K u)
  anti : Antitone K
  rank : ∀ u ≥ 0, 1 - μ * u ≤ GaussianFoundations.rk (K u)
  ht (u) : M.ht (K u) ≤ .ofReal H

end Preloom

structure StageLattice (S : Stage X k p N) (Ω : Type) extends Preloom S Ω where
  ker_anti {a b U U' h h'} : S.L.Over a b U' → MeasurableSet U → U ⊆ U' → 0 ≤ h → h ≤ h' → ker h' U' ≤ ker h U
  len_kf {a b U w h} : S.L.Over a b U → 0 ≤ h → w ∈ Icc 0 1 →
    GaussianFoundations.rk (toPreloom.kf h U w) = w - min w (h * (kappa S.L.G).real U)
  upper {ξ U r η h w t} {Y : V} {C : 𝒲.Place → 𝒲.Flag Ω} : S.L.Over (ξ - 1) ξ U → S.L.Plain U → r ∈ Ioc 0 1 →
    η ∈ Ioc 0 1 → h ∈ Ioc 0 ((η * r / S.L.E) ^ k) → w ∈ Icc r 1 → 0 < t → Y ≤ fil w →
    X.Step C → (∀ ω, C ω ≤ 0 ∧ Capped (C ω) ∧ 𝒲.height (C ω) ≠ ⊤) →
    (∀ q, ∀ u > 0, ∀ᵐ x ∂S.law q, sp x u Y ≤ sp x u (toPreloom.kf h (S.L.thick r U) w ⊔ right (step (C (S.pl x)) u))) →
    ∃ Y' ≤ Y, ht Y' + .ofReal (t * GaussianFoundations.exc Y Y') ≤ ht Y ∧
      GaussianFoundations.exc Y' (toPreloom.kf h U w ⊔ right (step (X.hn C) (Real.exp ξ * (w + 100 * r) + 2 * t))) ≤ η * S.L.unit * h
  plainSubspaceCondition {ξ U r} : S.L.Over (ξ - 1) ξ U → S.L.Plain U → r ∈ Ioc 0 1 →
    ∃ K, toPreloom.Curve K ((kappa S.L.G).real (S.L.thick r U)) (Real.exp ξ * S.L.unit * (S.L.E / r) ^ k) ∧
      ∀ u ∈ Icc 0 1, K u ≤ ker u U
  horizontal {q A ε} : q ∈ S.Good → q ≠ p → IsClosed A → 0 < ε →
    ∃ K, toPreloom.Curve K ((S.law q).real (S.g q ⁻¹' A) + ε) 0 ∧ ∀ u ∈ Icc 0 1, ∀ ξ U h w Δ,
      S.L.Over ξ (ξ + 1 / 2) U → 0 ≤ h → w ∈ Icc (h * logPrime q) 1 → 0 < Δ → Δ ≤ (u - 2 * (h * logPrime q)) * Real.exp ξ →
      ∀ᵐ x ∂S.law q, (∀ z ∈ U, z.g * S.g q x * z.g⁻¹ ∈ A) → sp x Δ (K u ⊓ fil w) ≤ sp x Δ (toPreloom.kf h U w)
  cross {q} : q ∈ S.Good → ∀ᵐ x ∂S.law q, ∀ (ξ U) (n : ℤ) (h h' Δ w), S.L.Over ξ (ξ + 1 / 2) U → 0 ≤ h →
    w ∈ Icc (h * logPrime q) 1 → 0 < Δ → Δ ≤ (h' - h) * logPrime q * Real.exp (min ξ (ξ + n * logPrime q)) →
    sp x Δ (toPreloom.kf h' ((· * (⟨logPrime q, S.g q x⟩ ^ n)⁻¹) ⁻¹' U) w) ≤ sp x Δ (toPreloom.kf h U w)
  vanish (x : S.Pl p) {ξ h u v Δ} : 0 ≤ h → 0 ≤ u → v ≤ 1 → 0 < Δ → Δ ≤ (v - u - h * logPrime p) * Real.exp ξ →
    sp x Δ (fil u) ≤ sp x Δ (toPreloom.kf h (S.L.period p ξ) v)
  height {ξ h w} : h ∈ Ioc 0 1 → w ∈ Icc (h * logPrime p) 1 →
    ht (toPreloom.kf h (S.L.period p ξ) w) ≤ .ofReal (Real.exp ξ * h * (p * S.L.E) ^ k)
  split {ι : Type} {s : Finset ι} {U : ι → Set (Z S.L.G)} {q ξ h w Δ} (x : S.Pl q) : q ∈ S.Good →
    (∀ i ∈ s, S.L.Over ξ (ξ + logPrime q) (U i)) → 0 ≤ h → w ∈ Icc (h * logPrime q) 1 → 0 < Δ →
    sp x Δ (fil w) ⊓ s.inf (fun i => sp x Δ (toPreloom.kf h (U i) w)) ≤ sp x Δ (toPreloom.kf h (⋃ i ∈ s, U i) w)
  poles {ι : Type} {s : Finset ι} {U : ι → Set (Z S.L.G)} {ξ r h w} : (∀ i ∈ s, S.L.Over ξ (ξ + logPrime p) (U i)) →
    (∀ i ∈ s, S.L.Plain (U i)) → (∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (S.L.thick r (U i)) (S.L.thick r (U j))) →
    r ∈ Ioc 0 1 → h ∈ Ioc 0 1 → w ∈ Icc (h * (logPrime p + 2)) 1 →
    ∃ e : S.Pl p → ℝ, Measurable e ∧ ∫⁻ x, .ofReal (e x) ∂S.law p ≤ .ofReal (Real.exp ξ * h ^ 2 * (p * S.L.E / r) ^ k) ∧
      ∀ᵐ x ∂S.law p, ∀ Δ > 0, Δ * GaussianFoundations.exc (sp x Δ (fil w) ⊓ s.inf fun i => sp x Δ (toPreloom.kf h (U i) w))
        (sp x Δ (toPreloom.kf h (⋃ i ∈ s, U i) w)) ≤ e x
  meets (x : S.Pl p) {c r h Δ} : S.Meets x c r h Δ → 0 ≤ h →
    ∀ z : Z S.L.G, 0 ≤ z.t → ∀ w ∈ Icc (h * logPrime p) 1, ∀ h' ∈ Ioc 0 Δ,
    sp x Δ (toPreloom.kf h (S.L.thick r {z * c}) w) ≤ sp x Δ (toPreloom.kf h' (S.L.thick (r / 1000) {z}) w)

def Stage.HasLooms (S : Stage X k p N) : Prop := ∀ (Ω : Type) [Finite Ω] [Nonempty Ω], Nonempty (StageLattice S Ω)

variable (X)

def AtLevels (k : ℕ) (p : Nat.Primes) (P : ∀ {N}, Stage X k p N → Prop) : Prop := ∃ C : ℝ, ∀ N : OpenNormalSubgroup GalQ,
  (∀ (v : AlgebraicPrime) σ, v.p ∉ X.S → v.IsInertia σ → σ ∈ N.toSubgroup) →
  ∃ S : Stage X k p N, S.HasLooms ∧ S.L.E ≤ C * (1 + Real.log N.toSubgroup.index) ∧ P S

def HasStages (k : ℕ) : Prop := ∀ p : Nat.Primes, p.val ∉ X.S → (∃ c : 𝒲.Place → X.G, Measurable c ∧ AtLevels X k p fun S =>
    p ∈ S.Good ∧ ∀ᵐ x ∂S.law p, S.L.φ (S.g p x) = c (S.pl x) ∧ S.L.κ (S.g p x) = 𝒲.frob (S.pl x)) ∨
  ∃ ε > 0, ∀ j : ℕ, 1 ≤ j → ∃ δ > (0 : ℝ), AtLevels X k p fun S => ∀ r ∈ Ioc 0 δ, ∀ h ∈ Ioc 0 δ,
    ENNReal.ofReal δ ≤ S.law p {x | ∃ c, ε ≤ dist (S.L.φ c) 1 ∧ S.L.κ c = ↑(𝒲.frob (S.pl x) ^ j) ∧
      S.Meets x ⟨j * logPrime p, c⟩ r h (δ * (r / S.L.E) ^ k * h)}

def RestrictionTheorem : Prop := ∀ {𝒲 : HeightedPlaceSystem} {X : Colours 𝒲} {k : ℕ}, X.Means →
  (∀ {A : Set X.G}, IsOpen A → A.Nonempty → ∃ c > 0, ∀ᶠ x in Filter.atTop, c ≤ (windowLaw 𝒲 x).real {ω | X.g ω ∈ A}) →
  HasCoords X.G → HasStages X k → ∃ K, X.IsCover K

end ShtukaTheory.Positive.Cover
