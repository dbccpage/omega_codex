import Gln.Motives.AbelianVarieties.Shtukas.PrimesAndReadings.AlgebraicPrimes
import Gln.Motives.AbelianVarieties.Shtukas.PrimesAndReadings.SpacesOfReadings
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace ShtukaTheory
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory Filter Topology
open scoped ENNReal

structure Preworld extends System where
  ht {Ω : Type} : L Ω → ℝ≥0∞
  Place : Type 1
  [measureSpace : MeasureSpace Place]
  char : Place → ℕ
  anchor : Place → GalQ
  R : Place → ℝ → System
  red (ω : Place) (Δ : ℝ) : toSystem.Hom (R ω Δ)
  hn {Ω : Type} : (AlgebraicPrime → GaussianFoundations.Flag (L Ω)) → GaussianFoundations.Flag (L Ω)

attribute [instance] Preworld.measureSpace

namespace Preworld
variable (W : Preworld) {Ω : Type}

def pri (ω : W.Place) : AlgebraicPrime := W.anchor ω • AlgebraicPrime.base (W.char ω)

def frob (ω : W.Place) : GalQ := W.anchor ω * (AlgebraicPrime.base (W.char ω)).frob * (W.anchor ω)⁻¹

def height (y : W.Flag Ω) : ℝ≥0∞ := ∫⁻ t, W.ht (y t)

def meet (ω : W.Place) (Δ : ℝ) (X Y : W.L Ω) : ℝ := GaussianFoundations.rk ((W.red ω Δ).sub X ⊓ (W.red ω Δ).sub Y)

def avg (w : Weight) (s : ℝ) (C : AlgebraicPrime → W.Flag Ω) : W.Flag Ω := ((s⁻¹ : ℝ) • (W.hn fun v => ((s * w.d v : ℝ) • C v)))

def above (p : ℕ) : Measure W.Place := volume.restrict {ω | W.char ω = p}

def weighted (w : Weight) : Measure W.Place := volume.withDensity fun ω => .ofReal (w.d (W.pri ω))

end Preworld

structure HeightedPlaceSystem extends Preworld where
  ht_bot (Ω : Type) [Finite Ω] [Nonempty Ω] : ht (⊥ : L Ω) = 0
  ht_top (Ω : Type) [Finite Ω] [Nonempty Ω] : ht (⊤ : L Ω) = 0
  ht_submod {Ω : Type} [Finite Ω] [Nonempty Ω] (X Y : L Ω) : ht (X ⊓ Y) + ht (X ⊔ Y) ≤ ht X + ht Y
  height_lowerSemicontinuous (Ω : Type) [Finite Ω] [Nonempty Ω] : LowerSemicontinuous (ht : L Ω → _)
  ht_dense (Ω : Type) [Finite Ω] [Nonempty Ω] : Dense {X : L Ω | ht X ≠ ∞}
  ht_map {Ω Ω' : Type} [Finite Ω] [Nonempty Ω] (e : Ω ≃ Ω') (X : L Ω) : ht (map e X) = ht X
  ht_inl {Ω : Type} (Ω' : Type) [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω'] (X : L Ω) : ht (inl Ω' X) = ht X
  ht_chart {Ω ι : Type} [Finite Ω] [Nonempty Ω] [Finite ι] {q : ι → Setoid Ω} (c : ι → ℝ) (t : ℝ) : IsChart q →
    ht (Ω := Ω) ((chart q c) t) = 0
  law : MeasurePreserving (fun ω => (char ω, anchor ω)) volume (countPrimes.prod haar)
  char_spec (ω : Place) : char ω = 0 ∨ (char ω).Prime
  measurable_meet {Ω : Type} [Finite Ω] [Nonempty Ω] (X Y : L Ω) :
    Measurable fun x : Place × ℝ => toPreworld.meet x.1 x.2 X Y
  antitone_meet {Ω : Type} [Finite Ω] [Nonempty Ω] (ω : Place) (X Y : L Ω) : Antitone fun Δ => toPreworld.meet ω Δ X Y
  tendsto_meet {Ω : Type} [Finite Ω] [Nonempty Ω] (ω : Place) (X Y : L Ω) {Δ : ℝ} : Δ ≤ 0 →
    Tendsto (fun Δ => toPreworld.meet ω Δ X Y) (𝓝[>] 0) (𝓝 (toPreworld.meet ω Δ X Y))
  meet_neutral {Ω : Type} [Finite Ω] [Nonempty Ω] (ω : Place) (Δ : ℝ) {X Y : L Ω} : ht X = 0 → ht Y = 0 →
    toPreworld.meet ω Δ X Y = GaussianFoundations.rk (X ⊓ Y)
  liouville {Ω : Type} [Finite Ω] [Nonempty Ω] (X Y : L Ω) {Δ : Place → ℝ} : Measurable Δ →
    ∫⁻ ω, .ofReal (Δ ω * (toPreworld.meet ω (Δ ω) X Y - GaussianFoundations.rk (X ⊓ Y))) ≤ ht X + ht Y
  exact : toSpaces.Exact
  exact_zero (ω : Place) {Δ : ℝ} : Δ ≤ 0 → (R ω Δ).Exact
  exact_limit {I : Type} (𝒰 : Ultrafilter I) (ω : I → Place) (Δ : I → ℝ) {Ω Ω' : I → Type}
      [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)] [∀ i, Finite (Ω' i)] [∀ i, Nonempty (Ω' i)]
      (p : Formula (∀ i, L (Ω i))) (q : Formula (∀ i, L (Ω' i))) : ∀ ε > 0, ∀ᶠ c in 𝓝[>] 0, ∀ᶠ i in 𝒰,
    let X := p.eval fun X => (red (ω i) (c * Δ i)).sub (X i)
    let Y := q.eval fun Y => (red (ω i) (c * Δ i)).sub (Y i)
    |GaussianFoundations.rk ((R (ω i) (c * Δ i)).inl (Ω' i) X ⊓ (R (ω i) (c * Δ i)).inr (Ω i) Y) - GaussianFoundations.rk X * GaussianFoundations.rk Y| ≤ ε
  harderNarasimhan_move {Ω Ω' : Type} [Finite Ω] [Nonempty Ω] (e : Ω ≃ Ω') {C : AlgebraicPrime → GaussianFoundations.Flag (L Ω)} : AlgebraicPrime.Simple C →
    hn (fun v => toSpaces.move e (C v)) = toSpaces.move e (hn C)
  harderNarasimhan_mono {Ω : Type} [Finite Ω] [Nonempty Ω] {C C' : AlgebraicPrime → GaussianFoundations.Flag (L Ω)} : AlgebraicPrime.Simple C → AlgebraicPrime.Simple C' →
    (∀ v, C v ≤ C' v) → hn C ≤ hn C'
  length_harderNarasimhan {Ω : Type} [Finite Ω] [Nonempty Ω] {C : AlgebraicPrime → GaussianFoundations.Flag (L Ω)} : AlgebraicPrime.Simple C → GaussianFoundations.Flag.mean (hn C) = ∫ v, GaussianFoundations.Flag.mean (C v)
  harderNarasimhan_shift {Ω : Type} [Finite Ω] [Nonempty Ω] {C : AlgebraicPrime → GaussianFoundations.Flag (L Ω)} {c : AlgebraicPrime → ℝ} : AlgebraicPrime.Simple C → AlgebraicPrime.Simple c →
    hn (fun v => GaussianFoundations.Flag.shift (C v) (c v)) = GaussianFoundations.Flag.shift (hn C) (∫ v, c v)
  harderNarasimhan_oplus {Ω Ω' : Type} [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω'] {C : AlgebraicPrime → GaussianFoundations.Flag (L Ω)} {C' : AlgebraicPrime → GaussianFoundations.Flag (L Ω')} :
    AlgebraicPrime.Simple C → AlgebraicPrime.Simple C' → hn (fun v => toSpaces.oplus (C v) (C' v)) = toSpaces.oplus (hn C) (hn C')
  harderNarasimhan_chart {Ω ι : Type} [Finite Ω] [Nonempty Ω] [Finite ι] {q : ι → Setoid Ω} {c : AlgebraicPrime → ι → ℝ} : IsChart q →
    AlgebraicPrime.Simple c → hn (fun v => chart q (c v)) = chart q fun k => ∫ v, c v k
  le_pair_harderNarasimhan {Ω : Type} [Finite Ω] [Nonempty Ω] {C : AlgebraicPrime → GaussianFoundations.Flag (L Ω)} (z : GaussianFoundations.Flag (L Ω)) : AlgebraicPrime.Simple C →
    ENNReal.ofReal ((∫ v, GaussianFoundations.Flag.pair (C v) z) - GaussianFoundations.Flag.pair (hn C) z) ≤ toPreworld.height z
  height_harderNarasimhan {Ω : Type} [Finite Ω] [Nonempty Ω] {C : AlgebraicPrime → GaussianFoundations.Flag (L Ω)} {b : AlgebraicPrime → ℝ} : AlgebraicPrime.Simple C → AlgebraicPrime.Simple b →
    (∀ v, (C v ∈ Set.Icc (GaussianFoundations.Flag.const (-b v)) (GaussianFoundations.Flag.const (b v)))) → toPreworld.height (hn C) ≤ .ofReal (4 * (∫ v, b v) ^ 2)
  distOne_harderNarasimhan {Ω : Type} [Finite Ω] [Nonempty Ω] {C C' : AlgebraicPrime → GaussianFoundations.Flag (L Ω)} {b : AlgebraicPrime → ℝ} : AlgebraicPrime.Simple C → AlgebraicPrime.Simple C' →
    AlgebraicPrime.Simple b → (∀ v, (C v ∈ Set.Icc (GaussianFoundations.Flag.const (-b v)) (GaussianFoundations.Flag.const (b v)))) → (∀ v, (C' v ∈ Set.Icc (GaussianFoundations.Flag.const (-b v)) (GaussianFoundations.Flag.const (b v)))) →
    dist₁ (hn C) (hn C') ≤ 100 * √((∫ v, b v) * ∫ ω,
      let v := toPreworld.pri ω; dist₁ ((red ω (2 * b v)).flag (C v)) ((red ω (2 * b v)).flag (C' v)))
  size_harderNarasimhan {Ω : Type} [Finite Ω] [Nonempty Ω] {C C' : AlgebraicPrime → GaussianFoundations.Flag (L Ω)} {b : AlgebraicPrime → ℝ} {n : ℕ} {P : ℕ → L Ω} :
    AlgebraicPrime.Simple C → AlgebraicPrime.Simple C' → AlgebraicPrime.Simple b → (∀ v, (C v ∈ Set.Icc (GaussianFoundations.Flag.const (-b v)) (GaussianFoundations.Flag.const (b v)))) → (∀ v, (C' v ∈ Set.Icc (GaussianFoundations.Flag.const (-b v)) (GaussianFoundations.Flag.const (b v)))) →
    (∀ k < n, ht (P k) = 0) → (Finset.range n).sup P = ⊤ → ∑ k ∈ .range n, GaussianFoundations.rk (P k) = 1 →
    (∀ v t (X : L Ω), X = (C' v) t → ht X = 0 ∧ ∑ k ∈ .range n, GaussianFoundations.rk (X ⊓ P k) = GaussianFoundations.rk X) →
    ‖hn C‖ ^ 2 ≤ ‖hn C'‖ ^ 2 + 1000 * (∫ v, b v) * √((∫ v, b v) * ∫ ω,
      let v := toPreworld.pri ω; let r := red ω (2 * b v)
      gradedFlagDist n (fun k => r.sub ((Finset.range k).sup P)) (r.flag (C v)) (r.flag (C' v)))
  measurable_len {Ω : Type} [Finite Ω] [Nonempty Ω] (p : Formula (L Ω)) (Δ : ℝ) :
    Measurable fun ω => GaussianFoundations.rk (p.eval (red ω Δ).sub)

end ShtukaTheory
