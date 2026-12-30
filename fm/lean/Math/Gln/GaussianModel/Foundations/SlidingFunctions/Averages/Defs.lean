import Gln.GaussianModel.Foundations.SlidingFunctions.Averages.Notation

noncomputable section
namespace GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real
open Integers (PrimePlace placesOver window)
open scoped ENNReal
variable (L : Lin) [World L] [Sheaves L] [Places L]

class Averaging.AnyLoads (D : PrimeDivisors L Nat.Primes) : Prop where
  d2_le {w s m m'} : Loaded w s m → BddFlags m' → d2 (average D w s m) (average D w s m') ≤ ∫ ω, d2 (m ω) (m' ω) ∂loads D w
  dist_le {w s m m'} : Loaded w s m → BddFlags m' → dist (average D w s m) (average D w s m') ≤ ∫ ω, dist (m ω) (m' ω) ∂loads D w
  bessel {ι : Type} [Fintype ι] {w s m κ ϱ} {y : ι → L.SubspaceFlag} {U : ι → Set (PrimePlace L)} {δ : ℝ} {x : L.SubspaceFlag} : Loaded w s m → BddReal κ →
    (∀ ω, 0 ≤ κ ω) → (∀ ω, (m ω).In (Neutral ·)) →
    IsOrthogonalStaircase ϱ y → (∀ i, MeasurableSet (U i)) → (∀ ω, κ ω ≠ 0 → ∃ i, ω ∈ U i) → (∀ i, ∀ ω ∈ U i, d2 (ϱ + m ω) (ϱ + y i) ≤ δ) →
    x.height ≠ ∞ → ∫ ω, response ω.2 (markOrder D w s ω) (κ ω • m ω) x ∂loads D w ≤
      (√(∑ i, (∫ ω in U i, κ ω ∂loads D w) ^ 2) + δ * ∫ ω, κ ω ∂loads D w) * ‖x‖ + x.height.toReal / s

variable {L} {D : PrimeDivisors L Nat.Primes} {Z : Flow}

class Frobenius.Calculus (T : Frobenius D Z) : Prop where
  avg_eq (T) {m} (h : Marked m) (t z) {w : Nat.Primes →₀ ℝ} : (∀ p, 0 ≤ w p) → (∀ ω, m (T.θ ω * z⁻¹) ≠ 0 → w ω.1 = log ω.1 / ω.1) →
    T.avg m t z = average D w (exp (Z.pos z - t)) fun ω => m (T.θ ω * z⁻¹)
  sqMeasurable_avg (T) {α : Type} [MeasurableSpace α] {m : α → Z → L.SubspaceFlag} {t : α → ℝ} {z : α → Z} : SqMeasurable (fun x : α × Z => m x.1 x.2) →
    (∀ x, Marked (m x)) → Measurable t → Measurable z → SqMeasurable fun x => T.avg (m x) (t x) (z x)
  avg_smul (T) {m} (h : Marked m) (t z) {c : ℝ} : 0 < c → T.avg (fun ζ => c • m ζ) t z = c • T.avg m (t - log c) z
  mean_avg (T) {m} (h : Marked m) (t z) : (T.avg m t z).mean = T.total (fun ζ => (m ζ).mean) z
  bundle_avg (T) {m} (h : Marked m) (t z τ) : Bdl (T.avg m t z τ)
  avg_aut (T) {m} (h : Marked m) (t z) (τ : Aut L) : T.avg (fun ζ => τ • m ζ) t z = τ • T.avg m t z
  avg_perm (T) {m} (h : Marked m) (t z g) : T.avg (fun ζ => (m ζ).map (.ofEmb (perm g))) t z = (T.avg m t z).map (.ofEmb (perm g))
  on_avg (T) {m S} (h : Marked m) (t z) : (∀ ζ, (m ζ).In (On S ·)) → (T.avg m t z).In (On S ·)
  avg_flat (T) {m C y} (h : Marked m) (t z) : IsFlatCone C → (∀ ζ, m ζ ∈ C) → y ∈ C → (∀ x ∈ C, pair y x = T.total (fun ζ => pair (m ζ) x) z) →
    T.avg m t z = y
  d2_avg_le (T) {m m'} (h : Marked m) (h' : Marked m') (t z) : d2 (T.avg m t z) (T.avg m' t z) ≤ T.total (fun ζ => d2 (m ζ) (m' ζ)) z
  dist_avg_le (T) {m m'} (h : Marked m) (h' : Marked m') (t z) : dist (T.avg m t z) (T.avg m' t z) ≤ T.total (fun ζ => dist (m ζ) (m' ζ)) z
  d2_avg_move (T) {m m'} (h : Marked m) (h' : Marked m') (t t' z z') : d2 (T.avg m t z) (T.avg m' t' z') ≤
    (∫ ω, d2 (m (T.θ ω * z⁻¹)) (m' (T.θ ω * z'⁻¹)) ∂weights D) + 2 * |Z.pos z - t - (Z.pos z' - t')| * T.total (‖m ·‖) z
  lintegral_avg_le (T) {m : Z → L.SubspaceFlag} {κ φ B} {Λ : ℝ} (h : BddFlags m) (k : Confined κ) (t z) : (∀ ζ, 0 ≤ κ ζ) → IsYoung φ → T.total κ z ≤ Λ →
    (∀ ζ, ∫⁻ x, .ofReal (φ (Λ * x)) ∂(m ζ).law ≤ B) → ∫⁻ x, .ofReal (φ x) ∂(T.avg (fun ζ => κ ζ • m ζ) t z).law ≤ B
  momentLE_avg (T) {B ξ m} (h : IsMarking B ξ m) (t z) : (T.avg m t z).MomentLE ((8 * ξ + 4) ^ 4 * B)
  avg_levels_mem_Icc (T) {m κ} (h : Marked m) (k : Confined κ) (t z) : (∀ ζ, (m ζ).LawSupportedIn (Icc (-κ ζ) (κ ζ))) →
    (T.avg m t z).LawSupportedIn (Icc (-T.total κ z) (T.total κ z))
  norm_avg_le (T) {m} (h : Marked m) (t z) : ‖T.avg m t z‖ ≤ T.total (‖m ·‖) z
  height_avg_le (T) {m} (h : Marked m) (t z) : (T.avg m t z).height ≤ .ofReal (exp (Z.pos z - t) * T.total (‖m ·‖) z ^ 2 / 4)
  le_pair_avg (T) {m} {y : L.SubspaceFlag} (h : Marked m) (t z) : y.In (Neutral ·) → T.total (fun ζ => pair (m ζ) y) z ≤ pair (T.avg m t z) y
  resp_le (T) {m} {y : L.SubspaceFlag} (h : Marked m) (t z) : y.height ≠ ∞ → T.resp m t z y ≤ pair (T.avg m t z) y + y.height.toReal / exp (Z.pos z - t)
  resp_avg (T) {m} (h : Marked m) (t z) : T.resp m t z (T.avg m t z) = ‖T.avg m t z‖ ^ 2 + (T.avg m t z).height.toReal / exp (Z.pos z - t)
  avg_rise (T) {m m'} (h : Marked m) (h' : Marked m') (t z) :
    ‖T.avg m' t z‖ ^ 2 - ‖T.avg m t z‖ ^ 2 - 2 * (T.resp m' t z (T.avg m t z) - T.resp m t z (T.avg m t z)) ∈
      Icc (d2 (T.avg m t z) (T.avg m' t z) ^ 2) (T.total (fun ζ => d2 (m ζ) (m' ζ)) z ^ 2)
  d2_avg_unit_sq (T) {m} {t t' : ℝ} (h : Marked m) (z) : t ≤ t' → d2 (T.avg m t z) (T.avg m t' z) ^ 2 ≤
    ‖T.avg m t' z‖ ^ 2 - ‖T.avg m t z‖ ^ 2 + 2 * (exp (t' - t) - 1) * ((T.avg m t z).height.toReal / exp (Z.pos z - t))
  avg_bessel (T) {ι : Type} [Fintype ι] {m : Z → L.SubspaceFlag} {κ ϱ} {y : ι → L.SubspaceFlag} {U : ι → Set Z} {δ : ℝ} (h : BddFlags m) (k : Confined κ) (t z) :
    (∀ ζ, 0 ≤ κ ζ) → (∀ ζ, (m ζ).In (Neutral ·)) →
    IsOrthogonalStaircase ϱ y → (∀ i, MeasurableSet (U i)) → (∀ ζ, κ ζ ≠ 0 → ∃ i, ζ ∈ U i) → (∀ i, ∀ ζ ∈ U i, d2 (ϱ + m ζ) (ϱ + y i) ≤ δ) →
      ‖T.avg (fun ζ => κ ζ • m ζ) t z‖ ≤ √(∑ i, T.total ((U i).indicator κ) z ^ 2) + δ * T.total κ z
  d2_avg_add_le (T) {m κ} {R : L.SubspaceFlag} (h : Marked m) (k : Confined κ) (t z) : (∀ ζ, 0 ≤ κ ζ) → R.In (Neutral ·) → (∀ ζ, 0 ≤ pair (m ζ) R) →
    d2 (T.avg (fun ζ => m ζ + κ ζ • R) t z) (T.avg m t z + T.total κ z • R) ≤ √(2 * T.total κ z * pair (T.avg m t z) R)
  avg_unmarked (T) {m p} {R : L.SubspaceFlag} {Δ η : ℝ} (h : Marked m) (t z) : R.In (Neutral ·) → (∀ ζ, 0 ≤ pair (m ζ) R) → (∀ v, m (T.θ (p, v) * z⁻¹) = 0) →
    0 < Δ → pair (T.avg m t z) R ≤ η → ∫ v, response v (Δ * D.ord p v) (T.avg m t z) R ∂placesOver D p ≤
      η + 2 * √(√η) * ‖T.avg m t z‖ + √η * ‖R‖ ^ 2 * (exp (Z.pos z - t) / Δ)
  lipschitz_avg (T) : ∃ C > 0, ∀ (m : Z → L.SubspaceFlag) (B ξ : ℝ) (J : Finset ℝ), Marked m → (∀ ζ, ‖m ζ‖ ≤ B) → (∀ a ∈ J, ξ ≤ a) →
    (∀ ζ, ∀ r ≥ 0, (∀ a ∈ J, a ∉ Icc (Z.pos ζ) (Z.pos ζ + r)) → m (ζ * Z.real r) = m ζ) → ∀ t z, ∀ r ≥ 0,
      d2 (T.avg m t z) (T.avg m t (z * Z.real r)) ≤ 2 * B * J.card * (r + C * exp (-(Z.pos z + ξ) / 4)) + 2 * r * T.total (‖m ·‖) z

class Tower.Calculus (T : Tower D Z) : Prop where
  avg_add_apart (T) {m m' S} (h : Marked m) (h' : Marked m') (t z) : (∀ ζ, (m ζ).In (On S ·)) → (∀ ζ, (m' ζ).In (On Sᶜ ·)) →
    T.avg (fun ζ => m ζ + m' ζ) t z = T.avg m t z + T.avg m' t z
  tendsto_total (T) {f : Z → ℝ} : Confined f → (∀ᵐ ζ, ContinuousAt f ζ) → Tendsto (T.total f) (comap Z.pos atTop) (𝓝 (∫ ζ, f ζ))
  tendsto_mean_total (T) {f : Z → ℝ} : Confined f → Tendsto (fun ξ => ∫ z in unitBand Z ξ, |T.total f z - ∫ ζ, f ζ|) atTop (𝓝 0)
  continuous_avg (T) {m} : Marked m → (∀ᵐ ζ, ContinuousAt (fun ζ => Sq.mk (m ζ)) ζ) → ∀ ε > 0, ∃ δ > 0, ∀ᶠ z in comap Z.pos atTop, ∀ t z',
    dist z z' ≤ δ → d2 (T.avg m t z) (T.avg m t z') ≤ ε

variable (L) in
class Averaging : Prop where
  le_rampPairing_add_left (v : L.Place) (a) {y y' : L.SubspaceFlag} (z) : y.In (Neutral ·) → y'.In (Neutral ·) → response v a y z + pair y' z ≤ response v a (y + y') z
  anyLoads (D : PrimeDivisors L Nat.Primes) : Averaging.AnyLoads L D
  frobenius {D : PrimeDivisors L Nat.Primes} {Z} (T : Frobenius D Z) : T.Calculus
  tower {D : PrimeDivisors L Nat.Primes} {Z} (T : Tower D Z) : T.Calculus

attribute [instance] Averaging.anyLoads Averaging.frobenius Averaging.tower
export Averaging (le_rampPairing_add_left)

namespace Loaded
export Averaging.AnyLoads (d2_le dist_le bessel)
end Loaded

namespace Tower
export Tower.Calculus (avg_add_apart tendsto_total tendsto_mean_total continuous_avg)
end Tower

namespace Frobenius
export Frobenius.Calculus (avg_eq sqMeasurable_avg avg_smul mean_avg bundle_avg avg_aut avg_perm on_avg avg_flat d2_avg_le dist_avg_le d2_avg_move
  lintegral_avg_le momentLE_avg avg_levels_mem_Icc norm_avg_le height_avg_le le_pair_avg resp_le resp_avg avg_rise d2_avg_unit_sq avg_bessel d2_avg_add_le
  avg_unmarked lipschitz_avg)

end GaussianFoundations.SlidingFunctions.Frobenius
