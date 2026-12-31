import Gln.GaussianModel.TensorProducts.HodgeSign.Defs
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Bands.DensityTimes
import Gln.GaussianModel.FormsAsCovers.Boundary.TriangularPlaces.Defs
import Gln.GaussianModel.AllRanks.Limit.StandingHypotheses

noncomputable section
namespace GaussianTensorProducts
open Grand Grand.Limit Matrix Finset
export FormsAsCovers.Tube (Stays duration position Twice)
export FormsAsCovers.Graph.GraphBandOrders (densityTime)

section
variable {n : ℕ} {P Q : Type} [Divisors P]

structure IsChains (c : P → Chain n) : Prop where
  unit (φ : Test (Fin n) ℝ) : (fun p => (c p).G φ) ∈ units P
  bound : ∃ k C, ∀ (φ : Test (Fin n) ℝ) p, |(c p).G φ| ≤ C * φ.gauge k * majorant p

def window (c : Chain n) (i : Fin n) : ℝ := duration c + FormsAsCovers.Tube.age c (Pi.single i 1) + FormsAsCovers.Tube.age c.mirror (Pi.single i 1)

def Obeys (c : Chain n) (τ : ℝ → ℝ) : Prop := ∀ g : GL (Fin n) 𝔸, Stays (g⁻¹ • c) → Twice (τ (position g)) (window (g⁻¹ • c))

variable (n) in
def stretch (t : ℝ) : GL (Fin n) ℝ := GeneralLinearGroup.scalar (Fin n) (.mk0 (Real.exp (t / n)) (Real.exp_ne_zero _))

variable (n) in
def dilation (t : ℝ) : GL (Fin n) 𝔸 := Chain.join (stretch n t) 1

variable (n) in
abbrev ratField [NeZero n] : HasField n := ⟨ℚ, n, NeZero.pos n, by simp⟩

variable [Limit.Places n Q]

def lift (c : P → Chain n) (u : Q → ℝ) (p : P) : ℝ := Function.extend Limit.chain u 0 (c p)

variable (Q) in
structure IsFactor (c : P → Chain n) : Prop where
  mem (p : P) : (c p).val ≠ 0 ↔ ∃ q : Q, Limit.chain q = c p
  convex {u : Q → ℝ} : IsConvex u → IsConvex (lift c u)

omit [Divisors P] in
theorem lift_eq {c : P → Chain n} {p q} (e : Limit.chain (q : Q) = c p) (u : Q → ℝ) : lift c u p = u q := by
  rw [lift, ← e, (chain_injective Q).extend_apply]

end

class Factors (I : outParam Type) (n : outParam (I → ℕ)) (P : Type) extends Divisors P where
  two_le (P) (i : I) : 2 ≤ n i
  chain (i : I) : P → Chain (n i)
  det : P → Chain 1
  chains (P) (i : I) : IsChains (chain i)
  dets (P) : IsChains det
  anomaly (i : I) (p : P) : (chain i p).anomaly = (det p).anomaly
  anomaly' (i : I) (p : P) : (chain i p).mirror.anomaly = (det p).mirror.anomaly
  whole (i : I) (p : P) : FormsAsCovers.Boundary.Bars.Whole (chain i p)
  obeys (i : I) {p : P} {q : ℕ} : 0 < (det p).zp q → Obeys (chain i p) (densityTime (det p))
  flow : ℝ → P → P
  flow_zero (p : P) : flow 0 p = p
  flow_flow (s t : ℝ) (p : P) : flow s (flow t p) = flow (s + t) p
  chain_flow (i : I) (t : ℝ) (p : P) : chain i (flow t p) = dilation (n i) t • chain i p
  det_flow (t : ℝ) (p : P) : det (flow t p) = dilation 1 t • det p
  isMap_flow (P) (t : ℝ) : IsMap (flow t)
  majorant_flow (P) : ∃ C, ∀ t p, majorant (flow t p) ≤ C * Real.exp (C * |t|) * majorant p

export Factors (two_le chain det chains dets flow flow_zero flow_flow chain_flow det_flow isMap_flow majorant_flow)

variable {I P : Type} {n : I → ℕ}

def half [Fintype I] (n : I → ℕ) : ℕ := 1 + ∑ i, (n i - 1)

section
variable [Factors I n P]

abbrev z (p : P) : ℝ := (det p).z
abbrev z' (p : P) : ℝ := (det p).mirror.z
abbrev zp (q : ℕ) (p : P) : ℝ := (det p).zp q
abbrev zp' (q : ℕ) (p : P) : ℝ := (det p).mirror.zp q
abbrev tau (p : P) (σ : ℝ) : ℝ := densityTime (det p) σ

@[simp] theorem chain_z (i) (p : P) : (chain i p).z = z p := by simp only [Chain.z, Factors.anomaly]
@[simp] theorem chain_z' (i) (p : P) : (chain i p).mirror.z = z' p := by simp only [Chain.z, Factors.anomaly']
@[simp] theorem chain_fibreAt (i) (p : P) (q) : (chain i p).zp q = zp q p := by simp only [Chain.zp, Factors.anomaly]
@[simp] theorem chain_zp' (i) (p : P) (q) : (chain i p).mirror.zp q = zp' q p := by simp only [Chain.zp, Factors.anomaly']

variable (P) in
include P in
theorem Factors.neZero (i) : NeZero (n i) := ⟨by have := two_le P i; omega⟩

open Classical in
structure Projection [Fintype I] (deg : Cls P →ₗ[ℂ] ℂ) where
  B : Type
  [places : Limit.Places 1 B]
  Q : I → Type
  [setting : ∀ i, @Limit.Setting (n i) (@ratField _ (Factors.neZero P i)) (Q i)]
  base : IsFactor B (det (P := P))
  factor (i) : letI := @ratField _ (Factors.neZero P i); IsFactor (Q i) (chain (P := P) i)
  height : (B → ℝ) → ℂ
  height_ne : height Limit.z' ≠ 0
  fibre (i) : letI := @ratField _ (Factors.neZero P i)
    ∃ H : Q i → ℝ, IsConvex H ∧ num (cls (Limit.z (P := Q i)) * cls (Limit.z' (P := Q i)) * cls H ^ (2 * (n i - 1))) ≠ 0
  eq {A : B → ℝ} {v : ∀ i, Fin (2 * (n i - 1)) → Q i → ℝ} : IsDivisor A → (∀ i a, IsDivisor (v i a)) →
    letI := fun i => @ratField _ (Factors.neZero P i)
    deg (cl z * cl (lift det A) * ∏ i, ∏ a, cl (lift (chain i) (v i a))) =
      height A * ∏ i, num (cls (Limit.z (P := Q i)) * cls (Limit.z' (P := Q i)) * ∏ a, cls (v i a))
  single {j} {u : Fin (2 * n j) → Q j → ℝ} {v : ∀ i, Fin (2 * (n i - 1)) → Q i → ℝ} : (∀ a, IsDivisor (u a)) → (∀ i a, IsDivisor (v i a)) →
    letI := fun i => @ratField _ (Factors.neZero P i)
    deg ((∏ a, cl (lift (chain j) (u a))) * ∏ i ∈ univ.erase j, ∏ a, cl (lift (chain i) (v i a))) =
      height Limit.z' * num (∏ a, cls (u a)) * ∏ i ∈ univ.erase j, num (cls (Limit.z (P := Q i)) * cls (Limit.z' (P := Q i)) * ∏ a, cls (v i a))

attribute [instance] Projection.places Projection.setting

end

class Setting (I : outParam Type) (n : outParam (I → ℕ)) [Fintype I] (P : Type) extends Factors I n P where
  deg : Cls P →ₗ[ℂ] ℂ
  deg_star (x : Cls P) : deg (star x) = star (deg x)
  graded {k : ℕ} {x : Cls P} : x ∈ grade P k → k ≠ 2 * half n → deg x = 0
  nonneg {k : ℕ} {D : P → ℝ} {H : Fin k → P → ℝ} : IsDivisor D → 0 ≤ D → (∀ a, IsConvex (H a)) → 0 ≤ (deg (cl D * ∏ a, cl (H a))).re
  nonneg_convex {k : ℕ} {H : Fin k → P → ℝ} : (∀ a, IsConvex (H a)) → 0 ≤ (deg (∏ a, cl (H a))).re
  signed (P) : ∃ c, Signed (half n) c deg
  deg_flow (t : ℝ) {k : ℕ} {x : Cls P} : x ∈ grade P k → deg ((isMap_flow t).pull x) = Real.exp (-(half n * t)) * deg x
  projection (P) : Nonempty (Projection deg)

export Setting (deg deg_star deg_flow)

end GaussianTensorProducts
