import Gln.Reciprocity.FontaineMazur.Local.Point
import Gln.Reciprocity.FontaineMazur.Ground.Depth

noncomputable section

open MeasureTheory Set Real

namespace FontaineMazurTheory.Local

open Cover

variable {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace}

variable (K) in
structure Gauge where
  len : Pt K → ℝ
  continuous : Continuous len
  len_one : len 1 = 0
  len_inv : ∀ x, len x⁻¹ = len x
  len_mul : ∀ x y, len (x * y) ≤ len x + len y
  len_comm : ∀ x y, len (x * y) = len (y * x)
  abs_u_le : ∀ x, |x.u| ≤ len x

def Gauge.dist (g : Gauge K) (x y : Pt K) : ℝ := g.len (x⁻¹ * y)

def Gauge.ball (g : Gauge K) (x : Pt K) (r : ℝ) : Set (Pt K) := {y | g.dist x y < r}

def Gauge.Lipschitz (g : Gauge K) (A : ℝ) (D : Pt K → ℝ) : Prop := ∀ x y, |D x - D y| ≤ A * g.dist x y

structure IsOff (f : Pt K → ℝ) : Prop where
  nonneg : 0 ≤ f
  continuous : Continuous f
  hasCompactSupport : HasCompactSupport f
  one_notMem : 1 ∉ tsupport f

def Swallows (E f D : Pt K → ℝ) : Prop :=
  ∀ φ ∈ tsupport f, ∀ x ∈ tsupport D, D x + f φ / x.freq < E (φ * x)

structure IsLocalKernel (κ : Measure (Pt K)) : Prop where
  measure_one : κ {1} = 0
  finite : ∀ {C}, IsCompact C → 1 ∉ C → κ C < ⊤
  symm : ∀ {f}, IsOff f → ∫ φ, reflect f φ ∂κ = ∫ φ, f φ ∂κ
  triangle : ∀ (n : ℕ) {E} {f D : ℕ → Pt K → ℝ}, IsOff E → (∀ i, IsOff (f i)) → (∀ i, IsOff (D i)) →
    Antitone f → Monotone D → f (n + 1) = 0 → D 0 = 0 → (∀ i, Swallows E (f i) (D i)) →
    ∃ i ≤ n, ∫ φ, D i φ ∂κ + ∫ φ, f (i + 1) φ ∂κ ≤ ∫ φ, E φ ∂κ

def localSet (κ : Measure (Pt K)) : Set (Pt K) := insert 1 κ.support

variable (Λ K) in
structure Sites where
  Place : Type
  [measureSpace : MeasureSpace Place]
  [sigmaFinite : SigmaFinite (volume : Measure Place)]
  chart : Chart Λ (volume : Measure Place)
  prime : Place → ℕ
  measurable_prime : Measurable prime
  prime_or : ∀ v, prime v = 0 ∨ (prime v).Prime
  volume_prime : ∀ {p : ℕ}, p.Prime → volume {v | prime v = p} = .ofReal (log p)
  primes : PrimeDepths Λ
  chart_prime : ∀ {p : ℕ}, p.Prime → chart ({v | prime v = p}.indicator 1) = primes p
  sheet : Place → K
  measurable_sheet : Measurable sheet
  kernel : Place → Measure (Pt K)
  measurable_kernel : Measurable kernel
  isLocalKernel : ∀ v, IsLocalKernel (kernel v)
  integrable_kernel : ∀ {f}, IsOff f → Integrable fun v => ∫ φ, f φ ∂kernel v

namespace Sites

attribute [instance] measureSpace sigmaFinite

variable (T : Sites K Λ)

def frob (v : T.Place) : Pt K := .frob (T.prime v) (T.sheet v)

def depth (A : Set T.Place) : Λ := T.chart (A.indicator 1)

def total : Measure (Pt K) := volume.bind T.kernel

def green (D : Pt K → ℝ) (x : Pt K) (v : T.Place) : ℝ := x.freq * ∫ φ, D (φ * x) ∂T.kernel v

end Sites

end FontaineMazurTheory.Local
