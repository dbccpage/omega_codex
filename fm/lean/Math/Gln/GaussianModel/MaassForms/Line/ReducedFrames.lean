import Gln.GaussianModel.MaassForms.Line.PoleFrames

noncomputable section
namespace Maass.Line
open GaussianFoundations Adic Filter Topology Polynomial
variable {ℓ : ℕ} [Fact ℓ.Prime] {σ : Scale} {E : Type} [NormedField E] [CharZero E] (F : Quadratic ℓ E) {k : Lin} [Tensor k] (𝒜 : Adic σ E k)

variable (σ E) in
structure Coords where
  ι : σ → Type
  [fintype : ∀ i, Fintype (ι i)]
  chart : Chart ι
  poly (i) : (ι i → E) →ₗ[E] E[X]
  injective (i) : Function.Injective (poly i)
attribute [instance] Coords.fintype

def Coords.red (B : Coords σ E) (Y : σ → Submodule E E[X]) : k.Sub Unit := 𝒜.sub B.chart fun i => (Y i).comap (B.poly i)

def multiples (H : E[X]) (d : ℕ) : Submodule E E[X] := degreeLT E d ⊓ (Ideal.span {H}).restrictScalars E

@[simp] theorem mem_multiples {H h : E[X]} {d : ℕ} : h ∈ multiples H d ↔ h.degree < d ∧ H ∣ h := by
  simp [multiples, mem_degreeLT, Ideal.mem_span_singleton]

structure Reduces (B : Coords σ E) (r : σ → ℤ) (mark : σ → Shift ℓ) (d : σ → ℕ) (T : Frame k (Shift ℓ) (Plane ℓ)) : Prop where
  le_range : ∀ᶠ i in σ.𝒰, degreeLT E (d i) ≤ LinearMap.range (B.poly i)
  tendsto : Tendsto (fun i => d i / ((ℓ : ℝ) ^ (2 * r i) * σ.N i)) σ.𝒰 (𝓝 T.width)
  sites : T.sites = B.chart.sites
  K_eq (D) : T.K D = B.red 𝒜 fun i => multiples (F.zeros (orders (r i) (σ.N i) (mark i • D))) (d i)

end Maass.Line
