import Gln.GaussianModel.MaassForms.Line.Plane
import Gln.GaussianModel.MaassForms.Curve.Defs
import Gln.GaussianModel.MaassForms.AdicConstants.Defs

noncomputable section
namespace Maass.Line
open GaussianFoundations Adelic Adic Filter Topology Polynomial
variable {ℓ : ℕ} [Fact ℓ.Prime] {σ : Scale} {E : Type} [NormedField E] [CharZero E] (F : Quadratic ℓ E)

open Classical in
def orders (r : ℤ) (N : ℕ) (D : Div ℓ) : (Fin 2 → ℚ) →₀ ℕ :=
  if h : (Function.support fun a => if a ∈ disc ℓ r then ⌊D (addr ℓ a) * N⌋₊ else 0).Finite then .ofSupportFinite _ h else 0

def Quadratic.zeros (n : (Fin 2 → ℚ) →₀ ℕ) : E[X] := n.prod fun a j => (X - C (F.pos a)) ^ j

variable (ℓ σ) in
structure IsLevel (m : σ → ℤ) : Prop where
  tendsto : Tendsto m σ.𝒰 atTop
  poly : σ.Poly fun i => ℓ ^ (m i).toNat

variable (ℓ) in
open Classical in
structure Poles (r : σ → ℤ) (w : ℝ) (ι : σ → Type) where
  order : σ → (Fin 2 → ℚ) →₀ ℕ
  coord (i) : ι i ↪ (Fin 2 → ℚ) × ℕ
  mem_range {i a j} : (a, j) ∈ Set.range (coord i) ↔ j < order i a
  bounded : ∃ (K : Set (Plane ℓ)) (C : ℕ), IsCompact K ∧ ∀ᶠ i in σ.𝒰, ∀ a, order i a ≠ 0 → a ∈ disc ℓ (r i) ∧ addr ℓ a ∈ K ∧ order i a ≤ C * σ.N i
  even : ∀ ε > 0, ∀ᶠ j : ℕ in atTop, ∀ᶠ i in σ.𝒰, ∀ c ∈ disc ℓ (r i),
    |((order i).filter (· - c ∈ disc ℓ j)).degree / ((ℓ : ℝ) ^ (2 * j) * σ.N i) - w| ≤ ε

namespace Poles
variable {r : σ → ℤ} {w : ℝ} {ι : σ → Type} (P : Poles ℓ r w ι)

def laurent (i : σ) : Matrix ((Fin 2 → ℚ) × ℕ) (ι i) E := .of fun p u =>
  let a := (P.coord i u).1; let j := (P.coord i u).2; let t := p.2 - P.order i p.1
  if p.2 < P.order i p.1 then if a = p.1 ∧ j + p.2 + 1 = P.order i p.1 then 1 else 0
  else (-1) ^ t * (j + t).choose t * (F.pos p.1 - F.pos a)⁻¹ ^ (j + t + 1)

def jets (D : Div ℓ) (i : σ) : Matrix {p : (Fin 2 → ℚ) × ℕ // p.2 < orders (r i) (σ.N i) D p.1} (ι i) E := (P.laurent F i).submatrix (↑) id

def numerator [∀ i, Fintype (ι i)] (i : σ) : (ι i → E) →ₗ[E] E[X] :=
  Fintype.linearCombination E fun u => F.zeros (P.order i - .single (P.coord i u).1 ((P.coord i u).2 + 1))
end Poles

variable {k : Lin} [Tensor k] [Complete k] (𝒜 : Adic σ E k)

structure IsLine (m : σ → ℤ) (C : Curve k (Shift ℓ) (Plane ℓ)) : Prop where
  level : IsLevel ℓ σ m
  frame {r : σ → ℤ} {j : ℤ} {w : ℝ} {ι : σ → Type} [∀ i, Fintype (ι i)] (P : Poles ℓ r w ι) (R : Chart ι) :
    (∀ᶠ i in σ.𝒰, r i = m i + j) → 0 < w → 𝒜.top R ≠ ⊥ →
      ∃ T ∈ C.frames, T.width = w ∧ T.sites = R.sites ∧ ∀ D, T.K D = 𝒜.ker R (Kills (P.jets F D))

end Maass.Line
