import Gln.GaussianModel.SteinbergRankThree.Line.Addresses
import Gln.GaussianModel.MaassForms.Curve.Defs
import Gln.GaussianModel.MaassForms.AdicConstants.Defs

noncomputable section
namespace SteinbergRankThree.Line
open GaussianFoundations Maass Adic Filter Topology Polynomial
variable {K : Type} [Field K] [NumberField K] {v : Ideles.Place K} {σ : Scale} {E : Type} [NormedField E] (F : Embedding v E)

open Classical in
def orders (r : ℤ) (N : ℕ) (D : Div v) : K →₀ ℕ :=
  if h : (Function.support fun a => if a ∈ disc v r then ⌊D (addr v a) * N⌋₊ else 0).Finite then .ofSupportFinite _ h else 0

def Embedding.zeros (n : K →₀ ℕ) : E[X] := n.prod fun a j => (X - C (F.pos a)) ^ j

variable (v σ) in
structure IsLevel (m : σ → ℤ) : Prop where
  tendsto : Tendsto m σ.𝒰 atTop
  poly : σ.Poly fun i => Ideles.pnorm v ^ (m i).toNat

variable (v) in
open Classical in
structure Poles (r : σ → ℤ) (w : ℝ) (ι : σ → Type) where
  order : σ → K →₀ ℕ
  coord (i) : ι i ↪ K × ℕ
  mem_range {i a j} : (a, j) ∈ Set.range (coord i) ↔ j < order i a
  bounded : ∃ (K : Set (Away v)) (C : ℕ), IsCompact K ∧ ∀ᶠ i in σ.𝒰, ∀ a, order i a ≠ 0 → a ∈ disc v (r i) ∧ addr v a ∈ K ∧ order i a ≤ C * σ.N i
  even : ∀ ε > 0, ∀ᶠ j : ℕ in atTop, ∀ᶠ i in σ.𝒰, ∀ c ∈ disc v (r i),
    |((order i).filter (· - c ∈ disc v j)).degree / ((Ideles.pnorm v : ℝ) ^ j * σ.N i) - w| ≤ ε

namespace Poles
variable {r : σ → ℤ} {w : ℝ} {ι : σ → Type} (P : Poles v r w ι)

open Classical in
def laurent (i : σ) : Matrix (K × ℕ) (ι i) E := .of fun p u =>
  let a := (P.coord i u).1; let j := (P.coord i u).2; let t := p.2 - P.order i p.1
  if p.2 < P.order i p.1 then if a = p.1 ∧ j + p.2 + 1 = P.order i p.1 then 1 else 0
  else (-1) ^ t * (j + t).choose t * (F.pos p.1 - F.pos a)⁻¹ ^ (j + t + 1)

def jets (D : Div v) (i : σ) : Matrix {p : K × ℕ // p.2 < orders (r i) (σ.N i) D p.1} (ι i) E := (P.laurent F i).submatrix (↑) id

def numerator [∀ i, Fintype (ι i)] (i : σ) : (ι i → E) →ₗ[E] E[X] :=
  Fintype.linearCombination E fun u => F.zeros (P.order i - .single (P.coord i u).1 ((P.coord i u).2 + 1))
end Poles

variable {k : Lin} [Tensor k] [Complete k] (𝒜 : Adic σ E k)

structure IsLine (m : σ → ℤ) (C : Curve k (Shift v) (Away v)) : Prop where
  level : IsLevel v σ m
  frame {r : σ → ℤ} {j : ℤ} {w : ℝ} {ι : σ → Type} [∀ i, Fintype (ι i)] (P : Poles v r w ι) (R : Chart ι) :
    (∀ᶠ i in σ.𝒰, r i = m i + j) → 0 < w → 𝒜.top R ≠ ⊥ →
      ∃ T ∈ C.frames, T.width = w ∧ T.sites = R.sites ∧ ∀ D, T.K D = 𝒜.ker R (Kills (P.jets F D))

end SteinbergRankThree.Line
