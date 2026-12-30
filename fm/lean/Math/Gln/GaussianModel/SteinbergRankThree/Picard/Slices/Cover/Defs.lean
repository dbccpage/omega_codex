import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Heart.Defs
import Mathlib.Algebra.MvPolynomial.CommRing

noncomputable section

namespace SteinbergRankThree.Picard.Slices
open GaussianFoundations Filter Finset MvPolynomial

variable {κ ι S S' : Type} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] [CommRing S] [CommRing S']

variable (κ S) in
structure Nets where
  sec : (κ → ℕ) → AddSubgroup S
  one_mem : 1 ∈ sec 0
  mul_mem {a b s t} : s ∈ sec a → t ∈ sec b → s * t ∈ sec (a + b)
  ϖ : S
  ϖ_mem : ϖ ∈ sec 0
  n : κ → ℕ
  x (j) : Fin (n j) → S
  x_mem (j c) : x j c ∈ sec (Pi.single j 1)
  generates : ∀ᶠ a in atTop, ∀ j, ∀ s ∈ sec (a + Pi.single j 1), ∃ t : Fin (n j) → S, (∀ c, t c ∈ sec a) ∧
    ∃ r ∈ sec (a + Pi.single j 1), s = ∑ c, x j c * t c + ϖ * r

def HasPair (sec : (κ → ℕ) → AddSubgroup S) {n : κ → ℕ} (x : ∀ j, Fin (n j) → S) (ϖ : S) (D : κ → ℕ) (η : ℝ) (r : (κ → ℕ) → ℝ)
    (Z : Set ((κ → ℕ) × S) := ∅) : Prop :=
  ∃ (E : Graded sec D) (A B : E.Sub), B.obj ≤ A.obj ∧ E.Regular x ∧ (∃ M, E.Kills 0 (ϖ ^ M)) ∧ (∀ s ∈ Z, E.Kills s.1 s.2) ∧
    ∃ u > 0, A.graded.Regular x (u * η) ∧ B.graded.Regular x (u * η) ∧ ∀ a ≤ D, rk (A.obj a) - rk (B.obj a) = u * r a

def pencilDegree (μ : ι × Fin 2 →₀ ℕ) (i : ι) : ℕ := μ (i, 0) + μ (i, 1)

def IsForm (k : ι → ℕ) (f : MvPolynomial (ι × Fin 2) ℤ) : Prop := ∀ μ ∈ f.support, pencilDegree μ = k

structure Nets.Cover (N : Nets κ S) where
  (ι σ : Type)
  [pencils : Fintype ι]
  [decidable : DecidableEq ι]
  [places : Fintype σ]
  [order : LinearOrder σ]
  π : ι → κ
  card_fibre (j) : #{i | π i = j} = N.n j
  line : σ → κ
  place (j) : Fin (N.n j) ↪o σ
  line_place (j c) : line (place j c) = j
  y : σ → S
  y_place (j c) : y (place j c) = N.x j c
  y_cases (c) : y c = 0 ∨ ∃ j i, place j i = c
  z : σ → MvPolynomial (ι × Fin 2) ℤ
  z_form (c) : IsForm (Pi.single (line c) 1 ∘ π) (z c)
  ρ : ι → ℕ
  exists_zero (j) : ∃ i, π i = j ∧ ρ i = 0
  spans {m : κ → ℕ} {j f} : IsForm (ρ + m ∘ π + Pi.single j 1 ∘ π) f →
    ∃ t : σ → MvPolynomial (ι × Fin 2) ℤ, (∀ c, IsForm (ρ + m ∘ π) (t c)) ∧ f = ∑ c with line c = j, z c * t c
  independent : LinearIndependent ℤ fun p : (σ → ℕ) × {β // pencilDegree β = ρ} => (∏ c, z c ^ p.1 c) * monomial p.2.1 1

namespace Nets.Cover

attribute [instance] pencils decidable places order

variable {N : Nets κ S} (X : N.Cover)

def sec (k : X.ι → ℕ) : AddSubgroup (MvPolynomial (X.ι × Fin 2) S) :=
  .closure {f | ∃ a μ, a ∘ X.π + pencilDegree μ = k ∧ ∃ s ∈ N.sec a, monomial μ s = f}

def pencil (i : X.ι) (c : Fin 2) : MvPolynomial (X.ι × Fin 2) S := .X (i, c)

def w (c : X.σ) : MvPolynomial (X.ι × Fin 2) S := C (X.y c) - (X.z c).map (Int.castRingHom S)

def d (c : X.σ) : X.ι → ℕ := Pi.single (X.line c) 1 ∘ X.π

def equations := Set.range fun c => (X.d c, X.w c)

end Nets.Cover

structure Nets.Hom (N : Nets κ S) (R : Pencils ι S') (π : ι → κ) where
  map : (κ → ℕ) → S → S'
  map_mem {a s} : s ∈ N.sec a → map a s ∈ R.sec (a ∘ π)
  map_one : map 0 1 = 1
  map_add {a s t} : s ∈ N.sec a → t ∈ N.sec a → map a (s + t) = map a s + map a t
  map_mul {a b s t} : s ∈ N.sec a → t ∈ N.sec b → map (a + b) (s * t) = map a s * map b t
  map_ϖ : map 0 N.ϖ = R.ϖ
  empty (j) : ∃ e, ∀ μ, pencilDegree μ = e + Pi.single j 1 ∘ π → ∃ t : Fin (N.n j) → S', (∀ c, t c ∈ R.sec e) ∧
    ∏ v, R.x v.1 v.2 ^ μ v = ∑ c, map (Pi.single j 1) (N.x j c) * t c

end SteinbergRankThree.Picard.Slices
