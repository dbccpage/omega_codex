import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Basic
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
noncomputable section
namespace SteinbergRankThree.Isogeny
open GaussianFoundations GaussianFoundations.Laurent

@[ext] structure Pt (R : Type*) where
  (x₀ x₁ η : R)

namespace Pt
variable {R S : Type*} [Ring R] [Ring S] (P Q : Pt R)

@[simps] def map (f : R → S) : Pt S := ⟨f P.x₀, f P.x₁, f P.η⟩

def coords : Set R := {P.x₀, P.x₁, P.η}

def Lies (t : R) : Prop := P.η ^ 2 = P.x₀ ^ 4 - 2 * t * P.x₀ ^ 2 * P.x₁ ^ 2 + P.x₁ ^ 4

@[simps] def turn (i : R) : Pt R := ⟨P.x₀, i * P.x₁, P.η⟩

def segre : Matrix (Fin 2) (Fin 2) R :=
  !![P.x₀ ^ 2 * Q.x₀ ^ 2 - P.x₁ ^ 2 * Q.x₁ ^ 2, P.x₀ * P.x₁ * Q.η - P.η * Q.x₀ * Q.x₁;
    P.x₀ * P.x₁ * Q.η + P.η * Q.x₀ * Q.x₁, P.x₁ ^ 2 * Q.x₀ ^ 2 - P.x₀ ^ 2 * Q.x₁ ^ 2]

end Pt

structure Coeffs (R : Type*) where
  (η η' : Fin 3 → R)
  x : Matrix (Fin 2) (Fin 2) R
  y : Matrix (Fin 2) (Fin 2) R

abbrev Poly (R : Type*) [Ring R] (ι : Type) := AddMonoidAlgebra R (ι →₀ ℕ)

namespace Coeffs
variable {R S : Type*} [Ring R] [Ring S] {ι : Type} (u : Coeffs R)

@[simps] def map (f : R → S) : Coeffs S := ⟨f ∘ u.η, f ∘ u.η', u.x.map f, u.y.map f⟩

def entries : Set R := Set.range u.η ∪ Set.range u.η' ∪ Set.range u.x.uncurry ∪ Set.range u.y.uncurry

def source (a b : R) : Pt R := ⟨a, b, u.η 0 * a ^ 2 + u.η 1 * (a * b) + u.η 2 * b ^ 2⟩

def target (a b : R) : Pt R := ⟨u.x 0 0 * a + u.x 1 0 * b, u.x 0 1 * a + u.x 1 1 * b, u.η' 0 * a ^ 2 + u.η' 1 * (a * b) + u.η' 2 * b ^ 2⟩

def generic (j : ι) (f : Bool) : Pt (Poly R ι) :=
  (bif f then target else source) (u.map (AddMonoidAlgebra.single 0)) 1 (.single (.single j 1) 1)

structure IsIsogeny (t : R) : Prop where
  x_mul_y : u.x * u.y = 1
  y_mul_x : u.y * u.x = 1
  commute (f f') : ∀ a ∈ (u.generic () f).coords, ∀ b ∈ (u.generic () f').coords, Commute a b
  source : (u.generic () false).Lies (.single 0 t)
  target : (u.generic () true).Lies 0

end Coeffs

variable {L : Lin} [Ranked L] {ι α β : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [Fintype β]

def opImage (M : Matrix α β (Op L)) : L.Sub α :=
  Classical.epsilon fun X : L.Sub α => ∀ w, w ∈ X ↔ ∃ v : β → L.M, ∀ a, ∑ b, M a b (v b) = w a

def polyRank (M : Matrix α β (Poly (Op L) ι)) (a : ι →₀ ℕ) : ℝ :=
  ⨆ s : Finset (ι →₀ ℕ), rk (opImage fun (p : α × s) (q : β × Finset.Iic a) => (M p.1 q.1 * .single q.2.1 1).coeff p.2.1)

structure Pencil (ι : Type) where
  flavour : Bool
  (a b : ι)
  n : ℕ
  ne : a ≠ b
  even : flavour = false → Even n

def Pencil.form (p : Pencil ι) : Matrix ι ι ℂ :=
  let v : ι → ℂ := Pi.single p.a 1 - Pi.single p.b (Complex.I ^ p.n)
  .vecMulVec (star v) v

def pencils {R : Type*} [Ring R] {m : ℕ} (i : R) (u : ι → Coeffs R) (p : Fin m → Pencil ι) : Matrix (Fin m → Fin 2) (Fin m → Fin 2) (Poly R ι) :=
  fun r c => (List.ofFn fun j => ((u (p j).a).generic (p j).a (p j).flavour).segre
    (((u (p j).b).generic (p j).b (p j).flavour).turn (.single 0 (i ^ (p j).n))) (r j) (c j)).prod

def hilbert {m : ℕ} (p : Fin m → Pencil ι) (a : ι →₀ ℕ) : ℝ := (Matrix.diagonal (fun j => (a j + 1 : ℂ)) + ∑ j, (p j).form).det.re

structure AreCopies (t i : Op L) (u : ι → Coeffs (Op L)) : Prop where
  isIsogeny (j) : (u j).IsIsogeny t
  commute : Pairwise fun j k => ∀ a ∈ (u j).entries, ∀ b ∈ (u k).entries, Commute a b
  sq : i ^ 2 = -1
  central (j) : ∀ a ∈ (u j).entries, Commute t a ∧ Commute i a
  rank_le {m} (p : Fin m → Pencil ι) (a : ι →₀ ℕ) : polyRank (pencils i u p) a ≤ hilbert p a
