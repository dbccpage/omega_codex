import Gln.GaussianModel.SteinbergRankThree.Coordinates.Counts.MarkedConditions
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Interpolation.Defs
import Gln.GaussianModel.SteinbergRankThree.Adic.Defs

noncomputable section

namespace SteinbergRankThree.Coordinates.Many
open Filter Topology GaussianFoundations Maass Maass.Adic Half Real
open scoped Kronecker

variable [Datum] {σ : Scale} {α ν R : Type} {ι κ : σ → Type}

abbrev Tests (α : Type) (κ ι : σ → Type) (R : Type := Cl) := α → ∀ i, Matrix (κ i) (ι i) R

def AtMost (b : Tests α κ ι) (C : ℝ) : Prop := ∀ᶠ i in σ.𝒰, ∀ a r u, ‖b a i r u‖ ≤ exp (C * σ.N i)

structure Over [∀ i, Fintype (ι i)] (𝕜 : Coef) (b : Tests α κ ι) : Prop where
  poly : σ.Poly fun i => Fintype.card (ι i)
  nonempty : ∀ᶠ i in σ.𝒰, Nonempty (ι i)
  bounded : ∃ C, AtMost b C
  mem : ∀ᶠ i in σ.𝒰, ∀ a r u, b a i r u ∈ 𝕜

def passing [∀ i, Fintype (ι i)] {K : Lin} [Tensor K] [Complete K] [AdicAction σ K] (𝕜 : Coef) (Y : α → K.Sub Unit) (b : Tests α κ ι) : ℝ :=
  portion (adic K 𝕜) (fun a x => Kills (b a) fun i u => (x i u : Cl)) Y .univ

open Classical in
def copies (S : σ → Type) (b : Tests α κ ι) : Tests α (fun i => S i × κ i) fun i => S i × ι i := fun a i => (1 : Matrix (S i) (S i) Cl) ⊗ₖ b a i

def expo [Finite ν] {n : ℕ} (e : ν → Fin n) : ν →₀ ℕ := Finsupp.equivFunOnFinite.symm fun k => e k

def box [Finite ν] (n : σ → ℕ) (b : Tests α κ ι (MvPolynomial ν Cl)) : Tests α (fun i => (ν → Fin (n i)) × κ i) fun i => (ν → Fin (n i)) × ι i :=
  fun a i => .of fun r u => (MvPolynomial.monomial (expo u.1) 1 * b a i r.2 u.2).coeff (expo r.1)

variable [CommRing R] [Algebra ℚ_[ℓ] R]

def monic (z : Fin 3 → R) (m : ℕ) (a : Matrix (Fin 3) (Fin 3) ℚ_[ℓ]) (k : Fin 3 → ℕ) : Pol R :=
  ∏ j, ∏ t ∈ Finset.range (k j), (.X j + .C (∑ l, (a j - node m t) l • z l))

def denominatorInv (z : Fin 3 → Cl) (m : ℕ) (k : Fin 3 → ℕ) : Cl := ∏ j, ∏ t ∈ Finset.range (k j), (dot z (node m (k j) - node m t))⁻¹

abbrev Rows (σ : Scale) (_ : σ) : Type := D × (Fin 3 →₀ ℕ)

open Classical in
def jetTestFamily (z : Fin 3 → R) (m : σ → ℕ) (w : ℝ) (u : ∀ i, Idx m w i → R) (A : α → Addr → ℝ) : Tests α (Rows σ) (Idx m w) R :=
  fun a i => .of fun r k => if r ∈ jetsOf (m i) (σ.N i) (A a) then u i k * (monic z (m i) (matL r.1) fun j => k j).coeff r.2 else 0

def point (z : Fin 3 → Cl) (m : σ → ℕ) (w : ℝ) (A : α → Addr → ℝ) : Tests α (Rows σ) (Idx m w) :=
  jetTestFamily z m w (fun i k => denominatorInv z (m i) fun j => k j) A

def moving [Fintype ν] (z : Fin 3 → Cl) (v : ν → Fin 3 → Cl) (l : Fin 3) : MvPolynomial ν Cl := .C (z l) + ∑ k, .C (v k l) * .X k

def thick [Fintype ν] (z : Fin 3 → Cl) (v : ν → Fin 3 → Cl) (T : ℕ) (m : σ → ℕ) (w : ℝ) (A : α → Addr → ℝ) :=
  box (fun i => T * σ.N i) (jetTestFamily (moving z v) m w (fun i k => .C (denominatorInv z (m i) fun j => k j)) A)

def Window (V : Set Addr) (H : ℝ) (A : α → Addr → ℝ) : Prop := ∀ a u, 0 < A a u → A a u ≤ H ∧ u ∈ V

def seen (g : G) (A : α → Addr → ℝ) (a : α) (u : Addr) : ℝ := A a (u * g.1.1)

end SteinbergRankThree.Coordinates.Many
