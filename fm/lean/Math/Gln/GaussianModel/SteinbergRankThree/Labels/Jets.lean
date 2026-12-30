import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Taylor

noncomputable section

namespace SteinbergRankThree
open Half

variable [Datum] {P Q : Type} [Leaf P] [Leaf Q]

variable (P) in
def Jet (n : ℕ) : Type := {d : Var P →₀ ℕ // d.degree < n}

instance (n) : Finite (Jet P n) := (Finsupp.finite_of_degree_lt n).to_subtype

instance (n) : Fintype (Jet P n) := .ofFinite _

instance (n) : DecidableEq (Jet P n) := Classical.decEq _

def jetOf (n : ℕ) (z : P) (f : P → Cl) : Jet P n → Cl := fun d => MvPowerSeries.coeff d.1 (taylor z f)

def monomialAt (z : P) (d : Var P →₀ ℕ) (y : P) : Cl := ∏ i, (coord y i - coord z i) ^ d i

def jetMul (n : ℕ) (z : P) (f : P → Cl) : Matrix (Jet P n) (Jet P n) Cl := .of fun d e => jetOf n z (f * monomialAt z e.1) d

def jetPull (n : ℕ) (φ : P → Q) (z : P) : Matrix (Jet P n) (Jet Q n) Cl := .of fun d e => jetOf n z (monomialAt (φ z) e.1 ∘ φ) d

end SteinbergRankThree
