import Gln.GaussianModel.RankTwo.Multipliers.Balls.Defs
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Members

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Surf

variable {K L : Ground}

namespace Origin₃
variable (O : Origin₃ K) (z : Centre K L) (B : Ball)

def ham (n : ℕ) : SubsystemClass (Fun L.k) := (z.vanishing (O.prod B.members)).hamming n ⌈B.radius * n⌉₊

def ideal (n : ℕ) : SubsystemClass (Fun L.k) := L.S.complete (O.ham z B n)

def divisor : L.S.SystemClass₂ := limUnder atTop fun n : ℕ => (n : ℝ)⁻¹ • L.S.div (O.ham z B n)

def rest : L.S.SystemClass₂ := z.cl (K.S.cls (O.prod B.members)) - O.divisor z B

def weight : ℝ := ‖(O.divisor K.centre B).2‖ ^ 2

abbrev spot (n : ℕ) := L.S.exact (O.rest z B) (O.ideal z B n)

def error (u : ℕ → ℕ) (X : ℕ → SubsystemClass (Fun L.k)) : ℝ := limUnder (hyperfilter ℕ) fun n => (O.spot z B (u n)).share (X n)

def variation (u : ℕ → ℕ) (X : ℕ → Sys (Fun K.k)) : ℝ := O.error K.centre B u fun n => K.centre.vanishing (X n)

def Proper : Prop := 4 * B.radius < (K.centre.vanishing (O.prod B.members)).share

structure IsGeneric : Prop where
  orthogonal (α) : dot (z.cl α) (O.divisor z B) = 0
  coprime (C : ℝ) : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ X, K.S.Ideal X → ‖K.S.cls X.whole‖ ≤ C * n → ‖L.S.div (O.ideal z B n + z.subsystemClassMap X)‖ ≤ ε * n

structure Small : Prop where
  proper : O.Proper B
  generic {B' : Ball} {K' L : Ground} (f : K.Hom K') (z : Centre K' L) : B ≤ B' → (O.map f).IsGeneric z B'

end Origin₃
end RankTwoForms
