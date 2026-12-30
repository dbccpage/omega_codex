import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.RankOneUnits.RankOneMatrixValues
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Bands.PositiveThetaProfile
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Bands.Defs

namespace FormsAsCovers.Graph.Base
open GaussianFoundations Maass Grand Grand.𝔸 Real GraphBandOrders
open scoped SchwartzMap Matrix
noncomputable section

variable {τ : Scale} {L : Lin} [World L] {n : ℕ} {Z : GaussianFoundations.Flow}

def primeProd (W : AllFields τ L) (w : Nat.Primes →₀ ℝ) : Auto L := number W (powers τ w.support (fun p => (p : ℕ)) w)

def IsRadial (f : Euc (Fin n) → ℝ) : Prop := ∀ x y, ‖x‖ = ‖y‖ → f x = f y

structure IsBalanced (F G : 𝓢(Euc (Fin n), ℝ)) : Prop where
  pair : IsPair F G
  radial : IsRadial F
  radial' : IsRadial G
  zero : F 0 = 0
  zero' : G 0 = 0

variable [HasField n]

variable (n) in
def Splits (p : Nat.Primes) : Prop := fdeg n = 1 ∨ (p : ℕ) % 4 = 1

instance : DecidablePred (Splits n) := fun _ => inferInstanceAs (Decidable (_ ∨ _))

def IsSquareFrame (h : GL (Fin n) 𝔸) : Prop := ∀ i : (Fld n)ˣ, i * i = -1 →
  (realGL (h⁻¹ * multGL n i * h)).1 ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧ finiteGL (h⁻¹ * multGL n i * h) ∈ integralGL (Fin n)

def HasProfile (φ : Exponent n) (θ : ℝ → ℝ) : Prop := ∃ (h : GL (Fin n) 𝔸) (F G : 𝓢(Euc (Fin n), ℝ)), IsSquareFrame h ∧ IsBalanced F G ∧ φ.val = h • Test.cell F 0 1 ∧
  ∀ σ, θ σ = theta F (σ + log (absDet h)) (.refl ℝ (Euc (Fin n)))

def Fixes [Arith L] (N : Integers.Cover (thetaCode L) Z) (n : ℕ) [HasField n] (u : Z) : Prop :=
  ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, legField L n X → N.act u X = frob L (Z.pos u) X

end
end FormsAsCovers.Graph.Base
