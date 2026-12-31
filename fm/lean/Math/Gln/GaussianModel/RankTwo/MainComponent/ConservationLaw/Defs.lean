import Gln.GaussianModel.RankTwo.MainComponent.ConservationLaw.Jets
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Jets.Defs

noncomputable section
namespace RankTwoForms.Component.JetRanks
open GaussianFoundations GaussianFoundations.Galois Maass Planes Lin.Sub ValuedField Filter Finset Polynomial
open Points.Grid hiding Net
open Integers.Orbits (Ordinary)
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {Q : Width τ} {R : (τ → Qbar) → Prop} {K : Lin} [Tensor K] [ValuedField K] {B : Primes τ} {𝒜 : Ordinary Q R K} {M : ℕ}

abbrev Primes.Num (B : Primes τ) : Type := ∀ j, LocalRingAtPrime (B.p j)

def Primes.Apart (B : Primes τ) (x y : B.Num) : Prop := ∀ᶠ j in τ.𝒰, IsUnit (x j - y j)

structure Disc (E : Plane B 𝒜 M) (γ : Type) (ε : ℝ) where
  π : B.Num
  ζ : γ → B.Num
  A : γ → K.Sub Unit

structure Mesh (E : Plane B 𝒜 M) (ρ γ : Type) (n : ℕ) (ε : ℝ) where
  π : B.Num
  y : ρ → B.Num
  x : γ → B.Num
  A : ρ → γ → K.Sub Unit

variable (κ μ : Type) [Finite κ] [Finite μ]

variable (𝒜) in
def tail (i : ℝ) (Y : K.Mod Unit) : K.Mod κ := Y.pow κ ⊓ sub (𝒜.deep κ i)

namespace Disc
variable {E : Plane B 𝒜 M} {γ : Type} {ε : ℝ} (G : Disc E γ ε)

class Good : Prop where
  pos : 0 < ε
  prime : ∀ᶠ j in τ.𝒰, Associated (G.π j) (B.p j : ℕ)
  apart : Pairwise fun c c' => B.Apart (G.ζ c) (G.ζ c')
  off (c) : On E.allᶜ (G.A c)

def cond (c : γ) : K.Sub κ := (E.op fun j => ofOper (· %ₘ (X - C (G.π j * G.ζ c j)) ^ Q.len ε j)).preimage ((G.A c).pow κ)

variable [Fintype γ]

def rel : K.Sub κ := univ.inf (G.cond κ)

def count (N : K.Mod Unit) (i : ℝ) : ℝ := gens (N.pow κ) (tail 𝒜 κ i N ⊔ sub (G.rel κ))

end Disc

namespace Mesh
variable {E : Plane B 𝒜 M} {ρ γ : Type} {n : ℕ} {ε : ℝ} (G : Mesh E ρ γ n ε)

class Good : Prop where
  pos : 0 < ε
  prime : ∀ᶠ j in τ.𝒰, Associated (G.π j) (B.p j : ℕ)
  rows : Pairwise fun r r' => B.Apart (G.y r) (G.y r')
  columns : Pairwise fun c c' => B.Apart (G.x c) (G.x c')
  cross (r c) : B.Apart (G.x c) (G.y r)
  off (r c) : On E.allᶜ (G.A r c)

def ev (r : ρ) : E.Maps κ κ := fun j => JetRanks.ev (G.π j) (G.y r j) (E.var.Q j / n) _ _

def ζ (r : ρ) (c : γ) : B.Num := fun j => Ring.inverse (G.x c j - G.y r j)

abbrev disc (r : ρ) : Disc E γ ε := ⟨G.π, G.ζ r, G.A r⟩

instance [g : G.Good] (r) : (G.disc r).Good := ⟨g.pos, g.prime, fun c c' h => by
  filter_upwards [g.columns h.symm, g.cross r c, g.cross r c'] with j a b d
  simp only [ζ]; rw [Ring.inverse_sub_inverse (by simp [b, d])]; simp [a, b, d], g.off r⟩

def rank (W : ρ → K.Res.Sub μ) (w : ℝ) (s : Finset ρ) : ℝ := exc ((red (E.fst.polys w)).pow μ) (s.inf fun r => (E.res (G.ev μ r)).preimage (W r))

def column (N : K.Mod Unit) (Θ : ℝ) (z : ρ → B.Num) (s : Finset ρ) (c : γ) : K.Mod Unit := s.inf fun r => twist Θ N ⊔ sub (E.fst.zeros (z r) n ⊔ G.A r c)

def window [Fintype γ] (i : ℝ) (r : ρ) : K.Res.Sub μ := 𝒜.res.window μ (red ((G.disc r).rel κ)) i (Nat.card μ)

end Mesh
end RankTwoForms.Component.JetRanks
