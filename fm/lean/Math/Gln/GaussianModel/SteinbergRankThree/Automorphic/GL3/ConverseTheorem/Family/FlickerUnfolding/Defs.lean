import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Defs

noncomputable section
namespace AutomorphicGLn.Family
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

def lastBasis {R : Type} [Zero R] [One R] (j : Fin n) : R := if j.1 + 1 = n then 1 else 0

def HasRow (γ : G k n) (v : Fin n → k) : Prop := ∀ i j : Fin n, i.1 + 1 = n → γ i j = principal k (v j)

def rowSum (F : G k n → ℂ) (v : Fin n → k) (g : G k n) : ℂ :=
  ∑' c : {c : Cosets (⊤ : Subgroup (G k n)) // HasRow c.out.1 v}, F (c.1.out.1 * g)

def interaction (δ : k) (F : G k n → ℂ) (g : G k n) : ℂ := rowSum F (fun j => δ * lastBasis j) g +
  ∑' b : {b : Fin n → ℚ // b ≠ 0}, rowSum F (fun j => lastBasis j + δ * b.1 j) g

end AutomorphicGLn.Family
