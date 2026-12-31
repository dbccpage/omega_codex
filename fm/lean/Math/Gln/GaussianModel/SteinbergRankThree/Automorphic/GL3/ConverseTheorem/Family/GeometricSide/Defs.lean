import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Defs

noncomputable section
namespace AutomorphicGLn.Family.GeometricSide₂
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic NumberField MeasureTheory Filter Matrix Module

variable {k : Type} [Field k] [NumberField k] {n r s m : ℕ}

def Small (ρ : ℝ) (x : Adele k) : Prop := IsInt x ∧ ‖x.1‖ ≤ ρ

def vec (x : Fin n → k) (g : G k n) : Fin n → Adele k := (fun i => principal k (x i)) ᵥ* g.1

def shortVecs (ρ : ℝ) (g : G k n) : Set (Fin n → k) := {x | ∀ j, Small ρ (vec x g j)}

def shortSpan (ρ : ℝ) (g : G k n) : Submodule k (Fin n → k) := .span k (shortVecs ρ g)

def lastVec (R : Type) [Zero R] [One R] (n : ℕ) (i : Fin n) : R := if i.1 + 1 = n then 1 else 0

variable (k n) in
def box (X : ℝ) : Set (G k n) := {g | lastVec k n ∈ shortVecs X g ∧ shortSpan X g = ⊤ ∧ X⁻¹ ≤ absDet g}

variable (k n) in
def mirabolicQuotMeasure : Measure (G k n) := quot (global k n ⊓ real k n ⊓ MirabolicSubgroup₄ k n : Subgroup (G k n)) (real k n)

def Within (ρ : ℝ) (w : Fin n → Adele k) : Prop := (∀ j, IsInt (w j)) ∧ √(∑ j, ‖(w j).1‖ ^ 2) ≤ ρ

variable (k n) in
def long (ρ : ℝ) : Set (G k n) := {g | ∀ x : Fin n → ℚ, Within ρ (vec (fun i => (x i : k)) g) → x = 0}

def Near (ρ : ℝ) (S : Submodule ℚ (Fin n → ℚ)) (g : G k n) (x : Fin n → ℚ) : Prop :=
  ∃ y ∈ Submodule.span (Adele k) ((fun x : Fin n → ℚ => vec (fun i => (x i : k)) g) '' S),
    Within ρ (vec (fun i => (x i : k)) g + y)

def core (ℓ : ℕ → ℝ) (g : G k n) : Submodule ℚ (Fin n → ℚ) :=
  sInf {S | ∀ x, Near (ℓ (finrank ℚ S)) S g x → x ∈ S}

def firstSpan (n r : ℕ) : Submodule ℚ (Fin n → ℚ) := Submodule.pi {i | r ≤ i.1} fun _ => ⊥

variable (k) in
def rationalGL₂ : GL (Fin n) ℚ →* G k n := GeneralLinearGroup.map ((principal k).comp (algebraMap ℚ k))

end AutomorphicGLn.Family.GeometricSide₂
