import Gln.GaussianModel.RationalPoints.Construction.Fourier.Degree

noncomputable section
namespace GaussianFoundations.Points.Construction.Fourier
open LineBundle
variable {k : Type} [Field k] [Ground k] {X : Type} [Variety k X]

@[fun_prop] theorem morphism_pair {φ ψ : X → M k} (h : Morphism φ) (h' : Morphism ψ) : Morphism fun p => ![φ p, ψ p] :=
  .pi (Fin.forall_fin_two.2 ⟨h, h'⟩)

def twist (n : ℕ) (u : M k) : LineBundle (M k) := (ofMap fun s => n • s - u) / ofMap fun s => n • s

def transform (ξ : LineBundle (M k)) (n : ℕ) (u : M k) : Submodule k (torsion k n → k) := composed (↑) (ξ * twist n u).sec

def row (b : M k) : LineBundle (Fin 2 → M k) →* LineBundle (M k) := pull (![·, b])
def column (a : M k) : LineBundle (Fin 2 → M k) →* LineBundle (M k) := pull (![a, ·])

def P₁ (ξ : LineBundle (Fin 2 → M k)) (n K : ℕ) (p : Fin 2 → M k) : Submodule k (torsion k n × torsion k n → k) :=
  ⨅ b : torsion k n, (transform (row b.1 ξ) n (K • p 0)).comap (.funLeft k k (·, b))

def P₂ (ξ : LineBundle (Fin 2 → M k)) (n K : ℕ) (p : Fin 2 → M k) : Submodule k (torsion k n × torsion k n → k) :=
  familySum₂ fun a => transform (column a.1 ξ) n (K • p 1)

variable {ξ : LineBundle (Fin 2 → M k)} {n K : ℕ} {p : Fin 2 → M k}

@[simp] theorem mem_P₁ {v} : v ∈ P₁ ξ n K p ↔ ∀ b, (fun a => v (a, b)) ∈ transform (row b.1 ξ) n (K • p 0) := Submodule.mem_iInf _
@[simp] theorem mem_P₂ {v} : v ∈ P₂ ξ n K p ↔ ∀ a, (fun b => v (a, b)) ∈ transform (column a.1 ξ) n (K • p 1) := mem_piSubmodule

theorem deg_row {Q} (h : ξ.HasMatrix Q) (b) : (row b ξ).deg = 2 * (Q 0 0).re := (h.deg_line _ ![0, b] ![1, 0] (by simp)).trans (by simp)
theorem deg_column {Q} (h : ξ.HasMatrix Q) (a) : (column a ξ).deg = 2 * (Q 1 1).re := (h.deg_line _ ![a, 0] ![0, 1] (by simp)).trans (by simp)

end GaussianFoundations.Points.Construction.Fourier
