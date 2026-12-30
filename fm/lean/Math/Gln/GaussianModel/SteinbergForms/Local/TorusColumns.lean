import Gln.GaussianModel.SteinbergForms.Local.Tube

noncomputable section
namespace SteinbergForms.Local
open SteinbergRankThree SteinbergRankThree.Half Set
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf (Roots)
variable [SteinbergRankThree.Datum] {n : ℕ}

variable (n) in
abbrev Ix (R : Type) := Fin n × Fin n ⊕ R

def columns (R : Type) (U : ℝ → Set (Pt (Fin n))) (s : ℝ) : Set (Pt (Ix n R)) :=
  {x | (∀ j, (fun i => x (.inl (j, i))) ∈ U s) ∧ ∀ j, ‖x (.inr j) 1 - 1‖ ≤ (ℓ : ℝ) ^ (-s)}

def act (b : Matrix (Fin n) (Fin n) ℚ_[ℓ]) : Pt (Fin n) →ₗ[ℚ_[ℓ]] Pt (Fin n) := .pi fun i => ∑ k, b i k • .proj k

theorem act_apply (b : Matrix (Fin n) (Fin n) ℚ_[ℓ]) (x i) : act b x i = ∑ k, b i k • x k := by simp [act]

@[simp] theorem act_one (x : Pt (Fin n)) : act 1 x = x := funext fun i => by simp [act_apply, Matrix.one_apply]

theorem act_mul (a b : Matrix (Fin n) (Fin n) ℚ_[ℓ]) (x) : act (a * b) x = act a (act b x) := funext fun i => by
  simp only [act_apply, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]; exact Finset.sum_comm

def axial (b : Matrix (Fin n) (Fin n) ℚ_[ℓ]) (o : Fin n) (W : ℝ → Set (Roots ℂ_[ℓ])) (s : ℝ) : Set (Pt (Fin n)) :=
  act b '' {x | x o ∈ W s ∧ ∀ i ≠ o, ‖x i 1 - 1‖ ≤ (ℓ : ℝ) ^ (-s)}

def farTube (b : Matrix (Fin n) (Fin n) ℚ_[ℓ]) (o : Fin n) (r : ℝ) : ℝ → Set (Pt (Fin n)) :=
  axial b o fun s => {x | ‖x 1 - 1‖ ≤ (ℓ : ℝ) ^ (-(s / r))}

end SteinbergForms.Local
