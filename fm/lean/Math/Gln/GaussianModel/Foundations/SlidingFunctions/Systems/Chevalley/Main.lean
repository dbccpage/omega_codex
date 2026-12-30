import Gln.GaussianModel.Foundations.SlidingFunctions.Systems.Chevalley.Corlette
import Gln.GaussianModel.Foundations.Statement.Representations

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Chevalley
open Matrix Kronecker

section
variable {ι κ G : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Monoid G] (ρ : G →* Matrix ι ι ℂ) (σ : G →* Matrix κ κ ℂ)

@[simps] def kron : G →* Matrix (ι × κ) (ι × κ) ℂ := ⟨⟨fun g => ρ g ⊗ₖ σ g, by simp⟩, by simp [mul_kronecker_mul]⟩

@[simps] def blocks : G →* Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ := ⟨⟨fun g => fromBlocks (ρ g) 0 0 (σ g), by simp⟩, by simp [fromBlocks_multiply]⟩

def IsCoef (f : G → ℂ) : Prop := ∃ w u, ∀ g, f g = w ⬝ᵥ ρ g *ᵥ u

variable {ρ σ} {f k : G → ℂ}

theorem IsCoef.entry (i j) : IsCoef ρ fun g => ρ g i j := ⟨Pi.single i 1, Pi.single j 1, by simp⟩

theorem IsCoef.zero : IsCoef ρ 0 := ⟨0, 0, by simp⟩

theorem IsCoef.add : IsCoef ρ f → IsCoef σ k → IsCoef (blocks ρ σ) (f + k) := fun ⟨w, u, a⟩ ⟨w', u', b⟩ =>
  ⟨Sum.elim w w', Sum.elim u u', by simp [a, b, fromBlocks_mulVec]⟩

theorem IsCoef.mul : IsCoef ρ f → IsCoef σ k → IsCoef (kron ρ σ) (f * k) := fun ⟨w, u, a⟩ ⟨w', u', b⟩ => by
  have e (w u : ι → ℂ) (w' u' : κ → ℂ) : (w ⬝ᵥ u) * (w' ⬝ᵥ u') = (fun i : ι × κ => w i.1 * w' i.2) ⬝ᵥ fun i => u i.1 * u' i.2 := by
    simp only [dotProduct, Fintype.sum_prod_type, Finset.sum_mul_sum, mul_mul_mul_comm]
  refine ⟨fun i => w i.1 * w' i.2, fun i => u i.1 * u' i.2, fun g => ?_⟩
  rw [Pi.mul_apply, a, b, e]
  exact congrArg _ (funext fun i => e _ _ _ _)

theorem exists_coef (P : ∀ {ι : Type} [Fintype ι] [DecidableEq ι], (G →* Matrix ι ι ℂ) → Prop) (one : P (ι := Unit) 1)
    (two : ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {ρ : G →* Matrix ι ι ℂ} {σ : G →* Matrix κ κ ℂ},
      P ρ → P σ → P (blocks ρ σ) ∧ P (kron ρ σ))
    {X F : Set (G → ℂ)} (x : ∀ f ∈ X, ∃ (m : ℕ) (ρ : G →* Matrix (Fin m) (Fin m) ℂ), P ρ ∧ IsCoef ρ f) (fin : F.Finite)
    (h : F ⊆ Algebra.adjoin ℂ X) : ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (ρ : G →* Matrix ι ι ℂ), P ρ ∧ ∀ f ∈ F, IsCoef ρ f := by
  have a {f} (m : f ∈ Algebra.adjoin ℂ X) : ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (ρ : G →* Matrix ι ι ℂ), P ρ ∧ IsCoef ρ f := by
    refine Algebra.adjoin_induction (fun f m => ?_) (fun c => ⟨_, _, _, _, one, fun _ => c, 1, by simp⟩) ?_ ?_ m
    · obtain ⟨_, ρ, h⟩ := x f m; exact ⟨_, _, _, ρ, h⟩
    · rintro _ _ - - ⟨_, _, _, _, p, a⟩ ⟨_, _, _, _, q, b⟩; exact ⟨_, _, _, _, (two p q).1, a.add b⟩
    · rintro _ _ - - ⟨_, _, _, _, p, a⟩ ⟨_, _, _, _, q, b⟩; exact ⟨_, _, _, _, (two p q).2, a.mul b⟩
  induction F, fin using Set.Finite.induction_on with
  | empty => exact ⟨_, _, _, _, one, by simp⟩
  | insert _ _ ih =>
    rw [Set.insert_subset_iff] at h
    obtain ⟨_, _, _, _, p, a⟩ := a h.1
    obtain ⟨_, _, _, _, q, b⟩ := ih h.2
    exact ⟨_, _, _, _, (two p q).1, Set.forall_mem_insert.2 ⟨by simpa using a.add .zero, fun f m => by simpa using IsCoef.zero.add (b f m)⟩⟩

end

theorem semisimple {G : Type} [Group G] {n : ℕ} (π : G →* Matrix (Fin n) (Fin n) ℂ)
    (h : ∀ i j, (fun g => π g i j) ∈ Algebra.adjoin ℂ
      {x : G → ℂ | ∃ (m : ℕ) (ρ : G →* Matrix (Fin m) (Fin m) ℂ) (a b : Fin m), IsSemisimple ρ ∧ x = fun g => ρ g a b}) : IsSemisimple π := by
  obtain ⟨ι, _, _, τ, t, c⟩ := exists_coef (fun τ => Harmonic τ) .one (fun a b => ⟨a.blocks b, a.kronecker b⟩)
    (by rintro _ ⟨m, ρ, a, b, s, rfl⟩; exact ⟨m, ρ, Semisimple.harmonic s, .entry a b⟩)
    (Set.finite_range fun (i : Fin n × Fin n) g => π g i.1 i.2) (Set.range_subset_iff.2 fun i => h i.1 i.2)
  choose w u e using fun i j => c (fun g => π g i j) ⟨(i, j), rfl⟩
  refine (Harmonic.semisimple (ρ := kron (κ := Fin n × Fin n) τ 1) (t.kronecker .one)).subquotient
    (.pi fun i => ∑ j, ∑ a, w i j a • .proj (a, i, j)) fun v => ⟨fun p => u p.2.1 p.2.2 p.1 * v p.2.2, fun g => funext fun i => ?_⟩
  simp [mulVec, dotProduct, e, Fintype.sum_prod_type (α₁ := ι), one_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]

end GaussianFoundations.SlidingFunctions.Chevalley
