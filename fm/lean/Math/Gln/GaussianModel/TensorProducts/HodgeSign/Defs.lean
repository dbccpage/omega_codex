import Gln.GaussianModel.TensorProducts.RingOfClasses

noncomputable section
namespace GaussianTensorProducts
open Grand.Limit

variable {P P' : Type} [Divisors P] [Divisors P'] {ι : Type*} {N c : ℕ} {H D Q : P → ℝ}

def IsSummand (H D Q : P → ℝ) : Prop := IsConvex Q ∧ ∃ R, IsConvex R ∧ (∀ p, Q p + R p ≤ H p) ∧ ∀ p, D p ≠ 0 → Q p + R p = H p

structure Admissible (H D : P → ℝ) (Q : ι → P → ℝ) : Prop where
  nonneg : 0 ≤ D
  dominates : Dominates H D
  summand (i) : IsSummand H D (Q i)

def dominated (H : P → ℝ) (N : ℕ) : Submodule ℂ (Cls P) := .span ℂ (cl '' {u | Dominates H u}) ^ N

def Signed (N c : ℕ) (deg : Cls P →ₗ[ℂ] ℂ) : Prop :=
  ∀ ⦃H : P → ℝ⦄ ⦃ξ : Cls P⦄ ⦃A : Type⦄ [Fintype A] ⦃α : A → ℂ⦄ ⦃D : A → P → ℝ⦄ ⦃Q : A → Fin N → P → ℝ⦄ ⦃w : A → ℝ⦄, (∀ a, 2 ≤ w a) → ∑ a, (w a)⁻¹ ≤ 1 →
    IsConvex H → ξ ∈ dominated H N → (∀ a, Admissible H (D a) (Q a)) → cl H * ξ = ∑ a, α a • (cl (D a) * ∏ i, cl (Q a i)) →
    -∑ a, w a ^ c * ‖α a‖ ^ 2 * (deg (cl (D a) * (∏ i, cl (Q a i)) * cl H ^ (N - 1))).re ≤ (-1) ^ N * (deg (ξ * star ξ)).re

theorem IsSummand.of_convex (q : IsConvex Q) (r : IsConvex fun p => H p - Q p) : IsSummand H D Q := ⟨q, _, r, by simp, by simp⟩

theorem Signed.of_forall {f : ι → Cls P →ₗ[ℂ] ℂ} {deg : Cls P →ₗ[ℂ] ℂ} (h : ∀ t, Signed N c (f t))
    (mean : ∀ x, (∀ t, 0 ≤ (f t x).re) → 0 ≤ (deg x).re) : Signed N c deg := by
  intro H ξ A _ α D Q w two sum cv m ad e
  have key (g : Cls P →ₗ[ℂ] ℂ) (b : ℝ) (w : A → ℝ) (x : A → Cls P) (y) :
      -∑ i, w i * (g (x i)).re ≤ b * (g y).re ↔ 0 ≤ (g ((b : ℂ) • y + ∑ i, (w i : ℂ) • x i)).re := by
    simp [neg_le_iff_add_nonneg]
  exact (key ..).2 (mean _ fun t => (key ..).1 (h t two sum cv m ad e))

theorem Signed.pull {deg : Cls P' →ₗ[ℂ] ℂ} (h : Signed N c deg) {f : P' → P} (k : IsMap f) : Signed N c (deg ∘ₗ k.pull.toLinearMap) := by
  intro H ξ A _ α D Q w two sum cv m ad e
  have le : (dominated H N).map k.pull.toLinearMap ≤ dominated (fun p => H (f p)) N := by
    rw [dominated, Submodule.map_pow, Submodule.map_span]
    refine pow_le_pow_left' (Submodule.span_mono ?_) N
    rintro _ ⟨_, ⟨u, d, rfl⟩, rfl⟩
    exact ⟨_, k.dominates d, by simp⟩
  simpa [k.pull_star] using h (α := α) (D := fun a p => D a (f p)) (Q := fun a i p => Q a i (f p)) two sum (k.convex cv) (le ⟨ξ, m, rfl⟩)
    (fun a => ⟨fun _ => (ad a).1 _, k.dominates (ad a).2, fun i => let ⟨q, _, r, x, y⟩ := (ad a).3 i; ⟨k.convex q, _, k.convex r, fun _ => x _, fun _ => y _⟩⟩)
    (by simpa using congrArg k.pull e)

end GaussianTensorProducts
