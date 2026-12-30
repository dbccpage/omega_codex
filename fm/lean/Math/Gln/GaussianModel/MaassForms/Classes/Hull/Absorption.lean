import Gln.GaussianModel.MaassForms.Classes.Hull.Boxes

noncomputable section
namespace Maass.Product
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Function

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {ι : Type} [Fintype ι] {V : Product Ω ι} {X : Sys Ω} {a : ι → ℝ} {Λ ε : ℝ}

theorem hull_absorbs (x : X.Over V.const V.field) (p : ∀ i, 0 < a i) (l : 0 ≤ Λ) (e : 0 < ε) :
    ∃ E t, (∀ i, 0 < t i) ∧ Height.IsBox V.height E t ε ε ∧ V.hull (X * ∏ i, E i) a (Λ * ∏ i, t i) ≤ (1 + ε) * ∏ i, t i := by
  obtain ⟨δ, d, small⟩ := (ContinuousAt.eventually_lt (x₀ := (0 : ℝ)) (f := fun δ => (∏ _ : ι, (1 + δ)) * (1 + δ) + ε / 2) (g := fun _ => 1 + ε)
    (by fun_prop) (by fun_prop) (by simpa)).exists_gt
  obtain ⟨t, h, one, big⟩ := ((eventually_hull_le x l d).and ((eventually_ge_atTop 1).and (eventually_ge_atTop fun i => a i / δ))).exists
  have t0 i : 0 < t i := one_pos.trans_le (one i)
  have t1 : 1 ≤ ∏ i, t i := Finset.one_le_prod₀ fun i _ => one i
  have q : 0 ≤ Λ * ∏ i, t i := by positivity
  obtain ⟨E, _, c, -, k⟩ := V.exists_box {(X, Λ * ∏ i, t i)} {a} t0 (half_pos e)
  refine ⟨E, t, t0, isBox_of_isCell (fun i => (c i).mono (by linarith)) e.le, ?_⟩
  have near := (abs_le.1 ((k _ (Finset.mem_singleton_self _) x q).2 a (by simp) p)).2
  have wide := (hull_mono (a := a + t) x q (fun i => by have := (div_le_iff₀ d).1 (big i); dsimp; linarith)
    (le_mul_of_one_le_left q (Finset.one_le_prod₀ fun _ _ => by linarith))).trans
      (hull_mul_le (b := fun _ => 1 + δ) x (fun i => (t0 i).le) q fun _ => le_add_of_nonneg_right d.le)
  grw [h] at wide
  linear_combination near + wide + (∏ i, t i) * small + ε / 2 * t1

end Maass.Product
