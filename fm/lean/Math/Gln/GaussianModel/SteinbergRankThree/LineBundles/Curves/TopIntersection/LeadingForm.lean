import Gln.GaussianModel.SteinbergRankThree.LineBundles.Curves.RegularModules.ConePolynomials

noncomputable section
namespace SteinbergRankThree.Bundles.Curves.RegularModule
open Finset Function
variable {Λ : Type} [AddCommGroup Λ] {N : AddSubmonoid Λ} {n : ℕ} {L L' : AddMonoidAlgebra ℝ Λ →ₗ[ℝ] ℝ}

variable (Λ n) in
def polys : Submodule ℝ (AddMonoidAlgebra ℝ Λ →ₗ[ℝ] ℝ) where
  carrier := {L | ∀ (μ : Fin (n + 1) → Λ) p, L (p * ∏ i, (mono (μ i) - 1)) = 0}
  add_mem' := by simp +contextual
  zero_mem' := by simp
  smul_mem' := by simp +contextual

theorem polys_mul (h : L ∈ polys Λ n) (q) : L ∘ₗ .mulLeft ℝ q ∈ polys Λ n := fun μ p => by simpa [mul_assoc] using h μ (q * p)

theorem polys_const (h : L ∈ polys Λ n) (x) (μ : Fin n → Λ) : L (mono x * ∏ i, (mono (μ i) - 1)) = L (∏ i, (mono (μ i) - 1)) := by
  simpa [Fin.prod_univ_succ, sub_mul, sub_eq_zero] using h (Fin.cons x μ) 1

theorem polys_ext (g : ∀ x, ∃ a ∈ N, x + a ∈ N) (h : L ∈ polys Λ n) (h' : L' ∈ polys Λ n) (o) (e : ∀ a : N, L (mono (o + a.1)) = L' (mono (o + a.1))) :
    L = L' := by
  refine sub_eq_zero.1 (LinearMap.ext (mono_ext fun x => ?_))
  obtain ⟨a, m, k⟩ := g (x - o)
  have := sub_mem h h' (fun _ => a) (mono x)
  rw [← difference_eq, Fintype.sum_eq_single ∅] at this
  · simpa using this
  · intro I i
    obtain ⟨j, i⟩ := Nat.exists_eq_succ_of_ne_zero (mt card_eq_zero.1 i)
    rw [sum_const, i, show x + j.succ • a = o + (x - o + a + j • a) by rw [succ_nsmul]; abel, LinearMap.sub_apply,
      e ⟨_, add_mem k (nsmul_mem m j)⟩, sub_self, mul_zero]

theorem prod_update {_ : DecidableEq (Fin n)} (μ : Fin n → Λ) (i x) :
    ∏ j, (mono (update μ i x j) - 1) = (mono x - 1) * ∏ j ∈ univ \ {i}, (mono (μ j) - 1) := by
  simp only [apply_update (fun _ (x : Λ) => mono x - 1), prod_update_of_mem (mem_univ i)]

def leading : polys Λ n →+ MultilinearMap ℤ (fun _ : Fin n => Λ) ℝ := .mk' (fun L =>
  have e [DecidableEq (Fin n)] (μ : Fin n → Λ) (i x y) : L.1 (∏ j, (mono (update μ i (x + y) j) - 1)) =
      L.1 (∏ j, (mono (update μ i x j) - 1)) + L.1 (∏ j, (mono (update μ i y j) - 1)) := by
    rw [← polys_const L.2 x (update μ i y), ← map_add]; simp only [prod_update, AddChar.map_add_eq_mul]; congr 1; ring
  ⟨fun μ => L.1 (∏ i, (mono (μ i) - 1)), e, fun μ i => map_zsmul (AddMonoidHom.mk' (fun x : Λ => L.1 (∏ j, (mono (update μ i x j) - 1))) (e μ i))⟩) fun _ _ => rfl

theorem leading_apply (L : polys Λ n) (μ) : leading L μ = L.1 (∏ i, (mono (μ i) - 1)) := rfl

end SteinbergRankThree.Bundles.Curves.RegularModule
