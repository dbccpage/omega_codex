import Gln.GaussianModel.MaassForms.Variety.IntersectionForm.Main

namespace Maass.Varieties
open GaussianFoundations GaussianFoundations.Galois Filter Topology
open scoped Nat
noncomputable section

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {ι : Type} [Fintype ι] {𝓕 : Varieties Ω ι}
  [Nonempty ι] {α : Type} {s : Finset α} {x : α → 𝓕.Cl}

theorem inter_prod_le (h : ∀ j ∈ s, Nef (x j)) (e : s.card = Fintype.card ι) :
    𝓕.inter (∏ j ∈ s, (x j : 𝓕.Chow)) ≤ (Fintype.card ι)! * ∏ i, ∑ j ∈ s, 𝓕.degree i (x j) := by
  refine (inter_prod_mono h (fun _ _ => Nef.sum h) fun j => Finset.single_le_sum fun j m => (h j m).nonneg).trans ?_
  rw [Finset.prod_const, e, ← div_le_iff₀' (by positivity)]
  simpa only [map_sum, vol] using (Nef.sum h).vol_le

theorem inter_prod_le_mul {a : ι → ℝ} {b : α → ℝ} (h : ∀ j ∈ s, Nef (x j)) (e : s.card = Fintype.card ι) (p : ∀ j ∈ s, 0 < b j)
    (l : ∀ i, ∀ j ∈ s, 𝓕.degree i (x j) ≤ a i * b j) :
    𝓕.inter (∏ j ∈ s, (x j : 𝓕.Chow)) ≤ (Fintype.card ι)! * (Fintype.card ι ^ Fintype.card ι * ∏ i, a i) * ∏ j ∈ s, b j := by
  have n (j m) := (h j m).smul (inv_nonneg.2 (p j m).le)
  have := inter_prod_le n e
  simp only [Cl.coe_smul, Finset.prod_smul, 𝓕.inter.map_smul, Finset.prod_inv_distrib, smul_eq_mul] at this
  rw [← inv_mul_le_iff₀' (Finset.prod_pos p)]
  refine this.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  calc _ ≤ ∏ i, ∑ _ ∈ s, a i := by
        gcongr with i _ j m
        · exact fun i _ => Finset.sum_nonneg fun j m => (n j m).degree_nonneg i
        · simpa [inv_mul_le_iff₀' (p j m)] using l i j m
    _ = _ := by simp [Finset.prod_mul_distrib, e]

end
end Maass.Varieties
