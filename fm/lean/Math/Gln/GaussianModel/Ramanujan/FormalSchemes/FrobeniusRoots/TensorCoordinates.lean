import Gln.GaussianModel.Ramanujan.FormalSchemes.RankRings.Defs

namespace RamanujanBound.Formal
open TensorProduct
variable {p : ℕ} {R A : Type*} [Ring R] [CommRing A]

variable [CharP A p]

noncomputable def slice (l : R →+ ZMod p) : R ⊗[ℤ] A →ₗ[ℤ] A :=
  lift (LinearMap.mul ℤ A ∘ₗ ((ZMod.castHom dvd_rfl A).toAddMonoidHom.comp l).toIntLinearMap)

@[simp] theorem slice_tmul (l : R →+ ZMod p) (r : R) (a : A) : slice l (r ⊗ₜ[ℤ] a) = ZMod.castHom dvd_rfl A (l r) * a := rfl

variable [Fact p.Prime]

theorem exists_sum_slice (hp : (p : R) = 0) (t : R ⊗[ℤ] A) :
    ∃ (n : ℕ) (b : Fin n → R) (l : Fin n → R →+ ZMod p), ∑ i, b i ⊗ₜ slice (l i) t = t := by
  have _ : Module (ZMod p) R := AddCommGroup.zmodModule fun r => by simp [hp]
  let b := Module.Basis.ofVectorSpace (ZMod p) R
  have : ∀ᶠ s in Filter.atTop, ∑ i ∈ s, b i ⊗ₜ slice (b.coord i).toAddMonoidHom t = t := by
    induction t with
    | add s t a b => filter_upwards [a, b] with _ a b; simp only [map_add, tmul_add, Finset.sum_add_distrib, a, b]
    | tmul r a =>
      filter_upwards [Filter.eventually_ge_atTop (b.repr r).support] with s h
      conv_rhs => rw [← b.linearCombination_repr r, Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ h _ (by simp), sum_tmul]
      refine Finset.sum_congr rfl fun i _ => ?_
      obtain ⟨n, e⟩ := ZMod.intCast_surjective (b.repr r i)
      rw [slice_tmul, LinearMap.toAddMonoidHom_coe, b.coord_apply, ← e, map_intCast, Int.cast_smul_eq_zsmul, smul_tmul, zsmul_eq_mul]
  obtain ⟨s, h⟩ := this.exists
  rw [← Finset.sum_coe_sort, ← s.equivFin.symm.sum_comp] at h
  exact ⟨_, _, _, h⟩

theorem eq_zero_of_slice (hp : (p : R) = 0) {t : R ⊗[ℤ] A} (h : ∀ l : R →+ ZMod p, slice l t = 0) : t = 0 := by
  obtain ⟨n, b, l, e⟩ := exists_sum_slice hp t
  simpa [h] using e.symm

end RamanujanBound.Formal
