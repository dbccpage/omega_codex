import Gln.Reciprocity.RegularWeight.Families.Patching.PowerSeriesFlatness

open scoped TensorProduct

noncomputable section
namespace ChangeOfWeight
namespace ScaledCohomologyLattices

section
variable (R : Type) [CommRing R] [IsNoetherianRing R] (N : Type) [AddCommGroup N] [Module R N]
  [Module.Finite R N]

def psE : PowerSeries R ⊗[R] N ≃ₗ[R] (ℕ → N) :=
  TensorProduct.comm R (PowerSeries R) N ≪≫ₗ PowerSeriesQuotientDimension.psTens R N

theorem powerSeriesTensorEquiv_tmul (P : PowerSeries R) (x : N) (m : ℕ) : psE R N (P ⊗ₜ x) m = PowerSeries.coeff m P • x := by
  simp [psE, PowerSeriesQuotientDimension.psTens_tmul]

theorem powerSeriesTensorEquiv_smul (Q : PowerSeries R) (z : PowerSeries R ⊗[R] N) (m : ℕ) :
    psE R N (Q • z) m = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, PowerSeries.coeff p.1 Q • psE R N z p.2 := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul P x =>
    rw [TensorProduct.smul_tmul', powerSeriesTensorEquiv_tmul, smul_eq_mul, PowerSeries.coeff_mul, Finset.sum_smul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [powerSeriesTensorEquiv_tmul, mul_smul]
  | add z z' hz hz' =>
    rw [smul_add, map_add, Pi.add_apply, hz, hz', map_add, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Pi.add_apply, smul_add]

theorem powerSeriesTensorEquiv_C_smul (c : R) (z : PowerSeries R ⊗[R] N) (m : ℕ) :
    psE R N (PowerSeries.C c • z) m = c • psE R N z m := by
  rw [powerSeriesTensorEquiv_smul, Finset.sum_eq_single (0, m)]
  · simp
  · intro p hp hne
    have h1 : p.1 ≠ 0 := by
      intro h0
      apply hne
      have := Finset.mem_antidiagonal.mp hp
      ext <;> simp_all
    simp [PowerSeries.coeff_C, h1]
  · intro h
    exact absurd (Finset.mem_antidiagonal.mpr (by simp)) h
end

end ScaledCohomologyLattices
end ChangeOfWeight
