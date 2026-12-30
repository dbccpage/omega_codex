import Gln.Reciprocity.RegularWeight.RigidGeometry.TateSeries.RestrictedSeries
import Mathlib.Tactic.LinearCombination

namespace ChangeOfWeight.TateRestrictedSeries

variable {A : Type*} [CommRing A] {I : Ideal A} {ι : Type*}

theorem isUnit_of_constantCoeff {f : MvPowerSeries ι A} (hf : f ∈ RestrictedSeriesSubalgebra I ι)
    (hu : IsUnit (MvPowerSeries.constantCoeff f))
    (hI : ∀ j, j ≠ 0 → MvPowerSeries.coeff j f ∈ I) : IsUnit (⟨f, hf⟩ : RestrictedSeriesSubalgebra I ι) := by
  classical
  set v : A := ↑(hu.unit⁻¹) with hv
  have hvu : v * MvPowerSeries.constantCoeff f = 1 := by
    rw [hv]; exact hu.val_inv_mul
  set g : MvPowerSeries ι A := 1 - MvPowerSeries.C v * f with hg
  have hgI : ∀ j, MvPowerSeries.coeff j g ∈ I := by
    intro j
    rw [hg, map_sub, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_one]
    by_cases hj : j = 0
    · rw [if_pos hj, hj, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hvu, sub_self]
      exact zero_mem _
    · rw [if_neg hj, zero_sub]
      exact neg_mem (Ideal.mul_mem_left _ _ (hI j hj))
  have hgR : g ∈ RestrictedSeriesSubalgebra I ι := by
    rw [hg]
    exact Subalgebra.sub_mem _ (Subalgebra.one_mem _)
      (Subalgebra.mul_mem _ (mem_restrictedSeriesSubalgebra.mpr (isRes_C v)) hf)
  have hF : IsUnit f := MvPowerSeries.isUnit_iff_constantCoeff.mpr hu
  set h : MvPowerSeries ι A := ↑(hF.unit⁻¹) with hh
  have hfh : f * h = 1 := hF.mul_val_inv
  clear_value v g h
  have key : ∀ k : ℕ, h = MvPowerSeries.C v * (∑ n ∈ Finset.range k, g ^ n) + g ^ k * h := by
    intro k
    apply hF.mul_left_cancel
    have e : MvPowerSeries.C v * f = 1 - g := by rw [hg]; ring
    have geo := mul_neg_geom_sum g k
    linear_combination (1 - g ^ k) * hfh - (∑ n ∈ Finset.range k, g ^ n) * e - geo
  have hhR : h ∈ RestrictedSeriesSubalgebra I ι := by
    intro k
    have hP : MvPowerSeries.C v * (∑ n ∈ Finset.range k, g ^ n) ∈ RestrictedSeriesSubalgebra I ι :=
      Subalgebra.mul_mem _ (mem_restrictedSeriesSubalgebra.mpr (isRes_C v))
        (Subalgebra.sum_mem _ fun n _ => Subalgebra.pow_mem _ hgR n)
    refine (hP k).subset fun j hj hPj => hj ?_
    show MvPowerSeries.coeff j h ∈ I ^ k
    rw [key k, map_add]
    exact (I ^ k).add_mem hPj (coeff_mul_mem_of_left (coeff_pow_mem hgI k) j)
  exact IsUnit.of_mul_eq_one (⟨h, hhR⟩ : RestrictedSeriesSubalgebra I ι) (Subtype.ext hfh)

end ChangeOfWeight.TateRestrictedSeries
