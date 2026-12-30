import Gln.Motives.AbelianVarieties.ClassicalResults.Curves.InAbelianSchemes.Statements

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Cv
open MvPolynomial

theorem lAffineBertini_of (hG : LGenericSmooth) : LAffineBertini := by
  intro K B L ι _ _ _ _ _ _ _ f hf
  have hg (l : L) : ∃ g : ι → B, ∑ j, g j * f l j = 1 :=
    Ideal.mem_span_range_iff_exists_fun.mp (hf l ▸ Submodule.mem_top)
  choose g hg using hg
  have : Algebra.Smooth B (MvPolynomial (L × ι) B) := ⟨inferInstance, inferInstance⟩
  have : Algebra.Smooth K (MvPolynomial (L × ι) B) := .comp K B _
  let F : L → MvPolynomial (L × ι) B := fun l => ∑ k, X (l, k) * C (f l k)
  let x : L × ι → MvPolynomial (L × ι) B := fun a => X a - C (g a.1 a.2) * F a.1
  have hx (l : L) : ∑ j, x (l, j) * C (f l j) = 0 := by
    have h1 : ∑ j, C (g l j) * F l * C (f l j) = F l := by
      calc _ = F l * C (∑ j, g l j * f l j) := by
            rw [map_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by rw [map_mul]; ring
        _ = F l := by rw [hg, map_one, mul_one]
    simp only [x, sub_mul, Finset.sum_sub_distrib, h1]
    exact sub_self _
  obtain ⟨h, h0, hh⟩ := hG K (MvPolynomial (L × ι) B) (L × ι) x
  refine ⟨h, h0, fun c hc χ hχ w => ?_⟩
  let χ' : MvPolynomial (L × ι) B →ₐ[K] K := aevalTower χ c
  have hC (b : B) : χ' (C b) = χ b := aevalTower_C χ c b
  have hX (a : L × ι) : χ' (X a) = c a := aevalTower_X χ c a
  have hF (l : L) : χ' (F l) = 0 := by
    have := hχ l
    simp only [map_sum, map_smul, smul_eq_mul] at this
    simp only [F, map_sum, map_mul, hC, hX, this]
  have hxc (a : L × ι) : χ' (x a) = c a := by simp only [x, map_sub, map_mul, hF, hX, mul_zero, sub_zero]
  obtain ⟨D, hD, hw⟩ := hh χ' (by rwa [show χ' ∘ x = c from funext hxc]) fun a => -(χ (g a.1 a.2) * w a.1)
  have hw' (a : L × ι) : D (x a) = -(χ (g a.1 a.2) * w a.1) := congrFun hw a
  let D' : B →ₗ[K] K := D ∘ₗ (IsScalarTower.toAlgHom K B (MvPolynomial (L × ι) B)).toLinearMap
  have hD' (b : B) : D' b = D (C b) := rfl
  refine ⟨D', fun a b => ?_, fun l => ?_⟩
  · rw [hD', hD', hD', map_mul, hD, hC, hC]
  · have h1 := congrArg D (hx l)
    rw [map_sum, map_zero, Finset.sum_congr rfl fun j _ => hD (x (l, j)) (C (f l j))] at h1
    simp only [hxc, hC, hw', Finset.sum_add_distrib] at h1
    have h2 : ∑ j, χ (f l j) * -(χ (g l j) * w l) = -w l := by
      calc _ = -w l * χ (∑ j, g l j * f l j) := by
            rw [map_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by rw [map_mul]; ring
        _ = -w l := by rw [hg, map_one, mul_one]
    rw [h2] at h1
    simp only [map_sum, map_smul, smul_eq_mul]
    exact add_neg_eq_zero.mp h1

end AbelianMotives.ClassicalResults₂.Cv
