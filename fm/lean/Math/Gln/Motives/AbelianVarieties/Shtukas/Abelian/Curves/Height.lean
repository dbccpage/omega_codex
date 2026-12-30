import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Curves.Family

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ShtukaTheory.Abelian.Curves
open NumberField Height Filter

theorem exists_field (a b : Qbar) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (φ : K →ₐ[ℚ] Qbar) (x y : K), φ x = a ∧ φ y = b := by
  let K := IntermediateField.adjoin ℚ {a, b}
  have : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin fun a _ => Algebra.IsIntegral.isIntegral a
  exact ⟨K, inferInstance, {}, K.val, ⟨a, IntermediateField.subset_adjoin _ _ (by simp)⟩,
    ⟨b, IntermediateField.subset_adjoin _ _ (by simp)⟩, rfl, rfl⟩

theorem absLogHeight_conj (σ : GalQ) (a : Qbar) : absLogHeight₁ (σ a) = absLogHeight₁ a := by
  obtain ⟨K, _, _, φ, x, -, rfl, -⟩ := exists_field a 0
  exact (absLogHeight_map (σ.toAlgHom.comp φ) x).trans (absLogHeight_map φ x).symm

theorem height_conj {ι : Type} [Fintype ι] (σ : GalQ) (x : ι → Qbar) : height (σ ∘ x) = height x := by
  simp [height, absLogHeight_conj]

theorem absLogHeight_inv (a : Qbar) : absLogHeight₁ a⁻¹ = absLogHeight₁ a := by
  obtain ⟨K, _, _, φ, x, -, rfl, -⟩ := exists_field a 0
  rw [← map_inv₀, absLogHeight_map, absLogHeight_map, logHeight₁_inv]

theorem absLogHeight_mul (a b : Qbar) : absLogHeight₁ (a * b) ≤ absLogHeight₁ a + absLogHeight₁ b := by
  obtain ⟨K, _, _, φ, x, y, rfl, rfl⟩ := exists_field a b
  simp only [← map_mul, absLogHeight_map, ← add_div]
  gcongr
  exact logHeight₁_mul_le x y

theorem absLogHeight_add (a b : Qbar) : absLogHeight₁ (a + b) ≤ 1 + absLogHeight₁ a + absLogHeight₁ b := by
  obtain ⟨K, _, _, φ, x, y, rfl, rfl⟩ := exists_field a b
  have pos : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have := logHeight₁_add_le x y
  rw [totalWeight_eq_finrank] at this
  simp only [← map_add, absLogHeight_map]
  field_simp
  nlinarith [Real.log_two_lt_d9]

theorem absLogHeight_aeval {ι : Type} [Fintype ι] (f : MvPolynomial ι ℚ) :
    ∃ C : ℝ, ∀ x : ι → Qbar, absLogHeight₁ (MvPolynomial.aeval x f) ≤ C * height x := by
  induction f using MvPolynomial.induction_on with
  | C a => exact ⟨absLogHeight₁ (a : Qbar), fun x => by
      simpa using le_mul_of_one_le_right (absLogHeight_nonneg (a : Qbar)) (one_le_height x)⟩
  | add f f' h h' =>
    obtain ⟨C, h⟩ := h
    obtain ⟨C', h'⟩ := h'
    refine ⟨1 + C + C', fun x => ?_⟩
    grw [map_add, absLogHeight_add, h, h']
    linarith [one_le_height x]
  | mul_X f i h =>
    obtain ⟨C, h⟩ := h
    refine ⟨C + 1, fun x => ?_⟩
    have : absLogHeight₁ (x i) ≤ height x := le_add_of_nonneg_of_le zero_le_one <|
      Finset.single_le_sum (fun j _ => absLogHeight_nonneg (x j)) (Finset.mem_univ i)
    grw [map_mul, absLogHeight_mul, h, MvPolynomial.aeval_X]
    linarith

end ShtukaTheory.Abelian.Curves
