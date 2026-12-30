import Gln.GaussianModel.SteinbergForms.Frames.Wronskians.Casimir.Defs

noncomputable section
namespace SteinbergForms.Lam.Casimir
variable {𝔪 : ℕ}
open scoped NNReal MatrixGroups
open SteinbergRankThree.Half Finset Module IsUltrametricDist

variable [SteinbergRankThree.Datum]

theorem exists_integral_orth (z : Hs 𝔪) :
    ∃ γ : GL (Fin (𝔪 + 1)) ℚ_[ℓ], (γ • z).Orth ∧ ‖γ.1.det‖₊ = 1 ∧ (∀ i j, ‖γ i j‖₊ ≤ 1) ∧ ∀ i j, ‖γ⁻¹ i j‖₊ ≤ 1 := by
  let up := Matrix.GeneralLinearGroup.map (n := Fin (𝔪 + 1)) (PadicInt.Coe.ringHom (p := ℓ))
  let x (m : Matrix (Fin (𝔪 + 1)) (Fin (𝔪 + 1)) ℤ_[ℓ]) (i) := z.form fun j => m i j
  have c := z.form.continuous_of_finiteDimensional
  have : CompactSpace (Matrix (Fin (𝔪 + 1)) (Fin (𝔪 + 1)) ℤ_[ℓ]) := inferInstanceAs (CompactSpace (_ → _ → _))
  have closed : IsClosed {m : Matrix (Fin (𝔪 + 1)) (Fin (𝔪 + 1)) ℤ_[ℓ] | m.det = 1} := isClosed_eq continuous_id.matrix_det continuous_const
  have c (i) : Continuous (x · i) := c.comp (continuous_pi fun j =>
    continuous_subtype_val.comp (by fun_prop : Continuous fun m : Matrix (Fin (𝔪 + 1)) (Fin (𝔪 + 1)) ℤ_[ℓ] => m i j))
  obtain ⟨m, det : m.det = 1, least⟩ := closed.isCompact.exists_isMinOn ⟨1, by simp⟩ (continuous_finsetProd univ fun i _ => (c i).nnnorm).continuousOn
  let g := Matrix.SpecialLinearGroup.toGL ⟨m, det⟩
  have pos (i) : 0 < ‖x m i‖₊ := z.row_pos (up g) i
  have one (a : Fin (𝔪 + 1) → ℤ_[ℓ]) (i) (e : a i = 1) : ‖x m i‖₊ ≤ ‖∑ j, (a j : ℚ_[ℓ]) • x m j‖₊ := by
    have k := isMinOn_iff.1 least (m.updateRow i (∑ j, a j • m j)) (by simp [Matrix.det_updateRow_sum, e, det])
    rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ _ (mem_univ i)] at k
    refine le_of_mul_le_mul_right (k.trans_eq (congrArg₂ _ (congrArg _ ?_) (prod_congr rfl fun j n => ?_))) (prod_pos fun j _ => pos j)
    · simp only [x, ← map_smul, ← map_sum]; congr 1; ext; simp
    · simp [x, ne_of_mem_erase n]
  have all (a : Fin (𝔪 + 1) → ℚ_[ℓ]) (s : Finset _) : ∀ i ∈ s, ‖a i • x m i‖₊ ≤ ‖∑ j ∈ s, a j • x m j‖₊ := by
    refine s.induction_on_max_value (‖a ·‖) (by simp) fun i s n top ih => ?_
    have k : ‖a i • x m i‖₊ ≤ ‖∑ j ∈ insert i s, a j • x m j‖₊ := by
      by_cases z : a i = 0
      · simp [z]
      have k := one (fun j => ⟨if j ∈ insert i s then a j / a i else 0, by
        split_ifs with h
        exacts [(norm_div ..).trans_le (div_le_one_of_le₀ (by grind) (norm_nonneg _)), by simp]⟩) i (Subtype.ext (by simp [z]))
      grw [nnnorm_smul, k, ← nnnorm_smul]
      simp only [ite_smul, zero_smul, sum_ite_mem, univ_inter, smul_sum, smul_smul, mul_div_cancel₀ _ z, le_rfl]
    refine (forall_mem_insert ..).2 ⟨k, fun j h => (ih j h).trans ?_⟩
    rw [← neg_add_cancel_left (a i • x m i) (∑ j ∈ s, _), ← sum_insert (f := fun j => a j • x m j) n]
    exact (nnnorm_add_le_max ..).trans (max_le (by rwa [nnnorm_neg]) le_rfl)
  refine ⟨up g, fun a i => ?_, ?_, fun i j => (m i j).2, fun i j => (g⁻¹ i j).2⟩
  · rw [Hs.nnnorm_form_smul, Hs.nnnorm_vec_smul, ← mul_div_assoc, ← nnnorm_smul, Hs.form_vecMul]
    gcongr ?_ / _; exact all a univ i (mem_univ _)
  · exact (congrArg _ (PadicInt.Coe.ringHom.map_det m).symm).trans (by simp [det])

end SteinbergForms.Lam.Casimir
