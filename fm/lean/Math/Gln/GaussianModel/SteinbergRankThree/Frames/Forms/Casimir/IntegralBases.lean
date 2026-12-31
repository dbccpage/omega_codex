import Gln.GaussianModel.SteinbergRankThree.Frames.Forms.Casimir.Defs
import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Building.Chamber

noncomputable section
namespace SteinbergRankThree.Casimir
open scoped NNReal MatrixGroups
open Half Finset Module IsUltrametricDist

variable [Datum]

theorem exists_echelon {α : Type} [Fintype α] [DecidableEq α] (R : Submodule ℚ_[ℓ] (α → ℚ_[ℓ])) :
    ∃ A : Echelon α, (∀ i, A.row i ∈ R) ∧ #A.bad + finrank ℚ_[ℓ] R ≤ Fintype.card α := by
  obtain ⟨A, m, least⟩ := (measure fun A : Echelon α => #A.bad).wf.has_min {A | ∀ i, A.row i ∈ R}
    ⟨⟨univ, 0, by simp, fun _ _ => rfl, by simp⟩, fun _ => zero_mem _⟩
  suffices ∀ v ∈ R, (∀ e ∉ A.bad, v e = 0) → v = 0 by
    have k := LinearMap.finrank_le_finrank_of_injective (f := LinearMap.funLeft ℚ_[ℓ] ℚ_[ℓ] (Subtype.val (p := (· ∉ A.bad))) ∘ₗ R.subtype)
      ((injective_iff_map_eq_zero _).2 fun v z => Subtype.ext (this _ v.2 fun e n => congrFun z ⟨e, n⟩))
    have := card_le_univ A.bad
    exact ⟨A, m, by simp at k; omega⟩
  refine fun v hv z => funext fun f => by_contra fun n => ?_
  obtain ⟨i, -, top⟩ := exists_max_image univ (‖v ·‖₊) ⟨f, mem_univ _⟩
  have n : v i ≠ 0 := fun e => n (by simpa [e] using top f)
  refine least ⟨A.bad.erase i, fun k => A.row k + (((if k = i then 1 else 0) - A.row k i) / v i) • v, fun k e => ?_, fun k b => ?_, fun k e g => ?_⟩
    (fun k => add_mem (m k) (R.smul_mem _ hv)) (card_erase_lt_of_mem (by_contra fun g => n (z i g)))
  · refine (nnnorm_add_le_max ..).trans (max_le (A.integral ..) ?_)
    rw [Pi.smul_apply, smul_eq_mul, mul_comm_div, nnnorm_mul, nnnorm_div, sub_eq_add_neg]
    exact mul_le_one' ((nnnorm_add_le_max ..).trans (by split_ifs <;> simp [A.integral])) (div_le_one_of_le₀ (top e (mem_univ _)) zero_le)
  · simp [A.row_bad k (mem_of_mem_erase b), ne_of_mem_erase b]
  · obtain rfl | ne := eq_or_ne e i
    · simp [n]
    · have g : e ∉ A.bad := by simpa [ne] using g
      simp [z e g, A.row_good k e g]

theorem exists_integral_orth (z : Hs) :
    ∃ γ : GL (Fin 3) ℚ_[ℓ], (γ • z).Orth ∧ ‖γ.1.det‖₊ = 1 ∧ (∀ i j, ‖γ i j‖₊ ≤ 1) ∧ ∀ i j, ‖γ⁻¹ i j‖₊ ≤ 1 := by
  let up := Matrix.GeneralLinearGroup.map (n := Fin 3) (PadicInt.Coe.ringHom (p := ℓ))
  let x (m : Matrix (Fin 3) (Fin 3) ℤ_[ℓ]) (i) := z.form fun j => m i j
  have c := z.form.continuous_of_finiteDimensional
  have : CompactSpace (Matrix (Fin 3) (Fin 3) ℤ_[ℓ]) := inferInstanceAs (CompactSpace (_ → _ → _))
  have closed : IsClosed {m : Matrix (Fin 3) (Fin 3) ℤ_[ℓ] | m.det = 1} := isClosed_eq continuous_id.matrix_det continuous_const
  have c (i) : Continuous (x · i) := c.comp (continuous_pi fun j =>
    continuous_subtype_val.comp (by fun_prop : Continuous fun m : Matrix (Fin 3) (Fin 3) ℤ_[ℓ] => m i j))
  obtain ⟨m, det : m.det = 1, least⟩ := closed.isCompact.exists_isMinOn ⟨1, by simp⟩ (continuous_finsetProd univ fun i _ => (c i).nnnorm).continuousOn
  let g := Matrix.SpecialLinearGroup.toGL ⟨m, det⟩
  have pos (i) : 0 < ‖x m i‖₊ := z.row_pos (up g) i
  have one (a : Fin 3 → ℤ_[ℓ]) (i) (e : a i = 1) : ‖x m i‖₊ ≤ ‖∑ j, (a j : ℚ_[ℓ]) • x m j‖₊ := by
    have k := isMinOn_iff.1 least (m.updateRow i (∑ j, a j • m j)) (by simp [Matrix.det_updateRow_sum, e, det])
    rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ _ (mem_univ i)] at k
    refine le_of_mul_le_mul_right (k.trans_eq (congrArg₂ _ (congrArg _ ?_) (prod_congr rfl fun j n => ?_))) (prod_pos fun j _ => pos j)
    · simp only [x, ← map_smul, ← map_sum]; congr 1; ext; simp
    · simp [x, ne_of_mem_erase n]
  have all (a : Fin 3 → ℚ_[ℓ]) (s : Finset _) : ∀ i ∈ s, ‖a i • x m i‖₊ ≤ ‖∑ j ∈ s, a j • x m j‖₊ := by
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

end SteinbergRankThree.Casimir
