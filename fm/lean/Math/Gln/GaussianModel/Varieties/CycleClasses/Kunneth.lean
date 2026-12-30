import Gln.GaussianModel.Varieties.CycleClasses.Duality
import Gln.GaussianModel.Varieties.CycleClasses.OperationLaws

noncomputable section

namespace GaussianVarieties.Λ
open Filter Topology GaussianCohomology GaussianFoundations.Laurent RamanujanBound RamanujanBound.Variety
open scoped GaussianCohomology.ClassSpace GaussianCohomology.CorrespondenceSpace

variable {F R : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] [IsHard (lin R)] [AlgClosed R]
  {X Y : Variety Qbar} {S T : Blocks} [Embedded X S] [Embedded Y T] {γ : Germs F R}

variable (X γ) in
theorem exists_dual : ∃ (n : ℕ) (x x' : Fin n → Λ X γ), (∀ a, ∑ k, dot (x' k) a • x k = a) ∧ ∀ g, LinearMap.trace ℝ _ g = ∑ k, dot (x' k) (g (x k)) := by
  let b := Module.finBasis ℝ (Λ X γ)
  choose x h using fun k => (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := (dot (X := X) (γ := γ)).toLinearMap₁₂) Subspace.dual_finrank_eq.symm).1
    ((injective_iff_map_eq_zero _).2 fun _ z => eq_zero_of_dot (LinearMap.congr_fun z)) (b.coord k)
  replace h (k a) : dot (x k) a = b.repr a k := LinearMap.congr_fun (h k) a
  exact ⟨_, b, x, by simp [h], by simp [h, LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace, LinearMap.toMatrix_apply]⟩

variable {o : ClassSpace Y R} (O : IsOrigin o) (h : ∀ i, T.moving i = false)
include O h

theorem trace_formula (φ : Λ (X.prod X) γ) : trace φ = LinearMap.trace ℝ _ (app φ).toLinearMap -
    LinearMap.trace ℝ (Λ (Y.prod X) γ) (comp φ ∘L comp.flip (frame (Y.prod Y) γ 1 (𝔥 o))).toLinearMap / 2 := by
  have l := lim_const γ (X := Y.prod Y) (S := T.prod T) (Sum.forall.2 ⟨h, h⟩) (𝔥 o)
  refine tendsto_nhds_unique φ.lim.trace (((tendsto_trace (f := fun i => (S.volAt (γ.n i))⁻¹ • (CorrespondenceSpace.app (φ.lift i)).toLinearMap) fun a => φ.lim.app a.lim).sub
    ((tendsto_trace (f := fun i => (S.volAt (γ.n i))⁻¹ • (CorrespondenceSpace.comp (φ.lift i) ∘L CorrespondenceSpace.comp.flip (𝔥 o)).toLinearMap) fun a =>
      (φ.lim.comp (a.lim.comp l)).congr (by simp [Blocks.volAt_fixed h])).div_const 2)).congr fun i => ?_)
  have : LinearMap.trace ℝ _ (appOdd o (φ.lift i)) = LinearMap.trace ℝ (CorrespondenceSpace Y X R) (CorrespondenceSpace.comp (φ.lift i) ∘L CorrespondenceSpace.comp.flip (𝔥 o)).toLinearMap := by
    rw [← LinearMap.trace_restrict_eq_of_forall_mem (oddPart X o) (CorrespondenceSpace.comp (φ.lift i) ∘L CorrespondenceSpace.comp.flip (𝔥 o)).toLinearMap fun u =>
      mem_oddPart.2 (by simp [O.isProj.idem])]
    exact congrArg _ (LinearMap.ext fun u => Subtype.ext (congrArg (CorrespondenceSpace.comp _) (mem_oddPart.1 u.2).symm))
  rw [O.trace_formula, this, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring

theorem trace_of_nilpotent {φ : Λ (X.prod X) γ} {n : ℕ} (z : (comp φ)^[n] (Δ X γ) = 0) : trace φ = 0 := by
  have a (n x) : ((app φ).toLinearMap ^ n) x = app ((comp φ)^[n] (Δ X γ)) x := by induction n <;> simp [-Function.iterate_succ, pow_succ', Function.iterate_succ_apply', *]
  have b (n) (u : Λ (Y.prod X) γ) : ((comp φ).toLinearMap ^ n) u = comp ((comp φ)^[n] (Δ X γ)) u := by
    induction n <;> simp [-Function.iterate_succ, pow_succ', Function.iterate_succ_apply', comp_assoc, *]
  rw [trace_formula O h, (LinearMap.isNilpotent_trace_of_isNilpotent ⟨n, LinearMap.ext (by simp [a, z])⟩).eq_zero,
    (LinearMap.isNilpotent_trace_of_isNilpotent ?_).eq_zero, zero_div, sub_zero]
  exact Commute.isNilpotent_mul_right (x := (comp φ).toLinearMap) (LinearMap.ext fun _ => (comp_assoc ..).symm) ⟨n, LinearMap.ext (by simp [b, z])⟩

variable (X γ) in
theorem exists_Δ_eq : ∃ (m n : ℕ) (x x' : Fin m → Λ X γ) (u : Fin n → Λ (Y.prod X) γ) (v : Fin n → Λ (X.prod Y) γ),
    Δ X γ = ∑ k, box (x k) (x' k) + ∑ k, comp (u k) (comp (frame (Y.prod Y) γ 1 (𝔥 o)) (v k)) := by
  obtain ⟨m, x, x', -, a⟩ := exists_dual X γ
  obtain ⟨n, u, u', -, b⟩ := exists_dual (Y.prod X) γ
  have l := lim_const γ (X := Y.prod Y) (S := T.prod T) (Sum.forall.2 ⟨h, h⟩) (𝔥 o)
  refine ⟨m, n, x, x', fun k => (-2⁻¹ : ℝ) • u' k, fun k => transpose (u k), sub_eq_zero.1 (eq_zero_of_dot fun φ => ?_)⟩
  simp only [map_sub, map_add, map_sum, map_smul, sub_apply, add_apply, sum_apply, smul_apply, Δ_dot, trace_formula O h, a, b, comp_dot', transpose_comp, transpose_transpose,
    l.transpose.unique l fun _ => O.isProj.symm, dot_comm (box _ _) φ, dot_box, dot_comm _ (x' _), ← Finset.smul_sum]
  simp [div_eq_inv_mul, sub_eq_add_neg]

variable (X γ) in
theorem exists_through : ∃ (n : ℕ) (u : Fin n → Λ (Y.prod X) γ) (v : Fin n → Λ (X.prod Y) γ), Δ X γ = ∑ k, comp (u k) (v k) := by
  obtain ⟨m, n, x, x', u, v, e⟩ := exists_Δ_eq X γ O h
  obtain ⟨t, one⟩ : ∃ t : Λ Y γ, dot t t = 1 := have l := lim_const γ h (1 + (2⁻¹ : ℝ) • o)
    ⟨_, tendsto_nhds_unique (l.dot l) (by simp only [O.unit, Blocks.volAt_fixed h, div_one, tendsto_const_nhds])⟩
  exact ⟨m + n, Fin.append (fun k => box t (x' k)) u, Fin.append (fun k => box (x k) t) fun k => comp (frame (Y.prod Y) γ 1 (𝔥 o)) (v k),
    e.trans (by simp [Fin.sum_univ_add, one])⟩

end GaussianVarieties.Λ
