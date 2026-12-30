import Gln.GaussianModel.SteinbergRankThree.Automorphic.GodementJacquet.GlobalEquation.OrderAndDifferent
import Gln.GaussianModel.RankTwo.Automorphic.Measure.Poisson.FourierSeries

noncomputable section

namespace SteinbergRankThree.Analysis.Standard.Whole

open NumberField GaussianFoundations.Ideles Filter Topology ComplexConjugate Matrix
open MeasureTheory hiding integral
open Euler hiding part coords_part
open Statement (Eigenform)
open Automorphic.Tate (psi coe_psi_add)

theorem exists_stabiliser {K : Type} [NormedField K] [IsUltrametricDist K] {M : M3 K} (m : M ∈ whole K) (d : ‖M.det‖ ≠ 1) {u : Kˣ} (e : ‖u.1‖ = 1) :
    ∃ k ∈ compact K, k.det = u ∧ ∃ N : M3 K, (∀ i j, ‖N i j‖ < 1) ∧ (k.1 - 1) * M = (u.1 - 1) • N := by
  obtain ⟨w, a, l⟩ : ∃ w a, ∀ j, ‖(w ᵥ* M) j‖ < ‖w a‖ := by
    by_cases z : M.det = 0
    · obtain ⟨w, n, z⟩ := exists_vecMul_eq_zero_iff.2 z
      exact ⟨w, (Function.ne_iff.1 n).imp fun a n j => by simpa [z] using n⟩
    let g := GeneralLinearGroup.mkOfDetNeZero M z
    obtain ⟨i, a, l⟩ : ∃ i a, 1 < ‖g⁻¹.1 i a‖ := by simpa only [mem_whole, not_forall, not_le] using mt (inv_mem_whole (g := g) m).1 d
    exact ⟨g⁻¹.1 i, a, fun j => (mem_whole.1 (g.inv_mul ▸ one_mem (whole K) : g⁻¹.1 * g.1 ∈ _) i j).trans_lt l⟩
  obtain ⟨i, b⟩ := Finite.exists_max (‖w ·‖)
  have p : 0 < ‖w i‖ := ((norm_nonneg _).trans_lt (l 0)).trans_le (b a)
  let P : M3 K := vecMulVec (Pi.single i (w i)⁻¹) w
  have t : (1 + (u.1 - 1) • P).det = u := by
    rw [← smul_vecMulVec, vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow]; simp [norm_pos_iff.1 p]
  refine ⟨.mkOfDetNeZero _ (t.trans_ne u.ne_zero), mem_compact.2 ⟨add_mem (one_mem _)
    (smul_mem_whole ((ball K).sub_mem e.le (one_mem _)) (mem_whole.2 fun k j => ?_)), (congrArg norm t).trans e⟩, Units.ext t, P * M, fun k j => ?_, by simp⟩
  · by_cases h : k = i <;> simp [P, vecMulVec_apply, h, inv_mul_le_one₀ p, b]
  · rw [vecMulVec_mul]; by_cases h : k = i <;> simp [vecMulVec_apply, h, inv_mul_lt_one₀ p, (l j).trans_le (b a)]

variable [Datum] (f : Eigenform E D) (χ : Global)

abbrev Rest := (parts (placesWithInfinite f.S)).toAddMonoidHom.ker

instance : LocallyCompactSpace (Rest f) := (isClosed_eq (continuous_parts _) continuous_const).locallyCompactSpace
instance : SecondCountableTopology (Rest f) := IsEmbedding.subtypeVal.secondCountableTopology

variable {f} (ν : Measure (Rest f))

def gauss (ξ : AdelicAlgebra) : ℂ := ∫ x, conj (outside f χ x) * psi (trd (x.1 * ξ)) ∂ν

theorem psi_outside {S z} (o : ∀ p ∈ placesWithInfinite S, val p z = 0) (h : ∀ v ∉ S, ‖ev v ((diff S).1 * z)‖ ≤ 1) : psi z = 1 := by
  classical
  have a := arch_eq_of_val fun w => (o _ (inr_mem w)).trans (map_zero _).symm
  rw [← show withArch 0 1 * z = z from Adele.ext (by simp [a]) (by simp)]
  refine Automorphic.Tate.psi_finite_iff.2 (fun v => ?_) _ ⟨norm_le_zero_iff.2 (arch_withArch ..), fun v => by simp⟩
  by_cases k : v ∈ S
  · rw [map_mul, show ev v z = 0 from o (.inl v) (by simpa)]; simp
  · rw [map_mul, ← ev_diff k, ← map_mul]; exact h v k

theorem gauss_add (ξ) {z} (h : (diff f.S).1 • z ∈ order f) : gauss χ ν (ξ + z) = gauss χ ν ξ := integral_congr_ae <| .of_forall fun x => by
  dsimp only
  by_cases m : x.1 ∈ order f
  swap; · rw [outside_eq_zero m, map_zero, zero_mul, zero_mul]
  rw [mul_add, map_add, AddChar.map_add_eq_mul, psi_outside (S := f.S) (z := trd (x.1 * z)) (fun p k => ?_) fun v k => ?_, mul_one]
  · rw [← reducedTrace_adele_component, map_mul, show part p x = 0 from congrFun x.2 ⟨p, k⟩, zero_mul, map_zero]
  · have := norm_trace_le (mem_order.1 (mul_mem m h) v k)
    rwa [trace_mat, mul_smul_comm, map_smul, smul_eq_mul] at this

theorem norm_outside {k} (h : k ∈ core f) : ‖outside f χ k‖ = 1 := norm_outside_le.antisymm <| by
  have := congrArg norm (outside_core_mul (χ := χ) h k⁻¹.1)
  rw [Units.mul_inv, outside_one, norm_one, norm_mul] at this
  exact this.trans_le (mul_le_of_le_one_right (norm_nonneg _) norm_outside_le)

variable [ν.IsAddHaarMeasure]

theorem gauss_core {k} (h : k ∈ core f) (ξ) : gauss χ ν (k * ξ) = outside f χ k * gauss χ ν ξ := by
  have r (x : Rest f) (y : AdelicAlgebra) : x.1 * y ∈ Rest f := (map_mul (parts _) _ _).trans (mul_eq_zero_of_left x.2 _)
  let e : Rest f ≃ₜ+ Rest f :=
    { toFun x := ⟨x * k, r ..⟩
      invFun x := ⟨x * k⁻¹.1, r ..⟩
      left_inv x := by simp
      right_inv x := by simp
      map_add' _ _ := Subtype.ext (add_mul ..)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have := e.isAddHaarMeasure_map ν
  obtain ⟨c, i⟩ : ∃ c : NNReal, ∀ g : AdelicAlgebra → ℂ, ∫ x, g (x * k) ∂ν = c • ∫ x, g x ∂ν := ⟨(ν.map e).addHaarScalarFactor ν, fun g => by
    rw [← integral_smul_nnreal_measure, ← Measure.isAddLeftInvariant_eq_smul]
    exact (e.toHomeomorph.measurableEmbedding.integral_map (g ·)).symm⟩
  by_cases z : ∫ x, ‖outside f χ x‖ ∂ν = 0
  · have o (ξ) : gauss χ ν ξ = 0 := norm_le_zero_iff.1 ((norm_integral_le_integral_norm _).trans (by simp [z]))
    rw [o, o, mul_zero]
  obtain rfl : c = 1 := by simpa [outside_mul_core h, norm_outside χ h, integral_complex_ofReal, NNReal.smul_def, z] using i (‖outside f χ ·‖)
  rw [gauss, gauss, ← (i fun x => conj (outside f χ x) * psi (trd (x * ξ))).trans (one_smul ..), ← integral_const_mul]
  refine congrArg _ (funext fun x => ?_)
  rw [outside_mul_core h, map_mul conj, mul_assoc x.1, ← mul_assoc (outside ..), mul_left_comm (outside ..), Complex.mul_conj', norm_outside χ h]; simp

theorem gauss_far {ξ} (h : (diff f.S * period f χ).1 • ξ ∉ order f) : gauss χ ν ξ = 0 := by
  simp only [mem_order, mem_whole, not_forall] at h
  obtain ⟨v, k, i, j, h⟩ := h
  rw [mat_smul, Matrix.smul_apply, smul_eq_mul, Units.val_mul, map_mul, ev_diff k, mul_assoc, ← Automorphic.Tate.psi_local_iff] at h
  push Not at h
  obtain ⟨u, l, n⟩ := h
  have m := emb_mem f k (m := single j i u) (mem_whole.2 fun a b => by rw [single_apply]; split <;> simp only [l, norm_zero, zero_le_one])
  let z : Rest f := ⟨(period f χ).1 • emb (f.ι v k) (single j i u), by rw [smul_emb]; exact parts_emb _ k _⟩
  have e : trd (z.1 * ξ) = adeleAt v (u * (ev v (period f χ).1 * mat (f.ι v k) ξ i j)) := by
    simp only [z]; rw [smul_emb, emb_mul, reducedTrace_embedding₂, smul_mul_assoc, trace_smul, trace_single_mul, smul_comm]; rfl
  refine eq_zero_of_mul_eq_self_right (b := (psi (trd (z.1 * ξ)) : ℂ)) (e ▸ mt Circle.coe_eq_one.1 n) ?_
  conv_rhs => rw [gauss, ← integral_add_right_eq_self _ z]
  rw [gauss, ← integral_mul_const]; refine congrArg _ (funext fun x => ?_)
  rw [AddSubgroup.coe_add, outside_add f χ _ m, add_mul, map_add, coe_psi_add, mul_assoc]

theorem gauss_singular {ξ v} (m : (diff f.S * period f χ).1 • ξ ∈ order f) (r : v ∈ ramified f χ)
    (s : ‖ev v (reducedNorm₂ ((diff f.S * period f χ).1 • ξ))‖ ≠ 1) : gauss χ ν ξ = 0 := by
  obtain ⟨d, h⟩ := mem_ramified.1 r
  obtain ⟨n, d⟩ := Nat.exists_eq_add_one_of_ne_zero d
  have := mt (depth_le_iff (χ := χ) (v := v) (n := n)).2 (by omega)
  push Not at this
  obtain ⟨u, e, l, c⟩ := this
  obtain ⟨k, o, rfl, N, b, q⟩ := exists_stabiliser (mem_order.1 m v h) (by rwa [det_mat]) e
  have g := gl_mem_far f h o
  refine eq_zero_of_mul_eq_self_left (b := outside f χ (gl (f.ι v h) k)) ?_ ?_
  · rwa [outside_far χ g, det_gl, ← comp_eq, Ne, Circle.coe_eq_one]
  rw [← gauss_core χ ν g.1, gl_mul, gauss_add]
  rw [smul_emb]
  refine emb_mem f h (mem_whole.2 fun i j => (mul_le_iff_le_one_right (norm_ev_pos (v := v) (period f χ))).1 ?_)
  rw [← norm_mul, ← smul_eq_mul, ← Matrix.smul_apply, smul_smul, ← map_mul, mul_comm (period f χ).1, ← mul_smul_comm, ← mat_smul, ← Units.val_mul, q,
    Matrix.smul_apply, norm_smul, norm_period f χ h, d, pow_succ]
  exact mul_le_mul l (norm_lt_one_iff.1 (b i j)) (norm_nonneg _) (by positivity)

theorem exists_core {η} (m : η ∈ order f) (T : Finset (Place E)) (u : ∀ v ∈ T, ‖ev v (reducedNorm₂ η)‖ = 1) :
    ∃ k ∈ core f, ∀ v ∈ T, ∀ h, mat (f.ι v h) k = mat (f.ι v h) η := by
  induction T using Finset.cons_induction with
  | empty => exact ⟨1, one_mem _, by simp⟩
  | cons v T n ih =>
    simp only [Finset.forall_mem_cons] at u ⊢
    obtain ⟨k, c, e⟩ := ih u.2
    by_cases h : v ∈ f.S
    · exact ⟨k, c, fun n => (n h).elim, e⟩
    have d : ‖(mat (f.ι v h) (k⁻¹.1 * η)).det‖ = 1 := by rw [det_mat, map_mul, map_mul, norm_mul, u.1, (mem_core.1 (inv_mem c)).2 v h, one_mul]
    obtain ⟨g, q⟩ := (isUnit_iff_isUnit_det _).2 (norm_ne_zero_iff.1 (d.trans_ne one_ne_zero)).isUnit
    have o := mem_order.1 (mul_mem (mem_core.1 (inv_mem c)).1 m) v h
    rw [← q] at d o
    refine ⟨k * gl (f.ι v h) g, mul_mem c (mem_far.1 (gl_mem_far f h (mem_compact.2 ⟨o, d⟩))).1, fun _ => ?_, fun w t h => ?_⟩
    · rw [Units.val_mul, map_mul, mat_gl, q, ← map_mul, Units.mul_inv_cancel_left]
    · rw [Units.val_mul, map_mul, mat_gl_ne _ _ (ne_of_mem_of_not_mem t n), mul_one, e w t]

theorem exists_gauss : ∃ c, ∀ ξ, gauss χ ν ξ = outside f χ ((diff f.S * period f χ).1 • ξ) * c := by
  refine ⟨gauss χ ν ((diff f.S * period f χ)⁻¹.1 • 1), fun ξ => ?_⟩
  by_cases m : (diff f.S * period f χ).1 • ξ ∈ order f
  swap; · rw [gauss_far χ ν m, outside_eq_zero m, zero_mul]
  by_cases! u : ∃ v ∈ ramified f χ, ‖ev v (reducedNorm₂ ((diff f.S * period f χ).1 • ξ))‖ ≠ 1
  · obtain ⟨v, r, s⟩ := u
    rw [gauss_singular χ ν m r s, outside_eq m, Finset.prod_eq_zero r (dirichlet_eq_zero (mem_ramified.1 r).1 s), zero_mul]
  obtain ⟨k, c, e⟩ := exists_core m _ u
  obtain ⟨z, rfl⟩ : ∃ z, ξ = k * ((diff f.S * period f χ)⁻¹.1 • 1) + z := ⟨_, (add_sub_cancel ..).symm⟩
  have q : (diff f.S * period f χ).1 • (k * ((diff f.S * period f χ)⁻¹.1 • 1) + z) = k + (period f χ).1 • (diff f.S).1 • z := by
    rw [mul_smul_one, smul_add, smul_smul, Units.mul_inv, one_smul, smul_smul, mul_comm]; rfl
  rw [q] at m e ⊢
  suffices o : (diff f.S).1 • z ∈ order f by rw [gauss_add χ ν _ o, gauss_core χ ν c, outside_add f χ _ o]
  generalize (diff f.S).1 • z = y at m e
  refine mem_order.2 fun v h => ?_
  by_cases d : depth v ((Local.prime v).comp χ) = 0
  · simpa only [mem_whole, mat_smul, Matrix.smul_apply, norm_smul, norm_period f χ h, d, pow_zero, one_mul]
      using mem_order.1 ((add_mem_cancel_left (mem_core.1 c).1).1 m) v h
  have := e v (mem_ramified.2 ⟨d, h⟩) h
  rw [map_add, left_eq_add, mat_smul, smul_eq_zero_iff_right (norm_pos_iff.1 (norm_ev_pos _ _))] at this
  exact this ▸ zero_mem _

end SteinbergRankThree.Analysis.Standard.Whole
