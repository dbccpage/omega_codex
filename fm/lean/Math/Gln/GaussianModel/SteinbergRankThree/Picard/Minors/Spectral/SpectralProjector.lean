import Mathlib

namespace SteinbergRankThree.Picard.Minors.Spectral

open Filter Topology Function Polynomial
open scoped InnerProductSpace

def oneSubSmulSqShift {K B : Type} [SMul K B] [Sub B] (T : B → B) (t ε : K) (x : B) : B := x - ε • (T (T x - t • x) - t • (T x - t • x))

theorem tendsto_pow {A : Type} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] {a : A} (h : Nontrivial A → ∀ z ∈ spectrum ℂ a, ‖z‖ < 1) :
    Tendsto (‖a ^ ·‖) atTop (𝓝 0) := by
  obtain _ | o := subsingleton_or_nontrivial A
  · simp [Subsingleton.elim (a ^ (_ : ℕ)) 0]
  obtain ⟨r, p, l, u⟩ := ENNReal.lt_iff_exists_real_btwn.1 (spectrum.spectralRadius_lt_of_forall_lt a (r := 1) (h o))
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ (tendsto_pow_atTop_nhds_zero_of_lt_one p (by simpa using u))
  filter_upwards [(spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius a).eventually_le_const l, eventually_ne_atTop 0] with n l _
  rwa [ENNReal.ofReal_le_ofReal_iff p, one_div, Real.rpow_inv_le_iff_of_pos (by positivity) p (by positivity), Real.rpow_natCast] at l

variable {B H : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {T : B →L[ℂ] B} (c : IsCompactOperator T) {j : B →L[ℂ] H} (i : Injective j) (s : ∀ x y, ⟪j (T x), j y⟫_ℂ = ⟪j x, j (T y)⟫_ℂ)
  {t M : ℝ} (n : t ≠ 0) (p : 0 ≤ M) (l : ∀ x, ‖T x‖ ≤ M * ‖x‖)

noncomputable def rate (M t : ℝ) : ℝ := ((M + |t|) ^ 2)⁻¹

include c i s n p l

theorem exists_decay (h : ∀ x, T x = (t : ℂ) • x → x = 0) : ∃ A : B →L[ℂ] B, ⇑A = oneSubSmulSqShift T (t : ℂ) (rate M t) ∧ Tendsto (‖A ^ ·‖) atTop (𝓝 0) := by
  refine ⟨aeval T (1 - (rate M t : ℂ) • (X - (t : ℂ) • 1) ^ 2 : ℂ[X]), funext fun x => by simp [oneSubSmulSqShift, sq, -Complex.coe_smul], tendsto_pow fun _ => ?_⟩
  rw [spectrum.map_polynomial_aeval]
  rintro _ ⟨z, m, rfl⟩
  obtain ⟨r, rfl, ne, le⟩ : ∃ r : ℝ, z = r ∧ r ≠ t ∧ |r| ≤ M := by
    obtain rfl | o := eq_or_ne z 0
    · exact ⟨0, rfl, n.symm, by simpa⟩
    obtain ⟨x, v⟩ := ((c.hasEigenvalue_iff_mem_spectrum o).2 m).exists_hasEigenvector
    have e : T x = z • x := v.apply_eq_smul
    have k := s x x
    rw [e, map_smul, inner_smul_left, inner_smul_right] at k
    obtain ⟨r, rfl⟩ := Complex.conj_eq_iff_real.1 (mul_right_cancel₀ (inner_self_ne_zero.2 ((map_ne_zero_iff j i).2 v.2)) k)
    exact ⟨r, rfl, fun q => v.2 (h x (q ▸ e)), le_of_mul_le_mul_right (by simpa [e, norm_smul] using l x) (norm_pos_iff.2 v.2)⟩
  have a : 0 < rate M t * (r - t) ^ 2 := by have := sub_ne_zero.2 ne; unfold rate; positivity
  have b : rate M t * (r - t) ^ 2 ≤ 1 := inv_mul_le_one_of_le₀ (by grw [← sq_abs, abs_sub, le]) (sq_nonneg _)
  have : ‖((1 - rate M t * (r - t) ^ 2 : ℝ) : ℂ)‖ < 1 := by rw [Complex.norm_of_nonneg] <;> linarith
  simpa using this

theorem exists_projector : ∃ (N : Submodule ℂ B) (_ : FiniteDimensional ℂ N) (P : B → N),
    ∀ R, TendstoUniformlyOn (fun n => (oneSubSmulSqShift T (t : ℂ) (rate M t))^[n]) (fun x => (P x).1) atTop {x | ‖x‖ ≤ R} := by
  let N := Module.End.eigenspace T.toLinearMap t
  have mem {x} : x ∈ N ↔ T x = (t : ℂ) • x := Module.End.mem_eigenspace_iff
  have fin : FiniteDimensional ℂ N := .of_isCompactOperator_id <| by
    convert (IsCompactOperator.restrict (f := T.toLinearMap) c (V := N) (fun x m => by simpa only [← mem.1 m] using! N.smul_mem t m)
      (T.isClosed_eigenspace _)).smul (t : ℂ)⁻¹ using 1
    ext x
    exact (eq_inv_smul_iff₀ (Complex.ofReal_ne_zero.2 n)).2 (mem.1 x.2).symm
  let K := N.map j.toLinearMap
  let V := Kᗮ.comap j.toLinearMap
  have closed : IsClosed (V : Set B) := K.isClosed_orthogonal.preimage j.continuous
  have : CompleteSpace V := closed.completeSpace_coe
  have k : ∀ x ∈ V, T x ∈ V := by
    rintro x m _ ⟨y, q, rfl⟩
    exact (s y x).symm.trans (m _ ⟨T y, mem.1 q ▸ N.smul_mem _ q, rfl⟩)
  obtain ⟨A, e, z⟩ := exists_decay (T := T.restrict k) (IsCompactOperator.restrict (f := T.toLinearMap) c k closed) (j := j ∘L V.subtypeL)
    (i.comp Subtype.val_injective) (s · ·) n p (l ·) fun x e => Subtype.ext <|
      (map_eq_zero_iff j i).1 (inner_self_eq_zero.1 (x.2 _ ⟨x, mem.2 (congrArg Subtype.val e), rfl⟩))
  obtain ⟨P, m⟩ : ∃ P : B →L[ℂ] N, ∀ x, x - P x ∈ V := by
    refine ⟨(N.equivMapOfInjective j.toLinearMap i).symm.toLinearMap.toContinuousLinearMap ∘L K.orthogonalProjectionOnto ∘L j, fun x => ?_⟩
    rw [Submodule.mem_comap, map_sub]
    convert! K.sub_starProjection_mem_orthogonal (j x) using 2
    exact Submodule.map_equivMapOfInjective_symm_apply j.toLinearMap i ..
  let Q : B →L[ℂ] V := (1 - N.subtypeL ∘L P).codRestrict V m
  have eq (n x) : (oneSubSmulSqShift T (t : ℂ) (rate M t))^[n] x = P x + (A ^ n) (Q x) := by
    induction n with
    | zero => exact (add_sub_cancel ..).symm
    | succ n ih =>
      have (y : B) : T (P x + y) - (t : ℂ) • (P x + y) = T y - (t : ℂ) • y := by rw [map_add, mem.1 (P x).2]; module
      rw [iterate_succ_apply', ih, pow_succ', mul_apply_eq_comp, e, oneSubSmulSqShift, this, add_sub_assoc]; rfl
  refine ⟨N, fin, P, fun R => Metric.tendstoUniformlyOn_iff.2 fun δ q => ?_⟩
  filter_upwards [(z.mul_const (‖Q‖ * R)).eventually_lt_const ((zero_mul _).trans_lt q)] with n small x b
  rw [eq, dist_self_add_right]
  exact ((A ^ n).le_opNorm_of_le (Q.le_opNorm_of_le b)).trans_lt small

end SteinbergRankThree.Picard.Minors.Spectral
