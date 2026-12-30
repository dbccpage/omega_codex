import Gln.Reciprocity.FontaineMazur.Cover.Divisor.Norm

noncomputable section

open Real

namespace FontaineMazurTheory.Local.Conductor

open Cover

section

variable {K : Type} [Group K] [TopologicalSpace K] [CompactSpace K] {ℓ : K → ℝ} (cont : Continuous ℓ) (nonneg : ∀ k, 0 ≤ ℓ k)
  (one : ℓ 1 = 0) (mul : ∀ a b, ℓ (a * b) ≤ ℓ a + ℓ b)
include cont nonneg one mul

theorem exists_norm_le {A : Type} [NormedRing A] [NormedAlgebra ℝ A] (R : K →* A) (hR : Continuous R) (ker : ∀ k, ℓ k = 0 → R k = 1) :
    ∃ C ≥ 0, ∀ k, ‖R k - 1‖ ≤ C * ℓ k := by
  obtain ⟨r, pos, hr⟩ := (isClosed_le (f := fun _ => (2⁻¹ : ℝ)) (g := fun k => ‖R k - 1‖) continuous_const (by fun_prop)).isCompact.exists_forall_le'
    (a := 0) cont.continuousOn fun k hk => (nonneg k).lt_of_ne' fun z => by norm_num [ker k z] at hk
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn (f := fun k => R k - 1) (by fun_prop)
  have B0 := (norm_nonneg _).trans (hB 1 trivial)
  refine ⟨2 * B / r, by positivity, fun k => ?_⟩
  obtain z | z := (nonneg k).eq_or_lt'
  · simp [z, ker k z]
  have pow (n : ℕ) : ℓ (k ^ n) ≤ n * ℓ k := by
    induction n with
    | zero => simp [one]
    | succ n ih => rw [pow_succ]; push_cast; linarith [mul (k ^ n) k]
  have key : ∀ n ≤ ⌈r / ℓ k⌉₊, ‖R (k ^ n) - 1 - (n : ℝ) • (R k - 1)‖ ≤ n * ‖R k - 1‖ / 2 := fun n hn => by
    induction n with
    | zero => simp
    | succ n ih =>
      have small : ‖R (k ^ n) - 1‖ ≤ 2⁻¹ := le_of_not_ge fun h => ((hr _ h).trans (pow n)).not_gt ((lt_div_iff₀ z).1 (Nat.lt_ceil.1 hn))
      have e : R (k ^ (n + 1)) - 1 - ((n + 1 : ℕ) : ℝ) • (R k - 1) = R (k ^ n) - 1 - (n : ℝ) • (R k - 1) + (R (k ^ n) - 1) * (R k - 1) := by
        rw [pow_succ, map_mul, Nat.cast_succ, add_smul, one_smul, sub_mul, mul_sub, one_mul, mul_one]; abel
      grw [e, norm_add_le, ih (by omega), norm_mul_le, small]
      push_cast; linarith
  have large := (div_le_iff₀ z).1 (Nat.le_ceil (r / ℓ k))
  specialize key _ le_rfl
  generalize ⌈r / ℓ k⌉₊ = n at *
  have tri := norm_le_insert (R (k ^ n) - 1) ((n : ℝ) • (R k - 1))
  rw [norm_smul, Real.norm_natCast] at tri
  have : n * ‖R k - 1‖ ≤ 2 * B := by linarith [hB (k ^ n) trivial]
  rw [div_mul_eq_mul_div, le_div_iff₀ pos]
  nlinarith [norm_nonneg (R k - 1)]

open scoped Matrix.Norms.Operator in
theorem exists_dist_le {n : ℕ} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (Φ : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] X)
    (R : K →* Matrix (Fin n) (Fin n) ℝ) (hR : Continuous R) (ker : ∀ k, ℓ k = 0 → R k = 1) :
    ∃ C ≥ 0, ∀ k, dist (Φ (R k)) (Φ (R 1)) ≤ C * ℓ k := by
  obtain ⟨C, C0, h⟩ := exists_norm_le cont nonneg one mul R hR ker
  obtain ⟨B, B0, hB⟩ := SemilinearMapClass.bound_of_continuous Φ Φ.continuous_of_finiteDimensional
  exact ⟨B * C, by positivity, fun k => by grw [dist_eq_norm, ← map_sub, map_one, hB, h, mul_assoc]⟩

end

section

variable {ι : Type} [Fintype ι] [DecidableEq ι] (a b : Matrix.unitaryGroup ι ℂ)

def flat : EuclideanSpace ℂ (ι × ι) := WithLp.toLp 2 fun i => a.1 i.2 i.1

def unitaryLen : ℝ := dist (flat 1) (flat a)

theorem inner_flat : inner ℂ (flat a) (flat b) = (a⁻¹ * b).1.trace := by
  simp [flat, PiLp.inner_apply, Fintype.sum_prod_type, Matrix.trace, Matrix.mul_apply, mul_comm]

theorem norm_flat_sq : ‖flat a‖ ^ 2 = Fintype.card ι := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), inner_flat, inv_mul_cancel]; simp

theorem dist_flat_sq : dist (flat a) (flat b) ^ 2 = 2 * (Fintype.card ι - (a⁻¹ * b).1.trace.re) := by
  rw [dist_eq_norm, norm_sub_sq (𝕜 := ℂ), norm_flat_sq, norm_flat_sq, inner_flat, RCLike.re_to_complex]; ring

theorem unitaryLen_sq : unitaryLen a ^ 2 = 2 * (Fintype.card ι - a.1.trace.re) := by rw [unitaryLen, dist_flat_sq, inv_one, one_mul]

theorem unitaryLen_nonneg : 0 ≤ unitaryLen a := dist_nonneg

theorem unitaryLen_mul : unitaryLen (a * b) ≤ unitaryLen a + unitaryLen b :=
  (dist_triangle _ (flat a) _).trans_eq (congrArg _ ((sq_eq_sq₀ dist_nonneg (unitaryLen_nonneg b)).1 (by
    rw [dist_flat_sq, unitaryLen_sq, inv_mul_cancel_left])))

theorem unitaryLen_eq_zero : unitaryLen a = 0 ↔ a = 1 :=
  ⟨fun h => by ext i j; exact congrArg (· (j, i)) (dist_eq_zero.1 h).symm, by rintro rfl; exact dist_self _⟩

theorem continuous_unitaryLen : Continuous (unitaryLen (ι := ι)) :=
  continuous_const.dist ((PiLp.continuous_toLp ..).comp (continuous_pi fun _ => continuous_subtype_val.matrix_elem _ _))

theorem norm_trace_le : ‖a.1.trace‖ ≤ Fintype.card ι := by
  have := norm_inner_le_norm (𝕜 := ℂ) (flat 1) (flat a)
  rw [inner_flat, inv_one, one_mul] at this
  nlinarith [norm_flat_sq a, norm_flat_sq (ι := ι) 1, sq_nonneg (‖flat a‖ - ‖flat (ι := ι) 1‖)]

end

theorem exists_second_order {K : Type} [Group K] [SheetGroup K] {D : Pt K → ℝ} (hD : IsTest D) (zero : D 1 = 0) :
    ∃ A, ∀ (x : Pt K), ∀ s ≤ 1, ‖x.coord - Pt.coord (1 : Pt K)‖ ≤ s → ‖x⁻¹.coord - Pt.coord (1 : Pt K)‖ ≤ s →
      -(D x + reflect D x) ≤ A * s ^ 2 := by
  obtain ⟨τ, pos, norm⟩ := hD.exists_normLE
  obtain ⟨-, ℓ, hℓ, taylor⟩ := norm 1
  simp only [one_mul, zero, sub_zero] at taylor
  refine ⟨τ * (SheetGroup.rank K + 6), fun x s s1 hx hy => ?_⟩
  have s0 := (norm_nonneg _).trans hx
  have entry {y : Pt K} (h : ‖y.coord - Pt.coord (1 : Pt K)‖ ≤ s) i j : ‖(SheetGroup.rep y.sheet - SheetGroup.rep (1 : K)) i j‖ ≤ s :=
    (norm_le_pi_norm _ j).trans ((norm_le_pi_norm _ i).trans ((norm_snd_le _).trans h))
  have sum : ‖x.coord - Pt.coord (1 : Pt K) + (x⁻¹.coord - Pt.coord (1 : Pt K))‖ ≤ SheetGroup.rank K * s ^ 2 := by
    refine max_le (by simp [Pt.coord]; positivity) ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_)
    have e : SheetGroup.rep x.sheet - SheetGroup.rep (1 : K) + (SheetGroup.rep x⁻¹.sheet - SheetGroup.rep (1 : K)) =
        -((SheetGroup.rep x.sheet - SheetGroup.rep (1 : K)) * (SheetGroup.rep x⁻¹.sheet - SheetGroup.rep (1 : K))) := by
      simp only [sub_mul, mul_sub, ← map_mul, Pt.inv_sheet, mul_inv_cancel, one_mul, mul_one]; abel
    refine (congrArg (fun M : Matrix _ _ ℝ => ‖M i j‖) e).trans_le ?_
    rw [Matrix.neg_apply, norm_neg, Matrix.mul_apply]
    exact (norm_sum_le_of_le _ fun l _ => norm_mul_le_of_le (entry hx i l) (entry hy l j)).trans (by simp [sq])
  have near {y : Pt K} (h : ‖y.coord - Pt.coord (1 : Pt K)‖ ≤ s) := abs_le.1 ((taylor y).trans (by gcongr : _ ≤ τ * s ^ 2))
  have first := (abs_le.1 (ℓ.le_of_opNorm_le_of_le hℓ sum)).1
  rw [map_add] at first
  have hu : |-x.u| ≤ s := by simpa [Pt.coord] using (norm_fst_le _).trans hx
  have lin := abs_le.1 (ℓ.le_of_opNorm_le_of_le hℓ hy)
  have sq : τ * s ^ 2 ≤ τ * s := mul_le_mul_of_nonneg_left (by nlinarith) pos.le
  have value : ‖D x⁻¹‖ ≤ 2 * τ * s := abs_le.2 ⟨by linarith [(near hy).1, lin.1], by linarith [(near hy).2, lin.2]⟩
  have factor : ‖exp (-x.u) - 1‖ ≤ 2 * s := (abs_exp_sub_one_le (hu.trans s1)).trans (by linarith)
  rw [reflect_apply, Pt.freq, ← exp_neg]
  linarith [(abs_le.1 (norm_mul_le_of_le factor value)).1, (near hx).1, (near hy).1]

end FontaineMazurTheory.Local.Conductor
