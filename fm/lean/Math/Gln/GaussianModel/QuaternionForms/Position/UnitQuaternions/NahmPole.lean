import Gln.GaussianModel.QuaternionForms.Position.UnitQuaternions.EulerAngles

noncomputable section
namespace QuaternionForms.Spin
open Quaternion NormedSpace
open GaussianFoundations.Lie.S3 (sum_sq inv_eq)

theorem exp_unit {u : S3} (z : u.1.re = 0) (θ : ℝ) : exp (θ • u.1) = θ.cos • 1 + θ.sin • u.1 := by
  rw [exp_of_re_eq_zero _ (by simp [z]), norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs, Real.cos_abs, smul_smul]
  congr 1; · ext <;> simp
  obtain rfl | n := eq_or_ne θ 0; · simp
  obtain h | h := abs_choice θ <;> simp [h, n, neg_div_neg_eq]

theorem exists_perp (x y : ℍ) : ∃ m : S3, m.1.re = 0 ∧ (x * m.1).re = 0 ∧ (y * m.1).re = 0 := by
  let r : ℍ →ₗ[ℝ] ℝ := ⟨⟨(·.re), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  obtain ⟨v, k, n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := r.prod ((r ∘ₗ .mulLeft ℝ x).prod (r ∘ₗ .mulLeft ℝ y))) (by simp [finrank_eq_four]))
  obtain ⟨t, m, rfl, -⟩ := GaussianFoundations.Lie.S3.polar v
  have := LinearMap.mem_ker.1 ((Submodule.smul_mem_iff _ (left_ne_zero_of_smul n)).1 k)
  exact ⟨m, congr($this.1), congr($this.2.1), congr($this.2.2)⟩

theorem exists_log {q m : S3} (z : m.1.re = 0) (h : (q.1 * m.1).re = 0) : ∃ x : ℍ, (x.re = 0 ∧ ‖x‖ ≤ Real.pi) ∧ (x * m.1).re = 0 ∧ exp x = q.1 := by
  obtain ⟨s, u, k, hu, p⟩ : ∃ (s : ℝ) (u : S3), q.1.im = s • u.1 ∧ u.1.re = 0 ∧ (u.1 * m.1).re = 0 := by
    obtain ⟨s, u, k, hu⟩ := GaussianFoundations.Lie.S3.polar q.1.im
    obtain rfl | n := eq_or_ne s 0
    · obtain ⟨v, a, b, -⟩ := exists_perp m.1 0
      exact ⟨0, v, by simpa using k, a, by simp at b ⊢; linarith⟩
    · refine ⟨s, u, k, hu rfl, (mul_eq_zero_iff_left n).1 ?_⟩
      have := congr(($k * m.1).re)
      simp [z, -mul_eq_zero] at this h ⊢; linarith
  obtain ⟨θ, l, c, rfl⟩ := exists_cos_sin (x := q.1.re) (y := s) (by have := sum_sq q; have := sum_sq u; simp [Quaternion.ext_iff] at k; grind)
  refine ⟨θ • u.1, by simpa [hu, norm_smul], by rw [smul_mul_assoc, re_smul, p, smul_zero], ?_⟩
  rw [exp_unit hu, ← k, ← c]; ext <;> simp

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

section
variable [NormedAlgebra ℚ A] {L : ℍ →L[ℝ] A} (lie : ∀ x y, L (x * y - y * x) = L x * L y - L y * L x)
include lie

theorem exp_adjoint {x y z : ℍ} (h : exp x * y = z * exp x) : exp (L x) * exp (L y) = exp (L z) * exp (L x) := by
  let := NormedAlgebra.restrictScalars ℚ ℝ ℍ
  have d (t : ℝ) : HasDerivAt (fun t : ℝ => exp (t • -L x) * L (exp (t • x) * y * exp (t • -x)) * exp (t • L x)) 0 t := by
    have k := L.hasFDerivAt.comp_hasDerivAt t (((hasDerivAt_exp_smul_const' x t).mul_const y).mul (hasDerivAt_exp_smul_const (-x) t))
    refine (((hasDerivAt_exp_smul_const (-L x) t).mul k).mul (hasDerivAt_exp_smul_const' (L x) t)).congr_deriv ?_
    simp only [Pi.mul_apply, Function.comp_apply]
    rw [show ∀ a b : ℍ, x * a * y * b + a * y * (b * -x) = x * (a * y * b) - a * y * b * x by intros; noncomm_ring, lie]
    noncomm_ring
  have := is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt) (fun t => (d t).deriv) 0 1
  simp only [one_smul, zero_smul, exp_zero, one_mul, mul_one] at this
  rw [h, mul_assoc z, ← exp_add_of_commute (Commute.refl x).neg_right] at this
  refine SemiconjBy.exp_right ?_
  simp [SemiconjBy, this, ← mul_assoc, ← exp_add_of_commute (Commute.refl (L x)).neg_right]

theorem half_turn {x : ℍ} {m : S3} (hx : x.re = 0) (z : m.1.re = 0) (p : (x * m.1).re = 0) :
    exp (L ((Real.pi / 2) • (exp x * m.1))) = exp (L x) * exp (L ((Real.pi / 2) • m.1)) := by
  let := NormedAlgebra.restrictScalars ℚ ℝ ℍ
  obtain ⟨y, rfl⟩ : ∃ y, x = y + y := ⟨(2⁻¹ : ℝ) • x, by module⟩
  have s : SemiconjBy m.1 y (-y) := by simp at hx p; apply Quaternion.ext <;> simp [hx, z] at p ⊢ <;> linarith
  have a := exp_adjoint lie (x := (Real.pi / 2) • m.1) (y := y) (z := -y) (by simpa [exp_unit z] using s.eq)
  have b := exp_adjoint lie (x := y) (y := (Real.pi / 2) • m.1) (z := (Real.pi / 2) • (exp (y + y) * m.1)) (by
    rw [smul_mul_assoc, mul_assoc, s.exp_right.eq, ← mul_assoc, ← exp_add_of_commute (by simp)]; simp)
  refine (isUnit_exp (L y)).mul_right_cancel ?_
  rw [← b, mul_assoc, a, ← mul_assoc, ← exp_add_of_commute (x := L (y + y)) (by simp)]; simp

theorem exp_congr {x y : ℍ} (hx : x.re = 0) (hy : y.re = 0) (h : exp x = exp y) : exp (L x) = exp (L y) :=
  have ⟨_, z, a, b⟩ := exists_perp x y
  (isUnit_exp _).mul_right_cancel ((half_turn lie hx z a).symm.trans (h ▸ half_turn lie hy z b))

theorem lie_integrates : ∃ ρ : S3 → A, Continuous ρ ∧ (∀ p q, ρ (p * q) = ρ p * ρ q) ∧ ∀ (q : S3) (x : ℍ), x.re = 0 → exp x = q.1 → ρ q = exp (L x) := by
  let := NormedAlgebra.restrictScalars ℚ ℝ ℍ
  let X : Set ℍ := {x | x.re = 0 ∧ ‖x‖ ≤ Real.pi}
  have : CompactSpace X := isCompact_iff_compactSpace.1 <| by
    convert (isCompact_closedBall (0 : ℍ) Real.pi).inter_left (isClosed_eq continuous_re (continuous_const (y := 0))); ext; simp [X]
  let p (x : X) : S3 := ⟨exp x.1, by simp [x.2.1]⟩
  have s : p.Surjective := fun q =>
    have ⟨_, z, a, _⟩ := exists_perp q.1 0
    have ⟨x, m, _, h⟩ := exists_log z a
    ⟨⟨x, m⟩, Subtype.ext h⟩
  obtain ⟨ρ, c, h⟩ := GaussianFoundations.Lie.descend (p := p) ((exp_continuous.comp continuous_subtype_val).subtype_mk _) s (f := fun x => exp (L x.1)) (by fun_prop)
    fun x y h => exp_congr lie x.2.1 y.2.1 congr($h.1)
  have val (q : S3) (x : ℍ) (z : x.re = 0) (k : exp x = q.1) : ρ q = exp (L x) := by
    obtain ⟨y, rfl⟩ := s q; exact (h y).trans (exp_congr lie y.2.1 z k.symm)
  have key {q m : S3} (z : m.1.re = 0) (k : (q * m).1.re = 0) : exp (L ((Real.pi / 2) • (q * m).1)) = ρ q * exp (L ((Real.pi / 2) • m.1)) := by
    obtain ⟨x, ⟨a, -⟩, b, k⟩ := exists_log z k
    rw [val q x a k, ← half_turn lie a z b, k]; rfl
  refine ⟨ρ, c, fun p q => ?_, val⟩
  obtain ⟨m, z, a, b⟩ : ∃ m : S3, m.1.re = 0 ∧ (p * m).1.re = 0 ∧ (q⁻¹ * m).1.re = 0 := exists_perp _ _
  obtain ⟨l, rfl⟩ := mul_left_surjective q m
  rw [inv_mul_cancel_left] at b
  refine (isUnit_exp (L ((Real.pi / 2) • l.1))).mul_right_cancel ?_
  rw [← key b (by rwa [mul_assoc]), mul_assoc, key z a, key b z, mul_assoc]

end

theorem exists_action_of_nahm_pole (J : Fin 3 → A) (h : ∀ s, J (s + 1) * J (s + 2) - J (s + 2) * J (s + 1) = -J s) :
    ∃ ρ : S3 → A, Continuous ρ ∧ ρ 1 = 1 ∧ (∀ p q, ρ (p * q) = ρ q * ρ p) ∧ ∀ s θ, ρ (turn s θ) = NormedSpace.exp (θ • J s) := by
  let := NormedAlgebra.restrictScalars ℚ ℝ A
  obtain ⟨L, k⟩ : ∃ L : ℍ →L[ℝ] A, ∀ x, L x = (-2 : ℝ) • (x.imI • J 0 + x.imJ • J 1 + x.imK • J 2) :=
    ⟨LinearMap.toContinuousLinearMap ⟨⟨fun x : ℍ => (-2 : ℝ) • (x.imI • J 0 + x.imJ • J 1 + x.imK • J 2), fun x y => by
      simp only [imI_add, imJ_add, imK_add]; module⟩, fun r x => by simp only [imI_smul, imJ_smul, imK_smul, RingHom.id_apply]; module⟩, fun _ => rfl⟩
  obtain ⟨ρ, c, m, v⟩ := lie_integrates (L := L) fun x y => by
    have a : J 1 * J 2 = -J 0 + J 2 * J 1 := sub_eq_iff_eq_add.1 (h 0)
    have b : J 2 * J 0 = -J 1 + J 0 * J 2 := sub_eq_iff_eq_add.1 (h 1)
    have c : J 0 * J 1 = -J 2 + J 1 * J 0 := sub_eq_iff_eq_add.1 (h 2)
    simp only [k, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, a, b, c, imI_sub, imJ_sub, imK_sub, imI_mul, imJ_mul, imK_mul]; module
  refine ⟨fun q => ρ q⁻¹, c.comp continuous_inv, by simpa using v 1 0 rfl (by simp), by simp only [mul_inv_rev, m, implies_true], fun s θ => ?_⟩
  have u : e s ∈ S3 := GaussianFoundations.Lie.S3.mem.2 (by fin_cases s <;> simp [e_parts])
  beta_reduce
  rw [← turn_neg, v _ ((-θ / 2) • e s) (by simp [e_parts]) (exp_unit (u := ⟨_, u⟩) (e_parts s).1 _), k]
  congr 1; fin_cases s <;> simp [e_parts] <;> module

end QuaternionForms.Spin
