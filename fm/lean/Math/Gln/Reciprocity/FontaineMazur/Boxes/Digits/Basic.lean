import Gln.Reciprocity.FontaineMazur.Boxes.CoefficientField

noncomputable section

open NumberField Real

namespace FontaineMazurTheory.Boxes.Base

variable (B : Base) {t k : ℕ} {r : ℝ}

@[simp] theorem radix_pow_mul_div (n : ℕ) (z : B.Space) : B.radix ^ n * (z / B.radix ^ n) = z := funext fun w => mul_div_cancel₀ _ (pow_ne_zero n (B.radix_ne_zero w))

@[simp] theorem radix_pow_mul_div_cancel (n : ℕ) (z : B.Space) : B.radix ^ n * z / B.radix ^ n = z := by rw [mul_div_assoc, radix_pow_mul_div]

theorem norm_div_radix_pow_le (z : B.Space) (n : ℕ) : ‖z / B.radix ^ n‖ ≤ ‖z‖ / 2 ^ n := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun w => ?_
  rw [Pi.div_apply, norm_div, Pi.pow_apply, norm_pow]
  gcongr
  exacts [norm_le_pi_norm z w, B.two_le_norm_radix w]

theorem norm_mul_div_le (z : B.Space) (le : t ≤ k) : ‖z * B.radix ^ t / B.radix ^ k‖ ≤ ‖z‖ / 2 ^ (k - t) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
  rw [pow_add, ← div_div, mul_comm, radix_pow_mul_div_cancel, Nat.add_sub_cancel_left]
  exact B.norm_div_radix_pow_le z k

irreducible_def radius : ℝ := 1 + ∑ i, ‖B.basis i‖

theorem one_le_radius : 1 ≤ B.radius := by
  rw [radius_def]
  exact le_add_of_nonneg_right (by positivity)

theorem radius_pos : 0 < B.radius := one_pos.trans_le B.one_le_radius

theorem mem_span_basis {z : B.Space} : z ∈ Submodule.span ℤ (Set.range B.basis) ↔ ∃ a, B.emb a = z :=
  Set.ext_iff.1 B.exists_basis.choose_spec z

theorem lift_toTorus (z : B.Space) : B.lift (B.toTorus z) = ZSpan.fract B.basis z := by
  rw [lift, ZSpan.fract_eq_fract, mem_span_basis, ← toTorus_eq_zero, map_add, map_neg,
    (B.toTorus_surjective _).choose_spec, neg_add_cancel]

theorem exists_repr_le : ∃ K : ℕ, 1 ≤ K ∧ ∀ z i, |B.basis.repr z i| ≤ K * ‖z‖ := by
  obtain ⟨K, hK⟩ := exists_nat_ge ‖B.basis.equivFunL.toContinuousLinearMap‖
  refine ⟨K + 1, by omega, fun z i => (norm_le_pi_norm (B.basis.equivFunL z) i).trans ?_⟩
  exact B.basis.equivFunL.toContinuousLinearMap.le_of_opNorm_le (by push_cast; linarith) z

theorem exists_repr_emb (a : 𝓞 B.E) (i) : ∃ m : ℤ, m = B.basis.repr (B.emb a) i :=
  (B.basis.mem_span_iff_repr_mem ℤ _).1 (B.mem_span_basis.2 ⟨a, rfl⟩) i

theorem emb_floor (z : B.Space) : B.emb (B.floor z) = z - B.lift (B.toTorus z) := by
  rw [floor, Function.invFun_eq (B.mem_span_basis.1 (ZSpan.floor B.basis z).2), lift_toTorus,
    ZSpan.fract_apply, sub_sub_cancel]

@[simp] theorem toTorus_lift (x : B.Torus) : B.toTorus (B.lift x) = x := by
  obtain ⟨z, rfl⟩ := B.toTorus_surjective x
  have := congrArg B.toTorus (B.emb_floor z)
  rw [toTorus_emb, map_sub] at this
  exact (sub_eq_zero.1 this.symm).symm

theorem norm_lift_le (x : B.Torus) : ‖B.lift x‖ ≤ B.radius := by
  rw [radius_def]
  exact (ZSpan.norm_fract_le _ _).trans (by linarith)

@[simp] theorem lift_zero : B.lift 0 = 0 := by
  rw [← map_zero B.toTorus, lift_toTorus, ZSpan.fract_eq_self]
  simp

theorem norm_sub_floor_le (z : B.Space) : ‖z - B.emb (B.floor z)‖ ≤ B.radius := by simpa [emb_floor] using B.norm_lift_le _

theorem norm_floor_le (z : B.Space) : ‖B.emb (B.floor z)‖ ≤ ‖z‖ + B.radius := by grw [emb_floor, norm_sub_le, norm_lift_le]

@[simp] theorem floor_add_emb (z : B.Space) (a : 𝓞 B.E) : B.floor (z + B.emb a) = B.floor z + a := B.emb_injective (by simp [emb_floor]; ring)

@[simp] theorem floor_emb (a : 𝓞 B.E) : B.floor (B.emb a) = a := B.emb_injective (by simp [emb_floor])

theorem exists_lift_add (x y : B.Torus) :
    ∃ b, ‖B.emb b‖ ≤ 3 * B.radius ∧ B.lift (x + y) = B.lift x + B.lift y + B.emb b := by
  obtain ⟨b, hb⟩ := (B.toTorus_eq_zero (z := B.lift (x + y) - (B.lift x + B.lift y))).1 (by simp)
  refine ⟨b, ?_, by rw [hb]; ring⟩
  grw [hb, norm_sub_le, norm_add_le]
  linarith [B.norm_lift_le x, B.norm_lift_le y, B.norm_lift_le (x + y)]

theorem exists_lift_smul (a : 𝓞 B.E) (x : B.Torus) :
    ∃ b, ‖B.emb b‖ ≤ (‖B.emb a‖ + 1) * B.radius ∧ B.lift (a • x) = B.emb a * B.lift x + B.emb b := by
  obtain ⟨b, hb⟩ := (B.toTorus_eq_zero (z := B.lift (a • x) - B.emb a * B.lift x)).1 (by simp [← smul_toTorus])
  refine ⟨b, ?_, by rw [hb]; ring⟩
  grw [hb, norm_sub_le, norm_mul_le, B.norm_lift_le x, B.norm_lift_le (a • x)]
  linarith

theorem finite_ball (r : ℝ) : {a | ‖B.emb a‖ ≤ r}.Finite := ((ZSpan.setFinite_inter B.basis (Metric.isBounded_closedBall (x := 0) (r := r))).preimage
    B.emb_injective.injOn).subset fun a ha => ⟨mem_closedBall_zero_iff.2 ha, B.mem_span_basis.2 ⟨a, rfl⟩⟩

def ball (r : ℝ) : Finset (𝓞 B.E) := (B.finite_ball r).toFinset

@[simp] theorem mem_ball {a : 𝓞 B.E} : a ∈ B.ball r ↔ ‖B.emb a‖ ≤ r := Set.Finite.mem_toFinset _

theorem exists_log_card_ball_le : ∃ C, 1 ≤ C ∧ ∀ r, 0 ≤ r → log (B.ball r).card ≤ C * log (2 + r) := by
  obtain ⟨K, one, hK⟩ := B.exists_repr_le
  choose m hm using B.exists_repr_emb
  refine ⟨(2 * K * Module.finrank ℚ B.E : ℕ),
    Nat.one_le_cast.2 (Nat.mul_pos (by omega) Module.finrank_pos), fun r hr => ?_⟩
  have card : (B.ball r).card ≤ (Fintype.piFinset fun _ : Fin (Module.finrank ℚ B.E) =>
      Finset.Icc (-(⌊K * r⌋₊ : ℤ)) ⌊K * r⌋₊).card := by
    refine Finset.card_le_card_of_injOn m (fun a ha => Fintype.mem_piFinset.2 fun i => ?_)
      fun a _ b _ eq => B.emb_injective (B.basis.ext_elem fun i => by rw [← hm, ← hm, eq])
    rw [Finset.mem_Icc, ← abs_le, Int.natCast_floor_eq_floor (by positivity), Int.le_floor, Int.cast_abs, hm]
    grw [hK, B.mem_ball.1 ha]
  have side : (Finset.Icc (-(⌊K * r⌋₊ : ℤ)) ⌊K * r⌋₊).card = 2 * ⌊K * r⌋₊ + 1 := by
    rw [Int.card_Icc]; omega
  rw [Fintype.card_piFinset_const, side] at card
  rw [← log_pow, pow_mul]
  refine log_le_log (Nat.cast_pos.2 (Finset.card_pos.2 ⟨0, by simpa⟩)) ((Nat.cast_le.2 card).trans ?_)
  push_cast
  gcongr
  have := one_add_mul_sub_le_pow (a := 2 + r) (by linarith) (2 * K)
  push_cast at this
  linarith [Nat.floor_le (show 0 ≤ K * r by positivity), K.cast_nonneg (α := ℝ)]

theorem len_nonneg (t : ℕ) (x : B.Torus) : 0 ≤ B.len t x := Real.iInf_nonneg fun _ => norm_nonneg _

theorem len_toTorus_le (t : ℕ) (z : B.Space) : B.len t (B.toTorus z) ≤ ‖B.radix ^ t * z‖ := ciInf_le (f := fun y : {y // B.toTorus y = B.toTorus z} => ‖B.radix ^ t * y.1‖)
    ⟨0, Set.forall_mem_range.2 fun _ => norm_nonneg _⟩ ⟨z, rfl⟩

theorem norm_le_norm_radix_pow_mul (t : ℕ) (z : B.Space) : ‖z‖ ≤ ‖B.radix ^ t * z‖ := by
  have := B.norm_div_radix_pow_le (B.radix ^ t * z) t
  rw [radix_pow_mul_div_cancel] at this
  exact this.trans (div_le_self (norm_nonneg _) (one_le_pow₀ one_le_two))

theorem exists_len_eq (t : ℕ) (x : B.Torus) : ∃ z, B.toTorus z = x ∧ ‖B.radix ^ t * z‖ = B.len t x := by
  obtain ⟨z, rfl⟩ := B.toTorus_surjective x
  have zero : 0 ∈ B.ball (‖B.radix ^ t * z‖ + ‖z‖) := by simp; positivity
  obtain ⟨a, -, min⟩ := Finset.exists_min_image _ (fun a => ‖B.radix ^ t * (z + B.emb a)‖) ⟨0, zero⟩
  have : Nonempty {y // B.toTorus y = B.toTorus z} := ⟨z, rfl⟩
  refine ⟨z + B.emb a, by simp, le_antisymm (le_ciInf fun y => ?_)
    (by simpa using B.len_toTorus_le t (z + B.emb a))⟩
  obtain ⟨b, hb⟩ := (B.toTorus_eq_zero (z := y.1 - z)).1 (by simp [y.2])
  rcases le_total ‖B.radix ^ t * z‖ ‖B.radix ^ t * y.1‖ with h | h
  · exact (min 0 zero).trans (by simpa using h)
  · refine (min b ?_).trans (by simp [hb])
    grw [mem_ball, hb, norm_sub_le, B.norm_le_norm_radix_pow_mul t y.1, h]

@[simp] theorem len_zero (t : ℕ) : B.len t 0 = 0 := le_antisymm (by simpa using B.len_toTorus_le t 0) (B.len_nonneg ..)

@[simp] theorem len_neg (t : ℕ) (x : B.Torus) : B.len t (-x) = B.len t x := by
  have le (x) : B.len t (-x) ≤ B.len t x := by
    obtain ⟨z, rfl, h⟩ := B.exists_len_eq t x
    simpa [h] using B.len_toTorus_le t (-z)
  exact (le x).antisymm (by simpa using le (-x))

theorem len_sub_comm (t : ℕ) (x y : B.Torus) : B.len t (x - y) = B.len t (y - x) := by rw [← len_neg, neg_sub]

theorem len_add_le (t : ℕ) (x y : B.Torus) : B.len t (x + y) ≤ B.len t x + B.len t y := by
  obtain ⟨z, rfl, h⟩ := B.exists_len_eq t x
  obtain ⟨z', rfl, h'⟩ := B.exists_len_eq t y
  grw [← h, ← h', ← map_add, len_toTorus_le, mul_add, norm_add_le]

theorem len_sub_le (t : ℕ) (x y : B.Torus) : B.len t (x - y) ≤ B.len t x + B.len t y := by simpa [sub_eq_add_neg] using B.len_add_le t x (-y)

theorem len_sum_le (t : ℕ) {ι : Type*} (s : Finset ι) (x : ι → B.Torus) :
    B.len t (∑ i ∈ s, x i) ≤ ∑ i ∈ s, B.len t (x i) := Finset.le_sum_of_subadditive _ (B.len_zero t).le (B.len_add_le t) _ _

theorem len_smul_le' (t k : ℕ) (a : 𝓞 B.E) (x : B.Torus) :
    B.len t (a • x) ≤ ‖B.emb a * B.radix ^ t / B.radix ^ k‖ * B.len k x := by
  obtain ⟨z, rfl, h⟩ := B.exists_len_eq k x
  grw [← h, smul_toTorus, len_toTorus_le, ← norm_mul_le (B.emb a * _ / _)]
  rw [← mul_assoc _ (B.radix ^ k), mul_comm _ (B.radix ^ k), radix_pow_mul_div, mul_left_comm, mul_assoc]

theorem len_smul_le (t : ℕ) (a : 𝓞 B.E) (x : B.Torus) : B.len t (a • x) ≤ ‖B.emb a‖ * B.len t x := by simpa [mul_comm (B.emb a)] using B.len_smul_le' t t a x

theorem len_pow_smul_le (t k : ℕ) (x : B.Torus) : B.len t (B.ϖ ^ k • x) ≤ B.len (t + k) x := by
  obtain ⟨z, rfl, h⟩ := B.exists_len_eq (t + k) x
  grw [← h, smul_toTorus, len_toTorus_le]
  simp [pow_add, mul_assoc]

theorem len_le_div (le : t ≤ k) (x : B.Torus) : B.len t x ≤ B.len k x / 2 ^ (k - t) := by
  have := (B.len_smul_le' t k 1 x).trans
    (mul_le_mul_of_nonneg_right (B.norm_mul_div_le _ le) (B.len_nonneg ..))
  simpa [inv_mul_eq_div] using this

theorem pow_smul_eq_zero_mono {x : B.Torus} (h : B.ϖ ^ t • x = 0) (le : t ≤ k) : B.ϖ ^ k • x = 0 := by rw [← Nat.sub_add_cancel le, pow_add, mul_smul, h, smul_zero]

theorem round_toTorus (t : ℕ) (z : B.Space) :
    B.round t (B.toTorus z) = B.toTorus (B.emb (B.floor (B.radix ^ t * z)) / B.radix ^ t) := by
  rw [round, smul_toTorus, ← map_sub, emb_floor, map_pow, emb_ϖ, div_eq_mul_inv (_ - _), sub_mul,
    ← div_eq_mul_inv, ← div_eq_mul_inv, radix_pow_mul_div_cancel]

@[simp] theorem smul_round (t : ℕ) (x : B.Torus) : B.ϖ ^ t • B.round t x = 0 := by simp [round, smul_sub, smul_toTorus]

theorem round_add (x : B.Torus) {a : B.Torus} (h : B.ϖ ^ t • a = 0) : B.round t (x + a) = B.round t x + a := by
  simp only [round, smul_add, h, add_zero]
  abel

theorem round_eq_self {a : B.Torus} (h : B.ϖ ^ t • a = 0) : B.round t a = a := by simp [round, h, div_eq_mul_inv]

theorem eq_of_round_eq {x y : B.Torus} (h : B.round t x = B.round t y) (h' : B.ϖ ^ t • x = B.ϖ ^ t • y) :
    x = y := by simpa [round, h'] using h

theorem len_sub_round_le (t : ℕ) (x : B.Torus) : B.len t (x - B.round t x) ≤ B.radius := by grw [round, sub_sub_cancel, len_toTorus_le, radix_pow_mul_div, norm_lift_le]

theorem len_sub_round_le_div (le : t ≤ k) (x : B.Torus) :
    B.len t (x - B.round k x) ≤ B.radius / 2 ^ (k - t) := by grw [B.len_le_div le, len_sub_round_le]

theorem exists_of_len_le {x : B.Torus} (h : B.ϖ ^ t • x = 0) (le : B.len t x ≤ r) :
    ∃ a ∈ B.ball r, B.toTorus (B.emb a / B.radix ^ t) = x := by
  obtain ⟨z, rfl, hz⟩ := B.exists_len_eq t x
  rw [smul_toTorus, toTorus_eq_zero] at h
  obtain ⟨a, ha⟩ := h
  exact ⟨a, by simpa [ha, hz], by simp [ha]⟩

end FontaineMazurTheory.Boxes.Base
