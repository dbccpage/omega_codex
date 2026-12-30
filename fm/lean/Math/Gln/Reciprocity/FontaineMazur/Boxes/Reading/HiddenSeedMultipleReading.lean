import Gln.Reciprocity.FontaineMazur.Boxes.Reading.Basic
import Gln.Reciprocity.FontaineMazur.Traces.Hashing

open Filter Function FontaineMazurTheory.Traces
open scoped RealInnerProductSpace

namespace FontaineMazurTheory.Boxes.Base

theorem eq_of_floor_eq (B : Base) {z z' : B.Space} (h : B.floor z = B.floor z') (h' : B.toTorus z = B.toTorus z') :
    z = z' := by simpa [emb_floor, h'] using congrArg B.emb h

theorem exists_card_seed_le (B : Base) {K : ℝ} (hK : 0 < K) : ∃ C : ℕ, ∀ (t : ℕ) {c : B.Space} (a y : B.Torus),
    K⁻¹ ≤ ‖c‖ → ‖c‖ ≤ K → Nat.card {z : B.Digits t // B.round t (a - B.toTorus (c * B.seed z)) = y} * 2 ^ t ≤
      C * Nat.card (B.Digits t) := by
  have hR := B.radius_pos
  obtain ⟨L, hL⟩ := exists_gt ((2 * K + 2) * B.radius)
  have pos : 0 < L := lt_trans (by positivity) hL
  refine ⟨Nat.card (B.ball (K * B.radius + B.radius + B.radius) × B.ball (B.radius + (L + B.radius) + B.radius)),
    fun t c a y large small => ?_⟩
  obtain ⟨w, hw⟩ : ∃ w, K⁻¹ ≤ ‖c w‖ := by
    contrapose! large
    exact (pi_norm_lt_iff (by positivity)).2 large
  have mesh : B.radius / 2 ^ t ≤ B.radius := div_le_self hR.le (one_le_pow₀ one_le_two)
  obtain ⟨u, hu, short⟩ : ∃ u : B.Torus → B.Space, (∀ x, B.toTorus (u x) = x - B.round t x) ∧
      ∀ x, ‖u x‖ ≤ B.radius / 2 ^ t :=
    ⟨fun x => B.lift (B.ϖ ^ t • x) / B.radix ^ t, fun x => by simp [round],
      fun x => by grw [norm_div_radix_pow_le, norm_lift_le]⟩
  obtain ⟨g, hg⟩ := B.exists_digits t
  let d (j : Fin (2 ^ t)) : B.Space := fun _ => (j * (L / 2 ^ t) : ℝ)
  have hd (j) : ‖d j‖ ≤ L := by
    have : (j : ℝ) ≤ 2 ^ t := by exact_mod_cast j.2.le
    rw [pi_norm_const, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_right this (by positivity)).trans (le_of_eq (by field_simp))
  let p (z : B.Digits t) (j) := B.seed z + (d j - u (B.toTorus (d j)))
  have hp (z j) : B.read t .id (g (B.toTorus (p z j))) = B.toTorus (p z j) := by
    rw [hg, B.round_eq_self]; simp [p, hu]
  rw [← Nat.card_fin (2 ^ t), ← Nat.card_prod, ← Nat.card_prod]
  refine Nat.card_le_card_of_injective (fun x =>
    ((⟨B.floor (c * B.seed x.1.1 + u (a - B.toTorus (c * B.seed x.1.1))), by
        grw [mem_ball, norm_floor_le, norm_add_le, norm_mul_le, small, norm_seed_le, short, mesh]⟩,
      ⟨B.floor (p x.1.1 x.2), by
        dsimp only [p]
        grw [mem_ball, norm_floor_le, norm_add_le, norm_sub_le, norm_seed_le, hd, short, mesh]⟩),
      g (B.toTorus (p x.1.1 x.2)))) ?_
  rintro ⟨⟨z, hz⟩, j⟩ ⟨⟨z', hz'⟩, j'⟩ eq
  simp only [Prod.mk.injEq, Subtype.mk.injEq] at eq ⊢
  have first := congrFun (B.eq_of_floor_eq eq.1.1 (by simp only [map_add, hu, hz, hz']; abel)) w
  have second := B.eq_of_floor_eq eq.1.2 (by rw [← hp, eq.2, hp])
  have two (x x') : ‖u x w - u x' w‖ ≤ 2 * (B.radius / 2 ^ t) := by
    linarith [norm_sub_le (u x w) (u x' w), norm_le_pi_norm (u x) w, norm_le_pi_norm (u x') w, short x, short x']
  have close : ‖B.seed z' w - B.seed z w‖ ≤ K * (2 * (B.radius / 2 ^ t)) := by
    grw [← inv_mul_le_iff₀ hK, hw, ← norm_mul]
    refine le_trans (le_of_eq (congrArg _ ?_)) (two (a - B.toTorus (c * B.seed z)) (a - B.toTorus (c * B.seed z')))
    simp only [Pi.add_apply, Pi.mul_apply] at first
    linear_combination -first
  obtain rfl : j = j' := by
    have eq : (((j - j' : ℝ) * (L / 2 ^ t) : ℝ) : ℂ) =
        B.seed z' w - B.seed z w + (u (B.toTorus (d j)) w - u (B.toTorus (d j')) w) := by
      have := congrFun second w
      simp only [p, Pi.add_apply, Pi.sub_apply] at this
      rw [sub_mul, Complex.ofReal_sub]
      change d j w - d j' w = _
      linear_combination this
    have le := (norm_add_le _ _).trans (add_le_add close (two (B.toTorus (d j)) (B.toTorus (d j'))))
    rw [← eq, Complex.norm_real, norm_mul, Real.norm_of_nonneg (r := L / _) (by positivity)] at le
    have lt : |(j - j' : ℝ)| < 1 := (mul_lt_iff_lt_one_left (by positivity)).1
      (le.trans_lt (lt_of_eq_of_lt (by ring) (div_lt_div_of_pos_right hL (by positivity))))
    have : |(j - j' : ℤ)| < 1 := by exact_mod_cast lt
    rw [abs_lt] at this
    omega
  exact ⟨B.read_injective t (by rw [← toTorus_seed, add_right_cancel second, toTorus_seed]), rfl⟩

open Real EuclideanCone

theorem eventually_inner_reading_sub_smul_seed_le (B : Base) {K : ℝ} (hK : 0 < K) : ∀ᶠ t : ℕ in atTop,
    ∀ (P : Points) [P.Descends] {M : Type} [AddCommGroup M] [Module B.Adic M] [Module.Finite B.Adic M]
      {n : ℕ} {l : M →ₗ[B.Adic] B.Adic} {c : B.Space}, Surjective l → t ≤ n → K⁻¹ ≤ ‖c‖ → ‖c‖ ≤ K →
    ⟪P.sum (P.whole (B.Level M n)) (0 : P.Point (B.Digits t)),
      P.reading t fun x => B.read n l x.1 - B.toTorus (c * B.seed x.2)⟫ ≤ t * B.unit - t / 2 := by
  obtain ⟨C, count⟩ := B.exists_card_seed_le hK
  have hu := B.unit_pos
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop
    (20 * (log (C + 1) + 2 * (1 + 80 * B.unit) + 4 + log B.char + 5 * B.unit * B.carry))] with t ht
  intro P _ M _ _ _ n l c onto le large small
  have h := (fills_read onto le).sub_snd fun z : B.Digits t => B.toTorus (c * B.seed z)
  obtain ⟨i, hi⟩ := B.exists_card_level M n
  obtain ⟨j, hj⟩ := B.exists_card_level B.Adic t
  have hash := P.noise_inner_info_infoSubWhole_le (i := i + j) (c := t * log 2 - log (C + 1)) (Λ := 1 + 80 * B.unit) B.prime_char
    (by rw [Nat.card_prod, hi, hj, pow_add]) h.isUniform_round isUniform_fst (by linarith) fun x => by
      rw [neg_sub, exp_sub, exp_nat_mul, exp_log two_pos, exp_log (by positivity), div_mul_eq_mul_div,
        le_div_iff₀ (by positivity)]
      norm_cast
      refine le_trans (Nat.mul_le_mul_right _ ?_) ((count t (B.read n l x.1)
        (B.round t (B.read n l x.1 - B.toTorus (c * B.seed x.2))) large small).trans (Nat.mul_le_mul C.le_succ ?_))
      · exact Nat.card_le_card_of_injective (fun y => ⟨y.1.2, by simpa only [y.2.1] using y.2.2⟩)
          fun y y' eq => Subtype.ext (Prod.ext (y.2.1.trans y'.2.1.symm) (congrArg Subtype.val eq))
      · exact Nat.card_le_card_of_injective (fun z => ⟨(x.1, z), rfl⟩) fun _ _ eq => congrArg (·.1.2) eq
  rw [h.logRange_round, Hash.error, EuclideanCone.inner_comm] at hash
  have near := P.dist_reading_info_sq_le h
  have mass := P.mass_reading_le h
  generalize P.reading t (B := B) (Ω := B.Level M n × B.Digits t) _ = x at near mass ⊢
  generalize P.info (α := B.Torus) (Ω := B.Level M n × B.Digits t) _ = y at near hash
  have norm : ‖P.noise (Prod.fst : B.Level M n × B.Digits t → _)‖ ^ 2 = t * B.unit := by
    rw [P.noise_infoSubWhole_fst, P.norm_zero_sum, P.norm_neg_sq, B.log_card_digits]
  have move := (inner_sub_inner_le (P.noise Prod.fst) x y).trans (le_of_sq_le_sq
    (b := t / 20 + 5 * B.unit * B.carry) (by
      grw [mul_pow, norm, near]
      linarith [sq_nonneg (t / 20 - 5 * B.unit * B.carry)]) (by positivity [B.one_le_carry]))
  have share : 4 * (t * B.unit) / (1 + 80 * B.unit) ≤ t / 20 := by
    rw [div_le_iff₀ (by positivity)]; linarith [t.cast_nonneg (α := ℝ)]
  rw [P.noise_inner_infoSubWhole_left _ x, P.info_fst] at move
  linarith [mul_le_mul_of_nonneg_left log_two_gt_d9.le t.cast_nonneg, t.cast_nonneg (α := ℝ)]

end FontaineMazurTheory.Boxes.Base
