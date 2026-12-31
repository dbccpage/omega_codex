import Gln.Reciprocity.FontaineMazur.Boxes.Reading.FillingDigits

noncomputable section

open Real Filter Topology FontaineMazurTheory.Traces

namespace FontaineMazurTheory.Boxes.Base

variable (B : Base) {t n k : ℕ} {ε ε' : ℝ}

open scoped BigOperators

theorem exists_coordinate (t : ℕ) (i) :
    ∃ ψ : B.Torus →+ UnitAddCircle, ∀ z, ψ (B.toTorus z) = (B.basis.repr (B.radix ^ t * z) i : ℝ) := by
  let g : B.Space →+ UnitAddCircle := .mk' (fun z => (B.basis.repr (B.radix ^ t * z) i : ℝ)) (by simp [mul_add])
  refine ⟨B.toTorus.liftOfSurjective B.toTorus_surjective ⟨g, fun z hz => ?_⟩,
    fun z => AddMonoidHom.liftOfRightInverse_comp_apply ..⟩
  obtain ⟨a, rfl⟩ := B.toTorus_eq_zero.1 hz
  obtain ⟨m, hm⟩ := B.exists_repr_emb (B.ϖ ^ t * a) i
  exact (AddCircle.coe_eq_zero_iff 1).2 ⟨m, by simpa using hm⟩

theorem norm_coe_le_of_floor_ne {a b : ℝ} (h : ⌊a⌋ ≠ ⌊a - b⌋) : ‖(a : UnitAddCircle)‖ ≤ |b| := by
  rw [UnitAddCircle.norm_eq]
  rcases h.lt_or_gt with h | h
  · refine (round_le a ⌊a - b⌋).trans (abs_le.2 ⟨?_, ?_⟩) <;>
      linarith [Int.floor_lt.1 h, Int.floor_le (a - b), neg_abs_le b]
  · refine (round_le a ⌊a⌋).trans (abs_le.2 ⟨?_, ?_⟩) <;>
      linarith [Int.floor_lt.1 h, Int.floor_le a, le_abs_self b]

open MeasureTheory in
theorem expect_arc_le {Ω : Type} [Fintype Ω] [Nonempty Ω] (f : Ω → UnitAddCircle) {δ m : ℝ} (pos : 0 ≤ δ + m)
    (h : ∀ θ, ∃ σ : Equiv.Perm Ω, ∀ x, ‖f (σ x) - θ - f x‖ ≤ m) :
    (𝔼 x, if ‖f x‖ ≤ δ then 1 else 0 : ℝ) ≤ 2 * (δ + m) := by
  let g (x : Ω) : UnitAddCircle → ℝ := (Metric.closedBall (f x) (δ + m)).indicator 1
  have int (x) : Integrable (g x) := (integrable_const _).indicator measurableSet_closedBall
  have le (θ) : (∑ x, if ‖f x‖ ≤ δ then 1 else 0 : ℝ) ≤ ∑ x, g x θ := by
    obtain ⟨σ, hσ⟩ := h θ
    rw [← Equiv.sum_comp σ (g · θ)]
    refine Finset.sum_le_sum fun x _ => ?_
    split_ifs with hx
    · refine (Set.indicator_of_mem (mem_closedBall_iff_norm'.2 ?_) (1 : UnitAddCircle → ℝ)).ge
      linarith [hσ x, norm_sub_norm_le (f (σ x) - θ) (f x)]
    · exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have total := integral_mono (integrable_const _) (integrable_finsetSum _ fun x _ => int x) le
  rw [integral_const, integral_finsetSum _ fun x _ => int x, measureReal_def, UnitAddCircle.measure_univ,
    ENNReal.toReal_one, one_smul] at total
  rw [Finset.expect_eq_sum_div_card, div_le_iff₀' (by simp [Fintype.card_pos]), ← nsmul_eq_mul]
  refine total.trans (Finset.sum_le_card_nsmul _ _ _ fun x _ => ?_)
  rw [integral_indicator_one measurableSet_closedBall, measureReal_def, AddCircle.volume_closedBall,
    ENNReal.toReal_ofReal (by positivity)]
  exact min_le_right ..

open Classical in
theorem exists_expect_round_ne_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type} [Fintype Ω] [Nonempty Ω] {t n : ℕ} {ε : ℝ}
    {ξ ξ' : Ω → B.Torus}, Fills n ξ → t ≤ n → (∀ x, B.len t (ξ x - ξ' x) ≤ ε) →
    (𝔼 x, if B.round t (ξ x) - B.round t (ξ' x) = 0 then 0 else 1 : ℝ) ≤
      C * (ε + B.radius / 2 ^ (n - t)) := by
  obtain ⟨K, -, hK⟩ := B.exists_repr_le
  refine ⟨Module.finrank ℚ B.E * (2 * K), by positivity, fun {Ω _ _ t n ε ξ ξ'} h le near => ?_⟩
  have hε := (B.len_nonneg ..).trans (near (Classical.arbitrary _))
  have := B.radius_pos
  choose ψ hψ using B.exists_coordinate t
  have short (i x) : ‖ψ i x‖ ≤ K * B.len t x := by
    obtain ⟨z, rfl, hz⟩ := B.exists_len_eq t x
    rw [hψ, ← hz]
    exact QuotientAddGroup.norm_mk_le_norm.trans (hK ..)
  have wall (x) : (if B.round t (ξ x) - B.round t (ξ' x) = 0 then 0 else 1 : ℝ) ≤
      ∑ i, if ‖ψ i (ξ x)‖ ≤ K * ε then 1 else 0 := by
    split_ifs with ne
    · positivity
    obtain ⟨z, hz⟩ := B.toTorus_surjective (ξ x)
    obtain ⟨w, hw, len⟩ := B.exists_len_eq t (ξ x - ξ' x)
    obtain ⟨i, hi⟩ : ∃ i, ⌊B.basis.repr (B.radix ^ t * z) i⌋ ≠
        ⌊B.basis.repr (B.radix ^ t * z) i - B.basis.repr (B.radix ^ t * w) i⌋ := by
      contrapose! ne
      rw [show ξ' x = B.toTorus (z - w) by simp [hz, hw], ← hz, sub_eq_zero, round_toTorus, round_toTorus]
      simp only [floor, ZSpan.floor, mul_sub, map_sub, Finsupp.sub_apply, ← ne]
    refine le_trans (if_pos ?_).ge (Finset.single_le_sum
      (f := fun i => if ‖ψ i (ξ x)‖ ≤ K * ε then (1 : ℝ) else 0) (fun _ _ => by positivity) (Finset.mem_univ i))
    grw [← hz, hψ, norm_coe_le_of_floor_ne hi, hK, len, near]
  refine (Finset.expect_le_expect fun x _ => wall x).trans ?_
  rw [Finset.expect_sum_comm]
  refine (Finset.sum_le_sum fun i _ => expect_arc_le (m := K * (B.radius / 2 ^ (n - t))) _ (by positivity)
    fun θ => ?_).trans (le_of_eq (by simp; ring))
  obtain ⟨a, rfl⟩ : ∃ a, ψ i a = θ := by
    obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk_surjective θ
    exact ⟨B.toTorus (θ • B.basis i / B.radix ^ t), by rw [hψ, radix_pow_mul_div]; simp⟩
  refine (h _ (B.smul_round n a)).imp fun σ hσ x => ?_
  grw [← map_sub, ← map_sub, short, hσ, sub_right_comm, add_sub_cancel_left, len_sub_comm,
    B.len_sub_round_le_div le]

open Classical in
theorem entropy_le_of_rare {Ω α : Type} [Fintype Ω] [Nonempty Ω] {c : Ω → α} {s : Finset α}
    (mem : ∀ x, c x ∈ s) (a : α) {θ : ℝ} (pos : 0 < θ) :
    Finset.univ.entropy c ≤ θ + s.card / θ * 𝔼 x, if c x = a then (0 : ℝ) else 1 := by
  have card : (0 : ℝ) < s.card := Nat.cast_pos.2 (Finset.card_pos.2 ⟨_, mem (Classical.arbitrary _)⟩)
  refine (Finset.entropy_le_expect Finset.univ_nonempty (fun x _ => mem x)
    (fun b => θ + s.card / θ * if b = a then 0 else 1) ?_).trans
    (by rw [Finset.expect_add_distrib, Finset.mul_expect, Fintype.expect_const])
  simp only [neg_add, exp_add, ← Finset.mul_sum]
  rw [exp_neg, inv_mul_le_one₀ (exp_pos _)]
  calc _ ≤ ∑ b ∈ s, (θ / s.card + if b = a then 1 else 0) := Finset.sum_le_sum fun b _ => by
        split_ifs
        · simp; positivity
        · rw [mul_one, add_zero, exp_neg, ← inv_div _ θ]
          exact inv_anti₀ (by positivity) (by linarith [add_one_le_exp (s.card / θ)])
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ card.ne', Finset.sum_ite_eq']
      split_ifs <;> linarith [add_one_le_exp θ]

theorem len_round_sub_round_le (t : ℕ) (x x' y : B.Torus) :
    B.len t (B.round t x - B.round t x' - y) ≤ B.len t (x - x' - y) + 2 * B.radius := by
  rw [show B.round t x - B.round t x' - y = x - x' - y + (x' - B.round t x') - (x - B.round t x) by abel]
  linarith [B.len_sub_le t (x - x' - y + (x' - B.round t x')) (x - B.round t x),
    B.len_add_le t (x - x' - y) (x' - B.round t x'), B.len_sub_round_le t x, B.len_sub_round_le t x']

theorem exists_holder : ∃ C : ℝ, 1 ≤ C ∧ ∀ {Ω : Type} [Fintype Ω] [Nonempty Ω] {t n : ℕ} {ε : ℝ}
    {ξ ξ' : Ω → B.Torus}, Fills n ξ → t ≤ n → (∀ x, B.len t (ξ x - ξ' x) ≤ ε) →
    4 * Finset.univ.entropy (fun x => B.round t (ξ x) - B.round t (ξ' x)) ≤
      √(C * (ε + B.radius / 2 ^ (n - t))) := by
  classical
  obtain ⟨C, hC, wall⟩ := B.exists_expect_round_ne_le
  obtain ⟨G, hG, growth⟩ := B.exists_log_card_ball_le
  have hR := B.radius_pos
  set A := max (1 + (B.ball (1 + 2 * B.radius)).card * C) (G * (2 * √(3 + 2 * B.radius)))
  have hA : 1 ≤ A := le_max_of_le_left (le_add_of_nonneg_right (by positivity))
  refine ⟨(4 * A) ^ 2, by nlinarith, fun {Ω _ _ t n ε ξ ξ'} h le near => ?_⟩
  have hε := (B.len_nonneg ..).trans (near (Classical.arbitrary _))
  specialize wall h le near
  have lt : ε < ε + B.radius / 2 ^ (n - t) := lt_add_of_pos_right _ (by positivity)
  generalize ε + B.radius / 2 ^ (n - t) = η at lt wall
  have pos : 0 < η := hε.trans_lt lt
  have mem {r} (hr : η ≤ r) (x) : B.round t (ξ x) - B.round t (ξ' x) ∈
      (B.ball (r + 2 * B.radius)).image fun a => B.toTorus (B.emb a / B.radix ^ t) := by
    refine Finset.mem_image.2 (B.exists_of_len_le (by simp [smul_sub]) ?_)
    have := B.len_round_sub_round_le t (ξ x) (ξ' x) 0
    simp only [sub_zero] at this
    linarith [near x]
  rw [sqrt_mul' _ pos.le, sqrt_sq (by positivity), mul_assoc]
  gcongr
  rcases le_total η 1 with small | large
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left ..) (sqrt_nonneg _))
    grw [entropy_le_of_rare (mem small) 0 (sqrt_pos.2 pos), wall, Finset.card_image_le]
    exact le_of_eq (by linear_combination (B.ball (1 + 2 * B.radius)).card * C * div_sqrt (x := η))
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right ..) (sqrt_nonneg _))
    refine (Finset.entropy_le_log_card Finset.univ_nonempty fun x _ => mem le_rfl x).trans <|
      (log_le_log (Nat.cast_pos.2 (Finset.card_pos.2 ⟨_, mem le_rfl (Classical.arbitrary _)⟩))
      (Nat.cast_le.2 Finset.card_image_le)).trans ((growth _ (by positivity)).trans ?_)
    rw [mul_assoc, mul_assoc, ← sqrt_mul' _ pos.le]
    gcongr
    have := log_le_self (sqrt_nonneg ((3 + 2 * B.radius) * η))
    rw [log_sqrt (by positivity)] at this
    linarith [log_le_log (x := 2 + (η + 2 * B.radius)) (y := (3 + 2 * B.radius) * η) (by positivity) (by nlinarith)]

def holder : ℝ := B.exists_holder.choose

def modulus (ε : ℝ) : ℝ := √(√(B.holder * ε))

def error (k : ℕ) : ℝ := B.modulus (B.radius / 2 ^ k)

theorem one_le_holder : 1 ≤ B.holder := B.exists_holder.choose_spec.1

theorem modulus_nonneg (ε : ℝ) : 0 ≤ B.modulus ε := sqrt_nonneg _

@[simp] theorem modulus_zero : B.modulus 0 = 0 := by simp [modulus]

@[gcongr] theorem modulus_mono (le : ε ≤ ε') : B.modulus ε ≤ B.modulus ε' := by
  have := B.one_le_holder
  unfold modulus; gcongr

@[fun_prop] theorem continuous_modulus : Continuous B.modulus := by unfold modulus; fun_prop

theorem modulus_pow (h : 0 ≤ ε) : B.modulus ε ^ 4 = B.holder * ε := by
  have := B.one_le_holder
  rw [modulus, show 4 = 2 * 2 from rfl, pow_mul, sq_sqrt (sqrt_nonneg _), sq_sqrt (by positivity)]

theorem error_nonneg (k : ℕ) : 0 ≤ B.error k := sqrt_nonneg _

theorem error_pow (k : ℕ) : B.error k ^ 4 = B.holder * B.radius / 2 ^ k := by rw [error, B.modulus_pow (by positivity [B.radius_pos]), mul_div_assoc]

theorem error_anti : Antitone B.error := fun _ _ le => B.modulus_mono (by have := B.radius_pos; gcongr; norm_num)

theorem tendsto_mesh (t : ℕ) : Tendsto (fun n => B.radius / 2 ^ (n - t)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp (tendsto_sub_atTop_nat t))

theorem tendsto_modulus (t : ℕ) (ε : ℝ) :
    Tendsto (fun n => B.modulus (ε + B.radius / 2 ^ (n - t))) atTop (𝓝 (B.modulus ε)) :=
  (B.continuous_modulus.tendsto _).comp (by simpa using (B.tendsto_mesh t).const_add ε)

theorem tendsto_modulus₂ (t : ℕ) (ε : ℝ) :
    Tendsto (fun n => B.modulus (ε + B.radius / 2 ^ (n - t) + B.radius / 2 ^ (n - t))) atTop (𝓝 (B.modulus ε)) :=
  (B.continuous_modulus.tendsto _).comp (by simpa using ((B.tendsto_mesh t).const_add ε).add (B.tendsto_mesh t))

theorem tendsto_error : Tendsto B.error atTop (𝓝 0) := by unfold error; simpa using B.tendsto_modulus 0 0

theorem exists_error_le : ∃ C > (0 : ℝ), ∀ {Λ : ℝ} {k : ℕ}, 2 ≤ Λ → C * log Λ ≤ k → B.error k ≤ Λ⁻¹ := by
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (B.holder * B.radius) one_lt_two
  have two := log_pos one_lt_two
  refine ⟨(m + 4) / log 2, by positivity, fun {Λ k} hΛ le => ?_⟩
  have large : Λ ^ (m + 4) ≤ 2 ^ k := by
    rw [← log_le_log_iff (by positivity) (by positivity), log_pow, log_pow]
    push_cast
    rwa [div_mul_eq_mul_div, div_le_iff₀ two] at le
  refine le_of_pow_le_pow_left₀ four_ne_zero (by positivity) ?_
  calc _ ≤ Λ ^ m / Λ ^ (m + 4) := by rw [error_pow]; gcongr ?_ / ?_; exact hm.le.trans (by gcongr)
    _ = _ := by rw [pow_add]; field_simp

theorem exists_carry : ∃ C : ℝ, 1 ≤ C ∧ ∀ {Ω : Type} [Finite Ω] [Nonempty Ω] {t : ℕ} {r : ℝ}
    {F : Finset B.Torus} {c : Ω → B.Torus}, 0 ≤ r → (∀ x, B.ϖ ^ t • c x = 0) →
    (∀ x, ∃ y ∈ F, B.len t (c x - y) ≤ 10 * (1 + r) * B.radius) →
    400 * logRange c ≤ C * (log (2 + r) + log F.card) := by
  classical
  obtain ⟨G, hG, growth⟩ := B.exists_log_card_ball_le
  have hR := B.one_le_radius
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (13 * B.radius) one_lt_two
  have one : 1 ≤ G * (m + 1) := one_le_mul_of_one_le_of_one_le hG (by simp)
  refine ⟨400 * (G * (m + 1)), by linarith, fun {Ω _ _ t r F c} hr digits few => ?_⟩
  set ρ := 10 * (1 + r) * B.radius + B.radius with hρ
  have mem (x) : c x ∈ (F ×ˢ B.ball ρ).image fun a => B.round t a.1 + B.toTorus (B.emb a.2 / B.radix ^ t) := by
    obtain ⟨y, hy, le⟩ := few x
    obtain ⟨a, ha, eq⟩ := B.exists_of_len_le (t := t) (x := c x - y + (y - B.round t y)) (by simp [smul_sub, digits])
      ((B.len_add_le ..).trans (add_le_add le (B.len_sub_round_le ..)))
    exact Finset.mem_image.2 ⟨(y, a), Finset.mk_mem_product hy ha, by simp [eq]⟩
  have pos := Finset.card_pos.2 ⟨_, mem (Classical.arbitrary _)⟩
  have ne := (pos.trans_le Finset.card_image_le).ne'
  have le := logRange_le_log_ncard (Finset.finite_toSet _) mem
  rw [Set.ncard_coe_finset] at le
  replace le := le.trans (log_le_log (Nat.cast_pos.2 pos) (Nat.cast_le.2 Finset.card_image_le))
  rw [Finset.card_product] at le ne
  rw [Nat.cast_mul, log_mul (Nat.cast_ne_zero.2 (left_ne_zero_of_mul ne))
    (Nat.cast_ne_zero.2 (right_ne_zero_of_mul ne))] at le
  have big : log (2 + ρ) ≤ log ((2 + r) ^ (m + 1)) := log_le_log (by positivity) (by
    have : (2 : ℝ) ^ m ≤ (2 + r) ^ m := by gcongr; linarith
    rw [pow_succ]; nlinarith)
  rw [log_pow] at big
  push_cast at big
  nlinarith [growth ρ (by positivity), log_natCast_nonneg F.card]

def carry : ℝ := B.exists_carry.choose

theorem one_le_carry : 1 ≤ B.carry := B.exists_carry.choose_spec.1

end FontaineMazurTheory.Boxes.Base
