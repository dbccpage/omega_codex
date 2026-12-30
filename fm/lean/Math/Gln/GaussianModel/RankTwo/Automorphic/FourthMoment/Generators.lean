import Gln.GaussianModel.RankTwo.Automorphic.FourthMoment.Defs
import Gln.GaussianModel.RankTwo.Automorphic.CharacterFamilies.Kernel

noncomputable section
namespace Automorphic.Fourth
open NumberField Finset Module Filter
open Family (box ball mem_box mem_ball)
open Real (exp log)
open scoped Classical
variable {F : Type} [Field F] [NumberField F] {ν : 𝓞 F} {C t : ℝ}

theorem sum_fibres_le {ι κ : Type} [DecidableEq κ] {s : Finset ι} {t : Finset κ} (φ : ι → κ) {f : κ → ℝ} {M : ℝ} (p : ∀ b, 0 ≤ f b)
    (m : ∀ i ∈ s, φ i ∈ t) (h : ∀ b, #{i ∈ s | φ i = b} ≤ M) : ∑ i ∈ s, f (φ i) ≤ M * ∑ b ∈ t, f b := by
  rw [← sum_fiberwise_of_maps_to' m, mul_sum]
  exact sum_le_sum fun b _ => by simpa using mul_le_mul_of_nonneg_right (h b) (p b)

variable (F) in
theorem one_le_degree : (1 : ℝ) ≤ finrank ℚ F := mod_cast finrank_pos

theorem pos_eq_sum (n : ν ≠ 0) : pos ν = ∑ v : InfinitePlace F, v.mult * log (v ν) := by
  rw [pos, ← Family.prod_place, Real.log_prod (by simp [n])]; simp

theorem pos_sub_eq (n : ν ≠ 0) (t) : pos ν - finrank ℚ F * t = ∑ v : InfinitePlace F, v.mult * (log (v ν) - t) := by
  simp only [pos_eq_sum n, ← InfinitePlace.sum_mult_eq, Nat.cast_sum, sum_mul, mul_sub, sum_sub_distrib]

theorem abs_pos_sub (h : ν ∈ box F C (t / finrank ℚ F)) : |pos ν - t| ≤ finrank ℚ F * C := by
  have := one_le_degree F
  obtain ⟨n, h⟩ := mem_box.1 h
  grw [← mul_div_cancel₀ t (b := (finrank ℚ F : ℝ)) (by positivity), pos_sub_eq n, abs_sum_le_sum_abs]
  conv_rhs => rw [← InfinitePlace.sum_mult_eq, Nat.cast_sum, sum_mul]
  gcongr with v; grw [abs_mul, h, Nat.abs_cast]

theorem card_associates {s : Finset (𝓞 F)} (h : ∀ μ ∈ s, ∀ ν ∈ s, ν ≠ 0 ∧ Ideal.span {μ} = .span {ν} ∧
    ∀ v : InfinitePlace F, log (v μ) ≤ log (v ν) + C) : #s ≤ #(ball F (exp C)) := by
  obtain rfl | ⟨ν, m⟩ := s.eq_empty_or_nonempty
  · simp
  refine card_le_card_of_surjOn (ν * ·) fun μ k => ?_
  obtain ⟨n, e, le⟩ := h μ k ν m
  obtain ⟨u, rfl⟩ := Ideal.span_singleton_eq_span_singleton.1 e.symm
  refine ⟨u, mem_ball.2 fun v => Real.le_exp_of_log_le ?_, rfl⟩
  simpa [Real.log_mul, n] using le v

theorem card_generators (C t 𝔮) : #{μ ∈ box F C t | Ideal.span {μ} = 𝔮} ≤ #(ball F (exp (2 * C))) := card_associates fun μ m ν n => by
  simp only [mem_filter, mem_box, abs_le] at m n
  exact ⟨n.1.1, m.2.trans n.2.symm, fun v => by linarith [(m.1.2 v).2, (n.1.2 v).1]⟩

variable (F) in
theorem card_generators_ball : ∃ M ≥ 0, ∀ t ≥ 0, ∀ 𝔮, #{μ ∈ ball F (exp t) | μ ≠ 0 ∧ Ideal.span {μ} = 𝔮} ≤ M * exp (t / 100) := by
  obtain ⟨r, e⟩ : ∃ r, r = Fintype.card (InfinitePlace F) := ⟨_, rfl⟩
  have o := one_le_degree F
  have o' : (1 : ℝ) ≤ r := mod_cast e ▸ Fintype.card_pos
  refine ⟨#(ball F (exp 1)) * (100 * r * finrank ℚ F) ^ r, by positivity, fun t p 𝔮 => ?_⟩
  have le {μ} (m : μ ∈ ball F (exp t)) (n : μ ≠ 0) (v : InfinitePlace F) : 0 ≤ t - log (v μ) :=
    sub_nonneg.2 ((Real.log_le_iff_le_exp (v.pos_iff.2 (by simpa))).2 (mem_ball.1 m v))
  have : #{μ ∈ ball F (exp t) | μ ≠ 0 ∧ Ideal.span {μ} = 𝔮} ≤ #(ball F (exp 1)) *
      #(Fintype.piFinset fun _ : InfinitePlace F => Iic ⌊finrank ℚ F * t⌋₊) := by
    refine card_le_mul_card_image_of_maps_to (f := fun (μ : 𝓞 F) (v : InfinitePlace F) => ⌊t - log (v μ)⌋₊) (fun μ m => ?_) _
      fun b _ => card_associates fun μ m ν n => ?_
    · obtain ⟨m, n, -⟩ := mem_filter.1 m
      refine Fintype.mem_piFinset.2 fun v => mem_Iic.2 (Nat.floor_mono ?_)
      have a := single_le_sum (fun (v : InfinitePlace F) _ => mul_nonneg v.mult.cast_nonneg (le m n v)) (mem_univ v)
      have b := congrArg (-·) (pos_sub_eq n t)
      simp only [← sum_neg_distrib, ← mul_neg, neg_sub] at b
      nlinarith [le m n v, v.one_le_mult, show 0 ≤ pos μ from Real.log_natCast_nonneg _]
    · simp only [mem_filter] at m n
      refine ⟨n.1.2.1, m.1.2.2.trans n.1.2.2.symm, fun v => ?_⟩
      have := Nat.floor_le (le m.1.1 m.1.2.1 v)
      rw [congrFun (m.2.trans n.2.symm) v] at this
      linarith [Nat.lt_floor_add_one (t - log (v ν))]
  have l : (⌊finrank ℚ F * t⌋₊ + 1 : ℝ) ≤ 100 * r * finrank ℚ F * exp (t / 100 / r) := by
    grw [Nat.floor_le (by positivity), ← Real.add_one_le_exp]; field_simp; nlinarith
  grw [this]
  simp only [Fintype.card_piFinset, Nat.card_Iic, prod_const, card_univ, ← e]
  push_cast; grw [l, mul_pow _ (exp _), ← Real.exp_nat_mul, mul_div_cancel₀ _ (by positivity), ← mul_assoc]

variable (F)

theorem exists_round : ∃ c > 0, ∀ x : F, ∃ γ : 𝓞 F, ∀ v : InfinitePlace F, v (x - γ) ≤ c := by
  let b := integralBasis F
  obtain ⟨c, h⟩ := Finite.exists_le fun v : InfinitePlace F => ∑ i, v (b i)
  refine ⟨max c 1, by positivity, fun x => ⟨∑ i, ⌊b.repr x i⌋ • RingOfIntegers.basis F i, fun v => le_max_of_le_left (le_trans ?_ (h v))⟩⟩
  refine le_of_eq_of_le (b := v (∑ i, Int.fract (b.repr x i) • b i)) (congrArg v ?_) ((v.1.sum_le ..).trans (sum_le_sum fun i _ => ?_))
  · simp only [Int.fract, sub_smul, sum_sub_distrib, b.sum_repr]; simp [b, Rat.smul_def]
  · change v _ ≤ _
    rw [Rat.smul_def, map_mul, v.map_ratCast, ← Rat.norm_cast_real]
    exact mul_le_of_le_one_left (by positivity) (by simpa [Int.abs_fract] using (Int.fract_lt_one (b.repr x i : ℝ)).le)

theorem le_card_ball : ∃ c > 0, ∀ᶠ R : ℝ in atTop, (c * R) ^ finrank ℚ F ≤ #(ball F R) := by
  obtain ⟨c, p, h⟩ := exists_round F
  refine ⟨(2 * c)⁻¹, by positivity, (eventually_ge_atTop (2 * c)).mono fun R le => ?_⟩
  have o : 1 ≤ (2 * c)⁻¹ * R := (one_le_inv_mul₀ (by positivity)).2 le
  obtain ⟨m, a, b⟩ : ∃ m : ℕ, (2 * c)⁻¹ * R ≤ m ∧ m * c ≤ R := ⟨_, Nat.le_ceil _, by grw [Nat.ceil_lt_add_one (by linarith)]; field_simp; linarith⟩
  have n : m ≠ 0 := by rintro rfl; simp only [Nat.cast_zero] at a; linarith
  refine (pow_le_pow_left₀ (by linarith) a _).trans (mod_cast ?_)
  rw [← Family.card_residues, ← Nat.card_eq_finsetCard]
  refine Nat.card_le_card_of_surjective (fun μ => Ideal.Quotient.mk _ μ.1) (Ideal.Quotient.mk_surjective.forall.2 fun μ => ?_)
  obtain ⟨γ, h⟩ := h (μ / m)
  refine ⟨⟨μ - m * γ, mem_ball.2 fun v => ?_⟩, Ideal.Quotient.eq.2 (by simp [Ideal.mem_span_singleton])⟩
  grw [← b, ← h v, ← v.map_natCast, ← map_mul, mul_sub, mul_div_cancel₀ _ (mod_cast n)]; simp

theorem exists_cone : ∃ D, ∀ 𝔫 ≠ ⊥, ∃ 𝔞 ∈ ideals F (exp D), ∃ ν ≠ 0, 𝔞 * 𝔫 = .span {ν} ∧ cone F (logs (pos ν) ν) = 1 := by
  have o := one_le_degree F
  obtain ⟨c, p, round⟩ := exists_round F
  obtain ⟨D, h⟩ := Family.exists_small_partner (F := F)
  obtain ⟨C, gen⟩ := Family.exists_generator F 0
  refine ⟨finrank ℚ F * (log (8 * c * exp C + 1) + 1) + D, fun 𝔫 n => ?_⟩
  obtain ⟨𝔞, small, μ, z, e⟩ := h 𝔫 n
  obtain ⟨t, eq⟩ : ∃ t, finrank ℚ F * t = pos μ := ⟨_, mul_div_cancel₀ _ (by positivity)⟩
  have t0 : 0 ≤ t := by nlinarith [show 0 ≤ pos μ from Real.log_natCast_nonneg _]
  obtain ⟨ν, m, e'⟩ := gen t μ z (by rw [eq, pos]; simp)
  obtain ⟨X, a, b⟩ : ∃ X : ℕ, 8 * c * exp (C + t) ≤ X ∧ X ≤ (8 * c * exp C + 1) * exp t :=
    ⟨_, Nat.le_ceil _, by grw [Nat.ceil_lt_add_one (by positivity), Real.exp_add]; linarith [Real.one_le_exp t0]⟩
  have X0 : (0 : ℝ) < X := a.trans_lt' (by positivity)
  have X1 : X ≠ 0 := mod_cast X0.ne'
  obtain ⟨γ, near⟩ := round (X / ν)
  have ν0 : (ν : F) ≠ 0 := by simpa using (mem_box.1 m).1
  have close (v : InfinitePlace F) : ‖v.embedding (γ * ν : 𝓞 F) / X - 1‖ ≤ 1 / 8 := by
    have : ((γ * ν : 𝓞 F) / X - 1 : F) = -((X / ν - γ) * ν / X) := by push_cast; field_simp; ring
    rw [← map_natCast v.embedding, ← map_div₀, ← map_one v.embedding, ← map_sub, this, map_neg, norm_neg, v.norm_embedding_eq]
    grw [map_div₀, map_mul, v.map_natCast, near, mem_ball.1 (mem_filter.1 m).1 v, div_le_iff₀ X0]; linarith
  have e'' : Ideal.span {γ} * 𝔞 * 𝔫 = .span {γ * ν} := by rw [mul_assoc, e, e', Ideal.span_singleton_mul_span_singleton]
  generalize γ * ν = κ at close e''
  have k0 : κ ≠ 0 := by rintro rfl; have := close Units.dirichletUnitTheorem.w₀; norm_num at this
  have l : ‖logs (finrank ℚ F * log X) κ‖ ≤ 1 / 4 := (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun v => by
    have := Complex.norm_log_one_add_half_le_self ((close v).trans (by norm_num))
    have e := Complex.log_mul_ofReal _ (inv_pos.2 X0) (v.embedding κ) (by simpa)
    rw [Complex.ofReal_inv, Complex.ofReal_natCast, ← div_eq_mul_inv, Real.log_inv, Complex.ofReal_neg, neg_add_eq_sub] at e
    rw [add_sub_cancel, e] at this
    rw [logs, mul_div_cancel_left₀ _ (by positivity)]; linarith [close v]
  have d := abs_pos_sub (mem_box_logs k0 l)
  have split {𝔞 μ} (e : 𝔞 * 𝔫 = .span {μ}) (z : μ ≠ 0) : 𝔞 ≠ ⊥ ∧ pos μ = log 𝔞.absNorm + log 𝔫.absNorm := by
    have a := (GaussianFoundations.Statement.Hecke.ne_bot_of_mul e z).1
    exact ⟨a, by rw [pos, ← e, map_mul, Nat.cast_mul, Real.log_mul (absNorm_pos a).ne' (absNorm_pos n).ne']⟩
  refine ⟨_, mem_ideals.2 ⟨(split e'' k0).1, Real.le_exp_of_log_le ?_⟩, κ, k0, e'', (cone F).one_of_mem_closedBall ?_⟩
  · have := Real.log_le_log X0 b
    rw [Real.log_mul (by positivity) (by positivity), Real.log_exp] at this
    nlinarith [(split e'' k0).2, (split e z).2, (abs_le.1 d).2, (Real.log_le_self (Nat.cast_nonneg _)).trans (Nat.cast_le.2 small)]
  refine mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg (cone F).rIn_pos.le).2 fun v => ?_)
  have : logs (pos κ) κ v = logs (finrank ℚ F * log X) κ v - ((pos κ - finrank ℚ F * log X) / finrank ℚ F : ℝ) := by
    simp only [logs, sub_div, Complex.ofReal_sub]; ring
  grw [this, norm_sub_le, norm_le_pi_norm (logs _ _), l, Complex.norm_real, Real.norm_eq_abs, abs_div, d, Nat.abs_cast,
    mul_div_cancel_left₀ _ (by positivity)]
  norm_num [cone]

end Automorphic.Fourth
