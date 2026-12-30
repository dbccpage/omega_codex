import Gln.Reciprocity.FontaineMazur.FineMarks.Noise.NoiseBoxCases
import Gln.Reciprocity.FontaineMazur.Boxes.Tight.Main

noncomputable section

open Real Filter NumberField CatZeroCone EuclideanCone FontaineMazurTheory.Traces FontaineMazurTheory.Boxes
open scoped BigOperators NNReal RealInnerProductSpace

namespace FontaineMazurTheory.Fine.FibrePointBoxesNoise

variable {Γ : Type} [Group Γ] {B : Base} {W : FrobeniusSetting Γ} (T : Member B W)

namespace Agree

abbrev datum (P : Points) (k : ℕ) (g : Γ) := lineNoiseFibrePoint P k (2 * k) (T.ρ g T.vec) (T.coord g)

theorem norm_datum (P : Points) (k : ℕ) (g : Γ) : ‖datum T P k g‖ = √(k * B.unit) := by
  rw [← norm_lineInfoSubWhole_sq P (T.coord_vec g) (show k ≤ 2 * k by omega), sqrt_sq (EuclideanCone.norm_nonneg _)]

theorem neg_sqrt_le_inner_datum_reading (P : Points) [P.Descends] (k : ℕ) (g g' : Γ) {a : 𝓞 B.E} {r : ℝ}
    (value : algebraMap _ _ a = T.reader.form g' (T.ρ g T.vec)) (le : ‖B.emb a‖ ≤ r) :
    -(√(k * B.unit) * √(B.carry * log (2 + B.radius * r))) ≤
      ⟪datum T P k g, P.reading k (B.read (2 * k) (T.reader.form g'))⟫ := by
  have two : k ≤ 2 * k := by omega
  set ξ := B.read (2 * k) (T.reader.form g') with hξ
  set κ := lineGauge k (2 * k) (T.ρ g T.vec) (T.coord g) with hκ
  have fills : Fills k fun f => ξ (κ f) := fills_of_translate fun b hb => by
    obtain ⟨c, rfl⟩ := exists_frac_eq hb
    obtain ⟨f, rfl⟩ := T.reader.surjective g' c
    refine ⟨Submodule.Quotient.mk (B.gen ^ k • f), fun x => ?_⟩
    have : B.shift (2 * k) k (B.atLevel _ (T.coord g) (Submodule.Quotient.mk (B.gen ^ k • f))) = 0 := by
      rw [B.atLevel_mk, shift_mk_of_le two, map_smul, B.mk_eq_zero]
      exact ⟨_, rfl⟩
    rw [hκ, lineGauge, map_add, map_add, this, add_zero, add_sub_right_comm, map_add, lineGauge, add_right_inj, hξ,
      B.read_mk, map_smul, smul_eq_mul, two_mul, B.frac_pow_mul]
  have near := P.dist_reading_sq_le (F := {0}) (r := B.radius * r) (T.reader.fills two g') fills fun x => ⟨0, by simp, by
    rw [sub_zero, ← hξ, ← map_sub, hκ, lineGauge, sub_sub_cancel, mul_one_eq, B.along_mk, hξ, B.read_mk, map_smul,
      ← value, smul_eq_mul, ← map_mul, B.frac_algebraMap, map_mul, B.emb_integer]
    generalize B.shift (2 * k) k (B.atLevel _ (T.coord g) x) = z
    refine (B.len_toTorus_le _ _).trans (le_trans (le_of_eq (congrArg _ ?_)) (norm_mul_le_of_le (B.norm_seed_le z) le))
    ext w
    have := B.radix_ne_zero w
    simp only [Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
    field_simp
    ring⟩
  have zero : ⟪datum T P k g, _⟫ = 0 :=
    P.inner_noise_reading fills (isFrame_lineGauge (T.coord_vec g) two).right fun _ _ => congrArg ξ
  have h := (abs_le.1 (P.innerPairing.abs_pair_sub_le_right (datum T P k g) (P.reading k ξ)
    (P.reading k fun f => ξ (κ f)))).1
  simp only [Points.innerPairing_pair, zero, sub_zero, norm_datum] at h
  refine le_trans ?_ h
  gcongr
  exact le_sqrt_of_sq_le (by simpa using near)

theorem exists_le_inner_low (A : ℕ) : ∃ e, (scale T).Small e ∧ ∀ c : Case T, 0 ≤ e c ∧ ∀ X : ℝ, IsLarge W X →
    X ≤ (2 * c.k) ^ A → ∀ g, -e c ≤ ⟪datum T c.S.toPoints c.k g, T.reader.box c.S c.k (2 * c.k) c.b X g⁻¹⟫ := by
  obtain ⟨C, hC⟩ := T.isIntegralVector
  obtain ⟨w, hw⟩ := T.reader.exists_weight_le
  have := B.one_le_carry
  have := B.one_le_radius
  have small : (scale T).Small fun c => log (2 + B.radius * (3 * (2 * c.k) ^ A) ^ C) :=
    (((scale T).small_const (log (2 + B.radius * (3 * 2 ^ A) ^ C))).add (small_log.const_mul (A * C : ℕ))).mono fun c => by
      have k := c.one_le
      rw [← log_pow, ← log_mul (by positivity) (by positivity)]
      refine log_le_log (by positivity) ?_
      have := one_le_pow₀ (n := A * C) k
      simp only [mul_pow, ← pow_mul]
      linarith
  refine ⟨_, (((small.const_mul B.carry).short_sqrt.mul_sqrt (bounded_mul B.unit)).const_mul w).const_mul 4,
    fun c => ⟨by positivity, fun X large le g => ?_⟩⟩
  refine le_trans ?_ ((T.reader.isBarycentre_box c.S _ _ c.b_pos large.pos _).test (c.S.noise_heightLE_infoSubWhole _))
  refine le_trans ?_ (c.S.le_integral (c := -(w * (√(c.k * B.unit) *
    √(B.carry * log (2 + B.radius * (3 * (2 * c.k) ^ A) ^ C))))) fun p hp v => ?_)
  · rw [mul_neg, mul_comm √_, mul_comm B.unit]
    grw [Window.weight_le_four le_rfl large.pos]
  obtain ⟨a, value, ha⟩ := hC (large.isFrob hp v) g
  have := large.pos
  grw [large.le_three_mul hp, le] at ha
  rw [inv_inv, AdicRep.Reader.mark, EuclideanCone.inner_smul_right]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (neg_sqrt_le_inner_datum_reading T _ c.k g _ value ha) (NNReal.coe_nonneg _))
  rw [mul_neg]
  gcongr
  exact_mod_cast hw _

theorem expect_add {ι : Type} [Fintype ι] [Nonempty ι] (f : ι → ℝ) (a : ℝ) : 𝔼 i, f i + a = 𝔼 i, (f i + a) := by
  simp [Finset.expect_add_distrib]

theorem eventually_level : ∀ᶠ c : Case T in comap Case.X atTop, c.S.level ≤ T.kernel (2 * c.k) :=
  (eventually_size_pow_le T 2 1).mono fun c h => c.sees.kernel _ (by simpa using h)

theorem exists_le_pair : ∃ e, (scale T).Small e ∧ ∀ᶠ c : Case T in comap Case.X atTop, ∀ p ∈ window 1 c.X,
    𝔼 v : c.S.Place p, max 0 (-(c.S.atDepth v (c.b * c.k)).pair (datum T c.S.toPoints c.k (c.γ⁻¹ * c.S.frob v))
      (T.reader.box c.S c.k (2 * c.k) c.b c.X c.γ)) ≤ e c := by
  obtain ⟨C, hC⟩ := T.reader.box_congruent W
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.1 (eventually_isLarge W)
  obtain ⟨A, hA, CA⟩ := (((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually_ge_atTop X₀).and
    (eventually_ge_atTop (1 + 3 * C))).exists
  obtain ⟨e, small, he⟩ := exists_le_inner_low T (A + 2)
  obtain ⟨F, hF⟩ := T.isBalanced.box_flat T.isIntegral (A + 2)
  refine ⟨_, small.add ((((scale T).short_const 1).add (small_rpow F (a := 9 / 10) (by norm_num)).short_sqrt).mul_sqrt
    (bounded_mul B.unit)), ?_⟩
  filter_upwards [eventually_level T, eventually_size_pow_le T 2 F] with c level hX p hp
  have k := c.one_le
  have k' := c.k_pos
  have b := c.b_pos
  have X := c.large.pos
  have K : (1 : ℝ) ≤ 2 * c.k := by linarith
  obtain ⟨prime, Xp, -⟩ := mem_window.1 hp
  have p0 := X.trans_le Xp
  obtain ⟨X', eq⟩ : ∃ X' : ℝ, p * X' = c.X * (2 * c.k) ^ (A + 2) := ⟨_, mul_div_cancel₀ _ p0.ne'⟩
  have high : X' ≤ (2 * c.k) ^ (A + 2) := le_of_mul_le_mul_left (by grw [eq, Xp]) p0
  have low : (2 * c.k) ^ A ≤ X' := le_of_mul_le_mul_left (by
    rw [eq, add_comm, pow_add, ← mul_assoc]
    gcongr
    grw [c.large.le_three_mul hp, ← k]
    linarith) p0
  have large := hX₀ X' (by grw [hA, ← low, ← k, mul_one])
  set Λ : ℝ := (2 * c.k : ℕ) + 2 with hΛ
  have Λ1 : 1 ≤ Λ := by push_cast [hΛ]; linarith
  have log0 := log_nonneg Λ1
  have room : c.k * (Λ + log Λ) ^ C ≤ X' := by
    grw [← low, ← pow_le_pow_right₀ K CA, pow_add, pow_mul]
    gcongr
    · linarith
    · have := le_self_pow₀ k three_ne_zero
      push_cast at hΛ
      linarith [log_le_self (zero_le_one.trans Λ1)]
  have congruent := hC c.S (show c.k ≤ 2 * c.k by omega) level (Λ := Λ) (X := X') (δ := c.b * c.k) le_rfl b
    (by grw [← room, ← k, one_mul, ← log0, add_zero]) (by positivity) (by rw [mul_assoc]; gcongr) prime
    (c.large.good hp) 1 fun v => (c.S.frob v)⁻¹ * c.γ
  simp only [pow_one, mul_inv_cancel_left, eq] at congruent
  have logK := log_nonneg K
  have flat := le_sqrt_of_sq_le <| hF c.S level k' (by omega) (Nat.le_self_pow (by omega) _) b b
    (X := c.X * (2 * c.k) ^ (A + 2)) (hX.trans (le_mul_of_one_le_right X.le (one_le_pow₀ K))) hX
    (by rw [log_mul X.ne' (by positivity), add_sub_cancel_left, log_pow, abs_of_nonneg (by positivity)])
    (by rw [sub_self, abs_zero]; positivity) c.γ
  grw [← flat, ← congruent.trans (inv_le_one_of_one_le₀ Λ1)]
  rw [expect_add, Finset.expect_mul, ← Fintype.expect_const (ι := c.S.Place p) (e c), ← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun v _ => max_le (add_nonneg (he c).1
    (mul_nonneg (add_nonneg (Points.Pairing.inducedDist_nonneg ..) dist_nonneg) (sqrt_nonneg _))) ?_
  have h := (he c).2 X' large high (c.γ⁻¹ * c.S.frob v)
  rw [mul_inv_rev, inv_inv] at h
  rw [mul_comm B.unit, ← norm_datum T c.S.toPoints c.k (c.γ⁻¹ * c.S.frob v)]
  have key (β : c.S.Pairing) (x y y' y'' : c.S.Point (T.Reg (2 * c.k))) (h : -e c ≤ ⟪x, y⟫) :
      -β.pair x y'' ≤ e c + (β.dis y y' + dist y' y'') * ‖x‖ := by
    linarith [β.inner_le_pair x y, le_of_abs_le (β.abs_pair_sub_le_norm_mul_pairingDist x y y'),
      le_of_abs_le (β.abs_pair_sub_le_right x y' y'')]
  exact key _ _ _ _ _ h

variable {T} in
abbrev upper (c : Case T) :=
  c.S.relabel (T.act (2 * c.k) c.γ) (T.reader.box c.S c.k (2 * c.k) c.b c.X c.γ) ∔ c.S.neg _

theorem small_gain : (scale T).Small fun c => T.rank * B.unit * c.k - c.S.gain (window 1 c.X) (c.b * c.X)
    (fun _ v => T.elementNoiseWeight (c.S.frob v) • datum T c.S.toPoints c.k (c.S.frob v)) (upper c) := by
  obtain ⟨e', small, he⟩ := exists_le_pair T
  obtain ⟨e, small, nonneg, le⟩ := small.exists_nonneg
  set n := (T.coarse.index : ℝ) with hn
  have n0 : 0 < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero)
  have := B.unit_pos
  refine small_of_le ((small_weight T).add (((small.add ((scale T).small_const (n * B.unit / 2))).const_mul n).const_mul 4))
    (he.mono fun c he => ?_)
  have k := c.one_le
  have b := c.b_pos
  have X := c.large.pos
  have := nonneg c
  grw [← Window.weight_le_four le_rfl X]
  rw [sub_add, sub_le_sub_iff_left, sub_le_comm, ← c.S.integral_const, ← c.S.integral_mul_const, Model.gain,
    ← c.S.integral_sub]
  refine c.S.integral_mono_mean fun p hp => ?_
  obtain ⟨-, Xp, -⟩ := mem_window.1 hp
  have p0 := X.trans_le Xp
  grw [Fintype.expect_const, ← le, ← he p hp]
  rw [expect_add, Finset.mul_expect]
  refine Finset.expect_le_expect fun v _ => ?_
  rw [c.S.pair_smul, ← mul_sub, Member.elementNoiseWeight]
  split_ifs
  swap
  · rw [NNReal.coe_zero, zero_mul]; positivity
  rw [NNReal.coe_natCast, ← hn]
  gcongr
  have swap := c.S.swap v (θ := n / c.k) (δ := c.b * c.k) (δ' := n * (c.b * c.X / p)) (by positivity) (by positivity)
    (by grw [Xp]; apply le_of_eq; field_simp) (datum T c.S.toPoints c.k (c.S.frob v)) (upper c)
  have move := relabel_act_lineInfoSubWhole c.S.toPoints T.toAdicRep (show c.k ≤ 2 * c.k by omega) c.γ
    (T.ρ (c.γ⁻¹ * c.S.frob v) T.vec) (T.coord_mul c.γ (c.γ⁻¹ * c.S.frob v))
  rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left] at move
  rw [Points.Pairing.pair_coneAdd_neg, mass_lineInfoSubWhole _ (T.coord_vec _) (by omega),
    norm_lineInfoSubWhole_sq _ (T.coord_vec _) (by omega), show n / c.k * (c.k * B.unit) = n * B.unit by field_simp] at swap
  grw [← le_max_right, ← Points.Pairing.pair_relabel _ (T.act _ c.γ) (datum ..), move]
  linarith

theorem small_inner : (scale T).Small fun c =>
    T.rank * B.unit * c.k + ‖upper c‖ ^ 2 - 2 * ⟪upper c, c.lower fun _ => datum T c.S.toPoints c.k⟫ := by
  obtain ⟨C, hC⟩ := T.isBalanced.box_tight T.isIntegral
  refine small_of_le (((((small_gain T).add (small_rpow C (a := 7 / 8) (by norm_num))).add
    ((scale T).small_const C)).const_mul 2).add (small_rpow C (a := 3 / 4) (by norm_num))) ?_
  filter_upwards [eventually_level T, eventually_size_pow_le T 4 C] with c level hX
  obtain ⟨-, norm, mass, height⟩ := hC c.S level c.k_pos (by omega) c.b_pos (le_trans (by push_cast; apply le_of_eq; ring) hX) c.γ
  have test := (c.isBarycentre fun _ => datum T c.S.toPoints c.k).gain_le
    (c.S.height_coneAdd (c.S.height_relabel height (T.act _ c.γ)) (c.S.height_neg _))
  rw [add_zero, mul_div_cancel_left₀ _ (mul_pos c.b_pos c.large.pos).ne'] at test
  have e : ‖upper c‖ ^ 2 = _ := norm_coneAdd_sq ..
  simp only [Points.norm_relabel, Points.inner_neg, Points.mass_relabel, Points.norm_neg_sq, T.log_card_reg] at e
  push_cast at e
  linarith [le_of_abs_le norm, (abs_le.1 mass).1]

end Agree

theorem short_dist_lineInfoSubWhole_box : (scale T).Short fun c =>
    dist (c.lower fun _ g => lineNoiseFibrePoint c.S.toPoints c.k (2 * c.k) (T.ρ g T.vec) (T.coord g))
      (c.S.relabel (T.act (2 * c.k) c.γ) (T.reader.box c.S c.k (2 * c.k) c.b c.X c.γ) ∔ c.S.neg _) :=
  ((Agree.small_inner T).add (small_norm_sq fun c => isOver_lineInfoSubWhole T c.S (show c.k ≤ 2 * c.k by omega))).mono
    fun c => by
      dsimp only
      rw [dist_comm, dist_sq_eq]
      linarith

theorem small_sub_norm_lower_lineInfoSubWhole_sq : (scale T).Small fun c => T.rank * B.unit * c.k -
    ‖c.lower fun _ g => lineNoiseFibrePoint c.S.toPoints c.k (2 * c.k) (T.ρ g T.vec) (T.coord g)‖ ^ 2 :=
  (Agree.small_inner T).mono fun c => by
    have := sq_nonneg (dist (Agree.upper c) (c.lower fun _ => Agree.datum T c.S.toPoints c.k))
    rw [dist_sq_eq] at this
    linarith

end FontaineMazurTheory.Fine.FibrePointBoxesNoise
