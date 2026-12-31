import Gln.Reciprocity.FontaineMazur.FineMarks.Noise.NoPoleBoundedDepth

noncomputable section

open Function Real Filter CatZeroCone EuclideanCone FontaineMazurTheory.Traces FontaineMazurTheory.Boxes
open scoped NNReal RealInnerProductSpace BigOperators

namespace FontaineMazurTheory.Fine.FibrePointBoxesNoise

variable {Γ : Type} [Group Γ] {B : Base} {W : FrobeniusSetting Γ} (T : Member B W) (P : Points) {k N : ℕ} {X : ℝ}

abbrev twisted : AdicRep Γ B where
  M := T.M
  ρ := ⟨⟨fun g => T.χ g ^ T.w • T.ρ g, by simp⟩, fun a b => by simp [smul_smul, mul_pow, mul_comm]⟩
  coarse := T.coarse
  coarse_fixes h hh f := by
    obtain ⟨f', eq⟩ := T.coarse_fixes h hh f
    obtain ⟨x, hx⟩ := (T.χ_coarse h hh).trans (sub_one_dvd_pow_sub_one _ T.w)
    refine ⟨x • f + T.χ h ^ T.w • f', ?_⟩
    change T.χ h ^ T.w • T.ρ h f = _
    rw [eq, sub_eq_iff_eq_add.1 hx]
    module

theorem twisted_act (h : Γ) (x : T.Reg k) : (twisted T).act k h x = T.χ h ^ T.w • T.act k h x := by
  induction x using Base.Level.ind; rfl

theorem level_le_twisted {S : W.Stage} (sees : T.Sees S X) (le : k ≤ X) : S.level ≤ (twisted T).kernel k :=
  fun h hh => ⟨sees.coarse hh, Equiv.ext fun x => by
    obtain ⟨c, hc⟩ := (sees.χ k le h hh).trans (sub_one_dvd_pow_sub_one _ T.w)
    rw [twisted_act, T.act_eq_one (sees.kernel k le hh), sub_eq_iff_eq_add.1 hc, add_smul, mul_smul, B.gen_pow_smul,
      zero_add, one_smul]⟩

theorem isMark_norm_mass_twistInfoSubWhole (k : ℕ) (r : ℝ) (g : Γ) : P.IsMark (twistedFibrePoint T P k r g) ∧
    ‖twistedFibrePoint T P k r g‖ ^ 2 = k * B.unit ∧ P.mass (twistedFibrePoint T P k r g) = -(k * B.unit) := by
  unfold twistedFibrePoint
  exact isMark_norm_mass_graphInfoSubWhole P (T.coord_vec g) _

theorem twistInfoSubWhole_mul (r : ℝ) (h g : Γ) : twistedFibrePoint T P k r (h * g) =
    P.relabel ((T.act k h).prodCongr ((twisted T).act k h)) (twistedFibrePoint T P k r g) := by
  have coord (x : T.Reg k) : B.atLevel k (T.coord (h * g)) (T.rep k h x) = B.atLevel k (T.coord g) x := by
    induction x using Base.Level.ind
    simp only [T.rep_mk, B.atLevel_mk, T.coord_mul]
  have along (a : B.Digits k) : B.along k (T.ρ (h * g) T.vec) a = T.rep k h (B.along k (T.ρ g T.vec) a) := by
    induction a using Base.Level.ind
    simp only [T.rep_mk, B.along_mk, LinearMap.map_smul, map_mul, Module.End.mul_apply]
  unfold twistedFibrePoint graphNoiseFibrePoint
  refine (P.noise_relabel_infoSubWhole_eq _ fun ⟨x, x'⟩ ⟨y, y'⟩ => ?_).symm
  rw [← ((T.act k h).prodCongr ((twisted T).act k h)).apply_eq_iff_eq]
  simp only [Equiv.prodCongr_apply, Prod.mk_sub_mk, Prod.map_apply, twisted_act T h]
  simp only [T.act_apply, coord, along, B.along_smul, LinearMap.map_sub, LinearMap.map_smul, T.χ.map_mul, mul_pow,
    mul_smul, smul_sub]

theorem exists_dist_twistInfoSubWhole_le (C : ℝ) : ∃ D, ∀ (P : Points) (k : ℕ) (r r' : ℝ) g, |r - r'| * ‖B.radix‖ ^ k ≤ C →
    dist (twistedFibrePoint T P k r g) (twistedFibrePoint T P k r' g) ≤ D := by
  refine ⟨√(4 * log (B.ball (B.radius + C * B.radius + B.radius)).card), fun P k r r' g near => le_sqrt_of_sq_le ?_⟩
  have uniform (h : B.Digits k → T.Reg k) := (isGraph_line T g (f := .fst _ _)
    (j := fun c => (B.along k (T.ρ g T.vec) c, h c)) fun _ => rfl).isFrame.right
  simp only [AddMonoidHom.coe_fst] at uniform
  let z (r : ℝ) (x : T.Reg k × T.Reg k) : B.Space := r • 1 * B.toReal (B.atLevel k (T.coord g) x.1)
  unfold twistedFibrePoint graphNoiseFibrePoint
  rw [P.noise_dist_infoSubWhole]
  refine (P.dist_info_sq_le (uniform fun a => B.along k (T.ρ g T.vec) (T.χ g ^ T.w • B.mul (r • 1) k k a))
    (uniform fun a => B.along k (T.ρ g T.vec) (T.χ g ^ T.w • B.mul (r' • 1) k k a))
    (fun x => B.floor (z r' x) - B.floor (z r x)) fun x y e => Points.eq_iff_eq_of_sub_eq ?_).trans ?_
  · simp only [sub_sub_sub_cancel_left, Prod.mk_sub_mk, sub_self, B.mul_eq, Base.ofReal, ← AddMonoidHom.map_sub,
      ← smul_sub]
    rw [e]
  rw [← Set.ncard_coe_finset]
  gcongr
  refine logRange_le_log_ncard (Finset.finite_toSet _) fun x => B.mem_ball.2 ?_
  rw [map_sub, ← dist_eq_norm]
  refine (dist_triangle4 _ (z r' x) (z r x) _).trans (add_le_add_three ?_ ?_ ?_)
  · rw [dist_eq_norm']; exact B.norm_sub_floor_le _
  · simp only [dist_eq_norm', z, smul_one_mul, ← sub_smul, _root_.norm_smul, Base.toReal, norm_eq_abs]
    have := B.radius_pos
    grw [norm_mul_le, norm_pow_le, B.norm_seed_le, ← mul_assoc, near]
  · rw [dist_eq_norm]; exact B.norm_sub_floor_le _

theorem abs_multiplier_sub_le (w : ℕ) {p : ℝ} (one : 1 ≤ N) (le : N ≤ X) (le' : X ≤ p) :
    |⌈X ^ w⌉₊ / p ^ w - exp (-(w * (⌊N * (log p - log X)⌋₊ / N)))| * N ≤ 2 * w := by
  obtain rfl | pos := w.eq_zero_or_pos
  · simp
  have one : (1 : ℝ) ≤ N := mod_cast one
  have hX : 0 < X := by linarith
  have hp : 0 < p := by linarith
  have eq : X ^ w / p ^ w = exp (-(w * (log p - log X))) := by
    rw [← mul_neg, neg_sub, exp_nat_mul, exp_sub, exp_log hX, exp_log hp, div_pow]
  have nonneg := sub_nonneg.2 (log_le_log hX le')
  generalize log p - log X = u at *
  have first : |⌈X ^ w⌉₊ / p ^ w - X ^ w / p ^ w| ≤ w / N := by
    rw [← sub_div, abs_div, abs_of_pos (pow_pos hp w)]
    gcongr
    · exact (Nat.abs_ceil_sub_le (by positivity)).trans (mod_cast pos)
    · exact (le.trans le').trans (le_self_pow₀ (by linarith) pos.ne')
  have low : ⌊N * u⌋₊ / N ≤ u := (div_le_iff₀' (by positivity)).2 (Nat.floor_le (by positivity))
  have high : w * u - w * (⌊N * u⌋₊ / N) ≤ w / N := by field_simp; linarith [Nat.lt_floor_add_one (u * N)]
  have step {a b : ℝ} (h : 0 ≤ a) (h' : a ≤ b) : |exp (-b) - exp (-a)| ≤ b - a := by
    rw [abs_of_nonpos (by simpa), show -b = -a + (a - b) by ring, exp_add]
    nlinarith [add_one_le_exp (a - b), exp_pos (-a), exp_le_one_iff.2 (neg_nonpos.2 h)]
  grw [abs_sub_le _ (X ^ w / p ^ w), first, eq, step (by positivity) (by gcongr), high]
  exact le_of_eq (by field_simp; ring)

def steps (k N : ℕ) (u : ℝ) (g : Γ) : P.Point (T.Reg k × T.Reg k) :=
  T.elementNoiseWeight g • twistedFibrePoint T P k (exp (-(T.w * (⌊N * u⌋₊ / N)))) g

theorem steps_mul {h : Γ} (hh : h ∈ T.coarse) (u g) :
    steps T P k N u (h * g) = P.relabel ((T.act k h).prodCongr ((twisted T).act k h)) (steps T P k N u g) := by
  rw [steps, steps, P.relabel_smul, T.elementNoiseWeight_coarse_mul hh, twistInfoSubWhole_mul]

theorem exists_dist_steps_le : ∃ D, ∀ (S : W.Stage) {k N : ℕ} {X : ℝ}, 1 ≤ N → ‖B.radix‖ ^ k ≤ N → N ≤ X →
    dist (twistAt T S k 1 X) (S.centre (steps T S.toPoints k N) 1 X 1) ≤ D := by
  obtain ⟨D, h⟩ := exists_dist_twistInfoSubWhole_le T (2 * T.w)
  refine ⟨4 * (T.coarse.index * |D|), fun S k N X one fine le => ?_⟩
  have pos : 0 < X := (Nat.cast_pos.2 one).trans_le le
  refine ((S.isBarycentre _ 1 one_pos pos).dist_le (S.isBarycentre_centre _ one_pos pos 1)).trans
    ((S.integral_le fun p hp v => ?_).trans
      (mul_le_mul_of_nonneg_right (Window.weight_le_four le_rfl pos) (by positivity)))
  rw [inv_one, one_mul, steps, dist_smul_smul]
  gcongr
  · exact T.elementNoiseWeight_le_index _
  · exact (h _ _ _ _ _ (le_trans (by gcongr) (abs_multiplier_sub_le T.w one le (mem_window.1 hp).2.1))).trans
      (le_abs_self D)

theorem exists_isMarking {K : ℕ} (pos : 0 < K) : ∃ A : ℕ, ∀ {S X} {k : ℕ}, T.Sees S X → 1 ≤ k → k ≤ X →
    IsMarking S.toPoints S.level ((2 * k) ^ A) (exp ((2 * k) ^ A)) (steps T S.toPoints k (K ^ k)) := by
  obtain ⟨C₁, h₁⟩ := T.log_index_kernel_le
  obtain ⟨C₂, h₂⟩ := (twisted T).log_index_kernel_le
  obtain ⟨C, hC⟩ := exists_nat_ge (2 ⊔ 2 * (C₁ + C₂) ⊔ T.coarse.index ⊔ (1 + T.coarse.index) ^ 2 * (B.unit + 1) ⊔ log K : ℝ)
  simp only [sup_le_iff, and_assoc] at hC
  obtain ⟨two, index, sheets, tame, jumps⟩ := hC
  refine ⟨C + 1, fun {S X k} sees one le => ?_⟩
  have big : (C * k : ℝ) ≤ (2 * k) ^ (C + 1) :=
    mod_cast Nat.mul_le_mul (Nat.lt_pow_self (by omega)).le (by omega)
  generalize (2 * k : ℝ) ^ (C + 1) = c at *
  have one : (1 : ℝ) ≤ k := mod_cast one
  have ge : C ≤ c := by nlinarith
  have self : c ≤ exp c := by linarith [add_one_le_exp c]
  refine ⟨two.trans ge, self, (log_exp c).le, ⟨T.kernel k ⊓ (twisted T).kernel k, inferInstance,
    le_inf (sees.kernel k le) (level_le_twisted T sees le), ?_, fun h hh u g => ?_⟩,
    ⟨T.coarse, sees.coarse, by linarith, fun h hh => ⟨_, steps_mul T _ hh⟩⟩, fun u g => ?_,
    (Finset.range (K ^ k)).image fun i : ℕ => i / (K ^ k : ℕ), ?_, fun u u' nonneg le lt h g => ?_⟩
  · grw [Scale.log_natCast_mono Subgroup.index_inf_le, Scale.log_natCast_mul_le, h₁, h₂]
    nlinarith [C₁.cast_nonneg (α := ℝ), C₂.cast_nonneg (α := ℝ)]
  · rw [steps_mul T _ hh.1.1, T.act_eq_one hh.1, (twisted T).act_eq_one hh.2]
    rw [show Equiv.prodCongr (1 : Equiv.Perm (T.Reg k)) (1 : Equiv.Perm (T.Reg k)) = 1 from rfl, S.relabel_one]
  · unfold steps
    generalize exp (-_) = r
    obtain ⟨mark, norm, -⟩ := isMark_norm_mass_twistInfoSubWhole T S.toPoints k r g
    refine ((S.isTame_of_isMark mark).smul _).mono (le_trans ?_ (big.trans self))
    have nonneg := EuclideanCone.norm_nonneg (twistedFibrePoint T S.toPoints k r g)
    grw [← tame, T.elementNoiseWeight_le_index, mul_assoc]
    gcongr
    nlinarith [sq_nonneg (‖twistedFibrePoint T S.toPoints k r g‖ - 1)]
  · grw [Finset.card_image_le, Finset.card_range, ← log_le_iff_le_exp (by positivity), Nat.cast_pow, log_pow, jumps]
    linarith
  have pos : (0 : ℝ) < (K ^ k : ℕ) := by positivity
  generalize K ^ k = N at *
  have nonneg' : 0 ≤ N * u' := mul_nonneg pos.le (nonneg.trans le)
  have same : ⌊N * u⌋₊ = ⌊N * u'⌋₊ := (Nat.floor_mono (by gcongr)).antisymm (not_lt.1 fun less =>
    h _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 ((Nat.floor_lt nonneg').2 (by nlinarith))))
      ⟨(le_div_iff₀' pos).2 (Nat.lt_of_floor_lt less).le, (div_le_iff₀' pos).2 (Nat.floor_le nonneg')⟩)
  rw [steps, steps, same, dist_self, zero_pow four_ne_zero]
  exact mul_nonneg (exp_pos c).le (sub_nonneg.2 le)

theorem exists_descend : ∃ (A : ℕ) (D : ℝ), ∀ k : ℕ, 1 ≤ k → ∀ᶠ X in atTop, ∀ S, T.Sees S X →
    ∀ q : ℕ, q.Prime → q ∉ W.bad → ∀ m : ℕ,
    𝔼 v : S.Place q, (S.atDepth v (X / (2 * k) ^ A)).pair (S.info Prod.fst) (twistAt T S k 1 (q ^ (m * T.coarse.index) * X)) ≤
    𝔼 v : S.Place q, (S.atDepth v (X / (2 * k) ^ A)).pair (S.info Prod.fst) (twistAt T S k 1 X) +
      D * √(T.rank * B.unit * k) := by
  obtain ⟨K, hK⟩ := exists_nat_gt ‖B.radix‖
  have K_pos : 0 < K := mod_cast (_root_.norm_nonneg _).trans_lt hK
  obtain ⟨A, marking⟩ := exists_isMarking T K_pos
  obtain ⟨D, near⟩ := exists_dist_steps_le T
  refine ⟨A * W.exponent, 2 * D + 1, fun k one => ?_⟩
  filter_upwards [eventually_ge_atTop (k : ℝ), eventually_ge_atTop ((K ^ k : ℕ) : ℝ), eventually_gt_atTop 0,
    eventually_ge_atTop (exp ((2 * k) ^ A) ^ W.exponent)] with X h₁ h₂ pos h₃ S sees q prime good m
  have congruent := (S.congruent (marking sees one h₁) (δ := X / (2 * k) ^ (A * W.exponent)) one_pos h₃ (by positivity)
    (le_of_eq (by rw [pow_mul]; field_simp)) prime good (m * T.coarse.index)
    fun v => (S.frob v ^ (m * T.coarse.index))⁻¹).trans (inv_le_one_of_one_le₀ (one_le_exp (by positivity)))
  generalize X / (2 * k) ^ (A * W.exponent) = δ at *
  have key := (abs_le.1 (S.abs_expect_pair_sub_le congruent (y := fun _ => S.info Prod.fst) fun _ => le_rfl)).1
  have sheet (v : S.Place q) : (S.atDepth v δ).pair (S.info Prod.fst)
      (S.centre (steps T S.toPoints k (K ^ k)) 1 X (S.frob v ^ (m * T.coarse.index))⁻¹) =
      (S.atDepth v δ).pair (S.info Prod.fst) (S.centre (steps T S.toPoints k (K ^ k)) 1 X 1) := by
    have mem := T.coarse.pow_index_mem (S.frob v ^ m)
    rw [pow_mul]
    generalize (S.frob v ^ m) ^ T.coarse.index = h at mem
    let σ := (T.act k h).prodCongr ((twisted T).act k h)
    rw [S.centre_eq_relabel (z := steps T S.toPoints k (K ^ k)) (γ := 1) one_pos pos σ
      fun u g => by rw [inv_inv, inv_one, one_mul, steps_mul T _ mem]]
    conv_rhs => rw [← Points.Pairing.pair_relabel _ σ]
    rw [S.relabel_info_eq σ (Z := Prod.fst) (W := Prod.fst) fun x y => (T.act k h).apply_eq_iff_eq.symm]
  simp only [sheet, mul_inv_cancel] at key
  have near {X} := near S (k := k) (N := K ^ k) (X := X) (pow_pos K_pos k) (by push_cast; gcongr)
  have low := expect_pair_le_add ((dist_comm ..).trans_le (near h₂)) (S.info Prod.fst) q δ
  have high := expect_pair_le_add (near (X := q ^ (m * T.coarse.index) * X)
    (h₂.trans (le_mul_of_one_le_left pos.le (one_le_pow₀ (mod_cast prime.pos))))) (S.info Prod.fst) q δ
  rw [norm_info_fst] at key low high
  linarith

end FontaineMazurTheory.Fine.FibrePointBoxesNoise
