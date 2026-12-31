import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.IntersectionForm.PackingVolume

noncomputable section

namespace SteinbergRankThree.Hodge.Form
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Family

attribute [local irreducible] Family.vol Family.hull Family.inter

variable {Ω : Lin} [Tensor Ω] {V : Variety Ω} {𝓕 : Family V} {X M K : ℕ → Sys Ω} {ε : ℝ} {m : ℕ}

theorem slow_hasShare (h : 𝓕.HasShare K X 1) (x : 𝓕.Over X) : ∀ᶠ k in 𝓕.slow, 𝓕.HasShare (fun n => K n ^ k n) (fun n => X n ^ k n) 1 := by
  filter_upwards [slow_tendsto, slow_of_eventually ((eventually_gt_atTop 0).mono fun j z =>
    (h.pow x j).sub.and (Metric.tendsto_nhds.1 (h.pow x j).share (j : ℝ)⁻¹ (by positivity)))] with k t h
  exact ⟨h.mono fun _ => And.left, tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero' (by simp) (h.mono fun _ h => by simpa only [one_pow] using! h.2.le) (tendsto_inv_atTop_nhds_zero_nat.comp t))⟩

theorem tendsto_mul_const_slow (z : 0 < m) : Tendsto (fun k : ℕ → ℕ => k * fun _ => m) 𝓕.slow 𝓕.slow :=
  tendsto_comp_slow (φ := (· * m)) (fun _ p => Nat.mul_pos p z) (tendsto_id.atTop_mul_const' z)

theorem rational_scale (x : 𝓕.Rational X) (k) : (𝓕.scale k).Rational X := ⟨x.over, fun ε e =>
  have ⟨C, h⟩ := x.narrow ε e
  ⟨|C|, h.mono fun j h => h.mono fun n h => h.mono (by have := 𝓕.unit_pos n; grw [← 𝓕.unit_le_scale, ← le_abs_self]) le_rfl⟩⟩

variable (𝓕) in
def Absorbs (c ε : ℝ) (X M : ℕ → Sys Ω) : Prop := ∃ O Z, 𝓕.Rational O ∧ 𝓕.HasShare Z (O * X) 1 ∧ 𝓕.inter M O ≤ ε ∧
  (∀ᶠ j : ℕ in atTop, ∀ᶠ n in 𝓕.𝒰, V.Narrow (O n ^ j) (ε * j * 𝓕.unit n) ε) ∧
    𝓕.vol Z ≤ c * 𝓕.vol X + ε ∧ 𝓕.inter M X ≤ 𝓕.inter M Z

variable [Complete Ω]

theorem inter_scale_const (r : 𝓕.Rational M) (x : 𝓕.Rational X) (z : 0 < m) : (𝓕.scale fun _ => m).inter M X = 𝓕.inter M X / m ^ 2 := by
  have r' := rational_scale r fun _ => m
  have x' := rational_scale x fun _ => m
  have h := slow_inter (r'.pow m) (x'.pow m)
  obtain ⟨k, p, a, b⟩ := (slow_pos.and (((tendsto_mul_const_slow z).eventually (slow_inter r x)).and h)).exists
  rw [mul_comm k] at a
  simp only [Pi.mul_apply, pow_mul] at a
  rw [𝓕.scale_scale (fun _ => z) p, inter_pow_left r' (x'.pow m), inter_pow r' x'] at b
  rw [a.symm.trans b]; field

theorem vol_scale_const (x : 𝓕.Rational X) (z : 0 < m) : (𝓕.scale fun _ => m).vol X = 𝓕.vol X / m ^ 2 := by
  rw [← inter_self x, ← inter_self (rational_scale x _), inter_scale_const x x z]

theorem absorbs_self {c} (x : 𝓕.Rational X) (r : 𝓕.Rational M) (e : 0 < ε) (h : 𝓕.vol X = c * 𝓕.vol X) : Absorbs 𝓕 c ε X M :=
  ⟨1, X, .one, by simpa using .refl x.over, le_trans (by simpa using (inter_pow r x 0).le) e.le, .of_forall fun j => .of_forall fun n => by
    have := 𝓕.unit_pos n
    simpa using .one (by positivity) e.le, by linarith, le_rfl⟩

theorem frequently_absorbs (x : 𝓕.Rational X) (r : 𝓕.Rational M) (w : 0 < 𝓕.vol M) (e : 0 < ε) :
    ∃ᶠ k in 𝓕.slow, Absorbs (𝓕.scale k) (127 / 128) ε (fun n => X n ^ k n) fun n => M n ^ k n := by
  obtain v | v := (vol_nonneg x).eq_or_lt'
  · exact ((x.slow_pure.and r.up).mono fun k h => absorbs_self h.1.1.rational h.2 e (by simp [h.1.2, v])).frequently
  intro no
  obtain ⟨k, ⟨μ, big, G, g, s⟩, x, r, p, no⟩ := ((frequently_shrinks one_pos le_rfl x r v w).and_eventually (x.up.and (r.up.and
    (slow_pos.and (eventually_countable_forall.2 fun m : ℕ+ => (tendsto_mul_const_slow m.pos).eventually no))))).exists
  obtain ⟨C, narrow⟩ := g.narrow _ (half_pos e)
  obtain ⟨m, z, a, b, d⟩ := ((eventually_gt_atTop 0).and (((tendsto_vol x g).eventually_le_const (lt_add_of_pos_right _ e)).and
    (((tendsto_natCast_atTop_atTop.const_mul_atTop e).eventually_ge_atTop (C + ε / 2)).and
      ((tendsto_const_div_atTop_nhds_zero_nat ((𝓕.scale k).inter (fun n => M n ^ k n) G)).eventually_le_const e)))).exists
  apply no ⟨m, z⟩
  suffices Absorbs ((𝓕.scale k).scale fun _ => m) (127 / 128) ε ((fun n => X n ^ k n) ^ m) ((fun n => M n ^ k n) ^ m) by
    simpa only [𝓕.scale_scale p fun _ => z, Pi.pow_def, Pi.mul_apply, pow_mul, PNat.mk_coe] using this
  generalize 𝓕.scale k = 𝓖, (fun n => X n ^ k n) = Y, (fun n => M n ^ k n) = N at big g s x r a d narrow ⊢
  obtain ⟨O, K, o, s, -, i, hi⟩ := s m z
  have k := s.rational (((x.pow m).mul g).mul o.rational) one_pos
  refine ⟨G * O, K, rational_scale (g.mul o.rational) _, by rwa [hasShare_scale, mul_comm, ← mul_assoc], ?_, ?_, ?_, ?_⟩
  · have := vol_add_inter_le r o.rational
    rw [o.vol_mul r] at this
    rw [inter_scale_const (r.pow m) (g.mul o.rational) z, inter_pow_left r (g.mul o.rational), inter_mul r g o.rational]
    linear_combination (norm := (apply le_of_eq; field)) d + this / (2 * m)
  · filter_upwards [narrow, eventually_ge_atTop 1] with j h l
    filter_upwards [h, o.pow j _ (half_pos e)] with n h o
    have := 𝓖.unit_pos n
    rw [𝓖.unit_scale fun _ => z, Pi.mul_apply, mul_pow]
    exact (h.mul o).mono (by linear_combination 𝓖.unit n * ((j : ℝ) * b + ε / 2 * (Nat.one_le_cast (α := ℝ)).2 l)) (by simp)
  · specialize hi 0
    rw [vol_scale_const k z, vol_scale_const (x.pow m) z, vol_pow x]
    simp only [pow_zero, one_mul, Rat.cast_one] at hi big
    linear_combination (norm := (apply le_of_eq; field)) hi / m ^ 2 + a + big.le
  · rw [inter_scale_const (r.pow m) k z, inter_scale_const (r.pow m) (x.pow m) z, inter_pow_left r k, inter_pow_left r (x.pow m), inter_pow r x]
    gcongr

theorem frequently_absorbs_pow (x : 𝓕.Rational X) (r : 𝓕.Rational M) (w : 0 < 𝓕.vol M) (e : 0 < ε) (j : ℕ) :
    ∃ᶠ k in 𝓕.slow, Absorbs (𝓕.scale k) ((127 / 128) ^ j) ε (fun n => X n ^ k n) fun n => M n ^ k n := by
  induction j generalizing 𝓕 X M ε with
  | zero => exact ((x.up.and r.up).mono fun k h => absorbs_self h.1 h.2 e (by simp)).frequently
  | succ j ih =>
    refine frequently_trans (fun 𝓕 k => Absorbs 𝓕 _ ε (fun n => X n ^ k n) fun n => M n ^ k n) ((frequently_absorbs x r w (half_pos e)).mp ?_)
    filter_upwards [x.up, r.slow_pure] with k x ⟨⟨r, _⟩, q⟩ ⟨O, Z, o, s, d, a, b, c⟩
    have z := s.rational (o.mul x) one_pos
    refine (ih z r (q ▸ w) (half_pos e)).mp ?_
    filter_upwards [slow_hasShare s (o.mul x).over, o.up, r.up, slow_pos, slow_inter r o, slow_inter r z, slow_inter r x, z.slow_pure, x.slow_pure,
      eventually_countable_forall.2 fun j : ℕ+ => (tendsto_mul_const_slow (𝓕 := 𝓕.scale k) j.pos).eventually (slow_of_eventually a)]
      with k' s o r p io iz ix ⟨_, vz⟩ ⟨_, vx⟩ a ⟨O', Z', o', s', d', a', b', c'⟩
    simp only [Pi.mul_apply, pow_mul] at a ⊢
    refine ⟨_, Z', o'.mul o, ?_, by rw [inter_mul r o' o]; linarith, ?_, ?_, by linarith⟩
    rotate_left
    · filter_upwards [a', eventually_gt_atTop 0] with j a' z
      filter_upwards [a ⟨j, z⟩, a'] with n a a'
      rw [Pi.mul_apply, mul_pow]
      exact (a'.mul a).mono (by rw [unit_scale _ p, PNat.mk_coe]; push_cast; linarith) (add_halves ε).le
    · rw [vz] at b'
      rw [vx]
      linear_combination b' + (127 / 128) ^ j * b + ε / 2 * pow_le_one₀ (a := (127 / 128 : ℝ)) (n := j) (by norm_num) (by norm_num)
    simpa only [Pi.mul_def, mul_pow, mul_assoc, mul_one] using s'.trans ((hasShare_scale.2 s).mul_left o'.over)

end SteinbergRankThree.Hodge.Form
