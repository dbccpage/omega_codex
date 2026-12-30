import Gln.GaussianModel.RankTwo.Heights.CompleteSystems.NearScales.FineBox

noncomputable section
namespace RankTwoForms.Heights.Complete.Near
open GaussianFoundations GaussianFoundations.Galois Maass ValuedField Component Points Filter Topology Set Member

variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [ValuedField K] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K} {Q : Sample S f}
  {𝓢 : Surface K Q.P} {𝓕 : Complete.Frames 𝓢} {ε y z : ℝ}

omit [Complete Ω] in
theorem isBox (S : GenericSurface Ω) (e : 0 < ε) (p : 0 < z) :
    ∀ᶠ b in 𝓝[>] 0, ∀ᶠ n in atTop, ∃ B, Height.IsBox S.height B (fun _ => z) ε ε ∧ ∏ i, B i = S.prod (box z b n) := by
  filter_upwards [pos, small_id (c := ε / 3)] with b b0 b1
  filter_upwards [S.isBox_block (lt_min e (div_pos e p))] with n B
  exact ⟨_, (B _ b ε (fun _ => ⟨p, (le_div_iff₀ p).1 (min_le_right ..)⟩) b0 (by linarith)).mono le_rfl (min_le_left ..), by simp⟩

theorem eventually_frames_mul_samp {a b a' b' : ℝ} {p : Samp K Q.P → ℝ → Prop} (pa : 0 < a) (pb : 0 < b) (qa : 0 < a') (qb : 0 < b')
    (h : ∀ᶠ X in 𝓕.frames (a + a') (b + b'), p X.toSample₂ X.κ) : ∀ᶠ X in 𝓕.frames a b, ∀ᶠ T in 𝓕.frames a' b', p (X.toSample₂ * T.toSample₂) T.κ := by
  filter_upwards [tendsto_pair.eventually (eventually_curry_iff.1 ((𝓕.mul pa pb qa qb).eventually (eventually_copies.1 h))), eventually_valid] with X h x
  filter_upwards [tendsto_pair.eventually h, eventually_valid] with T h t
  obtain ⟨N, n, -, -, e⟩ := Space.exists_off (X := X.toSample₂ * T.toSample₂) (by simp [x.rank_toSample, t.rank_toSample]) (mul_pos x.rank_pos t.rank_pos) countable_empty
  exact e ▸ h ⟨N, T.κ⟩ (Prod.ext e rfl) ⟨n, t.κ_pos⟩

variable (A : 𝓕.Algebraic Q) (R : Rules Q 𝓢)
include A R

theorem exists_partner (e : 0 < ε) (y0 : 0 < y) (z0 : 0 < z) : ∀ᶠ b in 𝓝[>] 0, ∀ᶠ n in atTop, ∀ θ > 0, ∃ t ∈ Ioc 0 y, ∃ O, Small S y O ∧ ∀ᶠ σ in atTop,
    ∃ Y, Q.Evaluates 𝓢.g (sysOver S f ((S.act (.of 1 σ)).sysMap O)) Y ∧ (∀ x, Y.rank x = O.rank) ∧
      ∃ᶠ T in 𝓕.frames (t * σ) t, (T.toSample₂ * Y * (Q.near σ).plain (box z b n)).BalancedAt 𝓢.g θ ε (z * z * σ * T.κ) := by
  obtain ⟨η, h0, ruzsa⟩ := ruzsa K 𝓢.g e
  obtain ⟨α, a0, high⟩ := atMost A R.fits (.inr rfl) h0
  obtain ⟨β, b0, few⟩ := hull_le S (half_pos h0)
  obtain ⟨x, x0, xy, xa, xz⟩ := (pos.and <| (small_id y0).and <| (small_id (c := α * z)).and (small_id z0)).exists
  obtain ⟨δ, d0, d1, d2, d3, d4⟩ := (pos.and <| (small_id (c := η / 2)).and <| (small_id (c := (η / 2) ^ 2)).and <| (small_id (c := 1)).and (small_id (c := β / 4))).exists
  obtain ⟨Z, Z0, hZ⟩ : ∃ Z > 0, β * Z = 4 * z := ⟨_, by positivity, mul_div_cancel₀ _ b0.ne'⟩
  filter_upwards [pos, small_id (c := α * z / 2), small_id z0, exists_base S d0 x0 z0] with b p b1 b2 base
  filter_upwards [eventually_gt_atTop 0, uniform_box S a0, uniform_box S d0, base] with n n0 u u' base θ depth
  obtain ⟨t, t0, ty, ta, H⟩ := (pos.and <| (small_id y0).and <| (small_id (c := α * z / 2)).and (fine A R h0 depth Z0)).exists
  obtain ⟨ρ, r0, rz, H⟩ := (pos.and <| (small_id z0).and H).exists
  obtain ⟨m, m0, um, H⟩ := ((eventually_gt_atTop 0).and <| (uniform_box S d0).and H).exists
  obtain ⟨O, κ, k0, o, low, up⟩ := base _ (S.over_prod (box z b n + box Z ρ m))
  have deg {i j} := degree_block (i := i) (j := j) z0 p n0
  replace few := few (s := box z b n + box Z ρ m) (a := fun _ => x) (c := fun _ => Z) (by simpa using (u' z b 1).add (um Z ρ 1) d0.le d3 (by linarith)) .one
    (fun _ => x0) (fun _ => Z0) (fun i => by fin_cases i <;> simp [deg, degree_block Z0 r0 m0] <;> linarith)
    fun i Λ l => by rw [Height.tilt_one _ l]; positivity
  rw [one_mul] at few
  refine ⟨t, ⟨t0, ty⟩, O, ⟨o.over, fun u i Λ l => (o.tilt u i Λ l).trans (mul_le_mul_of_nonneg_left xy (u.pos i).le)⟩, ?_⟩
  have op := o.over.mul (S.over_prod (box z b n))
  filter_upwards [eventually_gt_atTop 0, H, R.hulls op (z ^ 2 * κ) (by positivity) (η / 2 * (z ^ 2 * κ)) (by positivity)] with σ s0 H keeps
  have g := R.fits.gauss.twist (.act S (.of 1 σ))
  obtain ⟨Y, ev, rank⟩ := g.exists_evaluates (over_sysOver _ _ o.over)
  have ev' := (R.fits.gauss.evaluates_twist _ o.over).1 ev
  have mul (s) : (Q.near σ).Evaluates 𝓢.g (sysOver S (nearEmb S f σ) (O * S.prod s)) (Y * (Q.near σ).plain s) := by
    rw [sysOver_mul]; exact ev.mul ((Q.near σ).evaluates_plain _ s)
  rw [rank_sysOver] at rank
  refine ⟨Y, ev', rank, H.mp ?_⟩
  filter_upwards [eventually_valid, high z z s0 t0 z0 z0 (u z b _) o ev' (by simpa) (by simp [deg]; linarith) (by simp [deg]; linarith)] with T v high flat
  have := v.κ_pos; have := o.over.pos
  rw [mul_assoc T.toSample₂, mul_comm T.toSample₂]
  refine ruzsa (B := (Q.near σ).plain (box Z ρ m)) (α := z ^ 2 * κ) (β := Z * Z * κ) depth (by positivity) (by positivity) (by positivity)
    (a := O.rank * (1 / 2) ^ (box z b n).card) (by positivity) (pow_pos one_half_pos _) v.rank_pos (fun _ => by rw [Samp.rank_mul, rank, Sample.rank_plain])
    (fun _ => Sample.rank_plain _) (congrFun v.rank_toSample) ?_ (by rw [mul_comm]; convert flat using 1; field_simp) ?_ (by rwa [mul_comm] at high)
  · rw [Samp.BalancedAt, (mul _).isLattice.mean_rank g, rank_sysOver]
    have := op.pos
    grw [← Samp.hull_fibre_le_hullAt _ _ θ _, ← keeps _ (mul _), ← low, d1]; apply le_of_eq; ring
  · have op := o.over.mul (S.over_prod (box z b n + box Z ρ m))
    have := op.pos
    rw [mul_assoc Y, ← Sample.plain_add, Samp.AtMost, (mul _).isLattice.mean_rank g, rank_sysOver, (mul _).isLattice.hull_sysOver g op]
    grw [Sys.hull_mono (Λ' := Z * Z / (η / 2) * κ) (by positivity) (by field_simp; simp), up _ (by positivity), few.le, d2]
    apply le_of_eq; field_simp; ring

theorem nearBoxes : 𝓕.NearBoxes Q := fun ε e => by
  obtain ⟨η, h0, ruzsa⟩ := ruzsa_sub K 𝓢.g e
  obtain ⟨α, a0, high⟩ := atMost A R.fits (.inr rfl) h0
  obtain ⟨c, c0, ch, ca⟩ := (pos.and <| (small_id h0).and (small_id (c := α / 2))).exists
  refine ⟨c, c0, fun z ζ ⟨p, l⟩ => ?_⟩
  have z0 : 0 < z := pos_of_mul_pos_right (p.trans_le l) c0.le
  grw [ca] at l
  filter_upwards [pos, small_id (c := α * z / 2), exists_partner A R h0 (mul_pos a0 p) z0] with b b0 b1 H
  filter_upwards [eventually_gt_atTop 0, uniform_box S a0, H] with n n0 u H θ depth
  obtain ⟨t, ⟨t0, t1⟩, O, o, H⟩ := H θ depth
  filter_upwards [eventually_gt_atTop 0, H] with σ s0 ⟨Y, ev, rank, H⟩
  have deg {i j} := degree_block (i := i) (j := j) z0 b0 n0
  have few := high (s := 0) ζ ζ s0 (add_pos p t0) p p (uniform_zero S a0.le) o ev (by simp) (by simp; linarith) (by simp; linarith)
  simp only [add_mul, Sample.plain_zero, mul_one] at few
  filter_upwards [eventually_valid, eventually_frames_mul_samp (p := fun X κ => (X * Y).AtMost 𝓢.g η (ζ * ζ * σ * κ)) (mul_pos p s0) p (mul_pos t0 s0) t0 few,
    high (Y := 1) z z s0 p z0 z0 (u z b _) (.one S) (by simpa using .one) (by positivity) (by simp [deg]; linarith) (by simp [deg]; linarith)]
    with X x few high V C k v eq apart le off share low
  obtain ⟨T, flat, few, valid⟩ := (H.and_eventually (few.and eventually_valid)).exists
  have := x.κ_pos; have := valid.κ_pos; have := x.rank_pos
  rw [Frame.hull, le_div_iff₀ x.unit_pos] at low
  rw [Frame.hull, le_div_iff₀ (x.smul v apart).unit_pos]
  grw [ch] at share low
  refine le_trans (by change _ * (X.κ * (V * X.toSpace).rank) ≤ _; apply le_of_eq; ring) (ruzsa (B := T.toSample₂ * Y) (α := ζ ^ 2 * σ * X.κ) (β := ζ * ζ * σ * T.κ)
    (δ := z ^ 2 * σ * X.κ) depth (by positivity) (by positivity) (by positivity) (mul_pos valid.rank_pos o.over.pos) x.1 v apart
    (by simp [valid.rank_toSample, rank]) le off share (by linarith) (by rw [eq]; convert flat using 1; field_simp) (by rwa [← mul_assoc]) (by rwa [one_mul, ← eq, ← sq] at high))

end RankTwoForms.Heights.Complete.Near
