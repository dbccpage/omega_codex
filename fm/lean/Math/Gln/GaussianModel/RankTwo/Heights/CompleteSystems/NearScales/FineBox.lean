import Gln.GaussianModel.RankTwo.Heights.CompleteSystems.NearScales.Defs
import Gln.GaussianModel.RankTwo.Heights.CompleteSystems.NearScales.RuzsaBalancedLattices
import Gln.GaussianModel.RankTwo.Heights.CompleteSystems.NearScales.CastelnuovoBound
import Gln.GaussianModel.RankTwo.Heights.CompleteSystems.Basic
import Gln.GaussianModel.RankTwo.MainComponent.Frames.Pieces
import Gln.GaussianModel.RankTwo.Points.Cuts.YomdinForLengths
import Gln.GaussianModel.RankTwo.Points.Cuts.RowDegree

noncomputable section
namespace RankTwoForms.Heights.Complete.Near
open GaussianFoundations GaussianFoundations.Galois Maass ValuedField Component Points Filter Topology Set
open Member hiding skew

variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [ValuedField K] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K} (Q : Sample S f)
  (𝓢 : Surface K Q.P) {P : Type} {ε θ z : ℝ}

structure Rules : Prop where
  fits : 𝓢.Fits Q
  maximum : Q.Maximum 𝓢.gauss
  hulls : Q.KeepsHulls 𝓢.g
  steady {s σ X} : 𝓢.Piece s σ X → X.Steady 𝓢.g
  fills_turn : ∀ γ > 0, ∀ᶠ n : ℕ in atTop, ∀ᶠ r in atTop, ∀ δ > (0 : ℝ), |δ.log| ≤ Real.log r → ∀ u,
    𝓢.grids.swap.FillsRow (Q.member ((skew δ r).mirror.turn u) ^ n) (n * δ) (γ * (n * δ)) (γ / 2 * (n * δ))
  wears_turn : ∀ γ > 0, ∀ᶠ n : ℕ in atTop, ∀ δ > 0, ∀ᶠ r in atTop, ∀ u {s σ O t X}, 𝓢.Piece s σ O → (O * Q.plain t).Iso X →
    (X.map red).SampledCutSharesBounded 𝓢.g ((Q.member (.turn (.of δ r) u) ^ n).map red) ((1 + γ) * ((degree s 0 / σ + degree t 0) / (n * δ)) + γ) γ
  value_turn (z m t) : Q.value z (m * .ofLegs 1 (.exp (0, t))) = Q.value z (m.turn t)

variable {Q 𝓢} in
theorem Rules.fills (R : Rules Q 𝓢) : ∀ γ > 0, ∀ᶠ n : ℕ in atTop, ∀ᶠ r in atTop, ∀ δ > (0 : ℝ), |δ.log| ≤ Real.log r →
    𝓢.grids.swap.FillsRow (Q.member (skew δ r).mirror ^ n) (n * δ) (γ * (n * δ)) (γ / 2 * (n * δ)) :=
  fun γ g => (R.fills_turn γ g).mono fun _ h => h.mono fun _ h δ d l => by simpa only [Member.turn_zero] using h δ d l 0

variable {Q 𝓢} in
theorem Rules.wears (R : Rules Q 𝓢) : ∀ γ > 0, ∀ᶠ n : ℕ in atTop, ∀ δ > 0, ∀ᶠ r in atTop, ∀ {s σ O t X}, 𝓢.Piece s σ O → (O * Q.plain t).Iso X →
    (X.map red).SampledCutSharesBounded 𝓢.g ((Q.member (.of δ r) ^ n).map red) ((1 + γ) * ((degree s 0 / σ + degree t 0) / (n * δ)) + γ) γ :=
  fun γ g => (R.wears_turn γ g).mono fun _ h δ d => (h δ d).mono fun _ h => by simpa only [Member.turn_zero] using @h 0

theorem small {g : ℝ → ℝ} {c : ℝ} (h : g 0 < c) (k : ContinuousAt g 0 := by fun_prop (disch := simp)) : ∀ᶠ x in 𝓝[>] 0, g x ≤ c :=
  nhdsWithin_le_nhds (k.eventually_le_const h)

theorem pos : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin

theorem small_id {c : ℝ} (h : 0 < c := by positivity) : ∀ᶠ x in 𝓝[>] 0, x ≤ c := small (g := id) h

variable (K) in
theorem yomdin (w : Weight P) (e : 0 < ε) : ∃ η > 0, ∀ {X V : Samp K P} {v d ν θ : ℝ}, (∀ z, V.rank z = v) → 0 ≤ v → 0 < d → 0 < ν → 0 < θ → (X * V).AtMost w η ν →
    ((X.map red).SampledCutSharesBounded w (V.map red) ((1 + η) * d) η ∧ (1 - η) * (d * ν * w X.rank) ≤ (X.map red).hull w (d * ν)) ∨
      (X.Steady w ∧ (∀ Y, X.Iso Y → (Y.map red).SampledCutSharesBounded w (V.map red) ((1 + η) * d) η) ∧ X.BalancedAt w θ η (d * ν)) → (X * V).BalancedAt w θ ε ν := by
  obtain ⟨γ, g0, g1, ge⟩ : ∃ γ > 0, γ ≤ 1 / 2 ∧ γ ≤ ε / 11 := ⟨_, by positivity, min_le_left .., min_le_right ..⟩
  refine ⟨γ ^ 4, by positivity, fun {X V v d ν θ} rank v0 d0 n0 t high h => ?_⟩
  have p (X : Samp K P) : 0 ≤ w X.rank := w.share_nonneg ..
  have x0 := p X; have y0 := p (X * V)
  have a : 2 * γ ^ 4 ≤ γ ^ 3 := by nlinarith [pow_pos g0 3]
  have b : γ ^ 3 ≤ γ ^ 2 := by nlinarith [pow_pos g0 2]
  have q := pow_pos g0 4
  have up : (X * V).hull w (2 * ν) ≤ (1 + γ ^ 3) * ν * w (X * V).rank := by
    refine (high.hull_le (by rw [le_div_iff₀ q]; nlinarith [show γ ^ 2 ≤ 1 by nlinarith])).trans ?_
    rw [mul_assoc]; gcongr (1 + ?_) * _; linarith
  have lo : (1 - γ ^ 3) * ((1 + γ ^ 4) * d * ν) * w X.rank ≤ (1 - γ ^ 4) * (d * ν * w X.rank) := by
    linear_combination d * ν * w X.rank * (a + (pow_pos g0 7).le)
  have price : d * ν ≤ (1 + γ ^ 4) * d * ν := by nlinarith [mul_pos d0 n0]
  rw [Samp.BalancedAt, ← mul_assoc]
  obtain ⟨k, low⟩ | ⟨s, k, low⟩ := h
  · have := k.yomdin (v := v) (ν := ν) (by simpa using rank) (by grw [Samp.rank_map, ← b, lo, low]; exact w.hull_mono_left _ price le_rfl)
      (by grw [← Samp.map_mul, Samp.rank_map, Samp.hull_map_le .., up, b])
    grw [← Samp.map_mul, Samp.rank_map, Samp.hull_fibre_le_hullAt _ w θ ν] at this
    exact le_trans (by gcongr; linarith) this
  · exact le_trans (by gcongr; linarith) (s.yomdin rank k (lo.trans (le_trans low (X.hullAt_mono w le_rfl price))) up)

theorem near_block {a b σ : ℝ} {n : ℕ} (p : 0 < a) (q : 0 < b) (s : 0 < σ) (k : 0 < n) :
    (Q.near σ).plain (block 0 a b n) = Q.member (.of (a / n) (b / n * σ)) ^ n ∧
      (Q.near σ).plain (block 1 a b n) = Q.member (skew (a / n * σ) (a / b * σ)).mirror ^ n := by
  have e {x y : ℝ} (_ : 0 < x) (q : 0 < y) : Member.of x y * .of 1 σ = .of x (y * σ) := by ext : 1 <;> simp [funext_iff, Leg.real_mul, q, s]
  simp only [Sample.plain_twist, block, Multiset.map_replicate, Sample.plain_replicate, Symmetry.act_member, mirror_of]
  rw [show a / n * σ / (a / b * σ) = b / n by field_simp, ← e (by positivity) (by positivity), ← e (by positivity) (by positivity)]
  exact ⟨rfl, rfl⟩

theorem balancedAt_of_le {X : Samp K P} {w g : Weight P} {μ η η' c} (h : X.BalancedAt w θ η μ) (same : g X.rank = w X.rank)
    (max : ∀ Y ≤ lat X.source, w.lenShare (vanish (lat X.source) X.kernel fun _ => θ) Y ≤ g.lenShare (vanish (lat X.source) X.kernel fun _ => θ) Y + w X.rank * c)
    (l : c ≤ θ * (η' - η)) (t : 0 < θ) (m0 : 0 ≤ μ) : X.BalancedAt g θ η' μ := by
  have p : 0 ≤ w X.rank := w.share_nonneg ..
  have le := w.lenHull_le_lenHull_add fun J i _ => (mul_le_mul_of_nonneg_left (max J i) m0).trans (mul_add ..).le
  rw [← w.mul_hullAt θ, ← g.mul_hullAt θ] at le
  unfold Samp.BalancedAt Samp.hullAt at *
  exact le_of_mul_le_mul_left (by rw [same]; linear_combination le + θ * h + μ * w X.rank * l) t

theorem sees_mono {X : Samp K P} {w g} {G : Grids K w} {Γ : G.Gauss g} {a b} (h : Γ.Sees X a) (l : a ≤ b) : Γ.Sees X b := fun k p Θ q η e Y y =>
  have : 0 ≤ w X.rank := w.share_nonneg ..
  (h k p Θ q η e Y y).mono fun _ h r => (h r).trans (by gcongr)

variable {Q 𝓢} {𝓕 : Complete.Frames 𝓢} (A : 𝓕.Algebraic Q)
include A

theorem atMost (F : 𝓢.Fits Q) {v} (m : v ∈ ({𝓢.w, 𝓢.g} : Set _)) (e : 0 < ε) : ∃ η > 0, ∀ {s Z Y} {σ b y : ℝ} (c c' : ℝ), 0 < σ → 0 < b → 0 < c → 0 < c' →
    Uniform S η (s.map (· * .of 1 σ)) → Small S y Z → Q.Evaluates v (sysOver S f ((S.act (.of 1 σ)).sysMap Z)) Y → y ≤ η * min c c' →
    b + degree s 0 ≤ (1 + η) * c → b + degree s 1 ≤ (1 + η) * c' →
    ∀ᶠ X in 𝓕.frames (b * σ) b, (X.toSample₂ * (Y * (Q.near σ).plain s)).AtMost v ε (c * c' * σ * X.κ) := by
  refine (hull_le S e).imp fun η ⟨h0, H⟩ => ⟨h0, fun {s Z Y σ b y} c c' s0 b0 c0 c1 u z ev l d d' => ?_⟩
  have g : Q.IsGeneric v := by obtain rfl | rfl := m; exacts [F.generic, F.gauss]
  have o := (S.over_act (m := .of 1 σ)).2 z.over
  have lt := H (a := ![b, b * σ]) (c := ![c, c' * σ]) u o (by simp [b0, s0]) (by simp [c0, c1, s0])
    (Fin.forall_fin_two.2 ⟨by simpa using d, by simpa [s0, ← add_mul, ← mul_assoc] using d'⟩) fun i Λ p => (z.tilt _ i Λ p).trans (by
      rw [mul_min_of_nonneg _ _ h0.le, le_min_iff] at l
      fin_cases i <;> simp [s0] <;> nlinarith [l.1, l.2])
  replace ev := ev.mul (Q.evaluates_plain v (s.map (· * .of 1 σ)))
  rw [← sysOver_mul] at ev
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at lt
  filter_upwards [A.absorbs (mul_pos b0 s0) b0 (show 0 < c * (c' * σ) / ε by positivity) (sub_pos.2 lt) (o.mul (S.over_prod _)) m ev, eventually_valid] with X h x
  rw [Samp.AtMost, Sample.plain_twist, Samp.rank_mul', x.rank_toSample, v.const_mul]
  rw [← rank_sysOver S f, ← ev.isLattice.mean_rank g] at h
  convert! h using 1
  · congr 1; ring
  · simp only [show (Symmetry.act S (.of 1 σ)).member = (· * .of 1 σ) from rfl]; ring

theorem thin (R : Rules Q 𝓢) (e : 0 < ε) (t : 0 < θ) (z0 : 0 < z) : ∀ᶠ b in 𝓝[>] 0, ∀ᶠ ρ in 𝓝[>] 0, ∀ᶠ n in atTop, ∀ᶠ σ in atTop, ∃ᶠ T in 𝓕.frames (b * σ) b,
    letI X := T.toSample₂ * (Q.near σ).plain (block 1 z ρ n)
    X.BalancedAt 𝓢.g θ ε (b * z * σ * T.κ) ∧ ∃ s τ O t, 𝓢.Piece s τ O ∧ (O * Q.plain t).Iso X ∧ degree s 0 / τ + degree t 0 ≤ b + 2 * ρ := by
  obtain ⟨δ, d0, first⟩ := yomdin K 𝓢.w (show 0 < ε / 3 by positivity)
  obtain ⟨η, h0, high⟩ := atMost A R.fits (.inl rfl) d0
  filter_upwards [pos, small_id (c := η * z), small_id (c := ε * θ / 6)] with b b0 b1 b2
  filter_upwards [pos, small_id (c := η * b), small_id b0, small_id one_pos] with ρ r0 r1 r2 r3
  obtain ⟨x, x0, x1, xr, xd, xb, xf⟩ := (pos.and <| (small_id one_half_pos).and <| (small_id r0).and <| (small_id d0).and <| (small_id (c := δ * (b * b))).and <|
    small (g := fun x => (1 + 2 * x) * ((b + x) / z) + x) (c := (1 + δ) * (b / z)) (by simpa [b0, z0])).exists
  filter_upwards [eventually_gt_atTop 0, R.fills _ (pow_pos x0 2), uniform_block S h0] with n n0 fills u
  have scale {c : ℝ} (p : 0 < c) : Tendsto (c * ·) atTop atTop := tendsto_id.const_mul_atTop p
  filter_upwards [eventually_ge_atTop 1, (scale (c := z / n) (by positivity)).eventually_ge_atTop 1, (scale (div_pos z0 r0)).eventually fills,
    R.maximum (block 1 z ρ n) (b + 2 * ρ) θ (ε / 3) (by positivity)] with σ s1 large fills max
  have s0 := one_pos.trans_le s1
  have deg {j} := degree_block (i := 1) (j := j) z0 r0 n0
  specialize fills _ (one_pos.trans_le large) (by rw [abs_of_nonneg (Real.log_nonneg large)]; gcongr; exact r3.trans (mod_cast n0))
  refine (A.fibre (mul_pos b0 s0) b0 x0).mp ?_
  filter_upwards [eventually_valid, high (Y := 1) b z s0 b0 b0 z0 (u 1 z ρ _) (.one S) (by simpa using .one) (by positivity)
    (by simpa [deg, add_mul]) (by simpa [deg, add_mul, add_comm b])] with T v high ⟨flat, columns, s, τ, O, s', piece, iso, bound⟩
  have k0 := v.κ_pos; have := v.rank_pos
  have wears := columns.often.wears (v.hasRank _) fills (by simp) le_rfl (by gcongr; linear_combination x * x1 / 2 + 3 / 4 * x0.le) x1
  rw [← (near_block Q z0 r0 s0 n0).2] at wears
  rw [one_mul] at high
  have points := first (V := (Q.near σ).plain (block 1 z ρ n)) (fun _ => Sample.rank_plain _) (by positivity) (div_pos b0 z0) (by positivity) t high
    (.inl ⟨wears.mono (le_trans (by gcongr (_ * ?_ + _); field_simp; linear_combination x * s1) xf) xd, by
      rw [show b / z * (b * z * σ * T.κ) = b * σ * b * T.κ by field_simp, v.rank_toSample, Weight.const, Weight.IsMean.mass_eq]
      linear_combination flat + T.κ * T.rank * (xb + δ * (b * b) * s1)⟩)
  have iso' : (O * Q.plain (s' + (block 1 z ρ n).map (· * .of 1 σ))).Iso (T.toSample₂ * (Q.near σ).plain (block 1 z ρ n)) := by
    rw [Q.plain_add, ← mul_assoc, Sample.plain_twist]; exact iso.mul_right _
  have total : degree s 0 / τ + degree (s' + (block 1 z ρ n).map (· * .of 1 σ)) 0 ≤ b + 2 * ρ := by simp [deg]; linear_combination bound + xr
  exact ⟨balancedAt_of_le points (by simp [Samp.rank_mul', v.rank_toSample]) (max T.toSample₂ _ (by simp [v.rank_toSample]) (R.fits.rows piece iso)
    (sees_mono (R.fits.sees piece iso') total) _ _ (Samp.kernel_le _) (Samp.sampled_source_kernel _) θ ⟨t, le_rfl⟩) (by linear_combination 2 * b2 + bound + xr + r2) t
      (by positivity), _, _, _, _, piece, iso', total⟩

theorem fine (R : Rules Q 𝓢) (e : 0 < ε) (t : 0 < θ) (z0 : 0 < z) : ∀ᶠ b in 𝓝[>] 0, ∀ᶠ ρ in 𝓝[>] 0, ∀ᶠ n in atTop, ∀ᶠ σ in atTop, ∃ᶠ T in 𝓕.frames (b * σ) b,
    (T.toSample₂ * (Q.near σ).plain (box z ρ n)).BalancedAt 𝓢.g θ ε (z * z * σ * T.κ) := by
  obtain ⟨γ, g0, second⟩ := yomdin K 𝓢.g e
  obtain ⟨η, h0, high⟩ := atMost A R.fits (.inr rfl) g0
  filter_upwards [pos, small_id (c := η * z / 2), thin A R g0 t z0] with b b0 b1 H
  filter_upwards [pos, small_id b0, small_id (c := γ * b / 3), H] with ρ r0 r1 r2 H
  obtain ⟨x, x0, xg, xs⟩ := (pos.and <| (small_id g0).and <|
    small (g := fun x => (1 + x) * ((b + 2 * ρ) / z) + x) (c := (1 + γ) * (b / z)) (by field_simp; linarith)).exists
  filter_upwards [eventually_gt_atTop 0, R.wears x x0, uniform_box S h0, H] with n n0 wears u H
  filter_upwards [eventually_gt_atTop 0, (tendsto_id.const_mul_atTop (r := ρ / n) (by positivity)).eventually (wears (z / n) (by positivity)), H] with σ s0 wears H
  have deg {i j} := degree_block (i := i) (j := j) z0 r0 n0
  refine H.mp ?_
  filter_upwards [eventually_valid, high (Y := 1) z z s0 b0 z0 z0 (u z ρ _) (.one S) (by simpa using .one) (by positivity) (by simp [deg]; linarith)
    (by simp [deg]; linarith)] with T v high ⟨flat, s, τ, O, s', piece, iso, total⟩
  have k0 := v.κ_pos
  rw [one_mul] at high
  rw [Sample.plain_add, mul_comm (Sample.plain ..), ← mul_assoc] at high ⊢
  refine second (fun _ => Sample.rank_plain _) (by positivity) (div_pos b0 z0) (by positivity) t high
    (.inr ⟨R.steady ((piece.mul (.plain ..)).iso iso), fun Y i => ?_, by convert flat using 1; field_simp⟩)
  rw [(near_block Q z0 r0 s0 n0).1]
  exact (wears piece (iso.trans i)).mono (by grw [mul_div_cancel₀ _ (by positivity), total, xs]) xg

end RankTwoForms.Heights.Complete.Near
