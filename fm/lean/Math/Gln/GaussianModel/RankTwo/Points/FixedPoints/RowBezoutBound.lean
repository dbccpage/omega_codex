import Gln.GaussianModel.RankTwo.Points.FixedPoints.DiscCoordinate
import Gln.GaussianModel.RankTwo.Points.Blocks.NearLegValues
import Gln.GaussianModel.RankTwo.Points.Line.Bezout
import Gln.GaussianModel.RankTwo.Points.Rows.Bezout
import Gln.GaussianModel.RankTwo.Points.RandomPoints.TypicalPrimes

noncomputable section
namespace RankTwoForms.Points.Fixed
open GaussianFoundations GaussianFoundations.Galois Maass Planes Filter Topology Lin.Sub ValuedField Points.Rows Finset Line
open Lattices hiding move
open GaussianFoundations.Motives (Qbar on_redAt)
variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} (Y : Rules W) {β : Type} [Fintype β] {θ t ε η δ E : ℝ} {m : Member}

theorem eventually_tiltHt_le {p : Leg} {Λ : ℝ} (z : 0 ≤ Λ) (B) :
    ∀ᶠ ζ : ℕ in atTop, tiltHt (Λ * Real.log ζ) (Y.member (direction B (p, 1) ζ) m) ≤ 2 * Y.C * m.scale 0 * p * Real.log ζ := by
  obtain ⟨C, size⟩ := eventually_size (m.g * B) (m.leg 0 * p) (m.leg 1 * 1)
  rw [Leg.coe_mul, m.coe_leg] at size
  filter_upwards [size, (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (C / (m.scale 0 * p))] with ζ size large
  have := (div_le_iff₀ (mul_pos (m.pos 0) p.pos)).1 large
  exact (tiltHt_le_ht (by positivity) (Y.bdl _)).trans ((Y.ht_le size).trans (by dsimp at this; nlinarith [Y.C_pos]))

theorem goodLine_member (m : Member) (R : ℝ) : ∃ e > 0, ∀ p : RayPrime, m.scale 1 ≤ m.scale 0 * p → ∀ (B) {Q : Width τ} [Q.Linear] (Φ : Frame W Q), 0 < Q.scale →
    Disjoint Φ.sites Y.sites → ∀ ε > 0, ε * Q.scale ≤ e → ∀ n : ℕ, n * ε * Q.scale ≤ R →
      GoodLine Φ (fun z => Y.member (direction B (p.leg, 1) z) m) ε ((2 * Y.C + 1) * (m.scale 0 * p / Q.scale)) 0 (p * n) := by
  obtain ⟨Λ, h, z⟩ := ((eventually_bezout W (R / m.scale 0) one_pos).and (eventually_ge_atTop 0)).exists
  obtain ⟨e, pos, h⟩ := h (4 * Y.C ^ 2)
  refine ⟨_, mul_pos pos (m.pos 1), fun p l B Q _ Φ σ d ε o thin n mass => ⟨∅, le_rfl, fun κ _ S U card sub _ => ?_⟩⟩
  have := m.pos 0; have := Y.C_pos
  have fits : Fits (p.leg, 1) (m.scale 1) (m.scale 0 * p) m := ⟨m.pos 1, by simp, by rwa [p.coe_leg, Leg.coe_one, mul_one], by rw [p.coe_leg]⟩
  have le : #S * ε ≤ R / m.scale 0 * (m.scale 0 * p / Q.scale) := by grw [card, ← mass]; push_cast; field_simp; rfl
  refine (h (d := 2 * Y.C) Φ κ (isRational_member Y fits B) σ (Class.top _) (fun _ => On.compl (Y.on _) d) (fun _ => le_top)
    ⟨Set.injOn_id _, div_pos (mul_pos pos (m.pos 1)) σ, fun _ _ => o.le, fun _ _ => (le_div_iff₀ σ).2 thin⟩ (by simpa) (by positivity) (by grw [sub, le])
    (Eventually.frequently ?_)).trans_eq ?_
  · simpa only [mul_assoc, p.coe_leg] using eventually_tiltHt_le Y (m := m) (p := p.leg) (Λ := Λ * (m.scale 0 * p)) (by positivity) B
  · simp only [limitRk, Rules.member, Y.rk_val, tendsto_const_nhds.limUnder_eq, sum_const, nsmul_eq_mul]; simp; ring

theorem exists_near_row (e : 0 < δ) : ∃ η > (0 : ℝ), ∀ (p : RayPrime) (g : G) (φ : Lattices.Lat → ℝ), (∀ l, 0 ≤ φ l) →
    ∃ x : Adele, ‖x‖ ≤ δ ∧ farLine p (g * upper x) = farLine p g ∧ η * p * φ (g * upper x : G) ≤ hecke p φ (farLine p g) := by
  classical
  obtain ⟨T, cover⟩ := finite_cover_nhds fun z : Angle => Metric.closedBall_mem_nhds z (half_pos e)
  choose f mem near using fun z => Set.mem_iUnion₂.1 (cover.ge (Set.mem_univ z))
  have t := card_pos.2 ⟨_, mem 0⟩
  refine ⟨(#T : ℝ)⁻¹, by positivity, fun p g φ pos => ?_⟩
  obtain ⟨z, -, many⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to (s := univ) (b := (#T : ℝ)⁻¹ * p) (fun j _ => mem (p.angle j)) ⟨_, mem 0⟩ (by simp [t.ne'])
  obtain ⟨k, hk⟩ := card_pos.1 (Nat.cast_pos.1 (many.trans_lt' (mul_pos (by positivity) (prime_pos p))))
  have lift (j) : ∃ x : Adele, ‖x‖ = ‖p.angle j‖ ∧ farLine p (g * upper x) = farLine p g ∧
      ((g * upper x : G) : Lattices.Lat) = (g * fricke * slide (j.val * p.inv) : G) := by
    obtain ⟨x, a, b⟩ := Angle.exists_norm_eq (p.angle j)
    obtain ⟨u, rfl⟩ := Angle.coe_eq_coe_iff.1 a.symm
    have e : g * upper (-(j.val * p.inv + u)) * fricke = g * fricke * slide (j.val * p.inv) * ofInt (.slide u) := by
      rw [ofInt_slide, mul_assoc (g * fricke), ← slide_add, mul_assoc g fricke, fricke_mul_slide, mul_assoc]
    refine ⟨_, (norm_neg _).trans b, ?_, by rw [← mk_mul_ofInt _ .fricke, ofInt_fricke, e, mk_mul_ofInt]⟩
    rw [farLine, ← mk_fricke_heckeMatrix, e, (mul_dil_eq_iff p _ _ 1).2 (keeps_eq_iff.2 (by simp)), ofInt.map_one, mul_one, mk_slide_heckeMatrix, mk_fricke_heckeMatrix, farLine]
  choose x norm line same using lift
  obtain ⟨j, hj, least⟩ := exists_min_image _ (fun j => φ (g * upper (x (j - k)) : G)) ⟨k, hk⟩
  refine ⟨x (j - k), ?_, line _, ?_⟩
  · rw [norm, map_sub, ← dist_eq_norm, ← add_halves δ]
    exact (dist_triangle_right _ _ z).trans (add_le_add ((mem_filter.1 hj).2 ▸ near _) ((mem_filter.1 hk).2 ▸ near _))
  grw [mul_le_mul_of_nonneg_right many (pos _), ← nsmul_eq_mul, card_nsmul_le_sum _ _ _ least, sum_le_univ_sum_of_nonneg fun _ => pos _]
  rw [farLine, ← mk_fricke_heckeMatrix, hecke_lower]
  exact le_add_of_nonneg_of_le (pos _) (sum_nbij' (fun j => (j - k).val) (fun b : ℕ => b + k) (by simp [ZMod.val_lt]) (by simp) (by simp)
    (by simp +contextual [Nat.mod_eq_of_lt]) fun _ _ => congrArg φ (same _)).le

variable [Sheaves L] [Places L]

theorem excess_ball_sup_red (D : Depth W) (z : 0 ≤ θ) (l : θ ≤ D.Θ) (A : L.Sub Unit) : exc ⊤ (D.ball θ ⊔ D.red A) = θ / D.Θ * (1 - rk A) := by
  have := rk_sup_add_inf (D.ball θ) (D.red A)
  rw [show rk (D.ball θ ⊓ D.red A) = rk (D.ball θ) * rk A from Motives.rk_twistAt_inf_redAt .., D.rk_ball z l, D.red.rk_eq] at this
  simp [excess_of_ge₂ le_top]; linarith

theorem exists_row (D : Depth W) {Q : Width τ} [Q.Linear] {Φ : Frame W Q} {q : ℕ} {Λ}
    (g : GoodLine Φ (fun z => Y.member (direction (basis Λ) (D.p.leg, 1) z) m) ε E 0 (D.p * (Fintype.card β + q))) (σ : 0 < Q.scale) (d : Disjoint Φ.sites Y.sites)
    (le : m.scale 1 ≤ m.scale 0 * D.p) (e : 0 ≤ ε) (deep : D.Θ ≤ t * Q.scale) (l : ε + t ≤ q * ε) (one : ε + t ≤ 1) (z : 0 ≤ θ) (z' : θ ≤ D.Θ) (hE : 0 ≤ E)
    {c : β → Qbar} (row : ∀ a, OnRow D.p (c a)) : ∃ φ : Lattices.Lat → ℝ, (∀ l, 0 ≤ φ l) ∧ hecke D.p φ Λ ≤ θ / D.Θ * E + (1 + q) ∧ ∀ g, farLine D.p g = Λ →
      exc ⊤ (D.ball θ ⊔ zeros Unit (D.acts Φ) ε univ c fun a => D.red (Y.member (far D.p (g, c a)) m)) ≤ θ / D.Θ * (q * ε / 2) + φ g := by
  have o : 0 ≤ t := by nlinarith [D.pos]
  have := prime_pos D.p
  have off (B z) : On Φ.sitesᶜ (Y.member (direction B (D.p.leg, 1) z) m) := On.compl (Y.on _) d
  obtain ⟨φ, bound, h⟩ := D.exists_error (Y := ⊤) (Z := D.ball θ) (k := θ / Q.scale) (δ := 0) (b := 0) (n := Fintype.card β) off (Class.top _) (D.on_ball _) e o
    (fun z => Blocks.continuous_val (i := .zero) (s := m.leg 0 * D.p.leg) (w := m.leg 1 * 1) Y z (continuous_const_mul m.g)) l (add_zero _).ge (by positivity) le_rfl (by positivity)
    ((D.range_scalar Φ (by positivity)).trans_le (by simp [σ.ne'])) hE
  replace h := h Λ g
  simp only [excess_ball_sup_red D z z', Rules.member, Y.rk_val, Weight.const, Weight.IsMean.mass_eq, one_mul, div_mul_cancel₀ _ σ.ne',
    show q * ε * (θ / D.Θ * (1 - 1 / 2)) = θ / D.Θ * (q * ε / 2) by ring] at h
  refine ⟨fun l => (φ (Λ, l) - θ / D.Θ * (q * ε / 2))⁺, fun _ => posPart_nonneg _, h.trans ?_, fun g line => ?_⟩
  · have := D.p.2.pos; grw [one, ← Nat.pow_le_pow_right D.p.2.pos D.p.2.two_le]; push_cast; field_simp; linarith
  have := bound.zeros_le off (Class.top _) (D.on_ball _) e o (fun B γ _ _ h => Y.val_eq (by
    simpa only [mul_assoc] using! Near.basis (B := m.g * B) (s := m.leg 0 * D.p.leg) (w := m.leg 1 * 1) γ (by rwa [mul_one, Leg.coe_mul, D.p.coe_leg]) h))
    deep g Unit (s := univ) (by simpa) le_rfl row
  simp only [pow_unit, onFar_member Y le, line] at this
  exact this.trans (sub_le_iff_le_add'.1 (le_posPart _))

theorem _root_.RankTwoForms.Points.Far.AtDepth.tends_ball {F : Far W} (T : F.AtDepth t) {k} (z : 0 ≤ k) (l : k ≤ t) :
    T.Tends (fun i => (T.D i).ball k) (fibMod t (ball k)) := by
  obtain ⟨X, le, t⟩ := T.exists_ball z
  have := T.pos
  refine eq_of_le_of_rk_le le (ge_of_tendsto t.rk (T.eq.mono fun i e => ?_)) ▸ t
  rw [Depth.rk_ball _ z (e.2.2.symm ▸ l), e.2.2, rk_fibMod, rkMod_of_le (ball_le_ball z), len_ball_ball l]
  simp [sub_div, this.ne']

theorem excess_le {F : Far W} {Λ : Planes.Levels W} (d : Disjoint Λ.sites Y.sites) {M r : ℝ} (σ : 0 < M) (p : 0 < θ) (T : F.AtDepth (M / 2 + 1 + θ)) {n}
    {c : Bool × Fin n → F.I → Qbar} {z : _ → F.Pt} (h : ∀ᶠ i in F.𝒰, (∀ a, OnRow (F.p i) (intEmb (F.p i).gen * c a i)) ∧
      exc ⊤ ((T.D i).ball θ ⊔ zeros Unit ((T.D i).acts (Λ.frame M)) ((2 * n : ℕ) : ℝ)⁻¹ univ (fun a => intEmb (F.p i).gen * c a i)
        fun a => (T.D i).red (Y.member (far (F.p i) (z a i)) m)) ≤ θ / (M / 2 + 1 + θ) * r) :
    (excess F Λ (fun _ => M) θ c fun a => F.value Y (z a) m) ≤ r - 1 / 4 := by
  have red (c : F.I → Qbar) (ε : ℝ) (P : F.I → Problem) := T.tends_red fun i => (Λ.frame M).kernel Unit 1 (c i) ε ⊔ Y.member (P i) m
  have key := le_of_tendsto (Far.AtDepth.Tends.top.exc ((T.tends_ball p.le (by linarith)).sup (.finsetInf univ fun a =>
    red (fun i => intEmb (F.p i).gen * c a i) ((2 * n : ℕ) : ℝ)⁻¹ fun i => far (F.p i) (z a i)))) <|
    (h.and T.eq).mono fun i ⟨h, e⟩ => h.2.trans' <| by
      grw [(T.D i).zeros_le]; rotate_left
      exacts [by positivity, (Nat.cast_inv_le_one _).trans (by simp), e.1.symm ▸ h.1, fun _ => On.compl (Y.on _) (Λ.sites_frame M ▸ d), by
        simp only [pow_unit, Acts.kernel, Acts.polys_eq_top _ (show (Nat.card Unit : ℝ) ≤ 1 by simp), top_inf_eq, le_rfl]]
  have sup (c : F.I → Qbar) (ε) (P : F.I → _) := F.limit.lim_sup_pow (X := fun i => (Λ.frame M).kernel Unit 1 (c i) ε) (Q := fun i => Y.member (P i) m) d
    (.of_forall fun _ => Λ.on_kernel) (.of_forall fun _ => Y.on _)
  simp only [pow_unit] at sup
  simp only [sup] at key
  rw [← fibMod_van T.pos, ← fibMod_sup (ball_le_ball p.le), ← (fibMod _).map_top, excess_fibMod _ _ T.pos, top_inf_eq,
    sup_eq_left.2 (le_sup_of_le_left (ball_le_ball (by linarith))), div_mul_eq_mul_div, div_le_div_iff_of_pos_right T.pos] at key
  exact le_sub_iff_add_le.2 (le_of_mul_le_mul_left ((excess_le_len F Λ σ p fun _ => On.compl (F.on_member ..) d).trans key) p)

theorem dist_upper (p g z) {x : Adele} (h : ‖x‖ ≤ η) :
    dist (Y.member (far p (g * upper x, z)) m) (Y.member (far p (g, z)) m) ^ 2 ≤ Y.C * (size (m.g * g) ^ 2 * η) := Y.dist_near <| .symm <| by
  simpa [Member.problem, mul_assoc] using ((Near.of_move (P := .on (-p.cls) (dil p.leg⁻¹) (m.leg 0 * p.leg) (m.leg 1) z) (upper x)).mono (h' := η)
    (by simpa)).translate (m.g * g)

theorem eventually_near_row {Λ : Planes.Levels W} (d : Disjoint Λ.sites Y.sites) (m g) (p : 0 < θ) (e : 0 < δ) (pos : 0 < t) :
    ∀ᶠ M in atTop, ∀ᶠ n in atTop, ∀ᶠ p in cofinite, ∀ D : Depth W, D.p = p → D.Θ = M / 2 + 1 + θ → ∀ c : Bool × Fin n → Qbar, (∀ a, OnRow p (c a)) →
    ∃ x : Adele, ‖x‖ ≤ t ∧ exc ⊤ (D.ball θ ⊔ zeros Unit (D.acts (Λ.frame M)) ((2 * n : ℕ) : ℝ)⁻¹ univ c fun a => D.red (Y.member (far p (g * upper x, c a)) m)) ≤
      θ / (M / 2 + 1 + θ) * (1 / 4 + 2 * δ) := by
  obtain ⟨η, pos, slides⟩ := exists_near_row pos
  filter_upwards [eventually_ge_atTop (4 * (1 + θ)), (tendsto_id.const_div_atTop ((1 + θ) / 2 + ((2 * Y.C + 1) * m.scale 0 + 1) / η)).eventually_le_const e] with M large small
  have σ : 0 < M := by linarith
  obtain ⟨r, o, good⟩ := goodLine_member Y m (3 * M)
  have := m.pos 0; have := Y.C_pos
  filter_upwards [eventually_gt_atTop 0, (tendsto_inv_atTop_nhds_zero_nat.comp (tendsto_id.const_mul_atTop' two_pos)).eventually_le_const
    (show 0 < r / M ⊓ δ ⊓ 4⁻¹ by positivity)] with n n₀ thin
  have one : 2 * n * ((2 * n : ℕ) : ℝ)⁻¹ = 1 := by push_cast; field_simp
  have ε₀ : 0 < ((2 * n : ℕ) : ℝ)⁻¹ := by positivity
  simp only [Function.comp_apply, id, le_inf_iff, le_div_iff₀ σ] at thin small
  generalize hε : ((2 * n : ℕ) : ℝ)⁻¹ = ε at thin one ε₀
  have deep : (M / 2 + 1 + θ) / M ≤ 3 / 4 := by field_simp; linarith
  obtain ⟨q, lo, hi⟩ : ∃ q : ℕ, ε + (M / 2 + 1 + θ) / M ≤ q * ε ∧ q * ε ≤ 2 * ε + (M / 2 + 1 + θ) / M := ⟨⌈(ε + (M / 2 + 1 + θ) / M) / ε⌉₊,
    (div_le_iff₀ ε₀).1 (Nat.le_ceil _), by grw [Nat.ceil_lt_add_one (by positivity)]; rw [add_mul, div_mul_cancel₀ _ ε₀.ne']; linarith⟩
  have scale := Λ.scale_width σ
  have d' := (Λ.sites_frame M).symm ▸ d
  have last : q * ε / 2 + ((2 * Y.C + 1) * m.scale 0 + 1) / η / M ≤ 1 / 4 + 2 * δ := by linear_combination hi / 2 + small + thin.1.2 + mul_inv_cancel₀ σ.ne' / 4
  filter_upwards [(tendsto_prime.const_mul_atTop (m.pos 0)).eventually_ge_atTop (m.scale 1),
    (tendsto_prime.const_mul_atTop (r := θ / (M / 2 + 1 + θ) / M) (by positivity)).eventually_ge_atTop (1 + q)]
  rintro _ l big D rfl e c row
  have := prime_pos D.p
  obtain ⟨φ, nonneg, sum, h⟩ := exists_row Y D (good _ l (basis (farLine D.p g)) (Λ.frame M) (by rwa [scale]) d' ε ε₀ (by rw [scale]; exact thin.1.1)
    (Fintype.card (Bool × Fin n) + q) (by rw [scale]; gcongr; simp; linarith)) (by rwa [scale]) d' l ε₀.le (by simp [e, scale, σ.ne']) lo
    (by linarith) p.le (by linarith) (by rw [scale]; positivity) row
  obtain ⟨x, small, line, low⟩ := slides D.p g φ nonneg
  refine ⟨x, small, (h _ line).trans ?_⟩
  grw [(le_div_iff₀' (by positivity)).2 low, sum, big, e, scale, ← last]; apply le_of_eq; field_simp

theorem eventually_row {Λ : Planes.Levels W} (d : Disjoint Λ.sites Y.sites) (m g) (p : 0 < θ) (e : 0 < δ) : ∀ᶠ M in atTop, ∀ᶠ n in atTop, ∀ (F : Far W)
    (c : Bool × Fin n → F.I → FldInt), (excess F Λ (fun _ => M) θ (intEmb <| c · ·) fun a => F.value Y (fun i => (g, intEmb (F.p i).gen * intEmb (c a i))) m) ≤ 3 * δ := by
  obtain ⟨ρ, pos, near⟩ := ((Continuous.tendsto' (f := fun η => Y.C * (size (m.g * g) ^ 2 * η)) (by fun_prop) 0 0 (by simp)).eventually_le_const (pow_pos e 2)).exists_gt
  filter_upwards [eventually_near_row Y d m g p e pos, eventually_gt_atTop 0] with M h σ
  filter_upwards [h] with n h F c
  obtain ⟨T⟩ := F.nonempty_atDepth (Θ := M / 2 + 1 + θ) (by positivity)
  obtain ⟨x, h⟩ := Filter.skolem.1 <| ((F.tendsto_cofinite.eventually h).and T.eq).mono fun i h => h.1 _ h.2.1 h.2.2.2 _ fun a => .int _ (c a i)
  have off (z) : On Λ.sitesᶜ (F.value Y z m) := On.compl (F.on_member ..) d
  have slide (a) : dist (F.value Y (fun i => (g * upper (x i), intEmb (F.p i).gen * intEmb (c a i))) m) (F.value Y (fun i => (g, intEmb (F.p i).gen * intEmb (c a i))) m) ≤ δ :=
    F.limit.dist_lim_le <| h.mono fun i h => le_of_sq_le_sq ((dist_upper Y _ g _ h.1).trans near) e.le
  grw [excess_le_add F Λ _ e.le (fun _ => off _) (fun _ => off _) slide, excess_le Y d σ p T (r := 1 / 4 + 2 * δ)]
  exacts [by linarith, h.mono fun _ h => ⟨fun _ => .int .., h.2⟩]

end RankTwoForms.Points.Fixed
