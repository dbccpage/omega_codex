import Gln.GaussianModel.RankTwo.Heights.LimitLinearSeries.PresentationInFrame
import Gln.GaussianModel.RankTwo.Heights.PositionBoxes
import Gln.GaussianModel.RankTwo.Heights.LimitLinearSeries.SmallScalePadding
import Gln.GaussianModel.RankTwo.Heights.GaussPoints.Defs
import Gln.GaussianModel.RankTwo.Heights.CompleteSystems.HasPresentations
import Gln.GaussianModel.RankTwo.Heights.Frames.Exact.Defs

noncomputable section
namespace RankTwoForms.Heights.Legs
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Limit FinModule Complete Set Filter Topology MeasureTheory
variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E} {𝓛 : Legs S j}
  {𝓢 : Component.Surface 𝓛.K 𝓛.Q.P} {𝓕 : Frames 𝓢} {T : Set Site}

private theorem small (c : ℝ) {t : ℝ} (p : 0 < t := by positivity) : ∀ᶠ x in 𝓝[>] 0, c * x ≤ t :=
  (((continuous_const_mul c).tendsto' 0 0 (mul_zero c)).eventually_le_const p).filter_mono nhdsWithin_le_nhds

private theorem pick {p : ℝ → Prop} (h : ∀ᶠ x in 𝓝[>] 0, p x) : ∃ x > 0, p x := (eventually_mem_nhdsWithin.and h).exists

theorem exists_section {σ : 𝓛.Section} {b h x ζ δ ξ : ℝ} (k : σ.HasShape b h (x ^ 2) ζ) (cT : T.Countable) (x₁ : 1 ≤ x) (l : 4 * b / x ≤ ξ) (ζδ : ζ ≤ δ) (ζξ : ζ ≤ ξ) :
    ∃ (σ' : 𝓛.Section) (c t Z : _) (U : Set Site), (∀ i, c i ∈ Icc 0 b) ∧ Plain ξ δ c t ∧ Degrees S j (fun _ => ξ) Z ∧ σ'.sys = Z * Heights.prod S j t ∧
      (∀ i, 𝓛.HasSize i h σ'.sys) ∧ U.Countable ∧ Disjoint T U ∧ (On U σ'.N ∧ On U σ'.g ∧ On U σ'.A) ∧
      ∀ {u e}, σ.HasExponent 𝓛.toHuge u e ζ → σ'.HasExponent 𝓛.toHuge u e ζ := by
  obtain ⟨size, d, n, Z, O, ⟨d0, dζ⟩, nb, z, e, o⟩ := k
  obtain ⟨U, c, n₁, n₂, n₃⟩ := Site.exists_large ((eventually_on σ.N).and ((eventually_on σ.g).and (eventually_on σ.A)))
  obtain ⟨g, dj⟩ := Site.exists_disjoint c cT
  let σ' : 𝓛.Section := ⟨perm g σ.N, perm g σ.g, perm g σ.A, 𝓛.neutral.perm_mem g σ.source, 𝓛.neutral.perm_mem g σ.neutral, (perm g).mono σ.le, by simpa using σ.pos,
    by simpa using σ.rank⟩
  have same : σ'.sys = σ.sys := by simp [σ', Sizes.Section.sys]
  have x0 := one_pos.trans_le x₁
  refine ⟨σ', _, _, Z * O, _, ?_, (plain_blocks d0 (one_le_pow₀ (n := 2) x₁) n n).mono (l.trans' ?_) (dζ.trans ζδ),
    (z.degrees.mul (b := fun _ => ζ) ⟨(o 0).2.1.isOver, fun i Λ _ => (o i).2.2 Λ⟩).mono (by simpa), by rw [same, e]; ac_rfl, same ▸ size, c.image g, dj,
    ⟨On.image n₁ g, On.image n₂ g, On.image n₃ g⟩, fun {u e} h B v => (h _ (by simpa [σ'] using v.perm g⁻¹)).trans_eq ?_⟩
  · intro i; fin_cases i <;> exact ⟨mul_nonneg n.cast_nonneg d0.le, nb⟩
  · rw [Real.log_pow]; grw [← nb, Real.log_le_sub_one_of_pos x0]; field_simp; push_cast; linarith [n.cast_nonneg (α := ℝ)]
  · congr 1; ext z; dsimp only; rw [← expProb_move g]; simp [σ']

theorem Likely.exists_subset {η ℓ p} (h : 𝓛.Likely η p) (lo : 𝓛.lo ≤ 0) (l : ℓ ∈ Ioo 0 𝓛.hi) (one : ℓ ≤ 2⁻¹) : ∃ O, MeasurableSet O ∧
    (ℓ ^ (datum.d + 1) - η * 𝓛.vol) / rayNum ≤ volume.real (O ∩ boxAt (corner ℓ) (volOf ℓ)) ∧ ∀ σ ∈ O, ∃ u, principalPosition u = σ ∧ ‖u‖ ≤ ℓ ∧ p u := by
  obtain ⟨U, -, o, h, m⟩ := h.exists_open
  have meas := (isOpenMap_principalPosition (interior (legBox 0 ℓ) ∩ U) (isOpen_interior.inter o)).measurableSet
  refine ⟨_, meas, ?_, forall_mem_image.2 fun u k => ⟨u, rfl, by simpa using norm_sub_le_of_legBox (interior_subset k.1) (zero_mem_legBox le_rfl l.1.le), h u k.2⟩⟩
  have a := measureReal_inter_add_sdiff (μ := volume) (s := legBox 0 ℓ) o.measurableSet (by simp)
  have b := measureReal_mono (μ := volume) (sdiff_subset_sdiff_left (t := U) (legBox_mono lo l.2.le)) (measure_ne_top_of_subset sdiff_subset (by simp))
  rw [real_legBox l.1.le, sub_zero, ← measureReal_congr (interior_legBox_ae.inter .rfl)] at a
  rw [boxAt_corner l.1 one, ← measureReal_restrict_apply meas, ← (measurePreserving_principalPosition l.1 (by linarith)).measureReal_preimage meas.nullMeasurableSet,
    measureReal_ennreal_smul_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, inv_mul_eq_div]
  gcongr
  refine le_trans ?_ (measureReal_mono (subset_preimage_image ..))
  rw [measureReal_restrict_apply' measurableSet_legBox, inter_eq_left.2 (inter_subset_left.trans interior_subset)]; linarith

theorem far_bounds {r C n R k : ℝ} {φ : Component.Level} (hφ : ∀ x, |φ x| ≤ R) (hn : n ∈ Icc (1 / 2) 1) (hk : k ∈ Icc 0 (R * r)) (R0 : 0 ≤ R) (lo : R + 2 ≤ C) (hi : 2 * C ≤ r) :
    letI τ := Kind.far r C n φ
    τ.Valid ∧ (∀ x, τ.m x ∈ Icc 0 (r ^ 3)) ∧ C * r - n + k ∈ Icc 1 (r ^ 3) ∧ τ.k ∈ Icc 1 (r ^ 3 - 1) ∧ τ.a ≤ r ^ 3 ∧ τ.b ≤ r ^ 3 := by
  have r₁ : 1 ≤ r := by linarith
  have r0 := one_pos.trans_le r₁
  have ⟨n₁, n₂⟩ := hn; have ⟨k₁, k₂⟩ := hk
  have := mul_le_mul_of_nonneg_right lo r0.le; have := mul_le_mul_of_nonneg_right hi r0.le; have := pow_le_pow_right₀ r₁ (show 2 ≤ 3 by simp)
  have m (x) : (Kind.far r C n φ).m x ∈ Icc 0 (r ^ 3) := by
    have ⟨a, b⟩ := (abs_le.1 (hφ x)).imp (mul_le_mul_of_nonneg_left · r0.le) (mul_le_mul_of_nonneg_left · r0.le)
    rw [Kind.far_m, SimpleFunc.map_apply]; constructor <;> linarith
  have c : 0 < C * r := by linarith
  refine ⟨⟨mul_pos (by linarith) (by positivity), c, fun x => (m x).1, c.le⟩, m, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> (try dsimp only [Kind.far]) <;>
    linarith [mul_le_of_le_one_left (sq_nonneg r) n₂]

set_option maxHeartbeats 1600000 in
theorem hasPresentations [Counted 𝓢] {C₀} (fits : 𝓛.Fits 𝓢) (lo : 𝓛.lo ≤ 0) (hi : 0 < 𝓛.hi) (sec : 𝓛.Sections C₀) (bases : 𝓛.HasBases) (mult : 𝓛.HasMultipliers)
    (poles : 𝓛.HasPoles) (gauss : 𝓛.HasGauss) (exponents : 𝓛.HasExponents) (exact : 𝓛.HasExactBlocks 𝓕) {emb : Posn → _} (emb_posn : ∀ u, emb (principalPosition u) = 𝓛.emb u) :
    HasPresentations 𝓛.toSizes emb 𝓛.Q.toSample 𝓕 := by
  intro φ type 𝔭 m ε ε0
  obtain ⟨K, frame⟩ := exists_frame poles mult bases exact
  obtain ⟨R, R0, hR⟩ : ∃ R > 0, ∀ x, |φ x| < R := let ⟨R, h⟩ := type.bdd; ⟨|R| + 1, by positivity, fun x => by linarith [h x, le_abs_self R]⟩
  have L0 := 𝓛.vol_pos
  have rk₁ (i) : rk (𝔭.kernel i) < 1 := by simpa using rk_strictMono (𝔭.lt i)
  obtain ⟨l, l₄, hl⟩ := ((eventually_ge_atTop (4 : ℝ)).and (eventually_all.2 fun i : Fin m => eventually_ge_atTop (2 * 𝔭.price i))).exists
  obtain ⟨ρ, ρ0, ρ₁, hρ⟩ := pick ((small 1 one_pos).and (eventually_all.2 fun i : Fin m => small 2 (sub_pos.2 (rk₁ i))))
  refine ⟨ε / 256, by positivity, fun d hd => ?_⟩
  have d0 := hd.1
  obtain ⟨k, k0, hk⟩ := ((eventually_gt_atTop 0).and ((tendsto_pow_atTop_atTop_of_one_lt (show 1 < 1 + d by linarith)).eventually_ge_atTop (32 / ε))).exists
  obtain ⟨e, e0, e₁, e₂⟩ := pick ((small 6 one_pos).and (small (16 * (842 * (k + 1) + 4 / d)) ε0))
  obtain ⟨f, f0, f₁, f₂⟩ := pick ((small 1 e0).and (small (208 * l) (mul_pos e0 e0)))
  obtain ⟨η, η0, η₁, η₂, η₃⟩ := pick ((small 320 (mul_pos e0 e0)).and ((small 160 (t := f * f * ρ)).and (small (4 * (3328 / d + 72)) ε0)))
  obtain ⟨δ, δ0, δ₁⟩ := pick (small l η0)
  have total : 4 * ((842 * (k + 1) + 4 / d) * e + (16 * (ε / 256) + 832 * η / d) + 2 / (1 + d) ^ k) + 72 * η ≤ ε := by
    grw [← hk]; rw [div_div_eq_mul_div]; simp only [div_eq_mul_inv] at e₂ η₃ ⊢; linarith
  refine ⟨η, η0, fun θ hθ e' e0' => ?_⟩
  have θ0 := hθ.1
  have a0 : 0 < ε / 7 := by positivity
  choose K' pad using fun i : Fin m => 𝓛.exists_isPad (rk₁ i) δ0 a0
  obtain ⟨K₁, K0, hK⟩ := ((eventually_ge_atTop (0 : ℝ)).and (eventually_all.2 fun i => eventually_ge_atTop (K' i))).exists
  obtain ⟨ε₁, p₁, ε₁e, ε₁L⟩ := pick ((small 1 e0').and (small (4 * 𝓛.vol) ε0))
  obtain ⟨ℓ, ℓ0, ⟨⟨C₁, exponents⟩, pad⟩, ℓ₁, ℓ₂, ℓ₃⟩ := pick (((exponents type.measurable hR type.mean p₁).and (eventually_all.2 pad)).and
    ((small l (mul_pos η0 θ0)).and ((small 8 one_pos).and (small 2 hi))))
  have v0 := pow_pos ℓ0 (datum.d + 1)
  have err : Errors θ d e f η δ ℓ l ρ := ⟨hθ, hd, f0, η0, δ0, l₄, by linarith, by linarith, by linarith, η₁, η₂, δ₁, ℓ₁⟩
  obtain ⟨ε₂, p₂, ε₂f, ε₂a, ε₂L⟩ := pick ((small 4 f0).and ((small 7 ε0).and (small (4 * 𝓛.vol * (Fintype.card (Option (Fin m)) * k + 2)) (mul_pos ε0 v0))))
  clear hk e₁ e₂ f₁ f₂ η₁ η₂ η₃ δ₁ ℓ₁
  refine ⟨volOf ℓ, ⟨volOf_pos ℓ0, volOf_mono ℓ0.le (by linarith)⟩, 2 * R, (eventually_ge_atTop (4 * R + 4)).mono fun C hC n hn => ?_⟩
  obtain ⟨D, D₁, D₂⟩ := exists_ge_ge C C₁
  have D0 : 0 < D := by linarith
  have sq := tendsto_pow_atTop (α := ℝ) two_ne_zero
  have pw := tendsto_rpow_atTop a0
  have inv : Tendsto (fun r : ℝ => (r ^ 34)⁻¹) atTop (𝓝[>] 0) := tendsto_inv_atTop_nhdsGT_zero.comp (tendsto_pow_atTop (by simp))
  filter_upwards [exponents ((34 * K + 2) * 2) a0, sq.eventually (eventually_all.2 pad), sq.eventually (gauss (D ^ 2 + 3 + K₁) p₂ (mul_pos θ0 f0)),
    eventually_ge_atTop (4 * D), eventually_ge_atTop (D ^ 2), eventually_ge_atTop 262144, eventually_ge_atTop l, (sq.const_mul_atTop (mul_pos η0 θ0)).eventually_ge_atTop 8,
    (sq.const_mul_atTop f0).eventually_ge_atTop 1, eventually_all.2 fun i : Fin m => (sq.const_mul_atTop (mul_pos f0 (𝔭.pos i))).eventually_ge_atTop 2,
    (tendsto_id.const_mul_atTop η0).eventually_ge_atTop 2, pw.eventually_ge_atTop (max (max D 16) (max (432 * l / ε₂) (max (4 * C₀) (6 * k)))),
    ((isLittleO_log_rpow_atTop a0).const_mul_left (34 * K)).eventuallyLE,
    inv.eventually ((small 4 one_pos).and ((small 2 (mul_pos θ0 e0)).and ((small 2 f0).and (small (20 * 𝓛.vol) (mul_pos ε0 v0)))))]
    with r exponents pad gauss rD rD₂ rbig rl large big big' round hq log ⟨ξ₁, ξ₂, ξ₃, ξ₄⟩ μ hμ Λ V 𝒴 hΛ hV h𝒴
  have r₁ : 1 ≤ r := by linarith
  have r0 := one_pos.trans_le r₁
  have rr : r ≤ r ^ 2 := le_self_pow₀ r₁ (by simp)
  have pow₁ : r ^ (1 + ε / 7) = r * r ^ (ε / 7) := by rw [Real.rpow_add r0, Real.rpow_one]
  have pow₂ : (r ^ 2) ^ (1 + ε / 7) = (r * r ^ (ε / 7)) ^ 2 := by rw [← pow₁, ← Real.rpow_natCast_mul r0.le, mul_comm, Real.rpow_mul_natCast r0.le]
  have pow₃ : r ^ (2 + ε) = r ^ 2 * (r ^ (ε / 7)) ^ 7 := by rw [Real.rpow_add r0, ← Real.rpow_mul_natCast r0.le]; simp
  replace log : K * Real.log (r ^ 34)⁻¹⁻¹ ≤ r ^ (ε / 7) := by
    rw [inv_inv, Real.log_pow, ← Real.norm_of_nonneg (Real.rpow_nonneg r0.le _)]; exact le_trans (by push_cast; linarith) ((Real.le_norm_self _).trans log)
  rw [pow₁] at exponents; rw [pow₂] at pad; rw [pow₃]
  generalize r ^ (ε / 7) = q at *
  simp only [max_le_iff, id] at hq round
  obtain ⟨⟨qD, q₁₆⟩, ql, qC, qk⟩ := hq
  have q₁ : 1 ≤ q := by linarith
  choose M pad using pad
  obtain ⟨T, cT, lT, oM⟩ : ∃ T : Set Site, T.Countable ∧ 𝔭.sites ⊆ T ∧ ∀ i, On T (M i) :=
    let ⟨T, c, o⟩ := exists_on_family M; ⟨𝔭.sites ∪ T, 𝔭.countable.union c, by simp, fun i => On.inr (o i)⟩
  have C₄ : 4 ≤ C := by linarith
  have ⟨Cr, CD⟩ := And.intro (mul_le_mul_of_nonneg_right C₄ r0.le) (mul_le_mul_of_nonneg_right D₁ r0.le)
  have ⟨n₁, n₂⟩ := hn.imp (mul_le_mul_of_nonneg_right · (sq_nonneg r)) (mul_le_mul_of_nonneg_right · (sq_nonneg r))
  have Dr : D ≤ r := by linarith
  obtain ⟨δ', δ0', frame⟩ := pick (frame (r ^ 34)⁻¹ ⟨by positivity, by linarith⟩ (D * r) ⟨by linarith, by rw [inv_inv]; grw [Dr]; exact (pow_two r).ge.trans (pow_le_pow_right₀ r₁ (by simp))⟩
    (C * r) ⟨by linarith, CD⟩ (n * r ^ 2) ⟨by linarith, n₂.trans (by rw [one_mul]; gcongr; linarith)⟩ (r ^ 3) (by rw [mul_pow]; grw [rD₂]; linarith))
  obtain ⟨ζ, ζ0, ζ₁, ζ₂, ζ₃⟩ := pick ((small 1 δ0').and ((small 1 (t := (r ^ 34)⁻¹ ^ K)).and (small 1 (t := (r ^ 34)⁻¹))))
  rw [one_mul] at ζ₁ ζ₂ ζ₃
  obtain ⟨σ₀, F, shape, hF, exponents⟩ := exponents _ ⟨le_self_pow₀ r₁ (by simp), le_rfl⟩ ζ ζ0 0
  rw [pow_mul] at shape
  obtain ⟨σ, c, t, Z, T', hc, ht, hZ, eσ, size, cT', dT, oσ, same⟩ := exists_section shape cT (one_le_pow₀ r₁) (by rw [pow_add, pow_mul, inv_pow]; field_simp; linarith) ζ₁ ζ₂
  have bounds {c φ' k} (h : φ' ∈ F) (hk : k ∈ Icc 0 (2 * R * r)) (m : c ∈ Icc (C / 2) (2 * C)) :=
    far_bounds (C := c) (hF φ' h).1 hn hk (by positivity) (by linarith [m.1]) (by linarith [m.2])
  obtain ⟨N, B, A, U, κ, ζ', μ', c', cU, dU, oN, oB, oA, nB, lB, κ₁, hζ, hμ', size, deg, pres₁, pres₂, link⟩ := frame σ c t Z _ T' T
    (fun c => {X | c / r ∈ Icc (C / 2) (2 * C) → ∀ φ' ∈ F, ∃ D S, 𝓕.Lattices (.far r (c / r) n φ') θ (r ^ 3) (131072 * r ^ 30) X D S ∧ (X, D ⊓ twist (-θ) S) ∈ 𝒴 (.far r (c / r) n φ')})
    (fun i => ⟨(hc i).1, (hc i).2.trans (by gcongr)⟩) ht hZ eσ size cT' cT oσ.1 oσ.2.1 oσ.2.2 fun c _ => eventually_imp_distrib_left.2 fun m => (eventually_all_finset F).2 fun φ' h => by
      obtain ⟨v, hm, -, ⟨k₁, k₂⟩, a, b⟩ := bounds h ⟨le_rfl, by positivity⟩ m
      have := 𝓕.eventually_lattices (H := r ^ 3) (W := (r ^ 3 + r ^ 3) * (r ^ 3 + r ^ 3)) (Λ := 131072 * r ^ 30) v θ0 (by linarith [hθ.2]) (fun x => (hm x).2.trans_eq (SimpleFunc.const_apply ..).symm)
        (by linarith [hθ.2])
        (one_le_pow₀ r₁) (by have := v.b; gcongr) (le_of_eq (by ring)) (h𝒴 _)
      rwa [Kind.far_b, div_mul_cancel₀ _ r0.ne'] at this
  classical
  obtain ⟨Z, μ₀, μ0, sZ, hull, bal⟩ := gauss (.image (fun b : Option (Fin m) => sys (Fun.const E N) A * sys (Fun.const E σ.g) ⊥ * sys ⊤ (b.elim ⊥ M)) .univ)
  have pads (b : Option (Fin m)) : ρ ≤ (sys ⊤ (b.elim ⊥ M)).rank ∧ (∀ i, 𝓛.HasSize i ((r * q) ^ 2) (sys ⊤ (b.elim ⊥ M))) ∧ Degrees S j (fun _ => K₁ * r ^ 2) (sys ⊤ (b.elim ⊥ M)) :=
    b.rec ⟨by simpa using ρ₁, fun _ => Sizes.HasSize.one.mono (by positivity), Degrees.one.mono fun _ => mul_nonneg K0 (sq_nonneg r)⟩
      fun i => ⟨(pad i).rank.trans' (by linarith [hρ i]), (pad i).size, (pad i).degrees.mono fun _ => by grw [hK i]⟩
  have qr : 1 ≤ (r * q) ^ 2 ∧ (r * q) ^ 2 ≤ q * (r * q) ^ 2 := ⟨one_le_pow₀ (one_le_mul_of_one_le_of_one_le r₁ q₁), le_mul_of_one_le_left (sq_nonneg _) q₁⟩
  have r₆ : r ^ 6 ≤ r ^ 30 := pow_le_pow_right₀ r₁ (by simp)
  have r₄ : r ^ 4 ≤ r ^ 6 := pow_le_pow_right₀ r₁ (by simp)
  have r₃ : r ^ 3 ≤ r ^ 4 := pow_le_pow_right₀ r₁ (by simp)
  have r₂ : 1 ≤ r ^ 3 := one_le_pow₀ r₁
  have vol : 4 * r * (1 / 2 * r ^ 2) ≤ C * r * (n * r ^ 2) := mul_le_mul Cr n₁ (by positivity) (by positivity)
  obtain ⟨Φ, cΦ, main⟩ := exists_presentation (𝓕 := 𝓕) (V := V) (Λ := fun b => b.elim (4 * r ^ 2) (Λ · * r ^ 2)) (s := r ^ 2) (g := ε / 256) (C := fun _ => ⊤) (H := r ^ 3)
    (H' := 3 * (q * (r * q) ^ 2)) (c := q ^ 6 * r ^ 2) (Λ' := 131072 * r ^ 30) fits.w_eq fits.g_eq fits.plane_eq err σ sec
    ⟨μ0, p₂, fun i => (sZ i).mono ((Real.rpow_le_rpow_of_exponent_le (r₁.trans rr) (show _ ≤ 1 + ε / 7 by linarith)).trans (by linarith [qr.1, qr.2])), bal⟩
    pres₁ pres₂ nB lB cT cT' cU dT dU oσ oN oB oA (fun _ => ⟨(Sizes.BothSizesLeCost.neutral (Class.top _)).mono (by positivity), Class.top _⟩) oM (fun i => (pad i).degrees.over)
    (fun i => ⟨(hV i).toValid, (hV i).sites.trans_subset lT⟩) (fun i u h => ⟨by simpa [(hV i).source] using δ0.le, fun a v => by
      simpa only [(hV i).source, top_inf_eq] using (pad i).kernel h ((hV i).values.of_le (fits.g_eq ▸ Weight.ae_le fun f b p => le_add_of_nonneg_left (𝓢.w.nonneg p b))) v⟩)
    (fun b => ⟨(pads b).1, fun i => (((size i).mul (.const σ.neutral σ.pos)).mul ((pads b).2.1 i)).mono (by grw [log, qD]; linarith [qr.1, qr.2]),
      hull _ (Finset.mem_image_of_mem _ (Finset.mem_univ b)) (((deg.mul (degrees_const σ.pos)).mul (pads b).2.2).mono fun _ => by simp only [Pi.zero_apply]; linarith)⟩)
    (Option.rec ⟨mul_pos four_pos (by positivity), mul_le_mul_of_nonneg_right l₄ (sq_nonneg r)⟩
      fun i => ⟨mul_pos ((𝔭.pos i).trans_le (hΛ i).1) (by positivity), mul_le_mul_of_nonneg_right ((hΛ i).2.trans (hl i)) (sq_nonneg r)⟩) rfl
    (Option.rec (by dsimp only [Option.elim]; linarith) fun i => by dsimp only [Option.elim]; grw [← (hΛ i).1]; linarith [big' i]) hμ k0 (by positivity) ε₂f κ₁ large
    (by grw [← show r ^ 3 ≤ C * r * (n * r ^ 2) - ζ' by linarith [hζ.2]]; linarith [mul_le_mul_of_nonneg_right round (sq_nonneg r)])
    ⟨by linarith, by grw [n₂, D₁, Dr]; linarith⟩ ⟨hμ'.1, by linarith [hμ'.2]⟩ (by grw [rl]; linarith) hζ (by linarith) ξ₃ (by field_simp; linarith)
    (by field_simp; linarith [le_self_pow₀ r₁ (n := 25) (by simp)]) 
    ((show _ ≤ 8 * (q * (q * r) ^ 3 * (q * r + r * q)) by gcongr).trans (by linarith [mul_le_mul_of_nonneg_right q₁₆ (show 0 ≤ q ^ 5 * r ^ 4 by positivity)]))
    (le_trans (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_right (ql.trans (le_self_pow₀ q₁ (n := 3) (by simp))) (show 0 ≤ q ^ 3 * r ^ 2 by positivity)).trans_eq (by ring)))
    ((qC.trans (le_self_pow₀ q₁ (by simp))).trans (le_mul_of_one_le_right (by positivity) (r₁.trans rr)))
  obtain ⟨O, meas, most, h⟩ := (exponents.and (link.and main)).exists_subset lo ⟨ℓ0, by linarith⟩ (by linarith)
  refine ⟨Φ, corner ℓ, O, fun i => (cΦ i).mono (by grw [qk]; linarith), by simp, meas, by
    refine most.trans_lt' ?_
    rw [volOf_of_le_half (by linarith), ← mul_div_assoc, div_lt_div_iff_of_pos_right (one_pos.trans_le one_le_rayNum)]
    linarith [mul_le_mul_of_nonneg_right hζ.2 L0.le, mul_le_mul_of_nonneg_right ε₁L v0.le, mul_pos ε0 v0], fun σ m => ?_⟩
  obtain ⟨u, rfl, h⟩ := h σ m
  rw [emb_posn]
  obtain ⟨hu, exponents, ⟨c, hc, link⟩, main⟩ := h
  obtain ⟨k', hk', φ', mem, ex⟩ := exponents (by simpa)
  obtain ⟨X, hX, dX, main⟩ := main hu _ link
  replace hc : c / r ∈ Icc (C / 2) (2 * C) := by
    have : |u.1| ≤ ‖u‖ := norm_fst_le u
    have ⟨a, b⟩ := abs_le.1 ((Real.abs_exp_sub_one_le (x := u.1) (by linarith)).trans (show _ ≤ 1 / 4 by linarith))
    have p : 0 ≤ C * r := by positivity
    rw [mem_Icc, le_div_iff₀ r0, div_le_iff₀ r0]
    constructor <;> linarith [abs_le.1 hc, mul_le_mul_of_nonneg_left a p, mul_le_mul_of_nonneg_left b p]
  obtain ⟨D', S', lat, y⟩ := hX hc φ' mem
  obtain ⟨v, hm, ht, ⟨k₁, k₂⟩, a, b⟩ := bounds mem hk' hc
  refine ⟨_, hc, φ', (hF _ mem).1, (hF _ mem).2.1, (hF _ mem).2.2.trans (by linarith), _, y, dX.mono_left lT, Class.inf _ lat.lies (lies_twist.2 lat.lies'), fun dim flat gap => ?_⟩
  have d₁ := abs_le.1 (dim 0 (by simp)); have d₂ := abs_le.1 (dim (-(2 * θ)) (by simp))
  rw [show (Kind.far r (c / r) n φ').raise 0 = .far r (c / r) n φ' by ext : 1 <;> simp] at d₁
  have := (main _ D' S' _ ζ lat (by convert same ex using 2; simp) ⟨ζ0.le, ζ₃⟩ hm ht ⟨by linarith, by linarith [hθ.2]⟩ (by have := v.b; grw [a, b]; linarith)
    ⟨by linarith [d₁.2], by linarith [d₂.1], flat, fun i => by simpa only [Option.elim, mul_assoc, Kind.far_k] using gap i⟩).mono (ε' := ε * θ * r ^ 2) (by grw [total]; linarith)
  rw [show (fun i => 𝓛.emb u (Option.elim i ⊥ Φ)) = (·.elim ⊥ (𝓛.emb u <| Φ ·)) by funext i; cases i <;> simp] at this
  simpa only [Frame.module, Option.elim_none, Option.elim_some, one_mul, Kind.far_k] using this.subset lT

end RankTwoForms.Heights.Legs
