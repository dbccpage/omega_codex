import Gln.Reciprocity.FontaineMazur.Local.MaximumPrinciple.SourceDivisors
import Gln.Reciprocity.FontaineMazur.Local.MaximumPrinciple.OneVariableHypotheses

noncomputable section

open MeasureTheory Set Real Filter

namespace FontaineMazurTheory.Local.Principle

variable {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace} {G : Ground Λ} {T : Sites K Λ} {g : Gauge K}
  {𝒱 : Set T.Place} {S : ℝ → (Pt K → ℝ) → G.Sub} {J : Subgroup K} {x z : Pt K} {θ δ δ' : ℝ}

theorem dist_sheets (l : ℝ) (j k : K) : g.dist ⟨l, j⟩ ⟨l, k⟩ = g.len ⟨0, k * j⁻¹⟩ := by
  rw [Gauge.dist, g.len_comm]; congr 1; ext <;> simp

theorem exists_representatives (discrete : ∀ j ∈ J, g.len ⟨0, j⟩ = 0 ∨ 1 ≤ g.len ⟨0, j⟩) :
    ∃ s : Finset K, (∀ i ∈ s, i ∈ J) ∧ (∀ j ∈ J, ∃ i ∈ s, g.dist ⟨0, i⟩ ⟨0, j⟩ ≤ 0) ∧
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1 ≤ g.len ⟨0, j * i⁻¹⟩ := by
  classical
  have zero {i j} (hi : i ∈ J) (hj : j ∈ J) (lt : g.dist ⟨0, i⟩ ⟨0, j⟩ < 1) : g.dist ⟨0, i⟩ ⟨0, j⟩ ≤ 0 := by
    rw [dist_sheets] at lt ⊢
    exact ((discrete _ (mul_mem hj (inv_mem hi))).resolve_right lt.not_ge).le
  obtain ⟨t, inside, net⟩ := exists_net g (Z := Pt.mk 0 '' (J : Set K)) (a := 0) (b := 0) (by simp) one_pos
  obtain ⟨t, sub, rfl⟩ := Finset.subset_set_image_iff.1 inside
  obtain ⟨s, ⟨mem, cover⟩, least⟩ := exists_minimal_of_wellFoundedLT
    (fun s : Finset K => (∀ i ∈ s, i ∈ J) ∧ ∀ j ∈ J, ∃ i ∈ s, g.dist ⟨0, i⟩ ⟨0, j⟩ ≤ 0) ⟨t, fun _ h => sub h, fun j hj => by
      obtain ⟨i, hi, lt⟩ := Finset.exists_mem_image.1 (net _ ⟨j, hj, rfl⟩)
      exact ⟨i, hi, zero (sub hi) hj lt⟩⟩
  refine ⟨s, mem, cover, fun i hi j hj ne => not_lt.1 fun lt => Finset.notMem_erase j s
    (least ⟨fun k hk => mem k (Finset.mem_of_mem_erase hk), fun k hk => ?_⟩ (s.erase_subset j) hj)⟩
  obtain ⟨a, ha, le⟩ := cover k hk
  obtain rfl | other := eq_or_ne a j
  · exact ⟨i, by simp [hi, ne], (g.dist_triangle ..).trans
      (add_nonpos (zero (mem i hi) (mem a ha) (by rwa [dist_sheets])) le)⟩
  · exact ⟨a, by simp [ha, other], le⟩

theorem IsMove.exists_layout (h : IsMove T g 𝒱 J x z θ δ δ') (hS : HasMeasures T g S) (band : IsBand 𝒱) {M τ r σ A : ℝ}
    (doubling : g.Doubling M) (hM : 1 ≤ M) (θ0 : 0 < θ) (τ0 : 0 < τ) (τ1 : τ ≤ 1) (r0 : 0 < r) (r1 : r ≤ 1 / 8) (σ0 : 0 < σ)
    (δ0 : 0 < δ) (thin : 40 * M * θ ≤ τ * r) (shallow : 32 * A * θ ≤ τ * σ) :
    ∃ D s c Ψ ρ, g.IsDivisor D ∧ 0 < ∫ w, D w ∧ s ≤ σ ∧ ρ ≤ r ∧ 0 ≤ c ∧ z.freq * (s * c) ≤ σ * δ' ∧
      (∀ v ∈ 𝒱, T.kernel v Ψ ≤ .ofReal c) ∧ (∀ w ∈ tsupport D, ∃ j ∈ J, g.dist (⟨0, j⟩ * x) w < r) ∧
      ∀ l, ∃ P : Source g ((fun j => ⟨l, j⟩ * z) '' (J : Set K)) Ψ s ρ, ∫ w, D w ≤ (1 + τ) * ∫ w, P.total w ∧
        ∀ᶠ d in atTop, (S d (Cover.left (.central l) D)).red ((A * (exp l * δ)) • T.depth 𝒱) ≤
          (S d P.total).red ((A * (exp l * δ)) • T.depth 𝒱) := by
  obtain ⟨ϑ, a, c, ϑ0, ϑ1, c0, low, high, mass⟩ := h.depths
  obtain ⟨u, mem, cover, apart⟩ := exists_representatives h.discrete
  obtain ⟨ρ, ρ0, ρ1, growth⟩ := exists_radius (τ := τ / 4) (ϱ := 4 * θ) (r := r / 2) doubling (by positivity) (by positivity)
    (by positivity) (by linarith) (by nlinarith)
  have represent j (hj : j ∈ J) : ∃ i ∈ u, ∀ y w, g.dist (⟨0, i⟩ * y) w ≤ g.dist (⟨0, j⟩ * y) w :=
    (cover j hj).imp fun i hi => ⟨hi.1, fun y w => (g.dist_triangle _ (⟨0, j⟩ * y) _).trans (by simpa using hi.2)⟩
  set s := σ * ϑ with hs
  have s0 : 0 < s := by positivity
  obtain ⟨D, hD, below, above, near⟩ := exists_bump g (Z := {w | ∃ j ∈ J, g.dist (⟨0, j⟩ * x) w < ρ + 3 * θ})
    (a := x.u - (ρ + 3 * θ)) (b := x.u + (ρ + 3 * θ)) (fun w ⟨j, _, lt⟩ => by simpa using Gauge.u_mem_of_dist_le lt.le) θ0
    (t := (1 + τ / 4) * s) (by positivity)
  replace near w (hw : w ∈ tsupport D) : ∃ j ∈ J, g.dist (⟨0, j⟩ * x) w < ρ + 4 * θ := by
    obtain ⟨y, ⟨j, hj, h₁⟩, h₂⟩ := near w hw
    exact ⟨j, hj, by linarith [g.dist_triangle (⟨0, j⟩ * x) y w]⟩
  refine ⟨D, s, c, _, ρ + θ, hD, ?_, mul_le_of_le_one_right σ0.le ϑ1, by linarith, c0, by grw [← high, hs]; linarith,
    fun v hv => (mass v hv).2, fun w hw => (near w hw).imp fun j hj => ⟨hj.1, by linarith [hj.2]⟩, fun l => ?_⟩
  · exact (mul_pos (by positivity) (volume_ball_pos (g := g) (Pt.mk 0 (1 : K) * x) (r := ρ + 3 * θ) (by linarith))).trans_le
      (mul_real_le_integral hD.integrable hD.nonneg (by positivity) fun w hw => above w ⟨1, J.one_mem, hw⟩)
  choose ξ hξ ξle leξ ξnear using fun j : K =>
    exists_bump g (Z := g.ball (⟨l, j⟩ * z) ρ) (fun _ hw => Gauge.u_mem_of_dist_le (le_of_lt (α := ℝ) hw)) θ0 s0.le
  replace ξnear j w (hw : w ∈ tsupport (ξ j)) : g.dist (⟨l, j⟩ * z) w < ρ + θ :=
    (ξnear j w hw).elim fun y hy => (g.dist_triangle _ y _).trans_lt (add_lt_add hy.1 hy.2)
  obtain ⟨P, total⟩ := exists_source (B := (fun j => (⟨l, j⟩ : Pt K) * z) '' (J : Set K))
    (Ψ := {φ | ∃ j ∈ J, 1 ≤ g.len ⟨0, j⟩ ∧ g.dist ⟨0, j⟩ φ < 1 / 4}) u s0.le
    (fun ⟨j, _, ge, lt⟩ => by rw [Gauge.dist, mul_one, g.len_inv] at lt; linarith)
    (fun i hi => ⟨hξ i, ξle i, ξnear i, i, mem i hi, rfl⟩) fun i hi j hj ne w hw w' hw' =>
    ⟨_, mul_mem (mem j hj) (inv_mem (mem i hi)), apart i hi j hj ne, by
      rw [show (⟨0, j * i⁻¹⟩ : Pt K) = ⟨l, j⟩ * z * (⟨l, i⟩ * z)⁻¹ by ext <;> simp [mul_assoc]]
      grw [dist_mul_le, dist_inv]
      linarith [ξnear i w hw, ξnear j w' hw']⟩
  have same y r : volume.real (g.ball y r) = volume.real (g.ball 1 r) := congrArg ENNReal.toReal (g.volume_ball y r)
  refine ⟨P, ?_, ?_⟩
  · refine (integral_le_mul_real (Z := ⋃ i ∈ u, g.ball (⟨0, i⟩ * x) (ρ + 4 * θ))
      (measure_biUnion_ne_top u.finite_toSet fun _ _ => volume_ball_ne_top _ _) (fun w => ⟨hD.nonneg w, below w⟩)
      fun w hw => ?_).trans ?_
    · obtain ⟨j, hj, lt⟩ := near w (subset_tsupport _ hw)
      obtain ⟨i, hi, le⟩ := represent j hj
      exact mem_biUnion hi ((le _ _).trans_lt lt)
    simp only [total, Finset.sum_apply]
    grw [integral_finsetSum _ fun i _ => (hξ i).integrable, measureReal_biUnion_finset_le, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    grw [same, growth, ← mul_real_le_integral (hξ i).integrable (hξ i).nonneg s0 (leξ i), same (_ * z),
      ← show (1 + τ / 4) * (1 + τ / 4) ≤ 1 + τ by nlinarith]
    linarith
  refine hS.red_le (isDivisor_left hD _) (P.isDivisor_sum le_rfl) (U := z.u - x.u + log 2) (a := a)
    (t := τ * s * (exp l * z.freq) / 16) (u.isCompact_biUnion fun i _ => isCompact_closedBall g (⟨0, i⟩ * (z * x⁻¹)) θ) θ0
    (fun φ hφ => ?_) (by positivity) (fun φ hφ w hw w' close => ?_) band
    (fun v hv => (mass v hv).1.trans (measure_mono fun φ ⟨j, hj, le⟩ =>
      (represent j hj).elim fun i hi => mem_biUnion hi.1 ((hi.2 _ _).trans le))) ?_
  · obtain ⟨i, -, le⟩ := mem_iUnion₂.1 hφ
    have := Gauge.u_mem_of_dist_le (g := g) le
    simp at this
    constructor <;> linarith [h.apart, log_two_gt_d9]
  · obtain ⟨i, hi, (le : g.dist _ φ ≤ θ)⟩ := mem_iUnion₂.1 hφ
    obtain ⟨-, ⟨j, hj, rfl⟩, (lt : g.dist (⟨l, j⟩ * z) w < _)⟩ := P.exists_centre hw
    have freq : (1 - 1 / 2) * (exp l * z.freq) ≤ w.freq := by
      simpa [Pt.freq, exp_add] using Gauge.le_frequency_of_dist_le (r := 1 / 2) (lt.le.trans (by linarith))
    refine lt_of_lt_of_le ?_ (above _ ⟨_, h.normal _ (mul_mem (inv_mem (mem i hi)) hj), ?_⟩)
    · grw [P.sum_le le_rfl, ← freq]
      field_simp
      linarith
    rw [← g.dist_mul_left _ _ (.central l), mul_inv_cancel_left,
      show Pt.central l * (⟨0, (z * x⁻¹).sheet⁻¹ * (i⁻¹ * j) * (z * x⁻¹).sheet⟩ * x) =
        (⟨0, i⟩ * (z * x⁻¹))⁻¹ * (⟨l, j⟩ * z) by ext <;> simp [mul_assoc, add_comm]]
    grw [g.dist_triangle _ (φ⁻¹ * w), dist_mul_le, dist_inv]
    linarith
  · grw [show A ≤ τ * σ / (32 * θ) by rw [le_div_iff₀ (by positivity)]; linarith, low, hs, exp_neg, exp_add, exp_sub,
      exp_log two_pos, Pt.freq, Pt.freq]
    apply le_of_eq; field_simp; ring

theorem IsMove.bridges (h : IsMove T g 𝒱 J x z θ δ δ') (hS : HasMeasures T g S) (band : IsBand 𝒱)
    {y : Pt K → RealFiltration G.Sub} {M ε R ω r : ℝ} (far : HasFarSections T g S y ε R ω r)
    (continuous : ∃ u₀ : ℝ, ∀ x x' : Pt K, u₀ ≤ x.u → g.dist x x' ≤ r → dist (y x) (y x') ≤ ε)
    (doubling : g.Doubling M) (hM : 1 ≤ M) (θ0 : 0 < θ) (ε0 : 0 < ε) (r0 : 0 < r) (r1 : r ≤ 1 / 8) (rω : 2 * r ≤ ω)
    (ωR : ω ≤ R) (hω : 9 * ω * R ≤ 2 * ε ^ 2) (δ0 : 0 < δ) (le : δ ≤ δ') (thin : 64 * (M + R) * θ ≤ ω / R * r) :
    ∀ᶠ l in atTop, Bridges ((exp l * δ') • T.depth 𝒱) ((exp l * δ) • T.depth 𝒱) (2 * ε / R) (2 * ε)
      ((fun j => y (⟨l, j⟩ * z)) '' (J : Set K)) ((fun j => y (⟨l, j⟩ * x)) '' (J : Set K)) := by
  have ω0 : 0 < ω := by linarith
  have R0 := ω0.trans_le ωR
  have δ0' := δ0.trans_le le
  have v0 := band.pos
  obtain ⟨u₀, continuous⟩ := continuous
  obtain ⟨D, s, c, Ψ, ρ, hD, pos, hs, hρ, c0, deep, mass, close, source⟩ := h.exists_layout hS band (A := 2 * R) doubling hM θ0
    (div_pos ω0 R0) ((div_le_one R0).2 ωR) r0 r1 r0 δ0 (by nlinarith) (by nlinarith)
  obtain ⟨A, lip⟩ := (eventually_isLip hD).exists
  filter_upwards [far (t := 2 * R * δ) (e := ω * ((∫ w, D w) / 2) * (δ * volume.real 𝒱) / (⌊2 * R / ω⌋₊ + 1))
    (IsCompact.union hD.hasCompactSupport (isCompact_u_mem z.u z.u)) lip subset_union_left band.measurable band.ne_top
    (by positivity) (by positivity), eventually_ge_atTop (u₀ - x.u)] with l ⟨η, μ, hη, sections⟩ late
  obtain ⟨P, degrees, schwarz⟩ := source l
  have move j (x : Pt K) : Pt.central l * (⟨0, j⟩ * x) = ⟨l, j⟩ * x := by ext <;> simp
  have sub : (fun j => (⟨l, j⟩ : Pt K) * z) '' (J : Set K) ⊆ (Pt.central l * ·) '' (tsupport D ∪ {w | w.u ∈ Icc z.u z.u}) :=
    image_subset_iff.2 fun j _ => ⟨_, .inr (by simp), move j z⟩
  have bound : 2 * ε / (2 * ε / R) = R := by field_simp
  have error : 18 * ω ≤ 2 * ε * (2 * ε / R) := by field_simp; linarith
  rw [mul_left_comm] at sections
  obtain ⟨m, n, Θ, ρ', Z, hm, hn, bounded, lt, bridge⟩ := P.exists_isBridge hS band (δ' := exp l * δ') (F := exp l * z.freq)
    (Y := {w ∈ near (2 * ε / R) (2 * ε) ((fun j => y (⟨l, j⟩ * z)) '' (J : Set K)) | w.mean ≤ μ + ω})
    (Y' := {w ∈ near (2 * ε / R) (2 * ε) ((fun j => y (⟨l, j⟩ * x)) '' (J : Set K)) | μ - ω ≤ w.mean})
    (by positivity) (by positivity) ω0 ωR sections sub hs hρ (isDivisor_left hD _) (by rwa [integral_left])
    (by rwa [integral_left]) schwarz (by linarith) (by simp [Pt.freq, exp_add]) c0 mass
    (by grw [← rω]; linarith [mul_le_mul_of_nonneg_left deep (exp_pos l).le])
    (by rw [integral_left]; apply le_of_eq; field_simp)
    (fun w hw => by
      obtain ⟨b, d, mean⟩ := hη w (sub hw)
      obtain ⟨j, hj, rfl⟩ := hw
      exact ⟨b, ⟨by rwa [bound], _, ⟨j, hj, rfl⟩, d.trans (by linarith)⟩, by linarith [abs_le.1 mean]⟩)
    fun w hw => by
      rw [mem_tsupport_left] at hw
      obtain ⟨b, d, mean⟩ := hη w ⟨_, .inl hw, mul_inv_cancel_left ..⟩
      obtain ⟨j, hj, lt⟩ := close _ hw
      rw [← g.dist_mul_left _ _ (.central l), mul_inv_cancel_left, move] at lt
      have := continuous _ _ (by simpa using late) lt.le
      exact ⟨b, ⟨by rwa [bound], _, ⟨j, hj, rfl⟩, (dist_triangle_right _ _ (y w)).trans (by linarith)⟩,
        by linarith [abs_le.1 mean]⟩
  refine ⟨⟨smul_depth_pos (by positivity) band.depth_pos, smul_depth_pos (by positivity) band.depth_pos, by positivity,
    by positivity⟩, fun u w => ?_, m, n, Θ, ρ', Z, hm.map id fun _ => And.left, hn.map id fun _ => And.left, ?_, bounded, lt,
    bridge.mono (by linarith)⟩
  · simp only [size_smul, band.size_depth]
    rw [← div_div _ (_ * δ'), ← div_div _ (_ * δ)]
    exact div_le_div_of_nonneg_right (antitoneOn_pairing_div band.depth_pos.le u w (mem_Ioi.2 (by positivity))
      (mem_Ioi.2 (by positivity)) (by gcongr)) v0.le
  · linarith [hm.le_const fun _ => And.right, hn.const_le fun _ => And.right]

end FontaineMazurTheory.Local.Principle
