import Gln.Reciprocity.FontaineMazur.Local.MaximumPrinciple.Main

noncomputable section

open MeasureTheory Set Real Filter FontaineMazurTheory FontaineMazurTheory.Local FontaineMazurTheory.Local.Principle

namespace GlobalDeRham

section

variable {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace} {G : Ground Λ} {T : Sites K Λ} {g : Gauge K}
  {𝒱 : Set T.Place} {S : ℝ → (Pt K → ℝ) → G.Sub} {D E : Pt K → ℝ} {J : Subgroup K} {x : K}

theorem gauge_triangle (g : Gauge K) (p q w : Pt K) : g.dist p w ≤ g.dist p q + g.dist q w := by
  have h := g.len_mul (p⁻¹ * q) (q⁻¹ * w)
  rw [mul_assoc, mul_inv_cancel_left] at h
  exact h

theorem gauge_left (g : Gauge K) (a p q : Pt K) : g.dist (a * p) (a * q) = g.dist p q := by
  unfold Gauge.dist
  rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left]

theorem gauge_right (g : Gauge K) (a p q : Pt K) : g.dist (p * a) (q * a) = g.dist p q := by
  unfold Gauge.dist
  rw [mul_inv_rev, mul_assoc, g.len_comm, mul_assoc, mul_inv_cancel_right]

theorem gauge_one (g : Gauge K) (p : Pt K) : g.dist p 1 = g.len p := by
  unfold Gauge.dist
  rw [mul_one, g.len_inv]

theorem gauge_mem {p q : Pt K} {r : ℝ} (h : g.dist p q ≤ r) : q.u ∈ Icc (p.u - r) (p.u + r) := by
  have h₁ : |-p.u + q.u| ≤ g.dist p q := g.abs_u_le (p⁻¹ * q)
  have h₂ := abs_le.1 (h₁.trans h)
  exact ⟨by linarith [h₂.1], by linarith [h₂.2]⟩

theorem exp_div_two_le_frequency_of_dist_le {p q : Pt K} (h : g.dist p q ≤ 1 / 2) : exp p.u / 2 ≤ q.freq := by
  have h₁ : exp (p.u + -(1 / 2)) ≤ exp q.u := exp_le_exp.2 (by linarith [(gauge_mem h).1])
  have h₂ := add_one_le_exp (-(1 / 2) : ℝ)
  have h₃ := exp_pos p.u
  rw [exp_add] at h₁
  change _ ≤ exp q.u
  nlinarith

theorem gauge_ball (g : Gauge K) (p : Pt K) (r : ℝ) : volume.real (g.ball p r) = volume.real (g.ball 1 r) := by
  have e : g.ball p r = (fun w => p⁻¹ * w) ⁻¹' g.ball 1 r := by
    ext w
    change g.len (p⁻¹ * w) < r ↔ g.len (1⁻¹ * (p⁻¹ * w)) < r
    rw [inv_one, one_mul]
  rw [e, measureReal_def, measureReal_def, measure_preimage_mul]

theorem divisor_nonneg (h : g.IsDivisor D) : 0 ≤ D := (eventually_isLip h).exists.choose_spec.nonneg

theorem divisor_compact (h : g.IsDivisor D) : HasCompactSupport D :=
  (eventually_isLip h).exists.choose_spec.hasCompactSupport

theorem divisor_continuous (h : g.IsDivisor D) : Continuous D := by
  obtain ⟨A, lip⟩ := (eventually_isLip h).exists
  refine continuous_iff_continuousAt.2 fun p => tendsto_iff_dist_tendsto_zero.2 ?_
  have c : Continuous fun q : Pt K => A * g.len (q⁻¹ * p) :=
    continuous_const.mul (g.continuous.comp (continuous_inv.mul continuous_const))
  refine squeeze_zero (fun _ => dist_nonneg) (fun q => ?_) (c.tendsto' p 0 ?_)
  · exact lip.lipschitz q p
  · rw [inv_mul_cancel, g.len_one, mul_zero]

theorem divisor_integrable (h : g.IsDivisor D) : Integrable D :=
  (divisor_continuous h).integrable_of_hasCompactSupport (divisor_compact h)

theorem red_le_of_away (hS : HasMeasures T g S) (hD : g.IsDivisor D) (hE : g.IsDivisor E)
    {Φ : Set (Pt K)} {u₁ u₂ ϱ t Δ a : ℝ} (bounded : ∀ φ ∈ Φ, φ.u ∈ Icc u₁ u₂) (pos : 0 < ϱ)
    (away : ∀ φ ∈ Φ, ϱ ≤ g.len φ) (ht : 0 < t)
    (lt : ∀ φ ∈ Φ, ∀ w ∈ tsupport E, ∀ w', g.dist (φ * w) w' < ϱ → E w + t / w.freq < D w') (band : IsBand 𝒱)
    (mass : ∀ v ∈ 𝒱, .ofReal a ≤ T.kernel v Φ) (le : Δ ≤ t * a) :
    ∀ᶠ d in atTop, (S d D).red (Δ • T.depth 𝒱) ≤ (S d E).red (Δ • T.depth 𝒱) := by
  obtain ⟨f, hf, below, above, close⟩ := exists_bump g (Z := Φ) bounded pos ht.le
  have off : IsOff f := ⟨divisor_nonneg hf, divisor_continuous hf, divisor_compact hf, fun one => by
    obtain ⟨z, hz, h⟩ := close 1 one
    rw [gauge_one] at h
    exact h.not_ge (away z hz)⟩
  obtain ⟨A, lD, lf, lE⟩ := ((eventually_isLip hD).and ((eventually_isLip hf).and (eventually_isLip hE))).exists
  have swallows : Swallows D f E := fun ψ hψ w hw => by
    obtain ⟨z, hz, h⟩ := close ψ hψ
    have h₁ : f ψ / w.freq ≤ t / w.freq := div_le_div_of_nonneg_right (below ψ) w.frequency_pos₂.le
    have h₂ := lt z hz w hw (ψ * w) (by rwa [gauge_right])
    linarith
  have e : T.green f 1 = fun v => ∫ φ, f φ ∂T.kernel v := by ext; simp [Sites.green]
  refine (hS.schwarz lD lf lE off swallows).mono fun d h => Bundle.Sub.red_le_of_depth_le h
    (band.le_chart (e ▸ T.integrable_kernel off) (green_nonneg off.nonneg 1) fun v hv => le.trans ?_)
  have k := (T.isLocalKernel v).integrable_of_isOff off
  have fin : T.kernel v Φ ≠ ⊤ := measure_ne_top_of_subset (fun w hw => above w hw) (k.measure_ge_lt_top ht).ne
  have h₁ : a ≤ (T.kernel v).real Φ := (ENNReal.ofReal_le_iff_le_toReal fin).1 (mass v hv)
  rw [e]
  exact (mul_le_mul_of_nonneg_left h₁ ht.le).trans (mul_real_le_integral k off.nonneg ht above)

theorem depth_le {A l δ ϑ θ a τ σ : ℝ} (θ0 : 0 < θ) (τ0 : 0 < τ) (σ0 : 0 < σ) (δ0 : 0 < δ) (low : δ ≤ ϑ * θ * a)
    (shallow : 32 * A * θ ≤ τ * σ) : A * (exp l * δ) ≤ τ * (σ * ϑ) * exp l / 16 * a := by
  have e0 := exp_pos l
  have h₁ : 32 * A * θ * δ ≤ τ * σ * δ := mul_le_mul_of_nonneg_right shallow δ0.le
  have h₂ : τ * σ * δ ≤ τ * σ * (ϑ * θ * a) := mul_le_mul_of_nonneg_left low (by positivity)
  have h₃ : 0 < τ * σ * δ := by positivity
  have h₄ : A * δ ≤ τ * (σ * ϑ) / 16 * a := le_of_mul_le_mul_left (by nlinarith) θ0
  calc _ = exp l * (A * δ) := by ring
    _ ≤ exp l * (τ * (σ * ϑ) / 16 * a) := mul_le_mul_of_nonneg_left h₄ e0.le
    _ = _ := by ring

theorem height_lt {τ s e F h : ℝ} (τ0 : 0 < τ) (s0 : 0 < s) (e0 : 0 < e) (hF : e / 2 ≤ F) (hh : h ≤ s) :
    h + τ * s * e / 16 / F < (1 + τ / 4) * s := by
  have p : 0 < τ * s := by positivity
  have h₁ : τ * s * e / 16 / F ≤ τ * s / 8 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  linarith

theorem exists_layout_one (hS : HasMeasures T g S) (band : IsBand 𝒱) {θ δ ϑ a M τ r σ A : ℝ}
    (discrete : ∀ j ∈ J, g.len ⟨0, j⟩ = 0 ∨ 1 ≤ g.len ⟨0, j⟩) (away : ∀ j ∈ J, 1 ≤ g.len ⟨0, x * j⟩)
    (mass : ∀ v ∈ 𝒱, .ofReal a ≤ T.kernel v {φ | φ.u = 0 ∧ x⁻¹ * φ.sheet ∈ J}) (ϑ0 : 0 < ϑ) (low : δ ≤ ϑ * θ * a)
    (doubling : g.Doubling M) (hM : 1 ≤ M) (θ0 : 0 < θ) (τ0 : 0 < τ) (τ1 : τ ≤ 1) (r0 : 0 < r) (r1 : r ≤ 1 / 16)
    (σ0 : 0 < σ) (δ0 : 0 < δ) (thin : 40 * M * θ ≤ τ * r) (shallow : 32 * A * θ ≤ τ * σ) :
    ∃ (D : Pt K → ℝ) (ρ : ℝ), g.IsDivisor D ∧ 0 < ∫ w, D w ∧ ρ ≤ r ∧
      (∀ w ∈ tsupport D, ∃ j ∈ J, g.dist ⟨0, x * j⟩ w < r) ∧
      ∀ l : ℝ, ∃ P : Source g ((fun j => (⟨l, j⟩ : Pt K)) '' (J : Set K))
          {φ | ∃ j ∈ J, 1 ≤ g.len ⟨0, j⟩ ∧ g.dist ⟨0, j⟩ φ < 1 / 8} (σ * ϑ) ρ,
        ∫ w, D w ≤ (1 + τ) * ∫ w, P.total w ∧
        ∀ᶠ d in atTop, (S d (Cover.left (.central l) D)).red ((A * (exp l * δ)) • T.depth 𝒱) ≤
          (S d P.total).red ((A * (exp l * δ)) • T.depth 𝒱) := by
  obtain ⟨u, mem, cover, apart⟩ := exists_representatives discrete
  obtain ⟨ρ, ρ0, ρ1, growth⟩ := exists_radius (τ := τ / 4) (ϱ := 4 * θ) (r := r / 2) doubling (by positivity)
    (by positivity) (by positivity) (by linarith) (by nlinarith)
  have factor (k : K) : (⟨0, x * k⟩ : Pt K) = ⟨0, x⟩ * ⟨0, k⟩ := by ext <;> simp
  have represent (j : K) (hj : j ∈ J) : ∃ i ∈ u, ∀ w, g.dist ⟨0, x * i⟩ w ≤ g.dist ⟨0, x * j⟩ w := by
    obtain ⟨i, hi, h⟩ := cover j hj
    refine ⟨i, hi, fun w => ?_⟩
    have h₁ := gauge_triangle g ⟨0, x * i⟩ ⟨0, x * j⟩ w
    have h₂ : g.dist ⟨0, x * i⟩ ⟨0, x * j⟩ = g.dist ⟨0, i⟩ ⟨0, j⟩ := by rw [factor i, factor j, gauge_left]
    linarith
  have depth (l : ℝ) := depth_le (l := l) θ0 τ0 σ0 δ0 low shallow
  have s0 : 0 < σ * ϑ := by positivity
  generalize σ * ϑ = s at s0 depth ⊢
  have t0 : 0 < (1 + τ / 4) * s := by positivity
  obtain ⟨D, hD, below, above, close⟩ := exists_bump g (Z := {w | ∃ j ∈ J, g.dist ⟨0, x * j⟩ w < ρ + 3 * θ})
    (a := 0 - (ρ + 3 * θ)) (b := 0 + (ρ + 3 * θ)) (fun w hw => hw.elim fun j hj => gauge_mem hj.2.le) θ0 t0.le
  replace close (w : Pt K) (hw : w ∈ tsupport D) : ∃ j ∈ J, g.dist ⟨0, x * j⟩ w < ρ + 4 * θ := by
    obtain ⟨y, ⟨j, hj, h₁⟩, h₂⟩ := close w hw
    exact ⟨j, hj, by linarith [gauge_triangle g ⟨0, x * j⟩ y w]⟩
  refine ⟨D, ρ + θ, hD, ?_, by linarith, fun w hw => (close w hw).imp fun j hj => ⟨hj.1, by linarith [hj.2]⟩,
    fun l => ?_⟩
  · exact (mul_pos t0 (volume_ball_pos (g := g) (Pt.mk 0 (x * 1)) (r := ρ + 3 * θ) (by linarith))).trans_le
      (mul_real_le_integral (divisor_integrable hD) (divisor_nonneg hD) t0 fun w hw => above w ⟨1, J.one_mem, hw⟩)
  choose ξ hξ ξle leξ ξnear using fun j : K =>
    exists_bump g (Z := g.ball ⟨l, j⟩ ρ) (fun _ hw => gauge_mem (le_of_lt (α := ℝ) hw)) θ0 s0.le
  replace ξnear (j : K) (w : Pt K) (hw : w ∈ tsupport (ξ j)) : g.dist ⟨l, j⟩ w < ρ + θ :=
    (ξnear j w hw).elim fun y hy => (gauge_triangle g _ y _).trans_lt (add_lt_add hy.1 hy.2)
  have ratio (i j : K) (w : Pt K) (hw : w ∈ tsupport (ξ i)) (w' : Pt K) (hw' : w' ∈ tsupport (ξ j)) :
      g.dist ⟨0, j * i⁻¹⟩ (w' * w⁻¹) < 1 / 8 := by
    have e : (⟨0, j * i⁻¹⟩ : Pt K) = ⟨l, j⟩ * (⟨l, i⟩ : Pt K)⁻¹ := by ext <;> simp
    have h₁ := FontaineMazurTheory.Local.Principle.dist_mul_le (g := g) ⟨l, j⟩ (⟨l, i⟩ : Pt K)⁻¹ w' w⁻¹
    rw [FontaineMazurTheory.Local.Principle.dist_inv, ← e] at h₁
    linarith [ξnear i w hw, ξnear j w' hw']
  obtain ⟨P, total⟩ := exists_source (g := g) (B := (fun j => (⟨l, j⟩ : Pt K)) '' (J : Set K))
    (Ψ := {φ | ∃ j ∈ J, 1 ≤ g.len ⟨0, j⟩ ∧ g.dist ⟨0, j⟩ φ < 1 / 8}) (r := ρ + θ) u (ξ := ξ) (z := fun j => ⟨l, j⟩) s0.le
    (fun h => by
      obtain ⟨j, -, ge, lt⟩ := h
      rw [gauge_one] at lt
      linarith)
    (fun i hi => ⟨hξ i, ξle i, ξnear i, i, mem i hi, rfl⟩) fun i hi j hj ne w hw w' hw' =>
    ⟨_, mul_mem (mem j hj) (inv_mem (mem i hi)), apart i hi j hj ne, ratio i j w hw w' hw'⟩
  refine ⟨P, ?_, ?_⟩
  · refine (integral_le_mul_real (Z := ⋃ i ∈ u, g.ball ⟨0, x * i⟩ (ρ + 4 * θ))
      (measure_biUnion_ne_top u.finite_toSet fun _ _ => volume_ball_ne_top _ _)
      (fun w => ⟨divisor_nonneg hD w, below w⟩) fun w hw => ?_).trans ?_
    · obtain ⟨j, hj, lt⟩ := close w (subset_tsupport _ hw)
      obtain ⟨i, hi, le⟩ := represent j hj
      exact mem_biUnion hi ((le _).trans_lt lt)
    simp only [total, Finset.sum_apply]
    rw [integral_finsetSum _ fun i _ => divisor_integrable (hξ i), Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (measureReal_biUnion_finset_le _ _) t0.le).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have h₁ := mul_real_le_integral (divisor_integrable (hξ i)) (divisor_nonneg (hξ i)) s0 (leξ i)
    rw [gauge_ball] at h₁
    rw [gauge_ball]
    have h₂ : 0 ≤ s * volume.real (g.ball 1 ρ) := mul_nonneg s0.le measureReal_nonneg
    calc _ ≤ (1 + τ / 4) * s * ((1 + τ / 4) * volume.real (g.ball 1 ρ)) := mul_le_mul_of_nonneg_left growth t0.le
      _ = (1 + τ / 4) * (1 + τ / 4) * (s * volume.real (g.ball 1 ρ)) := by ring
      _ ≤ (1 + τ) * (s * volume.real (g.ball 1 ρ)) := mul_le_mul_of_nonneg_right (by nlinarith) h₂
      _ ≤ _ := mul_le_mul_of_nonneg_left h₁ (by linarith)
  have form (φ : Pt K) (h : φ.u = 0) : φ = ⟨0, x * (x⁻¹ * φ.sheet)⟩ := by ext <;> simp [h]
  refine red_le_of_away hS (isDivisor_left hD _) (P.isDivisor_sum le_rfl) (u₁ := 0) (u₂ := 0) (ϱ := θ)
    (t := τ * s * exp l / 16) (fun φ hφ => ⟨hφ.1.ge, hφ.1.le⟩) θ0 (fun φ hφ => ?_) (by positivity)
    (fun φ hφ w hw w' lt' => ?_) band mass (depth l)
  · have h := away _ hφ.2
    rw [← form φ hφ.1] at h
    linarith
  · obtain ⟨-, ⟨j, hj, rfl⟩, (lt : g.dist ⟨l, j⟩ w < _)⟩ := P.exists_centre hw
    have freq : exp l / 2 ≤ w.freq := exp_div_two_le_frequency_of_dist_le (g := g) (p := ⟨l, j⟩) (lt.le.trans (by linarith))
    refine (height_lt τ0 s0 (exp_pos l) freq (P.sum_le le_rfl w)).trans_le (above _ ⟨_, mul_mem hφ.2 hj, ?_⟩)
    have zero : φ.u = 0 := hφ.1
    have e : Pt.central l * (⟨0, x * (x⁻¹ * φ.sheet * j)⟩ : Pt K) = φ * ⟨l, j⟩ := by ext <;> simp [zero, mul_assoc]
    rw [← gauge_left g (.central l), mul_inv_cancel_left, e]
    have h := gauge_triangle g (φ * ⟨l, j⟩) (φ * w) w'
    rw [gauge_left] at h
    linarith

theorem bridges_one (hS : HasMeasures T g S) (band : IsBand 𝒱) {y : Pt K → RealFiltration G.Sub}
    {θ δ δ' ϑ a c M ε R ω r : ℝ} (discrete : ∀ j ∈ J, g.len ⟨0, j⟩ = 0 ∨ 1 ≤ g.len ⟨0, j⟩)
    (away : ∀ j ∈ J, 1 ≤ g.len ⟨0, x * j⟩)
    (large : ∀ v ∈ 𝒱, .ofReal a ≤ T.kernel v {φ | φ.u = 0 ∧ x⁻¹ * φ.sheet ∈ J})
    (mass : ∀ v ∈ 𝒱, T.kernel v {φ | ∃ j ∈ J, 1 ≤ g.len ⟨0, j⟩ ∧ g.dist ⟨0, j⟩ φ < 1 / 8} ≤ .ofReal c)
    (c0 : 0 ≤ c) (ϑ0 : 0 < ϑ) (ϑ1 : ϑ ≤ 1) (low : δ ≤ ϑ * θ * a) (high : ϑ * c ≤ δ')
    (far : HasFarSections T g S y ε R ω r)
    (continuous : ∃ u₀ : ℝ, ∀ p p' : Pt K, u₀ ≤ p.u → g.dist p p' ≤ r → dist (y p) (y p') ≤ ε)
    (doubling : g.Doubling M) (hM : 1 ≤ M) (MR : M ≤ R) (θ0 : 0 < θ) (ε0 : 0 < ε) (r0 : 0 < r) (r1 : r ≤ 1 / 8)
    (rω : 2 * r ≤ ω) (ωR : ω ≤ R) (hω : 9 * ω * R ≤ 2 * ε ^ 2) (δ0 : 0 < δ) (le : δ ≤ δ')
    (thin : 64 * (M + R) * θ ≤ ω / R * r) :
    ∀ᶠ l in atTop, Bridges ((exp l * δ') • T.depth 𝒱) ((exp l * δ) • T.depth 𝒱) (2 * ε / R) (2 * ε)
      ((fun j => y ⟨l, j⟩) '' (J : Set K)) ((fun j => y ⟨l, x * j⟩) '' (J : Set K)) := by
  have ω0 : 0 < ω := by linarith
  have R0 := ω0.trans_le ωR
  have δ0' := δ0.trans_le le
  have v0 := band.pos
  obtain ⟨u₀, continuous⟩ := continuous
  have Mθ : 0 ≤ M * θ := by positivity
  have Rθ : M * θ ≤ R * θ := mul_le_mul_of_nonneg_right MR θ0.le
  obtain ⟨D, ρ, hD, pos, hρ, close, source⟩ := exists_layout_one hS band (A := 2 * R) (r := r / 2) discrete away large
    ϑ0 low doubling hM θ0 (div_pos ω0 R0) ((div_le_one R0).2 ωR) (by linarith) (by linarith) r0 δ0 (by linarith)
    (by linarith)
  obtain ⟨A, lip⟩ := (eventually_isLip hD).exists
  have compact : IsCompact (range fun k : K => (⟨0, k⟩ : Pt K)) :=
    isCompact_range (TowerGroup.continuous_mk continuous_const continuous_id)
  filter_upwards [far (t := 2 * R * δ) (e := ω * ((∫ w, D w) / 2) * (δ * volume.real 𝒱) / (⌊2 * R / ω⌋₊ + 1))
    (IsCompact.union lip.hasCompactSupport compact) lip subset_union_left band.measurable band.ne_top
    (by positivity) (by positivity), eventually_ge_atTop u₀] with l ⟨η, μ, hη, sections⟩ late
  obtain ⟨P, degrees, schwarz⟩ := source l
  have move (k : K) : Pt.central l * (⟨0, k⟩ : Pt K) = ⟨l, k⟩ := by ext <;> simp
  have sub : (fun j => (⟨l, j⟩ : Pt K)) '' (J : Set K) ⊆
      (Pt.central l * ·) '' (tsupport D ∪ range fun k : K => (⟨0, k⟩ : Pt K)) :=
    image_subset_iff.2 fun j _ => ⟨_, .inr ⟨j, rfl⟩, move j⟩
  have bound : 2 * ε / (2 * ε / R) = R := by field_simp
  have error : 18 * ω ≤ 2 * ε * (2 * ε / R) := by field_simp; linarith
  have deep : 2 * exp l * (r * ϑ * c) ≤ ω * (exp l * δ') := by
    have h₁ : 2 * r * (ϑ * c) ≤ ω * δ' := mul_le_mul rω high (by positivity) ω0.le
    linarith [mul_le_mul_of_nonneg_left h₁ (exp_pos l).le]
  have freq : ∀ z ∈ (fun j => (⟨l, j⟩ : Pt K)) '' (J : Set K), z.freq ≤ exp l := by
    rintro _ ⟨j, -, rfl⟩
    exact le_rfl
  rw [mul_left_comm] at sections
  obtain ⟨m, n, Θ, ρ', Z, hm, hn, bounded, lt, bridge⟩ := P.exists_isBridge hS band (δ' := exp l * δ') (F := exp l)
    (Y := {w ∈ near (2 * ε / R) (2 * ε) ((fun j => y ⟨l, j⟩) '' (J : Set K)) | w.mean ≤ μ + ω})
    (Y' := {w ∈ near (2 * ε / R) (2 * ε) ((fun j => y ⟨l, x * j⟩) '' (J : Set K)) | μ - ω ≤ w.mean})
    (by positivity) (by positivity) ω0 ωR sections sub (mul_le_of_le_one_right r0.le ϑ1) (by linarith)
    (isDivisor_left hD _) (by rwa [FontaineMazurTheory.Local.Principle.integral_left]) (by rwa [FontaineMazurTheory.Local.Principle.integral_left])
    schwarz (by linarith) freq c0 mass deep
    (by rw [FontaineMazurTheory.Local.Principle.integral_left]; apply le_of_eq; field_simp)
    (fun w hw => by
      obtain ⟨b, d, mean⟩ := hη w (sub hw)
      obtain ⟨j, hj, rfl⟩ := hw
      exact ⟨b, ⟨by rwa [bound], _, ⟨j, hj, rfl⟩, d.trans (by linarith)⟩, by linarith [abs_le.1 mean]⟩)
    fun w hw => by
      rw [mem_tsupport_left] at hw
      obtain ⟨b, d, mean⟩ := hη w ⟨_, .inl hw, mul_inv_cancel_left ..⟩
      obtain ⟨j, hj, lt⟩ := close _ hw
      rw [← gauge_left g (.central l), mul_inv_cancel_left, move] at lt
      have := continuous ⟨l, x * j⟩ w late (by linarith)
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

open Classical in
theorem len_sheet {N : Subgroup K} {b : ℝ} (hg : ∀ φ : Pt K, g.len φ = b * |φ.u| + if φ.sheet ∈ N then 0 else 1)
    (k : K) : g.len ⟨0, k⟩ = if k ∈ N then 0 else 1 := by
  rw [hg]
  simp

open Classical in
theorem ratios_subset {N : Subgroup K} {b : ℝ} (hb : 1 ≤ b)
    (hg : ∀ φ : Pt K, g.len φ = b * |φ.u| + if φ.sheet ∈ N then 0 else 1) (le : N ≤ J) :
    {φ : Pt K | ∃ j ∈ J, 1 ≤ g.len ⟨0, j⟩ ∧ g.dist ⟨0, j⟩ φ < 1 / 8} ⊆
      {φ | |φ.u| ≤ 1 / 8 ∧ φ.sheet ∈ J ∧ φ.sheet ∉ N} := by
  rintro φ ⟨j, hj, ge, lt⟩
  have hu := gauge_mem lt.le
  have out : j ∉ N := fun h => by
    rw [len_sheet hg, if_pos h] at ge
    linarith
  have mem : j⁻¹ * φ.sheet ∈ N := by
    by_contra h
    have e := hg ((⟨0, j⟩ : Pt K)⁻¹ * φ)
    rw [if_neg (show ((⟨0, j⟩ : Pt K)⁻¹ * φ).sheet ∉ N from h)] at e
    have h₁ : 0 ≤ b * |((⟨0, j⟩ : Pt K)⁻¹ * φ).u| := mul_nonneg (by linarith) (abs_nonneg _)
    have h₂ : g.len ((⟨0, j⟩ : Pt K)⁻¹ * φ) < 1 / 8 := lt
    linarith
  have h₁ : (0 : ℝ) - 1 / 8 ≤ φ.u := hu.1
  have h₂ : φ.u ≤ (0 : ℝ) + 1 / 8 := hu.2
  refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, ?_, fun h => out ?_⟩
  · exact (J.mul_mem_cancel_left (inv_mem hj)).1 (le mem)
  · exact inv_mem_iff.1 ((N.mul_mem_cancel_right h).1 mem)

end

open Classical in
theorem eventually_bridges_one : ∀ᶠ C : ℕ in atTop, ∀ {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace}
    {G : Ground Λ} {T : Sites K Λ} {g : Gauge K} {N J : Subgroup K} {b ε M a c ϑ δ δ' : ℝ}
    {y : Pt K → RealFiltration G.Sub} {𝒱 : Set T.Place} {x : K}, N.Normal → IsOpen (N : Set K) → 1 ≤ b →
    (∀ φ : Pt K, g.len φ = b * |φ.u| + if φ.sheet ∈ N then 0 else 1) → IsAnalytic T g ε M y → N ≤ J → x ∉ J →
    IsBand 𝒱 → 0 ≤ c → (∀ v ∈ 𝒱, .ofReal a ≤ T.kernel v {φ | φ.u = 0 ∧ x⁻¹ * φ.sheet ∈ J} ∧
      T.kernel v {φ | |φ.u| ≤ 1 / 8 ∧ φ.sheet ∈ J ∧ φ.sheet ∉ N} ≤ .ofReal c) →
    0 < ϑ → ϑ ≤ 1 → 0 < δ → δ ≤ δ' → δ ≤ ϑ * (ε / M) ^ C * a → ϑ * c ≤ δ' →
    ∀ᶠ l in atTop, Bridges ((exp l * δ') • T.depth 𝒱) ((exp l * δ) • T.depth 𝒱) (2 * (40 * ε) / (60 * M))
      (2 * (40 * ε)) ((fun j => y ⟨l, j⟩) '' (J : Set K)) ((fun j => y ⟨l, x * j⟩) '' (J : Set K)) := by
  obtain ⟨k, sections⟩ := exists_sections
  filter_upwards [eventually_ge_atTop (k + 22)] with C hC
  intro K _ _ Λ G T g N J b ε M a c ϑ δ δ' y 𝒱 x _ _ hb hg h NJ hx band c0 mass ϑ0 ϑ1 δ0 deeper low high
  obtain ⟨small, S, hS, far, continuous⟩ := sections h
  obtain ⟨M0, q0, half, le, eq⟩ := h.ratio
  generalize ε / M = q at *
  have ε0 := q0.trans_le le
  have M2 := h.two_le
  have Mq := eq.trans_le h.le_one
  have quarter : q ^ 2 ≤ 1 / 4 := by nlinarith
  have discrete : ∀ j ∈ J, g.len ⟨0, j⟩ = 0 ∨ 1 ≤ g.len ⟨0, j⟩ := fun j _ => by
    rw [len_sheet hg]
    by_cases hj : j ∈ N
    · exact .inl (if_pos hj)
    · exact .inr (if_neg hj).ge
  have away : ∀ j ∈ J, 1 ≤ g.len ⟨0, x * j⟩ := fun j hj => by
    rw [len_sheet hg]
    exact (if_neg fun hN => hx ((J.mul_mem_cancel_right hj).1 (NJ hN))).ge
  refine bridges_one hS band discrete away (fun v hv => (mass v hv).1)
    (fun v hv => (measure_mono (ratios_subset hb hg NJ)).trans (mass v hv).2) c0 ϑ0 ϑ1 low high far continuous
    h.doubling (by linarith) (by linarith) (by positivity) (by positivity) (by positivity)
    (by linarith) (by linarith) (by linarith) ?_ δ0 deeper ?_
  · rw [show 9 * q ^ 2 * (60 * M) = 540 * (M * q) * q by ring, eq]; nlinarith
  grw [pow_le_pow_of_le_one q0.le (by linarith) hC]
  calc _ = 234240 * q ^ 18 * (M * q) ^ 2 * (q ^ 2 / (60 * M) * q ^ k) := by field_simp; ring
    _ ≤ 1 * (q ^ 2 / (60 * M) * q ^ k) := by gcongr; grw [Mq, half]; norm_num
    _ = _ := one_mul _

end GlobalDeRham
