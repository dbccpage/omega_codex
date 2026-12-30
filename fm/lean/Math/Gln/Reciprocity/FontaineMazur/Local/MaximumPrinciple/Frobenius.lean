import Gln.Reciprocity.FontaineMazur.Local.MaximumPrinciple.SheetMarking

noncomputable section

open MeasureTheory Set Real Filter Topology
open scoped RealInnerProductSpace

namespace FontaineMazurTheory.Local.Principle

section

variable {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace} {G : Ground Λ} {g : Gauge K} {T : Sites K Λ} {M M' : ℝ}

theorem boundedBy_mono {𝒞 : T.Curves G g} (h : 𝒞.BoundedBy M) (le : M ≤ M') : 𝒞.BoundedBy M' :=
  ⟨h.two_le.trans le, fun p hp => (h.bad_le p hp).trans le, fun r r0 r1 => (h.doubling r r0 r1).trans (by gcongr),
    fun hD one lip x => le_trans (by gcongr) (h.conductor hD one lip x)⟩

structure IsEquivariant (g : Gauge K) (𝒱 : Set T.Place) (N K₀ : Subgroup K) (u₀ M : ℝ)
    (f : SimpleFunc K (RealFiltration G.Sub)) : Prop where
  curves : ∃ 𝒞 : T.Curves G g, 𝒞.BoundedBy M ∧ HasMeasures T g 𝒞.curve
  normal : N.Normal
  gap : HasGap g N
  le : N ≤ K₀
  index : M⁻¹ ≤ volume.real (K₀ : Set K)
  const : ∀ k, ∀ n ∈ N, f (k * n) = f k
  symmetric : ∀ k ∈ K₀, ∃ e : Embedding G.toBundle G.toBundle, ∀ j, f (j * k) = e.filt (f j)
  value : ∀ k, IsMarkValue u₀ M (f k)
  measurable : MeasurableSet 𝒱
  mass : volume.real 𝒱 ∈ Icc M⁻¹ M
  places : ∀ v ∈ 𝒱, IsSpread K₀ M⁻¹ v ∧ localGroup K₀ v ≤ onSheets N

end

theorem eventually_defect_le : ∃ (M₀ : ℝ) (C : ℕ), ∀ {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace} {G : Ground Λ} {g : Gauge K}
    {T : Sites K Λ} {𝒱 : Set T.Place} {N K₀ : Subgroup K} {f : SimpleFunc K (RealFiltration G.Sub)} {u₀ M l δ : ℝ}, M₀ ≤ M →
    IsEquivariant g 𝒱 N K₀ u₀ M f → M ^ C * exp u₀ ≤ exp l → 0 < δ → M ^ C * δ ≤ exp l → ∀ᶠ l' in atTop,
    2 * defect (δ • T.depth 𝒱) (sheetBarycentre T u₀ f l') (sheetBarycentre T u₀ f l) ≤ size (δ • T.depth 𝒱) * (M ^ 4)⁻¹ ^ 2 := by
  obtain ⟨M₀, C₁, orbits⟩ := moderate_orbits
  obtain ⟨C₂, fibres⟩ := exists_stepFibres
  obtain ⟨c, -, primes⟩ := abs_integral_weight_strip_sub_le
  obtain ⟨C, hC⟩ : ∃ C, 12 * C₁ + 13 * C₂ + 261 ≤ C := ⟨_, le_rfl⟩
  refine ⟨max M₀ (max c 200000), C, ?_⟩
  intro K _ _ Λ G g T 𝒱 N K₀ f u₀ M l δ large h high δ0 shallow
  obtain ⟨hM₀, hc, big⟩ : M₀ ≤ M ∧ c ≤ M ∧ 200000 ≤ M := by simpa only [max_le_iff] using large
  obtain ⟨𝒞, bounded, hS⟩ := h.curves
  have M0 : 0 < M := by linarith
  have M1 : 1 ≤ M := by linarith
  have mono {a b : ℕ} (le : a ≤ b) : M ^ a ≤ M ^ b := pow_le_pow_right₀ M1 le
  have up : M ≤ M ^ 12 := le_self_pow₀ M1 (by norm_num)
  have up' : M ≤ M ^ 13 := le_self_pow₀ M1 (by norm_num)
  have β0 : 0 < (M ^ 12)⁻¹ := by positivity
  have half : (M ^ 12)⁻¹ ≤ 1 / 2 := by field_simp; linarith
  have band : IsBand 𝒱 := ⟨h.measurable, (inv_pos.2 M0).trans_le h.mass.1⟩
  have gap : HasGap g K₀ := fun x lt => h.le (h.gap x lt)
  have marking := isStepMarking_sheetMarking h.gap h.const (by linarith) h.value
  have norms k : ‖f k‖ ≤ 2 * M := ((h.value k).norm_le M0.le).trans (by linarith)
  have room {n : ℕ} (lt : n < C) : M ^ n * exp u₀ ≤ exp (l - 1) := by
    grw [exp_sub, ← high, ← mono (Nat.succ_le_of_lt lt), show exp 1 ≤ M by linarith [exp_one_lt_d9], pow_succ]
    apply le_of_eq; field_simp
  have steady {t} (ht : l ≤ t) {x} (hx : x ∈ shell K₀ t (M ^ 12)⁻¹) :=
    dist_sheetBarycentre_le T (u₀ := u₀) (u := x.u) (l := t) norms (abs_le.2 ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩) half fun a b le hb => by
      have logs := log_le_log (by positivity) (room (n := 260) (by omega))
      rw [log_mul (by positivity) (by positivity), log_pow, log_exp, log_exp] at logs
      grw [primes T _ le, hc, Pt.central_u, show (b - t) / 20 ≤ -log (M ^ 13) by rw [log_pow]; push_cast at logs ⊢; linarith, exp_neg,
        exp_log (by positivity)]
      apply le_of_eq; field_simp
  obtain ⟨η, F⟩ := fibres (boundedBy_mono bounded up') (marking.mono up') (l - 1 / 2)
  replace F := F _ le_rfl
  obtain rfl := F.eq_stepEta (by grw [← pow_mul, room (by omega)]; gcongr; norm_num)
  obtain ⟨x, hx, far⟩ : ∃ x ∈ shell K₀ l (M ^ 12)⁻¹, ∀ᶠ X in comap Pt.u atTop,
      |‖T.stepEta (sheetMarking u₀ f) x‖ - ‖T.stepEta (sheetMarking u₀ f) X‖| ≤ (M ^ 13)⁻¹ := by
    by_contra none
    have : volume.real (shell K₀ l (M ^ 12)⁻¹) ≤ (M ^ 13)⁻¹ := ENNReal.toReal_le_of_le_ofReal (by positivity)
      (le_trans (measure_mono (by intro x hx; exact ⟨⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩, fun k => none ⟨x, hx, k⟩⟩)) F.norm)
    grw [volume_shell _ _ β0.le, ← h.index] at this
    field_simp at this
    linarith
  have norm {x : Pt K} (mem : x.sheet ∈ K₀) : ‖T.stepEta (sheetMarking u₀ f) x‖ = ‖sheetBarycentre T u₀ f x.u‖ :=
    (h.symmetric _ mem).elim fun e eq => by rw [stepEta_sheetMarking T eq, e.norm_filt]
  filter_upwards [eventually_comap.1 far, eventually_ge_atTop (l + 1)] with l' far apart
  have main := orbits (Z := univ) (ε := 184 * (M ^ 12)⁻¹ * (2 * M)) (y := sheetBarycentre T u₀ f l) (y' := sheetBarycentre T u₀ f l') (hM₀.trans up)
    (boundedBy_mono bounded up) hS (marking.mono up) gap ((inv_anti₀ M0 up).trans h.index) band (h.mass.2.trans up)
    (fun v hv => (h.places v hv).1.mono (inv_anti₀ M0 up)) (by grw [← pow_mul, mono (show 12 * C₁ ≤ C by omega), high]) apart δ0
    (by grw [← pow_mul, mono (show 12 * C₁ ≤ C by omega), shallow]) (by simp) (by positivity)
    (fun v hv k hk => (h.symmetric k hk).imp fun e eq x ⟨_, a, ha, near⟩ => by
      have mem : k⁻¹ * x.sheet ∈ N := by
        simpa [mul_assoc] using mul_mem (h.normal.conj_mem' a.sheet ((h.places v hv).2 ha) k) (h.gap _ (near.trans (by linarith)))
      rw [stepEta_sheetMarking T (e := e) fun j => by rw [← eq, ← h.const (j * k) _ mem, mul_assoc, mul_inv_cancel_left], e.dist_filt, e.dist_filt]
      exact ⟨steady le_rfl, steady (by linarith)⟩) (sheetBarycentre T u₀ f l')
  have close : ‖sheetBarycentre T u₀ f l‖ - ‖sheetBarycentre T u₀ f l'‖ ≤ 369 * M * (M ^ 12)⁻¹ := by
    have h₁ := (abs_le.1 (far (.central l') rfl)).2
    have h₂ : ‖sheetBarycentre T u₀ f l‖ ≤ _ + ‖sheetBarycentre T u₀ f x.u‖ := dist_triangle_left ..
    have h₃ : (M ^ 13)⁻¹ ≤ M * (M ^ 12)⁻¹ := by field_simp; nlinarith
    rw [norm hx.1, norm (x := .central l') K₀.one_mem, Pt.central_u] at h₁
    linarith [steady le_rfl hx]
  have n₁ := norm_sheetBarycentre_le T (u₀ := u₀) norms l
  have n₂ := norm_sheetBarycentre_le T (u₀ := u₀) norms l'
  have p₁ : 0 ≤ ‖sheetBarycentre T u₀ f l‖ := dist_nonneg
  have p₂ : 0 ≤ ‖sheetBarycentre T u₀ f l'‖ := dist_nonneg
  have v0 := band.pos
  grw [defect, ← main, size_smul, band.size_depth, EuclideanCone.inner_self]
  generalize ‖sheetBarycentre T u₀ f l‖ = a, ‖sheetBarycentre T u₀ f l'‖ = b at close n₁ n₂ p₁ p₂ ⊢
  calc _ = δ * volume.real 𝒱 * ((a - b) * (a + b) + 2 * (736 * M + 1) * (M ^ 12)⁻¹ * b + 2 * (a + b) * b * (M ^ 12)⁻¹ / volume.real 𝒱) := by
        field_simp; ring
    _ ≤ _ := by
        gcongr
        grw [close, n₁, n₂, ← h.mass.1]
        field_simp
        nlinarith [mul_le_mul_of_nonneg_left big (sq_nonneg M)]

theorem frobenius_at_infinity : ∃ (M₀ : ℝ) (C : ℕ), ∀ {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace} {G : Ground Λ} {g : Gauge K}
    {T : Sites K Λ} {𝒱 : Set T.Place} {N K₀ : Subgroup K} {f : SimpleFunc K (RealFiltration G.Sub)} {u₀ M l l' δ : ℝ}, M₀ ≤ M →
    IsEquivariant g 𝒱 N K₀ u₀ M f → 0 < δ → (∀ t ∈ ({l, l'} : Set ℝ), M ^ C * exp u₀ ≤ exp t ∧ M ^ C * δ ≤ exp t) →
    defect (δ • T.depth 𝒱) (sheetBarycentre T u₀ f l) (sheetBarycentre T u₀ f l') ≤ size (δ • T.depth 𝒱) / M := by
  obtain ⟨M₀, C, far⟩ := eventually_defect_le
  refine ⟨max M₀ 160, C, ?_⟩
  intro K _ _ Λ G g T 𝒱 N K₀ f u₀ M l l' δ large h δ0 high
  have big := le_of_max_le_right large
  have M0 : 0 < M := by linarith
  have depth := smul_depth_pos δ0 (IsBand.depth_pos ⟨h.measurable, (inv_pos.2 M0).trans_le h.mass.1⟩)
  have pos := size_pos depth
  obtain ⟨l₃, defects⟩ := ((toFinite ({l, l'} : Set ℝ)).eventually_all.2 fun t ht =>
    far (le_of_max_le_left large) h (high t ht).1 δ0 (high t ht).2).exists
  generalize δ • T.depth 𝒱 = Δ at *
  have near s t (ht : t ∈ ({l, l'} : Set ℝ)) :
      |pairing Δ (sheetBarycentre T u₀ f s) (sheetBarycentre T u₀ f l₃) - pairing Δ (sheetBarycentre T u₀ f s) (sheetBarycentre T u₀ f t)| ≤ size Δ / M / 4 := by
    have four := pairing_four_points depth.le (sheetBarycentre T u₀ f s) 0 (sheetBarycentre T u₀ f l₃) (sheetBarycentre T u₀ f t)
    have norm : dist (sheetBarycentre T u₀ f s) 0 ≤ 20 * (2 * M) := norm_sheetBarycentre_le T (fun k => ((h.value k).norm_le M0.le).trans (by linarith)) s
    simp only [pairing_zero_left depth.le, sub_zero, add_zero] at four
    grw [four, norm, defects t ht, ← mul_assoc (size Δ), ← sq, ← mul_pow, sqrt_sq (by positivity)]
    field_simp
    nlinarith
  have other := defect_nonneg depth.le (sheetBarycentre T u₀ f l') (sheetBarycentre T u₀ f l)
  unfold defect at other ⊢
  linarith [abs_le.1 (near l l (by simp)), abs_le.1 (near l l' (by simp)), abs_le.1 (near l' l (by simp)), abs_le.1 (near l' l' (by simp)),
    pairing_self depth.le (sheetBarycentre T u₀ f l), pairing_self depth.le (sheetBarycentre T u₀ f l')]

end FontaineMazurTheory.Local.Principle
