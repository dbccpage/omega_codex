import Gln.Reciprocity.FontaineMazur.Local.MaximumPrinciple.ShellDivisors
import Gln.Reciprocity.FontaineMazur.Local.Fibres.ModerateFrequencySections

noncomputable section

open MeasureTheory Set Real Filter Topology
open scoped RealInnerProductSpace

namespace FontaineMazurTheory.Local.Principle

variable {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace} {G : Ground Λ} {T : Sites K Λ} {g : Gauge K}

theorem mean_sub_le_dist (y z : RealFiltration G.Sub) : y.mean - z.mean ≤ dist y z := by
  have top (y : RealFiltration G.Sub) : ⟪.indicator ⊤, y⟫ = y.mean := by
    simp [RealFiltration.inner_indicator_eq_lovasz_val_inf, RealFiltration.mean]
  rw [← top, ← top]
  exact (EuclideanCone.inner_sub_inner_le ..).trans (mul_le_of_le_one_left dist_nonneg (norm_le_of_isBounded
    ⟨RealFiltration.const_le_iff.2 fun a ha => by rw [RealFiltration.step_indicator]; grind,
      RealFiltration.le_const_iff.2 fun a ha => by rw [RealFiltration.step_indicator]; grind⟩ zero_le_one))

theorem HasLevels.exists_le {η y : Pt K → RealFiltration G.Sub} {δ : Λ} {Γ R ω e ε : ℝ} {B A B' A' : Set (Pt K)}
    (h : HasLevels η (Γ • δ) ω e B A) (hδ : 0 < δ) (bounded : ∀ x, (η x).IsBounded R) (ω0 : 0 < ω) (ε0 : 0 < ε) (ωR : ω ≤ R)
    (deep : 2 * R ≤ Γ) (small : 72 * R * ω ≤ ε ^ 2) (he : e ≤ ω / R)
    (source : ∀ z ∈ B, (η z).mean ≤ ω ∧ ∃ w ∈ B', dist (η z) (y w) ≤ ε)
    (target : ∀ x ∈ A, -ω ≤ (η x).mean ∧ ∃ w ∈ A', dist (η x) (y w) ≤ ε) (u : RealFiltration G.Sub) :
    ∃ z ∈ B', ∃ x ∈ A', ⟪u, y z⟫ ≤ pairing δ u (y x) / size δ + 4 * ε * ‖u‖ := by
  obtain ⟨m, n, hm, hn, levels⟩ := h
  have main := inner_le_of_levels hm hn hδ (fun _ _ => bounded _) (fun _ _ => bounded _) ω0 ωR deep ε0 small
    (by linarith [hm.le_const fun z hz => (source z hz).1, hn.const_le fun x hx => (target x hx).1])
    (fun U c => (levels U c).trans (add_le_add le_rfl he)) u
  obtain ⟨z, hz, h₁⟩ := hm.exists_le fun z => ⟪u, η z⟫
  obtain ⟨x, hx, h₂⟩ := hn.exists_ge fun x => pairing δ u (η x) / size δ
  obtain ⟨-, z', hz', dz⟩ := source z hz
  obtain ⟨-, x', hx', dx⟩ := target x hx
  have u0 : 0 ≤ ‖u‖ := dist_nonneg
  have := EuclideanCone.inner_sub_inner_le u (y z') (η z)
  grw [dist_comm, dz] at this
  exact ⟨z', hz', x', hx', by linarith [pairing_div_le hδ dx u]⟩

structure IsSpread (K₀ : Subgroup K) (c : ℝ) (v : T.Place) : Prop where
  all : ∀ t, ∃ h ∈ localGroup K₀ v, h.u = t
  mass : ∀ {t γ}, 1 ≤ t → 0 < γ → γ ≤ 1 / 2 → .ofReal (c * γ) ≤ T.kernel v (shell K₀ t γ)

theorem moderate : ∃ (M₀ : ℝ) (C : ℕ), ∀ {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace} {G : Ground Λ} {g : Gauge K}
    {T : Sites K Λ} {𝒞 : T.Curves G g} {z : SimpleFunc (Pt K) (RealFiltration G.Sub)} {u₀ M l l' δ : ℝ} {K₀ : Subgroup K}
    {𝒱 : Set T.Place} {Z : Set (Pt K)} {ι : Type} (cell : SimpleFunc T.Place ι), M₀ ≤ M → 𝒞.BoundedBy M → HasMeasures T g 𝒞.curve →
    IsStepMarking g u₀ M z → HasGap g K₀ → M⁻¹ ≤ volume.real (K₀ : Set K) → IsBand 𝒱 → volume.real 𝒱 ≤ M →
    (∀ v ∈ 𝒱, IsSpread K₀ M⁻¹ v) → M ^ C * exp u₀ ≤ exp l → l + 1 ≤ l' → 0 < δ → M ^ C * δ ≤ exp l →
    (∀ t ∈ ({l, l'} : Set ℝ), volume (shell K₀ t M⁻¹ \ Z) ≤ .ofReal (M⁻¹ ^ 40)) →
    MostPlaces 𝒱 M⁻¹ fun 𝒲 => ∃ v ∈ 𝒲, (∀ v' ∈ 𝒲, cell v' = cell v) ∧ ∃ k, ∀ u : RealFiltration G.Sub,
      ∃ x' ∈ shell K₀ l' M⁻¹ ∩ Z ∩ tube g (localGroup K₀ v) M⁻¹ k, ∃ x ∈ shell K₀ l M⁻¹ ∩ Z ∩ tube g (localGroup K₀ v) M⁻¹ k,
        ⟪u, T.stepEta z x'⟫ ≤ pairing (δ • T.depth 𝒲) u (T.stepEta z x) / size (δ • T.depth 𝒲) + M⁻¹ * ‖u‖ := by
  obtain ⟨M₀, C₀, exists_sections⟩ := exists_nearSections
  obtain ⟨C, hC⟩ : ∃ C, 1845 * C₀ + 1950 ≤ C := ⟨_, le_rfl⟩
  refine ⟨max M₀ 1000, C, ?_⟩
  intro K _ _ Λ G g T 𝒞 z u₀ M l l' δ K₀ 𝒱 Z ι cell large bounded hS marking gap sheets band mass spread high apart δ0 shallow bad
  obtain ⟨η, Z', h⟩ := exists_sections (le_of_max_le_left large) bounded marking
  replace large := le_of_max_le_right large
  have M0 : 0 < M := by linarith
  have M1 : 1 ≤ M := by linarith
  have pow (n : ℕ) (ne : n ≠ 0 := by norm_num) : 1000 ≤ M ^ n := large.trans (le_self_pow₀ M1 ne)
  have mono {a b : ℕ} (le : a ≤ b) : M ^ a ≤ M ^ b := pow_le_pow_right₀ M1 le
  have inv : M⁻¹ ≤ 1 / 1000 := by field_simp; linarith
  have twice : 2 * (M⁻¹ / 2) = M⁻¹ := by ring
  refine (hS.shells (β := M⁻¹ / 2) (γ := (M ^ 30)⁻¹ / 8) (Z := Z ∩ Z') (ω := (M ^ 16)⁻¹) (r := (M ^ 420)⁻¹) (s := (M ^ 1876)⁻¹)
    (τ := (M ^ 29)⁻¹) (ε := M⁻¹) band gap cell h.isBounded
    (fun D lip le support => h.sections (W := M ^ 200) (P := M ^ 369) (σ := (M ^ 1845)⁻¹) (t := (M ^ 1937)⁻¹) le_rfl (mono (by norm_num))
      (by positivity) (by apply le_of_eq; field_simp) (by grw [inv_inv, ← pow_mul, mono (show 1845 * C₀ ≤ C by omega), high])
      (lip.mono (by field_simp; linarith)) (fun x => (le x).trans (by field_simp; linarith [pow 31])) support band.measurable
      ((ENNReal.le_ofReal_iff_toReal_le band.ne_top (by positivity)).2 (mass.trans (le_self_pow₀ M1 (by norm_num)))) (by positivity)
      (by field_simp; exact one_le_pow₀ M1))
    (fun v hv => (spread v hv).all) (fun v hv => (spread v hv).mass (by linarith) (by positivity) (by field_simp; linarith [pow 30]))
    apart (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by field_simp; linarith [pow 184]) (by field_simp; linarith [pow 29]) (by field_simp; exact one_le_pow₀ M1) (by linarith)
    (by field_simp; norm_num) (by field_simp; linarith) (fun t ht => ?_) ?_).mono
    fun 𝒲 _ band ⟨v, hv, same, k, levels⟩ => ⟨v, hv, same, k, fun u => ?_⟩
  · have ample := h.isAmple.volume_le (u := t - 1 / 2) (by
      grw [← show l - log 2 ≤ t - 1 / 2 by obtain rfl | rfl := ht <;> linarith [log_two_gt_d9], exp_sub, exp_log two_pos, ← high,
        ← mono (show 641 ≤ C by omega)]
      field_simp; linarith)
    refine (ENNReal.toReal_le_of_le_ofReal (b := M⁻¹ ^ 40 + M⁻¹ ^ 40) (by positivity) ?_).trans
      (by grw [← sheets]; field_simp; linarith [pow 9])
    rw [twice, diff_inter, ENNReal.ofReal_add (by positivity) (by positivity)]
    exact (measure_union_le ..).trans (add_le_add (bad t ht)
      (le_trans (measure_mono (diff_subset_diff_left (by rintro x ⟨-, _, _⟩; exact ⟨by linarith, by linarith⟩))) ample))
  · have : (⌊2 * (2 * M ^ 12) / (M ^ 200)⁻¹⌋₊ : ℝ) + 1 ≤ 5 * M ^ 212 := by
      grw [Nat.floor_le (by positivity)]; field_simp; linarith [pow 212]
    grw [this, ← sheets]
    field_simp; linarith [pow 2]
  rw [← div_mul_cancel₀ (exp l * _) δ0.ne', ← smul_smul, twice] at levels
  have r0 : 0 < (M ^ 420)⁻¹ := by positivity
  have r1 : 2 * (M ^ 420)⁻¹ ≤ M⁻¹ := by field_simp; exact le_trans (by norm_num) (pow 419)
  have e0 : 0 < M⁻¹ ^ 19 := by positivity
  have e₁ : 2 * M⁻¹ ^ 19 ≤ (M ^ 16)⁻¹ := by field_simp; linarith [pow 3]
  have e₂ : 8 * M⁻¹ ^ 19 ≤ M⁻¹ := by field_simp; linarith [pow 18]
  have e₃ : 8 * M⁻¹ ^ 6 ≤ M⁻¹ := by field_simp; linarith [pow 5]
  rw [show M⁻¹ * ‖u‖ = 4 * (M⁻¹ / 4) * ‖u‖ by ring]
  refine levels.exists_le (smul_depth_pos δ0 band.depth_pos) h.isBounded (by positivity) (by positivity)
    (by field_simp; linarith [pow 28]) (by grw [← shallow, ← mono (show 1950 ≤ C by omega)]; field_simp; linarith)
    (by field_simp; linarith [pow_le_pow_left₀ (by norm_num) large 2]) (by field_simp; linarith)
    ?_ ?_ u
  · rintro x ⟨⟨mem, hZ, hZ'⟩, orbit⟩
    exact ⟨by linarith [abs_le.1 (h.mean_le x hZ')], x, ⟨⟨shell_mono (by linarith) mem, hZ⟩, tube_mono (by linarith) k orbit⟩,
      by linarith [h.dist_le x hZ']⟩
  rintro x ⟨⟨w, ⟨mem, hZ, hZ'⟩, near⟩, a, ha, orbit⟩
  have close : dist (η w) (η x) ≤ M⁻¹ ^ 19 := ((h.interleaved near.le (by linarith)).dist_le (by positivity)).trans (by
    simp only [CompleteMetricLattice.mass, val_top_eq_one, sqrt_one]; field_simp; linarith)
  exact ⟨by linarith [abs_le.1 (h.mean_le w hZ'), mean_sub_le_dist (η w) (η x)], w,
    ⟨⟨mem, hZ⟩, a, ha, (g.dist_triangle _ x _).trans_lt (by linarith)⟩, (dist_triangle_left _ _ (η w)).trans (by linarith [h.dist_le w hZ'])⟩

end FontaineMazurTheory.Local.Principle
