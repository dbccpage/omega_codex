import Gln.Reciprocity.FontaineMazur.Local.MaximumPrinciple.ModerateFrequencies
import Gln.Reciprocity.FontaineMazur.Local.WeilGroups.Archimedean

noncomputable section

open MeasureTheory Set Real Filter Topology
open scoped RealInnerProductSpace

namespace FontaineMazurTheory.Local.Principle

variable {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace} {G : Ground Λ} {K₀ : Subgroup K} {c c' : ℝ}

theorem IsSpread.mono {T : Sites K Λ} {v : T.Place} (h : IsSpread K₀ c v) (le : c' ≤ c) : IsSpread K₀ c' v :=
  ⟨h.all, fun ht γ0 γ1 => le_trans (by gcongr) (h.mass ht γ0 γ1)⟩

theorem isSpread_of_isRealPlace {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] {T : Tower K Ω G} {v : T.Place}
    (h : T.IsRealPlace v) (le : T.gal.ker ≤ K₀) : IsSpread K₀ (2 * T.archMass v) v where
  all t := (h.exists_u_eq t).imp fun _ ⟨mem, eq, one⟩ => ⟨⟨mem, le one⟩, eq⟩
  mass {t γ} ht γ0 γ1 := by
    have pos : Icc (t - γ) (t + γ) ⊆ Ioi 0 := fun s hs => mem_Ioi.2 (by linarith [hs.1])
    refine le_trans ?_ (measure_mono (s := rectangle (Icc (t - γ) (t + γ)) T.gal.ker) fun φ hφ => ⟨le hφ.2, hφ.1⟩)
    rw [h.kernel_eq measurableSet_Icc pos]
    refine le_trans ?_ (setLIntegral_mono' measurableSet_Icc fun s hs => ENNReal.ofReal_le_ofReal
      (le_div_self h.pos.le (by simpa using pos hs) (sub_le_self _ (exp_pos _).le)))
    rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul h.pos.le]
    exact ENNReal.ofReal_le_ofReal (by linarith)

theorem moderate_orbits : ∃ (M₀ : ℝ) (C : ℕ), ∀ {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace} {G : Ground Λ} {g : Gauge K}
    {T : Sites K Λ} {𝒞 : T.Curves G g} {z : SimpleFunc (Pt K) (RealFiltration G.Sub)} {u₀ M l l' δ ε : ℝ} {K₀ : Subgroup K}
    {𝒱 : Set T.Place} {Z : Set (Pt K)} {y y' : RealFiltration G.Sub}, M₀ ≤ M → 𝒞.BoundedBy M → HasMeasures T g 𝒞.curve →
    IsStepMarking g u₀ M z → HasGap g K₀ → M⁻¹ ≤ volume.real (K₀ : Set K) → IsBand 𝒱 → volume.real 𝒱 ≤ M →
    (∀ v ∈ 𝒱, IsSpread K₀ M⁻¹ v) → M ^ C * exp u₀ ≤ exp l → l + 1 ≤ l' → 0 < δ → M ^ C * δ ≤ exp l →
    (∀ t ∈ ({l, l'} : Set ℝ), volume (shell K₀ t M⁻¹ \ Z) ≤ .ofReal (M⁻¹ ^ 40)) → 0 ≤ ε →
    (∀ v ∈ 𝒱, ∀ k ∈ K₀, ∃ e : Embedding G.toBundle G.toBundle, ∀ x ∈ Z ∩ tube g (localGroup K₀ v) M⁻¹ k,
      (x ∈ shell K₀ l M⁻¹ → dist (T.stepEta z x) (e.filt y) ≤ ε) ∧ (x ∈ shell K₀ l' M⁻¹ → dist (T.stepEta z x) (e.filt y') ≤ ε)) →
    ∀ u, δ * (⟪u, y'⟫ - (2 * ε + M⁻¹) * ‖u‖) * volume.real 𝒱 - δ * ((‖y‖ + ‖y'‖) * ‖u‖) * M⁻¹ ≤ pairing (δ • T.depth 𝒱) u y := by
  obtain ⟨M₀, C, main⟩ := moderate
  refine ⟨M₀, C, ?_⟩
  intro K _ _ Λ G g T 𝒞 z u₀ M l l' δ ε K₀ 𝒱 Z y y' large bounded hS marking gap sheets band mass spread high apart δ0 shallow bad ε0 orbits u
  have M2 := bounded.two_le
  have u0 : 0 ≤ ‖u‖ := dist_nonneg
  have y0 : 0 ≤ ‖y‖ + ‖y'‖ := add_nonneg dist_nonneg dist_nonneg
  refine MostPlaces.le (F := fun 𝒲 => pairing (δ • T.depth 𝒲) u y)
    ((main (.const _ ()) large bounded hS marking gap sheets band mass spread high apart δ0 shallow bad).mono ?_) band
    (fun m fin mU => pairing_split m fin mU δ0.le u y) (by positivity) fun 𝒲 sub m => ?_
  · rintro 𝒲 sub band ⟨v, hv, -, k, principle⟩
    obtain ⟨e, near⟩ := orbits v (sub hv) k (by
      obtain ⟨x, ⟨⟨mem, -⟩, h, hh, lt⟩, -⟩ := principle 0
      exact (K₀.mul_mem_cancel_left hh.2).1 ((gap.mem (lt.trans (inv_lt_one_of_one_lt₀ (by linarith)))).2 mem.1))
    obtain ⟨x', hx', x, hx, le⟩ := principle (e.filt u)
    have depth := smul_depth_pos δ0 band.depth_pos
    have h₁ := pairing_div_le depth ((near x ⟨hx.1.2, hx.2⟩).1 hx.1.1) (e.filt u)
    have h₂ := EuclideanCone.inner_sub_inner_le (e.filt u) (e.filt y') (T.stepEta z x')
    simp only [e.norm_filt, e.inner_filt, e.pairing_filt depth.le] at h₁ h₂ le
    grw [dist_comm, (near x' ⟨hx'.1.2, hx'.2⟩).2 hx'.1.1] at h₂
    rw [mul_right_comm, ← band.size_depth, ← size_smul, ← le_div_iff₀' (size_pos depth)]
    linarith
  · grw [← neg_le_pairing m (measure_ne_top_of_subset sub band.ne_top) δ0.le, EuclideanCone.inner_le_norm_mul_norm,
      ← show 0 ≤ 2 * ε + M⁻¹ by positivity]
    linarith

end FontaineMazurTheory.Local.Principle
