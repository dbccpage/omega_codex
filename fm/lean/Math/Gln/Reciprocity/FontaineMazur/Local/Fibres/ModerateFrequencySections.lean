import Gln.Reciprocity.FontaineMazur.Local.Fibres.RegularFamilySections
import Gln.Reciprocity.FontaineMazur.Local.Fibres.SharpCells.Smoothing

noncomputable section

open MeasureTheory Set Real Filter Topology MetricLattice RealFiltration

namespace FontaineMazurTheory.Local

open Cover Principle

structure NearSections {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace} {G : Ground Λ} {g : Gauge K} {T : Sites K Λ}
    (𝒞 : T.Curves G g) (z : SimpleFunc (Pt K) (RealFiltration G.Sub)) (u₀ M : ℝ) (C : ℕ)
    (η : Pt K → RealFiltration G.Sub) (Z : Set (Pt K)) : Prop where
  isAmple : IsAmple Z (M ^ 640 * exp u₀) (M⁻¹ ^ 40)
  isBounded : ∀ X, (η X).IsBounded (2 * M ^ 12)
  dist_le : ∀ X ∈ Z, dist (η X) (T.stepEta z X) ≤ M⁻¹ ^ 6
  mean_le : ∀ X ∈ Z, |(η X).mean| ≤ M⁻¹ ^ 19
  interleaved : ∀ {X X' r}, g.dist X X' ≤ r → r ≤ 1 → (η X').IsInterleaved (η X) (10 * (M ^ 200) ^ 2 * r)
  sections : ∀ {W P σ l t : ℝ} {D : Pt K → ℝ} {𝒱 : Set T.Place}, M ^ 200 ≤ W → W ≤ P → 0 < σ → P ^ 5 * σ ≤ 1 →
    σ⁻¹ ^ C * exp u₀ ≤ exp l → IsLip g σ D → (∀ x, D x ≤ σ) → (∀ x, D x ≠ 0 → |x.u - l| ≤ 2) →
    MeasurableSet 𝒱 → volume 𝒱 ≤ .ofReal P → 0 ≤ t → t ≤ P * σ →
    HasSections g 𝒞.curve η W⁻¹ (W ^ 7)⁻¹ {x | l - 2 ≤ x.u} D ((exp l * t) • T.depth 𝒱) (exp l * (3 * σ ^ 2 / P))

theorem exists_nearSections : ∃ (M₀ : ℝ) (C : ℕ), ∀ {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace} {G : Ground Λ}
    {g : Gauge K} {T : Sites K Λ} {𝒞 : T.Curves G g} {z : SimpleFunc (Pt K) (RealFiltration G.Sub)} {u₀ M : ℝ},
    M₀ ≤ M → 𝒞.BoundedBy M → IsStepMarking g u₀ M z → ∃ η Z, NearSections 𝒞 z u₀ M C η Z := by
  obtain ⟨M₀, smooth⟩ := exists_isSmoothing
  obtain ⟨c, hc, C, main⟩ := Long.exists_hasSections_strip 2
  refine ⟨max M₀ (max c 64), 3 * C, fun {K _ _ Λ G g T 𝒞 z u₀ M} large bounded step => ?_⟩
  simp only [max_le_iff] at large
  obtain ⟨large, cM, hM⟩ := large
  obtain ⟨z', Z, h, -⟩ := smooth 𝒞 large bounded.doubling step 0
  have size := h.hasSize
  have pow : M ≤ M ^ 200 := le_self_pow₀ (by linarith) (by simp)
  have mean : |z'.mean| ≤ M ^ 12 := by
    refine le_of_tendsto' ((z'.tendsto_mean_eta 𝒞).comp (f := Pt.central) (tendsto_comap_iff.2 tendsto_id)).abs fun u => ?_
    exact abs_le.2 ⟨(Fibres.mean_const_of G.dim_eq _).ge.trans (mean_mono (h.isBounded _).1),
      (mean_mono (h.isBounded _).2).trans_eq (Fibres.mean_const_of G.dim_eq _)⟩
  refine ⟨fun X => (z'.eta T X).translate (-z'.mean), Z, h.isAmple,
    fun X => (Fibres.isBounded_translate (h.isBounded X) _).mono (by rw [abs_neg]; linarith), h.dist_le,
    fun X hX => by rw [Fibres.mean_translate_of G.dim_eq]; exact h.mean_le X hX, ?_, ?_⟩
  all_goals generalize M ^ 200 = L at size pow
  · intro X X' r near le
    have r0 := (g.dist_nonneg ..).trans near
    have L0 := size.nonneg
    have : 5 * (L + L) * z'.span * r ≤ 10 * L ^ 2 * r := by grw [size.span_le]; linarith
    constructor <;> refine le_def.2 fun a => ?_ <;> simp only [step_translate]
    · exact (le_def.1 (size.eta_le T (g.dist_comm X X' ▸ near) le) _).trans ((z'.eta T X').antitone_step (by linarith))
    · exact (le_def.1 (size.eta_le T near le) _).trans ((z'.eta T X).antitone_step (by linarith))
  intro W P σ l t D 𝒱 LW WP hσ small far hD sup supp meas vol ht depth
  have hW : 64 ≤ W := by linarith
  have hP : 1 ≤ P := by linarith
  have cP : c ≤ P := by linarith
  have small k (hk : k ≤ 5) : P ^ k * σ ≤ 1 := le_trans (by gcongr) small
  have σ₁ : σ ≤ 1 := by simpa using small 0
  have PP : P * P ≤ σ⁻¹ ^ 3 := le_trans (by field_simp; linarith [small 2 (by simp)]) (le_self_pow₀ ((one_le_inv₀ hσ).2 σ₁) (by simp))
  have PM : P ≤ σ⁻¹ ^ 3 := (le_mul_of_one_le_left (by positivity) hP).trans PP
  have LM : L ≤ σ⁻¹ ^ 3 := by linarith
  have key := main (e := 3 * σ ^ 2 / P) (ω := W⁻¹) (r := (W ^ 7)⁻¹) (ρ := (W ^ 4)⁻¹) (B := {x | l - 2 ≤ x.u})
    (Long.boundedBy_mono bounded (pow.trans LM))
    ⟨Long.hasOrder_mono size.toHasOrder LM LM, size.span_le.trans LM, (inv_anti₀ (by linarith) LM).trans size.le_room,
      fun i => (size.htLE i).mono (by gcongr)⟩ (by rwa [← pow_mul, h.high_eq]) (inv_anti₀ (by positivity) (WP.trans PM))
    (Long.hasOrder_mono size.toHasOrder LW LW) (Long.boundedBy_mono bounded (pow.trans LW)).conductor (by linarith)
    (by positivity) (by gcongr <;> linarith) (by grw [← hW]; norm_num)
    (by grw [size.span_le, LW]; field_simp; nlinarith only [hW]) (fun _ => id) hD hσ sup supp WP (by grw [cP, PP])
    (by grw [← PM, σ₁]; linarith) (by grw [cP, WP]; field_simp; linarith [small 3 (by simp)]) meas (by grw [vol, PM]) ht
    (by grw [cP, WP, depth, Measure.real, ENNReal.toReal_le_of_le_ofReal (by positivity) vol]; field_simp; linarith [small 4 (by simp)])
    (by grw [div_inv_eq_mul, cP, WP]; field_simp; linarith [small 5 le_rfl, small 1 (by simp)])
  simpa only [one_smul] using Long.hasSections_affine (y := z'.eta T) (k := 1) one_pos (by rw [NNReal.coe_one, div_one]; exact key) (-z'.mean)

end FontaineMazurTheory.Local
