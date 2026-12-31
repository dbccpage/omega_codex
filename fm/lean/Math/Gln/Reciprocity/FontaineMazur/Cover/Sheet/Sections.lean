import Gln.Reciprocity.FontaineMazur.Cover.Sheet.Defs
import Gln.Reciprocity.FontaineMazur.Cover.Sheet.JetSpan
import Gln.Reciprocity.FontaineMazur.Cover.Defect.Basic

noncomputable section

open MeasureTheory Real Set Filter Topology MetricLattice

namespace FontaineMazurTheory.Cover.Sheet

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {P : PrimeDepths Λ} {law : FrobeniusLaw K}
  {V : Places P law} {E W T : Bundle Λ}

theorem exists_family_sections (X : Scales ℕ) [X.IsFar] (P : PrimeDepths Λ) (t : Tensor E W T) [IsSpace W] {ι : Type}
    (s : Finset ι) {η : ℝ} (pos : 0 < η) : ∃ ε > 0, ∀ {d S Q c} (Y : ι → (X.farBundle W).Sub) (fibre : ι → ℝ → W.Sub),
    IsWeakCurve P.line d S → Weil.IsTest Q → 0 ≤ Q → BaseCurve.IsDivisor c → 0 < Weil.deg c →
    Weil.deg c ≤ ε * (d - Weil.deg Q) → (∀ i ∈ s, NearlyRational X P ε (Y i) (fibre i)) →
    (∀ i ∈ s, (Y i).DegGE (-(ε * (d - Weil.deg Q)))) → ∃ Γ : ι → T.Sub,
      (∀ i ∈ s, Γ i ≤ t.left (S (base Q)) ∧ (Γ i).FinDeg ∧ ∀ᶠ u in atTop,
        X.HasDefect P.line d S t (translate u c) (Γ i ⊔ t.left (S (base (translate u c))))
          ((Y i).red (X.farDepth P.line (base (translate u c)))) (η * Weil.deg c)) ∧
      (Q = 0 → ∀ p : ℕ, p.Prime → (∀ u, ∀ δ > (0 : ℝ), SpansMod (δ • P p) s (fibre · u) (ε * (δ * log p))) →
        ∀ δ > (0 : ℝ), ∀ᶠ u in atTop, SpansMod ((δ * exp u) • P p) s (fun i => Γ i ⊔ t.left (S (base (translate u c))))
          (η * Weil.deg c * (δ * exp u * log p) / d)) := by
  obtain ⟨κ, hκ, half, small⟩ : ∃ κ > (0 : ℝ), κ ≤ 1 / 2 ∧ (30 * s.card + 24) * κ ≤ η := by
    obtain ⟨κ, hκ, lt⟩ := exists_pos_mul_lt pos (30 * s.card + 24)
    exact ⟨min κ (1 / 2), by positivity, min_le_right .., le_trans (by gcongr; exact min_le_left ..) lt.le⟩
  refine ⟨κ ^ 2, by positivity, fun {d S Q c} Y fibre hS test Q0 hc big thin hY slope => ?_⟩
  have hd := hS.pos
  have hS' := hS.tensorLeft t
  have hQ := isTestDivisor_base (K := OneSheet) test Q0
  have he : 0 < d - Weil.deg Q := pos_of_mul_pos_right (big.trans_le thin) (sq_nonneg κ)
  have eq : d - deg (base Q : Pt OneSheet → ℝ) = d - Weil.deg Q := by rw [deg_base]
  have sq : 2 * κ ^ 2 ≤ κ := by nlinarith
  choose! Γ sub tight rank dim using fun i hi => (hY i hi).exists_sections hS t hQ he eq hκ (by linarith) (slope i hi)
  obtain ⟨F, hF, degF, near⟩ := exists_test_sections_near hS' hc.base (η := κ * Weil.deg c / d) (by positivity)
  rw [deg_base, mul_div_cancel₀ _ hd.ne', abs_le] at degF
  have near : ∀ u, relVal (t.left (S (base (translate u c)))) (t.left (S (left (.central u) F))) +
      relVal (t.left (S (left (.central u) F))) (t.left (S (base (translate u c)))) ≤ κ * Weil.deg c / d := fun u => by
    simpa only [left_base, Pt.central_u, dist_eq_relVal_add_relVal] using near (.central u)
  have F0 : 0 < deg F := by nlinarith [degF.2]
  have F2 : deg F ≤ 2 * Weil.deg c := by nlinarith [degF.1]
  have jets := fun i hi => eventually_le_relVal_far hS' hQ.isDivisor hF.isBump F0 (sub i hi) he eq hκ (by nlinarith) (dim i hi)
  refine ⟨Γ, fun i hi => ⟨sub i hi, (tight i hi).finDeg, ?_⟩, fun _ p hp span δ hδ => ?_⟩
  · filter_upwards [jets i hi] with u jets
    have has : HasJets P.line d S (translate u c) := ⟨hS, (hc.translate u).nonneg, (hc.translate u).integrable, by
      rw [Weil.deg_translate]; nlinarith [(BaseCurve.IsDivisor.of_isTest test Q0).deg_nonneg]⟩
    refine (has.hasDefect_of_farRank X t (Γ i) (Y i)).mono ?_
    have h₁ := (le_div_iff₀' hd).1 ((le_add_of_nonneg_right (relVal_nonneg _ _)).trans (near u))
    have h₂ := relVal_triangle (Γ i) (t.left (S (base (translate u c)))) (t.left (S (left (.central u) F)))
    have h₃ := CompleteMetricLattice.val_nonneg (Y i)
    rw [Weil.deg_translate]
    linear_combination (2 * Weil.deg c) * rank i hi + jets + h₁ + d * h₂ + val (Y i) * degF.2 + (7 * κ) * F2 +
      (κ * Weil.deg c) * val_le_one_of_isSpace (Y i) + Weil.deg c * small + (30 * κ * Weil.deg c) * s.card.cast_nonneg (α := ℝ)
  have log_pos : 0 < log p := log_pos (mod_cast hp.one_lt)
  obtain ⟨i₀, mem⟩ : s.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    have := span 0 1 one_pos _ le_rfl (by simp)
    rw [one_smul, relVal_of_ge (Bundle.Lat.neg_vadd_le (P.nonneg p) _), Bundle.Lat.val_vadd, size_neg, P.size_eq hp,
      IsSpace.dim_eq] at this
    nlinarith
  filter_upwards [(eventually_all_finset s).2 jets, eventually_spans_jets t (p := p) (b := 8 * κ) hS hF.isBump hδ.le
    (by positivity) hY tight (fun i hi => by linarith [rank i hi])
    (fun u v => by rw [size_smul, P.size_eq hp]; exact span v _ (by positivity))
    (δ * log p * (κ * Weil.deg c / d)) (by positivity)] with u jets key Z _ hZ
  have h₁ := key (_ ⊔ Z) (fun i hi => ((Bundle.Sub.red_mono le_sup_left _).trans (hZ i hi)).trans le_sup_right) le_sup_left
  have h₂ := (relVal_mono le_rfl ((Bundle.Sub.red_mono le_sup_right _).trans (hZ i₀ mem))).trans
    (lengthMod_le (far_prime_nonneg P p hδ.le u) (t.left (S (left (.central u) F))) _)
  have h₃ := (le_add_of_nonneg_left (relVal_nonneg _ _)).trans (near u)
  have h₄ : ∑ i ∈ s, ((val (Y i) + 8 * κ) * (deg F / d) - relVal (Γ i) (t.left (S (left (.central u) F)))) ≤
      s.card • (30 * κ * Weil.deg c / d) := s.sum_le_card_nsmul _ _ fun i hi => by
    linear_combination (div_le_iff₀' hd).2 (jets i hi) + (15 * κ / d) * F2
  have h₅ : κ ^ 2 * deg F ≤ 22 * κ * Weil.deg c := by nlinarith
  rw [size_smul, P.size_eq hp] at h₁ h₂
  rw [nsmul_eq_mul] at h₄
  refine (relVal_le_relVal_sup_add _ _ _).trans ((add_le_add h₁ h₂).trans ?_)
  linear_combination (δ * exp u * log p) * (h₃ + h₄ + d⁻¹ * h₅ + (Weil.deg c / d) * small)

end FontaineMazurTheory.Cover.Sheet
