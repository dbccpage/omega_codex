import Gln.Reciprocity.FontaineMazur.BaseCurve.Limit
import Gln.Reciprocity.FontaineMazur.BaseCurve.Construction.Density
import Gln.Reciprocity.FontaineMazur.BaseCurve.Construction.Translation
import Gln.Reciprocity.FontaineMazur.BaseCurve.Construction.CompactSupportReduction
import Gln.Reciprocity.FontaineMazur.BaseCurve.Construction.SmallSubspaces

open Real Filter Topology MetricLattice

namespace FontaineMazurTheory.BaseCurve

open Weil

variable {Λ : DepthSpace} {E : Bundle Λ}

structure ApproachesCurve (P : PrimeDepths Λ) (t : ℕ → ℝ) (S : ℕ → (ℝ → ℝ) → E.Sub) : Prop where
  pos : ∀ n, 0 < t n
  val_eq : ∀ {D}, IsCompactDivisor D → ∀ᶠ n in atTop, val (S n D) = max (1 - deg D) 0 * t n
  map_sup : ∀ {D D'}, IsCompactDivisor D → IsCompactDivisor D' → ∀ᶠ n in atTop, S n (D ⊔ D') = S n D ⊓ S n D'
  fermat : ∀ {p : ℕ} {L D D'} {j : ℤ} {δ : ℝ}, p.Prime → IsCompactDivisor L → IsCompactDivisor D →
    IsCompactDivisor D' → deg (L + D') < 1 → j ≠ 0 → 0 < δ → Dominates (j * log p) δ D D' →
    ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, lengthMod (δ • P p) (S n (L + D)) (S n (L + D')) ≤ ε * t n
  unramified : ∀ {p : ℕ} {L D D'} {δ : ℝ}, p.Prime → IsCompactDivisor L → IsCompactDivisor D →
    IsCompactDivisor D' → deg (L + D + D') < 1 → 0 < δ → Apart p D D' →
    ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, contact (δ • P p) (S n (L + D)) (S n (L + D')) ≤ ε * t n
  rough : ∃ K, ∀ D, IsTest D → 0 ≤ D → deg D < 1 →
    ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, (S n D).DegGE (-(((1 - deg D) * wt D + K * Q D + ε) * t n))

theorem ApproachesCurve.exists_baseCurve {G : Ground Λ} {P : PrimeDepths Λ} {t : ℕ → ℝ}
    {S : ℕ → (ℝ → ℝ) → G.Sub} (h : ApproachesCurve P t S) :
    ∃ (Λ' : DepthSpace) (G' : Ground Λ') (φ : DepthHom Λ Λ'), G.IsIteratedLimit G' φ ∧ G'.HasBaseCurve (P.map φ) := by
  obtain ⟨K, rough⟩ := h.rough
  have ev {q : ℕ → Prop} (h : ∀ᶠ n in atTop, q n) := h.filter_mono Scales.ultrapower_le
  have whole (ε : ℝ) (pos : 0 < ε) : ∀ᶠ n in atTop, (S n 0).DegGE (-(ε * t n)) := by
    simpa using rough 0 .zero le_rfl (by simp) ε pos
  obtain ⟨Λ', G', φ, later, ⟨Z⟩⟩ := exists_zoom G .ultrapower (fun _ => le_rfl) (R := (S · 0)) h.pos
    (ev (((whole 1 one_pos).and (h.val_eq .zero)).mono fun n k => ⟨k.1.1, by simpa using k.2⟩)) <| by
      refine Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε pos => ev ((whole ε pos).mono fun n k => ?_)
      simpa [abs_of_nonpos (Bundle.IsNeutral.deg_nonpos k.1), abs_of_pos (h.pos n), div_le_iff₀ (h.pos n), neg_le]
        using k.2
  have le {D} (hD : IsCompactDivisor D) : ∀ᶠ n in atTop, S n D ≤ S n 0 :=
    (h.map_sup .zero hD).mono fun n eq => by rw [← inf_eq_right, ← eq, sup_of_le_right hD.nonneg]
  have height {D} (hD : IsTest D) (h0 : 0 ≤ D) (lt : deg D < 1) {ε : ℝ} (pos : 0 < ε) :
      ∃ X, Z.Lim (S · D) X ∧ X.DegGE (-((1 - deg D) * wt D + K * Q D) - ε) :=
    Z.exists_of_degGE (ev (le (.of_isTest hD h0))) <| ev <| (rough D hD h0 lt ε pos).mono fun n k => by
      convert k using 1; rw [Scales.ultrapower_factor]; ring
  have exist (D : ℝ → ℝ) (hD : IsCompactDivisor D) : ∃ X, Z.Lim (S · D) X := by
    refine Z.exists_of_approx (ev (le hD)) fun ε pos => ?_
    obtain ⟨T, test, h0, near⟩ := hD.isDivisor.exists_test_near pos
    have hT := IsCompactDivisor.of_isTest test h0
    obtain ⟨X, hX⟩ : ∃ X, Z.Lim (S · T) X := by
      rcases lt_or_ge (deg T) 1 with lt | large
      · exact (height test h0 lt one_pos).imp fun _ => And.left
      · refine (Z.exists_of_degGE (a := 0) (ev (le hT)) <| ev <| (h.val_eq hT).mono fun n eq => ?_).imp
          fun _ => And.left
        rw [CompleteMetricLattice.eq_bot_of_val_nonpos (a := S n T) (by simp [eq, large])]
        exact ⟨.bot, by simp⟩
    refine ⟨_, X, hX, ev ?_⟩
    filter_upwards [h.map_sup hT hD, h.val_eq hT, h.val_eq hD, h.val_eq (hT.sup hD)] with n e e₁ e₂ e₃
    rw [dist_comm, dist_eq_val_add_sub, ← e, e₁, e₂, e₃, div_le_iff₀ (h.pos n)]
    nlinarith [(hT.isDivisor.dim_gap_le hD.isDivisor 1).trans near, h.pos n]
  choose! T lim using exist
  obtain ⟨S', eq, roch⟩ := exists_rochBelow (S := T) IsCompactDivisor.isDivisor .sup
    (fun hD => tendsto_nhds_unique (Z.tendsto_val (lim _ hD)) <| tendsto_const_nhds.congr' <| ev <|
      (h.val_eq hD).mono fun n e => by simp [e, (h.pos n).ne'])
    fun hD hD' => Z.eq (lim _ (hD.sup hD')) (Z.inf (lim _ hD) (lim _ hD')) (ev (h.map_sup hD hD'))
  replace roch (M : ℝ → ℝ) := roch M fun D hD _ =>
    hD.exists_test_limit.imp fun F hF => ⟨fun n => .of_isTest (hF.1 n) (hF.2.1 n).1, hF.2⟩
  replace lim {D} (hD : IsCompactDivisor D) : Z.Lim (S · D) (S' D) := eq hD ▸ lim D hD
  have nonpos {f : ℕ → ℝ} {a : ℝ} (small : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, f n ≤ ε * t n)
      (lim : Tendsto (fun n => f n / t n) Scales.ultrapower.filter (𝓝 a)) : a ≤ 0 :=
    le_of_forall_gt_imp_ge_of_dense fun ε pos =>
      le_of_tendsto lim (ev ((small ε pos).mono fun n => (div_le_iff₀ (h.pos n)).2))
  refine ⟨Λ', G', φ, later, S', inferInstance, fun hD => (roch _).val_eq hD le_rfl,
    fun hD hD' => (roch _).map_sup hD hD' le_sup_left le_sup_right, ?_, ?_, K, fun D hD h0 lt => ?_⟩
  · intro p L D D' j δ hp hL hD hD' hj hδ
    refine fermat_of_compact roch hp hδ.le (fun hL hD hD' _ lt dom => ?_) hL hD hD'
    refine lengthMod_nonpos_iff.1 (nonpos (h.fermat hp hL hD hD' (lt.trans_eq G'.dim_eq) hj hδ dom) ?_)
    simpa using Z.tendsto_lengthMod (smul_nonneg hδ.le (P.nonneg p)) (lim (hL.add hD)) (lim (hL.add hD'))
  · intro p L D D' δ hp hL hD hD' hδ
    have nonneg := smul_nonneg hδ.le ((P.map φ).nonneg p)
    refine unramified_of_compact roch (by simp) hp nonneg (fun hL hD hD' lt apart => ?_) hL hD hD'
    refine (nonpos (h.unramified hp hL hD hD' (lt.trans_eq G'.dim_eq) hδ apart) ?_).antisymm
      (contact_nonneg nonneg _ _)
    simpa using Z.tendsto_contact (smul_nonneg hδ.le (P.nonneg p)) (lim (hL.add hD)) (lim (hL.add hD'))
  · rw [G'.dim_eq] at lt ⊢
    refine degGE_of_near fun ε pos => ?_
    obtain ⟨X, hX, ge⟩ := height hD h0 lt pos
    exact ⟨X, ge, by simp [Z.eq (lim (.of_isTest hD h0)) hX (.of_forall fun _ => rfl), pos.le]⟩

end FontaineMazurTheory.BaseCurve
