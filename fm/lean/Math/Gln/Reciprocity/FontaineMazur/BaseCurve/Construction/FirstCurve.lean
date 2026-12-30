import Gln.Reciprocity.FontaineMazur.BaseCurve.Construction.Jets
import Gln.Reciprocity.FontaineMazur.Ground.Subquotient.Opposite

open MeasureTheory Real Filter Topology MetricLattice

namespace FontaineMazurTheory.FirstCurve

open Weil BaseCurve

theorem RoughJets.exists_firstCurve {Λ : DepthSpace} {G H : Ground Λ} {P : PrimeDepths Λ} {c : Scales ℕ}
    (X : RoughJets H.toBundle P c) (d : GroundDual G H) :
    ∃ (Λ' : DepthSpace) (G' : Ground Λ') (φ : DepthHom Λ Λ'), G.IsIteratedLimit G' φ ∧
      ∃ S : (ℝ → ℝ) → G'.Sub, IsFirstCurve (P.map φ) (1 / 10) 1 S := by
  obtain ⟨Λ', H', φ, later, ⟨Z⟩⟩ := exists_zoom H c X.one_le_factor X.val_span_pos
    (.of_forall fun n => ⟨X.finDeg_span n, rfl⟩) X.tendsto_deg_span
  obtain ⟨G', later, ⟨d, -, -⟩⟩ := d.exists_isIteratedLimit_groundDual later
  choose! J lim using Jets.exists_lim X Z
  obtain ⟨S, eq, roch⟩ := exists_rochBelow (S := fun D => d.sub (J D)) isDivisor_of_isLowStep isLowStep_sup
    (fun {D} hD => by
      rw [d.val_sub, tendsto_nhds_unique (Z.tendsto_val (lim _ hD)) (X.tendsto_val hD), G'.dim_eq, H'.dim_eq]
      clear * -; grind)
    fun h h' => by
      rw [← d.sub_sup, Z.eq_of_tendsto (lim _ (isLowStep_sup h h')) (Z.sup (lim _ h) (lim _ h')) (X.tendsto_sup h h')]
  replace roch := roch (fun _ => 1 / 2) fun D hD le => MeanLimit.exists_of_near hD (hD.exists_lowStep_near le)
  have cells {p : ℕ} (hp : p.Prime) : OnCells (φ (P p)) p S := by
    refine ⟨hp, φ.nonneg (P.nonneg p), G'.dim_eq, roch, ?_, ?_⟩
    · intro a b w s s' δ L i i' lt short hL h0 hδ deep thin
      have gap : 0 < s - s' := pos_of_mul_pos_left (hδ.trans_le deep) (by positivity)
      have low := (hL.add (s := s) (by linarith) i).isLowStep (thin.trans (foldCap_le hp))
      have low' := (hL.add h0 i').isLowStep (by linarith [foldCap_le hp])
      have nonneg := smul_nonneg hδ.le (P.nonneg p)
      rw [eq low, eq low', ← _root_.map_smul, d.red_le_red (φ.nonneg nonneg), ← lengthMod_eq_zero_iff]
      rw [mul_min_of_nonneg _ _ gap.le, le_min_iff] at deep
      obtain ⟨I, f, f0, rfl, rfl⟩ := hL.exists_sum
      exact tendsto_nhds_unique (Z.tendsto_lengthMod nonneg (lim _ low') (lim _ low))
        (X.tendsto_cell hp lt short (fun j _ => f0 j) h0 hδ deep.2 deep.1 thin)
    · intro b δ pos lt hδ
      have low := isLowStep_block (foldCap_pos hp).le (foldCap_le hp)
      have nonneg := smul_nonneg hδ.le (P.nonneg p)
      rw [eq (low _ _), eq (low _ _), ← _root_.map_smul, d.contact_sub (φ.nonneg nonneg)]
      exact tendsto_nhds_unique (Z.tendsto_contact nonneg (lim _ (low _ _)) (lim _ (low _ _)))
        (by simpa only [zero_add] using X.tendsto_contact hp pos (by simpa) (foldCap_pos hp) le_rfl hδ)
  have below {p : ℕ} {M} (hp : p.Prime) (hM : Regular M) (thin : ∀ u, fold p M u ≤ 1 / 10 / log p)
      (le : ∀ u, M u ≤ 1 / 10) :
      FermatBelow ((1 : ℝ) • P.map φ p) p S M ∧ UnramifiedBelow ((1 : ℝ) • P.map φ p) p S M := by
    rw [one_smul]
    refine (cells hp).below hM (fun u => ?_) fun u => by linarith [le u]
    have pos := log_prime_pos hp
    rw [foldCap, lt_div_iff₀ (by positivity)]
    linarith [(le_div_iff₀ pos).1 (thin u)]
  refine ⟨Λ', G', φ, later, S, by norm_num, one_pos, inferInstance, G'.dim_eq, roch.mono fun _ => by norm_num,
    fun hp hM thin le => (below hp hM thin le).1, fun hp hM thin le => (below hp hM thin le).2, ?_⟩
  intro ν balanced smooth h0 le lt
  have hν := IsDivisor.of_regular smooth.regular h0
  have half (u : ℝ) : ν u ≤ 1 / 2 := by linarith [le u]
  rcases hν.deg_nonneg.eq_or_lt' with zero | pos
  · rw [eq_of_le_of_val_le (le_top : S ν ≤ ⊤) (by simp [roch.val_eq hν half, zero])]
    exact ⟨.top, by simpa [zero] using wt_nonneg h0⟩
  refine degGE_of_near fun ε hε => ?_
  obtain ⟨T, T', hT, ge, close⟩ := Jets.exists_near_balanced X Z (ε := ε / 7) (balanced.divisor smooth h0) half pos lt
    (by positivity)
  obtain ⟨D, low, hD, near⟩ := hν.exists_lowStep_near half (ε / 7) (by positivity)
  refine ⟨d.sub T', d.degGE_sub.2 ⟨ge.1, by linarith [ge.2]⟩, ?_⟩
  have := le_of_tendsto (Z.tendsto_dist (lim D low) hT) (close D low)
  rw [← d.dist_sub, ← eq low] at this
  linarith [dist_triangle_left (S ν) (d.sub T') (S D), roch.dist_le hD hν low.le half]

end FontaineMazurTheory.FirstCurve
