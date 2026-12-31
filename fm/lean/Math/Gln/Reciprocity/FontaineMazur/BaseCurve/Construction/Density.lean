import Gln.Reciprocity.FontaineMazur.BaseCurve.Basic
import Gln.Reciprocity.FontaineMazur.WeilPairing.NullDivisors.Completion

open MeasureTheory Real Filter Topology MetricLattice

namespace FontaineMazurTheory.BaseCurve

open Weil

variable {Λ : DepthSpace} {E : Bundle Λ} {S : (ℝ → ℝ) → E.Sub} {D D' D'' M : ℝ → ℝ} {F F' : ℕ → ℝ → ℝ} {ε : ℝ}

structure IsCompactDivisor (D : ℝ → ℝ) : Prop where
  regular : Regular D
  hasCompactSupport : HasCompactSupport D
  nonneg : 0 ≤ D

namespace IsCompactDivisor

theorem isDivisor (h : IsCompactDivisor D) : IsDivisor D := .of_regular h.regular h.nonneg

theorem of_isTest (h : IsTest D) (h0 : 0 ≤ D) : IsCompactDivisor D := ⟨h.regular, h.hasCompactSupport, h0⟩

theorem of_isStep (h : IsStep D) (h0 : 0 ≤ D) : IsCompactDivisor D := ⟨h.regular, h.hasCompactSupport, h0⟩

theorem zero : IsCompactDivisor 0 := of_isTest .zero le_rfl

theorem add (h : IsCompactDivisor D) (h' : IsCompactDivisor D') : IsCompactDivisor (D + D') :=
  ⟨h.1.add h'.1, h.2.add h'.2, add_nonneg h.3 h'.3⟩

theorem sup (h : IsCompactDivisor D) (h' : IsCompactDivisor D') : IsCompactDivisor (D ⊔ D') :=
  ⟨h.1.sup h'.1, h.2.comp₂_left h'.2 (max_self 0), le_sup_of_le_left h.3⟩

end IsCompactDivisor

theorem integral_abs_sub_comm (D D' : ℝ → ℝ) : ∫ u, |D u - D' u| = ∫ u, |D' u - D u| := by
  simp only [abs_sub_comm]

theorem IsDivisor.integrable_abs_sub (h : IsDivisor D) (h' : IsDivisor D') : Integrable fun u => |D u - D' u| :=
  (h.2.sub h'.2).abs

theorem IsDivisor.integral_triangle (h : IsDivisor D) (h' : IsDivisor D') (h'' : IsDivisor D'') :
    ∫ u, |D u - D'' u| ≤ (∫ u, |D u - D' u|) + ∫ u, |D' u - D'' u| := by
  rw [← integral_add (h.integrable_abs_sub h') (h'.integrable_abs_sub h'')]
  exact integral_mono (h.integrable_abs_sub h'') ((h.integrable_abs_sub h').add (h'.integrable_abs_sub h''))
    fun u => abs_sub_le _ _ _

theorem IsDivisor.exists_test_near (h : IsDivisor D) (pos : 0 < ε) :
    ∃ T, IsTest T ∧ 0 ≤ T ∧ ∫ u, |T u - D u| ≤ ε := by
  obtain ⟨g, supp, near, cont, int⟩ := h.2.exists_hasCompactSupport_integral_sub_le (half_pos pos)
  have hg : IsDivisor fun u => |g u| := ⟨fun _ => abs_nonneg _, int.abs⟩
  obtain ⟨T, hT, le, small⟩ := exists_test_ge_deg_le cont.abs supp.abs (half_pos pos)
  have dT := IsDivisor.of_isTest hT (hg.1.trans le)
  refine ⟨T, hT, dT.1, (dT.integral_triangle hg h).trans ?_⟩
  have : ∫ u, |(|g u|) - D u| ≤ ∫ u, ‖D u - g u‖ :=
    integral_mono (hg.integrable_abs_sub h) (h.2.sub int).norm fun u => by
      simpa [abs_of_nonneg (h.apply_nonneg u), abs_sub_comm] using abs_abs_sub_abs_le (g u) (D u)
  rw [← dT.deg_sup_sub_deg_inf hg, sup_of_le_left le, inf_of_le_right le]
  linarith

structure MeanLimit (F : ℕ → ℝ → ℝ) (D : ℝ → ℝ) : Prop where
  term : ∀ n, IsDivisor (F n)
  limit : IsDivisor D
  tendsto : Tendsto (fun n => ∫ u, |F n u - D u|) atTop (𝓝 0)

namespace MeanLimit

theorem const (h : IsDivisor D) : MeanLimit (fun _ => D) D := ⟨fun _ => h, h, by simp⟩

theorem of_le {F'' : ℕ → ℝ → ℝ} (h : MeanLimit F D) (h' : MeanLimit F' D') (term : ∀ n, IsDivisor (F'' n))
    (limit : IsDivisor D'') (le : ∀ n u, |F'' n u - D'' u| ≤ |F n u - D u| + |F' n u - D' u|) :
    MeanLimit F'' D'' := by
  refine ⟨term, limit, squeeze_zero (fun _ => by positivity) (fun n => ?_) (by simpa using h.3.add h'.3)⟩
  have a := (h.1 n).integrable_abs_sub h.2
  have b := (h'.1 n).integrable_abs_sub h'.2
  rw [← integral_add a b]
  exact integral_mono ((term n).integrable_abs_sub limit) (a.add b) (le n)

theorem add (h : MeanLimit F D) (h' : MeanLimit F' D') : MeanLimit (fun n => F n + F' n) (D + D') :=
  h.of_le h' (fun n => (h.1 n).add (h'.1 n)) (h.2.add h'.2) fun n u => by simp only [Pi.add_apply]; grind

theorem sup (h : MeanLimit F D) (h' : MeanLimit F' D') : MeanLimit (fun n => F n ⊔ F' n) (D ⊔ D') :=
  h.of_le h' (fun n => (h.1 n).sup (h'.1 n)) (h.2.sup h'.2) fun n u => by simp only [Pi.sup_apply]; grind

theorem inf (h : MeanLimit F D) (h' : MeanLimit F' D') : MeanLimit (fun n => F n ⊓ F' n) (D ⊓ D') :=
  h.of_le h' (fun n => (h.1 n).inf (h'.1 n)) (h.2.inf h'.2) fun n u => by simp only [Pi.inf_apply]; grind

theorem of_ae (term : ∀ n, IsDivisor (F n)) (limit : IsDivisor D) (hM : Integrable M) (le : ∀ n, F n ≤ M)
    (lim : ∀ᵐ u, Tendsto (F · u) atTop (𝓝 (D u))) : MeanLimit F D := by
  refine ⟨term, limit, ?_⟩
  have := tendsto_integral_of_dominated_convergence (f := fun _ => (0 : ℝ)) (M + D)
    (fun n => ((term n).integrable_abs_sub limit).1) (hM.add limit.2) (fun n => .of_forall fun u => by
      have := (term n).apply_nonneg u; have := limit.apply_nonneg u; have := le n u
      simp only [Real.norm_eq_abs, Pi.add_apply]; grind)
    (lim.mono fun u h => by simpa using (h.sub_const (D u)).abs)
  simpa using this

theorem tendsto_deg (h : MeanLimit F D) : Tendsto (fun n => deg (F n)) atTop (𝓝 (deg D)) :=
  tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (fun _ => dist_nonneg) (fun n => by
    rw [Real.dist_eq, deg, deg, ← integral_sub (h.1 n).2 h.2.2]; exact abs_integral_le_integral_abs) h.3

theorem tendsto_sub (h : MeanLimit F D) (roch : RochBelow S M) (le : ∀ n, F n ≤ M) (le' : D ≤ M) :
    Tendsto (fun n => S (F n)) atTop (𝓝 (S D)) := roch.tendsto (.of_forall fun n => ⟨h.1 n, le n⟩) h.2 le' h.3

theorem tendsto_sub' (h : MeanLimit F D) (roch : ∀ M, RochBelow S M) :
    Tendsto (fun n => S (F n)) atTop (𝓝 (S D)) :=
  tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (fun _ => dist_nonneg)
    (fun n => (roch _).dist_le (h.1 n) h.2 le_sup_left le_sup_right) h.3

theorem exists_of_near {C : (ℝ → ℝ) → Prop} (hD : IsDivisor D)
    (near : ∀ ε > (0 : ℝ), ∃ T, C T ∧ IsDivisor T ∧ ∫ u, |T u - D u| ≤ ε) : ∃ F, (∀ n, C (F n)) ∧ MeanLimit F D := by
  choose F hC hF le using fun n : ℕ => near (1 / (n + 1)) (by positivity)
  exact ⟨F, hC, hF, hD, squeeze_zero (fun _ => by positivity) le tendsto_one_div_add_atTop_nhds_zero_nat⟩

end MeanLimit

theorem IsDivisor.exists_test_limit (h : IsDivisor D) : ∃ F, (∀ n, IsTest (F n)) ∧ MeanLimit F D :=
  MeanLimit.exists_of_near h fun _ pos => (h.exists_test_near pos).imp fun _ h => ⟨h.1, .of_isTest h.1 h.2.1, h.2.2⟩

theorem IsDivisor.dim_gap_le (h : IsDivisor D) (h' : IsDivisor D') (d : ℝ) :
    max (d - deg D) 0 + max (d - deg D') 0 - 2 * max (d - deg (D ⊔ D')) 0 ≤ ∫ u, |D u - D' u| := by
  have := h.deg_inf_add_deg_sup h'
  have := h.deg_mono (h.sup h') le_sup_left
  have := h'.deg_mono (h.sup h') le_sup_right
  rw [← h.deg_sup_sub_deg_inf h']
  grind

theorem exists_rochBelow {C : (ℝ → ℝ) → Prop} (div : ∀ {D}, C D → IsDivisor D)
    (sup : ∀ {D D'}, C D → C D' → C (D ⊔ D')) (val_eq : ∀ {D}, C D → val (S D) = max (E.dim - deg D) 0)
    (map_sup : ∀ {D D'}, C D → C D' → S (D ⊔ D') = S D ⊓ S D') :
    ∃ S' : (ℝ → ℝ) → E.Sub, (∀ {D}, C D → S' D = S D) ∧
      ∀ M, (∀ D, IsDivisor D → D ≤ M → ∃ F, (∀ n, C (F n)) ∧ MeanLimit F D) → RochBelow S' M := by
  have near {D T T'} (hD : IsDivisor D) (h : C T) (h' : C T') :
      dist (S T) (S T') ≤ (∫ u, |T u - D u|) + ∫ u, |T' u - D u| := by
    rw [dist_eq_val_add_sub, ← map_sup h h', val_eq h, val_eq h', val_eq (sup h h'), integral_abs_sub_comm T']
    exact ((div h).dim_gap_le (div h') _).trans ((div h).integral_triangle hD (div h'))
  have : ∀ D, ∃ X, ∀ F, (∀ n, C (F n)) → MeanLimit F D → Tendsto (fun n => S (F n)) atTop (𝓝 X) := fun D => by
    by_cases h : ∃ F, (∀ n, C (F n)) ∧ MeanLimit F D
    · obtain ⟨F, hC, hF⟩ := h
      obtain ⟨X, hX⟩ := cauchySeq_tendsto_of_complete (u := fun n => S (F n)) <| by
        rw [cauchySeq_iff_tendsto_dist_atTop_0, ← prod_atTop_atTop_eq]
        exact squeeze_zero (fun _ => dist_nonneg) (fun n => near hF.2 (hC n.1) (hC n.2))
          (by simpa using (hF.3.comp tendsto_fst).add (hF.3.comp tendsto_snd))
      exact ⟨X, fun F' hC' hF' => hX.congr_dist <| squeeze_zero (fun _ => dist_nonneg)
        (fun n => near hF.2 (hC n) (hC' n)) (by simpa using hF.3.add hF'.3)⟩
    · exact ⟨⊥, fun F hC hF => (h ⟨F, hC, hF⟩).elim⟩
  choose S' lim using this
  refine ⟨S', fun h => tendsto_nhds_unique (lim _ _ (fun _ => h) (.const (div h))) tendsto_const_nhds,
    fun M dense => ⟨fun hD le => ?_, fun hD hD' le le' => ?_⟩⟩
  · obtain ⟨F, hC, hF⟩ := dense _ hD le
    exact tendsto_nhds_unique ((continuous_val.tendsto _).comp (lim _ F hC hF))
      (((hF.tendsto_deg.const_sub _).max tendsto_const_nhds).congr fun n => (val_eq (hC n)).symm)
  · obtain ⟨F, hC, hF⟩ := dense _ hD le
    obtain ⟨F', hC', hF'⟩ := dense _ hD' le'
    exact tendsto_nhds_unique (lim _ _ (fun n => sup (hC n) (hC' n)) (hF.sup hF'))
      (((lim _ F hC hF).inf_nhds (lim _ F' hC' hF')).congr fun n => (map_sup (hC n) (hC' n)).symm)

end FontaineMazurTheory.BaseCurve
