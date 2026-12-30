import Gln.GaussianModel.SteinbergRankThree.Picard.Perturbation
import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Limit.MatchingLine

namespace SteinbergRankThree.Picard
open GaussianFoundations Maass RankTwoForms Lam Hodge Finset Filter Topology MeasureTheory

variable [Datum]

theorem setIntegral_toGt (f : Gt → ℝ) (U : Set G) : ∫ u in G.toGt '' U, f u = (∫ g in U, f (G.toGt g)) / haarRatio := by
  have e := G.isOpenEmbedding_toGt.measurableEmbedding
  rw [eq_div_iff haarRatio_pos.ne', Measure.isMulLeftInvariant_eq_smul (volume : Measure G) (volume.comap G.toGt), Measure.restrict_smul,
    integral_smul_nnreal_measure, ← e.integral_map, e.restrict_comap, e.map_comap, Measure.restrict_restrict e.measurableSet_range,
    Set.inter_eq_right.2 (Set.image_subset_range ..)]
  exact mul_comm ..

theorem null_frontier_toGt {U : Set G} (h : volume (frontier U) = 0) : volume (frontier (G.toGt '' U)) = 0 := by
  have e := G.isOpenEmbedding_toGt
  rw [← Set.image_preimage_eq_of_subset (frontier_subset_closure.trans (closure_minimal (Set.image_subset_range ..) (G.toGt.range.isClosed_of_isOpen e.isOpen_range))),
    e.isOpenMap.preimage_frontier_eq_frontier_preimage e.continuous, e.injective.preimage_image, ← e.measurableEmbedding.comap_apply,
    Measure.isMulLeftInvariant_eq_smul (volume.comap G.toGt) volume, Measure.smul_apply, h, smul_zero]

variable {σ : Scale} {K Ω : Lin} [Tensor K] [ValuedField K] [AdicField σ K] [Tensor Ω] [Complete Ω] [IsRich Ω] {𝒰 : Ultrafilter ℕ} {P : Type}
  [MulAction 𝔾 P] {S : Surface Ω 𝔾 P} {v : S.Var} [v.Pointed] {τ : RescaledFrameLimit K 𝒰 v} {r : ℕ}

theorem pure_edgeLine {ι κ : Type} [Fintype ι] [Fintype κ] (e : κ → Edge ι) (t w) (n : ℕ+) :
    Frac.pure (edgeLine e t w) n = (edgeLine e (2 * t ·) (2 * w · + n), 2 * n) := by
  simp only [Frac.pure, edgeLine, smul_add, smul_sum, add_smul, mul_smul, sum_add_distrib, add_assoc]

theorem exists_narrows {y R} (h : (τ.windows (Fin r ⊕ Fin r)).HasNumbers y R) {Q : _ → ℕ → _ → ℝ}
    (same : ∀ (e : Fin r → _) t w, ∀ᶠ n : ℕ+ in atTop, ∀ s, Q s n (edgeLine e t w) = R s (.pure (edgeLine e t w) n)) :
    ∃ c ≠ 0, Narrows (∑ s, (∏ i, (s i : ℝ)) • Q s) fun i j u => c * (y (.inl i) ⬝ (Surface.Var.Map.act v (G.toGt u)).towerHom.cl (y (.inr j))) := by
  obtain ⟨c, z, N, nhd, h⟩ := h
  have := rate_pos; have := haarRatio_pos
  refine ⟨2 * c / rate ^ 2 / haarRatio, by positivity, {U | letI V := G.toGt '' U; Loose V ∧ IsOpen V ∧ volume (frontier V) = 0 ∧ ∃ g, V ⊆ N g},
    fun u => ?_, fun π U e m t w _ => ?_⟩
  · obtain ⟨V, m, k⟩ := eventually_smallSets.1 ((eventually_loose (G.toGt u)).and (eventually_smallSets_subset.2 (nhd _)))
    exact ⟨_, G.isOpenEmbedding_toGt.continuous.tendsto u m, fun U l o f => have k := k _ (Set.image_subset_iff.2 l)
      ⟨k.1, G.isOpenEmbedding_toGt.isOpenMap _ o, null_frontier_toGt f, _, k.2⟩⟩
  have late {p : ℕ → Prop} (k : ∀ᶠ n : ℕ+ in atTop, p n) : ∀ᶠ n in atTop, p n := have ⟨n, k⟩ := eventually_atTop.1 k
    eventually_atTop.2 ⟨n, fun m l => k ⟨m, n.2.trans_le l⟩ l⟩
  have lim := h (Fin r) (.sumCongr (.refl _) π) (fun j => (e j).U) (t · / rate) (degree (edgeLine e t w) ·) (fun x => .pure (edgeLine e t w) ⌊x⁻¹⌋₊.toPNat') _
    (tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop) (fun j => ⟨by positivity, (m j).2.2.2 ▸ (m j).1.2⟩) <| late <|
      ((tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop).eventually_gt_atTop (τ.cost * ∑ j, (t j : ℝ))).mono fun n l => by
        change _ ∧ _
        simp only [Function.comp, inv_inv, Nat.floor_natCast, PNat.coe_toPNat'] at l ⊢
        have b := Frac.broad_pure (edgeLine e t w) n
        refine ⟨?_, funext fun a => ?_, b⟩
        · rw [pure_edgeLine] at b ⊢
          convert τ.isMatching (.sumCongr (.refl _) π) (fun j => ⟨(m j).2.1, (m j).2.2.1⟩) (fun j => (m j).2.2.2 ▸ (m j).1.1) b
            (by simp [← mul_sum]; linarith) using 1
          ext; simp; field_simp
        rw [τ.windows_width b]; generalize edgeLine e t w = μ
        simp only [sum_canon]; simp; field_simp; ring
  convert (tendsto_map'_iff.1 lim).congr' (f₂ := fun n : ℕ => n ^ (r * 2) * (∑ s, (∏ i, (s i : ℝ)) • Q s) n (edgeLine e t w)) (late ?_) using 2
  · exact prod_congr rfl fun j _ => by rw [(m j).2.2.2, integral_const_mul]; erw [setIntegral_toGt]; simp; ring
  filter_upwards [same e t w] with n k
  generalize edgeLine e t w = μ at k
  simp [k, mul_two, mul_comm]

end SteinbergRankThree.Picard
