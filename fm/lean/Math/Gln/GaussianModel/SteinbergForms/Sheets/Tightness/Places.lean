import Gln.GaussianModel.SteinbergForms.Sheets.Valuations.GroundFields

namespace SteinbergForms.Sheets.Tight
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology SteinbergRankThree MeasureTheory Set
open scoped ENNReal

theorem exists_recurrent {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (𝒯 : Ultrafilter ℕ) [Unbounded (𝒯 : Filter ℕ)] {B : ℕ → ℕ → Set Ω} {δ : ℝ≥0∞}
    (p : δ ≠ 0) (h : ∀ j, ∀ᶠ t in 𝒯, μ (B j t) ≤ δ) :
    ∃ bad : ℕ → Set Ω, (∀ᶠ t in 𝒯, μ (bad t) ≤ δ + δ) ∧ ∀ r, ∃ s, ∀ᶠ t in 𝒯, ∀ v ∉ bad t, ∃ j ∈ Icc r s, v ∉ B j t := by
  let A (r s t : ℕ) := ⋂ j ∈ Icc r s, toMeasurable μ (B j t)
  have anti {r s s' t} (l : s ≤ s') : A r s' t ⊆ A r s t := biInter_subset_biInter_left (Icc_subset_Icc_right l)
  have (r s : ℕ) : ∃ m, Tendsto (fun t => μ (A r s t)) 𝒯 (𝓝 m) := ⟨_, (𝒯.map _).le_nhds_lim⟩
  choose m lim using this
  have fin (r s) : m r s ≠ ∞ := ne_top_of_le_ne_top (measure_ne_top μ univ) (le_of_tendsto' (lim r s) fun _ => measure_mono (subset_univ _))
  obtain ⟨η, pos, sum⟩ := ENNReal.exists_pos_sum_of_countable' p ℕ
  choose s near using fun r => iInf_lt_iff.1 (ENNReal.lt_add_right (ne_top_of_le_ne_top (fin r 0) (iInf_le (m r) 0)) (pos r).ne')
  obtain ⟨R, big, small⟩ := exists_slow (l := (𝒯 : Filter ℕ)) (p := fun R t => μ (⋃ r ∈ Finset.range R, A r (s r) t) ≤ δ + δ) fun R => by
    obtain ⟨J, l⟩ := ((Finset.range R).eventually_all.2 fun r _ => (eventually_ge_atTop r).and (eventually_ge_atTop (s r))).exists
    filter_upwards [h J, (Finset.range R).eventually_all.2 fun r _ => (lim r (s r)).eventually_lt ((lim r J).add_const (η r))
      ((near r).trans_le (by grw [iInf_le _ J]))] with t a b
    refine (measure_mono (t := toMeasurable μ (B J t) ∪ ⋃ r ∈ Finset.range R, A r (s r) t \ A r J t) (iUnion₂_subset fun r k v e =>
      (em (v ∈ A r J t)).imp (mem_iInter₂.1 · J ⟨(l r k).1, le_rfl⟩) fun n => mem_iUnion₂.2 ⟨r, k, e, n⟩)).trans ((measure_union_le ..).trans (add_le_add (by simpa) ?_))
    refine (measure_biUnion_finset_le ..).trans ((Finset.sum_le_sum fun r k => ?_).trans ((ENNReal.sum_le_tsum _).trans sum.le))
    exact (measure_sdiff_le_iff_le_add (MeasurableSet.biInter (to_countable _) fun _ _ => measurableSet_toMeasurable ..).nullMeasurableSet (anti (l r k).2)
      (measure_ne_top _ _)).2 (b r k).le
  refine ⟨_, small.mono fun t h => h _ le_rfl, fun r => ⟨s r, (big.eventually_gt_atTop r).mono fun t l v n => ?_⟩⟩
  contrapose! n
  exact mem_iUnion₂.2 ⟨r, by simpa, mem_iInter₂.2 fun j k => subset_toMeasurable _ _ (n j k)⟩

variable [SteinbergRankThree.Datum] {O : Origin} {S : O.Stretch} {𝒱 : Ultrafilter ℕ} {M : Type}

def Low (𝔊 : GroundField S 𝒱) (𝒥 : Ultrafilter ℕ) (t : M → ℕ → RankTest S.L) : Prop := ∀ m, ∀ ε > 0, ∃ C > 0, ∀ᶠ j in 𝒥,
  rk ((t m j).2.2.2.map (t m j).2.2.1) ≤ test (C * (ℓ : ℝ)⁻¹ ^ j) (t m j).2.2.1 (𝔊.point (t m j).2.2.2) + ε

theorem Low.map {𝔊 𝔊' : GroundField S 𝒱} {𝒥} {t : M → ℕ → _} (h : Low 𝔊 𝒥 t) (f : 𝔊.Hom 𝔊') : Low 𝔊' 𝒥 t := fun m ε p =>
  (h m ε p).imp fun C h => ⟨h.1, h.2.mono fun j l => by
    rwa [GroundField.point_apply, ← f.map_hat, f.isScalingEmbedding₂.test_eq _ _ (mul_pos h.1 (pow_pos (inv_pos.2 (one_pos.trans Bop.one_lt)) j)), mul_one]⟩

theorem exists_low [Sheaves O.L] [Places O.L] [Countable M] {t : M → ℕ → RankTest S.L} (h : ∀ m, ∃ H, ∀ j, Bdl (t m j).2.2.2 ∧ ht (t m j).2.2.2 ≤ H * (ℓ : ℝ)⁻¹ ^ j)
    {δ : ℝ≥0∞} (p : δ ≠ 0) : ∃ bad : ℕ → Set O.L.Place, (∀ᶠ t in S.𝒯, placesOf (ellDiv O.W) (bad t) ≤ δ) ∧
      ∀ {𝒱} {𝔊 : GroundField S 𝒱} {𝒰}, 𝔊.IsLimit 𝒰 → (∀ᶠ x in 𝒰.1, x.2 ∉ bad x.1) → ∃ 𝒥 : Ultrafilter ℕ, (𝒥 : Filter ℕ) ≤ atTop ∧ Low 𝔊 𝒥 t := by
  have : Unbounded (S.𝒯 : Filter ℕ) := ⟨_, S.tendsto⟩
  have := (placeLaw_ellDiv O.W).isProbability
  have q (j : ℕ) : 0 < (ℓ : ℝ)⁻¹ ^ j := pow_pos (inv_pos.2 (one_pos.trans Bop.one_lt)) j
  choose H h using h
  obtain ⟨η, pos, sum⟩ := ENNReal.exists_pos_sum_of_countable (ENNReal.half_pos p).ne' M
  choose B rare bound using fun m j => exists_liouville S (t m j).2.2.1 (h m j).1 (c := (η m : ℝ)⁻¹) (inv_pos.2 (pos m))
    ((h m j).2.trans_lt (mul_lt_mul_of_pos_right (lt_add_one _) (q j)))
  obtain ⟨s, all⟩ := (atTop : Filter (Finset M)).exists_seq_tendsto
  obtain ⟨bad, small, often⟩ := exists_recurrent (placesOf (ellDiv O.W)) S.𝒯 (B := fun j t => ⋃ m ∈ s j, B m j t) (ENNReal.half_pos p).ne' fun j =>
    ((s j).eventually_all.2 fun m _ => rare m j).mono fun t l =>
      (measure_biUnion_finset_le ..).trans ((Finset.sum_le_sum fun m k => by simpa using l m k).trans ((ENNReal.sum_le_tsum _).trans sum.le))
  refine ⟨bad, by simpa using small, fun {𝒱 𝔊 𝒰} lim off => ?_⟩
  have : ∃ᶠ j in atTop, ∀ᶠ x in 𝒰.1, x.2 ∉ ⋃ m ∈ s j, B m j x.1 := frequently_atTop.2 fun r =>
    let ⟨u, k⟩ := often r
    ((Ultrafilter.eventually_exists_mem_iff (finite_Icc r u)).1 (off.mp ((lim.tendsto_fst.eventually k).mono fun x k => k x.2))).imp fun _ h => ⟨h.1.1, h.2⟩
  obtain ⟨𝒥, le⟩ := exists_ultrafilter_iff.2 (frequently_iff_neBot.1 this)
  rw [le_inf_iff, le_principal_iff] at le
  refine ⟨𝒥, le.1, fun m ε e => ?_⟩
  obtain ⟨C, c, l⟩ := ((eventually_gt_atTop 0).and
    (((tendsto_id.atTop_mul_const (Real.log_pos Bop.one_lt)).const_div_atTop ((η m : ℝ)⁻¹ * (H m + 1))).eventually_le_const e)).exists
  refine ⟨C, c, ?_⟩
  filter_upwards [le.2, le.1 (all.eventually_ge_atTop {m})] with j off mem
  refine (bound m j lim (off.mono fun _ n k => n (mem_iUnion₂.2 ⟨m, mem (by simp), k⟩)) _ (mul_pos c (q j))).trans (add_le_add_right (l.trans_eq' ?_) _)
  rw [← mul_assoc, mul_right_comm C, mul_div_mul_right _ _ (q j).ne']; rfl

end SteinbergForms.Sheets.Tight
