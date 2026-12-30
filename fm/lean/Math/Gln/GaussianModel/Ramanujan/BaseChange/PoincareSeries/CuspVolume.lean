import Gln.GaussianModel.Ramanujan.BaseChange.PoincareSeries.FundamentalDomain
import Gln.GaussianModel.Ramanujan.BaseChange.PoincareSeries.UnipotentDomain
import Gln.GaussianModel.Ramanujan.Automorphic.Volume.Main

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RamanujanBound.Change
open NumberField MeasureTheory GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp Automorphic.Tate Matrix Filter Topology
open scoped ENNReal NNReal Pointwise
open Module (finrank)
variable {n : ℕ} {E V : Type} [Field E] [NumberField E] [NormedAddCommGroup V] [NormedSpace ℝ V] {t : Fin n → ℝ}

@[simp] theorem detPos_upper (y : Above n → Adele E) : detPos (upper y) = 0 := by simp [detPos]

@[simp] theorem detPos_torus : detPos (torus E t) = -(finrank ℚ E * ∑ i, t i) := by simp [detPos, det_torus, pos_mk]

namespace Series

variable (n E) in
theorem exists_compact_reduction_slab (T : ℝ) : ∃ C : Set (GA n E), IsCompact C ∧
    ∀ g ∈ boundedDeterminantSet₂ n E T, ∃ γ t, Antitone t ∧ ∑ i, t i = 0 ∧ ∃ c ∈ C, g = global γ * torus E t * c := by
  obtain ⟨C, k, r⟩ := reduction n E
  refine ⟨(fun p => torus E (fun _ => (detPos p.2 - p.1) / finrank ℚ E / n) * p.2) '' Set.Icc (-T) T ×ˢ C,
    (isCompact_Icc.prod k).image ((continuous_torus.comp (by fun_prop)).mul continuous_snd), fun g m => ?_⟩
  obtain ⟨γ, t, a, c, p, e⟩ := r g
  refine ⟨γ, fun i => t i - (∑ j, t j) / n, fun _ _ l => sub_le_sub_right (a l) _, ?_, _, ⟨(detPos g, c), ⟨abs_le.1 m, p⟩, rfl⟩, ?_⟩
  · obtain rfl | z := eq_or_ne n 0
    · simp
    · simp [mul_div_cancel₀, z]
  · rw [← mul_assoc, mul_assoc (global γ), ← torus_add, e]
    congr 3; ext
    simp [Module.finrank_pos.ne']

variable (E) in
theorem many_integers : ∃ r, ∀ s : ℝ, ∃ S : Finset E, (finrank ℚ E * s).exp ≤ S.card ∧ ∀ a ∈ S, (dilate E (-s)).1 * algebraMap E _ a ∈ cube E r := by
  classical
  refine ⟨∑ i, ‖arch (algebraMap E (Adele E) (integralBasis E i))‖, fun s =>
    ⟨(Fintype.piFinset fun _ => .range ⌈s.exp⌉₊).image fun k => ∑ i, (k i : ℚ) • integralBasis E i, ?_, Finset.forall_mem_image.2 fun k m => ?_⟩⟩
  · rw [Finset.card_image_of_injective _ fun k l e => funext fun i =>
      Nat.cast_injective (Fintype.linearIndependent_iffₛ.1 (integralBasis E).linearIndependent _ _ e i)]
    simp only [Fintype.card_piFinset, Finset.card_range, Finset.prod_const, Finset.card_univ, ← Module.finrank_eq_card_basis (integralBasis E)]
    grw [Real.exp_nat_mul, Nat.cast_pow, ← Nat.le_ceil]
  simp only [Nat.cast_smul_eq_nsmul, map_sum, map_nsmul]
  refine ⟨?_, mul_mem (fun v => by simp) (sum_mem fun i _ => nsmul_mem (by rw [integralBasis_apply]; exact algebraMap_mem_integral _) _)⟩
  rw [map_mul, arch_dilate, ← Algebra.smul_def, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_neg, inv_mul_le_iff₀ s.exp_pos,
    map_sum, Finset.mul_sum]
  refine norm_sum_le_of_le _ fun i _ => ?_
  grw [map_nsmul, norm_nsmul_le, Nat.lt_ceil.1 (Finset.mem_range.1 (Fintype.mem_piFinset.1 m i))]

variable (n E) in
theorem many_unipotents : ∃ U : Set (GA n E), IsCompact U ∧ ∀ t, ∃ S : Finset (GL (Fin n) E),
    Real.exp (finrank ℚ E * ∑ p : Above n, (t p.1.1 - t p.1.2)) ≤ S.card ∧ ∀ γ ∈ S, (torus E t)⁻¹ * global γ * torus E t ∈ U := by
  classical
  choose r S l m using many_integers E
  refine ⟨upper '' Set.univ.pi fun _ => cube E r, (isCompact_univ_pi fun _ => isCompact_cube).image continuous_upper, fun t =>
    ⟨(Fintype.piFinset fun p : Above n => S (t p.1.1 - t p.1.2)).image upper, ?_, Finset.forall_mem_image.2 fun y h =>
      ⟨_, fun p _ => ?_, upper_entries (fun i j l => ?_) fun i => ?_⟩⟩⟩
  · rw [Finset.card_image_of_injective _ upper_injective, Fintype.card_piFinset, Finset.mul_sum, Real.exp_sum, Nat.cast_prod]
    gcongr; exact l _
  · rw [entries, conj_torus, global_upper, upper_apply, dite_eq_left p.2, ← neg_sub]; exact m _ _ (Fintype.mem_piFinset.1 h p)
  · rw [conj_torus, global_upper, upper_of_lt _ l, mul_zero]
  · rw [conj_torus, global_upper]; simp

theorem abs_le_roots (a : Antitone t) (z : ∑ i, t i = 0) (i) : |t i| ≤ ∑ p : Above n, (t p.1.1 - t p.1.2) := by
  have p (p : Above n) (_ : p ∈ Finset.univ) : 0 ≤ t p.1.1 - t p.1.2 := sub_nonneg.2 (a p.2.le)
  have l (j k) : t j - t k ≤ ∑ p : Above n, (t p.1.1 - t p.1.2) := by
    obtain l | l := lt_or_ge j k
    exacts [Finset.single_le_sum p (Finset.mem_univ ⟨(j, k), l⟩), (sub_nonpos.2 (a l)).trans (Finset.sum_nonneg p)]
  obtain ⟨j, -, x⟩ := Finset.exists_le_of_sum_le ⟨i, Finset.mem_univ i⟩ (z.trans Finset.sum_const_zero.symm).le
  obtain ⟨k, -, y⟩ := Finset.exists_le_of_sum_le ⟨i, Finset.mem_univ i⟩ (z.trans Finset.sum_const_zero.symm).ge
  exact abs_le.2 ⟨by linarith [l k i], by linarith [l i j]⟩

end Series

open Series

theorem lintegral_boundedDeterminantSet₂_lt_top {f : GA n E → ℝ≥0∞} {s : ℝ} (l : s < finrank ℚ E) (T : ℝ)
    (b : ∀ C, IsCompact C → ∃ B : ℝ≥0, ∀ γ t, Antitone t → ∑ i, t i = 0 → ∀ c ∈ C,
      f (global γ * torus E t * c) ≤ B * ENNReal.ofReal (Real.exp (s * ∑ p : Above n, (t p.1.1 - t p.1.2)))) :
    ∫⁻ g in boundedDeterminantSet₂ n E T, f g ∂vol n E < ⊤ := by
  obtain ⟨C, c, r⟩ := exists_compact_reduction_slab n E T
  obtain ⟨B, b⟩ := b C c
  obtain ⟨U, u, many⟩ := many_unipotents n E
  obtain ⟨ε, p, le⟩ := exists_pos_mul_lt (sub_pos.2 l) n
  let K : Set (GA n E) := torus E '' Set.Icc 0 1 * (U * C)
  have k : IsCompact K := (isCompact_Icc.image continuous_torus).mul (u.mul c)
  let w (m : Fin n → ℤ) := ∏ i, Real.exp ((1 - |(m i : ℝ)|) * ε)
  have sum : Summable w := Volume.summable_prod n (f := fun m => Real.exp ((1 - |(m : ℝ)|) * ε)) <| by
    have := (Real.summable_exp_nat_mul_iff.2 (neg_neg_of_pos p)).mul_left ε.exp
    simpa [summable_int_iff_summable_nat_and_neg, ← Real.exp_add, add_mul, sub_eq_add_neg] using this
  let F (m : Fin n → ℤ) (g) := K.indicator (fun _ => B * ENNReal.ofReal (w m)) (torus E (fun i => -m i) * g)
  have me (m) : Measurable (F m) := (measurable_const.indicator k.measurableSet).comp (measurable_const_mul _)
  have cover (g) (m : g ∈ boundedDeterminantSet₂ n E T) : f g ≤ ∑' (γ) (m), F m (global γ * g) := by
    obtain ⟨γ, t, a, z, c, mc, rfl⟩ := r g m
    obtain ⟨S, card, q⟩ := many t
    grw [ENNReal.tsum_comm, ← ENNReal.le_tsum fun i => ⌊t i⌋, ← (Equiv.mulRight γ⁻¹).tsum_eq, ← ENNReal.sum_le_tsum S,
      Finset.sum_congr rfl fun δ m => Set.indicator_of_mem ?_ _, b γ t a z c mc]
    · have (i : Fin n) : -∑ p : Above n, (t p.1.1 - t p.1.2) ≤ 1 - |(⌊t i⌋ : ℝ)| := by
        have := abs_le.1 (abs_le_roots a z i)
        cases abs_cases (⌊t i⌋ : ℝ) <;> linarith [Int.floor_le (t i), Int.lt_floor_add_one (t i)]
      have o : 0 ≤ ∑ p : Above n, (t p.1.1 - t p.1.2) := Finset.sum_nonneg fun p _ => sub_nonneg.2 (a p.2.le)
      rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity, Finset.sum_const, nsmul_eq_mul]
      gcongr
      simp only [w]
      grw [← card, ← this]
      rw [← Real.exp_sum, ← Real.exp_add, Real.exp_le_exp, Fin.sum_const, nsmul_eq_mul]
      nlinarith
    exact ⟨_, ⟨(fun i => -(⌊t i⌋ : ℝ)) + t, ⟨fun i => by simp [Int.floor_le], fun i => by simp [(Int.lt_floor_add_one _).le]⟩, rfl⟩,
      _, Set.mul_mem_mul (q δ m) mc, by simp [torus_add, mul_assoc]⟩
  grw [setLIntegral_mono' isClosed_boundedDeterminantSet₂.measurableSet cover, setLIntegral_le_lintegral, Change.lintegral_unfold (.tsum me),
    lintegral_tsum fun m => (me m).aemeasurable]
  simp only [F, lintegral_mul_left_eq_self, lintegral_indicator_const k.measurableSet, ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top sum.tsum_ofReal_lt_top) k.measure_lt_top

theorem vol_slab_lt_top (T : ℝ) : vol n E (boundedDeterminantSet₂ n E T) < ⊤ := by
  rw [← setLIntegral_one]
  exact lintegral_boundedDeterminantSet₂_lt_top (s := 0) (Nat.cast_pos.2 Module.finrank_pos) T fun _ _ => ⟨1, by simp⟩

theorem exists_central (x : GA n E) : ∃ z : GA n E, (∀ g, Commute z g) ∧ detPos (z * x) = 0 := by
  obtain rfl | z := eq_or_ne n 0
  · exact ⟨x⁻¹, fun _ => Subsingleton.elim .., by simp [detPos]⟩
  refine ⟨torus E fun _ => detPos x / finrank ℚ E / n, fun g => Units.ext (scalar_commute _ (.all _) g.1), ?_⟩
  simp [mul_div_cancel₀, z, Module.finrank_pos.ne']

instance : (Measure.haar : Measure (GA n E)).IsMulRightInvariant := by
  refine ⟨fun x => ?_⟩
  obtain ⟨z, comm, o⟩ := exists_central x
  have : Measure.haar.map (· * x) = Measure.haar.map (· * (z * x)) := by
    conv_lhs => rw [← map_mul_left_eq_self .haar z, Measure.map_map (measurable_mul_const _) (measurable_const_mul _)]
    simp only [Function.comp_def, ← mul_assoc, fun g => (comm g).eq.symm]
  obtain ⟨c, e⟩ : ∃ c : ℝ≥0, Measure.haar.map (· * (z * x)) = c • .haar := ⟨_, Measure.isMulLeftInvariant_eq_smul ..⟩
  have inv (γ : rationals n E) : (γ • ·) ⁻¹' boundedDeterminantSet₂ n E 1 = boundedDeterminantSet₂ n E 1 := by
    obtain ⟨_, γ, rfl⟩ := γ
    ext; simp [mem_boundedDeterminantSet_iff, Subgroup.smul_def]
  have ne : Measure.haar (boundedDeterminantSet₂ n E 1 ∩ region n E) ≠ 0 := fun h =>
    (Measure.measure_pos_of_mem_nhds .haar (continuous_detPos.abs.tendsto' (z * x) 0 (by rw [o, abs_zero]) (Iic_mem_nhds one_pos))).ne' <|
      isFundamentalDomain_region.measure_zero_of_invariant _ (fun γ => (Set.preimage_smul_inv ..).symm.trans (inv _)) h
  have q := (fundamental_region (z * x)).measure_set_eq isFundamentalDomain_region isClosed_boundedDeterminantSet₂.measurableSet inv
  rw [show boundedDeterminantSet₂ n E 1 ∩ _ ⁻¹' _ = (· * (z * x)) ⁻¹' (boundedDeterminantSet₂ n E 1 ∩ region n E) by ext g; simp [mem_boundedDeterminantSet_iff, detPos_mul g, o, -detPos_mul],
    ← Measure.map_apply (measurable_mul_const _) (isClosed_boundedDeterminantSet₂.measurableSet.inter measurableSet_region), e] at q
  rw [this, e, ENNReal.coe_eq_one.1 ((ENNReal.mul_eq_right ne ((Measure.le_restrict_apply ..).trans_lt (vol_slab_lt_top 1)).ne).1 q), one_smul]

theorem lintegral_vol_mul {f : GA n E → ℝ≥0∞} (left : ∀ γ g, f (global γ * g) = f g) (x) : ∫⁻ g, f (g * x) ∂vol n E = ∫⁻ g, f g ∂vol n E := by
  rw [vol, ← (measurePreserving_mul_right .haar x).setLIntegral_comp_preimage_emb (measurableEmbedding_mulRight x) f]
  exact isFundamentalDomain_region.setLIntegral_eq (fundamental_region x) _ (by rintro ⟨_, γ, rfl⟩ g; simp [Subgroup.smul_def, mul_assoc, left])

theorem integral_vol_mul {φ : GA n E → V} (left : ∀ γ g, φ (global γ * g) = φ g) (x) : ∫ g, φ (g * x) ∂vol n E = ∫ g, φ g ∂vol n E := by
  rw [vol, ← (measurePreserving_mul_right .haar x).setIntegral_preimage_emb (measurableEmbedding_mulRight x) φ]
  exact isFundamentalDomain_region.setIntegral_eq (fundamental_region x) (by rintro ⟨_, γ, rfl⟩ g; simp [Subgroup.smul_def, mul_assoc, left])

end RamanujanBound.Change
