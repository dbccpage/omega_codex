import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.HoweMoore
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.StrongApproximation
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.Orbits.HorosphericalGroup

noncomputable section

namespace SteinbergRankThree.Orbits

open Filter Topology MeasureTheory Set Γ
open scoped MatrixGroups

variable [Datum] {l : Filter AllPlacesGroup₂}

theorem periodic_indicator {O : Set AllPlacesGroup₂} (p : Periodic (· ∈ O)) : Periodic (O.indicator (1 : AllPlacesGroup₂ → ℝ)) := fun γ x => by
  classical simp only [indicator_apply, p γ x, Pi.one_apply]

omit [Datum] in
theorem abs_indicator {X : Type*} (O : Set X) (x) : |O.indicator (1 : X → ℝ) x| ≤ 1 := by by_cases h : x ∈ O <;> simp [h]

theorem mean_ne_zero {O : Set AllPlacesGroup₂} (p : Periodic (· ∈ O)) (o : IsOpen O) (n : O.Nonempty) : ∫ x, O.indicator (1 : AllPlacesGroup₂ → ℝ) x ∂prob ≠ 0 := fun z => by
  rw [integral_indicator_one o.measurableSet, measureReal_eq_zero_iff, measure_eq_zero_iff_ae_notMem] at z
  have e := Γ.lintegral_tsum (measurable_one.indicator o.measurableSet)
  rw [lintegral_eq_zero_of_ae_eq_zero (z.mono fun x h => ENNReal.tsum_eq_zero.2 fun γ => indicator_of_notMem (mt (p γ x).mp h) _),
    lintegral_indicator_one o.measurableSet] at e
  refine IsProbabilityMeasure.ne_zero prob ?_
  rw [prob, (zero_eq_mul.1 e).resolve_right (o.measure_ne_zero _ n), zero_smul]

theorem tendsto_correlation (h : Mixing l) {f : AllPlacesGroup₂ → ℝ} (p : Periodic f) (m : Measurable f) {C} (b : ∀ x, |f x| ≤ C) (z : ∫ x, f x ∂prob = 0) :
    Tendsto (fun a => ∫ x, f (x * a) * f x ∂prob) l (𝓝 0) := by
  obtain ⟨d : MeasurableSet domain, c : IsCompact (closure domain), -⟩ := exists_domain.choose_spec
  have := h f (domain.indicator f) p m ⟨C, b⟩ <| (integrable_indicator_iff d).2 <|
    .of_bound ((measure_mono subset_closure).trans_lt c.measure_lt_top) m.aestronglyMeasurable C (.of_forall b)
  simp only [z, zero_mul, fun a x => (indicator_mul_right (i := x) domain (fun x => f (x * a)) f).symm, integral_indicator d] at this
  simpa only [prob, integral_smul_measure, smul_zero] using this.const_smul (volume domain)⁻¹.toReal

theorem exists_meets (h : Mixing l) {ι : Type} [Fintype ι] (α : Type) {O : ι → Set AllPlacesGroup₂} (p : ∀ j, Periodic (· ∈ O j)) (o : ∀ j, IsOpen (O j))
    (n : ∀ j, (O j).Nonempty) : ∃ k, ∃ S ∈ l, ∀ (T : Finset α) (b : α → AllPlacesGroup₂), T.card = k → (∀ u ∈ T, ∀ v ∈ T, u ≠ v → (b u)⁻¹ * b v ∈ S) →
      ∃ x, ∀ j, ∃ u ∈ T, x * b u ∈ O j := by
  classical
  let f (j x) : ℝ := 1 - (O j).indicator 1 x / ∫ x, (O j).indicator 1 x ∂prob
  have per (j) : Periodic (f j) := fun γ x => by simp only [f, periodic_indicator (p j) γ x]
  have m (j) : Measurable (f j) := ((measurable_one.indicator (o j).measurableSet).div_const _).const_sub _
  have bd (j) : ∃ C, ∀ x, ‖f j x‖ ≤ C := ⟨_, fun x => norm_sub_le_of_le le_rfl (norm_mul_le_of_le (α := ℝ) (abs_indicator _ x) le_rfl)⟩
  choose C bd using bd
  have z (j) : ∫ x, f j x ∂prob = 0 := by
    rw [integral_sub (integrable_const _) (.div_const (.indicator (integrable_const 1) (o j).measurableSet) _), integral_div,
      div_self (mean_ne_zero (p j) (o j) (n j))]
    simp
  let c (a) := ∑ j, ∫ x, f j (x * a) * f j x ∂prob
  have t : Tendsto c l (𝓝 0) := by simpa using tendsto_finsetSum .univ fun j _ => tendsto_correlation h (per j) (m j) (bd j) (z j)
  obtain ⟨k, big⟩ := exists_nat_gt (2 * |c 1|)
  refine ⟨k, _, t.eventually_le_const one_half_pos, fun T b card far => ?_⟩
  by_contra! no
  have int (u v j) : Integrable (fun x => f j (x * b v) * f j (x * b u)) prob :=
    .of_bound (((m j).comp (measurable_mul_const _)).mul ((m j).comp (measurable_mul_const _))).aestronglyMeasurable _
      (.of_forall fun _ => norm_mul_le_of_le (bd ..) (bd ..))
  have int' (u v) := integrable_finsetSum .univ fun j _ => int u v j
  have int'' (u) := integrable_finsetSum T fun v _ => int' u v
  have low := integral_mono (integrable_const (k * k : ℝ)) (integrable_finsetSum T fun u _ => int'' u) fun x => by
    obtain ⟨j, out⟩ := no x
    have e : ∑ u ∈ T, f j (x * b u) = k := by simp +contextual [f, out, card]
    simp only [Finset.sum_comm (t := Finset.univ), ← Finset.sum_mul, ← Finset.mul_sum, ← e]
    exact Finset.single_le_sum (fun j _ => mul_self_nonneg (∑ u ∈ T, f j (x * b u))) (Finset.mem_univ j)
  rw [integral_finsetSum _ fun u _ => int'' u] at low
  replace low := low.trans <| T.sum_le_card_nsmul _ (k / 2 + |c 1|) fun u hu => by
    rw [integral_finsetSum _ fun v _ => int' u v]
    refine (Finset.sum_le_sum (g := fun v => 1 / 2 + if u = v then |c 1| else 0) fun v hv => ?_).trans (by simp [Finset.sum_add_distrib, hu, card, div_eq_mul_inv])
    rw [integral_finsetSum _ fun j _ => int u v j]
    refine le_of_eq_of_le (b := c ((b u)⁻¹ * b v)) (Finset.sum_congr rfl fun j _ => ?_) ?_
    · simpa only [mul_assoc, mul_inv_cancel_left] using Periodic.integral_mul_right (f := fun x => f j (x * ((b u)⁻¹ * b v)) * f j x)
        (fun γ x => by simp only [mul_assoc, per j γ _]) (b u)
    · split_ifs with e
      · rw [e, inv_mul_cancel]; linarith [le_abs_self (c 1)]
      · rw [add_zero]; exact far u hu v hv e
  rw [card, nsmul_eq_mul, integral_const, probReal_univ, one_smul] at low
  nlinarith [abs_nonneg (c 1)]

variable (K : OpenSubgroup SL(3, ℚ_[ℓ])) {W : Set G}

def Λ : Subgroup G := (K.toSubgroup.comap toSL).map toG

theorem exists_compact : ∃ C : Set G, IsCompact C ∧ ∀ g, ∃ γ ∈ Λ K, γ * g ∈ C :=
  (exists_compact_G K.mem_nhds_one).imp fun _ h => ⟨h.1, fun g => let ⟨γ, a, b⟩ := h.2 g 1; ⟨_, ⟨γ, by simpa using b, rfl⟩, a⟩⟩

def tube (W : Set G) : Set AllPlacesGroup₂ := ⋃ γ, (Γ.diag γ * ·) ⁻¹' W ×ˢ K

theorem periodic_tube : Periodic (· ∈ tube K W) := fun δ x => by
  simp only [tube, mem_iUnion, mem_preimage, ← mul_assoc, ← map_mul]
  exact propext ((mul_right_surjective δ).exists (p := fun γ => Γ.diag γ * x ∈ W ×ˢ K)).symm

theorem isOpen_tube (o : IsOpen W) : IsOpen (tube K W) := isOpen_iUnion fun _ => (o.prod K.isOpen).preimage (continuous_const_mul _)

theorem nonempty_tube : W.Nonempty → (tube K W).Nonempty := fun ⟨g, h⟩ => ⟨(g, 1), mem_iUnion.2 ⟨1, by simpa⟩⟩

variable {K} in
theorem of_mem_tube {x} (h : x ∈ tube K W) (k : x.2 ∈ K) : ∃ γ ∈ Λ K, γ * x.1 ∈ W :=
  let ⟨γ, a, b⟩ := mem_iUnion.1 h; ⟨_, ⟨γ, (mul_mem_cancel_right k).1 b, rfl⟩, a⟩

variable (s : Split ℝ)

theorem mul_sl (g m) : g * s.sl m = s.sl (s.slAt g * m * (s.slAt g)⁻¹) * g := mul_inv_eq_iff_eq_mul.1 (s.conj_sl g m)

theorem eventually_push (o : IsOpen W) (n : W.Nonempty) {V : Set G} (h : V ∈ 𝓝 1) :
    ∀ᶠ t in atTop, ∀ z, ∃ g ∈ V, ∃ γ ∈ Λ K, γ * (z * (g * s.sl (push t))) ∈ W := by
  obtain ⟨U, nhd, sub, c⟩ := local_compact_nhds h
  have mix : Mixing ((atTop.map fun t => s.sl (push t)).map (·, 1)) := fun f ψ p m b i =>
    (s.mixing f ψ p m b i).mono_left (tendsto_comap_iff.2 (tendsto_map'_iff.2 (tendsto_push.congr fun _ => (s.slAt_sl _).symm)))
  have := mix.uniform (periodic_indicator (periodic_tube K)) (measurable_one.indicator (isOpen_tube K o).measurableSet) ⟨_, abs_indicator _⟩
    (eventually_of_mem K.mem_nhds_one fun k (m : k ∈ K) x => by classical simp [indicator_apply, tube, ← mul_assoc, mul_mem_cancel_right m])
    (ψ := U.indicator 1) ((integrable_indicator_iff c.measurableSet).2 (integrableOn_const c.measure_ne_top))
  have ne := mul_ne_zero (mean_ne_zero (periodic_tube K) (isOpen_tube K o) (nonempty_tube K n))
    ((integral_indicator_one c.measurableSet).trans_ne (ENNReal.toReal_ne_zero.2 ⟨(Measure.measure_pos_of_mem_nhds volume nhd).ne', c.measure_ne_top⟩))
  filter_upwards [eventually_map.1 (Metric.tendstoUniformly_iff.1 this _ (dist_pos.2 ne))] with t lt z
  obtain ⟨g, e⟩ := exists_ne_zero_of_integral_ne_zero fun e => (lt (z, 1)).ne (congrArg _ e)
  exact ⟨g, sub (mem_of_indicator_ne_zero (right_ne_zero_of_mul e)), of_mem_tube (mem_of_indicator_ne_zero (left_ne_zero_of_mul e)) (by simp)⟩

theorem exists_horo (o : IsOpen W) (n : W.Nonempty) (z) : ∃ x, ∃ γ ∈ Λ K, γ * z * s.sl (horo x) ∈ W := by
  obtain ⟨u, m⟩ := n
  obtain ⟨X, t⟩ := exists_stable
  have c := (s.continuous_slAt.tendsto' 1 1 (map_one _))
  let q (p : G × ℝ) := s.sl ((push p.2)⁻¹ * horo (X (s.slAt p.1))) * (p.1 * s.sl (push p.2))
  replace t : Tendsto q (𝓝 1 ×ˢ atTop) (𝓝 1) := by
    convert ((s.continuous_sl.tendsto _).comp ((t.comp (c.prodMap tendsto_id)).mul (c.comp tendsto_fst).inv)).mul tendsto_fst using 2 with p
    · simp [q, mul_sl s p.1, mul_assoc]
    · simp
  obtain ⟨U, hU, B, hB, h⟩ := mem_prod_iff.1 ((tendsto_fst (f := 𝓝 u)).mul (t.comp tendsto_snd).inv (o.mem_nhds (by simpa)))
  obtain ⟨V, hV, T, hT, sub⟩ := mem_prod_iff.1 hB
  obtain ⟨t, k, ht⟩ := ((eventually_push K s isOpen_interior ⟨u, mem_interior_iff_mem_nhds.2 hU⟩ hV).and hT).exists
  obtain ⟨g, hg, γ, hγ, k⟩ := k (z * (s.sl (push t))⁻¹)
  refine ⟨t.exp ^ 3 • -X (s.slAt g), γ, hγ, ?_⟩
  rw [← push_horo, horo_neg]
  simpa [q, mul_assoc] using h (mk_mem_prod (interior_subset k) (sub (mk_mem_prod hg ht)))

theorem exists_spread {ι : Type} [Fintype ι] {O : ι → Set G} (o : ∀ j, IsOpen (O j)) (n : ∀ j, (O j).Nonempty) :
    ∃ k, ∀ (T : Finset (ℝ × ℝ)) (v : ℝ × ℝ → G), T.card = k → (∀ x ∈ T, s.slAt (v x) = horo x) →
      ∃ a z, ∀ j, ∃ x ∈ T, ∃ γ ∈ Λ K, γ * (z * (v x * a)) ∈ O j := by
  obtain ⟨k, S, m, h⟩ := exists_meets s.mixing (ℝ × ℝ) (fun _ => periodic_tube K) (isOpen_tube K <| o ·) (nonempty_tube K <| n ·)
  refine ⟨k, fun T v card e => ?_⟩
  let b (t x) : AllPlacesGroup₂ := (v x * s.sl (push t), 1)
  have far : ∀ᶠ t in atTop, ∀ x ∈ T, ∀ y ∈ T, x ≠ y → (b t x)⁻¹ * b t y ∈ S := by
    simp only [eventually_all_finset, eventually_imp_distrib_left]
    refine fun x p y q ne => (tendsto_comap_iff (f := fun t => (b t x)⁻¹ * b t y)).2 ((tendsto_push_horo (mt neg_add_eq_zero.1 ne)).congr fun t => ?_) m
    simp [b, e x p, e y q, horo_add, horo_neg, mul_assoc]
  obtain ⟨t, far⟩ := far.exists
  obtain ⟨z, h⟩ := h T _ card far
  obtain ⟨δ, -, m⟩ := (exists_compact_G K.mem_nhds_one).choose_spec.2 1 z.2
  exact ⟨s.sl (push t), toG δ * z.1, fun j => (h j).imp fun x h =>
    ⟨h.1, of_mem_tube (x := Γ.diag δ * z * b t x) (mul_assoc (G := AllPlacesGroup₂) .. ▸ (periodic_tube K δ _).mpr h.2) (mul_mem (s := K) m (one_mem K))⟩⟩

end SteinbergRankThree.Orbits
