import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.LatticeMean
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.Approximation.KneserFactor
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.Orbits.Horospherical

noncomputable section

namespace SteinbergForms.Orbits

open Filter Topology MeasureTheory Set IsLattice
open scoped MatrixGroups

set_option linter.unusedSectionVars false

variable {Λ X K : Type} [Group Λ] [Countable Λ] [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [T2Space X] [LocallyCompactSpace X]
  [SecondCountableTopology X] [MeasureSpace X] [BorelSpace X] [(volume : Measure X).IsHaarMeasure] [(volume : Measure X).IsMulRightInvariant]
  {d : Λ →* X} [lattice : IsLattice d] {l : Filter X}

theorem periodic_indicator {O : Set X} (p : Periodic d (· ∈ O)) : Periodic d (O.indicator (1 : X → ℝ)) := fun γ x => by
  classical simp only [indicator_apply, p γ x, Pi.one_apply]

theorem abs_indicator {X : Type*} (O : Set X) (x) : |O.indicator (1 : X → ℝ) x| ≤ 1 := by by_cases h : x ∈ O <;> simp [h]

theorem mean_ne_zero {O : Set X} (p : Periodic d (· ∈ O)) (o : IsOpen O) (n : O.Nonempty) : ∫ x, O.indicator (1 : X → ℝ) x ∂prob d ≠ 0 := fun z => by
  rw [integral_indicator_one o.measurableSet, measureReal_eq_zero_iff, measure_eq_zero_iff_ae_notMem] at z
  have e := IsLattice.lintegral_tsum d (measurable_one.indicator o.measurableSet)
  rw [lintegral_eq_zero_of_ae_eq_zero (z.mono fun x h => ENNReal.tsum_eq_zero.2 fun γ => indicator_of_notMem (mt (p γ x).mp h) _),
    lintegral_indicator_one o.measurableSet] at e
  refine IsProbabilityMeasure.ne_zero (prob d) ?_
  rw [prob, (zero_eq_mul.1 e).resolve_right (o.measure_ne_zero _ n), zero_smul]

theorem tendsto_correlation (h : Mixing d l) {f : X → ℝ} (p : Periodic d f) (m : Measurable f) {C} (b : ∀ x, |f x| ≤ C) (z : ∫ x, f x ∂prob d = 0) :
    Tendsto (fun a => ∫ x, f (x * a) * f x ∂prob d) l (𝓝 0) := by
  obtain ⟨e : MeasurableSet (domain d), c : IsCompact (closure (domain d)), -⟩ := (exists_domain d).choose_spec
  have := h f ((domain d).indicator f) p m ⟨C, b⟩ <| (integrable_indicator_iff e).2 <|
    .of_bound ((measure_mono subset_closure).trans_lt c.measure_lt_top) m.aestronglyMeasurable C (.of_forall b)
  simp only [z, zero_mul, fun a x => (indicator_mul_right (i := x) (domain d) (fun x => f (x * a)) f).symm, integral_indicator e] at this
  simpa only [prob, integral_smul_measure, smul_zero] using this.const_smul (volume (domain d))⁻¹.toReal

theorem exists_meets (h : Mixing d l) {ι : Type} [Fintype ι] (α : Type) {O : ι → Set X} (p : ∀ j, Periodic d (· ∈ O j)) (o : ∀ j, IsOpen (O j))
    (n : ∀ j, (O j).Nonempty) : ∃ k, ∃ S ∈ l, ∀ (T : Finset α) (b : α → X), T.card = k → (∀ u ∈ T, ∀ v ∈ T, u ≠ v → (b u)⁻¹ * b v ∈ S) →
      ∃ x, ∀ j, ∃ u ∈ T, x * b u ∈ O j := by
  classical
  let f (j x) : ℝ := 1 - (O j).indicator 1 x / ∫ x, (O j).indicator 1 x ∂prob d
  have per (j) : Periodic d (f j) := fun γ x => by simp only [f, periodic_indicator (p j) γ x]
  have m (j) : Measurable (f j) := ((measurable_one.indicator (o j).measurableSet).div_const _).const_sub _
  have bd (j) : ∃ C, ∀ x, ‖f j x‖ ≤ C := ⟨_, fun x => norm_sub_le_of_le le_rfl (norm_mul_le_of_le (α := ℝ) (abs_indicator _ x) le_rfl)⟩
  choose C bd using bd
  have z (j) : ∫ x, f j x ∂prob d = 0 := by
    rw [integral_sub (integrable_const _) (.div_const (.indicator (integrable_const 1) (o j).measurableSet) _), integral_div,
      div_self (mean_ne_zero (p j) (o j) (n j))]
    simp
  let c (a) := ∑ j, ∫ x, f j (x * a) * f j x ∂prob d
  have t : Tendsto c l (𝓝 0) := by simpa using tendsto_finsetSum .univ fun j _ => tendsto_correlation h (per j) (m j) (bd j) (z j)
  obtain ⟨k, big⟩ := exists_nat_gt (2 * |c 1|)
  refine ⟨k, _, t.eventually_le_const one_half_pos, fun T b card far => ?_⟩
  by_contra! no
  have int (u v j) : Integrable (fun x => f j (x * b v) * f j (x * b u)) (prob d) :=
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
    · simpa only [mul_assoc, mul_inv_cancel_left] using Periodic.integral_mul_right (d := d) (f := fun x => f j (x * ((b u)⁻¹ * b v)) * f j x)
        (fun γ x => by simp only [mul_assoc, per j γ _]) (b u)
    · split_ifs with e
      · rw [e, inv_mul_cancel]; linarith [le_abs_self (c 1)]
      · rw [add_zero]; exact far u hu v hv e
  rw [card, nsmul_eq_mul, integral_const, probReal_univ, one_smul] at low
  nlinarith [abs_nonneg (c 1)]

variable {W : Set X}

variable (d) in
theorem exists_compact : ∃ C : Set X, IsCompact C ∧ ∀ g, ∃ γ ∈ d.range, γ * g ∈ C := by simpa using lattice.cocompact

variable (d) in
def tube (W : Set X) : Set X := ⋃ γ, (d γ * ·) ⁻¹' W

theorem periodic_tube : Periodic d (· ∈ tube d W) := fun δ x => by
  simp only [tube, mem_iUnion, mem_preimage, ← mul_assoc, ← map_mul]
  exact propext ((mul_right_surjective δ).exists (p := fun γ => d γ * x ∈ W)).symm

theorem isOpen_tube (o : IsOpen W) : IsOpen (tube d W) := isOpen_iUnion fun _ => o.preimage (continuous_const_mul _)
theorem nonempty_tube : W.Nonempty → (tube d W).Nonempty := fun ⟨g, h⟩ => ⟨g, mem_iUnion.2 ⟨1, by simpa⟩⟩
theorem of_mem_tube {x} (h : x ∈ tube d W) : ∃ γ ∈ d.range, γ * x ∈ W := by simpa [tube] using h

theorem eventually_meets (mix : Mixing d l) (o : IsOpen W) (n : W.Nonempty) {V : Set X} (h : V ∈ 𝓝 1) :
    ∀ᶠ a in l, ∀ z, ∃ g ∈ V, ∃ γ ∈ d.range, γ * (z * (g * a)) ∈ W := by
  obtain ⟨C, c, red⟩ := exists_compact d
  suffices ∀ᶠ a in l, ∀ z ∈ C, ∃ g ∈ V, ∃ γ ∈ d.range, γ * (z * (g * a)) ∈ W from this.mono fun a k z =>
    let ⟨δ, p, q⟩ := red z; let ⟨g, v, γ, r, w⟩ := k _ q; ⟨g, v, _, mul_mem r p, by simpa only [mul_assoc] using w⟩
  refine c.induction_on (by simp) (fun _ _ s k => k.mono fun _ k z p => k z (s p)) (fun _ _ a b => (a.and b).mono fun _ k z p => p.elim (k.1 z) (k.2 z)) fun z _ => ?_
  obtain ⟨U, ⟨nhd, c⟩, sub⟩ := (compact_basis_nhds z).prod_self.mem_iff.1 (nhds_prod_eq.ge ((continuous_fst.inv.mul continuous_snd).tendsto' (z, z) 1 (by simp) h))
  have := mix _ (U.indicator 1) (periodic_indicator periodic_tube) (measurable_one.indicator (isOpen_tube o).measurableSet) ⟨_, abs_indicator _⟩
    ((integrable_indicator_iff c.measurableSet).2 (integrableOn_const c.measure_ne_top))
  refine ⟨U, nhdsWithin_le_nhds nhd, (this.eventually_ne (mul_ne_zero (mean_ne_zero periodic_tube (isOpen_tube o) (nonempty_tube n))
    ((integral_indicator_one c.measurableSet).trans_ne (ENNReal.toReal_ne_zero.2 ⟨(Measure.measure_pos_of_mem_nhds volume nhd).ne', c.measure_ne_top⟩)))).mono fun a k y u => ?_⟩
  obtain ⟨g, e⟩ := exists_ne_zero_of_integral_ne_zero k
  exact ⟨y⁻¹ * g, sub (mk_mem_prod u (mem_of_indicator_ne_zero (right_ne_zero_of_mul e))), of_mem_tube (by
    simpa [mul_assoc] using mem_of_indicator_ne_zero (left_ne_zero_of_mul e))⟩

variable [Base] [NontriviallyNormedField K] (s : DirectFactor X SL(n, K))

theorem mul_sl (g m) : g * s.incl m = s.incl (s.proj g * m * (s.proj g)⁻¹) * g := mul_inv_eq_iff_eq_mul.1 (s.conj g m)

variable (mix : Mixing d ((cocompact _).comap s.proj))
include mix

theorem exists_horo (o : IsOpen W) (n : W.Nonempty) (z) : ∃ x, ∃ γ ∈ d.range, γ * z * s.incl (horo x) ∈ W := by
  obtain ⟨u, m⟩ := n
  obtain ⟨Y, t⟩ := exists_stable (K := K)
  have c := (s.continuous_proj.tendsto' 1 1 (map_one _))
  let q (p : X × Kˣ) := s.incl ((push p.2)⁻¹ * horo (Y (s.proj p.1))) * (p.1 * s.incl (push p.2))
  replace t : Tendsto q (𝓝 1 ×ˢ large K) (𝓝 1) := by
    convert ((s.continuous_incl.tendsto _).comp ((t.comp (c.prodMap tendsto_id)).mul (c.comp tendsto_fst).inv)).mul tendsto_fst using 2 with p
    · simp [q, mul_sl s p.1, mul_assoc]
    · simp
  obtain ⟨U, hU, B, hB, h⟩ := mem_prod_iff.1 ((tendsto_fst (f := 𝓝 u)).mul (t.comp tendsto_snd).inv (o.mem_nhds (by simpa)))
  obtain ⟨V, hV, T, hT, sub⟩ := mem_prod_iff.1 hB
  obtain ⟨t, k, ht⟩ := (((tendsto_comap_iff (f := fun t => s.incl (push t))).2 (tendsto_push.congr (by simp)) |>.eventually
    (eventually_meets mix isOpen_interior ⟨u, mem_interior_iff_mem_nhds.2 hU⟩ hV)).and hT).exists
  obtain ⟨g, hg, γ, hγ, k⟩ := k (z * (s.incl (push t))⁻¹)
  refine ⟨t.1 ^ SteinbergForms.n • -Y (s.proj g), γ, hγ, ?_⟩
  rw [← push_horo, horo_neg]
  simpa [q, mul_assoc] using h (mk_mem_prod (interior_subset k) (sub (mk_mem_prod hg ht)))

theorem exists_spread {ι : Type} [Fintype ι] {O : ι → Set X} (o : ∀ j, IsOpen (O j)) (n : ∀ j, (O j).Nonempty) :
    ∃ k, ∀ T : Finset (Fin m → K), T.card = k → ∃ a z, ∀ j, ∃ x ∈ T, ∃ γ ∈ d.range, γ * (z * s.incl (horo x * a)) ∈ O j := by
  obtain ⟨k, S, mem, h⟩ := exists_meets mix (Fin m → K) (fun _ => periodic_tube) (isOpen_tube <| o ·) (nonempty_tube <| n ·)
  refine ⟨k, fun T card => ?_⟩
  let b (t x) := s.incl (horo x * push t)
  have far : ∀ᶠ t in large K, ∀ x ∈ T, ∀ y ∈ T, x ≠ y → (b t x)⁻¹ * b t y ∈ S := by
    simp only [eventually_all_finset, eventually_imp_distrib_left]
    refine fun x p y q ne => (tendsto_comap_iff (f := fun t => (b t x)⁻¹ * b t y)).2 ((tendsto_push_horo (mt neg_add_eq_zero.1 ne)).congr fun t => ?_) mem
    simp [b, horo_add, horo_neg, mul_assoc]
  obtain ⟨t, far⟩ := far.exists
  obtain ⟨z, h⟩ := h T _ card far
  exact ⟨push t, z, fun j => (h j).imp fun x h => ⟨h.1, of_mem_tube h.2⟩⟩

end SteinbergForms.Orbits
