import Gln.GaussianModel.QuaternionForms.Disc.Potential.Fubini

set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory
open scoped ENNReal NNReal

variable {F D B B' R R' ι : Type} [VField F] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] [NRing B] [NRing B'] [NRing R] [NRing R']
  [HasConst B] [HasConst B'] {c : Const F →ᵣ B} {c' : Const F →ᵣ B'} {d : Const F →ᵣ R} {d' : Const F →ᵣ R'} {y : Pt B} {K : Set (Pt B)}
  {s m n : ℝ} {u w : Pt R → ℝ≥0∞}

variable {V : Vars c d Unit} {J : Type} {P : Profile D}
open DiscPotential

theorem DiscPotential.map_le {ν : Measure (Pt R)} [ν.InnerRegular] [IsFiniteMeasure ν] {g : D → Pt R} (c : Continuous g)
    (h : ∀ Q ≤ P, .ofReal Q.mass ≤ ν (g '' tsupport Q)) : P.measure.map g ≤ ν := by
  have := Measure.InnerRegular.map_of_continuous (μ := P.measure) c
  refine le_of_compact (X := univ) (by simp) (fun _ _ => ν.finiteAt_nhds _) fun C U k o l _ => ?_
  obtain ⟨Q, e, s, q⟩ := Profile.exists_eqOn (f := P) (P.isCompact_tsupport.inter_left (k.isClosed.preimage c)) (o.preimage c) (fun _ m => l m.1)
    P.continuous.continuousOn (by simp)
  refine le_trans ?_ ((h Q (Profile.le_of_tsupport fun σ m => q σ (s m))).trans (measure_mono (image_subset_iff.2 s)))
  have m := c.measurable k.measurableSet
  have m' := m.inter P.isCompact_tsupport.measurableSet
  rw [Measure.map_apply c.measurable k.measurableSet, ← P.restrict_measure, Measure.restrict_apply m, Profile.measure, withDensity_apply _ m', ← Q.lintegral_haar]
  exact (setLIntegral_mono' m' fun σ i => by rw [← e i]).trans (setLIntegral_le_lintegral _ _)

theorem Profile.eq_map_of_support {μ : Profile D → Measure (Pt R)} [∀ P, (μ P).InnerRegular] {g : D → Pt R} (c : Continuous g)
    (a : ∀ P Q, μ (P + Q) = μ P + μ Q) (m : ∀ P, μ P univ = .ofReal P.mass) (s : ∀ P : Profile D, ∀ᵐ p ∂μ P, p ∈ g '' tsupport P) :
    μ P = P.measure.map g := by
  have : IsFiniteMeasure (μ P) := ⟨by simp [m]⟩
  refine .symm (Measure.eq_of_le_of_measure_univ_eq (map_le c fun Q l => ?_) (by simp [m, Measure.map_apply c.measurable]))
  obtain ⟨A, rfl⟩ := exists_add_of_le l
  rw [a, ← m]
  exact le_add_right (measure_mono_ae ((s Q).mono fun _ h _ => h))

namespace SeriesSpace

variable (T : SeriesSpace F) [y.IsAnchored]

theorem tendsto_zeros (h : T.Integrable V y u) {w : ℕ → Pt R → ℝ≥0∞} (k : ∀ n, IsPot (V.space y) (w n))
    (m : ∀ p ∈ V.space y, Monotone (w · p)) (e : ∀ p ∈ V.space y, ⨆ n, w n p = u p) {f : Pt R → ℝ} (n : ContinuousOn f (V.space y))
    {δ : ℝ≥0∞} (o : 0 < δ) (z : ∀ p ∈ V.space y, V.t p ≤ δ → f p = 0) :
    Tendsto (fun n => ∫ p, f p ∂T.zeros V y (w n)) atTop (𝓝 (∫ p, f p ∂T.zeros V y u)) := by
  have t := (V.var ()).continuous_depthAt
  have M : Measurable fun x => min (V.t x) 1 := by fun_prop
  have c : ContinuousOn (fun p => f p / (min (V.t p) 1).toReal) (Pt.comap V.alg ⁻¹' {y}) := continuousOn_of_locally_continuousOn fun p _ => by
    rcases eq_zero_or_pos (V.t p) with e | e
    · refine ⟨{p | V.t p < δ}, isOpen_lt t continuous_const, e.trans_lt o, (continuousOn_const (c := 0)).congr fun q m => ?_⟩
      rcases eq_zero_or_pos (V.t q) with e | e
      · simp [e]
      · simp [z q ⟨m.1, fun _ => e⟩ m.2.out.le]
    · exact ⟨{p | 0 < V.t p}, isOpen_lt continuous_const t, e, (n.mono fun q m => ⟨m.1, fun _ => m.2⟩).div
        (ENNReal.continuousOn_toReal.comp_continuous (t.min continuous_const) (by simp)).continuousOn
        fun q m => ENNReal.toReal_ne_zero.2 (by simp [m.2.out.ne'])⟩
  have := V.hasConst
  obtain ⟨g, q⟩ := ContinuousMap.exists_restrict_eq isClosed_fibre ⟨_, c.domRestrict⟩
  have I {u} (h : T.Integrable V y u) : ∫ p, f p ∂T.zeros V y u = (∫⁻ p, .ofReal (g p) ∂(T.zeros V y u).withDensity fun x => min (V.t x) 1).toReal -
      (∫⁻ p, .ofReal ((-g) p) ∂(T.zeros V y u).withDensity fun x => min (V.t x) 1).toReal := by
    have := (T.isRiesz h).regular
    refine .trans ?_ (integral_eq_lintegral_pos_part_sub_lintegral_neg_part (Baire.integrable g.continuous))
    rw [integral_withDensity_eq_integral_toReal_smul M (by simp)]
    refine integral_congr_ae (T.ae_zeros.mono fun p m => ?_)
    have : g p = _ := DFunLike.congr_fun q ⟨p, m.1⟩
    simp only [this]
    exact (mul_div_cancel₀ _ (ENNReal.toReal_ne_zero.2 (by simp [(t_pos m).ne']))).symm
  have l j p (i : p ∈ V.space y) : w j p ≤ u p := e p i ▸ le_iSup (w · p) j
  have i j := integrable_of_le h (k j) (l j)
  have g₀ p (m : p.comap V.alg = y) (e : V.t p = 0) : g p = 0 := (DFunLike.congr_fun q ⟨p, m⟩).trans (by simp [e])
  suffices a : ∀ g : C(Pt R, ℝ), (∀ p, p.comap V.alg = y → V.t p = 0 → g p = 0) →
      Tendsto (fun j => (∫⁻ p, .ofReal (g p) ∂(T.zeros V y (w j)).withDensity fun x => min (V.t x) 1).toReal) atTop
      (𝓝 (∫⁻ p, .ofReal (g p) ∂(T.zeros V y u).withDensity fun x => min (V.t x) 1).toReal) by
    simpa only [I h, I (i _)] using (a g g₀).sub (a (-g) (by simpa using g₀))
  have := (T.isRiesz h).regular
  refine fun g g₀ => (ENNReal.tendsto_toReal (Baire.integrable g.continuous).lintegral_lt_top.ne).comp ((tendsto_iff_ultrafilter ..).2 fun U a => ?_)
  obtain ⟨q, r, t⟩ := exists_limit U h.1 (fun j => T.isRiesz (i j)) h.2.ne (fun j => lintegral_mono_ae (DiscPotential.ae_gauss.mono (l j))) fun _ ψ _ => by
    rw [Rises.lintegral ⟨k, m, e⟩ ae_rieszMeasure_mem_space]
    exact (tendsto_atTop_iSup fun _ _ o => lintegral_mono_ae (ae_rieszMeasure_mem_space.mono fun p i => m p i o)).mono_left a
  simpa [lintegral_withDensity_eq_lintegral_mul _ M g.continuous.measurable.ennreal_ofReal, (T.riesz_eq h r).2] using
    t (fun p => max (g p) 0) (by fun_prop) (fun _ => by simp) fun p a b => by simp [g₀ p a b]

theorem zeros_walls [Finite J] {h : J → Pt R → ℝ≥0∞} (k : ∀ j, (T.variety V).Coord y (h j)) (i : T.Integrable V y fun p => ⨅ j, h j p) :
    ∀ᵐ p ∂T.zeros V y fun p => ⨅ j, h j p, ∀ j, (∀ᶠ q in 𝓝[V.space y] p, UpperSemicontinuousWithinAt (h j) (V.space y) q) →
      h j p ≠ ∞ → ∃ l ≠ j, h l p ≤ h j p := by
  filter_upwards [T.ae_zeros, Measure.support_mem_ae_of_innerRegular] with p m s j c f
  by_contra! n
  have := nhdsGT_neBot_of_exists_gt ⟨_, f.lt_top⟩
  obtain ⟨r, r₁, r₂, r₃⟩ : ∃ r, h j p < r ∧ r < ∞ ∧ ∀ l ≠ j, r < h l p := (eventually_mem_nhdsWithin (s := Ioi (h j p)).and (nhdsWithin_le_nhds
    ((eventually_lt_nhds f.lt_top).and (eventually_all.2 fun l => eventually_imp_distrib_left.2 fun a => eventually_lt_nhds (n l a))))).exists
  obtain ⟨δ, d, d'⟩ := exists_between (t_pos m)
  have a : ∀ᶠ q in 𝓝[V.space y] p, ∀ l ≠ j, r < h l q := eventually_all.2 fun l => eventually_imp_distrib_left.2 fun a =>
    (T.variety_space V ▸ (k l).isPot).lowerSemicontinuousOn p m r (r₃ l a)
  obtain ⟨U, o, u, q⟩ := mem_nhdsWithin.1 (c.and ((c.self_of_nhdsWithin m r r₁).and (a.and
    ((V.var ()).continuous_depthAt.continuousWithinAt.eventually_const_lt d'))))
  have := (Measure.mem_support_iff_forall p).1 s U (o.mem_nhds u)
  rw [← measure_inter_conull (t := V.space y) T.ae_zeros] at this
  obtain ⟨C, l, c, z⟩ := (o.measurableSet.inter measurableSet_space).exists_lt_isCompact this
  obtain ⟨_, ψ, χ, a, b, e⟩ := exists_estimate (T := T) c o (l.trans inter_subset_left) (l.trans inter_subset_right)
  obtain ⟨ε, ε₀, t⟩ := exists_approx (T := T) i.1
  refine (ENNReal.lt_add_right (b.lt_top i).ne z.ne').not_ge (((add_comm ..).trans_le (e (T.isRiesz i)).1).trans
    (le_of_tendsto_of_tendsto (t _ (a.lt_top i)) (t _ (b.lt_top i)) ?_))
  obtain ⟨N, big⟩ := ENNReal.exists_nat_mul_gt d.ne' (b := 1 + r) (by finiteness)
  filter_upwards [eventually_ge_atTop N] with n g
  have P := proper_cut (V := V) (ε₀ n).1 i.1 n
  suffices pz T V y (cut V (ε n) (fun p => ⨅ j, h j p) n) U = 0 by simpa [this] using (e (isRiesz_rieszMeasure P)).2
  refine measure_eq_zero_iff_ae_notMem.2 ?_
  filter_upwards [ae_rieszMeasure_mem_space, Variety.walls (i := ()) (n := fun _ => _) (onVariety T P)
    (w := fun (o : Option J) x => o.elim ((n + 1 : ℝ≥0) * V.t x) fun j => ε n + h j x) none (by simp)
    (by rintro (_ | j) a; exacts [(a rfl).elim, ⟨_, (ε₀ n).1, _, k j, fun _ _ => rfl⟩]) (by simp [cut, iInf_option, ENNReal.add_iInf])] with x m w u
  obtain ⟨q₁, q₂, q₃, q₄⟩ := q ⟨u, m⟩
  obtain ⟨_ | l, a, b⟩ := w (some j) (T.variety_space V ▸ upperSemicontinuousWithinAt_const.add q₁) (by simp [q₂.ne_top])
  · refine big.not_ge (le_trans ?_ (b.trans (add_le_add (mod_cast (ε₀ n).2.le) q₂.le)))
    exact mul_le_mul' (mod_cast g.trans n.le_succ) q₄.le
  · exact (ENNReal.add_lt_add_left (by simp) (q₂.trans (q₃ l (by simpa using a)))).not_ge b

end SeriesSpace

theorem DiscPotential.polar_le (T : SeriesSpace F) [y.IsAnchored] {w'} (h : V.HasMass {y} w m) (k : V.HasMass {y} w' n) (l : ∀ p ∈ V.space y, w p ≤ w' p)
    (p : IsPot univ u) : T.zeros V y w {p | u p = ∞} ≤ T.zeros V y w' {p | u p = ∞} := by
  have M := p.baire.borel
  have t (μ : Measure (Pt R)) (_ : IsFiniteMeasure μ) : Tendsto (fun j : ℕ => ∫⁻ p, min ((j + 1 : ℝ≥0∞)⁻¹ * u p) 1 ∂μ) atTop (𝓝 (μ {p | u p = ∞})) := by
    rw [← lintegral_indicator_one (s := {p | u p = ∞}) (M (measurableSet_singleton ∞))]
    refine tendsto_lintegral_of_dominated_convergence 1 (by fun_prop) (fun _ => .of_forall fun _ => min_le_right ..) (by simp) (.of_forall fun x => ?_)
    by_cases e : u x = ∞
    · simp [e, ENNReal.mul_top]
    · simpa [e] using (ENNReal.Tendsto.mul_const (ENNReal.tendsto_nat_nhds_top.add_const 1).inv (.inr e)).min (tendsto_const_nhds (x := 1))
  exact le_of_tendsto_of_tendsto' (t _ (finite_zeros T h)) (t _ (finite_zeros T k)) fun j =>
    T.lintegral_zeros_mono h k l (((p.mono (subset_univ _)).const_mul (by simp)).min (.const _))

end QuaternionForms
