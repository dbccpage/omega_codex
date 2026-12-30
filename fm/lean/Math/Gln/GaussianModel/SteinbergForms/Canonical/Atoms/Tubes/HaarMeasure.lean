import Gln.GaussianModel.SteinbergForms.HodgeMetric.GaussUnits.Potential.Haar

namespace SteinbergForms.Canonical.Graph
open Filter Topology Set MeasureTheory Filling.Ergodic
open IsLattice (prob Periodic)
open scoped Pointwise BigOperators NNReal

set_option linter.unusedSectionVars false

section
variable {Λ X : Type} [Group Λ] [Countable Λ] [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [T2Space X] [LocallyCompactSpace X] {d : Λ →* X} [IsLattice d]
  {A B N W : Set X} {p x y : X}

variable (d) in
def orbit (p : X) (A : Set X) : Set X := {x | ∃ γ, p⁻¹ * (d γ * x) ∈ A}

@[simp] theorem mul_mem_orbit (γ) : d γ * x ∈ orbit d p A ↔ x ∈ orbit d p A := (Equiv.mulRight γ).exists_congr (by simp [mul_assoc])

theorem orbit_mono (l : A ⊆ B) : orbit d p A ⊆ orbit d p B := fun _ => .imp fun _ h => l h

theorem orbit_mul {u} (l : A * N ⊆ B) (h : u ∈ N) : x ∈ orbit d p A → x * u ∈ orbit d p B := .imp fun _ k => l ⟨_, k, _, h, by group⟩

theorem orbit_trans (l : N⁻¹ * A ⊆ B) : y ∈ orbit d p N → x ∈ orbit d p A → x ∈ orbit d y B
  | ⟨γ, h⟩, ⟨δ, k⟩ => ⟨γ⁻¹ * δ, l ⟨_, inv_mem_inv.2 h, _, k, by simp only [map_mul, map_inv]; group⟩⟩

theorem orbit_symm : x ∈ orbit d y A → y ∈ orbit d x A⁻¹ | ⟨γ, h⟩ => ⟨γ⁻¹, by simpa [mul_assoc] using h⟩

theorem isOpen_orbit (h : IsOpen A) : IsOpen (orbit d p A) := by rw [orbit, ofPred_exists]; exact isOpen_iUnion fun _ => h.preimage (by fun_prop)

theorem isClosed_orbit (h : IsCompact A) : IsClosed (orbit d p A) := by
  rw [orbit, ofPred_exists]
  refine LocallyFinite.isClosed_iUnion (fun x => ?_) fun _ => h.isClosed.preimage (by fun_prop)
  obtain ⟨N, c, n⟩ := exists_compact_mem_nhds x
  exact ⟨N, n, (IsLattice.finite (d := d) ((h.smul p).mul c.inv)).subset fun γ ⟨y, a, b⟩ => ⟨_, smul_mem_smul_set (s := A) a, _, inv_mem_inv.2 b, by simp⟩⟩

theorem exists_thick (c : IsCompact A) (o : IsOpen W) (l : A ⊆ W) : ∃ B, IsCompact B ∧ A ⊆ interior B ∧ B ⊆ W ∧ ∀ᶠ V in (𝓝 1).smallSets, A * V ⊆ B ∧ V⁻¹ * A ⊆ B := by
  obtain ⟨B, b, i, l⟩ := exists_compact_between c o l
  obtain ⟨⟨U, u, x⟩, V, v, y⟩ := And.intro (compact_open_separated_mul_right c isOpen_interior i) (compact_open_separated_mul_left c isOpen_interior i)
  refine ⟨B, b, i, l, ?_⟩
  filter_upwards [eventually_smallSets_subset.2 u, eventually_smallSets_subset.2 (inv_mem_nhds_one _ v)] with N u v
  exact ⟨by grw [u, x, interior_subset], by grw [inv_subset.2 v, y, interior_subset]⟩

variable (d) in
theorem exists_net (c : IsCompact A) (o : IsOpen W) (l : A ⊆ W) : ∃ (T C O V : Set X) (S : Finset X), (IsCompact T ∧ IsCompact C ∧ IsOpen O ∧ IsCompact V) ∧ V ∈ 𝓝 1 ∧
    (A * V ⊆ T ∧ T * V ⊆ C ∧ C ⊆ O ∧ V⁻¹ * O ⊆ W) ∧ T ⊆ W ∧ ∀ x, ∃ p : S, x ∈ orbit d p V ∧ ∀ᶠ y in 𝓝 x, orbit d p A ⊆ orbit d y T := by
  obtain ⟨T, t, -, l, x⟩ := exists_thick c o l
  obtain ⟨C, c, -, k, y⟩ := exists_thick t o l
  obtain ⟨O, b, i, k, -⟩ := exists_thick c o k
  obtain ⟨_, -, -, k, z⟩ := exists_thick b o k
  obtain ⟨V, ⟨n, v⟩, h⟩ := (compact_basis_nhds (1 : X)).smallSets.eventually_iff.1 (x.and (y.and z))
  obtain ⟨⟨x, y, z⟩, D, cD, back⟩ := And.intro (h (show V ⊆ V from le_rfl)) (IsLattice.cocompact (d := d))
  obtain ⟨S, cover⟩ := cD.elim_finite_subcover (orbit d · (interior V)) (fun _ => isOpen_orbit isOpen_interior)
    fun p _ => mem_iUnion.2 ⟨p, 1, by simpa [mem_interior_iff_mem_nhds]⟩
  refine ⟨T, C, interior O, V, S, ⟨t, c, isOpen_interior, v⟩, n, ⟨x.1, y.1, i, by grw [interior_subset, z.2, k]⟩, l, fun w => ?_⟩
  obtain ⟨p, m, h⟩ := mem_iUnion₂.1 (cover (back w).choose_spec)
  rw [mul_mem_orbit] at h
  exact ⟨⟨p, m⟩, orbit_mono interior_subset h, ((isOpen_orbit isOpen_interior).eventually_mem h).mono fun _ h _ => orbit_trans x.2 (orbit_mono interior_subset h)⟩

variable [MeasureSpace X] [BorelSpace X] [SecondCountableTopology X] [(volume : Measure X).IsHaarMeasure] [(volume : Measure X).IsMulRightInvariant] {F H : X → ℝ} {t : ℝ}

open Classical in
theorem share_le_volume {S : Finset X} {q : X → ℝ≥0} (a : IsCompact A) (n : IsCompact N) (one : ∑ g ∈ S, q g = 1) (φ : X → X)
    (h : ∀ u ∈ N, t ≤ ∑ g ∈ S, if u * φ g ∈ A then (q g : ℝ) else 0) : t * volume.real N ≤ volume.real A := by
  have int (g) : Integrable fun u => A.indicator (fun _ => (q g : ℝ)) (u * φ g) := ((integrableOn_const a.measure_ne_top).integrable_indicator a.measurableSet).comp_mul_right _
  have sum := integrable_finsetSum S fun g _ => int g
  refine (setIntegral_ge_of_const_le_real n.measurableSet n.measure_ne_top h sum.integrableOn).trans ((setIntegral_le_integral sum
    (.of_forall fun _ => Finset.sum_nonneg fun _ _ => indicator_nonneg (by simp) _)).trans_eq ?_)
  rw [integral_finsetSum _ fun g _ => int g]
  simp [integral_mul_right_eq_self, integral_indicator_const _ a.measurableSet, ← Finset.mul_sum, ← NNReal.coe_sum, one]

variable (d) in
theorem exists_law (n : IsCompact N) : ∃ C > 0, ∀ p, (∀ A ⊆ N, IsCompact A → volume.real A ≤ C * (prob d).real (orbit d p A)) ∧
    ∀ W, IsOpen W → volume W ≠ ⊤ → (prob d).real (orbit d p W⁻¹) ≤ C * volume.real W := by
  obtain ⟨C, H⟩ := exists_local d n
  obtain ⟨D, pos, a, b⟩ := ((eventually_gt_atTop 0).and ((eventually_ge_atTop C).and (eventually_ge_atTop (volume (IsLattice.domain d))⁻¹.toReal))).exists
  refine ⟨D, pos, fun p => ⟨fun A l c => ?_, fun W o fin => ?_⟩⟩
  · have m := (isClosed_orbit (d := d) (p := p) c).measurableSet
    have nice : Nice d ((orbit d p A).indicator 1) := ⟨fun γ x => indicator_eq_indicator (by simp) rfl, measurable_one.indicator m, fun x => by unfold indicator; split <;> simp⟩
    have := H _ nice p
    grw [integral_indicator_one m, a] at this
    refine le_trans ?_ this
    refine le_of_le_of_eq ?_ (integral_indicator_one (measurable_const_mul p m)).symm
    rw [measureReal_restrict_apply' n.measurableSet]
    exact measureReal_mono (fun u h => ⟨⟨1, by simpa⟩, l h⟩) (measure_ne_top_of_subset inter_subset_right n.measure_ne_top)
  have := SteinbergRankThree.Haar.isInvInvariant (volume : Measure X)
  have m := measurable_const_mul p⁻¹ o.inv.measurableSet
  have e := IsLattice.lintegral_tsum d (measurable_one.indicator m)
  rw [lintegral_indicator_one m, measure_preimage_mul, Measure.measure_inv] at e
  grw [← b]; rw [Measure.real, Measure.real, ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 ((IsLattice.isFundamentalDomain d).measure_ne_zero (NeZero.ne _))) fin) ?_
  rw [← e, ← lintegral_indicator_one (isOpen_orbit o.inv).measurableSet]
  exact lintegral_mono (indicator_le fun x ⟨γ, h⟩ => le_trans (indicator_of_mem (s := (p⁻¹ * ·) ⁻¹' W⁻¹) h 1).ge 
    (ENNReal.le_tsum (f := fun γ => ((p⁻¹ * ·) ⁻¹' W⁻¹).indicator 1 (d γ * x)) γ))

structure Dens (d : Λ →* X) (F : X → ℝ) : Prop where
  periodic : Periodic d F
  meas : Measurable F
  nonneg : ∀ x, 0 ≤ F x
  le : ∃ T, ∀ x, F x ≤ T

namespace Dens
variable (h : Dens d F)
include h

theorem const_mul (p : 0 ≤ t) : Dens d (t * F ·) :=
  ⟨fun γ x => congrArg _ (h.1 γ x), h.2.const_mul t, fun x => mul_nonneg p (h.3 x), h.le.imp' (t * ·) fun _ h x => mul_le_mul_of_nonneg_left (h x) p⟩

theorem add (k : Dens d H) : Dens d fun x => F x + H x :=
  ⟨fun γ x => congrArg₂ _ (h.1 γ x) (k.1 γ x), h.2.add k.2, fun x => add_nonneg (h.3 x) (k.3 x), _, fun x => add_le_add (h.le.choose_spec x) (k.le.choose_spec x)⟩

theorem indicator (m : MeasurableSet (orbit d p A)) : Dens d ((orbit d p A).indicator F) := ⟨fun γ x => indicator_eq_indicator (by simp) (h.1 γ x), h.2.indicator m,
  indicator_nonneg fun x _ => h.3 x, h.le.imp fun _ l x => (indicator_le_self' (fun x _ => h.3 x) x).trans (l x)⟩

theorem integrable (k : X) : Integrable (F <| · * k) (prob d) :=
  .of_bound (h.2.comp (measurable_mul_const k)).aestronglyMeasurable _ (.of_forall fun _ => (abs_of_nonneg (h.3 _)).trans_le (h.le.choose_spec _))

theorem le_integral {ι : Type} [Fintype ι] [Nonempty ι] (k : ι → X) (m : MeasurableSet A) (l : ∀ x ∈ A, t ≤ 𝔼 n, F (x * k n)) : t * (prob d).real A ≤ ∫ x, F x ∂prob d := by
  simp only [Fintype.expect_eq_sum_div_card] at l
  have sum := (integrable_finsetSum .univ fun n _ => h.integrable (k n)).div_const (Fintype.card ι : ℝ)
  refine (setIntegral_ge_of_const_le_real m (by simp) l sum.integrableOn).trans ((setIntegral_le_integral sum
    (.of_forall fun _ => div_nonneg (Finset.sum_nonneg fun _ _ => h.3 _) (by simp))).trans_eq ?_)
  rw [integral_div, integral_finsetSum _ fun n _ => h.integrable (k n)]; simp [h.1.integral_mul_right]

end Dens
end

variable {Λ G H : Type} [Group Λ] [Countable Λ] [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H] [IsTopologicalGroup G] [IsTopologicalGroup H]
  [MeasureSpace (G × H)] [BorelSpace (G × H)] [T2Space (G × H)] [SecondCountableTopology (G × H)] [LocallyCompactSpace (G × H)] [(volume : Measure (G × H)).IsHaarMeasure]
  [(volume : Measure (G × H)).IsMulRightInvariant] {d : Λ →* G × H} [IsLattice d]

theorem exists_density {X : Atom.SpectralGapData d.range} (haar : X.IsHaar) {h : G × H → ℝ} {C V A B p} {T ε : ℝ} (e0 : 0 < ε) (T0 : 0 ≤ T) (nhd : V ∈ 𝓝 1) (sub : X.home ⊆ C)
    (bd : ∀ v ∈ X.home, h v ∈ Icc (-ε) T) (near : ∀ γ ∈ d.range, ∀ a ∈ C, ∀ b ∈ X.home, (γ * a)⁻¹ * b ∈ V → |h b - h a| ≤ ε) (m : MeasurableSet (orbit d p A)) (thick : A * V⁻¹ ⊆ B)
    {e S q} (good : X.Good V e S q) (q0 : ∀ g ∈ S, 0 ≤ q g) (one : ∑ g ∈ S, q g = 1) {x} {s : G → G × H} (hs : ∀ g, s g ∈ C ∧ ∃ γ ∈ d.range, s g = γ * (x * (g, 1))) :
    ∃ F, Dens d F ∧ (∀ v ∈ C, h v ≤ F v) ∧ ∫ x, (orbit d p A).indicator F x ∂prob d ≤ ∑ g ∈ S, q g * (orbit d p B).indicator h (s g) + 4 * ε + (T + ε) * e := by
  have pos : 0 < T + ε := by positivity
  let φ (v) := (h (X.back v * v) + ε) / (T + ε)
  have st : Steady d (interior V) (ε / (T + ε)) φ := fun γ v w l => by
    rw [← sub_div, abs_div, abs_of_pos pos, add_sub_add_right_eq_sub]
    exact div_le_div_of_nonneg_right (near (X.back w * d γ * (X.back v)⁻¹) (mul_mem (mul_mem (X.back_mem _) ⟨γ, rfl⟩) (inv_mem (X.back_mem _))) _ (sub (X.mem v)) _ (X.mem w)
      (by convert interior_subset l using 1; group)) pos.le
  have same {γ v} (g : γ ∈ d.range) (c : γ * v ∈ C) :=
    abs_le.1 (near (X.back v * γ⁻¹) (mul_mem (X.back_mem _) (inv_mem g)) _ c _ (X.mem v) (by convert mem_of_mem_nhds nhd using 1; group))
  have int := mem_interior_iff_mem_nhds.2 nhd
  obtain ⟨F, nice, lo, hi⟩ := st.exists_nice isOpen_interior int fun v => have := bd _ (X.mem v)
    ⟨div_nonneg (by linarith [this.1]) pos.le, (div_le_one pos).2 (by linarith [this.2])⟩
  have D : Dens d F := ⟨nice.1, nice.2, (nice.3 · |>.1), 1, (nice.3 · |>.2)⟩
  have N : Nice d ((orbit d p A).indicator F) := ⟨(D.indicator m).1, (D.indicator m).2, fun x => by unfold Set.indicator; split; exacts [nice.3 x, by simp]⟩
  refine ⟨_, D.const_mul pos.le, fun v c => ?_, ?_⟩
  · have a := (div_le_iff₀' pos).1 (hi v 1 int); have b := (same (v := v) (one_mem _) (by simpa)).1
    rw [mul_one] at a; rw [one_mul] at b; linarith
  have H := haar _ _ _ _ good (1 - (orbit d p B).indicator φ ·) _ (2 * (ε / (T + ε))) N.compl (fun x u i => by
    have δ0 := div_pos e0 pos
    suffices (orbit d p A).indicator F (x * u) ≤ (orbit d p B).indicator φ x + 2 * (ε / (T + ε)) by linarith
    refine indicator_apply_le' (fun k => ?_) fun _ => add_nonneg (indicator_nonneg (fun v _ => div_nonneg (by linarith [(bd _ (X.mem v)).1]) pos.le) _) (by positivity)
    rw [indicator_of_mem (by simpa using orbit_mul thick (inv_mem_inv.2 (interior_subset i)) k)]
    linarith [lo (x * u), le_of_abs_le (st 1 x (x * u) (by simpa))]) x
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib, one, integral_sub (integrable_const _) (N.integrable (μ := prob d)), integral_const, probReal_univ, one_smul] at H
  have each (g) : (T + ε) * (orbit d p B).indicator φ (x * (g, 1)) ≤ (orbit d p B).indicator h (s g) + 2 * ε := by
    obtain ⟨c, _, ⟨γ, rfl⟩, e⟩ := hs g
    rw [e] at c ⊢
    by_cases i : x * (g, 1) ∈ orbit d p B; swap; · simp [i, e0.le]
    rw [indicator_of_mem i, indicator_of_mem ((mul_mem_orbit γ).2 i)]
    rw [mul_div_cancel₀ _ pos.ne']; linarith [(same ⟨γ, rfl⟩ c).2]
  replace each := Finset.sum_le_sum fun g i => mul_le_mul_of_nonneg_left (each g) (q0 g i)
  simp only [mul_add (q _), Finset.sum_add_distrib, ← Finset.sum_mul, one] at each
  rw [← Finset.sum_congr rfl fun _ _ => mul_left_comm (T + ε) .., ← Finset.mul_sum] at each
  simp only [indicator_const_mul, integral_const_mul]
  linarith [mul_le_mul_of_nonneg_left H pos.le, mul_div_cancel₀ ε pos.ne']

end SteinbergForms.Canonical.Graph
