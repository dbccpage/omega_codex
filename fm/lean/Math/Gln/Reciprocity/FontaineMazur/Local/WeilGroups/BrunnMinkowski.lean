import Gln.Reciprocity.FontaineMazur.Local.WeilGroups.MaximalDensity
import Gln.Reciprocity.FontaineMazur.Local.WeilGroups.Frequencies

noncomputable section

open MeasureTheory Real Set Filter Topology Metric
open scoped ENNReal

namespace FontaineMazurTheory.Local.Groups

variable {K : Type} [Group K] [TowerGroup K] {κ : Measure (Pt K)} {S : Set K} {s : Set ℝ} {t : ℝ}

theorem one_sub_exp_pos (pos : 0 < t) : 0 < 1 - exp (-t) := by simpa

def onLine (κ : Measure (Pt K)) (S : Set K) : Measure ℝ := (κ.restrict (Pt.sheet ⁻¹' S)).map Pt.u

theorem onLine_apply (hs : MeasurableSet s) : onLine κ S s = κ (rectangle s S) := by
  rw [onLine, Measure.map_apply TowerGroup.continuous_u.measurable hs,
    Measure.restrict_apply (TowerGroup.continuous_u.measurable hs)]
  rfl

def flatten (κ : Measure (Pt K)) (S : Set K) : Measure ℝ := (onLine κ S).withDensity fun t => .ofReal (1 - exp (-t))

theorem flatten_apply (hs : MeasurableSet s) : flatten κ S s = ∫⁻ φ in rectangle s S, .ofReal (1 - exp (-φ.u)) ∂κ := by
  rw [flatten, withDensity_apply _ hs, onLine, setLIntegral_map hs (by fun_prop) TowerGroup.continuous_u.measurable,
    Measure.restrict_restrict (TowerGroup.continuous_u.measurable hs)]
  rfl

theorem real_flatten (hs : MeasurableSet s) : (flatten κ S).real s = ∫ φ in rectangle s S, max (1 - exp (-φ.u)) 0 ∂κ := by
  rw [integral_eq_lintegral_of_nonneg_ae (by exact .of_forall fun _ => le_max_right ..) (Continuous.aestronglyMeasurable (by fun_prop)),
    Measure.real, flatten_apply hs]
  simp

theorem ae_flatten_pos : ∀ᵐ t ∂flatten κ S, 0 < t :=
  (ae_withDensity_iff (by fun_prop)).2 (.of_forall fun t => by simp)

theorem flatten_Iic (U : ℝ) : flatten κ S (Iic U) = flatten κ S (Ioc 0 U) := by
  rw [← Iic_inter_Ioi, measure_inter_conull (t := Ioi 0) ae_flatten_pos]

theorem measure_of_flatten {m : ℝ} (h : flatten κ S = ENNReal.ofReal m • volume.restrict (Ioi 0)) (hs : MeasurableSet s)
    (sub : s ⊆ Ioi 0) : κ (rectangle s S) = ∫⁻ t in s, .ofReal (m / (1 - exp (-t))) := by
  have := congrArg (fun μ => ∫⁻ t in s, (ENNReal.ofReal (1 - exp (-t)))⁻¹ ∂μ) h
  rw [flatten, setLIntegral_withDensity_eq_setLIntegral_mul _ (by fun_prop) (by fun_prop) hs,
    setLIntegral_congr_fun (g := fun _ => 1) hs (by
      exact fun t ht => ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.2 (one_sub_exp_pos (sub ht))).ne' (by simp)),
    setLIntegral_one, onLine_apply hs, setLIntegral_smul_measure, Measure.restrict_restrict_of_subset sub, smul_eq_mul,
    ← lintegral_const_mul' _ _ (by simp)] at this
  exact this.trans (setLIntegral_congr_fun hs fun t ht => (ENNReal.ofReal_div_of_pos (one_sub_exp_pos (sub ht))).symm)

theorem flatten_of_measure {m : ℝ}
    (h : ∀ s, MeasurableSet s → s ⊆ Ioi 0 → κ (rectangle s S) = ∫⁻ t in s, .ofReal (m / (1 - exp (-t)))) (U : ℝ) :
    flatten κ S (Iic U) = .ofReal m * .ofReal U := by
  have : (onLine κ S).restrict (Ioc 0 U) = (volume.withDensity fun t => .ofReal (m / (1 - exp (-t)))).restrict (Ioc 0 U) :=
    (Measure.restrict_congr_meas measurableSet_Ioc).2 fun s sub hs => by
      rw [onLine_apply hs, withDensity_apply _ hs, h s hs fun _ m => (sub m).1]
  rw [flatten_Iic, flatten, withDensity_apply _ measurableSet_Ioc, this,
    setLIntegral_withDensity_eq_setLIntegral_mul _ (by fun_prop) (by fun_prop) measurableSet_Ioc,
    setLIntegral_congr_fun (g := fun _ => .ofReal m) measurableSet_Ioc fun t ht => ?_]
  · simp
  · have := one_sub_exp_pos ht.1
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul' this.le, div_mul_cancel₀ _ this.ne']

theorem isClosedMap_u : IsClosedMap (Pt.u : Pt K → ℝ) :=
  isClosedMap_fst_of_compactSpace.comp (TowerGroup.isometryProd (K := K)).toHomeomorph.isClosedMap

theorem isAway_Icc (closed : IsClosed S) {a : ℝ} (pos : 0 < a) (b : ℝ) : IsAway (rectangle (Icc a b) S) :=
  isAway_rectangle isCompact_Icc closed fun m => (pos.not_ge m.1).elim

theorem hasLowerDensity_add (h : IsLocalKernel κ) {S : Subgroup K} (closed : IsClosed (S : Set K)) {k l a b : ℝ} (hk : 0 < k)
    (a0 : 0 < a) (b0 : 0 < b) (ha : HasLowerDensity (flatten κ S) k l a) (hb : HasLowerDensity (flatten κ S) k l b) :
    HasLowerDensity (flatten κ S) k l (a + b) := fun s le => by
  obtain neg | pos := le_or_gt s 0
  · exact (mul_nonpos_of_nonneg_of_nonpos hk.le neg).trans measureReal_nonneg
  have lim : Tendsto (fun n : ℕ => k * s - 2 * k * (s / n)) atTop (𝓝 (k * s)) := by
    simpa using ((tendsto_const_div_atTop_nhds_zero_nat s).const_mul (2 * k)).const_sub (k * s)
  refine le_of_tendsto lim ((eventually_gt_atTop 0).mono fun n hn => ?_)
  have hδ : 0 < s / n := by positivity
  have eq : n * (s / n) = s := by field
  generalize s / n = δ at *
  have cont : Continuous fun φ : Pt K => max (1 - exp (-φ.u)) 0 := by fun_prop
  obtain ⟨i, hi, key⟩ := h.setIntegral_triangle n (C := fun i => rectangle (Icc a (a + (n - i) * δ)) S)
    (B := fun i => rectangle (Icc b (b + (i - 1) * δ)) S) (isAway_Icc closed (add_pos a0 b0) (a + b + s))
    (fun _ => isAway_Icc closed a0 _) (fun _ => isAway_Icc closed b0 _)
    (fun _ _ _ => rectangle_mono (by gcongr) subset_rfl) (fun _ _ _ => rectangle_mono (by gcongr) subset_rfl)
    (by ext; simp [hδ]) (by ext; simp [hδ]) cont cont cont (fun _ => le_max_right ..) (fun _ => le_max_right ..)
    (fun _ => le_max_right ..) fun i φ hφ x hx => ⟨⟨⟨add_le_add hφ.1.1 hx.1.1, by
      rw [Pt.mul_u]; linarith [hφ.1.2, hx.1.2]⟩, S.mul_mem hφ.2 hx.2⟩, le_max_of_le_left <| le_of_eq <| by
        rw [max_eq_left (one_sub_exp_pos (a0.trans_le hφ.1.1)).le, max_eq_left (one_sub_exp_pos (b0.trans_le hx.1.1)).le]
        simp only [Pt.freq, Pt.mul_u, exp_neg, exp_add]
        field⟩
  simp only [← real_flatten measurableSet_Icc, Nat.cast_succ] at key
  have : (i : ℝ) ≤ n := mod_cast hi
  grw [← hb _ (by nlinarith), ← ha _ (by nlinarith [i.cast_nonneg (α := ℝ)])] at key
  subst eq
  linarith

theorem exists_isFlattened (h : IsLocalKernel κ) {S : Subgroup K} (isOpen : IsOpen (S : Set K))
    (finite : ∀ t, flatten κ S (Iic t) ≠ ⊤) : ∃ A, IsFlattened (flatten κ S) A := by
  have closed := S.isClosed_of_isOpen isOpen
  have hS := closed.preimage TowerGroup.continuous_sheet
  have hA := isClosedMap_u _ ((isClosed_localSet κ).inter hS)
  refine ⟨logFrequencies (h.group ⊓ S.comap (.mk' Pt.sheet fun _ _ => rfl)), finite, hA, .and ?_ ae_flatten_pos,
    hasLowerDensity_add h closed, ?_⟩
  · exact (withDensity_absolutelyContinuous _ _).ae_le <|
      (ae_map_iff TowerGroup.continuous_u.aemeasurable hA.measurableSet).2 <| (ae_restrict_iff' hS.measurableSet).2 <|
        (ae_mem_localSet κ).mono fun φ a b => ⟨φ, ⟨a, b⟩, rfl⟩
  rintro _ ⟨φ, hφ, rfl⟩ η pos M
  have near : rectangle (Icc (φ.u - η) (φ.u + η)) S ∈ 𝓝 φ :=
    inter_mem (TowerGroup.continuous_u.tendsto φ (Icc_mem_nhds (by linarith) (by linarith)))
      (TowerGroup.continuous_sheet.tendsto φ (isOpen.mem_nhds hφ.2))
  obtain ⟨R, hR⟩ := eventually_atTop.1 (((tendsto_exp_neg_atTop_nhds_zero.const_sub 1).mul_const (1 + η)).eventually
    (le_mem_nhds (a := 1 + η / 2) (by linarith)))
  filter_upwards [h.eventually_min_le hφ.1 near (half_pos pos) M, eventually_gt_atTop 0, eventually_gt_atTop (η - φ.u),
    eventually_ge_atTop (R + η - φ.u)] with x far x0 x1 x2 y le
  rw [real_flatten measurableSet_Icc] at le ⊢
  rw [← integral_mul_const, ← min_eq_right le]
  refine far (isAway_Icc closed (by linarith) _) (isAway_Icc closed x0 _) (by fun_prop) (by fun_prop)
    (fun _ => by dsimp; positivity) (fun _ => le_max_right ..) (fun _ m => m.1.1) fun ψ ⟨⟨⟨a, b⟩, c⟩, _⟩ z ⟨⟨d, e⟩, f⟩ =>
      ⟨⟨⟨by dsimp; linarith, by dsimp; linarith⟩, S.mul_mem c f⟩, ?_⟩
  grw [← le_max_left (1 - exp (-(ψ * z).u)), ← hR _ (by dsimp; linarith)]
  simp [(exp_pos _).le]

theorem real_other_le (h : IsLocalKernel κ) {S' : Set K} (closed : IsClosed S) (closed' : IsClosed S') {n : ℕ} (pos : 0 < n)
    (mul : ∀ φ ∈ localSet κ, ∀ ψ ∈ localSet κ, 0 < φ.u → 0 < ψ.u → φ.sheet ∈ S' → ψ.sheet ∈ S' → (φ * ψ).sheet ∈ S) {y : ℝ}
    (le : ∀ a : ℝ, n ≤ a → κ.real (rectangle (Icc a (a + (n + 1))) S) * (1 + n * exp (-n)) ≤ y) :
    κ.real (rectangle (Icc n (n + n)) S') ≤ y := by
  by_contra! lt
  have n0 : (0 : ℝ) < n := by positivity
  have away (i : ℕ) := isAway_Icc closed' (show (0 : ℝ) < n + i by positivity) (n + i + 1)
  have each (i : ℕ) : κ.real (rectangle (Icc (n + i) (n + i + 1)) S') ≤ y / n := by
    have i0 := i.cast_nonneg (α := ℝ)
    have := (h.min_le_measure (R := n) (isAway_Icc closed (by positivity) _) ((away i).inter (isClosed_localSet κ))
      ((isAway_Icc closed' n0 (n + n)).inter (isClosed_localSet κ)) (by positivity) (fun _ m => m.1.1.1)
      fun φ ⟨⟨⟨a, b⟩, c⟩, hφ⟩ ψ ⟨⟨⟨d, e⟩, f⟩, hψ⟩ => ⟨⟨by dsimp; linarith, by dsimp; linarith⟩,
        mul φ hφ ψ hψ (by linarith) (by linarith) c f⟩).trans (le (n + n + i) (by linarith))
    simpa [lt.not_ge, le_div_iff₀ n0, exp_neg] using this
  have cover : rectangle (Icc n (n + n)) S' ⊆ ⋃ i ∈ Finset.range n, rectangle (Icc (n + i : ℝ) (n + i + 1)) S' := by
    rintro φ ⟨⟨a, b⟩, c⟩
    obtain e | b := b.eq_or_lt
    · exact mem_iUnion₂.2 ⟨n - 1, by simpa, by rw [Nat.cast_pred pos]; constructor <;> linarith, c⟩
    · exact mem_iUnion₂.2 ⟨⌊φ.u - n⌋₊, Finset.mem_range.2 ((Nat.floor_lt' pos.ne').2 (by linarith)),
        ⟨by linarith [Nat.floor_le (sub_nonneg.2 a)], by linarith [Nat.lt_floor_add_one (φ.u - n)]⟩, c⟩
  refine lt.not_ge ((measureReal_mono cover (measure_biUnion_ne_top (Finset.finite_toSet _)
    fun i _ => h.ne_top_of_isAway (away i))).trans ?_)
  grw [measureReal_biUnion_finset_le, Finset.sum_le_card_nsmul _ _ _ fun i _ => each i]
  simp [mul_div_cancel₀ _ n0.ne']

end FontaineMazurTheory.Local.Groups
