import Gln.Reciprocity.FontaineMazur.Cover.FarFibre.Defs
import Gln.Reciprocity.FontaineMazur.Ground.Lattice.ChartExists
import Gln.Reciprocity.FontaineMazur.Cover.FarFibre.PointDepth

noncomputable section

open MeasureTheory Real Set Filter Topology

namespace FontaineMazurTheory

open Cover

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {P : PrimeDepths Λ} {law : FrobeniusLaw K}
  {D F : Pt K → ℝ} {θ θ' : ℝ}

namespace Scales

variable (X : Scales ℕ) (V : Places P law)

omit [SheetGroup K] in
theorem frequency_point (n : ℕ) : (X.point n : Pt K).freq = X.factor n := exp_log (X.factor_pos n)

theorem tendsto_log_factor [h : X.IsFar] : Tendsto (fun n => log (X.factor n)) X.filter atTop :=
  tendsto_log_atTop.comp h.tendsto

abbrev ballDepth (y : Pt K) (θ : ℝ) : X.farDepths Λ := θ • X.farDepth V ((Metric.ball y θ).indicator 1)

variable [law.Along X]

theorem exists_isFarChart : ∃ C, X.IsFarChart V C :=
  (X.farDepthLimit Λ).exists_chart (fun n => V.isLatticeMap_depthAt (X.point n)) fun D hD hs =>
    (FrobeniusLaw.Along.tendsto (law := law) D hD hs).congr fun n => by
      rw [V.size_depthAt hD hs, frequency_point, mul_div_cancel_left₀ _ (X.factor_ne n)]

theorem farDepth_eq_choose : X.farDepth V = (X.exists_isFarChart V).choose := funext fun _ => dif_pos _

def farChart : Chart (X.farDepths Λ) (volume : Measure (Pt K)) where
  toFun := X.farDepth V
  map_add := by rw [farDepth_eq_choose]; exact Chart.map_add _
  map_smul := by rw [farDepth_eq_choose]; exact Chart.map_smul _
  map_inf := by rw [farDepth_eq_choose]; exact Chart.map_inf _
  size_eq := by rw [farDepth_eq_choose]; exact Chart.size_eq _

@[simp] theorem farChart_apply (D : Pt K → ℝ) : X.farChart V D = X.farDepth V D := rfl

theorem lim_farDepth (hD : Continuous D) (hs : HasCompactSupport D) :
    (X.farDepthLimit Λ).Lim (fun n => V.depthAt D (X.point n)) (X.farDepth V D) := by
  rw [farDepth_eq_choose]; exact (X.exists_isFarChart V).choose_spec D hD hs

theorem size_farDepth (hD : Integrable D) : size (X.farDepth V D) = deg D := (X.farChart V).size_eq hD

theorem farDepth_nonneg (hD : IsDivisor D) : 0 ≤ X.farDepth V D := (X.farChart V).nonneg hD.integrable hD.nonneg

theorem farDepth_mono (hD : Integrable D) (hF : Integrable F) (le : D ≤ F) : X.farDepth V D ≤ X.farDepth V F :=
  (X.farChart V).mono hD hF le

@[simp] theorem farDepth_zero : X.farDepth V 0 = 0 := (X.farChart V).map_zero

theorem farDepth_add (hD : Integrable D) (hF : Integrable F) :
    X.farDepth V (D + F) = X.farDepth V D + X.farDepth V F := (X.farChart V).map_add hD hF

theorem farDepth_sub (hD : Integrable D) (hF : Integrable F) :
    X.farDepth V (D - F) = X.farDepth V D - X.farDepth V F := (X.farChart V).map_sub hD hF

theorem farDepth_smul (a : ℝ) (hD : Integrable D) : X.farDepth V (a • D) = a • X.farDepth V D :=
  (X.farChart V).map_smul a hD

theorem farDepth_inf (hD : Integrable D) (hF : Integrable F) :
    X.farDepth V (D ⊓ F) = X.farDepth V D ⊓ X.farDepth V F := (X.farChart V).map_inf hD hF

theorem farDepth_sup (hD : Integrable D) (hF : Integrable F) :
    X.farDepth V (D ⊔ F) = X.farDepth V D ⊔ X.farDepth V F := (X.farChart V).map_sup hD hF

theorem farDepth_sum {ι : Type*} {s : Finset ι} {D : ι → Pt K → ℝ} (hD : ∀ i ∈ s, Integrable (D i)) :
    X.farDepth V (∑ i ∈ s, D i) = ∑ i ∈ s, X.farDepth V (D i) := (X.farChart V).map_sum hD

theorem norm_farDepth_sub (hD : Integrable D) (hF : Integrable F) :
    ‖X.farDepth V D - X.farDepth V F‖ = ∫ x, |D x - F x| := (X.farChart V).norm_sub_eq hD hF

theorem _root_.FontaineMazurTheory.Cover.isDivisor_ballIndicator (y : Pt K) (r : ℝ) : IsDivisor ((Metric.ball y r).indicator 1) :=
  ⟨indicator_nonneg fun _ _ => zero_le_one,
    (integrableOn_const measure_ball_lt_top.ne).integrable_indicator measurableSet_ball⟩

theorem size_ballDepth (y : Pt K) (θ : ℝ) : size (X.ballDepth V y θ) = θ * volume.real (Metric.ball y θ) := by
  rw [size_smul, X.size_farDepth V (isDivisor_ballIndicator y θ).integrable, deg, integral_indicator_one measurableSet_ball]

theorem ballDepth_pos (y : Pt K) (pos : 0 < θ) : 0 < X.ballDepth V y θ :=
  Depth.pos_of_size_pos (smul_nonneg pos.le (X.farDepth_nonneg V (isDivisor_ballIndicator y θ))) <| by
    rw [size_ballDepth]
    exact mul_pos pos (ENNReal.toReal_pos (Metric.measure_ball_pos _ _ pos).ne' measure_ball_lt_top.ne)

theorem ballDepth_mono (y : Pt K) (nonneg : 0 ≤ θ) (le : θ ≤ θ') : X.ballDepth V y θ ≤ X.ballDepth V y θ' :=
  smul_le_smul le (X.farDepth_mono V (isDivisor_ballIndicator y θ).integrable (isDivisor_ballIndicator y θ').integrable
    (indicator_le_indicator_of_subset (Metric.ball_subset_ball le) zero_le_one)) nonneg
    (X.farDepth_nonneg V (isDivisor_ballIndicator y θ'))

theorem farDepth_le_ballDepth {y : Pt K} (hD : Integrable D) (le : ∀ x, D x ≤ θ) (near : ∀ x, D x ≠ 0 → dist x y < θ) :
    X.farDepth V D ≤ X.ballDepth V y θ := by
  have int := (isDivisor_ballIndicator y θ).integrable
  rw [ballDepth, ← X.farDepth_smul V θ int]
  refine X.farDepth_mono V hD (int.smul θ) fun x => ?_
  by_cases h : dist x y < θ
  · simpa [h] using le x
  · simp [h, not_not.1 (mt (near x) h)]

theorem farDepth_mem {I : Set (X.farDepths Λ)} (hI : Depth.IsClosedIdeal I) (hD : Integrable D) (lsc : LowerSemicontinuous D)
    (mem : ∀ F, IsBump F → (∀ y, 0 < F y → F y ≤ D y) → X.farDepth V F ∈ I) : X.farDepth V D ∈ I := by
  refine (X.farChart V).mem_of_local hI hD fun x a pos lt => ?_
  obtain ⟨r, hr, ball⟩ := Metric.eventually_nhds_iff_ball.1 (lsc x a lt)
  obtain ⟨g, one, zero, cpt, range⟩ := exists_continuous_one_zero_of_isCompact (isCompact_closedBall x (r / 2))
    (Metric.isOpen_ball (x := x) (ε := r)).isClosed_compl
    (disjoint_compl_right_iff_subset.2 (Metric.closedBall_subset_ball (half_lt_self hr)))
  have bump : IsBump (a • ⇑g) := IsBump.smul ⟨fun y => (range y).1, g.continuous, cpt⟩ pos.le
  refine ⟨_, bump.integrable, mem _ bump fun y hy => ?_, ?_⟩
  · exact (mul_le_of_le_one_right pos.le (range y).2).trans
      (le_of_lt (ball y (by_contra fun no => by simp [zero no] at hy)))
  · filter_upwards [Metric.closedBall_mem_nhds x (half_pos hr)] with y hy
    simp [one hy]

end Scales

end FontaineMazurTheory
