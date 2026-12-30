import Gln.GaussianModel.QuaternionForms.Walls.Concave.IntersectionNumbers

noncomputable section
namespace QuaternionForms
open Walls Walls.Concave Walls.Brackets Variety Set Function Filter Topology MeasureTheory
open scoped ENNReal NNReal

variable {B R ι : Type} [NRing B] [NRing R] [Fintype ι] {Z : Variety B R ι} {y : Pt B} [y.IsAnchored]

namespace Walls.Concave
variable [Unique ι] {φ f g : Z.space y → ℝ}

theorem inter_continuous (k : Carries (Z.coords y) φ f) (p : (setup Z y).Proper default g) (c : Continuous g) :
    Z.inter y (φ * g) {.hess f} = -∫ x, f x ∂realZeros Z y fun _ => g := by
  classical
  obtain ⟨μ, L⟩ := (isZeros (Z := Z) (y := y)).exists_lims
  have W := (hasWalls L).1
  have p : ∀ i, (setup Z y).Proper i g := Unique.forall_iff.2 p
  have one {x} (i : x ∈ core (Z.coords y) f) : φ x = 1 := not_not.1 (mt k.zero i)
  have s : core (Z.coords y) f ⊆ tsupport φ := fun x i => subset_closure (by simp [one i])
  have t := (testOn_self k.1).mul c.continuousOn
  have C {F} (z : core (Z.coords y) F ⊆ core (Z.coords y) f) := k.compact.of_isClosed_subset isClosed_core (z.trans s)
  have T {F} (D : ∀ x, DiffAt (Z.coords y) F x) (z : core (Z.coords y) F ⊆ core (Z.coords y) f) : IsCompactlySupportedIn univ F :=
    ⟨continuous_iff_continuousAt.2 fun x => (D x).continuousAt, (C z).of_isClosed_subset isClosed_closure tsupport_subset_core, subset_univ _⟩
  have := (isZeros (Z := Z) (y := y)).finite
  rw [← (isInter_of_brackets (hasWalls L) (isBrackets W)).unique (c := {.hess f}) (tests_singleton_iff.2 ⟨fun x m => by exact k.smooth x (t.2 m), t.1⟩)]
  refine cut_induction (fun x => diffAt ((em (x ∈ core _ f)).elim (fun i => k.smooth x (s i)) fun i => smoothAt_const.congr (not_not.1 i))) (C le_rfl)
    (fun F => bracket _ (fun c => (μ c).restrict (concaveSet (Z.coords y) c)) (φ * g) (.hess F ::ₘ 0) = -∫ x, F x ∂realZeros Z y fun _ => g) ?_
    (fun F G D E z w e h => ?_) fun x _ => .of_forall fun U m => ?_
  · exact (bracket_affine W t (by simp) fun _ _ => affineAt_const).trans (by simp)
  · rw [bracket_add W t (by simp) (fun x _ => D x) fun x _ => E x, e, h, integral_add' (T D z).integrable (T E w).integrable, neg_add]
  obtain ⟨K, m, KU, cK, -⟩ := exists_box m
  obtain ⟨M, m, MK, cM, -⟩ := exists_box (inside_mem m)
  refine ⟨_, inside_mem m, fun F D ⟨l, l₁, l₂⟩ z u => ?_⟩
  have MU := MK.trans (inside_mono KU)
  have FM := u.trans inside_subset
  have v := t.indicator cM.measurableSet
  have w := t.indicator cM.measurableSet.compl
  rw [← indicator_self_add_compl M (φ * g), apply_add (bracket_measure W (c := .hess F ::ₘ 0) (by simp [Fits, D])) v w,
    bracket_affine W (f := F) (testOn_self w.1) (by simp) fun y m => (affineAt_const (r := 0)).congr (not_not.1 fun n =>
      (closure_compl (s := M)).subset (closure_mono support_indicator_subset m) (mem_interior_iff_mem_nhds.2 (nhds_le_boxes (u n)))), add_zero]
  have v : TestOn M (M.indicator (φ * g)) := ⟨v.1, closure_minimal support_indicator_subset cM.isClosed⟩
  have r {l} (a : Tented (Z.coords y) U l) : M ⊆ concaveSet (Z.coords y) (l ::ₘ 0) := fun x m => by simpa [concaveSet] using concaveAt_of_tented a (MU m)
  have e y (n : y ∉ core (Z.coords _) F) : F + l =ᶠ[boxes (Z.coords _) y] l := by simpa using EventuallyEq.add (f' := l) (not_not.1 n) .rfl
  have J (ν : Measure (Z.space y)) : ∫ x in core (Z.coords y) F, M.indicator (φ * g) x ∂ν = ∫ x in core (Z.coords y) F, g x ∂ν :=
    setIntegral_congr_fun (C z).measurableSet fun x m => by simp [FM m, one (z m)]
  refine (bracket_eq_sub W (m := 0) v (by simp [concaveSet]) fun x m => ⟨concaveAt_of_tented l₁ (MU m), concaveAt_of_tented l₂ (MU m)⟩).trans ?_
  rw [← neg_sub, pair, pair, integral_sub_eq (C z).measurableSet (restrict_congr W (C z).measurableSet.compl e) (integrable W (v.mono (r l₂)))
    (integrable W (v.mono (r l₁))), J, J, Measure.restrict_restrict_of_subset (FM.trans (r l₁)), Measure.restrict_restrict_of_subset (FM.trans (r l₂)),
    ← L.reciprocity isZeros cK KU (C z) (FM.trans MK) l₂ l₁ (by simp) (fun i => ⟨_, Setup.approx_const (p i)⟩) c.continuousOn e, ← L.eq isZeros p inner_zerosOn,
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x n => sub_eq_zero.2 ((mem_of_mem_boxes (e x n) :))]
  simp

theorem tendsto_zeros {n ψ} {χ : ℕ → Pt R → ℝ≥0∞} (p : Z.Proper y default n ψ) (q : ∀ j, Z.Proper y default n (χ j))
    (m : ∀ x ∈ Z.space y, Monotone (χ · x) ∧ Tendsto (χ · x) atTop (𝓝 (ψ x))) (c : Continuous f) (k : HasCompactSupport f) :
    Tendsto (fun j => ∫ x, f x ∂Z.zerosOn y fun _ => χ j) atTop (𝓝 (∫ x, f x ∂Z.zerosOn y fun _ => ψ)) := by
  classical
  have comm {m n ψ χ} (p : Z.Proper y default m ψ) (q : Z.Proper y default n χ) := reciprocity (n := 0) (ψ := 0) (fun j n => (n (Unique.eq_default j)).elim) p q
  simp only [update_eq_const_of_subsingleton, const_def.symm] at comm
  have T {A} (a : (setup Z y).Proper default A) : Tendsto (fun j => ∫ x, A x ∂Z.zerosOn y fun _ => χ j) atTop (𝓝 (∫ x, A x ∂Z.zerosOn y fun _ => ψ)) := by
    have fin := ((setup Z y).integrable (μ := Z.zerosOn y fun _ => ψ) ((setup Z y).pot a)).lintegral_lt_top.ne
    obtain ⟨α, _, l, a⟩ := a
    simp only [← l.eq, lintegral_zerosOn] at fin
    simp only [l.integral a.isPot]
    refine (ENNReal.tendsto_toReal fin).comp ?_
    simp only [comm a p, fun j => comm a (q j)]
    exact lintegral_tendsto_of_tendsto_of_monotone (fun j => (q j).isPot.aemeasurable ae_mem_space) (ae_mem_space.mono fun x n => (m x n).1)
      (ae_mem_space.mono fun x n => (m x n).2)
  obtain ⟨L, l, -, s, -⟩ := exists_between (H := Z.coords y) (U := univ) k fun _ _ => univ_mem
  refine Metric.tendsto_nhds.2 fun ε e => ?_
  obtain ⟨η, pos, small⟩ := exists_pos_mul_lt (show 0 < ε / 3 by positivity) (n : ℝ)
  obtain ⟨A, A', P, d⟩ := (setup Z y).exists_near default ⟨c, k, s⟩ l pos
  have D {ψ} (p : Z.Proper y default n ψ) := abs_le.1 <| (d (Z.zerosOn y fun _ => ψ)).trans <| mul_le_mul_of_nonneg_left (c := (n : ℝ))
    (ENNReal.toReal_le_coe_of_le_coe (a := Z.zerosOn y (fun _ => ψ) L) <| by
      rw [zerosOn_apply]
      exact (measure_mono (subset_univ _)).trans (by simp [zeros_univ (n := fun _ => n) (ψ := fun _ => ψ) (Unique.forall_iff.2 p)])) pos.le
  simp only [integral_sub ((setup Z y).integrable ((setup Z y).pot P.1)) ((setup Z y).integrable ((setup Z y).pot P.2))] at D
  filter_upwards [Metric.tendsto_nhds.1 ((T P.1).sub (T P.2)) (ε / 3) (by positivity)] with j h
  rw [Real.dist_eq, abs_lt] at h ⊢
  constructor <;> linarith [h.1, h.2, (D p).1, (D p).2, (D (q j)).1, (D (q j)).2]

omit [Unique ι] [y.IsAnchored] in
theorem exists_rising {i n ψ} (p : Z.Proper y i n ψ) : ∃ (χ : ℕ → Pt R → ℝ≥0∞) (g : ℕ → Z.space y → ℝ),
    (∀ j, Z.Proper y i n (χ j) ∧ Lifts (χ j) (g j) ∧ Continuous (g j)) ∧ ∀ x ∈ Z.space y, Monotone (χ · x) ∧ Tendsto (χ · x) atTop (𝓝 (ψ x)) := by
  obtain ⟨p, ε, q, u, a, e⟩ := p
  obtain ⟨w, c, m⟩ := a (ε / 2 : ℝ≥0) (by positivity)
  choose C b using fun j => (c j).bounded
  refine ⟨fun j x => min (n * Z.depth i x) ((ε / 2 : ℝ≥0) + .ofReal (w j x)), _, fun j => ⟨by exact isProper_min_add p (half_pos q) (c j).isPot,
    lifts_of_le (C := ε / 2 + (C j).toNNReal) fun x => min_le_of_right_le (add_le_add le_rfl (ENNReal.ofReal_le_ofReal (b j x x.2))), ?_⟩, fun x n => ?_⟩
  · exact ENNReal.continuousOn_toReal.comp_continuous (((ENNReal.continuous_const_mul (by simp)).comp (by fun_prop)).min
      (continuous_const.add (ENNReal.continuous_ofReal.comp (c j).continuousOn.domRestrict))) fun x => by simp [ENNReal.div_eq_top]
  have mono := ENNReal.ofReal_mono.comp (m x n).1
  refine ⟨monotone_const.min (monotone_const.add mono), ?_⟩
  convert tendsto_const_nhds.min (tendsto_const_nhds.add (tendsto_atTop_iSup mono)) using 2
  · rfl
  simp only [comp_apply, (m x n).2, e x n, ENNReal.ofReal_coe_nnreal]
  rw [add_comm (u x), ← add_assoc, ← ENNReal.coe_add, add_halves]

end Walls.Concave

theorem Variety.inter_proper [Unique ι] {φ f : Z.space y → ℝ} {n r : ℝ≥0} {ψ} (k : Carries (Z.coords y) φ f) (p : Z.Proper y default n ψ)
    (b : ∀ x ∈ tsupport φ, ψ x ≤ r) : Z.inter y (fun x => φ x * (ψ x).toReal) {.hess f} = -∫ x, f x ∂Z.zerosOn y fun _ => ψ := by
  obtain ⟨χ, g, q, m⟩ := exists_rising p
  obtain ⟨C, c⟩ := k.bounded
  have comp := k.isTest_right.compact
  have cont : Continuous f := continuous_of_tsupport fun x m => (k.smooth x (k.tsupport_subset m)).continuousAt
  refine tendsto_nhds_unique ((((Z.isInter y).measure {.hess f}).mono (V := tsupport φ) fun x m => by simpa using k.smooth x m).tendsto
    (t := fun j => φ * g j) (r := C * r) k.compact (fun j => k.measurable.mul (q j).2.2.measurable) (fun j => tsupport_mul_subset_left) (fun j x => ?_) fun x => ?_)
    ((tendsto_zeros p (fun j => (q j).1) m cont comp).neg.congr fun j => ?_)
  · have := (abs_nonneg _).trans (c x)
    by_cases n : x ∈ tsupport φ
    · have l : g j x ≤ r := (q j).2.1.toReal x ▸ ENNReal.toReal_le_coe_of_le_coe (((m x x.2).1.ge_of_tendsto (m x x.2).2 j).trans (b x n))
      grw [Pi.mul_apply, abs_mul, c x, abs_of_nonneg ((q j).2.1.1 x), l]
    · simpa [image_eq_zero_of_notMem_tsupport n] using mul_nonneg this r.2
  · by_cases n : x ∈ tsupport φ
    · simp only [Pi.mul_apply, ← (q _).2.1.toReal]
      exact ((ENNReal.tendsto_toReal (ne_top_of_le_ne_top (by simp) (b x n))).comp (m x x.2).2).const_mul _
    · simp [image_eq_zero_of_notMem_tsupport n]
  · rw [inter_continuous k ⟨_, _, (q j).2.1, (q j).1⟩ (q j).2.2, realZeros_eq fun _ => (q j).2.1]

end QuaternionForms
