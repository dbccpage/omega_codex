import Gln.GaussianModel.RankTwo.Congruence.Rows.Defs
import Gln.GaussianModel.RankTwo.Lattices.HorocycleMeans
import Gln.GaussianModel.RankTwo.Lattices.SiegelFormula

noncomputable section
namespace RankTwoForms.Congruence.Rows
open Lattices Filter Topology MeasureTheory Finset
open scoped MatrixGroups
export Lattices (Lat)

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {p : RayPrime} {R C η η' : ℝ} {Λ : Lat} {g h : G} {f f' : G → ℝ} {𝒰 : Ultrafilter ℝ}

theorem bijOn_mark (R : ℝ) (Λ : Lat) : Set.BijOn mark {g ∈ box 0 R 1 | (g : Lat) = Λ} (marks Λ ∩ markBall 0 R) := by
  refine ⟨fun g m => ⟨⟨g, m.2, rfl⟩, m.1.1⟩, fun g a h b e => ?_, ?_⟩
  · have k := eq_mul_slide e
    obtain ⟨⟨n, _⟩, (l : toAdele n = _)⟩ := (width_one.mem _).1 (eq_inv_mul_of_mul_eq k ▸ QuotientGroup.eq.1 (a.2.trans b.2.symm))
    obtain rfl : n = 0 := (Adele.floor_eq_iff (x := angle h).2 (by simpa [l] using a.1.2)).symm.trans (Adele.floor_eq_iff.2 (by simpa using b.1.2))
    simpa [← l] using k
  · rintro _ ⟨⟨g, e, rfl⟩, r⟩
    exact ⟨g * slide (toAdele (-Adele.floor (angle g))), ⟨⟨by simpa using r,
      by simpa [angle_mul_slide, sub_eq_add_neg] using Adele.sub_floor_mem (angle g)⟩, by rwa [mk_mul_slide]⟩, by simp⟩
theorem markBall_subset (R : ℝ) : markBall 0 R ⊆ Metric.closedBall 0 (max R 1) := fun _ m =>
  ((mem_markBall (le_max_right ..)).1 ⟨m.1, fun v => le_max_of_le_left (m.2 v)⟩).2
theorem coe_line : (line R Λ : Set G) = {g ∈ box 0 R 1 | (g : Lat) = Λ} := by
  simp [line, (bijOn_mark R Λ).finite_iff_finite.2 ((finite_marks ..).subset (Set.inter_subset_inter_right _ (markBall_subset R)))]
theorem mem_line : g ∈ line R Λ ↔ g ∈ box 0 R 1 ∧ (g : Lat) = Λ := Set.ext_iff.1 coe_line g

theorem mem_row : h ∈ row p R g ↔ h ∈ line R g ∧ neighbour p h = neighbour p g := by simp [row]

theorem row_subset : row p R g ⊆ line R g := fun _ m => (mem_row.1 m).1

theorem mem_row_self (m : g ∈ box 0 R 1) : g ∈ row p R g := by simp [mem_row, mem_line, m]

theorem row_eq (m : h ∈ row p R g) : row p R h = row p R g := by
  obtain ⟨a, b⟩ := mem_row.1 m
  ext; simp only [mem_row, b, (mem_line.1 a).2]

theorem ae_box (R : ℝ) : ∀ᵐ g ∂marked R, g ∈ box 0 R 1 := ProbabilityTheory.ae_cond_mem measurableSet_box

theorem card_line_le : ∃ C > 0, ∀ Λ, ∀ R ≥ (1 : ℝ), #(line R Λ) ≤ C * altitude Λ ^ fldDeg * R ^ (2 * fldDeg) := by
  obtain ⟨C, z, h⟩ := card_marks_le
  refine ⟨2 * C, by positivity, fun Λ R r => ?_⟩
  have a : 1 ≤ altitude Λ ^ fldDeg := one_le_pow₀ (one_le_two.trans (two_le_altitude Λ))
  have k := Set.ncard_le_ncard (Set.inter_subset_inter_right (marks Λ) (markBall_subset R)) (finite_marks ..)
  grw [← Set.ncard_coe_finset, coe_line, (bijOn_mark R Λ).ncard_eq, k, max_eq_left r, h Λ R r, mul_pow, pow_le_pow_right₀ r (show fldDeg ≤ 2 * fldDeg by lia)]
  nlinarith [show 0 ≤ C * R ^ (2 * fldDeg) by positivity]

@[fun_prop] theorem measurable_neighbour (p) : Measurable (neighbour p) := by unfold neighbour; fun_prop

instance : MeasurableSpace Fld := ⊤
instance : Countable Fld := Finsupp.Countable.of_moduleFinite (R := ℚ)
@[fun_prop] theorem measurable_slope : Measurable slope := measurable_coord fun γ => (γ 0 1 : Fld) / (γ 1 1 : Fld)
theorem measurable_cases {α : Type*} [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α] {c : X → α} (F : α → X → Y) (m : Measurable c)
    (k : ∀ a, Measurable (F a)) : Measurable fun x => F (c x) x :=
  (measurable_from_prod_countable_right (f := fun z : α × X => F z.1 z.2) k).comp (m.prodMk measurable_id)

open Classical in
theorem measurable_of_line {Λ : X → Lat} (F : X → Finset G → Y) (m : Measurable Λ)
    (k : ∀ T : Finset IntMat, Measurable fun x => F x (T.image fun γ => basis (Λ x) * ofInt γ)) : Measurable fun x => F x (line R (Λ x)) := by
  have e Λ : ((line R Λ).image coord).image (basis Λ * ofInt ·) = line R Λ :=
    image_image.trans ((image_congr fun g m => by simp [← (mem_line.1 m).2]).trans image_id)
  have i Λ γ : γ ∈ (line R Λ).image coord ↔ basis Λ * ofInt γ ∈ box 0 R 1 := by
    simp only [mem_image, mem_line]
    exact ⟨by rintro ⟨g, ⟨b, rfl⟩, rfl⟩; simpa, fun b => ⟨_, ⟨b, by simp⟩, by simp⟩⟩
  simpa only [e] using measurable_cases (c := fun x => (line R (Λ x)).image coord) _
    (measurable_finset_iff.2 fun γ => by simp only [i]; exact measurableSet_box.mem.comp (by fun_prop)) k

theorem measurable_sum_line {Λ : X → Lat} {F : X → G → ℝ} (m : Measurable Λ) (k : Measurable fun z : X × G => F z.1 z.2) :
    Measurable fun x => ∑ g ∈ line R (Λ x), F x g := by
  classical
  refine measurable_of_line (fun x T => ∑ g ∈ T, F x g) m fun T => ?_
  have e x := sum_image (f := F x) (s := T) (g := (basis (Λ x) * ofInt ·)) ((mul_right_injective _).comp ofInt_injective).injOn
  simp only [e]
  exact measurable_sum _ fun γ _ => k.comp (f := fun x => (x, basis (Λ x) * ofInt γ)) (by fun_prop)

theorem measurable_sum_row {g : X → G} {F : X → G → ℝ} (m : Measurable g) (k : Measurable fun z : X × G => F z.1 z.2) :
    Measurable fun x => ∑ h ∈ row p R (g x), F x h := by
  simp only [row, sum_filter]
  exact measurable_sum_line (by fun_prop) (.ite (measurableSet_eq_fun (by fun_prop) (by fun_prop)) k measurable_const)

theorem measurable_card_line (R) : Measurable fun Λ => (#(line R Λ) : ℝ) := by
  simpa using measurable_sum_line (R := R) (F := fun _ _ => 1) measurable_id measurable_const

theorem measurable_card_row (p R) : Measurable fun g => (#(row p R g) : ℝ) := by
  simpa using measurable_sum_row (p := p) (R := R) (F := fun _ _ => 1) measurable_id measurable_const

def pointMass (R : ℝ) : ℝ := (covol Γ).toReal / (ballVol * R ^ (2 * fldDeg))
theorem pointMass_nonneg (R) : 0 ≤ pointMass R := by have := ballVol_pos; rw [pointMass, pow_mul]; positivity
theorem marked_eq_zero (r : R ≤ 0) : marked R = 0 := by
  have : volume (markBall 0 R) = 0 := measure_mono_null (t := markBall 0 0) (fun _ m => ⟨m.1, fun v => (m.2 v).trans r⟩)
    (by simp [volume_markBall le_rfl, fldDeg_pos.ne'])
  simp [boxLaw_eq, ProbabilityTheory.cond_eq_zero_of_meas_eq_zero this]
theorem integral_marked (r : 0 < R) (i : Integrable f (marked R)) :
    Integrable (fun Λ => ∑ g ∈ line R Λ, f g) ∧ ∫ g, f g ∂marked R = pointMass R * ∫ Λ, ∑ g ∈ line R Λ, f g := by
  have e : fold Γ ((box 0 R 1).indicator f) = fun Λ => ∑ g ∈ line R Λ, f g := funext fun Λ => by
    rw [sum_eq_tsum_indicator, ← ((mul_right_injective Λ.out).comp Γ.subtype_injective).tsum_eq]
    · classical simp [Lattices.fold, Set.indicator_apply, mem_line]
    · exact Set.support_indicator_subset.trans fun g m => ⟨⟨Λ.out⁻¹ * g, QuotientGroup.eq.1 (by simp [mem_line.1 m])⟩, by simp⟩
  have b := ballVol_pos
  have := integral_fold Γ ((integrable_indicator_iff measurableSet_box).2 ((integrable_smul_measure (by simp [volume_box r zero_le_one])
    (by simp [volume_box r zero_le_one]; positivity)).1 i))
  rw [e] at this
  refine ⟨this.1, ?_⟩
  rw [marked, boxLaw, ProbabilityTheory.cond, integral_smul_measure, ← integral_indicator measurableSet_box, ← this.2, volume_box r, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (by positivity), pointMass, smul_eq_mul, smul_eq_mul]
  ring

theorem integrable_marked (R : ℝ) (f : G → ℝ) (m : Measurable f := by fun_prop) (b : Bdd f := by fun_prop) : Integrable f (marked R) :=
  b.integrable m.aestronglyMeasurable

theorem integral_le_of_lines (l : ∀ Λ, ∑ g ∈ line R Λ, f g ≤ ∑ g ∈ line R Λ, f' g) (i : Integrable f (marked R) := by exact integrable_marked _ _)
    (i' : Integrable f' (marked R) := by exact integrable_marked _ _) : ∫ g, f g ∂marked R ≤ ∫ g, f' g ∂marked R := by
  obtain r | r := le_or_gt R 0
  · simp [marked_eq_zero r]
  obtain ⟨⟨a, b⟩, c, d⟩ := And.intro (integral_marked r i) (integral_marked r i')
  rw [b, d]
  exact mul_le_mul_of_nonneg_left (integral_mono a c l) (pointMass_nonneg R)

def lineMean (R : ℝ) (f : G → ℝ) (Λ : Lat) : ℝ := (∑ g ∈ line R Λ, f g) / #(line R Λ)

def rowMean (p : RayPrime) (R : ℝ) (f : G → ℝ) (g : G) : ℝ := (∑ h ∈ row p R g, f h) / #(row p R g)

@[fun_prop] theorem measurable_lineMean (m : Measurable f) : Measurable (lineMean R f) :=
  (measurable_sum_line measurable_id (m.comp measurable_snd)).div (measurable_card_line R)
@[fun_prop] theorem measurable_rowMean (m : Measurable f) : Measurable (rowMean p R f) :=
  (measurable_sum_row measurable_id (m.comp measurable_snd)).div (measurable_card_row p R)
theorem abs_sum_div_le {α : Type*} [Nonempty α] {f : α → ℝ} (b : ∀ g, |f g| ≤ C) (T : Finset α) : |(∑ g ∈ T, f g) / #T| ≤ C := by
  rw [abs_div, Nat.abs_cast]
  exact div_le_of_le_mul₀ (by simp) ((abs_nonneg _).trans (b Classical.ofNonempty)) (by simpa [mul_comm] using norm_sum_le_of_le T (f := f) fun g _ => b g)
theorem abs_lineMean_le (b : ∀ g, |f g| ≤ C) (Λ) : |lineMean R f Λ| ≤ C := abs_sum_div_le b _
theorem abs_rowMean_le (b : ∀ g, |f g| ≤ C) (g) : |rowMean p R f g| ≤ C := abs_sum_div_le b _
@[fun_prop] theorem bdd_lineMean (b : Bdd f) : Bdd (lineMean R f) := b.imp fun _ => abs_lineMean_le
@[fun_prop] theorem bdd_rowMean (b : Bdd f) : Bdd (rowMean p R f) := b.imp fun _ => abs_rowMean_le

theorem sum_of_mean {T : Finset G} (e : ∀ g ∈ T, f' g = (∑ h ∈ T, f h) / #T) : ∑ g ∈ T, f' g = ∑ g ∈ T, f g := by
  rw [sum_congr rfl e, sum_const, ← expect_eq_sum_div_card, card_smul_expect]

theorem sum_lineMean (R f Λ) : ∑ g ∈ line R Λ, lineMean R f g = ∑ g ∈ line R Λ, f g :=
  sum_of_mean fun g m => by rw [(mem_line.1 m).2, lineMean]

theorem sum_le_of_rows (l : ∀ g ∈ line R Λ, ∑ h ∈ row p R g, f h ≤ ∑ h ∈ row p R g, f' h) : ∑ g ∈ line R Λ, f g ≤ ∑ g ∈ line R Λ, f' g := by
  classical
  have e (f : G → ℝ) := sum_fiberwise_of_maps_to (fun _ => mem_image_of_mem (s := line R Λ) (neighbour p)) f
  rw [← e f, ← e f']
  exact sum_le_sum (forall_mem_image.2 fun g m => by simpa [row, (mem_line.1 m).2] using l g m)

theorem sum_rowMean (p R f Λ) : ∑ g ∈ line R Λ, rowMean p R f g = ∑ g ∈ line R Λ, f g :=
  have e g : ∑ h ∈ row p R g, rowMean p R f h = ∑ h ∈ row p R g, f h := sum_of_mean fun h m => by rw [rowMean, row_eq m]
  (sum_le_of_rows fun g _ => (e g).le).antisymm (sum_le_of_rows fun g _ => (e g).ge)

theorem integral_lineMean (m : Measurable f := by fun_prop) (b : Bdd f := by fun_prop) : ∫ g, lineMean R f g ∂marked R = ∫ g, f g ∂marked R :=
  (integral_le_of_lines fun _ => (sum_lineMean ..).le).antisymm (integral_le_of_lines fun _ => (sum_lineMean ..).ge)
theorem integral_rowMean (m : Measurable f := by fun_prop) (b : Bdd f := by fun_prop) : ∫ g, rowMean p R f g ∂marked R = ∫ g, f g ∂marked R :=
  (integral_le_of_lines fun _ => (sum_rowMean ..).le).antisymm (integral_le_of_lines fun _ => (sum_rowMean ..).ge)

theorem integral_lattice (r : 0 < R) (φ : Lat → ℝ) (m : Measurable φ := by fun_prop) (b : Bdd φ := by fun_prop) :
    ∫ g, φ g ∂marked R = ∫ Λ, pointMass R * #(line R Λ) * φ Λ := by
  rw [(integral_marked r (integrable_marked R (φ ·))).2, ← integral_const_mul]
  congr with Λ
  rw [sum_congr rfl fun g m => congrArg φ (mem_line.1 m).2]; simp [mul_assoc]

theorem pointMass_mul_le : ∃ C, ∀ R ≥ 1, ∀ Λ, pointMass R * #(line R Λ) ≤ C * altitude Λ ^ fldDeg := by
  obtain ⟨C, -, h⟩ := card_line_le
  refine ⟨(covol Γ).toReal / ballVol * C, fun R r Λ => ?_⟩
  have := ballVol_pos
  grw [pointMass, h Λ R r]; apply le_of_eq; field_simp

theorem mean_eq (f : G → ℝ) (m : Measurable f := by fun_prop) (b : Bdd f := by fun_prop) : mean 𝒰 f = ultrafilterLimitMean 𝒰 fun R => ∫ g, f g ∂marked (max R 1) :=
  (ultrafilterLimitMean 𝒰).congr fun _ => Weight.ofMeasure_apply (integrable_marked _ f)

theorem tendsto_mean (u : (𝒰 : Filter ℝ) ≤ atTop) (f : G → ℝ) (m : Measurable f := by fun_prop) (b : Bdd f := by fun_prop) :
    Tendsto (fun R => ∫ g, f g ∂marked R) 𝒰 (𝓝 (mean 𝒰 f)) := by
  rw [mean_eq f]
  exact (tendsto_ultrafilterLimitMean 𝒰 _ (b.imp fun _ b _ => abs_mean_le _ (.of_forall b))).congr'
    (((eventually_ge_atTop 1).filter_mono u).mono fun R r => by simp only [max_eq_left r])

theorem integral_horo (R : ℝ) (f : G → ℝ) (m : Measurable f := by fun_prop) (b : Bdd f := by fun_prop) :
    ∫ g, f g ∂marked R = ∫ y, (∫ θ in Adele.cell 1, f (horo y θ)) ∂ProbabilityTheory.cond volume (markBall 0 R) := by
  rw [marked, boxLaw_eq, integral_map (by fun_prop) (by fun_prop), integral_prod _ ((b.comp _).integrable (m.comp measurable_horo).aestronglyMeasurable), cond_cell_one]
theorem apply_lift {α : Type*} {f : G → α} (e : ∀ g (a : FldInt), f (g * slide (a : Adele)) = f g) (g : G) (θ : Adele) :
    f (g * slide (Angle.lift θ)) = f (g * slide θ) := by
  rw [Angle.lift_coe, sub_eq_add_neg, slide_add, ← map_neg, ← mul_assoc, e]
theorem integral_mul_lower (e : ∀ g (a : FldInt), f (g * slide (a : Adele)) = f g) (R : ℝ) (θ : Adele) (m : Measurable f := by fun_prop) (b : Bdd f := by fun_prop) :
    ∫ g, f (g * slide θ) ∂marked R = ∫ g, f g ∂marked R := by
  rw [integral_horo R f, integral_horo R fun g => f (g * slide θ)]
  congr with y
  have := integral_add_right_eq_self (μ := volume) (fun z : Angle => f (horo y 0 * slide z.lift)) θ
  rw [← Angle.integral_cell, ← Angle.integral_cell] at this
  simp only [← Angle.coe_add, apply_lift e] at this
  simpa only [← horo_add, zero_add] using this
theorem mean_mul_lower (e : ∀ g (a : FldInt), f (g * slide (a : Adele)) = f g) (θ : Adele) (m : Measurable f := by fun_prop) (b : Bdd f := by fun_prop) :
    (mean 𝒰 fun g => f (g * slide θ)) = mean 𝒰 f := by
  rw [mean_eq f, mean_eq fun g => f (g * slide θ)]; simp only [integral_mul_lower e _ θ m b]

theorem Small.integrable (s : Small R η f) : Integrable f (marked R) := integrable_marked R f s.1 s.2
theorem Small.mono (s : Small R η f) (l : η ≤ η') : Small R η' f := { s with le := s.le.trans l }
theorem Small.const (R) (l : 0 ≤ η) : Small R η fun _ => η :=
  ⟨by fun_prop, by fun_prop, fun _ => l, by simpa using mul_le_of_le_one_left l (measureReal_le_one (μ := marked R) (s := .univ))⟩
theorem Small.add (s : Small R η f) (s' : Small R η' f') : Small R (η + η') fun g => f g + f' g :=
  ⟨s.1.add s'.1, s.2.add s'.2, fun g => add_nonneg (s.3 g) (s'.3 g), (integral_add s.integrable s'.integrable).trans_le (add_le_add s.le s'.le)⟩
theorem Small.const_mul (s : Small R η f) (c : 0 ≤ C) : Small R (C * η) fun g => C * f g :=
  ⟨s.1.const_mul C, .mul (.const C) s.2, fun g => mul_nonneg c (s.3 g), by grw [integral_const_mul, s.le]⟩
theorem Small.sum {α : Type*} (T : Finset α) {η : α → ℝ} {f : α → G → ℝ} (s : ∀ a ∈ T, Small R (η a) (f a)) :
    Small R (∑ a ∈ T, η a) fun g => ∑ a ∈ T, f a g := by
  induction T using cons_induction with
  | empty => exact .const R le_rfl
  | cons a T n i => simpa only [sum_cons] using (s a (by simp)).add (i fun a m => s a (by simp [m]))
theorem Small.lineMean (s : Small R η f) : Small R η fun g => lineMean R f g := by
  obtain ⟨m, b, n, l⟩ := s
  exact ⟨by fun_prop, by fun_prop, fun _ => div_nonneg (sum_nonneg fun _ _ => n _) (by simp), by rwa [integral_lineMean]⟩
theorem Small.rowMean (s : Small R η f) (p) : Small R η (rowMean p R f) := by
  obtain ⟨m, b, n, l⟩ := s
  exact ⟨by fun_prop, by fun_prop, fun _ => div_nonneg (sum_nonneg fun _ _ => n _) (by simp), by rwa [integral_rowMean]⟩
theorem Small.of_le (s : Small R η f') (n : ∀ g, 0 ≤ f g) (l : ∀ g, f g ≤ f' g) (m : Measurable f := by fun_prop) : Small R η f :=
  have b : Bdd f := .of_le n l s.2
  ⟨m, b, n, (integral_mono (integrable_marked R f) s.integrable l).trans s.le⟩
theorem Small.abs_integral_sub (s : Small R η fun g => |f g - f' g|) (i : Integrable f (marked R) := by exact integrable_marked _ _)
    (i' : Integrable f' (marked R) := by exact integrable_marked _ _) : |∫ g, f g ∂marked R - ∫ g, f' g ∂marked R| ≤ η :=
  integral_sub i i' ▸ abs_integral_le_integral_abs.trans s.le

theorem eventually_small (u : (𝒰 : Filter ℝ) ≤ atTop) (n : ∀ g, 0 ≤ f g) (l : mean 𝒰 f < η) (m : Measurable f := by fun_prop) (b : Bdd f := by fun_prop) :
    ∀ᶠ R in 𝒰, Small R η f := ((tendsto_mean u f).eventually_le_const l).mono fun _ => .mk m b n

theorem exists_altitude (e : 0 < η) : ∃ s, ∀ R ≥ 1, Small R η fun g => if altitude g ≤ s then 0 else 1 := by
  obtain ⟨C, h⟩ := pointMass_mul_le
  have i := integrable_altitude_pow.const_mul C
  have k s : MeasurableSet {Λ | s < altitude Λ} := measurable_altitude measurableSet_Ioi
  have t := tendsto_setIntegral_of_antitone (ι := ℝ) k (fun _ _ l _ => l.trans_lt) ⟨0, i.integrableOn⟩
  rw [Set.iInter_eq_empty_iff.2 fun Λ => ⟨altitude Λ, by simp⟩, setIntegral_empty] at t
  obtain ⟨s, l⟩ := (t.eventually_le_const e).exists
  have m : Measurable fun Λ => if altitude Λ ≤ s then (0 : ℝ) else 1 := .ite (measurable_altitude measurableSet_Iic) (by fun_prop) (by fun_prop)
  refine ⟨s, fun R r => ⟨m.comp measurable_mk, by fun_prop, fun _ => by positivity, ?_⟩⟩
  have := pointMass_nonneg R
  grw [integral_lattice (by positivity) _ m, ← l, ← integral_indicator (k s)]
  refine integral_mono_of_nonneg (.of_forall fun _ => by positivity) (i.indicator (k s)) (.of_forall fun Λ => ?_)
  simp only [Set.indicator_apply, Set.mem_ofPred]; split_ifs <;> linarith [h R r Λ]

end RankTwoForms.Congruence.Rows
