import Gln.Reciprocity.FontaineMazur.Cover.Divisor.Defs
import Gln.Reciprocity.FontaineMazur.BaseCurve.Defs

noncomputable section

open MeasureTheory Real Set Filter Topology

namespace FontaineMazurTheory.Cover

variable {K : Type} {D D' L : Pt K → ℝ} {c c' : ℝ → ℝ} {a d d' u R R' : ℝ} {x y k : Pt K} {ι : Type*}
  {s : Finset ι} {F : ι → Pt K → ℝ}

@[simp] theorem base_apply (c : ℝ → ℝ) (x : Pt K) : base c x = c x.u := rfl
@[simp] theorem base_zero : (base 0 : Pt K → ℝ) = 0 := rfl
theorem base_add (c c' : ℝ → ℝ) : (base (c + c') : Pt K → ℝ) = base c + base c' := rfl
theorem base_sub (c c' : ℝ → ℝ) : (base (c - c') : Pt K → ℝ) = base c - base c' := rfl
theorem base_smul (a : ℝ) (c : ℝ → ℝ) : (base (a • c) : Pt K → ℝ) = a • base c := rfl
theorem base_sup (c c' : ℝ → ℝ) : (base (c ⊔ c') : Pt K → ℝ) = base c ⊔ base c' := rfl
theorem base_inf (c c' : ℝ → ℝ) : (base (c ⊓ c') : Pt K → ℝ) = base c ⊓ base c' := rfl
theorem base_sum (s : Finset ι) (c : ι → ℝ → ℝ) : (base (∑ i ∈ s, c i) : Pt K → ℝ) = ∑ i ∈ s, base (c i) := by
  ext; simp
@[gcongr] theorem base_mono (h : c ≤ c') : (base c : Pt K → ℝ) ≤ base c' := fun _ => h _
theorem base_nonneg (h : 0 ≤ c) : (0 : Pt K → ℝ) ≤ base c := fun _ => h _

theorem Admissible.mono (h : Admissible d D') (le : D ≤ D') : Admissible d D :=
  h.imp fun _ h => ⟨h.1, le.trans h.2.1, h.2.2⟩

theorem Admissible.mono_degree (h : Admissible d D) (le : d ≤ d') : Admissible d' D :=
  h.imp fun _ h => ⟨h.1, h.2.1, h.2.2.trans_le le⟩

theorem Admissible.of_le_base (le : D ≤ base c) (hc : Integrable c) (lt : Weil.deg c < d) : Admissible d D :=
  ⟨c, hc, le, lt⟩

theorem admissible_base (hc : Integrable c) (lt : Weil.deg c < d) : Admissible d (base c : Pt K → ℝ) :=
  ⟨c, hc, le_rfl, lt⟩

theorem admissible_zero (pos : 0 < d) : Admissible d (0 : Pt K → ℝ) :=
  ⟨0, integrable_zero .., le_rfl, by simpa [Weil.deg]⟩

theorem Admissible.add (h : Admissible d D) (h' : Admissible d' D') : Admissible (d + d') (D + D') := by
  obtain ⟨c, i, le, lt⟩ := h
  obtain ⟨c', i', le', lt'⟩ := h'
  exact ⟨c + c', i.add i', add_le_add le le', (integral_add i i').trans_lt (add_lt_add lt lt')⟩

theorem Admissible.base_add (h : Admissible d D) (hc : Integrable c) : Admissible (Weil.deg c + d) (base c + D) := by
  obtain ⟨c', i', le', lt'⟩ := h
  exact ⟨c + c', hc.add i', add_le_add le_rfl le', (integral_add hc i').trans_lt (add_lt_add_of_le_of_lt le_rfl lt')⟩

theorem Admissible.smul (h : Admissible d D) (pos : 0 < a) : Admissible (a * d) (a • D) := by
  obtain ⟨c, i, le, lt⟩ := h
  exact ⟨a • c, i.smul a, fun x => mul_le_mul_of_nonneg_left (le x) pos.le,
    (integral_const_mul a c).trans_lt (mul_lt_mul_of_pos_left lt pos)⟩

theorem Admissible.exists_room (h : Admissible d D) : ∃ ε > 0, Admissible (d - ε) D := by
  obtain ⟨c, i, le, lt⟩ := h
  exact ⟨(d - Weil.deg c) / 2, by linarith, c, i, le, by linarith⟩

theorem Admissible.of_add_left (h : Admissible d (D + D')) (h0 : 0 ≤ D') : Admissible d D :=
  h.mono (le_add_of_nonneg_right h0)

theorem Admissible.of_add_right (h : Admissible d (D + D')) (h0 : 0 ≤ D) : Admissible d D' :=
  h.mono (le_add_of_nonneg_left h0)

namespace LivesNear

theorem mono (h : LivesNear u R D) (le : R ≤ R') : LivesNear u R' D := fun x hx => (h x hx).trans le

theorem recentre (h : LivesNear u R D) (v : ℝ) : LivesNear v (R + |u - v|) D := fun x hx =>
  (abs_sub_le _ u _).trans (add_le_add (h x hx) le_rfl)

theorem zero : LivesNear u R (0 : Pt K → ℝ) := fun _ h => (h rfl).elim

theorem eq_zero (h : LivesNear u R D) (lt : R < |x.u - u|) : D x = 0 := by_contra fun ne => (h x ne).not_gt lt

theorem of_imp (h : LivesNear u R D) (imp : ∀ x, D x = 0 → D' x = 0) : LivesNear u R D' := fun x hx =>
  h x (mt (imp x) hx)

theorem of_le (h : LivesNear u R D) (h0 : 0 ≤ D') (le : D' ≤ D) : LivesNear u R D' :=
  h.of_imp fun x e => le_antisymm (e ▸ le x) (h0 x)

theorem smul (h : LivesNear u R D) (a : ℝ) : LivesNear u R (a • D) := h.of_imp fun x e => by simp [e]

theorem neg (h : LivesNear u R D) : LivesNear u R (-D) := h.of_imp fun x e => by simp [e]

theorem add (h : LivesNear u R D) (h' : LivesNear u R D') : LivesNear u R (D + D') := fun x hx =>
  not_lt.1 fun lt => hx (by simp [h.eq_zero lt, h'.eq_zero lt])

theorem sub (h : LivesNear u R D) (h' : LivesNear u R D') : LivesNear u R (D - D') := by
  simpa [sub_eq_add_neg] using h.add h'.neg

theorem sum (h : ∀ i ∈ s, LivesNear u R (F i)) : LivesNear u R (∑ i ∈ s, F i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

theorem frequency_le_of_livesNear (h : LivesNear u R D) (hx : D x ≠ 0) : x.freq ≤ exp (u + R) :=
  exp_le_exp.2 (by linarith [(abs_le.1 (h x hx)).2])

theorem exp_le_frequency_of_livesNear (h : LivesNear u R D) (hx : D x ≠ 0) : exp (u - R) ≤ x.freq :=
  exp_le_exp.2 (by linarith [(abs_le.1 (h x hx)).1])

theorem le_base (h : LivesNear u R D) (le : ∀ x, D x ≤ a) : D ≤ base ((Icc (u - R) (u + R)).indicator fun _ => a) := by
  intro x
  by_cases m : x.u ∈ Icc (u - R) (u + R)
  · simpa only [base_apply, indicator_of_mem m] using le x
  · rw [base_apply, indicator_of_notMem m, h.eq_zero]
    exact not_le.1 fun h => m ⟨by linarith [(abs_le.1 h).1], by linarith [(abs_le.1 h).2]⟩

theorem admissible (h : LivesNear u R D) (hR : 0 ≤ R) (le : ∀ x, D x ≤ a) (lt : 2 * R * a < d) : Admissible d D := by
  refine ⟨_, (integrable_indicator_iff measurableSet_Icc).2 (by simp), h.le_base le, ?_⟩
  rw [Weil.deg, integral_indicator_const _ measurableSet_Icc, volume_real_Icc_of_le (by linarith), smul_eq_mul]
  linarith

end LivesNear

variable [Group K]

@[simp] theorem _root_.FontaineMazurTheory.Pt.central_zero : (.central 0 : Pt K) = 1 := rfl
theorem _root_.FontaineMazurTheory.Pt.central_add (u v : ℝ) : (.central (u + v) : Pt K) = .central u * .central v := by ext <;> simp
theorem _root_.FontaineMazurTheory.Pt.central_neg (u : ℝ) : (.central (-u) : Pt K) = (.central u)⁻¹ := by ext <;> simp
theorem _root_.FontaineMazurTheory.Pt.central_mul_sheet (x : Pt K) : .central x.u * ⟨0, x.sheet⟩ = x := by ext <;> simp

theorem base_le_base : (base c : Pt K → ℝ) ≤ base c' ↔ c ≤ c' := ⟨fun h u => h ⟨u, 1⟩, base_mono⟩

@[simp] theorem left_apply (x : Pt K) (D : Pt K → ℝ) (y : Pt K) : left x D y = D (x⁻¹ * y) := rfl
@[simp] theorem right_apply (k : Pt K) (D : Pt K → ℝ) (y : Pt K) : right k D y = k.freq * D (y * k) := rfl
@[simp] theorem reflect_apply (D : Pt K → ℝ) (y : Pt K) : reflect D y = y.freq⁻¹ * D y⁻¹ := rfl

section
variable (x y k : Pt K) (D D' : Pt K → ℝ) (a u : ℝ) (c : ℝ → ℝ) (s : Finset ι) (F : ι → Pt K → ℝ)

@[simp] theorem left_one : left 1 D = D := by ext; simp
@[simp] theorem left_left : left x (left y D) = left (x * y) D := by ext; simp [mul_assoc]
@[simp] theorem left_zero : left x 0 = 0 := rfl
theorem left_add : left x (D + D') = left x D + left x D' := rfl
theorem left_sub : left x (D - D') = left x D - left x D' := rfl
theorem left_neg : left x (-D) = -left x D := rfl
theorem left_smul : left x (a • D) = a • left x D := rfl
theorem left_sup : left x (D ⊔ D') = left x D ⊔ left x D' := rfl
theorem left_inf : left x (D ⊓ D') = left x D ⊓ left x D' := rfl
theorem left_abs : left x |D| = |left x D| := rfl
theorem left_sum : left x (∑ i ∈ s, F i) = ∑ i ∈ s, left x (F i) := by ext; simp
theorem left_base : left x (base c) = base (translate x.u c) := by ext; simp [neg_add_eq_sub]

@[simp] theorem right_one : right 1 D = D := by ext; simp
@[simp] theorem right_right : right k (right y D) = right (k * y) D := by ext; simp [mul_assoc]
@[simp] theorem right_zero : right k 0 = 0 := by ext; simp
theorem right_add : right k (D + D') = right k D + right k D' := by ext; simp [mul_add]
theorem right_sub : right k (D - D') = right k D - right k D' := by ext; simp [mul_sub]
theorem right_neg : right k (-D) = -right k D := by ext; simp
theorem right_smul : right k (a • D) = a • right k D := by ext; simp [mul_left_comm]
theorem right_sup : right k (D ⊔ D') = right k D ⊔ right k D' := by ext; exact mul_max_of_nonneg _ _ k.frequency_pos₂.le
theorem right_inf : right k (D ⊓ D') = right k D ⊓ right k D' := by ext; exact mul_min_of_nonneg _ _ k.frequency_pos₂.le
theorem right_abs : right k |D| = |right k D| := by ext; simp [abs_of_pos k.frequency_pos₂]
theorem right_sum : right k (∑ i ∈ s, F i) = ∑ i ∈ s, right k (F i) := by ext; simp [Finset.mul_sum]
theorem right_base : right k (base c) = base (k.freq • translate (-k.u) c) := by ext; simp
theorem right_left : right k (left x D) = left x (right k D) := by ext; simp [mul_assoc]
theorem right_central : right (.central u) D = exp u • left (.central (-u)) D := by
  ext; simp [Pt.central_neg, Pt.central_mul_comm]

@[simp] theorem reflect_reflect : reflect (reflect D) = D := by ext y; simp [y.frequency_pos₂.ne']
@[simp] theorem reflect_zero : reflect (0 : Pt K → ℝ) = 0 := by ext; simp
theorem reflect_add : reflect (D + D') = reflect D + reflect D' := by ext; simp [mul_add]
theorem reflect_sub : reflect (D - D') = reflect D - reflect D' := by ext; simp [mul_sub]
theorem reflect_smul : reflect (a • D) = a • reflect D := by ext; simp [mul_left_comm]
theorem reflect_base : reflect (base c : Pt K → ℝ) = base (Weil.reflect c) := by ext; simp [Weil.reflect, Pt.freq, exp_neg]
theorem reflect_left : reflect (left x D) = right x (reflect D) := by ext y; simp; field_simp
theorem reflect_right : reflect (right k D) = left k (reflect D) := by ext y; simp; ring

end

@[gcongr] theorem left_mono (x : Pt K) (h : D ≤ D') : left x D ≤ left x D' := fun _ => h _
@[gcongr] theorem right_mono (k : Pt K) (h : D ≤ D') : right k D ≤ right k D' := fun _ =>
  mul_le_mul_of_nonneg_left (h _) k.frequency_pos₂.le
@[gcongr] theorem reflect_mono (h : D ≤ D') : reflect D ≤ reflect D' := fun _ =>
  mul_le_mul_of_nonneg_left (h _) (by positivity)
theorem left_nonneg (x : Pt K) (h : 0 ≤ D) : 0 ≤ left x D := fun y => h (x⁻¹ * y)
theorem right_nonneg (k : Pt K) (h : 0 ≤ D) : 0 ≤ right k D := by simpa using right_mono k h
theorem reflect_nonneg (h : 0 ≤ D) : 0 ≤ reflect D := by simpa using reflect_mono h

protected theorem Admissible.left (h : Admissible d D) (x : Pt K) : Admissible d (left x D) := by
  obtain ⟨c, i, le, lt⟩ := h
  exact ⟨translate x.u c, i.comp_sub_right _, left_base x c ▸ left_mono x le, (integral_sub_right_eq_self c _).trans_lt lt⟩

protected theorem Admissible.right (h : Admissible d D) (k : Pt K) : Admissible (k.freq * d) (right k D) := by
  obtain ⟨c, i, le, lt⟩ := h
  refine (((admissible_base i lt).left k⁻¹).smul k.frequency_pos₂).mono ((right_mono k le).trans_eq ?_)
  ext; simp [add_comm]

theorem Admissible.exists_divisor (h : Admissible d D) (h0 : 0 ≤ D) :
    ∃ c, BaseCurve.IsDivisor c ∧ D ≤ base c ∧ Weil.deg c < d :=
  h.imp fun _ h => ⟨⟨fun u => (h0 ⟨u, 1⟩).trans (h.2.1 _), h.1⟩, h.2⟩

protected theorem LivesNear.left (h : LivesNear u R D) (x : Pt K) : LivesNear (x.u + u) R (left x D) := fun y hy => by
  convert h _ hy using 2; simp; ring

protected theorem LivesNear.right (h : LivesNear u R D) (k : Pt K) : LivesNear (u - k.u) R (right k D) := fun y hy => by
  convert h _ (right_ne_zero_of_mul hy) using 2; simp; ring

protected theorem LivesNear.reflect (h : LivesNear u R D) : LivesNear (-u) R (reflect D) := fun y hy => by
  rw [← abs_neg]; convert h _ (right_ne_zero_of_mul hy) using 2; simp; ring

variable [SheetGroup K]

section
variable (x y : Pt K)

theorem _root_.FontaineMazurTheory.Pt.abs_u_sub_le : |x.u - y.u| ≤ dist x y := le_max_left ..
theorem _root_.FontaineMazurTheory.Pt.dist_sheet_le : dist x.sheet y.sheet ≤ dist x y := le_max_right ..
theorem _root_.FontaineMazurTheory.Pt.abs_u_le : |x.u| ≤ dist x 1 := by simpa using x.abs_u_sub_le 1
@[simp] theorem _root_.FontaineMazurTheory.Pt.dist_inv_mul_one : dist (x⁻¹ * y) 1 = dist y x := by rw [← dist_mul_left x]; simp
@[simp] theorem _root_.FontaineMazurTheory.Pt.dist_mul_self : dist (x * y) x = dist y 1 := by simpa using dist_mul_left x y 1
@[simp] theorem _root_.FontaineMazurTheory.Pt.dist_inv_one : dist x⁻¹ 1 = dist x 1 := by rw [← dist_inv_inv]; simp

theorem _root_.FontaineMazurTheory.Pt.frequency_le_of_dist_le {x y : Pt K} {r : ℝ} (h : dist x y ≤ r) : x.freq ≤ exp r * y.freq := by
  rw [Pt.freq, Pt.freq, ← exp_add]
  exact exp_le_exp.2 (by linarith [(abs_le.1 ((x.abs_u_sub_le y).trans h)).2])

theorem _root_.FontaineMazurTheory.Pt.isCompact_preimage_u {A : Set ℝ} (h : IsCompact A) : IsCompact (Pt.u ⁻¹' A : Set (Pt K)) := by
  convert (Pt.isometryProd (K := K)).toHomeomorph.isCompact_preimage.2 (h.prod isCompact_univ) using 1
  ext; exact (and_iff_left trivial).symm

theorem _root_.FontaineMazurTheory.Pt.measurePreserving_u : MeasurePreserving (Pt.u : Pt K → ℝ) :=
  (measurePreserving_fst (ν := (volume : Measure K))).comp (Pt.measurePreserving.symm Pt.measurableProd)

end

theorem LivesNear.hasCompactSupport (h : LivesNear u R D) : HasCompactSupport D :=
  .intro (Pt.isCompact_preimage_u (isCompact_closedBall u R)) fun x hx => by_contra fun ne => hx (h x ne)

theorem exists_livesNear (h : HasCompactSupport D) : ∃ R > 0, LivesNear 0 R D := by
  obtain ⟨R, pos, le⟩ := h.isCompact.isBounded.subset_closedBall_lt 0 1
  exact ⟨R, pos, fun x hx => (x.abs_u_sub_le 1).trans (le (subset_tsupport _ hx))⟩

@[fun_prop] theorem continuous_base (h : Continuous c) : Continuous (base c : Pt K → ℝ) := h.comp Pt.continuous_u
@[fun_prop] theorem continuous_left (x : Pt K) (h : Continuous D) : Continuous (left x D) := by unfold left; fun_prop
@[fun_prop] theorem continuous_right (k : Pt K) (h : Continuous D) : Continuous (right k D) := by unfold right; fun_prop
@[fun_prop] theorem continuous_reflect (h : Continuous D) : Continuous (reflect D) :=
  (Pt.continuous_frequency.inv₀ fun x => x.frequency_pos₂.ne').mul (by fun_prop)

theorem hasCompactSupport_base (h : HasCompactSupport c) : HasCompactSupport (base c : Pt K → ℝ) :=
  .intro (Pt.isCompact_preimage_u h) fun _ hx => image_eq_zero_of_notMem_tsupport (f := c) hx

theorem hasCompactSupport_left (x : Pt K) (h : HasCompactSupport D) : HasCompactSupport (left x D) :=
  let ⟨_, _, h⟩ := exists_livesNear h; (h.left x).hasCompactSupport

theorem hasCompactSupport_right (k : Pt K) (h : HasCompactSupport D) : HasCompactSupport (right k D) :=
  let ⟨_, _, h⟩ := exists_livesNear h; (h.right k).hasCompactSupport

theorem hasCompactSupport_reflect (h : HasCompactSupport D) : HasCompactSupport (reflect D) :=
  let ⟨_, _, h⟩ := exists_livesNear h; h.reflect.hasCompactSupport

theorem integrable_base (h : Integrable c) : Integrable (base c : Pt K → ℝ) :=
  Pt.measurePreserving_u.integrable_comp_of_integrable h

theorem integrable_left (x : Pt K) (h : Integrable D) : Integrable (left x D) := h.comp_mul_left _
theorem integrable_right (k : Pt K) (h : Integrable D) : Integrable (right k D) := (h.comp_mul_right _).const_mul _

@[simp] theorem deg_zero : deg (0 : Pt K → ℝ) = 0 := integral_zero ..
@[simp] theorem deg_smul (a : ℝ) (D : Pt K → ℝ) : deg (a • D) = a * deg D := integral_const_mul ..
@[simp] theorem deg_neg (D : Pt K → ℝ) : deg (-D) = -deg D := integral_neg _
theorem deg_add (h : Integrable D) (h' : Integrable D') : deg (D + D') = deg D + deg D' := integral_add h h'
theorem deg_sub (h : Integrable D) (h' : Integrable D') : deg (D - D') = deg D - deg D' := integral_sub h h'
theorem deg_nonneg (h : 0 ≤ D) : 0 ≤ deg D := integral_nonneg h
theorem deg_mono (h : Integrable D) (h' : Integrable D') (le : D ≤ D') : deg D ≤ deg D' := integral_mono h h' le

theorem deg_sum (h : ∀ i ∈ s, Integrable (F i)) : deg (∑ i ∈ s, F i) = ∑ i ∈ s, deg (F i) := by
  simpa [deg] using integral_finset_sum s h

theorem deg_sup_add_deg_inf (h : Integrable D) (h' : Integrable D') : deg (D ⊔ D') + deg (D ⊓ D') = deg D + deg D' := by
  rw [← deg_add (h.sup h') (h.inf h'), add_comm, inf_add_sup, deg_add h h']

theorem deg_sup_sub_deg_inf (h : Integrable D) (h' : Integrable D') : deg (D ⊔ D') - deg (D ⊓ D') = ∫ x, |D x - D' x| := by
  rw [← deg_sub (h.sup h') (h.inf h'), sup_sub_inf_eq_abs_sub, abs_sub_comm]; rfl

theorem abs_deg_sub_le (h : Integrable D) (h' : Integrable D') : |deg D - deg D'| ≤ ∫ x, |D x - D' x| :=
  deg_sub h h' ▸ abs_integral_le_integral_abs

@[simp] theorem deg_base (c : ℝ → ℝ) : deg (base c : Pt K → ℝ) = Weil.deg c := by
  simpa [deg, Weil.deg] using Pt.integral_mul c fun _ : K => 1

@[simp] theorem deg_left (x : Pt K) (D : Pt K → ℝ) : deg (left x D) = deg D := integral_mul_left_eq_self D _

@[simp] theorem deg_right (k : Pt K) (D : Pt K → ℝ) : deg (right k D) = k.freq * deg D :=
  (integral_const_mul ..).trans (congrArg _ (integral_mul_right_eq_self D k))

@[simp] theorem deg_reflect (D : Pt K → ℝ) : deg (reflect D) = wt D := by
  rw [deg, ← integral_inv_eq_self]; simp [wt]

theorem deg_indicator {A : Set (Pt K)} (h : MeasurableSet A) : deg (A.indicator 1) = volume.real A := integral_indicator_one h

@[simp] theorem wt_reflect (D : Pt K → ℝ) : wt (reflect D) = deg D := by rw [← deg_reflect, reflect_reflect]
@[simp] theorem wt_zero : wt (0 : Pt K → ℝ) = 0 := by simp [wt]
@[simp] theorem wt_smul (a : ℝ) (D : Pt K → ℝ) : wt (a • D) = a * wt D := by rw [← deg_reflect, reflect_smul]; simp
@[simp] theorem wt_neg (D : Pt K → ℝ) : wt (-D) = -wt D := by simpa using wt_smul (-1) D
@[simp] theorem wt_left (x : Pt K) (D : Pt K → ℝ) : wt (left x D) = x.freq * wt D := by rw [← deg_reflect, reflect_left]; simp
@[simp] theorem wt_right (k : Pt K) (D : Pt K → ℝ) : wt (right k D) = wt D := by rw [← deg_reflect, reflect_right]; simp
@[simp] theorem wt_base (c : ℝ → ℝ) : wt (base c : Pt K → ℝ) = Weil.wt c := deg_base (K := K) fun u => exp u * c u
theorem wt_nonneg (h : 0 ≤ D) : 0 ≤ wt D := deg_reflect D ▸ deg_nonneg (reflect_nonneg h)

theorem wt_add (h : Integrable fun x => x.freq * D x) (h' : Integrable fun x => x.freq * D' x) :
    wt (D + D') = wt D + wt D' := by simpa [wt, mul_add] using integral_add h h'

theorem wt_sub (h : Integrable fun x => x.freq * D x) (h' : Integrable fun x => x.freq * D' x) :
    wt (D - D') = wt D - wt D' := by simpa [wt, mul_sub] using integral_sub h h'

theorem wt_sum (h : ∀ i ∈ s, Integrable fun x => x.freq * F i x) : wt (∑ i ∈ s, F i) = ∑ i ∈ s, wt (F i) := by
  simpa [wt, Finset.mul_sum] using integral_finset_sum s h

theorem integrable_continuous_mul {f : Pt K → ℝ} (hf : Continuous f) (h : Integrable D) (cpt : HasCompactSupport D) :
    Integrable fun x => f x * D x :=
  (h.integrableOn.continuousOn_mul hf.continuousOn cpt).integrable_of_forall_notMem_eq_zero fun x hx => by
    simp [image_eq_zero_of_notMem_tsupport hx]

theorem Admissible.deg_lt (h : Admissible d D) (hD : Integrable D) : deg D < d :=
  let ⟨c, i, le, lt⟩ := h; (deg_mono hD (integrable_base i) le).trans_lt (by rwa [deg_base])

theorem isDivisor_base (h0 : 0 ≤ c) (h : Integrable c) : IsDivisor (base c : Pt K → ℝ) := ⟨base_nonneg h0, integrable_base h⟩

theorem _root_.FontaineMazurTheory.BaseCurve.IsDivisor.base (h : BaseCurve.IsDivisor c) : IsDivisor (base c : Pt K → ℝ) := isDivisor_base h.1 h.2

theorem isDivisor_indicator {A : Set (Pt K)} (h : MeasurableSet A) (b : Bornology.IsBounded A) : IsDivisor (A.indicator 1) :=
  ⟨indicator_nonneg fun _ _ => zero_le_one, (integrable_indicator_iff h).2 (integrableOn_const b.measure_lt_top.ne)⟩

namespace IsDivisor

protected theorem zero : IsDivisor (0 : Pt K → ℝ) := ⟨le_rfl, integrable_zero ..⟩

variable (h : IsDivisor D) (h' : IsDivisor D')
include h

theorem apply_nonneg (x : Pt K) : 0 ≤ D x := h.nonneg x
protected theorem deg_nonneg : 0 ≤ deg D := deg_nonneg h.1
protected theorem wt_nonneg : 0 ≤ wt D := wt_nonneg h.1
protected theorem smul (ha : 0 ≤ a) : IsDivisor (a • D) := ⟨smul_nonneg ha h.1, h.2.smul a⟩
protected theorem left (x : Pt K) : IsDivisor (left x D) := ⟨left_nonneg x h.1, integrable_left x h.2⟩
protected theorem right (k : Pt K) : IsDivisor (right k D) := ⟨right_nonneg k h.1, integrable_right k h.2⟩

protected theorem indicator {A : Set (Pt K)} (hA : MeasurableSet A) : IsDivisor (A.indicator D) :=
  ⟨indicator_nonneg fun x _ => h.1 x, h.2.indicator hA⟩

theorem of_le (m : AEStronglyMeasurable L) (h0 : 0 ≤ L) (le : L ≤ D) : IsDivisor L :=
  ⟨h0, h.2.mono' m (.of_forall fun x => (norm_of_nonneg (h0 x)).trans_le (le x))⟩

theorem integral_mul_le {f : Pt K → ℝ} (i : Integrable fun x => f x * D x) (le : ∀ x, 0 < D x → f x ≤ a) :
    ∫ x, f x * D x ≤ a * deg D :=
  (integral_mono i (h.2.const_mul a) fun x => (h.apply_nonneg x).eq_or_lt.elim (fun e => by simp [← e])
    fun pos => mul_le_mul_of_nonneg_right (le x pos) pos.le).trans_eq (integral_const_mul ..)

theorem le_integral_mul {f : Pt K → ℝ} (i : Integrable fun x => f x * D x) (le : ∀ x, 0 < D x → a ≤ f x) :
    a * deg D ≤ ∫ x, f x * D x := by
  simpa [integral_neg] using h.integral_mul_le (f := -f) (a := -a) (by simpa using i) fun x pos => neg_le_neg (le x pos)

theorem wt_le (near : LivesNear u R D) : wt D ≤ exp (u + R) * deg D :=
  h.integral_mul_le (integrable_continuous_mul Pt.continuous_frequency h.2 near.hasCompactSupport) fun _ pos => near.frequency_le_of_livesNear pos.ne'

theorem le_wt (near : LivesNear u R D) : exp (u - R) * deg D ≤ wt D :=
  h.le_integral_mul (integrable_continuous_mul Pt.continuous_frequency h.2 near.hasCompactSupport) fun _ pos => near.exp_le_frequency_of_livesNear pos.ne'

include h'

protected theorem add : IsDivisor (D + D') := ⟨add_nonneg h.1 h'.1, h.2.add h'.2⟩
protected theorem sub (le : D' ≤ D) : IsDivisor (D - D') := ⟨sub_nonneg.2 le, h.2.sub h'.2⟩
protected theorem sup : IsDivisor (D ⊔ D') := ⟨le_sup_of_le_left h.1, h.2.sup h'.2⟩
protected theorem inf : IsDivisor (D ⊓ D') := ⟨le_inf h.1 h'.1, h.2.inf h'.2⟩
protected theorem deg_add : deg (D + D') = deg D + deg D' := deg_add h.2 h'.2
protected theorem deg_sub : deg (D - D') = deg D - deg D' := deg_sub h.2 h'.2
protected theorem deg_mono (le : D ≤ D') : deg D ≤ deg D' := deg_mono h.2 h'.2 le

omit h h' in
protected theorem sum (h : ∀ i ∈ s, IsDivisor (F i)) : IsDivisor (∑ i ∈ s, F i) :=
  Finset.sum_induction _ _ (fun _ _ => .add) .zero h

end IsDivisor

theorem isBump_base (h0 : 0 ≤ c) (h : Continuous c) (cpt : HasCompactSupport c) : IsBump (base c : Pt K → ℝ) :=
  ⟨base_nonneg h0, continuous_base h, hasCompactSupport_base cpt⟩

namespace IsBump

protected theorem zero : IsBump (0 : Pt K → ℝ) := ⟨le_rfl, continuous_const, .zero⟩

variable (h : IsBump D) (h' : IsBump D')
include h

theorem apply_nonneg (x : Pt K) : 0 ≤ D x := h.nonneg x
theorem integrable : Integrable D := h.2.integrable_of_hasCompactSupport h.3
theorem isDivisor : IsDivisor D := ⟨h.1, h.integrable⟩
theorem integrable_mul {f : Pt K → ℝ} (hf : Continuous f) : Integrable fun x => f x * D x := integrable_continuous_mul hf h.integrable h.3
theorem integrable_wt : Integrable fun x => x.freq * D x := h.integrable_mul Pt.continuous_frequency
theorem uniformContinuous : UniformContinuous D := h.3.uniformContinuous_of_continuous h.2
protected theorem exists_livesNear : ∃ R > 0, LivesNear 0 R D := exists_livesNear h.3

theorem exists_le : ∃ C > 0, ∀ x, D x ≤ C := by
  obtain ⟨C, le⟩ := h.2.bddAbove_range_of_hasCompactSupport h.3
  exact ⟨max C 1, by positivity, fun x => le_max_of_le_left (le ⟨x, rfl⟩)⟩

theorem exists_admissible : ∃ d > 0, Admissible d D := by
  obtain ⟨C, _, le⟩ := h.exists_le
  obtain ⟨R, pos, near⟩ := h.exists_livesNear
  exact ⟨2 * R * C + 1, by positivity, near.admissible pos.le le (lt_add_one _)⟩

theorem deg_pos (hx : D x ≠ 0) : 0 < deg D := h.2.integral_pos_of_hasCompactSupport_nonneg_nonzero h.3 h.1 hx

theorem of_le (cont : Continuous L) (h0 : 0 ≤ L) (le : L ≤ D) : IsBump L :=
  let ⟨_, _, near⟩ := h.exists_livesNear; ⟨h0, cont, (near.of_le h0 le).hasCompactSupport⟩

protected theorem mul_left (cont : Continuous L) (h0 : 0 ≤ L) : IsBump (L * D) := ⟨mul_nonneg h0 h.1, cont.mul h.2, h.3.mul_left⟩
protected theorem smul (ha : 0 ≤ a) : IsBump (a • D) := h.mul_left (L := fun _ => a) continuous_const fun _ => ha
protected theorem left (x : Pt K) : IsBump (left x D) := ⟨left_nonneg x h.1, continuous_left x h.2, hasCompactSupport_left x h.3⟩
protected theorem right (k : Pt K) : IsBump (right k D) := ⟨right_nonneg k h.1, continuous_right k h.2, hasCompactSupport_right k h.3⟩
protected theorem reflect : IsBump (reflect D) := ⟨reflect_nonneg h.1, continuous_reflect h.2, hasCompactSupport_reflect h.3⟩

include h'

protected theorem add : IsBump (D + D') := ⟨add_nonneg h.1 h'.1, h.2.add h'.2, h.3.add h'.3⟩
protected theorem sub (le : D' ≤ D) : IsBump (D - D') := ⟨sub_nonneg.2 le, h.2.sub h'.2, h.3.sub h'.3⟩
protected theorem sup : IsBump (D ⊔ D') := ⟨le_sup_of_le_left h.1, h.2.sup h'.2, h.3.sup h'.3⟩
protected theorem inf : IsBump (D ⊓ D') := ⟨le_inf h.1 h'.1, h.2.inf h'.2, h.3.inf h'.3⟩
protected theorem deg_add : deg (D + D') = deg D + deg D' := deg_add h.integrable h'.integrable
protected theorem wt_add : wt (D + D') = wt D + wt D' := wt_add h.integrable_wt h'.integrable_wt

omit h h' in
protected theorem sum (h : ∀ i ∈ s, IsBump (F i)) : IsBump (∑ i ∈ s, F i) :=
  Finset.sum_induction _ _ (fun _ _ => .add) .zero h

end IsBump

end FontaineMazurTheory.Cover
