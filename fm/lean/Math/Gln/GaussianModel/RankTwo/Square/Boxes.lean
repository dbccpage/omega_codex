import Gln.GaussianModel.RankTwo.Lattices.RayClasses

noncomputable section
namespace RankTwoForms
open Filter Topology MeasureTheory Set Metric

protected def Posn.atTop : Filter Posn := comap Prod.fst atTop
protected def Posn.atBot : Filter Posn := comap Prod.fst atBot

abbrev rayNum : ℕ := Fintype.card RayClass
theorem rayNum_pos : 0 < rayNum := Fintype.card_pos
theorem one_le_rayNum : (1 : ℝ) ≤ rayNum := mod_cast rayNum_pos
abbrev boxDim : ℕ := datum.d + 2 * rayNum + 1

def fillOf (a : ℝ) : ℝ := min 1 (max 0 (2 * a - 1))
def volOf (a : ℝ) : ℝ := a * min 1 a ^ datum.d * ((1 + (rayNum - 1 : ℕ) * fillOf a) / rayNum)

variable {a b ℓ ℓ' δ : ℝ} {σ σ' ξ ξ' t : Posn} {α : Type*} {l : Filter α}

instance : BorelSpace PositionAngleClass := inferInstance
instance : BorelSpace Posn := inferInstance
instance : SecondCountableTopology Posn := inferInstance
instance : IsTopologicalAddGroup Posn := inferInstance
instance : ProperSpace Posn := inferInstance
instance : MeasurableAdd₂ Posn := inferInstance
instance : MeasurableAdd Posn := inferInstance
instance : MeasurableNeg Posn := inferInstance
instance instIsProbabilityMeasureUnitAddCircleVolume_gaussianModel_1 : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩
instance Posn.isAddHaarMeasure : (volume : Measure Posn).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure ..
instance instIsNegInvariantUnitAddCircleVolume : (volume : Measure UnitAddCircle).IsNegInvariant := Measure.IsAddHaarMeasure.isNegInvariant_of_regular _
instance : (volume : Measure (Fin datum.d → UnitAddCircle)).IsNegInvariant := Measure.pi.isNegInvariant _
instance : IsProbabilityMeasure (volume : Measure PositionAngleClass) := Measure.prod.instIsProbabilityMeasure ..
instance : (volume : Measure RayClass).IsNegInvariant := Measure.IsAddHaarMeasure.isNegInvariant_of_regular _
instance : (volume : Measure PositionAngleClass).IsNegInvariant :=
  ⟨((Measure.measurePreserving_neg (volume : Measure (Fin datum.d → UnitAddCircle))).prod (Measure.measurePreserving_neg (volume : Measure RayClass))).map_eq⟩
instance Posn.isNegInvariant : (volume : Measure Posn).IsNegInvariant :=
  ⟨((Measure.measurePreserving_neg (volume : Measure ℝ)).prod (Measure.measurePreserving_neg (volume : Measure PositionAngleClass))).map_eq⟩
instance Posn.isAddRightInvariant : (volume : Measure Posn).IsAddRightInvariant := inferInstance

theorem Posn.measurePreserving_fst : MeasurePreserving (Prod.fst : Posn → ℝ) := MeasureTheory.measurePreserving_fst

theorem Posn.integral_fst (f : ℝ → ℝ) : ∫ σ : Posn, f σ.1 = ∫ t, f t := (integral_fun_fst f).trans (by simp)

theorem Posn.abs_fst_le (σ : Posn) : |σ.1| ≤ ‖σ‖ := norm_fst_le σ
theorem Posn.norm_torus_le (x : Fin datum.d → UnitAddCircle) : ‖x‖ ≤ 2⁻¹ :=
  (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => by simpa using AddCircle.norm_le_half_period (1 : ℝ) (x := x i) one_ne_zero
theorem RayClass.dist_eq (c c' : RayClass) : dist c c' = if c = c' then 0 else 4⁻¹ := by simp only [dist_eq_norm, RayClass.norm_eq, sub_eq_zero]
theorem Posn.norm_turn_le (x : PositionAngleClass) : ‖x‖ ≤ 2⁻¹ := max_le (norm_torus_le _) (by rw [RayClass.norm_eq]; split_ifs <;> norm_num)
theorem Posn.norm_le (σ : Posn) : ‖σ‖ ≤ max |σ.1| 2⁻¹ := max_le_max le_rfl (norm_turn_le _)
theorem PositionAngleClass.dist_lt {x y : PositionAngleClass} : dist x y < b / 2 ↔ dist x.1 y.1 < b / 2 ∧ (x.2 = y.2 ∨ 2⁻¹ < b) := by
  rw [Prod.dist_eq, max_lt_iff, RayClass.dist_eq]
  refine and_congr_right fun l => ?_
  split_ifs with e; simpa [e] using dist_nonneg.trans_lt l
  rw [or_iff_right e]; constructor <;> intro <;> linarith
theorem PositionAngleClass.cls_eq {x y : PositionAngleClass} (l : dist x y < 4⁻¹) : x.2 = y.2 := by rw [Prod.dist_eq, RayClass.dist_eq] at l; grind
theorem Posn.cls_eq (l : dist σ ξ < 4⁻¹) : σ.2.2 = ξ.2.2 := PositionAngleClass.cls_eq ((le_max_right ..).trans_lt l)
theorem Posn.cls_eq_zero (l : ‖σ‖ < 4⁻¹) : σ.2.2 = 0 := cls_eq (ξ := 0) (by simpa)

theorem Posn.volume_ball (x : Fin datum.d → UnitAddCircle) (p : 0 < b) : volume (ball x (b / 2)) = .ofReal (min 1 b ^ datum.d) := by
  simp only [volume_pi_ball x (half_pos p), ← measure_congr AddCircle.closedBall_ae_eq_ball, AddCircle.volume_closedBall]
  rw [ENNReal.ofReal_pow (by positivity), mul_div_cancel₀ _ two_ne_zero]; simp

theorem RayClass.volume_finset (S : Finset RayClass) : volume (S : Set RayClass) = .ofReal (S.card / rayNum) := by
  rw [ENNReal.ofReal_div_of_pos (mod_cast rayNum_pos), RayClass.volume_eq]; simp [ENNReal.div_eq_inv_mul]

namespace Posn

theorem tendsto_fst_atTop : Tendsto Prod.fst Posn.atTop atTop := tendsto_comap
theorem tendsto_fst_atBot : Tendsto Prod.fst Posn.atBot atBot := tendsto_comap
protected theorem tendsto_atTop {f : α → Posn} : Tendsto f l Posn.atTop ↔ Tendsto (fun i => (f i).1) l atTop := tendsto_comap_iff
protected theorem tendsto_atBot {f : α → Posn} : Tendsto f l Posn.atBot ↔ Tendsto (fun i => (f i).1) l atBot := tendsto_comap_iff
theorem tendsto_mk_atTop (x) : Tendsto (fun t => (t, x)) atTop Posn.atTop := Posn.tendsto_atTop.2 tendsto_id
theorem tendsto_mk_atBot (x) : Tendsto (fun t => (t, x)) atBot Posn.atBot := Posn.tendsto_atBot.2 tendsto_id

instance : Posn.atTop.NeBot := (tendsto_mk_atTop 0).neBot
instance : Posn.atBot.NeBot := (tendsto_mk_atBot 0).neBot
instance : Posn.atTop.IsCountablyGenerated := comap.isCountablyGenerated ..
instance : Posn.atBot.IsCountablyGenerated := comap.isCountablyGenerated ..

protected theorem eventually_atTop {P : Posn → Prop} : (∀ᶠ t in Posn.atTop, P t) ↔ ∃ a, ∀ t : Posn, a ≤ t.1 → P t := by
  simpa only [true_and] using! (atTop_basis.comap (Prod.fst : Posn → ℝ)).eventually_iff (q := P)
protected theorem eventually_atBot {P : Posn → Prop} : (∀ᶠ t in Posn.atBot, P t) ↔ ∃ a, ∀ t : Posn, t.1 ≤ a → P t := by
  simpa only [true_and] using! (atBot_basis.comap (Prod.fst : Posn → ℝ)).eventually_iff (q := P)
protected theorem eventually_ge_atTop (a : ℝ) : ∀ᶠ t in Posn.atTop, a ≤ t.1 := tendsto_fst_atTop.eventually_ge_atTop a
protected theorem eventually_le_atBot (a : ℝ) : ∀ᶠ t in Posn.atBot, t.1 ≤ a := tendsto_fst_atBot.eventually_le_atBot a

theorem cocompact_eq_comap : cocompact Posn = comap Prod.fst (cocompact ℝ) := by
  rw [← coprod_cocompact, cocompact_eq_bot (X := PositionAngleClass), coprod_bot]
protected theorem cocompact_eq : cocompact Posn = Posn.atBot ⊔ Posn.atTop := by rw [cocompact_eq_comap, cocompact_eq_atBot_atTop, comap_sup]; rfl
protected theorem atTop_le_cocompact : Posn.atTop ≤ cocompact Posn := Posn.cocompact_eq ▸ le_sup_right
protected theorem atBot_le_cocompact : Posn.atBot ≤ cocompact Posn := Posn.cocompact_eq ▸ le_sup_left
instance : (cocompact Posn).NeBot := neBot_of_le Posn.atTop_le_cocompact
instance : (cocompact Posn).IsCountablyGenerated := Posn.cocompact_eq ▸ inferInstance
theorem tendsto_abs_cocompact : Tendsto (fun t : Posn => |t.1|) (cocompact Posn) atTop :=
  cocompact_eq_comap ▸ (tendsto_norm_cocompact_atTop (E := ℝ)).comp tendsto_comap

theorem tendsto_add_atTop (t : Posn) : Tendsto (· + t) Posn.atTop Posn.atTop := Posn.tendsto_atTop.2 (tendsto_atTop_add_const_right _ _ tendsto_fst_atTop)
theorem tendsto_add_atBot (t : Posn) : Tendsto (· + t) Posn.atBot Posn.atBot := Posn.tendsto_atBot.2 (tendsto_atBot_add_const_right _ _ tendsto_fst_atBot)
theorem tendsto_add_cocompact (t : Posn) : Tendsto (· + t) (cocompact Posn) (cocompact Posn) := (Homeomorph.addRight t).map_cocompact.le
theorem tendsto_neg_atTop : Tendsto Neg.neg Posn.atTop Posn.atBot := Posn.tendsto_atBot.2 (tendsto_neg_atTop_atBot.comp tendsto_fst_atTop)
theorem tendsto_neg_atBot : Tendsto Neg.neg Posn.atBot Posn.atTop := Posn.tendsto_atTop.2 (tendsto_neg_atBot_atTop.comp tendsto_fst_atBot)
protected theorem tendsto_neg_cocompact : Tendsto Neg.neg (cocompact Posn) (cocompact Posn) := (Homeomorph.neg Posn).map_cocompact.le

end Posn

theorem volOf_of_le_half (l : a ≤ 2⁻¹) : volOf a = a ^ (datum.d + 1) / rayNum := by
  rw [volOf, show fillOf a = 0 by grind [fillOf], min_eq_right (by linarith)]; ring
theorem volOf_of_one_le (l : 1 ≤ a) : volOf a = a := by
  rw [volOf, show fillOf a = 1 by grind [fillOf], Nat.cast_sub rayNum_pos]; simp [l]
@[simp] theorem volOf_zero : volOf 0 = 0 := by simp [volOf]
@[simp] theorem volOf_one : volOf 1 = 1 := volOf_of_one_le le_rfl
theorem volOf_pos (p : 0 < a) : 0 < volOf a := by have := rayNum_pos; unfold volOf fillOf; positivity
theorem volOf_nonneg (n : 0 ≤ a) : 0 ≤ volOf a := by unfold volOf fillOf; positivity
theorem volOf_le_mul (n : 0 ≤ a) : volOf a ≤ a * min 1 a ^ datum.d := mul_le_of_le_one_right (by positivity) <| by
  grw [fillOf, min_le_left, Nat.cast_sub rayNum_pos]; simp
theorem volOf_le (n : 0 ≤ a) : volOf a ≤ a := (volOf_le_mul n).trans (mul_le_of_le_one_right n (pow_le_one₀ (by positivity) (min_le_left ..)))
theorem volOf_le_pow (n : 0 ≤ a) : volOf a ≤ a ^ (datum.d + 1) := by grw [volOf_le_mul n, min_le_right, pow_succ']
theorem volOf_lt (n : 0 ≤ a) (l : a < b) : volOf a < volOf b := by
  have := n.trans_lt l; have := rayNum_pos
  simp only [volOf, fillOf, mul_assoc]; exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos l (by gcongr) n (by positivity)
@[gcongr] theorem volOf_mono (n : 0 ≤ a) (l : a ≤ b) : volOf a ≤ volOf b := l.eq_or_lt.elim (· ▸ le_rfl) fun l => (volOf_lt n l).le
@[fun_prop] theorem continuous_volOf : Continuous volOf := by unfold volOf fillOf; fun_prop
theorem volOf_mul_le (n : 0 ≤ a) (l : 1 ≤ b) : volOf (b * a) ≤ b ^ boxDim * volOf a := by
  have m : min 1 (b * a) ≤ b * min 1 a := by rw [mul_min_of_nonneg _ _ (by positivity), mul_one]; gcongr
  have z (a) : 0 ≤ fillOf a := by unfold fillOf; positivity
  have f : fillOf (b * a) ≤ fillOf a + 2 * (b - 1) := by
    have : a ≤ 1 → b * a ≤ a + (b - 1) := fun _ => by nlinarith
    grind [fillOf]
  have o := sub_nonneg.2 l; have := z a; have := z (b * a)
  have k : 1 + (rayNum - 1 : ℕ) * fillOf (b * a) ≤ b ^ (2 * rayNum) * (1 + (rayNum - 1 : ℕ) * fillOf a) := by
    have : ((rayNum - 1 : ℕ) : ℝ) ≤ rayNum := by simp
    grw [f, ← one_add_mul_sub_le_pow (by linarith)]; push_cast
    nlinarith [show 0 ≤ rayNum * (b - 1) * ((rayNum - 1 : ℕ) * fillOf a) by positivity]
  unfold volOf; grw [m, k]; exact le_of_eq (by unfold boxDim; ring)
theorem pow_le_volOf (n : 0 ≤ a) (l : a ≤ 1) : a ^ boxDim ≤ volOf a := by
  obtain rfl | p := n.eq_or_lt; simp
  have := volOf_mul_le n ((one_le_inv₀ p).2 l)
  rwa [inv_mul_cancel₀ p.ne', volOf_one, inv_pow, one_le_inv_mul₀ (by positivity)] at this

private theorem exists_side : ∃ f : ℝ ≃o ℝ, ∀ a ≥ 0, f (volOf a) = a := by
  have m : StrictMono fun a => volOf (max a 0) + min a 0 := fun a b l => by
    obtain n | p := le_or_gt b 0; simpa [n, l.le.trans n]
    exact add_lt_add_of_lt_of_le (volOf_lt (by simp) (by grind)) (by grind)
  refine ⟨(m.orderIsoOfSurjective _ fun ℓ => ?_).symm, fun a n => (OrderIso.symm_apply_eq _).2 (show _ = volOf (max a 0) + min a 0 by simp [n])⟩
  exact mem_range_of_exists_le_of_exists_ge (by fun_prop) ⟨min ℓ 0, by simp⟩ ⟨max ℓ 1, by rw [volOf_of_one_le (by simp)]; simp⟩

@[irreducible] def sideOf (ℓ : ℝ) : ℝ := exists_side.choose (max ℓ 0)

theorem sideOf_volOf (n : 0 ≤ a) : sideOf (volOf a) = a := by rw [sideOf, max_eq_left (volOf_nonneg n), exists_side.choose_spec a n]
@[simp] theorem sideOf_zero : sideOf 0 = 0 := by simpa using sideOf_volOf le_rfl
theorem sideOf_of_nonpos (l : ℓ ≤ 0) : sideOf ℓ = 0 := .trans (by simp only [sideOf, max_eq_right l, max_self]) sideOf_zero
@[gcongr] theorem sideOf_mono (l : ℓ ≤ ℓ') : sideOf ℓ ≤ sideOf ℓ' := by unfold sideOf; gcongr
theorem sideOf_nonneg (ℓ) : 0 ≤ sideOf ℓ := (sideOf_of_nonpos (min_le_right ℓ 0)).ge.trans (sideOf_mono (min_le_left ..))
theorem volOf_sideOf (n : 0 ≤ ℓ) : volOf (sideOf ℓ) = ℓ :=
  exists_side.choose.injective (by rw [exists_side.choose_spec _ (sideOf_nonneg ℓ), sideOf, max_eq_left n])
theorem le_sideOf (ℓ) : ℓ ≤ sideOf ℓ := (le_total ℓ 0).elim (·.trans (sideOf_nonneg ℓ)) fun n => (volOf_sideOf n).ge.trans (volOf_le (sideOf_nonneg ℓ))
theorem sideOf_pos (p : 0 < ℓ) : 0 < sideOf ℓ := p.trans_le (le_sideOf ℓ)
theorem sideOf_of_one_le (l : 1 ≤ ℓ) : sideOf ℓ = ℓ := by simpa only [volOf_of_one_le l] using sideOf_volOf (zero_le_one.trans l)
@[simp] theorem sideOf_one : sideOf 1 = 1 := sideOf_of_one_le le_rfl
theorem sideOf_le_one (l : ℓ ≤ 1) : sideOf ℓ ≤ 1 := sideOf_one ▸ sideOf_mono l
@[fun_prop] theorem continuous_sideOf : Continuous sideOf := by unfold sideOf; exact (OrderIso.continuous _).comp (by fun_prop)
theorem sideOf_pow (n : 0 ≤ ℓ) (l : sideOf ℓ ≤ 2⁻¹) : sideOf ℓ ^ (datum.d + 1) = rayNum * ℓ := by
  have := rayNum_pos; nth_rw 2 [← volOf_sideOf n]; rw [volOf_of_le_half l]; field
theorem tendsto_sideOf : Tendsto sideOf (𝓝[>] 0) (𝓝[>] 0) :=
  (continuous_sideOf.tendsto' 0 0 sideOf_zero).inf (tendsto_principal_principal.2 fun _ => sideOf_pos)
theorem sideOf_le_iff (n : 0 ≤ a) : sideOf ℓ ≤ a ↔ ℓ ≤ volOf a :=
  ⟨fun l => (le_total ℓ 0).elim (·.trans (volOf_nonneg n)) fun p => volOf_sideOf p ▸ volOf_mono (sideOf_nonneg _) l,
    fun l => sideOf_volOf n ▸ sideOf_mono l⟩
theorem sideOf_le (n : 0 ≤ a) (o : a ≤ 1) (l : ℓ ≤ a ^ boxDim) : sideOf ℓ ≤ a := (sideOf_le_iff n).2 (l.trans (pow_le_volOf n o))

def positionBox (ξ : Posn) (a b : ℝ) : Set Posn := Ioo ξ.1 (ξ.1 + a) ×ˢ ball ξ.2 (b / 2)
def positionBoxOfClasses (ξ : Posn) (a b : ℝ) (S : Finset RayClass) : Set Posn := Ioo ξ.1 (ξ.1 + a) ×ˢ ball ξ.2.1 (b / 2) ×ˢ (S : Set RayClass)
def boxAt (ξ : Posn) (ℓ : ℝ) : Set Posn := {σ | σ.1 ∈ Ioo ξ.1 (ξ.1 + sideOf ℓ) ∧ dist σ.2 ξ.2 < sideOf ℓ / 2 ∧
  (σ.2.2 = ξ.2.2 ∨ |2 * (σ.1 - ξ.1) - sideOf ℓ| < sideOf ℓ * (2 * sideOf ℓ - 1))}

theorem mem_positionBoxOfClasses {S} : σ ∈ positionBoxOfClasses ξ a b S ↔ ξ.1 < σ.1 ∧ σ.1 < ξ.1 + a ∧ dist σ.2.1 ξ.2.1 < b / 2 ∧ σ.2.2 ∈ S := and_assoc
theorem isOpen_positionBoxOfClasses {S} : IsOpen (positionBoxOfClasses ξ a b S) := isOpen_Ioo.prod (isOpen_ball.prod (isOpen_discrete _))
theorem volume_positionBoxOfClasses {S} (p : 0 < b) : volume (positionBoxOfClasses ξ a b S) = .ofReal (a * (min 1 b ^ datum.d * (S.card / rayNum))) := by
  rw [positionBoxOfClasses, Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod, Posn.volume_ball _ p, RayClass.volume_finset,
    ENNReal.ofReal_mul' (by positivity), ENNReal.ofReal_mul' (by positivity)]; simp

def turnVol (b : ℝ) : ℝ := min 1 b ^ datum.d * if b ≤ 2⁻¹ then (rayNum : ℝ)⁻¹ else 1

theorem turnVol_pos (p : 0 < b) : 0 < turnVol b := by have := rayNum_pos; unfold turnVol; positivity
theorem turnVol_of_one_le (l : 1 ≤ b) : turnVol b = 1 := by simp [turnVol, l, show ¬b ≤ 2⁻¹ by linarith]
@[simp] theorem turnVol_two : turnVol 2 = 1 := turnVol_of_one_le one_le_two
theorem mul_turnVol (l : a ≤ 2⁻¹) : a * turnVol a = volOf a := by rw [volOf_of_le_half l, turnVol, ite_eq_left l, min_eq_right (by linarith)]; ring

theorem mem_positionBox : σ ∈ positionBox ξ a b ↔ ξ.1 < σ.1 ∧ σ.1 < ξ.1 + a ∧ dist σ.2 ξ.2 < b / 2 := and_assoc
theorem isOpen_positionBox : IsOpen (positionBox ξ a b) := isOpen_Ioo.prod isOpen_ball
theorem positionBox_eq : positionBox ξ a b = positionBoxOfClasses ξ a b (if b ≤ 2⁻¹ then {ξ.2.2} else .univ) := by
  ext σ; simp only [mem_positionBox, mem_positionBoxOfClasses, PositionAngleClass.dist_lt]; grind
theorem volume_positionBox (p : 0 < b) : volume (positionBox ξ a b) = .ofReal (a * turnVol b) := by
  rw [positionBox_eq, volume_positionBoxOfClasses p, turnVol]; split_ifs <;> simp

theorem mem_boxAt : σ ∈ boxAt ξ ℓ ↔ ξ.1 < σ.1 ∧ σ.1 < ξ.1 + sideOf ℓ ∧ dist σ.2 ξ.2 < sideOf ℓ / 2 ∧
    (σ.2.2 = ξ.2.2 ∨ |2 * (σ.1 - ξ.1) - sideOf ℓ| < sideOf ℓ * (2 * sideOf ℓ - 1)) := and_assoc
theorem boxAt_subset_positionBox : boxAt ξ ℓ ⊆ positionBox ξ (sideOf ℓ) (sideOf ℓ) := fun _ m => ⟨m.1, m.2.1⟩
theorem boxAt_eq_positionBox (c : sideOf ℓ ≤ 2⁻¹ ∨ 1 ≤ ℓ) : boxAt ξ ℓ = positionBox ξ (sideOf ℓ) (sideOf ℓ) :=
  boxAt_subset_positionBox.antisymm fun σ m => ⟨m.1, m.2, c.imp (fun l => PositionAngleClass.cls_eq (by linarith [mem_ball.1 m.2])) fun l =>
    lt_of_lt_of_le (b := sideOf ℓ) (by have := m.1; grind) (by nlinarith [le_sideOf ℓ])⟩
theorem mem_cubeAt (c : sideOf ℓ ≤ 2⁻¹) : σ ∈ boxAt ξ ℓ ↔ ξ.1 < σ.1 ∧ σ.1 < ξ.1 + sideOf ℓ ∧ dist σ.2 ξ.2 < sideOf ℓ / 2 :=
  boxAt_eq_positionBox (.inl c) ▸ mem_positionBox

theorem boxAt_eq_union : boxAt ξ ℓ = positionBoxOfClasses ξ (sideOf ℓ) (sideOf ℓ) {ξ.2.2} ∪
    positionBoxOfClasses (ξ + ((sideOf ℓ - sideOf ℓ * fillOf (sideOf ℓ)) / 2, 0)) (sideOf ℓ * fillOf (sideOf ℓ)) (sideOf ℓ) {ξ.2.2}ᶜ := by
  ext σ
  have n := sideOf_nonneg ℓ
  have : sideOf ℓ ≤ 2⁻¹ → sideOf ℓ * (2 * sideOf ℓ - 1) ≤ 0 := fun _ => by nlinarith
  simp only [mem_boxAt, mem_union, mem_positionBoxOfClasses, PositionAngleClass.dist_lt, fillOf, mul_min_of_nonneg _ _ n, mul_max_of_nonneg _ _ n, Prod.fst_add, Prod.snd_add,
    add_zero, Finset.mem_compl, Finset.mem_singleton, mul_one, mul_zero, abs_lt]
  generalize sideOf ℓ * _ = x at *
  by_cases e : σ.2.2 = ξ.2.2 <;> simp only [e] <;> grind

theorem isOpen_boxAt : IsOpen (boxAt ξ ℓ) := boxAt_eq_union ▸ isOpen_positionBoxOfClasses.union isOpen_positionBoxOfClasses
@[simp, measurability] theorem measurableSet_boxAt : MeasurableSet (boxAt ξ ℓ) := isOpen_boxAt.measurableSet
theorem boxAt_of_nonpos (l : ℓ ≤ 0) : boxAt ξ ℓ = ∅ := by simp [boxAt, sideOf_of_nonpos l]

theorem positionBox_eq_ball : positionBox ξ a a = ball (ξ + (a / 2, 0)) (a / 2) := by
  ext σ; simp only [mem_positionBox, mem_ball, Prod.dist_eq (x := σ), Prod.fst_add, Prod.snd_add, add_zero, Real.dist_eq, max_lt_iff, abs_lt]; grind
theorem boxAt_subset_ball : boxAt ξ ℓ ⊆ ball (ξ + (sideOf ℓ / 2, 0)) (sideOf ℓ / 2) := positionBox_eq_ball ▸ boxAt_subset_positionBox
theorem boxAt_eq_ball (c : sideOf ℓ ≤ 2⁻¹ ∨ 1 ≤ ℓ) : boxAt ξ ℓ = ball (ξ + (sideOf ℓ / 2, 0)) (sideOf ℓ / 2) := positionBox_eq_ball ▸ boxAt_eq_positionBox c

@[simp] theorem volume_boxAt : volume (boxAt ξ ℓ) = .ofReal ℓ := by
  obtain l | p := le_or_gt ℓ 0
  · simp [boxAt_of_nonpos l, l]
  have s := sideOf_pos p
  rw [boxAt_eq_union, measure_union (by simp +contextual [disjoint_left, mem_positionBoxOfClasses]) isOpen_positionBoxOfClasses.measurableSet, volume_positionBoxOfClasses s, volume_positionBoxOfClasses s,
    ← ENNReal.ofReal_add (by positivity) (by unfold fillOf; positivity), Finset.card_compl, Finset.card_singleton]
  exact congrArg _ (.trans (by rw [volOf]; push_cast; ring) (volOf_sideOf p.le))
@[simp] theorem real_boxAt (n : 0 ≤ ℓ) : volume.real (boxAt ξ ℓ) = ℓ := by simp [Measure.real, n]
instance : IsFiniteMeasure (volume.restrict (boxAt ξ ℓ)) := isFiniteMeasure_restrict.2 (by simp)
theorem integral_boxAt_const (n : 0 ≤ ℓ) (c : ℝ) : ∫ _ in boxAt ξ ℓ, c = ℓ * c := by simp [n]

theorem nonempty_boxAt (p : 0 < ℓ) : (boxAt ξ ℓ).Nonempty := nonempty_of_measure_ne_zero (μ := volume) (by simpa)
theorem dist_lt_of_mem_boxAt (m : σ ∈ boxAt ξ ℓ) : dist σ ξ < sideOf ℓ := by
  replace m := boxAt_subset_positionBox m
  simp only [mem_positionBox, Prod.dist_eq (x := σ), Real.dist_eq, max_lt_iff, abs_lt] at *; grind
theorem norm_lt_of_mem_boxAt (m : σ ∈ boxAt ξ ℓ) : ‖σ - ξ‖ < sideOf ℓ := dist_eq_norm σ ξ ▸ dist_lt_of_mem_boxAt m
theorem dist_lt_sideOf (m : σ ∈ boxAt ξ ℓ) (m' : σ' ∈ boxAt ξ ℓ) : dist σ σ' < sideOf ℓ := by
  linarith [dist_triangle_right σ σ' (ξ + (sideOf ℓ / 2, 0)), mem_ball.1 (boxAt_subset_ball m), mem_ball.1 (boxAt_subset_ball m')]
theorem cls_eq_of_mem_boxAt (m : σ ∈ boxAt ξ ℓ) (l : sideOf ℓ ≤ 2⁻¹) : σ.2.2 = ξ.2.2 := PositionAngleClass.cls_eq (by linarith [m.2.1])
theorem boxAt_subset_closedBall : boxAt ξ ℓ ⊆ closedBall ξ (sideOf ℓ) := fun _ m => (dist_lt_of_mem_boxAt m).le
theorem _root_.Continuous.integrableOn_boxAt {E : Type*} [NormedAddCommGroup E] {f : Posn → E} (c : Continuous f) : IntegrableOn f (boxAt ξ ℓ) :=
  (c.continuousOn.integrableOn_compact (isCompact_closedBall ..)).mono_set boxAt_subset_closedBall

theorem sub_mem_boxAt : σ - t ∈ boxAt ξ ℓ ↔ σ ∈ boxAt (ξ + t) ℓ := by
  simp only [mem_boxAt, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, dist_sub_eq_dist_add_left, sub_eq_iff_eq_add]; grind
theorem add_mem_boxAt : σ + t ∈ boxAt (ξ + t) ℓ ↔ σ ∈ boxAt ξ ℓ := by rw [← sub_mem_boxAt, add_sub_cancel_right]
theorem neg_mem_boxAt : -σ ∈ boxAt ξ ℓ ↔ σ ∈ boxAt (-ξ - (sideOf ℓ, 0)) ℓ := by
  simp only [mem_boxAt, Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg, sub_zero, dist_neg, neg_eq_iff_eq_neg]; grind

theorem integral_boxAt_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Posn → E) (t : Posn) :
    ∫ σ in boxAt ξ ℓ, f (σ + t) = ∫ σ in boxAt (ξ + t) ℓ, f σ := by
  rw [← (measurePreserving_add_right volume t).setIntegral_preimage_emb (measurableEmbedding_addRight t) f]
  congr 2; ext; exact add_mem_boxAt.symm

theorem boxAt_subset (a : ξ'.1 ≤ ξ.1) (b : ξ.1 + sideOf ℓ ≤ ξ'.1 + sideOf ℓ') (c : 2 * dist ξ.2 ξ'.2 + sideOf ℓ ≤ sideOf ℓ') (near : dist ξ.2 ξ'.2 < 4⁻¹) :
    boxAt ξ ℓ ⊆ boxAt ξ' ℓ' := fun σ ⟨⟨lo, hi⟩, t, f⟩ => by
  have := dist_triangle σ.2 ξ.2 ξ'.2; have := dist_nonneg (x := ξ.2) (y := ξ'.2)
  refine ⟨⟨by linarith, by linarith⟩, by linarith, f.imp (·.trans (PositionAngleClass.cls_eq near)) fun l => ?_⟩
  have := pos_of_mul_pos_right ((abs_nonneg _).trans_lt l) (sideOf_nonneg ℓ)
  have := mul_nonneg (show 0 ≤ sideOf ℓ' - sideOf ℓ by linarith) (show 0 ≤ sideOf ℓ' + sideOf ℓ - 1 by linarith)
  rw [abs_lt] at l ⊢; constructor <;> linarith
@[gcongr] theorem boxAt_mono (l : ℓ ≤ ℓ') : boxAt ξ ℓ ⊆ boxAt ξ ℓ' := boxAt_subset le_rfl (by gcongr) (by simpa using sideOf_mono l) (by simp)
theorem thickening_boxAt (l : δ ≤ 4⁻¹) : thickening δ (boxAt ξ ℓ) ⊆ boxAt (ξ - (δ, 0)) (volOf (sideOf ℓ + 2 * δ)) := fun σ h => by
  obtain ⟨y, m, k⟩ := mem_thickening_iff.1 h
  obtain ⟨t, rfl⟩ := add_left_surjective y σ
  rw [dist_self_add_left, Prod.norm_def, max_lt_iff, Real.norm_eq_abs, abs_lt] at k
  refine boxAt_subset ?_ ?_ ?_ ?_ (add_mem_boxAt.2 m) <;>
    simp only [sideOf_volOf (by linarith [sideOf_nonneg ℓ] : 0 ≤ sideOf ℓ + 2 * δ), Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, sub_zero, dist_self_add_left] <;> linarith
theorem closure_boxAt_ae_eq : closure (boxAt ξ ℓ) =ᵐ[volume] boxAt ξ ℓ := by
  obtain l | n := le_total ℓ 0; simp [boxAt_of_nonpos l]
  refine (ae_eq_of_subset_of_measure_ge subset_closure ?_ measurableSet_boxAt.nullMeasurableSet
    (isBounded_closedBall.subset boxAt_subset_closedBall).closure.measure_lt_top.ne).symm
  refine ge_of_tendsto (x := 𝓝[>] 0) (f := fun δ => .ofReal (volOf (sideOf ℓ + 2 * δ)))
    (((ENNReal.continuous_ofReal.comp (by fun_prop)).tendsto' 0 _ (by simp [volOf_sideOf n])).mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [Ioc_mem_nhdsGT (inv_pos.2 four_pos)] with δ m
  exact (measure_mono ((closure_subset_thickening m.1 _).trans (thickening_boxAt m.2))).trans_eq volume_boxAt
theorem null_frontier_boxAt : volume (frontier (boxAt ξ ℓ)) = 0 := isOpen_boxAt.frontier_eq ▸ (ae_eq_set.1 closure_boxAt_ae_eq).1
theorem disjoint_boxAt (d : ξ.1 + sideOf ℓ ≤ ξ'.1 ∨ ξ'.1 + sideOf ℓ' ≤ ξ.1) : Disjoint (boxAt ξ ℓ) (boxAt ξ' ℓ') :=
  disjoint_left.2 fun _ ⟨a, _⟩ ⟨b, _⟩ => by obtain d | d := d <;> linarith [a.1, a.2, b.1, b.2]
theorem disjoint_boxAt_of_dist (d : sideOf ℓ ≤ dist ξ ξ') : Disjoint (boxAt ξ ℓ) (boxAt ξ' ℓ) :=
  (ball_disjoint_ball (by simpa)).mono boxAt_subset_ball boxAt_subset_ball

theorem boxAt_ae_eq (l : 1 ≤ ℓ) : boxAt ξ ℓ =ᵐ[volume] Prod.fst ⁻¹' Icc ξ.1 (ξ.1 + ℓ) := by
  have v : volume (Prod.fst ⁻¹' Icc ξ.1 (ξ.1 + ℓ) : Set Posn) = .ofReal ℓ := by
    rw [Posn.measurePreserving_fst.measure_preimage nullMeasurableSet_Icc]; simp
  exact ae_eq_of_subset_of_measure_ge (fun σ m => sideOf_of_one_le l ▸ Ioo_subset_Icc_self m.1) (by simp [v]) measurableSet_boxAt.nullMeasurableSet (by simp [v])

theorem boxAt_eq (l : 1 < ℓ) : boxAt ξ ℓ = Prod.fst ⁻¹' Ioo ξ.1 (ξ.1 + ℓ) := by
  ext σ; have := Posn.norm_turn_le (σ.2 - ξ.2)
  simp only [boxAt_eq_positionBox (.inr l.le), mem_positionBox, sideOf_of_one_le l.le, dist_eq_norm, mem_preimage, mem_Ioo]; grind

end RankTwoForms
