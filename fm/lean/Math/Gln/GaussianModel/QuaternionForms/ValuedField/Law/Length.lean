import Gln.GaussianModel.QuaternionForms.ValuedField.Law.Level

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory Valued.LengthLaw
open scoped ENNReal

variable {E E' R : Type} [VField E] [VField E'] [NRing R] {a b e f : E} {a' : E'} {s s' r ε : ℝ} {n : ℕ} {ι : Type*}

theorem len_le_of_rks (h : ∀ s, 0 < s → rks s a' ≤ rks s a) : len a ≤ len a' :=
  setLIntegral_mono' measurableSet_Ioi fun s p => ENNReal.ofReal_le_ofReal (sub_le_sub_left (h s p) _)

theorem poleAt_le_of_rks (h : ∀ r, r < s → rks r a' ≤ rks r a) : poleAt s a' ≤ poleAt s a :=
  setLIntegral_mono' measurableSet_Iio fun s p => ENNReal.ofReal_le_ofReal (h s p)

theorem Divides.len_le (h : a ∣ᵥ b) : len a ≤ len b := len_le_of_rks fun s _ => h.rks_le s
@[simp] theorem len_smul (g : 𝔖) : len (g • a) = len a := by simp [len]
@[simp] theorem pole_smul (g : 𝔖) : pole (g • a) = pole a := by simp [pole]
@[simp] theorem poleAt_smul (g : 𝔖) : poleAt s (g • a) = poleAt s a := by simp [poleAt]
@[simp] theorem mean_smul (g : 𝔖) : mean (g • a) = mean a := by simp [mean]
@[simp] theorem ell_smul (g : 𝔖) : ell (g • a) = ell a := by simp [ell]
@[simp] theorem len_neg : len (-a) = len a := by simp [len]
@[simp] theorem pole_neg : pole (-a) = pole a := by simp [pole]
@[simp] theorem poleAt_neg : poleAt s (-a) = poleAt s a := by simp [poleAt]
@[simp] theorem ValuedFieldHom.len_map (φ : E →ᵥ E') : len (φ a) = len a := by simp [len]
@[simp] theorem ValuedFieldHom.pole_map (φ : E →ᵥ E') : pole (φ a) = pole a := by simp [pole]
@[simp] theorem ValuedFieldHom.poleAt_map (φ : E →ᵥ E') : poleAt s (φ a) = poleAt s a := by simp [poleAt]
@[simp] theorem ValuedFieldHom.mean_map (φ : E →ᵥ E') : mean (φ a) = mean a := by simp [mean]
@[simp] theorem ValuedFieldHom.ell_map (φ : E →ᵥ E') : ell (φ a) = ell a := by simp [ell]

namespace Valued.LengthLaw

theorem ofReal_lenTo (s : ℝ) (a : E) : .ofReal (lenTo s a) = ∫⁻ r in Ioc 0 s, .ofReal (1 - rks r a) :=
  ofReal_integral_eq_lintegral_ofReal (intervalIntegrable_const.sub (integrable_rks a 0 s)).1 (.of_forall fun _ => by simp)

theorem len_eq_add (p : 0 ≤ s) (a : E) : len a = .ofReal (lenTo s a) + ∫⁻ r in Ioi s, .ofReal (1 - rks r a) := by
  rw [ofReal_lenTo, ← lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same, Ioc_union_Ioi_eq_Ioi p, len]

theorem poleAt_eq_add (l : s ≤ r) (a : E) : poleAt r a = poleAt s a + .ofReal (area s r a) := by
  rw [area, intervalIntegral.integral_of_le l, ofReal_integral_eq_lintegral_ofReal (integrable_rks a s r).1 (.of_forall fun _ => by simp)]
  simp only [poleAt, setLIntegral_congr Iio_ae_eq_Iic]
  rw [← lintegral_union measurableSet_Ioc (Iic_disjoint_Ioc le_rfl), Iic_union_Ioc_eq_Iic l]

theorem poleAt_le_shift (h : ∀ x, rks x a ≤ rks (x - r) b) (s : ℝ) : poleAt s a ≤ poleAt (s - r) b := by
  rw [poleAt, poleAt, ← (measurePreserving_sub_right volume r).setLIntegral_comp_preimage (s := Iio (s - r)) measurableSet_Iio (by fun_prop),
    preimage_sub_const_Iio, sub_add_cancel]
  exact lintegral_mono fun x => ENNReal.ofReal_le_ofReal (h x)

end Valued.LengthLaw

theorem lenTo_le_len (s : ℝ) (a : E) : .ofReal (lenTo s a) ≤ len a := ofReal_lenTo s a ▸ lintegral_mono_set Ioc_subset_Ioi_self

theorem len_eq_iSup (a : E) : len a = ⨆ n : ℕ, .ofReal (lenTo n a) := by
  simp only [ofReal_lenTo]
  rw [← setLIntegral_iUnion_of_directed _ (Monotone.directed_le fun m n l => Ioc_subset_Ioc_right (Nat.cast_le.2 l)),
    iUnion_Ioc_eq_Ioi_self_iff.2 fun x _ => exists_nat_ge x, len]

theorem tendsto_lenTo (a : E) : Tendsto (fun s => ENNReal.ofReal (lenTo s a)) atTop (𝓝 (len a)) := by
  convert tendsto_atTop_iSup fun _ _ l => ENNReal.ofReal_le_ofReal (lenTo_mono a l)
  exact le_antisymm (len_eq_iSup a ▸ iSup_le fun n => le_iSup (fun s => ENNReal.ofReal (lenTo s a)) n) (iSup_le (lenTo_le_len · a))

@[simp] theorem NHom.len_pt (x : R →ᵣ 𝒪 E) (a : R) : x.pt.len a = len (x a : E) := (len_eq_iSup _).symm

theorem len_eq_lenTo (h : rks s a = 1) : len a = .ofReal (lenTo s a) := by
  refine tendsto_nhds_unique (tendsto_lenTo a) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop s, eventually_ge_atTop 0] with r l q
  rcases le_total s 0 with p | p
  · simpa [lenTo_of_nonpos p, rks_one_mono h p] using lenTo_le_mul q a
  · rw [(rks_eq_one_iff_lenTo p l).1 h]

@[simp] theorem len_zero : len (0 : E) = ∞ := by simp [len]
@[simp] theorem len_one : len (1 : E) = 0 := by simp [len_eq_iSup]

theorem isUnit_of_len (h : len a ≠ ∞) : IsUnit a := by
  have l : ∫⁻ _ : ℝ in Ioi 0, .ofReal (1 - ‖a‖) ≤ len a := lintegral_mono fun s => ENNReal.ofReal_le_ofReal (sub_le_sub_left (rks_le_rank s a) _)
  exact isUnit_iff_rank.2 ((rank_le_one a).antisymm (by simpa [ENNReal.mul_eq_top] using ne_top_of_le_ne_top h l))

theorem len_eq_zero_iff : len a = 0 ↔ rks 0 a = 1 := by
  refine ⟨fun h => (rks_eq_one_iff_lenTo le_rfl one_pos).2 ?_, fun h => by simp [len_eq_lenTo h, lenTo_of_nonpos]⟩
  exact le_antisymm (by simpa [h, lenTo_of_nonpos] using lenTo_le_len 1 a) (lenTo_mono a zero_le_one)

@[simp] theorem 𝒪.len_eq_zero {a : 𝒪 E} : len (a : E) = 0 ↔ IsUnit a := by simp [len_eq_zero_iff, 𝒪.isUnit_iff_within, within_iff_rks]

theorem le_len (h : s ≤ v a) : .ofReal s ≤ len a := by
  rcases le_total s 0 with p | p
  · simp [ENNReal.ofReal_of_nonpos p]
  · simpa [lenTo_eq_self p h] using lenTo_le_len s a

theorem Within.len_le (h : Within s s' a) : len a ≤ .ofReal s' := by
  rw [len_eq_lenTo (h.rks_eq_one le_rfl), ENNReal.ofReal_le_ofReal_iff']
  exact (le_total 0 s').imp (lenTo_le · a) fun p => (lenTo_of_nonpos p a).le

theorem len_eq_lenTo_add_poleAt (i : a * b = 1) (p : 0 ≤ s) : len a = .ofReal (lenTo s a) + poleAt (-s) b := by
  rw [len_eq_add p, poleAt, ← (Measure.measurePreserving_neg volume).setLIntegral_comp_preimage (s := Iio (-s)) measurableSet_Iio (by fun_prop),
    neg_preimage, neg_Iio, neg_neg]
  congr 1
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [(monotone_rks a).countable_not_continuousAt.ae_notMem volume] with x c
  have : rks x a ≤ 1 - rks (-x) b := le_of_tendsto ((not_not.1 c).continuousWithinAt (s := Iio x))
    (eventually_nhdsWithin_of_forall fun y (l : y < x) => le_sub_iff_add_le.2 (rks_add_rks_inverse_le i (by linarith)))
  congr 1
  linarith [le_rks_add_rks_inverse i (add_neg_cancel x).ge]

theorem len_eq_pole (i : a * b = 1) : len a = pole b := by simp [len_eq_lenTo_add_poleAt i le_rfl, lenTo_of_nonpos, pole_eq_poleAt]

@[gcongr] theorem poleAt_mono (a : E) (l : s ≤ r) : poleAt s a ≤ poleAt r a := lintegral_mono_set (Iio_subset_Iio l)

theorem poleAt_le_add (s r : ℝ) (a : E) : poleAt r a ≤ poleAt s a + .ofReal ((r - s) * rks r a) := by
  rcases le_total s r with l | l
  · grw [poleAt_eq_add l, area_le]
  · exact le_add_right (poleAt_mono a l)

theorem add_le_poleAt (l : s ≤ r) (a : E) : poleAt s a + .ofReal ((r - s) * rks s a) ≤ poleAt r a := by grw [poleAt_eq_add l, le_area]

@[simp] theorem poleAt_zero : poleAt s (0 : E) = 0 := by simp [poleAt]

theorem poleAt_eq_zero : poleAt s a = 0 ↔ s ≤ v a := by
  rw [le_v_iff_rks]
  refine ⟨fun h r l => ?_, fun h => by simpa using poleAt_le_of_rks (a := (0 : E)) (a' := a) (s := s) fun r l => by simp [h r l]⟩
  have : (s - r) * rks r a ≤ 0 := by simpa [h] using le_add_self.trans (add_le_poleAt l.le a)
  nlinarith [rks_nonneg r a]

@[simp] theorem pole_eq_zero : pole a = 0 ↔ 0 ≤ v a := poleAt_eq_zero
@[simp] theorem pole_zero : pole (0 : E) = 0 := by simp
@[simp] theorem pole_one : pole (1 : E) = 0 := by simp
@[simp] theorem 𝒪.pole_coe (a : 𝒪 E) : pole (a : E) = 0 := by simp

theorem poleAt_ne_top : poleAt s a ≠ ∞ ↔ pole a ≠ ∞ :=
  have h s r (h : poleAt s a ≠ ∞) : poleAt r a ≠ ∞ := ne_top_of_le_ne_top (by finiteness) (poleAt_le_add s r a)
  ⟨h s 0, h 0 s⟩

theorem poleAt_le_of_le_v (h : r ≤ v a) (s : ℝ) : poleAt s a ≤ .ofReal ((s - r) * rks s a) := by
  simpa [poleAt_eq_zero.2 h] using poleAt_le_add r s a

theorem poleAt_eq_sub_lenTo (h : 0 ≤ v a) (s : ℝ) : poleAt s a = .ofReal (s - lenTo s a) := by
  rcases le_total s 0 with p | p
  · simp [poleAt_eq_zero.2 (le_v_of_le h p), lenTo_of_nonpos, p]
  · simp [poleAt_eq_add p, poleAt_eq_zero.2 h, lenTo_eq p]

theorem poleAt_add_lenTo (p : 0 ≤ s) (a : E) : poleAt s a + .ofReal (lenTo s a) = pole a + .ofReal s := by
  rw [poleAt_eq_add p, add_assoc, ← ENNReal.ofReal_add (area_nonneg p a) (lenTo_nonneg ..), lenTo_eq p, add_sub_cancel, pole_eq_poleAt]

theorem tendsto_poleAt_atBot (h : pole a ≠ ∞) : Tendsto (poleAt · a) atBot (𝓝 0) := by
  have := tendsto_measure_iInter_atBot (μ := volume.withDensity fun r => .ofReal (rks r a)) (fun _ => nullMeasurableSet_Iio) monotone_Iio
    ⟨0, by rwa [withDensity_apply']⟩
  simpa [comp_def, withDensity_apply', poleAt, show ⋂ x : ℝ, Iio x = ∅ from iInter_eq_empty_iff.2 fun x => ⟨x, lt_irrefl x⟩] using this

theorem poleAt_mul_le_of_left (h : r ≤ v a) (s : ℝ) (b : E) : poleAt s (a * b) ≤ poleAt (s - r) b :=
  poleAt_le_shift (rks_mul_le_of_left h · b) s

theorem poleAt_mul_le_of_right (h : r ≤ v b) (s : ℝ) (a : E) : poleAt s (a * b) ≤ poleAt (s - r) a :=
  poleAt_le_shift (rks_mul_le_of_right h · a) s

theorem Within.poleAt_mul_left (h : Within r r a) (s : ℝ) (b : E) : poleAt s (a * b) = poleAt (s - r) b :=
  (poleAt_mul_le_of_left h.le s b).antisymm (by simpa using poleAt_le_shift (r := -r) (fun x => by simp [h.rks_mul_left]) (s - r))

theorem Within.poleAt_mul_right (h : Within r r a) (s : ℝ) (b : E) : poleAt s (b * a) = poleAt (s - r) b :=
  (poleAt_mul_le_of_right h.le s b).antisymm (by simpa using poleAt_le_shift (r := -r) (fun x => by simp [h.rks_mul_right]) (s - r))

namespace Valued.LengthLaw

theorem pole_ne_top (h : s ≤ v a) : pole a ≠ ∞ := poleAt_ne_top.1 (poleAt_eq_zero.2 h ▸ ENNReal.zero_ne_top)
theorem len_inverse (u : IsUnit a) : len (Ring.inverse a) = pole a := len_eq_pole (Ring.inverse_mul_cancel a u)
theorem pole_inverse (u : IsUnit a) : pole (Ring.inverse a) = len a := (len_eq_pole (Ring.mul_inverse_cancel a u)).symm

theorem toReal_poleAt (h : pole a ≠ ∞) (l : s ≤ r) : (poleAt r a).toReal = (poleAt s a).toReal + area s r a := by
  rw [poleAt_eq_add l, ENNReal.toReal_add (poleAt_ne_top.2 h) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (area_nonneg l a)]

theorem sub_poleAt (h : pole a ≠ ∞) (p : 0 ≤ s) : s - (poleAt s a).toReal = lenTo s a - (pole a).toReal := by
  rw [toReal_poleAt h p, lenTo_eq p, pole_eq_poleAt]; ring

theorem mean_eq_add (h : HasMean a) (p : 0 ≤ s) : mean a = s - (poleAt s a).toReal + (poleAt (-s) (Ring.inverse a)).toReal := by
  have e := len_eq_lenTo_add_poleAt (Ring.mul_inverse_cancel a (isUnit_of_len h.len)) p
  rw [sub_poleAt h.pole p, mean, e, ENNReal.toReal_add ENNReal.ofReal_ne_top (ENNReal.add_ne_top.1 (e ▸ h.len)).2,
    ENNReal.toReal_ofReal (lenTo_nonneg ..)]
  ring

theorem ell_eq_top (h : pole a ≠ ∞) : ell a = ⊤ ↔ len a = ∞ := by
  rw [ell, ← EReal.coe_ennreal_toReal h]
  by_cases k : len a = ∞
  · simp [k]
  · simp only [← EReal.coe_ennreal_toReal k, ← EReal.coe_sub, EReal.coe_ne_top, k]

end Valued.LengthLaw

theorem ell_eq_len (h : 0 ≤ v a) : ell a = len a := by simp [ell, pole_eq_zero.2 h]
theorem mean_eq_len (h : 0 ≤ v a) : mean a = (len a).toReal := by simp [mean, pole_eq_zero.2 h]
@[simp] theorem mean_one : mean (1 : E) = 0 := by simp [mean]

theorem tendsto_ell (h : pole a ≠ ∞) : Tendsto (fun s : ℝ => ((s - (poleAt s a).toReal : ℝ) : EReal)) atTop (𝓝 (ell a)) := by
  have := (EReal.continuousAt_add (p := (len a, (-(pole a).toReal : ℝ))) (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))).tendsto.comp
    ((EReal.tendsto_coe_ennreal.2 (tendsto_lenTo a)).prodMk_nhds tendsto_const_nhds)
  rw [ell, ← EReal.coe_ennreal_toReal h]
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with s p
  rw [sub_poleAt h p]
  simp [sub_eq_add_neg]

theorem monotone_sub_poleAt (a : E) : Monotone fun s : ℝ => s - (poleAt s a).toReal := fun s r l => by
  by_cases h : pole a = ∞
  · simpa [not_iff_not.1 poleAt_ne_top |>.2 h]
  · dsimp only; linarith [toReal_poleAt h l, area_le_sub l a]

theorem Valued.LengthLaw.sub_poleAt_le (h : pole a ≠ ∞) (s : ℝ) : (s - (poleAt s a).toReal : ℝ) ≤ ell a :=
  (EReal.coe_strictMono.monotone.comp (monotone_sub_poleAt a)).ge_of_tendsto (tendsto_ell h) s

theorem v_le_ell (a : E) : v a ≤ ell a :=
  EReal.ge_of_forall_gt_iff_ge.1 fun s l => by simpa [poleAt_eq_zero.2 l.le] using sub_poleAt_le (pole_ne_top l.le) s

theorem HasMean.ell_eq (h : HasMean a) : ell a = mean a := by simp [ell, mean, EReal.coe_ennreal_toReal h.len, EReal.coe_ennreal_toReal h.pole]

theorem HasMean.inverse (h : HasMean a) : HasMean (Ring.inverse a) :=
  ⟨len_inverse (isUnit_of_len h.len) ▸ h.pole, pole_inverse (isUnit_of_len h.len) ▸ h.len⟩

theorem mean_inverse (u : IsUnit a) : mean (Ring.inverse a) = -mean a := by simp [mean, len_inverse u, pole_inverse u]
theorem Within.hasMean (h : Within s s' a) : HasMean a := ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top h.len_le, pole_ne_top h.le⟩

theorem Within.mean_eq (h : Within s s' a) : mean a = s' - ∫ r in s..s', rks r a := by
  have l := le_max_left s' 0
  have k := le_area s' (max s' 0) a
  rw [h.rks_eq_one le_rfl] at k
  rw [mean_eq_add h.hasMean (le_max_right s' 0), poleAt_eq_zero.2 (h.mono le_rfl l).inv, toReal_poleAt h.hasMean.pole (h.le_bound.trans l),
    poleAt_eq_zero.2 h.le, ENNReal.toReal_zero, ← area]
  linarith [area_add s s' (max s' 0) a, area_le_sub l a]

theorem Within.mean_mem (h : Within s s' a) : mean a ∈ Icc s s' := by
  rw [h.mean_eq, ← area]
  constructor <;> linarith [area_nonneg h.le_bound a, area_le_sub h.le_bound a]

theorem within_of_ell_le (h : s ≤ v a) (k : ell a ≤ s) : Within s s a := by
  have := EReal.coe_le_coe_iff.1 ((sub_poleAt_le (pole_ne_top h) (s + 1)).trans k)
  rw [toReal_poleAt (pole_ne_top h) (lt_add_one s).le, poleAt_eq_zero.2 h, ENNReal.toReal_zero] at this
  exact within_iff_rks.2 ⟨h, rks_eq_one_of_area (lt_add_one s) (by linarith)⟩

end QuaternionForms
