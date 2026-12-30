import Gln.Reciprocity.FontaineMazur.Zeros.Defs
import Gln.Reciprocity.FontaineMazur.Cover.Divisor.Approximation

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff Pointwise

namespace FontaineMazurTheory.Zeros

open Cover

variable {K : Type} [Group K] [SheetGroup K] {D E F : Pt K → ℝ} {R : Pt K → Pt K → ℝ}

theorem contDiff_integral_coord (hD : IsTest D) {g : Pt.Ambient K × Pt.Ambient K → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ fun p => ∫ x, D x * g (p, x.coord) := by
  obtain ⟨f, hf, e⟩ := hD.smooth
  obtain ⟨r, pos, le⟩ := (hD.2.image Pt.continuous_coord).isBounded.exists_pos_norm_le
  let b : ContDiffBump (0 : Pt.Ambient K) := ⟨r, r + 1, pos, lt_add_one r⟩
  have emb := Pt.isClosedEmbedding_coord (K := K)
  let μ := (volume : Measure (Pt K)).map fun x => x.coord
  have : IsFiniteMeasureOnCompacts μ := ⟨fun C hC => by
    rw [emb.measurableEmbedding.map_apply]; exact (emb.isCompact_preimage hC).measure_lt_top⟩
  have h := contDiffOn_univ.1 (contDiffOn_convolution_right_with_param_comp (μ := μ) (n := ⊤) (ContinuousLinearMap.mul ℝ ℝ)
    (v := fun _ => 0) contDiffOn_const (g := fun p a => b a * g (p, -a)) isOpen_univ b.hasCompactSupport
    (fun p a _ h => by simp [image_eq_zero_of_notMem_tsupport h]) hf.continuous.locallyIntegrable
    ((b.contDiff.comp contDiff_snd).mul (hg.comp (contDiff_fst.prodMk contDiff_snd.neg))).contDiffOn)
  convert h using 2 with p
  rw [convolution_def, emb.integral_map]
  congr 1 with x
  by_cases hx : D x = 0
  · simp [← e, hx]
  · simp [← e, b.one_of_mem_closedBall (x := -x.coord) (by simpa using le _ ⟨x, subset_tsupport _ hx, rfl⟩)]

theorem mem_mul_tsupport {x y : Pt K} (hD : D x ≠ 0) (hE : E (x⁻¹ * y) ≠ 0) : y ∈ tsupport D * tsupport E :=
  ⟨x, subset_tsupport _ hD, _, subset_tsupport _ hE, mul_inv_cancel_left ..⟩

theorem isTest_conv (hD : IsTest D) (hE : IsTest E) : IsTest (conv D E) := by
  obtain ⟨f, hf, e⟩ := hE.smooth
  refine ⟨⟨_, contDiff_integral_coord hD (g := fun p => f (Pt.ambientMul (Pt.ambientInv p.2) p.1)) (by fun_prop),
    by simp [conv, e, Pt.coord_mul, Pt.coord_inv]⟩, .intro (IsCompact.mul hD.2 hE.2) fun y hy => ?_⟩
  refine integral_eq_zero_of_ae (.of_forall fun x => by_contra fun h => ?_)
  exact hy (mem_mul_tsupport (left_ne_zero_of_mul h) (right_ne_zero_of_mul h))

theorem integrable_test_mul (hD : IsTest D) (hF : Continuous F) : Integrable fun x => D x * F x := by
  simpa only [mul_comm] using hD.integrable_mul hF

theorem integral_test_comm (hD : IsTest D) (hE : IsTest E) (hR : Continuous fun p : Pt K × Pt K => R p.1 p.2) :
    ∫ x, D x * ∫ z, R x z * E z = ∫ z, E z * ∫ x, R x z * D x := by
  simp only [← integral_const_mul]
  rw [integral_integral_swap_of_hasCompactSupport (hD.continuous.fst'.mul (hR.mul hE.continuous.snd'))
    (.intro (IsCompact.prod hD.2 hE.2) fun p hp => by_contra fun h =>
      hp ⟨subset_tsupport _ (left_ne_zero_of_mul h), subset_tsupport _ (right_ne_zero_of_mul (right_ne_zero_of_mul h))⟩)]
  congr! 4; ring

theorem integral_mul_conv (hD : IsTest D) (hE : IsTest E) (hF : Continuous F) :
    ∫ y, F y * conv D E y = ∫ x, D x * ∫ z, F (x * z) * E z := by
  have := hD.continuous
  have := hE.continuous
  simp only [conv, ← integral_const_mul]
  rw [integral_integral_swap_of_hasCompactSupport (by unfold Function.uncurry; fun_prop)
    (.intro ((IsCompact.mul hD.2 hE.2).prod hD.2) fun p hp => by_contra fun h => ?_)]
  · congr 1 with x
    rw [← integral_mul_left_eq_self _ x]
    simp only [inv_mul_cancel_left, mul_left_comm]
  · have h := mul_ne_zero_iff.1 (right_ne_zero_of_mul h)
    exact hp ⟨mem_mul_tsupport h.1 h.2, subset_tsupport _ h.1⟩

theorem conv_assoc (hD : IsTest D) (hE : IsTest E) (hF : Continuous F) : conv (conv D E) F = conv D (conv E F) := by
  ext y
  simpa only [conv, mul_comm (F _), mul_inv_rev, mul_assoc] using
    integral_mul_conv hD hE (F := fun z => F (z⁻¹ * y)) (by fun_prop)

theorem deg_conv (hD : IsTest D) (hE : IsTest E) : deg (conv D E) = deg D * deg E := by
  simpa [deg, integral_mul_const] using integral_mul_conv hD hE (continuous_const (y := 1))

theorem reflect_conv (D E : Pt K → ℝ) : reflect (conv D E) = conv (reflect E) (reflect D) := by
  ext y
  simp only [conv, reflect_apply, ← integral_const_mul]
  rw [eq_comm, ← integral_mul_left_eq_self _ y]
  congr 1 with x
  have := x.frequency_pos₂
  simp; field_simp

theorem wt_conv (hD : IsTest D) (hE : IsTest E) : wt (conv D E) = wt D * wt E := by
  rw [← deg_reflect, reflect_conv, deg_conv hE.reflect hD.reflect, deg_reflect, deg_reflect, mul_comm]

theorem left_conv (x : Pt K) (D E : Pt K → ℝ) : left x (conv D E) = conv (left x D) E := by
  ext y
  simp only [conv, left_apply]
  rw [eq_comm, ← integral_mul_left_eq_self _ x]
  simp [mul_assoc]

theorem right_conv (x : Pt K) (D E : Pt K → ℝ) : right x (conv D E) = conv D (right x E) := by
  ext y
  simp only [conv, right_apply, ← integral_const_mul, mul_assoc, mul_left_comm]

theorem eq_of_integral_test (hE : Continuous E) (hF : Continuous F) (h : ∀ D, IsTest D → ∫ x, E x * D x = ∫ x, F x * D x)
    (x : Pt K) : E x = F x := by
  by_contra ne
  wlog lt : E x < F x
  · exact this hF hE (fun D hD => (h D hD).symm) x (Ne.symm ne) (lt_of_le_of_ne (not_lt.1 lt) (Ne.symm ne))
  obtain ⟨χ, hχ, -, one, le⟩ := exists_plateau (isCompact_singleton (x := x)) (isOpen_lt hE hF) (by simpa)
  have bump : IsBump fun y => (F y - E y) * χ y := by
    refine ⟨fun y => ?_, (hF.sub hE).mul hχ.continuous, hχ.hasCompactSupport.mul_left⟩
    by_cases hy : χ y = 0
    · simp [hy]
    · exact mul_nonneg (sub_pos.2 (le (subset_tsupport _ hy))).le (hχ.nonneg y)
  have := bump.deg_pos (x := x) (by simpa [one x rfl, sub_eq_zero] using lt.ne')
  simp [deg, sub_mul, integral_sub (hχ.integrable_mul hF) (hχ.integrable_mul hE), h χ hχ.1] at this

variable (Q : Form K)

theorem pairing_left (hD : IsTest D) (x y : Pt K) : Q (left x D) y = x.freq * Q D (x⁻¹ * y) := by
  rw [← Q.map_left hD, mul_inv_cancel_left]

theorem pairing_of_integral {W : Pt K → Pt K → ℝ} (hD : IsTest D) (hE : IsTest E) (hW : ∀ x, IsTest (W x))
    (hR : Continuous fun p : Pt K × Pt K => R p.1 p.2) (eq : ∀ x y, Q (W x) y = R x y)
    (h : ∀ F, Continuous F → ∫ y, F y * E y = ∫ x, D x * ∫ y, F y * W x y) (y : Pt K) : Q E y = ∫ x, D x * R x y := by
  refine eq_of_integral_test (F := fun y => ∫ x, D x * R x y) (Q.continuous hE) ?_ (fun F hF => ?_) y
  · refine (continuous_parametric_integral_of_continuous (μ := volume) (f := fun y x => D x * R x y)
      (hD.continuous.snd'.mul (hR.comp continuous_swap)) hD.2).congr fun y => ?_
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx]
  · rw [Q.symm hE hF, h _ (Q.continuous hF)]
    simp only [Q.symm hF (hW _), eq]
    rw [integral_test_comm hD hF hR]
    simp only [mul_comm]

theorem pairing_conv (hD : IsTest D) (hE : IsTest E) (y : Pt K) : Q (conv D E) y = ∫ x, D x * (x.freq * Q E (x⁻¹ * y)) := by
  have := Q.continuous hE
  refine pairing_of_integral Q hD (isTest_conv hD hE) hE.left (by fun_prop) (pairing_left Q hE) (fun F hF => ?_) y
  rw [integral_mul_conv hD hE hF]
  congr! 3 with x
  rw [eq_comm, ← integral_mul_left_eq_self _ x]
  simp

theorem pairing_conv_comm (hD : IsTest D) (hE : IsTest E) : Q (conv D E) 1 = Q (conv E D) 1 := by
  have := Q.continuous hD
  rw [pairing_conv Q hE hD, pairing_of_integral Q (R := fun x y => x.freq * Q D (y * x⁻¹)) hE (isTest_conv hD hE)
    (fun x => (hD.right x⁻¹).smul x.freq) (by fun_prop) (fun x y => by rw [Q.map_smul (hD.right _), Q.map_right hD]) fun F hF => ?_]
  · simp
  rw [integral_mul_conv hD hE hF, integral_test_comm hD hE (by fun_prop)]
  congr! 3 with x
  rw [eq_comm, ← integral_mul_right_eq_self _ x]
  simp [x.frequency_pos₂.ne']

theorem pairing_reflect (hD : IsTest D) (x : Pt K) : Q (reflect D) x = x.freq * Q D x⁻¹ := by
  have := Q.continuous hD
  refine eq_of_integral_test (F := fun x => x.freq * Q D x⁻¹) (Q.continuous hD.reflect) (by fun_prop) (fun F hF => ?_) x
  have h := pairing_conv_comm Q hD hF
  rw [pairing_conv Q hD hF, pairing_conv Q hF hD] at h
  rw [Q.symm hD.reflect hF, ← integral_inv_eq_self]
  convert h using 3 <;> simp <;> ring

def zeroPart (D : Pt K → ℝ) (x : Pt K) : ℝ := x.freq * deg D + wt D - Q D x

theorem trace_eq_zeroPart (D : Pt K → ℝ) : Q.trace D = zeroPart Q D 1 := by simp [zeroPart, Form.trace]

theorem continuous_zeroPart (hD : IsTest D) : Continuous (zeroPart Q D) := .sub (by fun_prop) (Q.continuous hD)

theorem zeroPart_add (hD : IsTest D) (hE : IsTest E) (x : Pt K) : zeroPart Q (D + E) x = zeroPart Q D x + zeroPart Q E x := by
  simp only [zeroPart, hD.deg_add hE, hD.wt_add hE, Q.map_add hD hE]; ring

theorem zeroPart_smul (hD : IsTest D) (a : ℝ) (x : Pt K) : zeroPart Q (a • D) x = a * zeroPart Q D x := by
  simp only [zeroPart, deg_smul, wt_smul, Q.map_smul hD]; ring

@[simp] theorem zeroPart_zero (x : Pt K) : zeroPart Q 0 x = 0 := by simpa using zeroPart_smul Q .zero 0 x

theorem zeroPart_left (hD : IsTest D) (x y : Pt K) : zeroPart Q (left x D) y = x.freq * zeroPart Q D (x⁻¹ * y) := by
  have := x.frequency_pos₂
  simp [zeroPart, pairing_left Q hD]; field_simp

theorem zeroPart_right (hD : IsTest D) (x y : Pt K) : zeroPart Q (right x D) y = zeroPart Q D (y * x) := by
  simp [zeroPart, Q.map_right hD, mul_assoc]

theorem zeroPart_reflect (hD : IsTest D) (x : Pt K) : zeroPart Q (reflect D) x = x.freq * zeroPart Q D x⁻¹ := by
  have := x.frequency_pos₂
  simp [zeroPart, pairing_reflect Q hD]; field_simp; ring

theorem integral_test_affine (hD : IsTest D) (hF : Continuous F) (a b : ℝ) :
    ∫ x, D x * (a + b * x.freq + F x) = a * deg D + b * wt D + ∫ x, D x * F x := by
  simp only [mul_add (D _) (a + _)]
  rw [integral_add (integrable_test_mul hD (by fun_prop)) (integrable_test_mul hD hF), deg, wt, ← integral_const_mul,
    ← integral_const_mul, ← integral_add (hD.integrable.const_mul a) (hD.integrable_wt.const_mul b)]
  congr! 3; ring

theorem zeroPart_conv (hD : IsTest D) (hE : IsTest E) (y : Pt K) :
    zeroPart Q (conv D E) y = ∫ x, D x * (x.freq * zeroPart Q E (x⁻¹ * y)) := by
  have := Q.continuous hE
  convert (integral_test_affine hD (F := fun x => -(x.freq * Q E (x⁻¹ * y))) (by fun_prop) (y.freq * deg E) (wt E)).symm using 1
  · simp only [zeroPart, deg_conv hD hE, wt_conv hD hE, pairing_conv Q hD hE, mul_neg, integral_neg]; ring
  · congr! 3 with x
    have := x.frequency_pos₂
    simp [zeroPart]; field_simp; ring

theorem trace_conv_comm (hD : IsTest D) (hE : IsTest E) : Q.trace (conv D E) = Q.trace (conv E D) := by
  simp only [Form.trace, deg_conv, wt_conv, hD, hE, pairing_conv_comm Q hD hE, mul_comm]

theorem trace_reflect (hD : IsTest D) : Q.trace (reflect D) = Q.trace D := by
  simp [trace_eq_zeroPart, zeroPart_reflect Q hD]

end FontaineMazurTheory.Zeros
