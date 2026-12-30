import Gln.Reciprocity.FontaineMazur.WeilPairing.Defs

noncomputable section

open MeasureTheory Real Set Filter Topology DirichletCharacter

namespace FontaineMazurTheory.Weil

variable {b C : ℝ} {D G : ℝ → ℝ} {s : ℂ}

def oddOne (n : ℕ) : ℝ := if Odd n then 1 else 0

@[simp] theorem oddOne_zero : oddOne 0 = 0 := by simp [oddOne]

@[simp] theorem oddOne_one : oddOne 1 = 1 := by simp [oddOne]

theorem oddOne_nonneg (n : ℕ) : 0 ≤ oddOne n := by unfold oddOne; positivity

theorem oddOne_le_one (n : ℕ) : oddOne n ≤ 1 := by grind [oddOne]

theorem oddOne_mul (m n : ℕ) : oddOne (m * n) = oddOne m * oddOne n := by
  simp only [oddOne, Nat.odd_mul]
  grind

theorem ofReal_oddOne (n : ℕ) : (oddOne n : ℂ) = (1 : DirichletCharacter ℂ 2) n := by
  have unit : IsUnit (n : ZMod 2) ↔ Odd n := by rw [ZMod.isUnit_iff_coprime, Nat.coprime_two_right]
  by_cases h : Odd n
  · simp [oddOne, h, MulChar.one_apply (unit.2 h)]
  · simp [oddOne, h, MulChar.map_nonunit _ (mt unit.1 h)]

structure RightIntegrable (D : ℝ → ℝ) : Prop where
  continuous : Continuous D
  integrable : ∀ σ > 0, Integrable fun u => |D u| * exp (σ * u)

namespace RightIntegrable

theorem of_bounded (cont : Continuous D) (le : ∀ u, |D u| ≤ C) (zero : ∀ u, b ≤ u → D u = 0) :
    RightIntegrable D := by
  refine ⟨cont, fun σ pos => IntegrableOn.integrable_of_forall_notMem_eq_zero (s := Iic b) ?_
    fun u hu => by simp [zero u (le_of_not_ge hu)]⟩
  exact (integrableOn_exp_mul_Iic pos b).bdd_mul (c := C) cont.abs.aestronglyMeasurable
    (.of_forall (by simpa))

theorem integrable_cexp (hD : RightIntegrable D) (hs : 0 < s.re) :
    Integrable fun u : ℝ => D u * Complex.exp (s * u) :=
  have := hD.1
  (hD.2 _ hs).mono' (by fun_prop) (.of_forall fun u => by simp [Complex.norm_exp])

theorem differentiableAt (hD : RightIntegrable D) (hs : 0 < s.re) :
    DifferentiableAt ℂ (transform D) s := by
  have := hD.1
  obtain ⟨δ, pos, eq⟩ : ∃ δ > 0, s.re = 3 * δ := ⟨s.re / 3, by positivity, by ring⟩
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun (z : ℂ) (u : ℝ) => D u * Complex.exp (z * u))
    (F' := fun z u => D u * (Complex.exp (z * u) * u))
    (Complex.continuous_re.continuousAt.preimage_mem_nhds
      (Ioo_mem_nhds (a := 2 * δ) (b := 4 * δ) (by linarith) (by linarith)))
    (.of_forall fun z => by fun_prop) (hD.integrable_cexp hs) (by fun_prop)
    (.of_forall fun u z ⟨low, high⟩ => ?_)
    (((hD.2 δ pos).add (hD.2 (5 * δ) (by positivity))).div_const δ)
    (.of_forall fun u z _ => (hasDerivAt_mul_const _).cexp.const_mul _)).2.differentiableAt
  have h : |u| * δ ≤ exp (|u| * δ) := by linarith [add_one_le_exp (|u| * δ)]
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp, Complex.re_mul_ofReal,
    Pi.add_apply, le_div_iff₀ pos, ← mul_add, mul_assoc]
  gcongr
  refine (mul_le_mul_of_nonneg_left h (exp_nonneg _)).trans ?_
  rw [← exp_add]
  obtain ⟨e, sign⟩ | ⟨e, sign⟩ := abs_cases u <;> rw [e]
  · exact le_add_of_nonneg_of_le (exp_nonneg _) (exp_le_exp.2 (by nlinarith))
  · exact le_add_of_le_of_nonneg (exp_le_exp.2 (by nlinarith)) (exp_nonneg _)

theorem transform_of_hasSum (hG : RightIntegrable G)
    (h : ∀ u, HasSum (fun n : ℕ => oddOne n * G (u + log n)) (D u)) (hs : 1 < s.re) :
    transform D s = LFunctionTrivChar 2 s * transform G s := by
  let f (u : ℝ) : ℂ := G u * Complex.exp (s * u)
  let c := LSeries.term (fun n : ℕ => (1 : DirichletCharacter ℂ 2) n) s
  have int : Integrable f := hG.integrable_cexp (by linarith)
  have sum := integral_tsum_of_summable_integral_norm
    (fun n : ℕ => (int.comp_add_right (log n)).const_mul (c n)) (by
      simp only [norm_mul (c _), integral_const_mul, integral_add_right_eq_self (‖f ·‖)]
      exact (Summable.norm (LSeriesSummable_of_one_lt_re _ hs)).mul_right _)
  simp only [integral_const_mul, integral_add_right_eq_self f, tsum_mul_right] at sum
  rw [LFunctionTrivChar, LFunction_eq_LSeries _ hs]
  refine .trans (integral_congr_ae (.of_forall fun u => ?_)) sum.symm
  refine ((Complex.hasSum_ofReal.2 (h u)).mul_right _).tsum_eq.symm.trans (tsum_congr fun n => ?_)
  obtain rfl | ne := eq_or_ne n 0
  · simp [c]
  simp only [c, f, LSeries.term_of_ne_zero ne, ← ofReal_oddOne,
    Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.2 ne), Complex.ofReal_mul, Complex.ofReal_add,
    Complex.natCast_log, mul_add, Complex.exp_add]
  field_simp

theorem hat_eq_zero (hG : RightIntegrable G) (hD : RightIntegrable D)
    (h : ∀ u, HasSum (fun n : ℕ => oddOne n * G (u + log n)) (D u)) {t : ℝ}
    (ht : riemannZeta (1 / 2 + t * Complex.I) = 0) : hat D t = 0 := by
  obtain ⟨e, sq, sign⟩ : ∃ e : ℝ, e * e = 1 ∧ 0 ≤ e * t :=
    (le_total 0 t).elim (fun h => ⟨1, by simpa⟩) fun h => ⟨-1, by simpa⟩
  let U : Set ℂ := {z | 0 < z.re} ∩ {z | z.re - e * z.im < 1}
  have isOpen : IsOpen U :=
    (isOpen_lt (by fun_prop) (by fun_prop)).inter (isOpen_lt (by fun_prop) (by fun_prop))
  have convex : Convex ℝ U := (convex_halfSpace_re_gt 0).inter
    (convex_halfSpace_lt (Complex.reLm - e • Complex.imLm).isLinear 1)
  have ne {z} (hz : z ∈ U) : z ≠ 1 := by rintro rfl; simp [U] at hz
  have mem : 1 / 2 + t * Complex.I ∈ U := by simp [U]; linarith
  have eq : EqOn (transform D) (fun z => LFunctionTrivChar 2 z * transform G z) U := by
    refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (z₀ := ⟨2, 2 * e⟩)
      (DifferentiableOn.analyticOnNhd
        (fun z hz => (hD.differentiableAt hz.1).differentiableWithinAt) isOpen)
      (DifferentiableOn.analyticOnNhd (fun z hz => ((differentiableAt_LFunction _ z (.inl (ne hz))).mul
        (hG.differentiableAt hz.1)).differentiableWithinAt) isOpen)
      convex.isPreconnected (by simp [U]; linarith) ?_
    exact ((Complex.continuous_re.tendsto _).eventually (lt_mem_nhds one_lt_two)).mono
      fun z => hG.transform_of_hasSum h
  rw [hat, eq mem]
  simp only [LFunctionTrivChar_eq_mul_riemannZeta (ne mem), ht, mul_zero, zero_mul]

end RightIntegrable

end FontaineMazurTheory.Weil
