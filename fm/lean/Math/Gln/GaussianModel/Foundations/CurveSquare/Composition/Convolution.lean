import Gln.GaussianModel.Foundations.CurveSquare.Profile

noncomputable section
namespace GaussianFoundations.Rules.Compose
open MeasureTheory GaussianFoundations.Flow Pointwise
variable {Z : Flow} {φ ψ : Z → ℝ}

theorem conv_smul (s t : ℝ) : conv (s • φ) (t • ψ) = (s * t) • conv φ ψ := by
  ext z; simp only [conv, Pi.smul_apply, smul_eq_mul, ← integral_const_mul, mul_mul_mul_comm s]

theorem conv_term_eq_zero {z : Z} (n : z ∉ tsupport φ * tsupport ψ) (y : Z) : φ (z * y⁻¹) * ψ y = 0 := by
  by_contra h
  exact n ⟨_, subset_tsupport _ (left_ne_zero_of_mul h), _, subset_tsupport _ (right_ne_zero_of_mul h), by simp⟩

theorem exists_norm_le (o : IsOpenProfile φ) : ∃ M, ∀ z, ‖φ z‖ ≤ M := o.bdd.imp fun _ h z => (Real.norm_of_nonneg (o.1 z)).trans_le (h ⟨z, rfl⟩)

variable (o : IsOpenProfile φ) (p : IsProfile ψ)
include o p

theorem integrable_conv (z : Z) : Integrable fun y => φ (z * y⁻¹) * ψ y :=
  (exists_norm_le o).elim fun _ h => p.2.bdd_mul (o.lsc.measurable.comp (by fun_prop)).aestronglyMeasurable (.of_forall fun _ => h _)

theorem continuous_conv (c : Continuous φ) : Continuous (conv φ ψ) :=
  (exists_norm_le o).elim fun M h => continuous_of_dominated (fun z => (integrable_conv o p z).1)
    (fun _ => .of_forall fun _ => norm_mul_le_of_le (h _) le_rfl) (p.2.norm.const_mul M) (.of_forall fun _ => by fun_prop)

theorem isOpen_conv : IsOpenProfile (conv φ ψ) where
  nonneg _ := integral_nonneg fun _ => mul_nonneg (o.1 _) (p.1 _)
  lsc z t l := by
    obtain ⟨f, m, w, lim⟩ := o.exists_seq
    have i n := integrable_conv (w n).isOpen p
    obtain ⟨n, h⟩ := ((integral_tendsto_of_tendsto_of_monotone (i · z) (integrable_conv o p z)
      (.of_forall fun y _ _ l => mul_le_mul_of_nonneg_right (m l _) (p.1 y)) (.of_forall fun _ => (lim _).mul_const _)).eventually_const_lt l).exists
    exact (((continuous_conv (w n).isOpen p (w n).2).tendsto z).eventually_const_lt h).mono fun z h =>
      h.trans_le (integral_mono (i n z) (integrable_conv o p z) fun y => mul_le_mul_of_nonneg_right ((w n).le o _) (p.1 y))
  bdd := o.bdd.elim fun M h => ⟨_, Set.forall_mem_range.2 fun z =>
    integral_mono (integrable_conv o p z) (p.2.const_mul M) fun y => mul_le_mul_of_nonneg_right (h ⟨_, rfl⟩) (p.1 y)⟩
  compact := .intro (IsCompact.mul o.compact p.compact) fun z n => by simp only [conv, conv_term_eq_zero n, integral_zero]

theorem integral_mul_conv {e : Z → ℝ} (k : Continuous e) (m : ∀ a b, e (a * b) = e a * e b) :
    ∫ z, e z * conv φ ψ z = (∫ z, e z * φ z) * ∫ z, e z * ψ z := by
  simp only [conv, ← integral_const_mul]
  rw [integral_integral_swap]
  · congr 1; ext y
    rw [← integral_mul_right_eq_self _ y, ← integral_mul_const]; simp [m, mul_mul_mul_comm]
  · refine ((measurePreserving_div_prod volume volume).integrable_comp_of_integrable ((o.profile.integrable_mul k).mul_prod (p.integrable_mul k))).congr
      (.of_forall fun ⟨z, y⟩ => ?_)
    dsimp; rw [mul_mul_mul_comm, ← m, div_mul_cancel, div_eq_mul_inv]

theorem mass_conv : mass (conv φ ψ) = mass φ * mass ψ := by
  simpa [mass] using integral_mul_conv o p (continuous_const (y := 1)) (by simp)

theorem comass_conv : comass (conv φ ψ) = comass φ * comass ψ := integral_mul_conv o p Z.continuous_exp Z.exp_mul

end GaussianFoundations.Rules.Compose
