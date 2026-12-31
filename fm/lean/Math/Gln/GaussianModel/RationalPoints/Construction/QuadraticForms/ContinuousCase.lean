import Gln.GaussianModel.RationalPoints.Construction.QuadraticForms.InvariantForms
import Gln.GaussianModel.RationalPoints.Construction.QuadraticForms.MaximumPrinciple

set_option maxSynthPendingDepth 3

noncomputable section
namespace GaussianFoundations.Points.Construction.Maximum
open Filter Topology MeasureTheory Zeros Probe
open scoped RealInnerProductSpace
variable {Z : Flow} {S : Spectrum Z} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {h : H → ℝ} {Φ : Z → ℝ} {B : Bil H}

theorem Touch.global (t : Touch h B) (p : ∀ x, 0 ≤ h x) : ∃ (v : H) (ℓ : H →L[ℝ] ℝ) (C : ℝ), ∀ y, h v + ℓ y + B y y - C * ‖y‖ ^ 2 * min ‖y‖ 1 ≤ h (v + y) := by
  obtain ⟨v, ℓ, e⟩ := t
  obtain ⟨r, pr, near⟩ := Metric.eventually_nhds_iff.1 e
  have := p v
  refine ⟨v, ℓ, (h v / r ^ 2 + ‖ℓ‖ / r + ‖B‖) / min r 1, fun y => ?_⟩
  obtain k | k := lt_or_ge ‖y‖ r
  · exact (sub_le_self _ (by positivity)).trans (near (by simpa))
  refine (sub_nonpos.2 ?_).trans (p _)
  calc _ ≤ h v + ‖ℓ‖ * ‖y‖ + ‖B‖ * ‖y‖ * ‖y‖ := add_le_add_three le_rfl (le_of_abs_le (ℓ.le_opNorm y)) (le_of_abs_le (B.le_opNorm₂ y y))
    _ = (h v / ‖y‖ ^ 2 + ‖ℓ‖ / ‖y‖ + ‖B‖) / min r 1 * ‖y‖ ^ 2 * min r 1 := by have := pr.trans_le k; field_simp
    _ ≤ _ := by gcongr

variable (S) in
structure Normal (Φ : Z → ℝ) : Prop where
  smooth : Smooth Φ
  principal : S.Principal Φ
  mass : Rules.mass Φ = 1
  comass : Rules.comass Φ = 1

variable [ShiftRightModule S H]

def Obeys (Φ : Z → ℝ) (h : H → ℝ) : Prop := ∀ (x v : H) (f : Z → ℝ), Integrable f → (∀ z, f z ≤ Φ z * h (shift z x + v)) → ∫ z, f z ≤ h x + h v

theorem norm_shift (iso : ∀ (z : Z) (x : H), ‖rot z x‖ = ‖x‖) (z : Z) (x : H) : ‖shift z x‖ = √(Z.exp z) * ‖x‖ := by simp [shift_eq, norm_smul, iso]

variable [FiniteDimensional ℝ H]

def turn (z : Z) (B : Bil H) : Bil H := B.bilinearComp (rot z).toContinuousLinearMap (rot z).toContinuousLinearMap

theorem turn_apply (z : Z) (x y) : turn z B x y = B (rot z x) (rot z y) := rfl
theorem apply_shift (z : Z) (x) : B (shift z x) (shift z x) = Z.exp z * turn z B x x := by simp [shift_eq, turn_apply, ← mul_assoc, (Z.exp_pos z).le]

theorem continuous_turn : Continuous fun z : Z => turn z B := continuous_clm_apply.2 fun x => continuous_clm_apply.2 fun y =>
  (B.continuous.comp (continuous_rot.comp (.prodMk_left x))).clm_apply (continuous_rot.comp (.prodMk_left y))

variable (iso : ∀ (z : Z) (x : H), ‖rot z x‖ = ‖x‖)
include iso

theorem norm_turn (z : Z) : ‖turn z B‖ ≤ ‖B‖ :=
  ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun x y => (B.le_opNorm₂ (rot z x) (rot z y)).trans_eq (by rw [iso, iso])

theorem tr_turn (z : Z) : tr (turn z B) = tr B := (tr_eq ((stdOrthonormalBasis ℝ H).map (LinearIsometry.toLinearIsometryEquiv ⟨rot z, iso z⟩ rfl)) B).symm

theorem Touch.mean (t : Touch h B) (p : ∀ x, 0 ≤ h x) (n : Normal S Φ) (o : Obeys Φ h) :
    ∃ (A : Bil H) (ω : ℝ → ℝ), tr A = tr B ∧ Tendsto ω (𝓝 0) (𝓝 0) ∧ ∀ x, A x x ≤ h x + ‖x‖ ^ 2 * ω ‖x‖ := by
  obtain ⟨v, ℓ, C, le⟩ := t.global p
  have ie := n.smooth.test.integrable_exp
  have iA : Integrable fun z => (Z.exp z * Φ z) • turn z B :=
    Integrable.smul_bdd (β := Bil H) ie ‖B‖ (continuous_turn (B := B)).aestronglyMeasurable (.of_forall (norm_turn iso))
  let w (r : ℝ) (z : Z) := Z.exp z * Φ z * min (√(Z.exp z) * |r|) 1
  have := n.smooth.continuous
  have bw (r z) : ‖w r z‖ ≤ Z.exp z * Φ z := by
    have := mul_nonneg (Z.exp_pos z).le (n.smooth.nonneg z)
    rw [Real.norm_of_nonneg (by positivity)]; exact mul_le_of_le_one_right this (min_le_right ..)
  have iw (r) : Integrable (w r) := ie.mono' (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall (bw r))
  have cw : Continuous fun r => ∫ z, w r z := continuous_of_dominated (fun r => (iw r).1) (fun r => .of_forall (bw r)) ie (.of_forall fun z => by fun_prop)
  refine ⟨∫ z, (Z.exp z * Φ z) • turn z B, fun r => C * ∫ z, w r z, ?_, (cw.const_mul C).tendsto' _ _ (by simp [w]), fun x => ?_⟩
  · rw [← (tr (H := H)).integral_comp_comm iA]
    simp only [map_smul, tr_turn iso, smul_eq_mul, integral_mul_const]
    rw [← Rules.comass, n.comass, one_mul]
  let ev : Bil H →L[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ x).comp (.apply ℝ _ x)
  obtain ⟨iℓ, eℓ⟩ := integral_shift n.principal.fin ℓ.toLinearMap x
  have i₀ := n.smooth.test.integrable.mul_const (h v)
  have iB := ev.integrable_comp iA
  have iC := (iw ‖x‖).const_mul (C * ‖x‖ ^ 2)
  have := o x v _ (((i₀.fun_add iℓ).fun_add iB).sub' iC) fun z => by
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (add_comm v _ ▸ le (shift z x)) (n.smooth.nonneg z))
    simp [ev, w, apply_shift, norm_shift iso, mul_pow, (Z.exp_pos z).le]; ring
  rw [integral_sub ((i₀.fun_add iℓ).fun_add iB) iC, integral_add (i₀.fun_add iℓ) iB, integral_add i₀ iℓ, eℓ, n.principal.classOf, map_zero, map_zero,
    ev.integral_comp_comm iA, integral_mul_const, integral_const_mul, ← Rules.mass, n.mass] at this
  change ev _ ≤ _
  linarith

theorem bounded (c : Continuous h) (p : ∀ x, 0 ≤ h x) (zero : h 0 = 0) (inv : ∀ (z : Z) x, h (shift z x) = Z.exp z * h x) (n : Normal S Φ) (o : Obeys Φ h) : h ∈ forms H := by
  suffices ∃ A : Bil H, ∀ x, h x = A x x from let ⟨A, e⟩ := this; ⟨⟨LinearMap.BilinMap.toQuadraticMap A.toLinearMap₁₂, (funext e).symm⟩, inv⟩
  refine quadratic c p zero fun B t => ?_
  obtain ⟨A, ω, e, small, le⟩ := t.mean iso p n o
  have := FiniteDimensional.proper_real (Bil H)
  obtain ⟨D, -, u, mono, t⟩ := (isCompact_closedBall (0 : Bil H) ‖A‖).tendsto_subseq (x := fun k => turn (Z.real (-k)) A) fun _ => (mem_closedBall_zero_iff (E := Bil H)).2 (norm_turn iso _)
  refine ⟨D, tendsto_nhds_unique ((tr.continuous.tendsto D).comp t) (by simp [Function.comp_def, tr_turn iso, e]), fun x => ?_⟩
  have s : Tendsto (fun k : ℕ => √(Z.exp (Z.real (-k))) * ‖x‖) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop).sqrt.mul_const ‖x‖
  have key (z : Z) : turn z A x x ≤ h x + ‖x‖ ^ 2 * ω (√(Z.exp z) * ‖x‖) := by
    have := le (shift z x)
    rw [apply_shift, inv, norm_shift iso, mul_pow, Real.sq_sqrt (Z.exp_pos z).le] at this
    exact le_of_mul_le_mul_left (by linarith) (Z.exp_pos z)
  have ev : Continuous fun D : Bil H => D x x := by fun_prop
  simpa using le_of_tendsto_of_tendsto' ((ev.tendsto D).comp t) ((((small.comp s).const_mul (‖x‖ ^ 2)).const_add (h x)).comp mono.tendsto_atTop) fun k => key _

end GaussianFoundations.Points.Construction.Maximum
