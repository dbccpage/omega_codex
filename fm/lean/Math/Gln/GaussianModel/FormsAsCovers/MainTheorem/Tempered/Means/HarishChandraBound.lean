import Gln.GaussianModel.FormsAsCovers.MainTheorem.Tempered.Means.SmallOperators
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Tempered.Means.CharacteristicPolynomial
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Tempered.Means.LinearODEBounds

namespace FormsAsCovers.Summit.Tempered.Mean

open Infinity Finset Filter Polynomial
open Newton (wirtingerDeriv tw invertibles)
open Capelli (Mat Weights leftDer leftFunDerivation)
open Matrix (of)

variable {k : ℕ} {σ : ℝ} {μ : Bool → Fin (k + 2) → ℂ} {D : Module.End ℂ (Weights (k + 2))} {S : ℂ → ℝ → ℝ → Prop} {B : ℂ → ℝ → ℝ → ℝ}

theorem Small.row (h : Small σ μ S B D) (e) (b : Fin (k + 1)) : Small σ μ S (fun s t l => B s t l - s.re) (leftFunDerivation e 0 b.succ * D) :=
  h.imp fun N h κ u φ a ker => (h a (ker.der e (Pi.single b 1))).imp fun C => .imp_right fun h i s t l m => by
    have x := lift_row ker i e b (stretch s (D (u i)))
    rw [stretch, leftDer_diag] at x
    replace x : ‖avg (φ i) s t l (_ • _)‖ = ‖-avg _ s t l _‖ := congr(‖$x (point t l)‖)
    rw [Real.exp_sub, ← mul_div_assoc, le_div_iff₀' (Real.exp_pos _)]
    refine le_of_eq_of_le (.trans ?_ (x.trans (norm_neg _))) (h i s t l m)
    simp [leftFunDerivation, Capelli.traceless, Capelli.less_apply, (Fin.succ_ne_zero b).symm, ← mul_sub, first, Complex.norm_exp]; left; ring

theorem exists_monic (o : 0 ≤ σ) (half : σ ≤ 2⁻¹) (K : ℕ) (e) :
    ∃ p : ℂ[X], p.Monic ∧ Small σ μ (fun _ _ _ => True) (fun s _ _ => -K * s.re) (aeval (leftFunDerivation e 0 0) p) := by
  induction K with
  | zero =>
    refine ⟨1, monic_one, 0, fun κ u φ a ker => ?_⟩
    obtain ⟨⟨_, -, I, _, int⟩, ⟨B, _, below⟩, C, _, top⟩ := And.intro ker.exists_integral_le (And.intro (a.below o 1) (harish_bounded k o half 1))
    refine ⟨I * (B * C), by positivity, fun i s t l _ => ?_⟩
    simpa [avg_apply (ker.bump i)] using int i fun w _ => (below i _ (orbit_mem s t l w)).trans (show _ ≤ B * C by grw [top _ (orbit_mem ..)])
  | succ K h =>
    obtain ⟨⟨p, monic, h⟩, D, mem, eq⟩ := And.intro h (exists_row (M := Weights (k + 2)) (Capelli.hasGLCommutators_leftFunDerivation e) _ (leftF_mem_envelope e) (μ e))
    refine ⟨_, (monic.comp_X_add_C 1).mul (monic_prod_X_sub_C (μ e) univ), ((sum_induction (s := univ) _ (Small σ μ _ _) (fun _ _ => .add) .zero fun b _ =>
      (h.row e b).mul (envelope_le (mem b))).mono fun _ _ _ _ => ⟨trivial, by push_cast; linarith⟩).congr fun u char => ?_⟩
    rw [map_mul, Module.End.mul_apply]
    exact (congrArg _ (eq u (char e))).trans (by simp [← aeval_row (Capelli.hasGLCommutators_leftFunDerivation e)])

theorem shape_first (σ x : ℝ) : shape σ (k + 2) (∏ j ∈ range ·, (x * ((if j = 0 then 1 else 0) - (k + 2 : ℝ)⁻¹)).exp) = ((2 * σ - (k + 1)) * x).exp := by
  have sum (m : ℕ) : ∑ i ∈ range m, (i : ℝ) = m * (m - 1) / 2 := by induction m <;> simp_all [sum_range_succ]; ring
  have both : ∑ i ∈ range (k + 2), (if 0 < i then 1 else 0 : ℝ) = k + 1 := by rw [sum_range_succ']; simp
  simp only [shape, ← Real.exp_sum, ← mul_sum, sum_sub_distrib, sum_ite_eq', mem_range, sum_const, card_range, nsmul_eq_mul, ← Real.exp_add, ← Real.exp_mul,
    ← Real.exp_nat_mul, ← Real.exp_sub, ← sum_mul, sum, both, show 0 < (k + 2) / 2 by omega, show 0 < k + 2 - (k + 2) / 2 by omega, ite_true, Nat.cast_sub (Nat.div_le_self ..)]
  congr 1; push_cast; field_simp; ring

theorem avg_isBigO (o : 0 ≤ σ) {κ N φ} {u : κ → _} (h : IsCoef σ μ N u) (ker : Kernels φ) (i s t l) :
    (fun x : ℝ => avg (φ i) (s + x) t l (u i)) =O[atTop] fun x => ((2 * σ - (k + 1)) * x).exp := by
  obtain ⟨⟨r, -, I, _, int⟩, ⟨A, _, below⟩, ⟨M, move⟩, C, _, cartan⟩ :=
    And.intro ker.exists_integral_le (And.intro (h.below o 1) (And.intro (exists_harish_le (k + 2) o) (exists_harish_cartan (k + 2) o)))
  have cont : Continuous (orbit (k := k) s t l) := continuous_pi fun a => continuous_pi fun b => .const_mul (by
    cases a using Fin.cases <;> cases b using Fin.cases <;> simp [unip_apply] <;> fun_prop) _
  obtain ⟨B, le⟩ := (isCompact_closedBall 0 r).exists_bound_of_continuousOn (f := fun w => ((1 : ℝ), orbit s t l w, of.symm (of (orbit s t l w))⁻¹)) <|
    Continuous.continuousOn <| continuous_const.prodMk <| cont.prodMk <| continuous_iff_continuousAt.2 fun w =>
      (continuousAt_matrix_inv _ (Ring.inverse_eq_inv' (G₀ := ℂ) ▸ continuousAt_inv₀ (orbit_mem s t l w).1)).comp (f := fun w => of (orbit s t l w)) cont.continuousAt
  refine .of_bound (I * (A * ((1 + (k + 2 : ℕ) * B) ^ M * C))) ((eventually_ge_atTop 0).mono fun x pos => ?_)
  simp only [avg_apply (ker.bump i), mul_assoc, Real.norm_eq_abs, Real.abs_exp]
  refine int i fun w small => ?_
  obtain ⟨one, up, inv⟩ : 1 ≤ B ∧ _ ∧ _ := by simpa only [norm_prod_le_iff, norm_one] using le w (by simpa)
  have unit (a b : Fin (k + 2)) : ‖(1 : Matrix _ _ ℂ) a b‖ ≤ B := one.trans' (by rw [Matrix.one_apply]; split_ifs <;> simp)
  grw [below i _ (orbit_mem ..), move B (by linarith) 1 (.mkOfDetNeZero _ (orbit_mem s t l w).1)
    (fun a b => ⟨⟨unit a b, unit a b⟩, (entry_le _ a b).trans up, by rw [Matrix.coe_units_inv]; exact (entry_le _ a b).trans inv⟩)
    (of.symm (diag (x * first ·)).1) (Matrix.GeneralLinearGroup.det_ne_zero _) _ (by ext; simp [diag, orbit_eq, add_mul, Complex.exp_add]; ring), ← shape_first]
  gcongr
  exact (cartan _ (fun _ => Real.exp_pos _) (fun a b le => by gcongr; clear * - le; grind) 1 (one_mem _) 1 (one_mem _) _ (by simp [diag, first])).1

variable {A : Type*} [CommRing A] [Algebra ℂ A] {ρ : A →ₐ[ℂ] Module.End ℂ (Weights (k + 2))} (fin : ∀ a, ρ a ∈ finiteOrder σ μ) {a : Bool → A}

theorem flow {φ b v c} (h : IsBump φ) (e : ρ b = speed v c) (s : ℂ) (t l : ℝ) (z : ℂ) (D u) (x : ℝ) :
    HasDerivAt (fun x : ℝ => avg φ (s + x * v) t (l + x * c) (ρ D u))
      (z * avg φ (s + x * v) t (l + x * c) (ρ D u) + avg φ (s + x * v) t (l + x * c) (ρ ((b - algebraMap ℂ A z) * D) u)) x :=
  (hasDerivAt_avg h ..).congr_deriv (by simp [e])

variable (o : 0 ≤ σ) (half : σ ≤ 2⁻¹) (left : ∀ e, ρ (a e) = leftFunDerivation e 0 0)
include o half left

theorem isIntegral_left (K : ℕ) (le : ∀ s t l, S s t l → -K * s.re ≤ B s t l) (e) : IsIntegral ℂ (Ideal.Quotient.mk (small fin S B) (a e)) :=
  (exists_monic (μ := μ) o half K e).imp fun p => .imp_right fun h => (aeval_algHom_apply (Ideal.Quotient.mkₐ ℂ _) _ p).trans <|
    Ideal.Quotient.eq_zero_iff_mem.2 (show Small _ _ _ _ _ by rw [← aeval_algHom_apply, left]; exact h.mono fun s t l m => ⟨trivial, le s t l m⟩)

theorem source_le {χ : A →ₐ[ℂ] ℂ} {K : ℕ} (big : k + 1 ≤ K) (zero : ∀ D ∈ small fin (fun _ _ _ => True) fun s _ _ => -K * s.re, χ D = 0) {Z}
    (turn : ρ Z = stretch (2 * Real.pi * .I)) :
    (χ (a false) + χ (a true)).re ≤ 2 * σ - (k + 1) ∧ χ Z = ((χ (a false) - χ (a true)) * (2 * Real.pi * .I)).exp := by
  have int := isIntegral_left (S := fun _ _ _ => True) fin o half left K fun _ _ _ _ => le_rfl
  constructor
  · rw [← map_add]
    refine not_lt.1 fun lt => one_ne_zero ((map_one χ).symm.trans (zero_of_cancel (a := a false + a true) zero ((int _).add (int _)) fun D ⟨N, h⟩ => ?_))
    obtain ⟨M, keep⟩ := fin D 0
    have gap : -K < (χ (a false + a true)).re := by linarith [show (k + 1 : ℝ) ≤ K from mod_cast big]
    refine ⟨N + M, fun κ u φ coef ker => ?_⟩
    obtain ⟨C, pC, h⟩ := h (coef.mono (by simp)) ker
    refine ⟨C / ((χ (a false + a true)).re - -K), div_nonneg pC (by linarith), fun i s t l _ => ?_⟩
    simpa [div_mul_eq_mul_div] using flow_down (x := 0) (w := C * (-K * s.re).exp) (flow (ρ := ρ) (b := a false + a true) (v := 1) (c := 0) (ker.bump i)
      (by simp [speed, left, add_comm]) s t l _ D (u i)) gap lt (by simpa only [mul_one, mul_zero, add_zero] using avg_isBigO o (keep (coef.mono (by simp))) ker i s t l)
        fun x _ => (h i _ _ _ trivial).trans_eq (by simp [mul_add, Real.exp_add, mul_assoc])
  have := zero_of_cancel (a := Complex.I • (a false - a true)) (b := Z - algebraMap ℂ A (χ (Complex.I • (a false - a true)) * (2 * Real.pi)).exp) zero
    (((int _).sub (int _)).smul Complex.I) fun D h => Exists.imp (fun N h κ u φ coef ker => ?_) h
  · rw [map_sub, sub_eq_zero, AlgHom.commutes] at this; simp only [this]; simp; ring_nf
  obtain ⟨C, pC, h⟩ := h coef ker
  generalize χ _ = z at h ⊢
  refine ⟨(z.re * (2 * Real.pi)).exp * (|z.re| * (2 * Real.pi)).exp * (2 * Real.pi) * C, by positivity, fun i s t l _ => ?_⟩
  simpa [turn, avg_stretch (ker.bump i), mul_assoc] using flow_period (w := C * (-K * s.re).exp) (flow (ρ := ρ) (b := Complex.I • (a false - a true)) (v := .I) (c := 0)
    (ker.bump i) (by simp [speed, left]; module) s t l z D (u i)) Real.two_pi_pos.le fun x _ => (h i _ _ _ trivial).trans_eq (by simp)

end FormsAsCovers.Summit.Tempered.Mean
