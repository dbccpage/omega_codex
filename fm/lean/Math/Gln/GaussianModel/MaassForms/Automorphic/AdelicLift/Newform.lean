import Gln.GaussianModel.MaassForms.Automorphic.AdelicLift.Harmonic
import Gln.GaussianModel.MaassForms.Automorphic.AdelicLift.SelbergKernel
import Gln.GaussianModel.MaassForms.Adelic.Operators.Unfolding

noncomputable section
namespace Maass.Automorphic.Lift
open Adelic Statement UpperHalfPlane MeasureTheory Filter Topology
open scoped MatrixGroups RealInnerProductSpace
variable {ℓ : ℕ} [Fact ℓ.Prime] {M : ℕ} {F O : Edges ℓ → ℂ} {odd : Bool} {f g : ℍ → ℂ} {a : ℕ → ℂ}

theorem integral_of_trace (i : Integrable F) (h : trace odd F = 0) : ∫ x, F x = 0 := by
  have k (l : ℂ →L[ℝ] ℝ) : l (∫ x, F x) = 0 := by
    rw [← l.integral_comp_comm i, ← (Operators.integral_around odd (l.integrable_comp i)).2]
    simp only [Operators.around, ← map_sum, ← trace_mk, h, Pi.zero_apply, map_zero, integral_zero]
  exact Complex.ext (k Complex.reCLM) (k Complex.imCLM)

theorem trace_vector {v : H ℓ} {F} (h : v.toLp =ᵐ[volume] F) (c : Continuous F) (odd) : trace odd F = 0 := by
  refine ((continuous_trace c odd).ae_eq_iff_eq volume continuous_zero).1 ((ae_quotient _).2 ?_)
  filter_upwards [ae_all_iff.2 fun i => (measurePreserving_mul_right volume (turn ℓ odd i)).quasiMeasurePreserving.ae ((ae_quotient _).1 h),
    mem_harmonic.1 (H.range_toLp.le ⟨v, rfl⟩) odd] with g e z
  simpa only [e, trace_mk, Pi.zero_apply] using z

theorem petersson_eq_zero (n : ¬ℓ ∣ M) (h : Over F f) (i : Invariant (M * ℓ) f) (c : Continuous O) (e : ∀ x ∈ part ℓ M, O x = g (stretch ℓ odd • x⁻¹ • I))
    (m : Integrable (F * star O)) : Statement.petersson (M * ℓ) f (fun z => g (ofComplex ((ℓ ^ odd.toNat : ℕ) * z))) = 0 ↔ ∫ x, (F * star O) x = 0 := by
  obtain ⟨k, j⟩ := over_of_part (f := (g <| stretch ℓ odd • ·)) c n e
  simp only [← coe_stretch, ofComplex_apply]
  exact (integral_edges n (f := fun z => f z * star (g (stretch ℓ odd • z))) ⟨h.1.mul c.star, fun r => congr($(h.2 r) * star $(k.2 r))⟩
    (fun γ m z => congr($(i γ m z) * star $(j γ m z))) m).symm

theorem exists_isLift (n : ¬ℓ ∣ M) (h : IsNewform (M * ℓ) f a) (l : ℂ →L[ℝ] ℝ) : ∃ v : H ℓ, IsLift v (l ∘ f) := by
  obtain ⟨F, o, -⟩ := exists_over n h.isPeriodic.1 h.invariant
  obtain ⟨C, b⟩ := h.bounded (mul_ne_zero (ne_zero n) (NeZero.ne ℓ))
  have m : MemLp F 2 := .of_bound o.1.aestronglyMeasurable _ (.of_forall (o.norm_le b))
  have z odd : trace odd F = 0 := by
    obtain ⟨g, k, e⟩ := o.old n h.1.1 odd
    have t := memLp_trace o.1 (o.norm_le b) odd
    have c := continuous_trace o.1 odd
    have i := m.integrable_mul t.star
    have j := t.integrable_mul t.star
    have p := (petersson_eq_zero n o h.invariant c e i).1 (h.new M (ℓ ^ odd.toNat) g (lt_mul_right (ne_zero n).pos (Nat.Prime.one_lt Fact.out)) (by cases odd <;> simp) k)
    have q := integral_of_trace (odd := odd) (j.sub (i.smul (ℓ + 1 : ℂ))) (funext (QuotientGroup.mk_surjective.forall.2 fun x => by
      rw [trace_mk]
      simp only [Pi.sub_apply, Pi.smul_apply, Pi.mul_apply, Pi.star_apply, trace_mul x (turn_mem odd _), Finset.sum_sub_distrib, ← Finset.smul_sum, ← Finset.sum_mul, ← trace_mk]
      simp [mul_assoc]))
    rw [integral_sub' j (i.smul _), Pi.smul_def, integral_smul, p, smul_zero, sub_zero] at q
    simp only [Pi.mul_apply, Pi.star_apply, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, integral_complex_ofReal, Complex.ofReal_eq_zero] at q
    exact (c.ae_eq_iff_eq volume continuous_zero).1 (((integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) t.norm.integrable_sq).1 q).mono (by simp))
  obtain ⟨v, e⟩ := exists_vector (l.comp_memLp' m) fun odd => funext fun x => (map_sum l _ _).symm.trans (congr(l ($(z odd) x)).trans l.map_zero)
  exact ⟨v, _, ⟨l.continuous.comp o.1, fun r => congrArg l (o.2 r)⟩, e⟩

theorem lap_comp {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] {f : ℍ → E} (h : IsSmooth f) (l : E →L[ℝ] E') :
    IsSmooth (l ∘ f) ∧ lap (l ∘ f) = l ∘ lap f :=
  ⟨fun z => l.contDiff.comp_contDiffAt _ (h z), funext fun z => by
    rw [lap, Function.comp_assoc, ((h z).of_le (by norm_cast)).laplacian_CLM_comp_left]; simp [lap]⟩

theorem heckeSum_comp {E E' : Type} [AddCommGroup E] [AddCommGroup E'] (l : E →+ E') (p f z) : heckeSum p (l ∘ f) z = l (heckeSum p f z) := by simp [heckeSum]

theorem Classic.hecke {v : H ℓ} {f p} (h : Classic M v f) (q : p.Prime) (d : ¬p ∣ M * ℓ) : IsLift (heckeOp ℓ M p v) (heckeSum p f) :=
  let ⟨_, a, e⟩ := acts_hecke q d
  e _ _ h.2 ▸ (a h.1).1

variable {V : ℂ → H ℓ} (n : ¬ℓ ∣ M) (h : ∀ c, Classic M (V c) fun z => (c * f z).re)
include h

theorem parts_eq (c : ℂ) : V c = c.re • V 1 + c.im • V .I :=
  ((h c).1.eq_iff (((h 1).1.smul _).add ((h _).1.smul _))).2 (by ext; simp [sub_eq_add_neg])

theorem parts_ne_zero (z : f ≠ 0) : V 1 ≠ 0 ∨ V .I ≠ 0 := by
  contrapose! z
  simp [(h _).1.eq_iff .zero, funext_iff] at z
  exact funext fun x => Complex.ext (z.1 x) (z.2 x)

theorem real_of_symm {A B : H ℓ →L[ℝ] H ℓ} {μ : ℂ} (e : ∀ c, A (V c) = B (V (c * μ))) (a : ⟪A (V 1), V .I⟫ = ⟪V 1, A (V .I)⟫) (b : ∀ v w, ⟪B v, w⟫ = ⟪v, B w⟫)
    (z : f ≠ 0) (p : ∀ c ∈ ({1, .I} : Finset ℂ), V c ≠ 0 → 0 < ⟪V c, B (V c)⟫) : μ.im = 0 ∧ ∀ c, A (V c) = μ.re • B (V c) := by
  have l c m : 0 ≤ ⟪V c, B (V c)⟫ := (em (V c = 0)).elim (by simp +contextual) fun z => (p c m z).le
  have q := (parts_ne_zero h z).elim (fun z => add_pos_of_pos_of_nonneg (p _ (by simp) z) (l .I (by simp))) fun z => add_pos_of_nonneg_of_pos (l 1 (by simp)) (p _ (by simp) z)
  rw [e, e, parts_eq h (_ * μ), parts_eq h (_ * μ), b] at a
  have r : μ.im = 0 := by simp [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right] at a; nlinarith
  exact ⟨r, fun c => by rw [e, parts_eq h (c * μ), parts_eq h c]; simp [r]; module⟩

include n in
theorem real_hecke (z : f ≠ 0) {p} (q : p.Prime) (d : ¬p ∣ M * ℓ) {μ : ℂ} (e : ∀ z, heckeSum p f z = μ * f z) : μ.im = 0 ∧ ∀ c, heckeOp ℓ M p (V c) = μ.re • V c :=
  real_of_symm h (B := 1) (fun c => (((h c).hecke q d).eq_iff (h _).1).2 (funext fun z =>
    (heckeSum_comp (Complex.reAddGroupHom.comp (.mulLeft c)) p f z).trans (by rw [e, mul_assoc]; rfl)))
    (inner_heckeOp q d (fun u m => (h _).fixed n u (U_le m)) fun u m => (h _).fixed n u (U_le m)).1 (fun _ _ => rfl) z fun _ _ => real_inner_self_pos.2

theorem laplace_parts (z : f ≠ 0) {μ} (e : Series.HasEigenvalue μ f) : μ.im = 0 ∧ ∀ c k, Test k → selberg n (radial k) (V c) = μ.re • selberg n k (V c) := by
  have w {k} (t : Test k) (c) : selberg n (radial k) (V c) = selberg n k (V (c * μ)) := by
    obtain ⟨s, l⟩ := lap_comp (isSmooth_iff.2 e.1) (Complex.reCLM.comp (.mul ℝ ℂ c))
    refine (((h _).classical_selberg_convolution n t.rad).1.eq_iff ((h _).classical_selberg_convolution n t).1).2 ((t.smear_lap s).symm.trans (congrArg _ (l.trans (funext fun z => ?_))))
    rw [mul_assoc, ← e.2]
    exact congrArg (c * · |>.re) (by simp [lap])
  obtain ⟨δ, p⟩ := ((eventually_all_finset {1, Complex.I}).2 fun c _ => eventually_imp_distrib_left.2 ((h c).positive n)).exists
  have b := test_bump δ
  have r := (real_of_symm h (w b) (selberg_symm n b.rad _ _) (selberg_symm n b) z p).1
  exact ⟨r, fun c k t => by rw [w t, parts_eq h (c * μ), parts_eq h c]; simp [r]; module⟩

theorem real_laplace (z : f ≠ 0) {μ} (e : Series.HasEigenvalue μ f) (c) {k} (t : Test k) : selberg n (radial k) (V c) = μ.re • selberg n k (V c) :=
  (laplace_parts n h z e).2 c k t

end Maass.Automorphic.Lift
