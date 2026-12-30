import Gln.Results.Clauses.EllipticCurves.SatoTate.ArithmeticSteps
import Gln.Reciprocity.FontaineMazur.SatoTate.Mean

set_option autoImplicit false

noncomputable section

open NumberField IsDedekindDomain MeasureTheory Filter Polynomial FontaineMazurTheory.SatoTate FontaineMazurTheory.Elliptic Asymptotics Topology
open GeneralLinearForms.MainStatements₂ (PrimeSum)
open GeneralLinearForms.MainStatements₂.Elliptic (Counts HasType angle symSys av)
open Polynomial.Chebyshev (U)
open scoped Classical

namespace MainClauses.ArithmeticGeometry.Law

namespace Three

theorem sum_exp (θ : ℂ) (n : ℕ) : ∑ k ∈ Finset.range (n + 1), Complex.exp ((n - 2 * k) * θ * Complex.I) = (U ℂ n).eval (Complex.cos θ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_one, Chebyshev.U_one, eval_mul, eval_ofNat, eval_X, Complex.two_cos, Nat.cast_zero]
    ring_nf
  | more n h _ =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    push_cast
    rw [Chebyshev.U_eq_two_mul_T_add_U, eval_add, eval_mul, eval_ofNat, Chebyshev.T_complex_cos, Complex.two_cos, ← h,
      Finset.sum_congr rfl fun (k : ℕ) _ => show Complex.exp (((n : ℂ) + 2 - 2 * (k + 1)) * θ * Complex.I) = Complex.exp ((n - 2 * k) * θ * Complex.I) by ring_nf]
    generalize ∑ k ∈ Finset.range (n + 1), Complex.exp ((n - 2 * k) * θ * Complex.I) = s
    push_cast
    ring_nf

theorem span_U : Submodule.span ℂ (Set.range fun n : ℕ => U ℂ n) = ⊤ :=
  Polynomial.Sequence.span ⟨fun n => U ℂ n, Chebyshev.degree_U_natCast ℂ⟩ fun n =>
    (leadingCoeff_ne_zero.2 (Polynomial.Sequence.ne_zero _ n)).isUnit

theorem integrable {μ : Measure ℝ} [IsProbabilityMeasure μ] (h : μ (Set.Icc (-1) 1)ᶜ = 0) {f : ℝ → ℂ} (c : Continuous f) : Integrable f μ := by
  rw [← Measure.restrict_eq_self_of_ae_mem (show ∀ᵐ t ∂μ, t ∈ Set.Icc (-1 : ℝ) 1 from h)]
  exact c.integrableOn_Icc

variable {K : Type} [Field K] [NumberField K]

theorem finite_le (x : ℝ) : {v : RamanujanSelberg.Pl K | RamanujanSelberg.q v ≤ x}.Finite :=
  (finite_primesUpTo K ⌊x⌋₊).subset fun v (m : RamanujanSelberg.q v ≤ x) => Nat.le_floor m

theorem sum_le (x : ℝ) (f : RamanujanSelberg.Pl K → ℂ) : ∑ᶠ (v) (_ : RamanujanSelberg.q v ≤ x), f v = ∑ v ∈ (finite_le x).toFinset, f v :=
  finsum_mem_eq_finite_toFinset_sum f (finite_le x)

theorem primeSum_congr {a b : RamanujanSelberg.Pl K → ℂ} {M : ℝ → ℂ} (h : PrimeSum b M) (e : a =ᶠ[cofinite] b) : PrimeSum a M := by
  let S := (eventually_cofinite.1 e).toFinset
  let c := ∑ v ∈ S, (a v - b v) * Real.log (RamanujanSelberg.q v)
  have big : (fun _ : ℝ => c) =O[atTop] fun x => √x * Real.log x ^ 2 :=
    (isLittleO_const_left.2 (.inr (tendsto_norm_atTop_atTop.comp (Real.tendsto_sqrt_atTop.atTop_mul_atTop₀
      ((tendsto_pow_atTop two_ne_zero).comp Real.tendsto_log_atTop))))).isBigO
  refine (IsBigO.add h big).congr' ?_ .rfl
  filter_upwards [(eventually_all_finset S).2 fun v _ => eventually_ge_atTop (RamanujanSelberg.q v)] with x hx
  have : c = ∑ v ∈ (finite_le x).toFinset, (a v - b v) * Real.log (RamanujanSelberg.q v) :=
    Finset.sum_subset (fun v m => (finite_le x).mem_toFinset.2 (hx v m)) fun v _ no => by
      rw [by_contra fun ne => no ((eventually_cofinite.1 e).mem_toFinset.2 ne), sub_self, zero_mul]
  rw [sum_le, sum_le, this]
  simp only [sub_mul, Finset.sum_sub_distrib]
  ring

theorem primeSum_linear {a b : RamanujanSelberg.Pl K → ℂ} {M N : ℝ → ℂ} (h : PrimeSum a M) (h' : PrimeSum b N) (c : ℂ) :
    PrimeSum (fun v => c * a v + b v) fun x => c * M x + N x := by
  refine ((IsBigO.const_mul_left h c).add h').congr_left fun x => ?_
  simp only [Set.mem_ofPred_eq, sum_le, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

theorem primeSum_poly {x : RamanujanSelberg.Pl K → ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ] (h : μ (Set.Icc (-1) 1)ᶜ = 0)
    (u : ∀ n : ℕ, PrimeSum (fun v => (U ℂ n).eval (x v : ℂ)) fun X => (∫ t, (U ℂ n).eval (t : ℂ) ∂μ) * X) (P : ℂ[X]) :
    PrimeSum (fun v => P.eval (x v : ℂ)) fun X => (∫ t, P.eval (t : ℂ) ∂μ) * X := by
  have int (P : ℂ[X]) : Integrable (fun t : ℝ => P.eval (t : ℂ)) μ := integrable h (P.continuous.comp Complex.continuous_ofReal)
  have zero : PrimeSum (fun _ : RamanujanSelberg.Pl K => 0) fun _ => 0 := by simpa using primeSum_linear (u 0) (u 0) (-1)
  induction (span_U ▸ Submodule.mem_top : P ∈ Submodule.span ℂ (Set.range fun n : ℕ => U ℂ n)) using Submodule.span_induction with
  | mem _ m => obtain ⟨n, rfl⟩ := m; exact u n
  | zero => simpa using zero
  | add P Q _ _ p q => simpa [integral_add (int P) (int Q), add_mul] using primeSum_linear p q 1
  | smul c P _ p => simpa [integral_const_mul, mul_assoc] using primeSum_linear p zero c

theorem mean_of_good {G : RamanujanSelberg.Pl K → Prop} (good : ∀ᶠ v in cofinite, G v) {a : RamanujanSelberg.Pl K → ℝ} {m : ℝ}
    (h : Tendsto (fun x : ℕ => (∑ᶠ v ∈ {v : RamanujanSelberg.Pl K | Ideal.absNorm v.asIdeal ≤ x ∧ G v}, a v) / {v : RamanujanSelberg.Pl K | Ideal.absNorm v.asIdeal ≤ x ∧ G v}.ncard) atTop (𝓝 m)) :
    HasNaturalMean (fun v => (a v : ℂ)) m := by
  have e (x : ℕ) : {v : RamanujanSelberg.Pl K | Ideal.absNorm v.asIdeal ≤ x ∧ G v} = ↑((smallPrimes K x).filter G) := by ext; simp
  simp only [e, finsum_mem_coe_finset, Set.ncard_coe_finset] at h
  have one : HasNaturalMean (fun v => if G v then (1 : ℂ) else 0) 1 := (HasNaturalMean.const 1).congr (good.mono fun v g => (ite_eq_left g).symm)
  refine HasNaturalMean.congr (a := fun v => if G v then (a v : ℂ) else 0) ?_ (good.mono fun v g => ite_eq_left g)
  rw [hasNaturalMean_iff_smallPrimes] at one ⊢
  have := ((Complex.continuous_ofReal.tendsto m).comp h).mul one
  rw [mul_one] at this
  refine this.congr fun x => ?_
  simp only [Function.comp, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  push_cast
  obtain z | z := ((smallPrimes K x).filter G).eq_empty_or_nonempty
  · simp [z]
  · rw [div_mul_div_cancel₀ (Nat.cast_ne_zero.2 z.card_ne_zero)]

variable {W : WeierstrassCurve K}

theorem trace_eq (c : Counts W) : ∀ᶠ v in cofinite, Real.cos (angle W v) = normalisedTrace W v := c.good.mono fun v g => by
  have a : traceAt W v = av W v := by
    rw [traceAt, show factor W v = _ from c.factor v g]
    simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_one, coeff_X_one, coeff_X_pow]
    simp
  have q : (0 : ℝ) < Ideal.absNorm v.asIdeal := Nat.cast_pos.2 (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 v.ne_bot))
  rw [normalisedTrace, a, (c.hasse v g).2, mul_div_cancel_left₀ _ (by positivity)]

theorem weakly [W.IsElliptic] (R : GeneralLinearForms.MainStatements₂.Result) (M : GeneralLinearForms.MainStatements₂.AllFieldsComplements) {ν μ : Measure ℝ} {d : ℕ} (t : HasType W ν d) (map : ν.map Real.cos = μ)
    [IsProbabilityMeasure μ] (h : μ (Set.Icc (-1) 1)ᶜ = 0) (u : ∀ n : ℕ, ∫ t, (U ℂ n).eval (t : ℂ) ∂μ = if d ∣ n then 1 else 0) :
    Weakly (normalisedTrace W) μ := by
  have c := M.free.elliptic.counts K W
  refine ⟨fun f cf => ?_, primeSum_poly h fun n => ?_⟩
  · have real (g : ℝ → ℝ) (cg : Continuous g) : HasNaturalMean (fun v => (g (Real.cos (angle W v)) : ℂ)) (∫ t, g t ∂μ : ℝ) := by
      rw [← map, integral_map Real.continuous_cos.aemeasurable cg.aestronglyMeasurable]
      exact mean_of_good c.good (t.mean _ (cg.comp Real.continuous_cos))
    have := (real _ (Complex.continuous_re.comp cf)).add ((real _ (Complex.continuous_im.comp cf)).const_mul Complex.I)
    rw [← integral_re_add_im (integrable h cf), mul_comm]
    exact this.congr ((trace_eq c).mono fun v e => by rw [e, mul_comm]; exact Complex.re_add_im _)
  · obtain ⟨P, form, -, -, type⟩ := (M.fields K).elliptic.powers W n
    obtain ⟨-, _, _, one⟩ := type ν d t
    obtain ⟨_, T, _, two, p⟩ := (R.fields K).riemann.completion P
    obtain rfl : T = if d ∣ n then {0} else 0 := Multiset.ext.2 fun s => by convert (two.poles s).trans (one.poles s).symm
    refine primeSum_congr (b := fun v => (P.roots v).sum) ?_ ?_
    · convert p using 2 with x
      rw [u]
      split_ifs <;> simp [GeneralLinearForms.MainStatements₂.expImaginaryMul₂]
    · filter_upwards [form.roots, trace_eq c] with v r e
      rw [r, ← e, Complex.ofReal_cos, ← sum_exp]
      rfl

end Three

theorem st_three : St_three := by
  rintro ⟨⟨m₂, m₀, m₄⟩, ⟨_, _, _⟩, ⟨s₀, s₂, s₄⟩, -, -, u, -⟩ ⟨R, M⟩
  refine ⟨fun K _ _ W _ => (M.free.elliptic.counts K W).type.imp (fun t => Three.weakly R M t m₀ s₀ fun n => (u n).1)
    (Or.imp (fun t => Three.weakly R M t m₂ s₂ fun n => (u n).2.1) fun t => Three.weakly R M t m₄ s₄ fun n => (u n).2.2), M.free.elliptic.first.1, ?_⟩
  have := M.free.elliptic.first.1
  exact Three.weakly R M ((M.free.elliptic.counts ℚ _).generic M.free.elliptic.first.2) m₀ s₀ fun n => (u n).1

end MainClauses.ArithmeticGeometry.Law
