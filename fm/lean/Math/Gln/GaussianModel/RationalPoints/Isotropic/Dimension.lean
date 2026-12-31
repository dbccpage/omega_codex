import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.ConditionalExpectation
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Topology.Instances.Matrix

namespace GaussianFoundations.Points.Isotropic
open MeasureTheory ProbabilityTheory Matrix Filter Set
open scoped ComplexOrder
variable {I : Type} {n : ℕ}

theorem det_border (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) : A.det =
    (A.submatrix Fin.succ Fin.succ).det * A 0 0 - ∑ a, ∑ b, (A.submatrix Fin.succ Fin.succ).adjugate b a * (A a.succ 0 * A 0 b.succ) := by
  cases n with
  | zero => simp
  | succ n =>
    rw [det_succ_row_zero, Fin.sum_univ_succ, Finset.sum_comm, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · simp [mul_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [det_succ_column_zero, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [adjugate_fin_succ_eq_det_submatrix, Function.comp_def]; ring

structure Spread (μ : Measure (Matrix I I ℂ)) (D : ℝ) (d : ℕ) : Prop where
  pos : 0 < D
  pos' : 0 < d
  psd {n : ℕ} (e : Fin n → I) : e.Injective → ∀ᵐ A ∂μ, (A.submatrix e e).PosSemidef
  mean (o : I) : ∫ A, A o o ∂μ = D
  integrable {a b o} : a ≠ o → b ≠ o → Integrable (fun A => A a o * A o b) μ
  cond {n : ℕ} (e : Fin n → I) {o} : e.Injective → o ∉ range e → ∀ (a b) {E}, MeasurableSet E →
    ∫ A in {A | A.submatrix e e ∈ E}, A (e a) o * A o (e b) ∂μ = D / d * ∫ A in {A | A.submatrix e e ∈ E}, A (e a) (e b) ∂μ

theorem measurable_entry {J : Type} (a : I) (b : J) : Measurable fun A : Matrix I J ℂ => A a b :=
  (measurable_pi_apply b).comp (measurable_pi_apply a)

@[fun_prop] theorem measurable_submatrix {α β : Type} (e : α → I) (f : β → I) : Measurable fun A : Matrix I I ℂ => A.submatrix e f :=
  .of_eval fun _ => .of_eval fun _ => measurable_entry ..

theorem setIntegral_mul_eq {T U : Type} [MeasurableSpace T] [u : MeasurableSpace U] {μ : Measure T} [IsFiniteMeasure μ] {r : T → U} {f g : T → ℂ}
    {h : U → ℂ} {E : Set U} {C : ℝ} (m : Measurable r) (mh : Measurable h) (mE : MeasurableSet E) (b : ∀ x ∈ E, ‖h x‖ ≤ C)
    (i : IntegrableOn f (r ⁻¹' E) μ) (j : IntegrableOn g (r ⁻¹' E) μ) (e : ∀ F, MeasurableSet F → ∫ t in r ⁻¹' F, f t ∂μ = ∫ t in r ⁻¹' F, g t ∂μ) :
    IntegrableOn (fun t => h (r t) * (f t - g t)) (r ⁻¹' E) μ ∧ ∫ t in r ⁻¹' E, h (r t) * (f t - g t) ∂μ = 0 := by
  have k : IntegrableOn (fun t => h (r t) * (f t - g t)) (r ⁻¹' E) μ :=
    Integrable.bdd_mul (i.sub j) (mh.comp m).aestronglyMeasurable (ae_restrict_of_forall_mem (m mE) fun t => b (r t))
  have z : 0 =ᵐ[μ.restrict (r ⁻¹' E)] (μ.restrict (r ⁻¹' E))[f - g | u.comap r] :=
    ae_eq_condExp_of_forall_setIntegral_eq m.comap_le (i.sub j) (fun _ _ _ => integrableOn_zero) (by
      rintro _ ⟨F, x, rfl⟩ _
      rw [integral_sub' (Integrable.integrableOn i) (Integrable.integrableOn j), Measure.restrict_restrict (m x), ← preimage_inter, e _ (x.inter mE)]
      simp) aestronglyMeasurable_const
  refine ⟨k, (integral_condExp m.comap_le).symm.trans (integral_eq_zero_of_ae ?_)⟩
  filter_upwards [z, condExp_bilin_of_stronglyMeasurable_left (.mul ℝ ℂ) (mh.comp (comap_measurable r)).stronglyMeasurable (g := f - g) k (i.sub j)] with t x y
  simpa [← x] using y

namespace Spread
variable {μ : Measure (Matrix I I ℂ)} [IsProbabilityMeasure μ] {D : ℝ} {d : ℕ} (h : Spread μ D d)
  (indep : ∀ {n} (e : Fin n → I) {o}, o ∉ range e → IndepFun (fun A : Matrix I I ℂ => A o o) (fun A => A.submatrix e e) μ)
include h indep

theorem integral_det {e : Fin (n + 1) → I} (i : e.Injective) {E : Set (Matrix (Fin n) (Fin n) ℂ)} (c : IsCompact E) :
    let r (A : Matrix I I ℂ) := A.submatrix (e ∘ Fin.succ) (e ∘ Fin.succ)
    IntegrableOn (fun A => (r A).det) (r ⁻¹' E) μ ∧ IntegrableOn (fun A => (A.submatrix e e).det) (r ⁻¹' E) μ ∧
      ∫ A in r ⁻¹' E, (A.submatrix e e).det ∂μ = (D - n * (D / d)) * ∫ A in r ⁻¹' E, (r A).det ∂μ := by
  intro r
  have m : Measurable r := measurable_submatrix ..
  have new : e 0 ∉ range (e ∘ Fin.succ) := by simp [i.eq_iff]
  have int {f : _ → ℂ} (k : Continuous f) : IntegrableOn (fun A => f (r A)) (r ⁻¹' E) μ :=
    (c.exists_bound_of_continuousOn k.continuousOn).elim fun C b =>
      Integrable.of_bound (k.measurable.comp m).aestronglyMeasurable C (ae_restrict_of_forall_mem (m c.measurableSet) fun t => b (r t))
  have key {f g} {p : _ → ℂ} (k : Continuous p) := setIntegral_mul_eq (μ := μ) (f := f) (g := g) m k.measurable c.measurableSet
    (c.exists_bound_of_continuousOn k.continuousOn).choose_spec
  have i₀ : Integrable (fun A : Matrix I I ℂ => A (e 0) (e 0)) μ := .of_integral_ne_zero (by simp [h.mean, h.pos.ne'])
  have x := key (p := det) (g := fun _ => D) (by fun_prop) i₀.integrableOn (by simp) fun F k => by
    rw [← setIntegral_condExp m.comap_le i₀ ⟨F, k, rfl⟩, ← h.mean (e 0)]
    exact integral_congr_ae (ae_restrict_of_ae (condExp_indep_eq (measurable_entry ..).comap_le m.comap_le
      (comap_measurable _).stronglyMeasurable (indep _ new)))
  have y (a b : Fin n) := key (p := fun B => B.adjugate b a) (g := fun A => D / d * r A a b) (by fun_prop)
    (h.integrable (i.ne a.succ_ne_zero) (i.ne b.succ_ne_zero)).integrableOn (int (f := fun B => D / d * B a b) (by fun_prop)) fun F k =>
      (h.cond _ (i.comp (Fin.succ_injective n)) new a b k).trans (integral_const_mul ..).symm
  have q (A : Matrix I I ℂ) : (A.submatrix e e).det = (D - n * (D / d)) * (r A).det + (r A).det * (A (e 0) (e 0) - D) -
      ∑ p : Fin n × Fin n, (r A).adjugate p.2 p.1 * (A (e p.1.succ) (e 0) * A (e 0) (e p.2.succ) - D / d * r A p.1 p.2) := by
    have : ∑ a, ∑ b, (r A).adjugate b a * (D / d * r A a b) = D / d * (r A * (r A).adjugate).trace := by
      simp only [trace, diag, mul_apply, Finset.mul_sum]; congr! 2; ring
    simp only [Fintype.sum_prod_type, mul_sub, Finset.sum_sub_distrib, this, det_border, mul_adjugate]
    simp [r]; ring
  have a := (int (f := det) (by fun_prop)).const_mul (D - n * (D / d) : ℂ)
  have b := integrable_finsetSum .univ fun (p : Fin n × Fin n) _ => (y p.1 p.2).1
  simp only [q]
  refine ⟨int (by fun_prop), (a.add x.1).sub b, (integral_sub (a.add x.1) b).trans ?_⟩
  rw [integral_add' a x.1, x.2, integral_finsetSum _ fun (p : Fin n × Fin n) _ => (y p.1 p.2).1, integral_const_mul]
  simp only [(y _ _).2]; simp

theorem det_eq_zero_iff {e : Fin n → I} (i : e.Injective) : (∀ᵐ A ∂μ, (A.submatrix e e).det = 0) ↔ d < n := by
  have zero {n} {e : Fin n → I} (i : e.Injective) {s : Set (Matrix I I ℂ)} (k : IntegrableOn (fun A => (A.submatrix e e).det) s μ) :
      ∫ A in s, (A.submatrix e e).det ∂μ = 0 ↔ ∀ᵐ A ∂μ.restrict s, (A.submatrix e e).det = 0 := by
    refine ⟨fun z => ?_, integral_eq_zero_of_ae⟩
    have p := (ae_restrict_of_ae (s := s) (h.psd e i)).mono fun _ p => p.det_nonneg
    filter_upwards [p, (integral_eq_zero_iff_of_nonneg_ae (p.mono fun _ p => p.1) k.re).1 ((integral_re k).trans (by simp [z]))] with A x y
    exact Complex.ext y x.2.symm
  induction n with
  | zero => simp [NeZero.ne]
  | succ n ih =>
    have j := i.comp (Fin.succ_injective n)
    let E (R : ℕ) : Set (Matrix (Fin n) (Fin n) ℂ) := (Metric.closedBall (0 : ℂ) R).matrix
    have all (p : Matrix I I ℂ → Prop) : (∀ᵐ A ∂μ, p A) ↔
        ∀ R, ∀ᵐ A ∂μ.restrict ((fun A => A.submatrix (e ∘ Fin.succ) (e ∘ Fin.succ)) ⁻¹' E R), p A := by
      rw [← ae_restrict_iUnion_iff, iUnion_eq_univ_iff.2 fun A => ?_, Measure.restrict_univ]
      exact (eventually_all.2 fun a : Fin n => eventually_all.2 fun b : Fin n =>
        tendsto_natCast_atTop_atTop.eventually_ge_atTop (dist (A (e a.succ) (e b.succ)) 0)).exists
    have step R := h.integral_det indep i (E := E R) (isCompact_closedBall ..).matrix
    have : (D - n * (D / d) : ℂ) = 0 ↔ n = d := by
      have : (D : ℂ) ≠ 0 := by simp [h.pos.ne']
      have : (d : ℂ) ≠ 0 := by simp [h.pos'.ne']
      rw [sub_eq_zero]; field_simp; simp [eq_comm]
    rw [Nat.lt_succ_iff_lt_or_eq, @eq_comm _ d, (ih j).symm, all, all, ← forall_or_right]
    refine forall_congr' fun R => ?_
    rw [← zero i (step R).2.1, ← zero j (step R).1, (step R).2.2, mul_eq_zero, this, or_comm]

end Spread
end GaussianFoundations.Points.Isotropic
