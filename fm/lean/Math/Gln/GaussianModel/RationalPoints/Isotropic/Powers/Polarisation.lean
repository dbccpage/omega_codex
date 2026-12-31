import Gln.GaussianModel.RationalPoints.Isotropic.Dimension
import Gln.GaussianModel.RationalPoints.Construction.Reading.HermitianPolarization

namespace GaussianFoundations.Points.Isotropic
open MeasureTheory Matrix Set Construction
open scoped ComplexOrder

theorem Spread.of_rows {I : Type} {μ : Measure (Matrix I I ℂ)} {D : ℝ} {d : ℕ} (p : 0 < D) (p' : 0 < d)
    (psd : ∀ {n} (e : Fin n → I), e.Injective → ∀ᵐ A ∂μ, (A.submatrix e e).PosSemidef) (mean : ∀ o, ∫ A, A o o ∂μ = D) (int : ∀ a b, Integrable (· a b) μ)
    (h : ∀ {n} (e : Fin (n + 1) → I) {o}, e.Injective → o ∉ range e → ∀ (a) {E} (C), MeasurableSet E → (∀ m ∈ E, rowHeight a m ≤ C) →
      ∫⁻ A in {A | A.submatrix e e ∈ E}, .ofReal (‖∑ l, (a l : ℂ) * A o (e l)‖ ^ 2) ∂μ =
        .ofReal (D / d * ∫ A in {A | A.submatrix e e ∈ E}, rowHeight a (A.submatrix e e) ∂μ)) : Spread μ D d := by
  suffices key : ∀ {n} (e : Fin n → I) {o}, e.Injective → o ∉ range e → ∀ (a b) {E}, MeasurableSet E →
      IntegrableOn (fun A => A (e a) o * A o (e b)) {A | A.submatrix e e ∈ E} μ ∧
        ∫ A in {A | A.submatrix e e ∈ E}, A (e a) o * A o (e b) ∂μ = D / d * ∫ A in {A | A.submatrix e e ∈ E}, A (e a) (e b) ∂μ by
    refine ⟨p, p', psd, mean, fun {a b o} x y => ?_, fun e _ i n a b _ m => (key e i n a b m).2⟩
    obtain rfl | n := eq_or_ne a b
    · exact integrableOn_univ.1 (key ![a] (o := o) (Function.injective_of_subsingleton (α := Fin 1) _) (by simp [x.symm]) 0 0 .univ).1
    · exact integrableOn_univ.1 (key ![a, b] (o := o) (injective_pair_iff_ne.2 n) (by simp [x.symm, y.symm]) 0 1 .univ).1
  rintro (_ | n) e o i new j l E m
  · exact j.elim0
  set B := {A : Matrix I I ℂ | A.submatrix e e ∈ E}
  have mr a : Measurable fun A : Matrix I I ℂ => rowHeight a (A.submatrix e e) := by fun_prop
  have ir a : Integrable (fun A => rowHeight a (A.submatrix e e)) μ :=
    (integrable_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ => (int _ _).const_mul _).re
  have row (a : _ → GaussianInt) : IntegrableOn (fun A => ‖∑ l, (a l : ℂ) * A o (e l)‖ ^ 2) B μ ∧
      ∫ A in B, ‖∑ l, (a l : ℂ) * A o (e l)‖ ^ 2 ∂μ = ∫ A in B, D / d * rowHeight a (A.submatrix e e) ∂μ := by
    have pos : ∀ᵐ A ∂μ, 0 ≤ D / d * rowHeight a (A.submatrix e e) := (psd e i).mono fun A h => mul_nonneg (by positivity) <|
      (h.dotProduct_mulVec_nonneg (a ·)).1.trans_eq (congrArg _ (by simp only [dotProduct, mulVec, Finset.mul_sum]; congr! 2; simp; ring))
    have q : ∫⁻ A in B, .ofReal (‖∑ l, (a l : ℂ) * A o (e l)‖ ^ 2) ∂μ = ∫⁻ A in B, .ofReal (D / d * rowHeight a (A.submatrix e e)) ∂μ := by
      have mono : Monotone fun C : ℕ => B ∩ {A | rowHeight a (A.submatrix e e) ≤ C} := fun _ _ l _ x => ⟨x.1, le_trans (α := ℝ) x.2 (Nat.cast_le.2 l)⟩
      rw [show B = ⋃ C : ℕ, B ∩ {A | rowHeight a (A.submatrix e e) ≤ C} by ext; simp [exists_nat_ge], setLIntegral_iUnion_of_directed _ mono.directed_le,
        setLIntegral_iUnion_of_directed _ mono.directed_le]
      refine iSup_congr fun C => ?_
      rw [← ofReal_integral_eq_lintegral_ofReal ((ir a).const_mul _).integrableOn (ae_restrict_of_ae pos), integral_const_mul]
      exact h e i new a (E := E ∩ {m | rowHeight a m ≤ C}) C (m.inter (measurableSet_le (by fun_prop) measurable_const)) fun _ => And.right
    have s : AEStronglyMeasurable (fun A : Matrix I I ℂ => ‖∑ l, (a l : ℂ) * A o (e l)‖ ^ 2) (μ.restrict B) :=
      ((Finset.measurable_sum _ fun _ _ => (measurable_entry ..).const_mul _).norm.pow_const _).aestronglyMeasurable
    refine ⟨⟨s, (hasFiniteIntegral_iff_ofReal (.of_forall fun _ => by simp)).2 (q ▸ ((ir a).const_mul _).integrableOn.lintegral_lt_top)⟩, ?_⟩
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => by simp) s, q,
      integral_eq_lintegral_of_nonneg_ae (ae_restrict_of_ae pos) ((mr a).const_mul _).aestronglyMeasurable]
  obtain ⟨x, y⟩ := integral_polar (f := fun (A : Matrix I I ℂ) a => ‖∑ l, (a l : ℂ) * A o (e l)‖ ^ 2) (fun a => (row a).1) j l
  simp only [(row _).2] at y
  rw [← (integral_polar (f := fun (A : Matrix I I ℂ) a => D / d * rowHeight a (A.submatrix e e)) (fun a => ((ir a).const_mul _).integrableOn) j l).2] at y
  have e₁ : ∀ᵐ A ∂μ.restrict B, polar (fun a => ‖∑ l, (a l : ℂ) * A o (e l)‖ ^ 2) j l = A (e j) o * A o (e l) :=
    ae_restrict_of_ae <| (psd (Fin.cons o e) (Fin.cons_injective_iff.2 ⟨new, i⟩)).mono fun A h => by
      rw [← show star (A o (e j)) = A (e j) o from h.1.apply j.succ 0]
      refine .trans (congrArg (polar · j l) (funext fun a => ?_))
        congr($(polar_rowHeight (m := of fun j l => star (A o (e j)) * A o (e l)) (by ext; simp [mul_comm])) j l)
      rw [← Complex.ofReal_re (_ ^ 2), Complex.ofReal_pow, ← Complex.conj_mul', map_sum, Finset.sum_mul_sum, rowHeight]
      congr! 3; simp; ring
  refine ⟨x.congr e₁, (integral_congr_ae e₁).symm.trans (y.trans (.trans (integral_congr_ae (ae_restrict_of_ae ?_)) (integral_const_mul ..)))⟩
  filter_upwards [psd e i] with A h
  rw [← show _ = A (e j) (e l) from congr($(polar_rowHeight h.1) j l)]
  simp [polar, Finset.mul_sum, mul_left_comm]

end GaussianFoundations.Points.Isotropic
