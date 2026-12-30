import Mathlib

noncomputable section
namespace ShtukaTheory.Abelian.Peak.Fibres
open Polynomial Matrix Module TensorProduct

variable {D : ℕ}

theorem traceMatrix_mulVec {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (b : Basis (Fin D) R S) (x : S) :
    Algebra.traceMatrix R b *ᵥ b.equivFun x = fun i => Algebra.trace R S (x * b i) :=
  Algebra.traceMatrix_of_basis_mulVec b x

theorem exists_split {S : Type} [CommRing S] [Algebra ℂ S] (b : Basis (Fin D) ℂ S)
    (h : (Algebra.traceMatrix ℂ b).det ≠ 0) : ∃ χ : Fin D → S →ₐ[ℂ] ℂ, ∀ x, Algebra.trace ℂ S x = ∑ z, χ z x := by
  have := Module.Finite.of_basis b
  have : IsArtinianRing S := .of_finite ℂ S
  have : IsReduced S := ⟨fun x hx => b.equivFun.map_eq_zero_iff.1 <| eq_zero_of_mulVec_eq_zero h <| by
    rw [traceMatrix_mulVec]
    exact funext fun i => (Algebra.isNilpotent_trace_of_isNilpotent ((Commute.all _ _).isNilpotent_mul_right hx)).eq_zero⟩
  let E : S ≃ₐ[ℂ] (MaximalSpectrum S → ℂ) := ((IsArtinianRing.equivPi S).restrictScalars ℂ).trans <|
    .piCongrRight fun m => (AlgEquiv.ofBijective (Algebra.ofId ℂ (S ⧸ m.asIdeal))
      IsAlgClosed.algebraMap_bijective_of_isIntegral).symm
  have := Fintype.ofFinite (MaximalSpectrum S)
  classical
  let σ : Fin D ≃ MaximalSpectrum S := (b.map E.toLinearEquiv).indexEquiv (Pi.basisFun ℂ _)
  refine ⟨fun z => (Pi.evalAlgHom ℂ (fun _ => ℂ) (σ z)).comp E.toAlgHom, fun x => ?_⟩
  rw [← Algebra.trace_eq_of_algEquiv E, Algebra.trace_eq_matrix_trace (Pi.basisFun ℂ _), Matrix.trace, ← σ.sum_comp]
  simp [Algebra.leftMulMatrix_eq_repr_mul]

variable {R B : Type} [CommRing R] [CommRing B]

theorem exists_fibre [Algebra R B] (f : Basis (Fin D) R B) (s : R →+* ℂ) (h : s (Algebra.traceMatrix R f).det ≠ 0) :
    ∃ χ : Fin D → B →+* ℂ, (∀ z p, χ z (algebraMap R B p) = s p) ∧
      (of fun z i => χ z (f i))ᵀ * (of fun z i => χ z (f i)) = s.mapMatrix (Algebra.traceMatrix R f) := by
  let _ := s.toAlgebra
  have tr (x : B) : Algebra.trace ℂ (ℂ ⊗[R] B) (1 ⊗ₜ x) = s (Algebra.trace R B x) := by
    rw [Algebra.trace_apply, ← Algebra.baseChange_lmul]
    have := Module.Finite.of_basis f
    have := Module.Free.of_basis f
    exact LinearMap.trace_baseChange _ ℂ
  have eq : Algebra.traceMatrix ℂ (f.baseChange ℂ) = s.mapMatrix (Algebra.traceMatrix R f) := by
    ext i j
    simp [tr]
  obtain ⟨χ, hχ⟩ := exists_split (f.baseChange ℂ) (by rwa [eq, ← RingHom.map_det])
  refine ⟨fun z => (χ z).toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom, fun z p => ?_, ?_⟩
  · exact (((χ z).restrictScalars R).comp Algebra.TensorProduct.includeRight).commutes p
  · rw [← eq]
    ext i j
    simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply, hχ, map_mul, Matrix.mul_apply]
    simp

theorem discr_ne_zero [IsDomain R] [CharZero R] [IsDomain B] [Algebra R B] (f : Basis (Fin D) R B) :
    (Algebra.traceMatrix R f).det ≠ 0 := fun h => by
  have := Module.Finite.of_basis f
  obtain ⟨c, hc, e⟩ := exists_mulVec_eq_zero_iff.2 h
  obtain ⟨x, rfl⟩ := f.equivFun.surjective c
  rw [traceMatrix_mulVec] at e
  have all : Algebra.traceForm R B x = 0 := f.ext fun i => congrFun e i
  obtain ⟨p, hp, y, hy⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := R) x).exists_nonzero_dvd
    (mem_nonZeroDivisors_of_ne_zero (f.equivFun.map_ne_zero_iff.1 hc))
  have := LinearMap.congr_fun all y
  rw [Algebra.traceForm_apply, ← hy, Algebra.trace_algebraMap_of_basis f] at this
  obtain ⟨i⟩ := f.index_nonempty
  simp [hp, i.pos.ne'] at this

theorem exists_bound {ι : Type} [Finite ι] (p : ι → ℂ[X]) : ∃ M ≥ 0, ∀ i t, ‖t‖ ≤ 1 → ‖(p i).eval t‖ ≤ M := by
  have := Fintype.ofFinite ι
  obtain ⟨M, h⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (f := fun t i => (p i).eval t) (by fun_prop)
  exact ⟨M, (norm_nonneg _).trans (h 0 (by simp)), fun i t ht =>
    (norm_le_pi_norm (fun i => (p i).eval t) i).trans (h t (by simpa using ht))⟩

theorem norm_sum_mul_le {a b : Fin D → ℂ} {α β : ℝ} (ha : ∀ i, ‖a i‖ ≤ α) (hb : ∀ i, ‖b i‖ ≤ β) :
    ‖∑ i, a i * b i‖ ≤ D * (α * β) :=
  (norm_sum_le_of_le _ fun i _ => norm_mul_le_of_le (ha i) (hb i)).trans (by simp)

theorem mahler_le {p : ℂ[X]} {b : ℝ} (h : ∀ t, ‖t‖ ≤ 1 → ‖p.eval t‖ ≤ b) : p.mahlerMeasure ≤ b := by
  refine p.mahlerMeasure_le_sqrt_sum_sq_norm_coeff.trans (Real.sqrt_le_iff.2 ⟨(norm_nonneg _).trans (h 0 (by simp)), ?_⟩)
  rw [sum_sq_norm_coeff_eq_circleAverage]
  refine Real.circleAverage_mono_on_of_le_circle (ContinuousOn.circleIntegrable zero_le_one (by fun_prop)) fun t ht => ?_
  gcongr
  exact h t (le_of_eq (by simpa using ht))

variable {K : Type} [Field K] [Algebra K[X] B] (f : Basis (Fin D) K[X] B) (e : K →+* ℂ)

def Above (χ : B →+* ℂ) (t : ℂ) : Prop := ∀ p : K[X], χ (algebraMap _ B p) = (p.map e).eval t

theorem exists_value_bound : ∃ M ≥ 0, ∀ χ t, Above e χ t → ‖t‖ ≤ 1 → ∀ i, ‖χ (f i)‖ ≤ M := by
  obtain ⟨M, h0, hM⟩ := exists_bound fun a : Fin D × Fin D => (f.repr (f a.1 * f a.1) a.2).map e
  refine ⟨D * M, by positivity, fun χ t h ht i => ?_⟩
  have : Nonempty (Fin D) := ⟨i⟩
  obtain ⟨k, hk⟩ := Finite.exists_max fun i => ‖χ (f i)‖
  have eq := congrArg χ (f.sum_repr (f k * f k))
  simp only [map_sum, Algebra.smul_def, map_mul, h _] at eq
  have := norm_sum_mul_le (fun l => hM (k, l) t ht) hk
  rw [eq, norm_mul, ← mul_assoc] at this
  refine (hk i).trans ?_
  rcases (norm_nonneg (χ (f k))).eq_or_lt with z | z
  · rw [← z]; positivity
  · exact le_of_mul_le_mul_right this z

theorem exists_coeff_bound [CharZero K] [IsDomain B] : ∃ M ≥ 0, ∀ (P : Fin D → ℂ[X]) (b : ℝ), 0 ≤ b →
    (∀ χ t, Above e χ t → ‖t‖ ≤ 1 → ‖∑ i, (P i).eval t * χ (f i)‖ ≤ b) →
    ∀ i m, ‖(P i).coeff m‖ ≤ 2 ^ (P i).natDegree * (M * b) := by
  set T := Algebra.traceMatrix K[X] f
  obtain ⟨M, h0, hM⟩ := exists_value_bound f e
  obtain ⟨A, a0, hA⟩ := exists_bound fun a : Fin D × Fin D => (T.adjugate a.1 a.2).map e
  have pos : 0 < (T.det.map e).mahlerMeasure := mahlerMeasure_pos_of_ne_zero (Polynomial.map_ne_zero (discr_ne_zero f))
  refine ⟨D * A * D * M / (T.det.map e).mahlerMeasure, by positivity, fun P b hb h i m => ?_⟩
  have key : (T.det.map e * P i).mahlerMeasure ≤ D * (A * (D * (M * b))) := mahler_le fun t ht => by
    let s := (evalRingHom t).comp (mapRingHom e)
    rw [eval_mul]
    change ‖s T.det * _‖ ≤ _
    by_cases z : s T.det = 0
    · rw [z, zero_mul, norm_zero]; positivity
    obtain ⟨χ, ab, eq⟩ := exists_fibre f s z
    set V := of fun z i => χ z (f i)
    have : s T.det * (P i).eval t = (s.mapMatrix T.adjugate *ᵥ Vᵀ *ᵥ V *ᵥ fun i => (P i).eval t) i := by
      rw [mulVec_mulVec _ Vᵀ, eq, mulVec_mulVec, RingHom.map_adjugate, adjugate_mul, smul_mulVec, one_mulVec,
        RingHom.map_det]
      rfl
    rw [this]
    refine norm_sum_mul_le (fun k => hA (i, k) t ht) fun k => norm_sum_mul_le (fun z => hM _ t (ab z) ht k) fun z => ?_
    rw [mulVec, dotProduct_comm]
    exact h _ t (ab z) ht
  refine (norm_coeff_le_choose_mul_mahlerMeasure m _).trans (mul_le_mul (mod_cast Nat.choose_le_two_pow _ _) ?_
    (mahlerMeasure_nonneg _) (by positivity))
  rw [mahlerMeasure_mul] at key
  rw [div_mul_eq_mul_div, le_div_iff₀ pos]
  linarith

theorem exists_full_fibre [CharZero K] [IsDomain B] :
    ∃ (t : ℂ) (χ : Fin D → B →+* ℂ), ‖t‖ ≤ 1 / 2 ∧ (∀ z, Above e (χ z) t) ∧ (of fun i z => χ z (f i)).det ≠ 0 := by
  have inf : (Metric.closedBall (0 : ℂ) (1 / 2)).Infinite := infinite_of_mem_nhds 0 (Metric.closedBall_mem_nhds _ (by simp))
  obtain ⟨t, ht, ne⟩ := inf.exists_notMem_finite (finite_setOfPred_isRoot (Polynomial.map_ne_zero (f := e) (discr_ne_zero f)))
  obtain ⟨χ, ab, eq⟩ := exists_fibre f ((evalRingHom t).comp (mapRingHom e)) ne
  refine ⟨t, χ, by simpa using ht, ab, fun z => ne ?_⟩
  have := congrArg det eq
  rw [← RingHom.map_det, det_mul] at this
  exact this.symm.trans (mul_eq_zero_of_left z _)

theorem norm_eval_le {p : ℂ[X]} {t : ℂ} {b : ℝ} (ht : ‖t‖ ≤ 1 / 2) (h : ∀ m, ‖p.coeff m‖ ≤ b) : ‖p.eval t‖ ≤ b * 2 := by
  rw [eval_eq_sum_range]
  refine (norm_sum_le_of_le (n := fun m => b * (1 / 2) ^ m) _ fun m _ =>
    norm_mul_le_of_le (h m) (by rw [norm_pow]; gcongr)).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_geometric_two_le _) ((norm_nonneg _).trans (h 0))

end ShtukaTheory.Abelian.Peak.Fibres
