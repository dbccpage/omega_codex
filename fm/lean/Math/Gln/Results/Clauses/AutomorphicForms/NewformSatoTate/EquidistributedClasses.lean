import Gln.Results.Clauses.AutomorphicForms.NewformSatoTate.Statement
import Gln.Results.Clauses.EllipticCurves.SatoTate.ThreeLaws
import Gln.Results.Clauses.EllipticCurves.SatoTate.IndependenceOfEll
import Gln.Results.Clauses.GaloisRepresentations.SatoTateLaw.WeylCriterionMean
import Gln.Results.Clauses.LieTheory.MaximalCompactSubgroups.TensorRepresentations
import Gln.Results.Clauses.EllipticCurves.Modularity.RationalNewform

set_option autoImplicit false

noncomputable section

open NumberField IsDedekindDomain MeasureTheory Filter Polynomial FontaineMazurTheory.SatoTate Matrix
open GeneralLinearForms.MainStatements₂ (PrimeSum Equidistributed fixedDim)
open GeneralLinearForms.MainStatements₂.Sato2 (HasMean)
open GeneralLinearForms.MainStatements₂.Classical2 (nm)

namespace MainClauses.ArithmeticGeometry.Law.Forms

open SatoTateMaximalCompact SatoTateMaximalCompact.WeylCriterionMean SatoTateMaximalCompact.TensorPowers

theorem prime_placeNorm₂ (v : RamanujanSelberg.Pl ℚ) : (nm v).Prime := (Newform.nm_prime_and_mem_asIdeal (.refl ℚ) v).1

theorem eventually_not_dvd {N : ℕ} (pos : 0 < N) : ∀ᶠ v : RamanujanSelberg.Pl ℚ in cofinite, ¬nm v ∣ N :=
  (Elliptic.Rational.primes (.refl ℚ) (P := fun p => ¬p ∣ N)).2 ((eventually_gt_atTop N).mono fun _ lt _ d => (Nat.le_of_dvd pos d).not_gt lt)

variable {K : Type} [Field K] [NumberField K]

theorem hasMean_iff {a : RamanujanSelberg.Pl K → ℂ} {m : ℂ} : HasMean a m ↔ HasNaturalMean a m := by
  refine ⟨fun h => (h.comp tendsto_natCast_atTop_atTop).congr fun X => ?_, fun h => (h.comp tendsto_nat_floor_atTop).congr' ?_⟩
  · have e : {v : RamanujanSelberg.Pl K | RamanujanSelberg.q v ≤ (X : ℝ)} = primesUpTo K X := Set.ext fun v => Nat.cast_le (α := ℝ) (m := Ideal.absNorm v.asIdeal) (n := X)
    simp only [Function.comp, e]
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    have e : {v : RamanujanSelberg.Pl K | RamanujanSelberg.q v ≤ x} = primesUpTo K ⌊x⌋₊ := Set.ext fun v => (Nat.le_floor_iff (n := Ideal.absNorm v.asIdeal) hx).symm
    rw [Function.comp, ← e]
    rfl

theorem exists_polynomial {s : Set ℂ} (fin : s.Finite) (h : ℂ → ℂ) : ∃ S : ℂ[X], ∀ c ∈ s, S.eval c = h c := by
  classical
  exact ⟨Lagrange.interpolate fin.toFinset id h, fun c hc => Lagrange.eval_interpolate_at_node (v := id) h (Set.injOn_id _) (fin.mem_toFinset.2 hc)⟩

variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [MeasurableSpace Γ] [BorelSpace Γ]
  (ν : Measure Γ) [ν.IsHaarMeasure] [IsProbabilityMeasure ν] {g : RamanujanSelberg.Pl K → Γ}

theorem integral_trace {d : ℕ} (T : Γ →* Matrix (Fin d) (Fin d) ℂ) (hT : Continuous T) : ∫ y, (T y).trace ∂ν = (fixedDim T : ℕ) := by
  have h0 := map_matrixIntegral ν (traceLinearMap (Fin d) ℂ ℂ) hT
  simp only [traceLinearMap_apply] at h0
  have h1 (h) : T h * matrixIntegral ν T = matrixIntegral ν T := by
    have := mul_matrixIntegral_mul ν (T h) 1 hT
    simp only [mul_one, ← map_mul] at this
    rw [this, mi_mul_left_eq ν T h]
  have proj : LinearMap.IsProj (Submodule.span ℂ {x : Fin d → ℂ | ∀ y, T y *ᵥ x = x}) (matrixIntegral ν T).toLin' := by
    refine ⟨fun x => Submodule.subset_span fun y => by rw [toLin'_apply, mulVec_mulVec, h1], fun x hx => ?_⟩
    induction hx using Submodule.span_induction with
    | mem x hx =>
      funext i
      have := map_matrixIntegral ν ⟨⟨fun A => (A *ᵥ x) i, fun A B => by simp [add_mulVec]⟩, fun c A => by simp [smul_mulVec]⟩ hT
      simpa [show ∀ y, T y *ᵥ x = x from hx] using this
    | zero => exact map_zero _
    | add x y _ _ a b => rw [map_add, a, b]
    | smul c x _ a => rw [map_smul, a]
  rw [← h0, ← trace_toLin'_eq, proj.trace]
  rfl

variable (g) in
def Good (F : Γ → ℂ) : Prop := Continuous F ∧ PrimeSum (fun v => F (g v)) fun x => (∫ y, F y ∂ν) * x

omit [Group Γ] [IsTopologicalGroup Γ] [ν.IsHaarMeasure] in
variable {ν} in
theorem Good.linear {F G : Γ → ℂ} (a : Good ν g F) (b : Good ν g G) (c : ℂ) : Good ν g fun y => c * F y + G y := by
  refine ⟨(continuous_const.mul a.1).add b.1, ?_⟩
  beta_reduce
  rw [integral_add ((intg ν a.1).const_mul c) (intg ν b.1), integral_const_mul]
  simpa only [add_mul, mul_assoc] using Three.primeSum_linear a.2 b.2 c

theorem good_trace (h : Equidistributed g) {n : Type} [Fintype n] [DecidableEq n] (T : Γ →* Matrix n n ℂ) (hT : Continuous T) : Good ν g fun y => (T y).trace := by
  let e := Fintype.equivFin n
  let R : Γ →* Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℂ := (reindexAlgEquiv ℂ ℂ e).toMonoidHom.comp T
  have hR : Continuous R := hT.matrix_submatrix e.symm e.symm
  have tr (y) : (T y).trace = (R y).trace := (e.symm.sum_comp fun i => T y i i).symm
  refine ⟨hT.matrix_trace, ?_⟩
  simp only [tr, integral_trace ν R hR]
  exact h.2 _ ⟨R.toHomUnits, Units.continuous_iff.2 ⟨hR, hR.comp continuous_inv⟩⟩

theorem good_polynomial (h : Equidistributed g) {n : Type} [Fintype n] [DecidableEq n] (T : Γ →* Matrix n n ℂ) (hT : Continuous T) (R P S : ℂ[X]) :
    Good ν g fun y => R.eval (T y).det * P.eval (S.eval (T y).det * (T y).trace) := by
  have one (j k : ℕ) : Good ν g fun y => (T y).det ^ k * (T y).trace ^ j := by
    have := good_trace ν h (n := Fin j → n) ⟨⟨fun y => (T y).det ^ k • matrixTensorPower j (T y), by simp [matrixTensorPower_one]⟩, fun x y => by
      simp [matrixTensorPower_mul, mul_pow, smul_smul, mul_comm]⟩
      ((hT.matrix_det.pow k).smul (continuous_matrix fun a b => continuous_finsetProd Finset.univ fun s _ => hT.matrix_elem (a s) (b s)))
    simpa [trace_tensorPower] using this
  have zero : Good ν g fun _ => 0 := by simpa using (one 0 0).linear (one 0 0) (-1)
  have two (j : ℕ) (S : ℂ[X]) : Good ν g fun y => S.eval (T y).det * (T y).trace ^ j := by
    induction S using Polynomial.induction_on' with
    | add p q a b => simpa [add_mul] using a.linear b 1
    | monomial k c => simpa [mul_assoc] using (one j k).linear zero c
  induction P using Polynomial.induction_on' with
  | add p q a b => simpa [mul_add] using a.linear b 1
  | monomial j c => simpa [mul_pow, mul_assoc, mul_left_comm] using (two j (R * S ^ j)).linear zero c

omit [CompactSpace Γ] [IsTopologicalGroup Γ] in
theorem mean_trace_det (h : Equidistributed g) {n : Type} [Fintype n] [DecidableEq n] (T : Γ →* Matrix n n ℂ) (hT : Continuous T) (F : ℂ × ℂ → ℂ) (hF : Continuous F) :
    HasNaturalMean (fun v => F ((T (g v)).trace, (T (g v)).det)) (∫ y, F ((T y).trace, (T y).det) ∂ν) :=
  hasMean_iff.1 (h.1 ν (fun y => F ((T y).trace, (T y).det)) (hF.comp (hT.matrix_trace.prodMk hT.matrix_det)) fun x y => by
    have e : T x⁻¹ * T (x * y) = T y := by rw [← map_mul, inv_mul_cancel_left]
    simp only [map_mul T _ x⁻¹, trace_mul_comm _ (T x⁻¹), det_mul_comm _ (T x⁻¹), e])

theorem integral_finite [Fintype Γ] [DiscreteTopology Γ] (F : Γ → ℂ) : ∫ y, F y ∂ν = (∑ y, F y) / Fintype.card Γ := by
  have a : ∑ x, ∫ y, F (x * y) ∂ν = ∫ y, ∑ x, F (x * y) ∂ν := (integral_finsetSum _ fun x _ => intg ν continuous_of_discreteTopology).symm
  have b (y) : ∑ x, F (x * y) = ∑ x, F x := Equiv.sum_comp (Equiv.mulRight y) F
  simp only [integral_mul_left_eq_self, b, integral_const, probReal_univ, one_smul, Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at a
  rw [← a, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]

end MainClauses.ArithmeticGeometry.Law.Forms
