import Gln.Reciprocity.AllWeights.PadicHodgeTheory.HodgeTateWeights.TwistDefs
import Gln.PadicHodgeTheory.DeRham.LocallyAnalytic.Actions

set_option maxHeartbeats 200000

noncomputable section

open Polynomial

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison

variable {p : ℕ} [Fact p.Prime]

namespace BinomialAux

open DeRhamLocal.AnalyticAux

variable {A : Type} [NormedCommRing A] [NormedAlgebra ℚ_[p] A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A]
  {N : A} {M : ℝ} {x : ℚ_[p]}

theorem exists_mul_sub_one (one : 1 ≤ M) (h : ‖N‖ ≤ M) (ne : x ≠ 0) (hx : p * M * ‖x‖ ≤ (p : ℝ)⁻¹ ^ 2) :
    ∃ V : A, V * (F N x - 1) = N := by
  have lt := hx.trans_lt q_sq_lt
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  let c : ℕ → A := fun i => x ^ i • (((i + 1).factorial : ℚ_[p])⁻¹ • ∏ l ∈ Finset.range i, (N - (l + 1 : ℕ)))
  have bd : ∀ i, ‖c i‖ ≤ p * (p * M * ‖x‖) ^ i := fun i => by
    have h1 : ‖∏ l ∈ Finset.range i, (N - (l + 1 : ℕ))‖ ≤ M ^ i := by
      refine (Finset.norm_prod_le _ _).trans ?_
      calc _ ≤ ∏ _l ∈ Finset.range i, M := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun l _ => norm_sub_nat one h _
        _ = _ := by simp
    have h2 := norm_inv_factorial (p := p) (i + 1)
    simp only [c]
    rw [norm_smul, norm_smul, norm_pow]
    calc _ ≤ ‖x‖ ^ i * ((p : ℝ) ^ (i + 1) * M ^ i) := by gcongr
      _ = _ := by ring
  have s : Summable c := Summable.of_norm_bounded ((summable_geometric_of_lt_one (by positivity) lt).mul_left _) bd
  have c0 : c 0 = 1 := by simp [c]
  have near : ‖1 - ∑' i, c i‖ < 1 := by
    rw [norm_sub_rev, s.tsum_eq_zero_add, c0, add_sub_cancel_left]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_tsum_le_of_forall_le fun i => (bd _).trans ?_) (q_lt (p := p))
    calc _ ≤ p * (p : ℝ)⁻¹ ^ 2 :=
        mul_le_mul_of_nonneg_left ((pow_le_of_le_one (by positivity) lt.le (Nat.succ_ne_zero i)).trans hx) hp.le
      _ = _ := by field_simp
  have un : IsUnit (∑' i, c i) := by simpa using isUnit_one_sub_of_norm_lt_one near
  obtain ⟨G, hG⟩ := un.exists_left_inv
  have e : F N x - 1 = (x • N) * ∑' i, c i := by
    rw [F, (summable_F one h lt).tsum_eq_zero_add, binomial_zero_right, pow_zero, one_smul, add_sub_cancel_left, ← s.tsum_mul_left]
    refine tsum_congr fun i => ?_
    simp only [c, bn, Finset.prod_range_succ', Nat.cast_zero, sub_zero, Algebra.smul_def, map_pow]
    ring
  refine ⟨x⁻¹ • G, ?_⟩
  rw [e, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, inv_mul_cancel₀ ne, one_smul, mul_left_comm, hG, mul_one]

omit [NormedAlgebra ℚ_[p] A] [CompleteSpace A] in
theorem norm_sub_int (one : 1 ≤ M) (h : ‖N‖ ≤ M) (l : ℤ) : ‖N - l‖ ≤ M := by
  rw [sub_eq_add_neg]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h ?_)
  rw [norm_neg]
  exact (IsUltrametricDist.norm_intCast_le_one A l).trans one

theorem F_shift_int (one : 1 ≤ M) (h : ‖N‖ ≤ M) (hx : p * M * ‖x‖ < 1) (ne : 1 + x ≠ 0) (j : ℤ) :
    F N x = (1 + x) ^ j • F (N - j) x := by
  obtain ⟨n, rfl | rfl⟩ := j.eq_nat_or_neg
  · simpa using F_shift one h hx n
  · rw [F_shift one (norm_sub_int one h (-n : ℤ)) hx n, smul_smul, zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero n ne),
      one_smul]
    simp

theorem exists_mul_sub (one : 1 ≤ M) (h : ‖N‖ ≤ M) (ne : x ≠ 0) (ne' : 1 + x ≠ 0) (hx : p * M * ‖x‖ ≤ (p : ℝ)⁻¹ ^ 2) (j : ℤ) :
    ∃ V : A, V * (F N x - algebraMap ℚ_[p] A ((1 + x) ^ j)) = N - j := by
  obtain ⟨V, hV⟩ := exists_mul_sub_one one (norm_sub_int one h j) ne hx
  refine ⟨((1 + x) ^ j)⁻¹ • V, ?_⟩
  rw [F_shift_int one h (hx.trans_lt q_sq_lt) ne' j, Algebra.algebraMap_eq_smul_one, ← smul_sub, smul_mul_smul_comm,
    inv_mul_cancel₀ (zpow_ne_zero j ne'), one_smul, hV]

theorem of_algebra {ι : Type} [Fintype ι] [DecidableEq ι] (φ : A →ₐ[ℚ_[p]] Matrix ι ι ℚ_[p]) (bd : ∀ y a b, ‖φ y a b‖ ≤ ‖y‖)
    (N : A) (s : Finset ℤ) : ∃ δ : ℝ, 0 < δ ∧
    ∀ u : ℤ_[p]ˣ, u ≠ 1 → ‖((u : ℤ_[p]) : ℚ_[p]) - 1‖ ≤ δ → ∃ (ψ : Matrix ι ι ℤ_[p]) (V : Matrix ι ι ℚ_[p]), SmallM ψ ∧
      (∀ a b, HasSum (fun i => (((u : ℤ_[p]) : ℚ_[p]) - 1) ^ i * DeRhamLocal.bin p (φ N) i a b) (ψ a b : ℚ_[p])) ∧
      V * (aeval ψ (∏ j ∈ s, (X - C ((u ^ j : ℤ_[p]ˣ) : ℤ_[p])))).map (algebraMap ℤ_[p] ℚ_[p]) =
        aeval (φ N) (∏ j ∈ s, (X - C (j : ℚ_[p]))) := by
  obtain ⟨M, one, h⟩ : ∃ M : ℝ, 1 ≤ M ∧ ‖N‖ ≤ M := ⟨_, le_max_left _ _, le_max_right _ _⟩
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  refine ⟨(p * M)⁻¹ * (p : ℝ)⁻¹ ^ 2, by positivity, fun u hu hδ => ?_⟩
  obtain ⟨x, ex⟩ : ∃ x, x = ((u : ℤ_[p]) : ℚ_[p]) - 1 := ⟨_, rfl⟩
  rw [← ex] at hδ ⊢
  have hx : p * M * ‖x‖ ≤ (p : ℝ)⁻¹ ^ 2 := (le_inv_mul_iff₀ (by positivity)).1 hδ
  have lt := hx.trans_lt q_sq_lt
  have ex' : 1 + x = algebraMap ℤ_[p] ℚ_[p] u := by rw [ex, add_sub_cancel]; rfl
  have ne : x ≠ 0 := fun e => hu (Units.ext (Subtype.ext (sub_eq_zero.1 (ex.symm.trans e))))
  have ne' : 1 + x ≠ 0 := ex' ▸ (u.isUnit.map _).ne_zero
  have small : ∀ a b, ‖φ (F N x - 1) a b‖ ≤ (p : ℝ)⁻¹ ^ 2 := fun a b => (bd _ a b).trans ((norm_F_sub_one one h lt).trans hx)
  let ψ : Matrix ι ι ℤ_[p] := .of fun a b => ⟨φ (F N x - 1) a b, (small a b).trans q_sq_lt.le⟩
  let m := (Algebra.ofId ℤ_[p] ℚ_[p]).mapMatrix (m := ι)
  have e : m (ψ + 1) = φ (F N x) := by
    rw [map_add, map_one, show m ψ = φ (F N x - 1) from rfl, map_sub, map_one, sub_add_cancel]
  choose V hV using exists_mul_sub one h ne ne' hx
  refine ⟨ψ + 1, φ (∏ j ∈ s, V j), fun a b => ?_, fun a b => ?_, ?_⟩
  · rw [add_sub_cancel_right, ← Ideal.mem_span_singleton, ← PadicInt.norm_le_pow_iff_mem_span_pow, zpow_neg, zpow_natCast,
      ← inv_pow]
    exact small a b
  · let ev : A →+ ℚ_[p] := ⟨⟨fun y => φ y a b, by simp⟩, by simp⟩
    have cev : Continuous ev := AddMonoidHomClass.continuous_of_bound ev 1 fun y => (bd y a b).trans_eq (one_mul _).symm
    have t := (summable_F one h lt).hasSum.map ev cev
    have e' : (((ψ + 1) a b : ℤ_[p]) : ℚ_[p]) = ev (F N x) := congrFun (congrFun e a) b
    have e'' : ∀ i, x ^ i * DeRhamLocal.bin p (φ N) i a b = ev (x ^ i • bn p N i) := fun i => by
      change _ = φ _ a b
      rw [map_smul, show φ (bn p N i) = _ from map_binomial φ.toRingHom (map_smul φ) N i]
      rfl
    simp only [e', e'']
    exact t
  · change _ * m _ = _
    rw [← aeval_algHom_apply, ← aeval_map_algebraMap ℚ_[p], e, aeval_algHom_apply, aeval_algHom_apply, ← map_mul,
      Polynomial.map_prod, map_prod, map_prod, ← Finset.prod_mul_distrib]
    refine congrArg φ (Finset.prod_congr rfl fun j _ => ?_)
    have z : algebraMap ℤ_[p] ℚ_[p] (u ^ j : ℤ_[p]ˣ) = (1 + x) ^ j := by
      have := congrArg Units.val (map_zpow (Units.map (algebraMap ℤ_[p] ℚ_[p]).toMonoidHom) u j)
      rw [Units.val_zpow_eq_zpow_val] at this
      rw [ex']
      exact this
    rw [Polynomial.map_sub, map_X, map_C, z, map_sub, map_sub, aeval_X, aeval_X, aeval_C, aeval_C, hV, map_intCast]

end BinomialAux

theorem exists_binomial {ι : Type} [Fintype ι] [DecidableEq ι] (D : Matrix ι ι ℚ_[p]) (s : Finset ℤ) : ∃ δ : ℝ, 0 < δ ∧
    ∀ u : ℤ_[p]ˣ, u ≠ 1 → ‖((u : ℤ_[p]) : ℚ_[p]) - 1‖ ≤ δ → ∃ (ψ : Matrix ι ι ℤ_[p]) (V : Matrix ι ι ℚ_[p]), SmallM ψ ∧
      (∀ a b, HasSum (fun i => (((u : ℤ_[p]) : ℚ_[p]) - 1) ^ i * DeRhamLocal.bin p D i a b) (ψ a b : ℚ_[p])) ∧
      V * (aeval ψ (∏ j ∈ s, (X - C ((u ^ j : ℤ_[p]ˣ) : ℤ_[p])))).map (algebraMap ℤ_[p] ℚ_[p]) = aeval D (∏ j ∈ s, (X - C (j : ℚ_[p]))) := by
  rcases isEmpty_or_nonempty ι with _ | _
  · exact ⟨1, one_pos, fun _ _ _ => ⟨0, 0, fun a => isEmptyElim a, fun a => isEmptyElim a, Subsingleton.elim _ _⟩⟩
  let e : ((ι → ℚ_[p]) →L[ℚ_[p]] ι → ℚ_[p]) ≃ₐ[ℚ_[p]] Matrix ι ι ℚ_[p] :=
    (Module.End.toContinuousLinearMap (ι → ℚ_[p])).symm.trans LinearMap.toMatrixAlgEquiv'
  obtain ⟨b, rfl⟩ := e.surjective D
  have := DeRhamLocal.AnalyticAux.ultra_end (p := p) (W := ι → ℚ_[p])
  let E := Algebra.elemental ℚ_[p] b
  let : NormedCommRing E := { (inferInstance : NormedRing E) with
    mul_comm := (Algebra.elemental.isMulCommutative ℚ_[p] b).is_comm.comm }
  have : NormOneClass E := ⟨ContinuousLinearMap.norm_id⟩
  have : CompleteSpace E := (Algebra.elemental.isClosed ℚ_[p] b).completeSpace_coe
  refine BinomialAux.of_algebra (A := E) (e.toAlgHom.comp E.val) (fun y a c => ?_) ⟨b, Algebra.elemental.self_mem _ _⟩ s
  have v : e y.1 a c = y.1 (Pi.single c 1) a := rfl
  refine (congrArg norm v).trans_le ((norm_le_pi_norm _ a).trans ((y.1.le_opNorm _).trans ?_))
  rw [Pi.norm_single, norm_one, mul_one]
  exact le_rfl

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison
