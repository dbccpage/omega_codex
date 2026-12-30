import Gln.Reciprocity.FontaineMazur.Local.WeilGroups.MatrixCoefficient
import Gln.Reciprocity.FontaineMazur.Local.WeilGroups.Cesaro
import Gln.Reciprocity.FontaineMazur.Local.WeilGroups.InfinitePlaces

noncomputable section

open MeasureTheory Set Filter Topology
open scoped BigOperators ComplexConjugate

namespace FontaineMazurTheory.Local

variable {ι J : Type} {F F' : ℂˣ × (ι → ℂ) → ℂ}

namespace Groups

inductive IsPolynomial : (ℂˣ × (ι → ℂ) → ℂ) → Prop
  | monomial (c : ℂ) (n a b) : IsPolynomial fun p => c * (unitaryChar n p.1 * tensorTrace a b p.2)
  | add {F F' : ℂˣ × (ι → ℂ) → ℂ} : IsPolynomial F → IsPolynomial F' → IsPolynomial fun p => F p + F' p

namespace IsPolynomial

theorem continuous (h : IsPolynomial F) : Continuous F := by
  induction h with
  | monomial c n a b =>
    have (a : Multiset ι) : Continuous fun p : ℂˣ × (ι → ℂ) => (a.map p.2).prod := continuous_multiset_prod a fun _ _ => by fun_prop
    exact continuous_const.mul (.mul (by fun_prop) ((this a).mul (this b).star))
  | add _ _ h k => exact h.add k

theorem mul_conj (h : IsPolynomial F) (h' : IsPolynomial F') : IsPolynomial fun p => F p * conj (F' p) := by
  induction h with
  | add _ _ h k => simpa only [add_mul] using h.add k
  | monomial c n a b =>
    induction h' with
    | add _ _ h k => simpa only [map_add, mul_add] using h.add k
    | monomial c' n' a' b' =>
      convert monomial (c * conj c') (n + -n') (a + b') (b + a') using 2
      simp only [tensorTrace, map_mul, conj_unitaryChar, unitaryChar_add, Multiset.map_add, Multiset.prod_add, Complex.conj_conj]
      ring

theorem one : IsPolynomial fun _ : ℂˣ × (ι → ℂ) => 1 := by simpa [tensorTrace] using monomial (ι := ι) 1 0 0 0

theorem difference (i : ι) (P : Multiset (ℤ × ℝ)) : IsPolynomial fun p => p.2 i - parameterTrace P p.1 := by
  induction P using Multiset.induction with
  | empty => simpa [tensorTrace, parameterTrace] using monomial 1 0 {i} 0
  | cons n P ih =>
    convert ih.add (monomial (-1) n 0 0) using 2
    simp [tensorTrace, parameterTrace]
    ring

theorem prod [Fintype J] {F : J → ℂˣ × (ι → ℂ) → ℂ} (h : ∀ τ, IsPolynomial (F τ)) : IsPolynomial fun p => ∏ τ, F τ p := by
  rw [← Finset.prod_fn]
  exact Finset.prod_induction _ IsPolynomial (fun _ _ a b => by simpa [Pi.mul_def] using a.mul_conj (one.mul_conj b)) one fun τ _ => h τ

end IsPolynomial

end Groups

namespace Tower

open Groups

variable {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace} {G : Ground Λ}
  {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] (T : Tower K Ω G) [Fintype J]
  {ψ : K → Circle} {t : ι → K → ℂ} {P : J → ι → Multiset (ℤ × ℝ)} {D : ℝ → ℝ} {p : Pt K → Prop}

theorem measurableSet_complex : MeasurableSet (rectangle (Ioi 0) (T.gal.ker : Set K)) :=
  measurableSet_rectangle measurableSet_Ioi T.isClosed_ker_gal.measurableSet

theorem integrable_complexTotal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (hD : Weil.IsTest D)
    (sub : tsupport D ⊆ Ioi 0) {f : Pt K → E} (hf : Continuous f) : Integrable (fun φ => D φ.u • f φ) T.complexTotal :=
  have away := isAway_preimage (K := K) hD.hasCompactSupport fun m => lt_irrefl (0 : ℝ) (sub m)
  .restrict <| (integrableOn_iff_integrable_of_support_subset (s := Pt.u ⁻¹' tsupport D)
    fun _ ne => subset_tsupport D (left_ne_zero_of_smul ne)).1 <|
    ((hD.contDiff.continuous.comp TowerGroup.continuous_u).smul hf).continuousOn.integrableOn_of_subset_isCompact away.1
      away.measurableSet subset_rfl (T.archTotal_ne_top away)

theorem ae_of_testFunctions (h : ∀ D, Weil.IsTest D → 0 ≤ D → tsupport D ⊆ Ioi 0 → ∀ᵐ φ ∂T.complexTotal, D φ.u = 0 ∨ p φ) :
    ∀ᵐ φ ∂T.complexTotal, p φ := by
  choose D test nonneg _ one sub using fun n : ℕ => exists_test_between (isCompact_Icc (a := (1 / (n + 1) : ℝ)) (b := n))
    (isOpen_Ioi (a := 0)) fun _ m => Nat.one_div_pos_of_nat.trans_le m.1
  filter_upwards [ae_restrict_mem T.measurableSet_complex, ae_all_iff.2 fun n => h _ (test n) (nonneg n) (sub n)] with φ mem all
  obtain ⟨n, m⟩ := mem_iUnion.1 (Ioi_subset_iUnion mem.1)
  exact (all n).resolve_left (by simp [one n _ m])

theorem ae_ae_of_complexTotal (h : ∀ᵐ φ ∂T.complexTotal, p φ) :
    ∀ᵐ v, 0 < T.archMass v → ∀ᵐ φ ∂T.kernel v, φ ∈ rectangle (Ioi 0) T.gal.ker → p φ :=
  (T.ae_ae_of_archTotal (ae_imp_of_ae_restrict h)).mono fun _ h pos => h (T.prime_eq_zero pos)

variable {T}

theorem IsAngle.ae_not_isOfFinOrder (h : T.IsAngle ψ) : ∀ᵐ φ ∂T.complexTotal, ¬IsOfFinOrder (ψ φ.sheet) := by
  simp only [isOfFinOrder_iff_pow_eq_one, not_exists, not_and]
  refine ae_all_iff.2 fun n => ae_all_iff.2 fun pos => T.ae_of_testFunctions fun D hD nonneg sub => ?_
  let x (φ : Pt K) := (ψ φ.sheet : ℂ) ^ n
  have cont : Continuous x := (continuous_subtype_val.comp (h.continuous.comp TowerGroup.continuous_sheet)).pow n
  have int : Integrable (fun φ => D φ.u) T.complexTotal := by simpa using T.integrable_complexTotal hD sub (continuous_const (y := (1 : ℝ)))
  have each (k : ℕ) := T.integrable_complexTotal hD sub (f := fun φ => x φ ^ k) (by fun_prop)
  have lim := tendsto_integral_of_dominated_convergence (μ := T.complexTotal)
    (F := fun (m : ℕ) φ => (m⁻¹ : ℝ) • ∑ k ∈ Finset.range m, D φ.u • x φ ^ k)
    (f := fun φ => (({φ | x φ = 1}.indicator (fun φ => D φ.u) φ : ℝ) : ℂ)) _
    (fun m => (integrable_finset_sum (.range m) fun k _ => each k).1.const_smul (m⁻¹ : ℝ)) int.norm
    (fun m => .of_forall fun φ => norm_cesaro_le (by simp [x, Circle.norm_coe]) m) (.of_forall fun φ => by
      convert (tendsto_cesaro_pow (x := x φ) (by simp [x, Circle.norm_coe])).const_smul (D φ.u) using 2
      · rw [← Finset.smul_sum, smul_comm]
      · split_ifs with e <;> simp [e])
  simp only [integral_smul, integral_finset_sum _ fun k _ => each k, integral_complex_ofReal] at lim
  have decay : Tendsto (fun k : ℕ => (∫ φ, D φ.u • x φ ^ k ∂T.complexTotal).re) atTop (𝓝 0) := by
    simpa only [x, ← pow_mul, Function.comp_def, Complex.real_smul, id] using
      (h.decay D hD sub).comp (tendsto_id.const_mul_atTop' pos)
  have zero := tendsto_nhds_unique ((Complex.continuous_re.tendsto _).comp lim)
    (decay.cesaro_smul.congr fun m => by simp only [Function.comp_apply, Complex.smul_re, Complex.re_sum])
  filter_upwards [(integral_eq_zero_iff_of_nonneg (indicator_nonneg fun (φ : Pt K) _ => nonneg φ.u)
    (int.indicator (isClosed_eq cont continuous_const).measurableSet)).1 zero] with φ e
  exact or_iff_not_imp_right.2 fun one => by
    simpa [show x φ = 1 from congrArg ((↑) : Circle → ℂ) (not_not.1 one)] using e

namespace HasMoments

variable (h : T.HasMoments ψ t P)
include h

theorem continuous_traces : Continuous fun φ : Pt K => (complexCoord ψ φ, (t · φ.sheet)) :=
  (continuous_complexCoord h.isAngle.continuous).prodMk (continuous_pi fun i => (h.continuous i).comp TowerGroup.continuous_sheet)

theorem continuous_parameters (τ : J) :
    Continuous fun φ : Pt K => (complexCoord ψ φ, fun i => parameterTrace (P τ i) (complexCoord ψ φ)) := by
  have := continuous_complexCoord h.isAngle.continuous
  fun_prop

theorem integral_polynomial (hF : IsPolynomial F) (hD : Weil.IsTest D) (sub : tsupport D ⊆ Ioi 0) :
    ∫ φ, D φ.u * F (complexCoord ψ φ, (t · φ.sheet)) ∂T.complexTotal =
      𝔼 τ, ∫ φ, D φ.u * F (complexCoord ψ φ, fun i => parameterTrace (P τ i) (complexCoord ψ φ)) ∂T.complexTotal := by
  induction hF with
  | monomial c n a b => simp only [mul_left_comm _ c, integral_const_mul, ← Finset.mul_expect, h.moment D hD sub]
  | @add F F' a b e f =>
    have add {g : Pt K → _} (hg : Continuous g) := integral_add (T.integrable_complexTotal hD sub (a.continuous.comp hg))
      (T.integrable_complexTotal hD sub (b.continuous.comp hg))
    simp only [Function.comp, Complex.real_smul] at add
    simp only [mul_add, add h.continuous_traces, add (h.continuous_parameters _), Finset.expect_add_distrib, e, f]

theorem ae_eq_zero_iff (hF : IsPolynomial F) : (∀ᵐ φ ∂T.complexTotal, F (complexCoord ψ φ, (t · φ.sheet)) = 0) ↔
    ∀ τ, ∀ᵐ φ ∂T.complexTotal, F (complexCoord ψ φ, fun i => parameterTrace (P τ i) (complexCoord ψ φ)) = 0 := by
  have iff {g : Pt K → _} (hg : Continuous g) : (∀ᵐ φ ∂T.complexTotal, F (g φ) = 0) ↔
      ∀ D, Weil.IsTest D → 0 ≤ D → tsupport D ⊆ Ioi 0 → ∫ φ, D φ.u * Complex.normSq (F (g φ)) ∂T.complexTotal = 0 :=
    ⟨fun k _ _ _ _ => integral_eq_zero_of_ae (k.mono fun _ e => by simp [e]), fun k => T.ae_of_testFunctions fun D a b c =>
      ((integral_eq_zero_iff_of_nonneg (fun φ => mul_nonneg (b _) (Complex.normSq_nonneg _))
        (T.integrable_complexTotal a c (Complex.continuous_normSq.comp (hF.continuous.comp hg)))).1 (k D a b c)).mono
          fun _ e => by simpa using e⟩
  simp only [iff h.continuous_traces, iff (h.continuous_parameters _), forall_comm (α := J)]
  refine forall₄_congr fun D a b c => ?_
  have := h.integral_polynomial (hF.mul_conj hF) a c
  simp only [Complex.mul_conj, ← Complex.ofReal_mul, integral_complex_ofReal, ← Complex.ofReal_expect, Complex.ofReal_inj] at this
  rw [this, Finset.expect_eq_zero_iff_of_nonneg fun _ _ => integral_nonneg fun φ => mul_nonneg (b _) (Complex.normSq_nonneg _)]
  simp

theorem exists_of_mem_support {φ : Pt K} (mem : φ ∈ T.complexTotal.support) :
    ∃ τ, ∀ i, t i φ.sheet = parameterTrace (P τ i) (complexCoord ψ φ) := by
  by_contra! none
  choose i ne using none
  have hF := IsPolynomial.prod fun τ => .difference (i τ) (P τ (i τ))
  exact Finset.prod_ne_zero_iff.2 (fun τ _ => sub_ne_zero.2 (ne τ)) <| Measure.support_subset_of_isClosed
    (isClosed_eq (hF.continuous.comp h.continuous_traces) continuous_const)
    ((h.ae_eq_zero_iff hF).2 fun τ => .of_forall fun _ => Finset.prod_eq_zero (Finset.mem_univ τ) (sub_self _)) mem

end HasMoments

end Tower

end FontaineMazurTheory.Local
