import Gln.GaussianModel.Foundations.SlidingFunctions.EllipticCurves.Invariants
import Gln.GaussianModel.Foundations.SlidingFunctions.EllipticCurves.SatoTateMeasures

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Elliptic
open Matrix MeasureTheory
open Complex (I exp)

local notation "SU" => specialUnitaryGroup (Fin 2) ℂ

local instance instIsTopologicalGroupSubtypeMatrixFinOfNatNatComplexMemSubmonoidSpecialUnitaryGroup : IsTopologicalGroup SU where
  continuous_inv := continuous_subtype_val.star.subtype_mk _

local instance instCompactSpaceSubtypeMatrixFinOfNatNatComplexMemSubmonoidSpecialUnitaryGroup : CompactSpace SU := by
  have : IsClosed {A : Matrix (Fin 2) (Fin 2) ℂ | A.det = 1} := isClosed_eq (by fun_prop) continuous_const
  have : IsClosed (SU : Set (Matrix (Fin 2) (Fin 2) ℂ)) := isClosed_unitary.inter this
  exact isCompact_iff_compactSpace.1 <| (isCompact_closedBall (0 : ℂ) 1).matrix.of_isClosed_subset this
    fun _ m _ _ => mem_closedBall_zero_iff.2 (entry_norm_bound_of_unitary m.1 ..)

theorem period_unitary : HasPeriod (SU).subtype 0 := by
  have mem {a b : ℂ} (h : Complex.normSq a + Complex.normSq b = 1) : !![a, b; -star b, star a] ∈ SU := by
    replace h := congrArg Complex.ofReal h
    simp only [Complex.ofReal_add, ← Complex.mul_conj, Complex.ofReal_one] at h
    refine ⟨mem_unitaryGroup_iff.2 ?_, by simpa⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, -cons_mul] <;> grind
  obtain ⟨d, -, P⟩ := exists_period (ρ := (SU).subtype) (g := ⟨_, mem (a := exp I) (b := 0) (by simp [Complex.normSq_eq_norm_sq, Complex.norm_exp])⟩)
    (α := exp I) (β := exp (-I)) (by simp [← Complex.exp_conj]) (by simp [← Complex.exp_conj]) fun j l e => by
      rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, Complex.exp_eq_exp_iff_exists_int] at e
      obtain ⟨n, e⟩ := e
      replace e : n * Real.pi = j := by have := congrArg Complex.im e; simp at this; linarith
      exact (irrational_pi.intCast_mul (m := n) (by rintro rfl; simp [eq_comm, l.ne'] at e)).ne_nat j e
  obtain rfl : d = 0 := by_contra fun n => by
    have := P.linked (σ := ⟨_, mem (a := ⟨3 / 5, 4 / 5⟩) (b := 0) (by norm_num)⟩) (τ := ⟨_, mem (a := ⟨3 / 5, 0⟩) (b := ⟨4 / 5, 0⟩) (by norm_num)⟩) n
    norm_num [Linked, Complex.ext_iff, sq] at this
  exact P

def unitaryAngle (g : SU) : ℝ := .arccos (g.1.trace.re / 2)

theorem character_unitary (n) (g : SU) : character n (unitaryAngle g) = (sym n g.1).trace.re := by
  have real : star (g.1 0 0) = g.1 1 1 := by
    simpa [adjugate_fin_two] using congrFun₂ (left_inv_eq_right_inv g.2.1.1 (c := g.1.adjugate) (by rw [mul_adjugate, show g.1.det = 1 from g.2.2, one_smul])) 0 0
  have le := abs_le.1 ((Complex.abs_re_le_norm _).trans (entry_norm_bound_of_unitary g.2.1 0 0))
  have cos : (unitaryAngle g).cos = (g.1 0 0).re := by simpa [unitaryAngle, trace_fin_two, ← real] using Real.cos_arccos le.1 le.2
  rw [trace_sym (α := exp (unitaryAngle g * I)) (β := exp (-unitaryAngle g * I))
    (by rw [← Complex.two_cos, ← Complex.ofReal_cos, cos]; simp [trace_fin_two, ← real, Complex.add_conj]) (g.2.2.trans (by simp [← Complex.exp_add])),
    character, Finset.sum_range, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add, Nat.cast_sub i.is_le, ← Complex.exp_ofReal_mul_I_re]
  push_cast; ring_nf

theorem exists_haar [MeasurableSpace SU] [BorelSpace SU] : ∃ ν : Measure SU, ν.IsHaarMeasure ∧ HasMoments (ν.map fun g => .arccos (g.1.trace.re / 2)) 0 := by
  let ν : Measure SU := .haarMeasure ⊤
  have : IsProbabilityMeasure ν := ⟨Measure.haarMeasure_self⟩
  have m : AEMeasurable unitaryAngle ν := Continuous.aemeasurable (by unfold unitaryAngle; fun_prop)
  refine ⟨ν, inferInstance, (ae_map_iff m measurableSet_Icc).2 (.of_forall fun _ => ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩), fun n =>
    (integral_map m (by fun_prop)).trans ?_⟩
  let T : C(SU, ℂ) := ⟨fun g => (sym n g.1).trace, (continuous_sym.comp continuous_subtype_val).matrix_trace⟩
  have int (f : C(SU, ℂ)) : Integrable f ν := f.2.integrable_of_hasCompactSupport (.of_compactSpace _)
  simp only [character_unitary]
  suffices ∫ g, T g ∂ν = if 0 ∣ n then 1 else 0 from (integral_re (int T)).trans (by rw [this]; split_ifs <;> rfl)
  obtain ⟨j, rfl | rfl⟩ := n.even_or_odd'
  · obtain ⟨J, hJ⟩ := (ContinuousMap.coeFnLinearMap (α := SU) (M := ℂ) ℂ).dualMap_surjective_of_injective DFunLike.coe_injective
      ⟨⟨fun f => ∫ g, f g ∂ν, fun _ _ => integral_add (int _) (int _)⟩, fun c f => integral_const_mul c f⟩
    replace hJ (f : C(SU, ℂ)) : J f = ∫ g, f g ∂ν := LinearMap.congr_fun hJ f
    have det (g) : ((SU).subtype g).det = 1 := g.2.2
    refine (period_unitary.mult (n := j) ⟨J, ?_, fun σ => ?_⟩).trans (by simp) <;> simp only [det, one_pow, mul_one]
    · exact (hJ 1).trans (by simp)
    rw [← integral_mul_left_eq_self _ σ]
    refine .trans (congrArg J (funext fun g => ?_)) (hJ (T.comp (.mulLeft σ)))
    change (symHom (2 * j) (g.1 * σ.1)).trace = (symHom (2 * j) (σ.1 * g.1)).trace
    rw [map_mul, map_mul, trace_mul_comm]
  · rw [ite_eq_right (by simp), ← CharZero.neg_eq_self_iff, ← integral_neg]
    refine .trans (congrArg _ (funext fun g => ?_)) (integral_mul_left_eq_self T ⟨-1, by simp [mem_unitaryGroup_iff], by simp [det_neg]⟩)
    have : symHom (2 * j + 1) (-1 : Matrix _ _ ℂ) = -1 := by
      rw [← diagonal_one, ← diagonal_one, diagonal_neg, diagonal_neg]
      exact (sym_diagonal _).trans (congrArg _ (funext fun i => (pow_sub_mul_pow _ i.is_le).trans (Odd.neg_one_pow ⟨j, rfl⟩)))
    change -(symHom (2 * j + 1) g.1).trace = (symHom (2 * j + 1) (-1 * g.1)).trace
    rw [map_mul, this, neg_one_mul, trace_neg]

end GaussianFoundations.SlidingFunctions.Elliptic
