import Gln.GaussianModel.Foundations.Zeros.Defs
import Gln.GaussianModel.Foundations.Zeros.PeriodicPoints.Main
import Gln.GaussianModel.Foundations.Zeros.Binomial.Main
import Gln.GaussianModel.Foundations.Zeros.ExplicitFormula.Main
import Gln.GaussianModel.Foundations.Zeros.Margin.Main
import Gln.GaussianModel.Foundations.Zeros.ThetaDivisor.Main
import Gln.GaussianModel.Foundations.Zeros.EulerProduct.Main
import Gln.GaussianModel.Foundations.Zeros.RiemannZeta.FiniteLoss

noncomputable section
namespace GaussianFoundations.Cross
open Filter Topology Rules MeasureTheory Set ArithmeticFunction
open scoped ContDiff
open Zeros (Spectrum Full primeMeasure Riemann)
variable {L : Lin} [World L] [Sheaves L] {Z : Flow} {C : Square L Z} {ℓ : ℝ} {κ : Measure Z} {S : Spectrum Z} {β : Type} [Fintype β]

theorem _root_.GaussianFoundations.Flow.HasLength.short {H : Subgroup Z} (h : Z.HasLength H ℓ) (u) (m : u ∈ H) (l : |Z.pos u| < ℓ) : Z.pos u = 0 := by
  obtain ⟨n, e⟩ := h.dvd u m
  rw [e, abs_mul, abs_of_pos h.pos, mul_lt_iff_lt_one_left h.pos] at l
  simp [e, Int.abs_lt_one_iff.1 (mod_cast l : |n| < 1)]

theorem _root_.GaussianFoundations.Flow.HasLength.multiple {H : Subgroup Z} (h : Z.HasLength H ℓ) (j : ℕ) : ∃ u ∈ H, Z.pos u = j * ℓ :=
  let ⟨u, m, e⟩ := h.mem; ⟨u ^ j, pow_mem m j, by simp [e]⟩

theorem sum_corank_le {T : Type*} [Lattice T] [BoundedOrder T] [RankLattice T] (X : T) (K : β → T) (s : Finset β) :
    ∑ i ∈ s, (rk (⊤ : T) - rk (X ⊔ K i)) + (rk (⊤ : T) - rk (s.inf K)) ≤ rk (⊤ : T) - rk X + ∑ i ∈ s, (rk (⊤ : T) - rk (K i)) := by
  have : exc X (s.inf K) ≤ ∑ i ∈ s, exc X (K i) := by
    induction s using Finset.cons_induction with
    | empty => simp [exc]
    | cons i s n ih => grw [Finset.inf_cons, Finset.sum_cons, excess_inf_le₂, ih]
  simp only [exc, Finset.sum_sub_distrib] at this ⊢
  linarith [rk_mono (le_sup_left (a := X) (b := s.inf K))]

theorem weight_of_quadratic {c : ℝ} (h : ∀ a b, 0 ≤ a → 0 ≤ b → a < 1 → c * b < (1 - a) ^ 2 → C.box 1 a b = 0) (t : ℝ) :
    Weight C (Real.exp t) (1 - (|c| + 1) * Real.exp (-t)) := fun a b p q l => by
  have x : 0 < (|c| + 1) * Real.exp (-t) := by positivity
  have y : 0 ≤ Real.exp t * b := by positivity
  have e : (|c| + 1) * Real.exp (-t) * (Real.exp t * b) = (|c| + 1) * b := by rw [Real.exp_neg]; field_simp
  exact h a b p q (by linarith) ((mul_le_mul_of_nonneg_right (show c ≤ |c| + 1 by linarith [le_abs_self c]) q).trans_lt (by rw [← e]; nlinarith))

theorem weight_one (h : ∀ {a b}, 0 ≤ a → 0 ≤ b → C.box (a + b) a b = 0) {t : ℝ} (n : 0 ≤ t) : Weight C (Real.exp t) 1 := fun a b p q l =>
  C.box_le (by nlinarith [Real.one_le_exp n]) le_rfl le_rfl (h p q)

variable [C.Wide] [C.Subadditive] [C.Flat] [C.Cancels] [C.Composes] {Φ : β → Lin} [∀ i, Tensor (Φ i)] {x : ∀ i, PPoint C.Const C.Alg (Φ i)}
  {H : β → Subgroup Z}

theorem Orbits.le_atom (o : Orbits x H ℓ) (k : C.energy.Crosses κ) (l : ∀ i, Z.HasLength (H i) ℓ) (p : 0 < ℓ) {j : ℕ} (q : 0 < j) {w}
    (wt : Weight C (Real.exp (j * ℓ)) w) : .ofReal (Fintype.card β * ℓ * w) ≤ κ {z | Z.pos z = j * ℓ} :=
  (o.le_measure k p.le (by positivity) (fun i => (l i).multiple j) wt).trans (measure_mono (iUnion_subset fun _ _ => pos_of_classes))

variable (C) in
structure Solved (κ : Measure Z) (S : Spectrum Z) : Prop where
  crosses : C.energy.Crosses κ
  gives : S.Gives C.energy
  integral : S.Integral
  full : Full κ
  binomial {a b} : 0 ≤ a → 0 ≤ b → C.box (a + b) a b = 0

theorem exists_solved [Riemann] [C.Sharp] (k : C.energy.Crosses κ) (p : Zeros.Periodic κ) : ∃ S, Solved C κ S :=
  let ⟨S, g⟩ := Zeros.EnergyFormula.out k (Zeros.LossIsFinite.out k p)
  ⟨S, k, g, S.integral_of_thetaNonneg (Zeros.thetaNonneg C S.isTrace S.hasMargins fun _ => g.of_test), Zeros.IsFull.out k g,
    Zeros.binomial g k (Zeros.IsFull.out k g)⟩

namespace Solved
variable (h : Solved C κ S)
include h

theorem prime [Nonempty β] (o : Orbits x H ℓ) (l : ∀ i, Z.HasLength (H i) ℓ) : Fintype.card β = 1 ∧ ∃ p : ℕ, p.Prime ∧ ℓ = Real.log p := by
  have p := (l Classical.ofNonempty).pos
  have one : (1 : ℝ) ≤ Fintype.card β := mod_cast Fintype.card_pos
  have le : .ofReal (Fintype.card β * ℓ) ≤ primeMeasure {ℓ} := by
    rw [← h.full, Measure.restrict_eq_self _ (by simpa), Measure.map_apply Z.measurable_pos (by simp)]
    simpa [preimage] using o.le_atom h.crosses l p one_pos (weight_one h.binomial (by positivity))
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, Real.log n = ℓ := by
    by_contra! no
    simp only [Zeros.primeMeasure_singleton, no, ite_false, tsum_zero, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at le; nlinarith
  rw [Zeros.primeMeasure_log (by rintro rfl; simp at p), ENNReal.ofReal_le_ofReal_iff vonMangoldt_nonneg] at le
  have up := vonMangoldt_le_log (n := n)
  refine ⟨Nat.cast_injective (R := ℝ) (by push_cast; nlinarith), n.minFac, Nat.minFac_prime (by rintro rfl; simp at p), ?_⟩
  rw [vonMangoldt_apply] at le up; split_ifs at le up <;> nlinarith

theorem frobenius {Φ : Unit → Lin} [∀ i, Tensor (Φ i)] {x : ∀ i, PPoint C.Const C.Alg (Φ i)} {θ : Z} (p : 0 < Z.pos θ)
    (o : Orbits x (fun _ => .zpowers θ) (Z.pos θ)) {j : ℕ} (q : 0 < j) : .ofReal (Z.pos θ) ≤ κ (conjugatesOf (θ ^ j)) := by
  refine le_trans (by simp) ((o.le_measure h.crosses p.le (by positivity) (fun _ => (Z.hasLength_zpowers p).multiple j)
    (weight_one h.binomial (by positivity))).trans (measure_mono (iUnion_subset fun _ => ?_)))
  rintro _ ⟨g, _, ⟨n, rfl⟩, e, rfl⟩
  obtain rfl : n = j := by have := mul_right_cancel₀ p.ne' ((Z.pos_zpow θ n).symm.trans e); exact_mod_cast this
  exact isConj_iff.2 ⟨g, by simp⟩

theorem tame {ψ : ℝ → ℝ} (d : ContDiff ℝ ∞ ψ) (k : HasCompactSupport ψ) (n : 0 ≤ ψ) : C.energy.Tame (ψ ∘ Z.pos) :=
  ⟨(h.gives.of_test (Zeros.flowTestFunctions.comp_pos d k) fun _ => n _).1, d.continuous.comp Z.continuous_pos⟩

theorem cross {ψ ψ' : ℝ → ℝ} (t : C.energy.Tame (ψ ∘ Z.pos)) (t' : C.energy.Tame (ψ' ∘ Z.pos)) (lt : ∀ x ∈ tsupport ψ, ∀ y ∈ tsupport ψ', x < y) :
    Crossing C 0 (ψ ∘ Z.pos) (ψ' ∘ Z.pos) ∧ C.cross 0 (ψ ∘ Z.pos) (ψ' ∘ Z.pos) = ∫ ξ, (∫ σ, Real.exp σ * ψ σ * ψ' (σ + ξ)) ∂primeMeasure := by
  have d : Disjoint (tsupport (ψ ∘ Z.pos)) (tsupport (ψ' ∘ Z.pos)) := disjoint_left.2 fun z m m' =>
    (lt _ (tsupport_comp_subset_preimage ψ Z.continuous_pos m) _ (tsupport_comp_subset_preimage ψ' Z.continuous_pos m')).false
  refine ⟨⟨.zero, t.1, t'.1, inf_eq_zero t.nonneg t'.nonneg d⟩, (h.crosses.len .zero t t' d).trans ?_⟩
  have c : Continuous ψ := by simpa [Function.comp_def] using t.2.comp Z.continuous_real
  have c' : Continuous ψ' := by simpa [Function.comp_def] using t'.2.comp Z.continuous_real
  rw [← h.full, setIntegral_eq_integral_of_forall_compl_eq_zero, integral_map (by fun_prop)
    (StronglyMeasurable.integral_prod_right (Continuous.stronglyMeasurable (by fun_prop))).aestronglyMeasurable]
  · congr 1; ext z
    rw [← Z.measurePreserving_pos.map_eq, integral_map (by fun_prop) (by fun_prop)]; simp [Flow.exp]
  · intro ξ m; by_contra ne
    obtain ⟨σ, ne⟩ := exists_ne_zero_of_integral_ne_zero ne; simp only [mul_ne_zero_iff] at ne
    exact m (by simpa using lt _ (subset_tsupport ψ ne.1.2) _ (subset_tsupport ψ' ne.2))

end Solved

end GaussianFoundations.Cross
