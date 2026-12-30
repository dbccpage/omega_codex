import Gln.GaussianModel.TensorProducts.FibreProduct.ToricInequalities.ExplicitStatement
import Gln.GaussianModel.TensorProducts.FibreProduct.ToricInequalities.ClosedCondition

noncomputable section
namespace GaussianTensorProducts.Product
open Grand Grand.Limit Grand.Limit.Build Filter Topology
open FormsAsCovers.Graph (base Pair)
open FormsAsCovers.Graph.Measure (orders)
open scoped OverRat

variable {n d : ℕ}

namespace Equation
variable {X : Type} [TopologicalSpace X]

theorem continuous_val (B : Exponent.Basis n) {c : X → Chain n} {U : X → ℝ} {k} (z : n ≠ 0) (cont : Continuous U) (order : ∀ x, HasOrder k (c x))
    (le : ∀ x, maj k (c x) ≤ U x) (h : ∀ i, Continuous fun x => (c x).val (B.fn i)) (φ) : Continuous fun x => (c x).val φ := by
  obtain ⟨l, C, pos, e⟩ := exists_exponent z k
  refine continuous_of_locally_uniform_approx_of_continuousAt fun x u m => ?_
  obtain ⟨ε, o, m⟩ := Metric.mem_uniformity_dist.1 m
  obtain ⟨s, lt⟩ := ((((B.tendsto φ l).mul_const C).mul_const (U x + 1)).eventually_lt_const (by simpa using o : _ < ε)).exists
  refine ⟨_, (cont.tendsto x).eventually_le_const (lt_add_one _), fun y => (c y).val (∑ i ∈ s, B.coeff i φ • B.fn i), ?_, fun y (near : U y ≤ U x + 1) => m ?_⟩
  · simpa using (continuous_finsetSum s fun i _ => (h i).const_mul (B.coeff i φ)).continuousAt
  obtain ⟨ψ, a, e⟩ := e (φ - ∑ i ∈ s, B.coeff i φ • B.fn i).val
  rw [Real.dist_eq, ← map_sub, Chain.val_apply, e]
  exact (((order y).abs_le a).trans (mul_le_mul_of_nonneg_left ((le y).trans near) ((size_nonneg ..).trans a))).trans_lt lt

theorem continuous_toric {E : Type} [AddCommGroup E] {v : X → Val E} (h : ∀ φ, Continuous (v · φ)) {D} (t : IsToric D) : Continuous fun x => D (v x) := by
  obtain ⟨_, _, ⟨_, a, rfl⟩, ⟨_, b, rfl⟩, rfl⟩ := t
  exact (Continuous.finset_sup'_apply a fun φ _ => h φ).sub (.finset_sup'_apply b fun φ _ => h φ)

variable (n d) in
theorem exists_majorant [NeZero n] [NeZero d] : ∃ (k : ℕ) (φ : ℕ → Exponent n × Exponent d), Summable (cheb ∘ φ) ∧ ∀ {p u}, HasSum (fun i => |pairVal p (φ i)|) u →
    HasOrder (orders n k).weak p.1 ∧ HasOrder (orders d k).weak p.2 ∧ maj (orders n k).weak p.1 + maj (orders d k).weak p.2 ≤ u := by
  obtain ⟨k, i, j⟩ := ((FormsAsCovers.Graph.JointVariety.eventually_chebNorm_le n).and (FormsAsCovers.Graph.JointVariety.eventually_chebNorm_le d)).exists
  obtain ⟨φ, s, a⟩ := (orders n k).major
  obtain ⟨ψ, t, b⟩ := (orders d k).major
  let χ : ℕ ⊕ ℕ → Exponent n × Exponent d := Sum.elim (φ ·, 0) (0, ψ ·)
  let e := Equiv.natSumNatEquivNat.symm
  have z (m) : (0 : Test (Fin m) ℝ).chebNorm = 0 := by simp [Test.chebNorm]
  refine ⟨k, χ ∘ e, (e.summable_iff (f := cheb ∘ χ)).2 (.sum _ ?_ ?_), fun {p u} h => ?_⟩
  · simpa [Function.comp_def, χ, cheb, z] using (s.mul_left (k : ℝ)).of_nonneg_of_le (fun _ => Test.chebNorm_nonneg _) fun _ => i _
  · simpa [Function.comp_def, χ, cheb, z] using (t.mul_left (k : ℝ)).of_nonneg_of_le (fun _ => Test.chebNorm_nonneg _) fun _ => j _
  replace h := (e.hasSum_iff (f := fun i => |pairVal p (χ i)|)).1 h
  obtain ⟨x, l⟩ := h.summable.comp_injective Sum.inl_injective
  obtain ⟨y, r⟩ := h.summable.comp_injective Sum.inr_injective
  replace a := @a p.1 x (l.congr_fun (by simp [χ]))
  replace b := @b p.2 y (r.congr_fun (by simp [χ]))
  exact ⟨a.1, b.1, by linarith [a.2, b.2, h.unique (l.sum r)]⟩

theorem exists_toric [NeZero n] (one : d = 1) {k q} {x : Chain n × Chain d} (same : SameLegs x) (a : HasOrder (orders n k).weak x.1)
    (b : HasOrder (orders d k).weak x.2) (pos : 0 < x.2.zp q) (no : ¬Obeys x.1 (densityTime x.2)) (U : ℝ) :
    ∃ D ε, IsToric D ∧ 0 < ε ∧ ε * U < D (pairVal x) ∧ ∀ {p}, SameLegs p → HasOrder (orders n k).weak p.1 → HasOrder (orders d k).weak p.2 →
      Obeys p.1 (densityTime p.2) → D (pairVal p) ≤ ε * (maj (orders n k).weak p.1 + maj (orders d k).weak p.2) := by
  obtain rfl : d = base n := one.trans (OverRat.out n).symm
  replace pos : 0 < x.1.zp q := by rwa [Chain.zp, same.1]
  let P := FormsAsCovers.Graph.Measure.Place (n := n) k .univ
  let y : P := ⟨toPair same, trivial, a, b, fun (z : pairVal x = 0) => by
    obtain ⟨ψ, -, e⟩ := (exists_exponent (NeZero.ne n) 0).choose_spec.choose_spec.2 (Chain.shrink q (Chain.origin n))
    rw [Chain.zp, Chain.anomaly, e, show x.1.val ψ = 0 by simpa using DFunLike.congr_fun z (ψ, 0)] at pos
    simp at pos⟩
  have : Nonempty P := ⟨y⟩
  have chains {m} [NeZero m] (c : P → Chain m) {s} (u : ∀ ψ, ∃ φ, ∀ p : P, p.pair.val φ = (c p).val ψ)
      (b : ∀ (p : P) {φ r}, size s φ ≤ r → |(c p).val φ| ≤ r * p.strong) : IsChains c := by
    obtain ⟨l, C, -, h⟩ := exists_exponent (NeZero.ne m) s
    choose ψ l e using h
    exact ⟨fun φ => (u (ψ φ)).imp fun _ k => funext fun p => (k p).trans (e ..).symm, _, C, fun φ p => by rw [e, mul_comm C]; exact b p (l φ)⟩
  obtain ⟨u, ⟨H, dom⟩, big, le⟩ := exists_divisor (x := y) one (chains (·.pair.chain) (fun ψ => ⟨(ψ, 0), by simp [Pair.val]⟩) fun p => p.abs_chain_le)
    (chains (·.pair.det) (fun ψ => ⟨(0, ψ), by simp [Pair.val]⟩) fun p => p.abs_det_le) pos no
  obtain ⟨ε, o, small⟩ := exists_pos_mul_lt big (U + y.weak)
  obtain ⟨A, pA, i⟩ := dom.1.1 _ (half_pos o)
  obtain ⟨B, pB, j⟩ := dom.convex.1 _ (half_pos o)
  refine ⟨_, ε, pA.toric.sub pB.toric, o, show _ < A y.pair.val - B y.pair.val by linarith [abs_le.1 (i y), abs_le.1 (j y)], fun {p} same a b obeys => ?_⟩
  by_cases z : pairVal p = 0
  · exact z ▸ (pA.toric.sub pB.toric).map_zero.trans_le (mul_nonneg o.le (add_nonneg a.nonneg b.nonneg))
  let y : P := ⟨toPair same, trivial, a, b, z⟩
  show A y.pair.val - B y.pair.val ≤ ε * y.weak
  linarith [abs_le.1 (i y), abs_le.1 (j y), le y obeys]

end Equation

open Equation in
theorem exists_countable_toric_inequalities (two : 2 ≤ n) (one : d = 1) : ∃ (φ : ℕ → Exponent n × Exponent d) (T : Set ((Val (Exponent n × Exponent d) → ℝ) × ℝ)),
    Summable (cheb ∘ φ) ∧ T.Countable ∧
    (∀ x ∈ T, IsToric x.1 ∧ 0 < x.2 ∧ ∀ p u, SameLegs p → Obeys p.1 (densityTime p.2) → HasSum (fun i => |pairVal p (φ i)|) u → x.1 (pairVal p) ≤ x.2 * u) ∧
    ∀ p u (q : ℕ), SameLegs p → 0 < p.2.zp q → HasSum (fun i => |pairVal p (φ i)|) u → (∀ x ∈ T, x.1 (pairVal p) ≤ x.2 * u) → Obeys p.1 (densityTime p.2) := by
  have : NeZero n := ⟨by omega⟩
  have : NeZero d := ⟨by omega⟩
  obtain ⟨k, φ, sum, w⟩ := Equation.exists_majorant n d
  obtain ⟨⟨B⟩, ⟨B'⟩⟩ := Exponent.HasBasis.out n, Exponent.HasBasis.out d
  let X := {x : (Chain n × Chain d) × ℝ // HasSum (fun i => |pairVal x.1 (φ i)|) x.2}
  let f (x : X) := (x.1.2, fun i => (x.1.1.1.val (B.fn i), x.1.1.2.val (B'.fn i)))
  let _ : TopologicalSpace X := .induced f inferInstance
  have : SecondCountableTopology X := TopologicalSpace.secondCountableTopology_induced _ _ f
  have c : Continuous f := continuous_induced_dom
  have cont (ψ : Exponent n × Exponent d) : Continuous fun x : X => pairVal x.1.1 ψ :=
    (continuous_val B (NeZero.ne n) c.fst (fun x => (w x.2).1) (fun x => (le_add_of_nonneg_right (w x.2).2.1.nonneg).trans (w x.2).2.2)
      (fun i => (continuous_pi_iff.1 c.snd i).fst) _).add
    (continuous_val B' (NeZero.ne d) c.fst (fun x => (w x.2).2.1) (fun x => (le_add_of_nonneg_left (w x.2).1.nonneg).trans (w x.2).2.2)
      (fun i => (continuous_pi_iff.1 c.snd i).snd) _)
  obtain ⟨T, sub, count, e⟩ := TopologicalSpace.isOpen_biUnion_countable {x : _ × ℝ | IsToric x.1 ∧ 0 < x.2 ∧
    ∀ p u, SameLegs p → Obeys p.1 (densityTime p.2) → HasSum (fun i => |pairVal p (φ i)|) u → x.1 (pairVal p) ≤ x.2 * u}
    (fun D => {x : X | D.2 * x.1.2 < D.1 (pairVal x.1.1)}) fun D m => isOpen_lt (c.fst.const_mul _) (continuous_toric cont m.1)
  refine ⟨φ, T, sum, count, sub, fun p u q same pos h all => not_not.1 fun no => ?_⟩
  obtain ⟨D, ε, t, o, lt, le⟩ := exists_toric one same (w h).1 (w h).2.1 pos no u
  obtain ⟨x, m, lt⟩ := Set.mem_iUnion₂.1 ((Set.ext_iff.1 e ⟨(p, u), h⟩).2 (Set.mem_biUnion (x := (D, ε))
    ⟨t, o, fun _ _ s b h => (le s (w h).1 (w h).2.1 b).trans (mul_le_mul_of_nonneg_left (w h).2.2 o.le)⟩ lt))
  exact (all x m).not_gt lt

end GaussianTensorProducts.Product
