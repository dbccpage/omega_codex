import Gln.GaussianModel.RationalPoints.SharpPoints.Points
import Gln.GaussianModel.RationalPoints.SharpPoints.SpannedRepresentation

noncomputable section
namespace GaussianFoundations.Points
open Filter Topology Point
open scoped InnerProductSpace
variable {k : Type} [Field k] [Ground k] {L : Lin} [World L] [Module k L.M] [Scalars k L] {Z : Flow} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {K : Class L} [K.HasScalars k] {P : Point k L}

theorem Point.sharp_of_inner {I : Type*} {l : Filter I} [l.NeBot] {v : I → Height.Space k L} {u} (p : Bdl (P line)) (t : Tendsto v l (𝓝 u))
    (e : ∀ i, ⟪P.cls, v i⟫_ℂ = ⟪u, v i⟫_ℂ) (le : P.naive ≤ ‖u‖ ^ 2) : P.Sharp ∧ P.cls = u := by
  have h : ⟪P.cls, u⟫_ℂ = ⟪u, u⟫_ℂ := tendsto_nhds_unique ((tendsto_const_nhds.inner t).congr e) (tendsto_const_nhds.inner t)
  have b := sub_nonneg.1 (blur_nonneg p)
  obtain rfl : P.cls = u := by
    rw [← sub_eq_zero, ← norm_eq_zero, ← sq_nonpos_iff, norm_sub_sq (𝕜 := ℂ), h, inner_self_eq_norm_sq]; linarith
  exact ⟨⟨p, sub_eq_zero.2 (le.antisymm b)⟩, rfl⟩

theorem UnitaryFlowRepresentation.continuous_uncurry (R : UnitaryFlowRepresentation Z H) : Continuous fun p : H × Z => R.U p.2 p.1 :=
  continuous_prod_of_continuous_lipschitzWith _ 1 R.continuous fun z => (R.U z).lipschitz

def _root_.GaussianFoundations.Flow.quarter (Z : Flow) : Z := Z.real (-Real.log 4)

theorem exp_quarter_pow (n : ℕ) : Z.exp (Z.quarter ^ n) = ((2 ^ n)⁻¹) ^ 2 := by
  rw [Flow.quarter, ← Z.real_nat_mul, Z.exp_real, Real.exp_nat_mul, Real.exp_neg, Real.exp_log four_pos, ← inv_pow, pow_right_comm]; norm_num

def UnitaryFlowRepresentation.HasRecurrence (R : UnitaryFlowRepresentation Z H) : Prop := ∀ v {ε : ℝ}, 0 < ε → ∃ᶠ n : ℕ in atTop, ‖R.U (Z.quarter ^ n) v - v‖ < ε

theorem UnitaryFlowRepresentation.Discrete.hasRecurrence_of_discrete {R : UnitaryFlowRepresentation Z H} (d : R.Discrete) : R.HasRecurrence := fun v _ p => by simpa using d.recurrent Z.quarter (Set.finite_singleton v) p

variable (K) in
structure Spans (R : UnitaryFlowRepresentation Z H) (f : H →ₗᵢ[ℂ] Height.Space k L) : Prop where
  perm (g) {X : L.Sub (Fin 4)} : K X → K (perm g X)
  move (z) {P : Point k L} {v} : P.Over K → P.cls = f v → ∃ Q : Point k L, Q.Over K ∧ Q.cls = f (√(Z.exp z) • R.U z v) ∧ Q.blur = Z.exp z * P.blur
  dense : Dense (Submodule.span ℂ {v | ∃ P : Point k L, P.Over K ∧ P.cls = f v} : Set H)

namespace Spans
variable {R : UnitaryFlowRepresentation Z H} {f : H →ₗᵢ[ℂ] Height.Space k L} (h : Spans K R f) {v : H} {ε : ℝ}
include h

theorem over_copy (p : P.Over K) (g) : (P.copy g).Over K := over_iff.2 (by simpa using ⟨h.perm g (p.mem _), p.bdl⟩)

theorem eventually (p : P.Over K) (e : P.cls = f v) (pos : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ Q : Point k L, Q.Over K ∧ Q.cls = f (R.U (Z.quarter ^ n) v) ∧ Q.blur ≤ ε := by
  obtain ⟨s, big⟩ := pow_unbounded_of_one_lt (P.variance / ε) one_lt_two
  obtain ⟨S, o, c, var⟩ : ∃ S : Point k L, S.Over K ∧ S.cls = (2 ^ s : ℂ) • P.cls ∧ S.canonical < ‖S.cls‖ ^ 2 + (2 ^ s) ^ 2 * ε := by
    obtain ⟨g, d, -⟩ := exists_on_distinct_sites (fun _ : Fin (2 ^ s) => P) Set.countable_empty
    have b j := bundle_copy_line p.bdl (g j)
    refine ⟨_, d.joint.comb_over (fun _ => h.over_copy p _) 1, ?_, ?_⟩
    · simp [cls_comb b d, cls_copy p.bdl, ← Nat.cast_smul_eq_nsmul ℂ]
    · rw [canonical_comb_eq b d, cls_comb b d, add_lt_add_iff_left]
      simpa [variance_copy p.bdl, sq, mul_assoc] using (div_lt_iff₀ pos).1 big
  rw [← map_add_atTop_eq_nat s]
  refine ((tendsto_tate o.bdl).eventually_le_const var).mono fun r le => ?_
  obtain ⟨Q, q, a, b⟩ := h.move (Z.quarter ^ (r + s)) (v := (2 ^ (r + s) : ℝ) • v) (o.smul (2 ^ r : ℕ)) (by
    simp [cls_nsmul o.bdl, c, e, ← Complex.coe_smul, smul_smul, pow_add])
  refine ⟨Q, q, by rw [a, exp_quarter_pow, Real.sqrt_sq (by positivity), equiv_real, inv_smul_smul₀ (by positivity)], ?_⟩
  rw [tate_eq, div_le_iff₀ (by positivity), show (4 : ℝ) ^ r = (2 ^ r) ^ 2 by rw [pow_right_comm]; norm_num] at le
  rw [b, exp_quarter_pow, inv_pow, inv_mul_le_iff₀ (by positivity), Point.blur, cls_nsmul o.bdl, norm_smul, Complex.norm_natCast, pow_add 2 r s]
  push_cast; linarith

theorem dense_cls (d : R.HasRecurrence) : Dense {v | ∃ P : Point k L, P.Over K ∧ P.cls = f v} := by
  refine (h.dense.mono fun v m => ?_).of_closure
  induction m using Submodule.closure_induction with
  | zero => exact subset_closure ⟨0, over_zero, by simp⟩
  | add _ _ _ _ a b =>
    refine map_mem_closure₂ continuous_add a b fun v ⟨P, p, e⟩ w ⟨Q, q, e'⟩ => ?_
    obtain ⟨g, i⟩ := exists_indep (P line) (Q line)
    have i : Indep (P line) (Q.copy g line) := by simpa
    exact ⟨_, p.add (h.over_copy q g) (joint_of_indep i), by rw [cls_add p.bdl (bundle_copy_line q.bdl g) i, cls_copy q.bdl, e, e', map_add]⟩
  | smul_mem c v m =>
    obtain ⟨P, p, e⟩ := m
    obtain ⟨n, mono, t⟩ := MapClusterPt.tendsto_subseq (x := v) (u := fun n : ℕ => R.U (Z.quarter ^ n) v) <|
      Metric.nhds_basis_ball.mapClusterPt_iff_frequently.2 fun ε p => by simpa [dist_eq_norm] using d v p
    choose a l using fun x : ℂ => show ∃ a : GaussianInt, ‖x - a‖ ≤ 1 from ⟨⟨round x.re, round x.im⟩, (Complex.norm_le_abs_re_add_abs_im _).trans <| by
      simpa [GaussianInt.toComplex_def', -one_div] using add_le_add (abs_sub_round x.re) (abs_sub_round x.im)⟩
    have s : Tendsto (fun n : ℕ => (a (2 ^ n * c) : ℂ) * (2 ^ n)⁻¹) atTop (𝓝 c) := tendsto_iff_norm_sub_tendsto_zero.2 <|
      squeeze_zero (by simp) (fun n => by
        rw [norm_sub_rev, ← div_eq_mul_inv, sub_div' (by simp), mul_comm, norm_div]; grw [l]; simp) (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).inv_tendsto_atTop
    refine mem_closure_of_tendsto ((s.comp mono.tendsto_atTop).smul t) (.of_forall fun i => ?_)
    obtain ⟨Q, q, b, -⟩ := h.move (Z.quarter ^ n i) p e
    exact ⟨_, q.smul (a (2 ^ n i * c)), by rw [cls_smul q.bdl, b, exp_quarter_pow, Real.sqrt_sq (by positivity)]; simp [← Complex.coe_smul, smul_smul]⟩

theorem exists_seq (d : R.HasRecurrence) (u : H) : ∃ (P : ℕ → Point k L) (v : ℕ → H), (∀ n, (P n).Over K ∧ (P n).cls = f (v n)) ∧
    Tendsto v atTop (𝓝 u) ∧ SharpSeq atTop P ∧ Tendsto (fun n => (P n).naive) atTop (𝓝 (‖u‖ ^ 2)) := by
  have (n : ℕ) : ∃ (P : Point k L) (v : H), (P.Over K ∧ P.cls = f v) ∧ P.blur ≤ 1 / (n + 1) ∧ dist v u ≤ 1 / (n + 1) := by
    have pos : (0 : ℝ) < 1 / (n + 1) := by positivity
    obtain ⟨v, ⟨P, p, e⟩, l⟩ := (h.dense_cls d).exists_dist_lt u (half_pos pos)
    obtain ⟨r, near, Q, q, a, b⟩ := ((d v (half_pos pos)).and_eventually (h.eventually p e pos)).exists
    exact ⟨Q, _, ⟨q, a⟩, b, (dist_triangle_right _ u v).trans (by rw [dist_eq_norm]; linarith)⟩
  choose P v p b l using this
  have t := tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (by simp) l tendsto_one_div_add_atTop_nhds_zero_nat)
  have s := squeeze_zero (fun n => blur_nonneg (p n).1.bdl) b tendsto_one_div_add_atTop_nhds_zero_nat
  exact ⟨P, v, p, t, .of_norm (fun n => (p n).1.bdl) (by simpa [p] using t.norm) s, by simpa [Point.blur, p] using s.add (t.norm.pow 2)⟩

end Spans
end GaussianFoundations.Points
