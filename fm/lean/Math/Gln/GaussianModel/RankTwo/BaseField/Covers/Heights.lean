import Gln.GaussianModel.RankTwo.BaseField.Covers.CoverOfIntegers
import Gln.GaussianModel.Foundations.Integers.GaloisExtensions.ExactCovers
import Gln.GaussianModel.MaassForms.Variety.Axiomatic.Counting.ExtremeSlopes

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Integers Lin.Sub Filter Topology Galois Rules
open Maass Maass.Varieties
open Maass.Varieties.Printed.Counting (move_eq bdl_move_slope)
variable {L : Lin} [World L] [Sheaves L] [Places L] [HasCopies L] {ι : Type} [Finite ι] {Z : Flow} {B : L.Sub ι} {ε : ℝ}
  {Θ : Integers.Theta L} [o : Nonempty Θ.Over] (N : Cover Θ Z)

theorem Twist.exact_cover {B : L.Sub Unit} (m : N.field B) (b w : ℝ) :
    N.field (smoothing b B w) ∧ ∀ u, N.act u (smoothing b B w) = smoothing (Z.exp u * b) (N.act u B) (Z.exp u * w) := by
  obtain ⟨O⟩ := o
  obtain ⟨Z', M, l, k⟩ := O.exists_cover N
  obtain ⟨L', _, _, _, ⟨R⟩⟩ := CoversAreCurves.out M
  obtain ⟨mem, e⟩ := GaussianFoundations.Integers.Twist.exact_cover R R.curve.square rfl (fun _ _ => rfl) (k m) b w
  have := M.facts.intermediate (O.auxiliary_comparison.trans N.le) k mem fun g h => by simpa [e, Flow.exp, Z'.mem_ker.1 g.2] using congrArg (smoothing b · w) (h _ _ m)
  refine ⟨this, fun u => ?_⟩
  obtain ⟨z, p, h⟩ := O.exists_lift N M l k u
  rw [← h this, ← h m, e, Flow.exp, p]; rfl

theorem Cover.ht_act (m : N.field B) (b : Bdl B) (u) : Bdl (N.act u B) ∧ ht (N.act u B) = Z.exp u * ht B := by
  obtain ⟨O⟩ := o
  obtain ⟨Z', M, l, k⟩ := O.exists_cover N
  obtain ⟨L', _, _, _, ⟨R⟩⟩ := CoversAreCurves.out M
  obtain ⟨z, p, h⟩ := O.exists_lift N M l k u
  have := R.curve.bundle_translate_and_height (R.alg (k m)) (R.ext.bdl_iff.2 b) z
  rw [R.tr_ext (k m), h m, R.ext.bdl_iff, R.ext.ht_eq b, Flow.exp, p] at this
  exact ⟨this.1, (R.ext.ht_eq this.1).symm.trans this.2⟩

theorem Cover.exists_mem_class_dist_lt (m : N.field B) (e : 0 < ε) : ∃ A, (N.field A ∧ Bdl A) ∧ dist B A < ε := by
  let P := (N.field.toClass ⊓ Bdl).closure
  suffices P B from Metric.mem_closure_iff.1 this ε e
  have const : Neutral ≤ P := fun _ _ _ n => subset_closure ⟨N.act.constants_le n, n.1⟩
  have unit {X : L.Sub Unit} (m : N.field X) : P X := Metric.mem_closure_iff.2 fun ε e => by
    obtain ⟨A, d, b⟩ := Metric.dense_iff.1 Degrees.dense X ε e
    obtain ⟨t, p, (big : _ < t * _)⟩ := ((eventually_gt_atTop 0).and ((tendsto_id.atTop_mul_const (sub_pos.2 (Metric.mem_ball.1 d))).eventually_gt_atTop (ht A))).exists
    refine ⟨Printed.Counting.move t X, ⟨(Twist.exact_cover N m ..).1, bdl_move_slope ..⟩, lt_of_mul_lt_mul_left ?_ p.le⟩
    rw [dist_comm]
    linarith [move_eq p.le X, tiltHt_le p.le b X, ht_nonneg (bdl_move_slope t X)]
  obtain _ | _ := isEmpty_or_nonempty ι
  · rw [show B = ⊤ from top_unique fun y _ => Subsingleton.elim 0 y ▸ zero_mem B]; exact P.top
  obtain ⟨S, s, o⟩ := exists_on B
  obtain ⟨Φ, φ, n, o'⟩ := (ample (le_refl (constants L))).exists_packing ι s
  refine Class.IsCopyClosedClass.of_inf_pow ⟨Class.closed_closure _, fun g X h => map_mem_closure (perm g).continuous h fun Y k => ⟨N.field.perm_mem g k.1, (subbundle_perm_iff g).2 k.2⟩⟩
    (On.indep_compl o o').base φ.base_ne_bot ?_
  rw [← φ.packs.unpack_pack]
  exact P.unpack (const n) (unit (N.field.toClass.pack (N.act.constants_le n) m))

theorem Twist.exists_finiteHeight (m : N.field B) (e : 0 < ε) : ∃ A, N.field A ∧ dist B A < ε ∧ FiniteHeight fun u => N.act u A :=
  (N.exists_mem_class_dist_lt m e).imp fun A ⟨⟨a, b⟩, d⟩ => ⟨a, d, ht A, fun u => (N.ht_act a b u).imp_right fun h => (h.trans (mul_comm ..)).le⟩

end RankTwoForms
