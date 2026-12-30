import Gln.Reciprocity.FontaineMazur.FineMarks.Mark.VectorLength
import Gln.Reciprocity.FontaineMazur.FineMarks.Mark.BarycentreVariation

open Filter Topology Real NumberField FontaineMazurTheory.Traces FontaineMazurTheory.Boxes

namespace FontaineMazurTheory.Fine.Member

variable {Γ : Type} [Group Γ] {B : Base} {W : FrobeniusSetting Γ} (T : Member B W) (ι : InfinitePlace B.E)

theorem eventually_dist_fineMark_le {t n : ℕ} (le : t ≤ n) {ε : ℝ} (pos : 0 < ε) :
    ∃ r > (0 : ℝ), ∀ᶠ X in atTop, ∀ u ∈ Set.Icc 0 r, ∀ (S : W.Stage) (γ : Γ),
      dist (fineMark T.reader ι T.w T.trace S t n X γ) (fineMark T.reader ι T.w T.trace S t n (exp u * X) γ) ≤ ε := by
  obtain ⟨M, hM⟩ := T.reader.exists_weight_le
  replace hM g : (T.reader.weight g : ℝ) ≤ M := mod_cast hM g
  obtain ⟨θ, hθ, near⟩ := exists_dist_barycentre_le (c := M * √(t * B.unit)) (by positivity) pos
  have cont : Continuous fun u : ℝ => M * B.modulus (‖(√(exp u) ^ T.w)⁻¹ - 1‖ *
    (‖B.radix ^ t‖ * (B.radius * (‖(Pi.single ι 1 : B.Space)‖ * (T.bound * √(exp 1) ^ T.w))))) := by
    fun_prop (disch := intros; positivity)
  obtain ⟨r, hr, small⟩ := (nhds_basis_Icc_pos 0).eventually_iff.1
    ((eventually_le_nhds hθ).and ((cont.tendsto' 0 0 (by simp)).eventually_le_const hθ))
  refine ⟨r, hr, ?_⟩
  filter_upwards [near, eventually_beyond (W := W)] with X near hX u hu S γ
  obtain ⟨uθ, small⟩ := @small u ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have norm (g c) : ‖fineDatum T.reader S.toPoints t n g c‖ ≤ M * √(t * B.unit) :=
    (T.reader.norm_displaced_le _ le ..).trans (by grw [hM])
  refine near hu.1 uθ (isBarycentre_fineMark _ _ _ _ S t n hX.pos γ)
    (isBarycentre_fineMark _ _ _ _ S t n (mul_pos (exp_pos u) hX.pos) γ) (fun _ _ => norm ..) (fun _ _ => norm ..)
    fun p hp v => le_trans ?_ small
  simp only [fineDatum, AdicRep.Reader.displaced, EuclideanCone.dist_smul_smul]
  refine mul_le_mul (hM _) (S.dist_reading_le (T.reader.fills_displaced le _ fun z => B.toTorus (B.seed z * _))
    (T.reader.fills_displaced le _ fun z => B.toTorus (B.seed z * _)) fun x => ?_) dist_nonneg (by positivity)
  have e : T.boundedTrace (exp u * X) (S.frob v) - T.boundedTrace X (S.frob v) =
      ((√(exp u) ^ T.w)⁻¹ - 1) • T.boundedTrace X (S.frob v) := by
    simp only [boundedTrace, sqrt_mul (exp_pos u).le, mul_pow, mul_inv, mul_smul, sub_smul, one_smul]
  rw [sub_sub_sub_cancel_left, ← map_sub, slope_eq, slope_eq, ← mul_sub, ← mul_sub, e]
  refine (B.len_toTorus_le ..).trans ?_
  simp only [mul_smul_comm, norm_smul]
  exact mul_le_mul_of_nonneg_left (norm_mul_le_of_le le_rfl (norm_mul_le_of_le (B.norm_seed_le _)
    (norm_mul_le_of_le le_rfl (T.norm_boundedTrace_le hX hp v)))) (norm_nonneg _)

end FontaineMazurTheory.Fine.Member
