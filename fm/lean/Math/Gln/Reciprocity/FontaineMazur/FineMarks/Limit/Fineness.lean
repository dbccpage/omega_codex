import Gln.Reciprocity.FontaineMazur.FineMarks.Limit.ReadingAtStages
import Gln.Reciprocity.FontaineMazur.FineMarks.Mark.LatticeVectors
import Gln.Reciprocity.FontaineMazur.FineMarks.Mark.Congruence
import Gln.Reciprocity.FontaineMazur.FineMarks.Mark.UniformContinuity

open Filter Real NumberField FontaineMazurTheory.Boxes
open scoped BigOperators

namespace FontaineMazurTheory.Fine.Member

variable {Γ : Type} [Group Γ] {B : Base} {W : FrobeniusSetting Γ} (T : Member B W) (ι : InfinitePlace B.E)

theorem exists_dist_fineMark_le {t n : ℕ} (le : t ≤ n) {ε : ℝ} (pos : 0 < ε) :
    ∃ r > (0 : ℝ), ∀ᶠ X in atTop, ∀ u ∈ Set.Icc 0 r, ∀ᶠ S in T.deep,
      dist (fineMark T.reader ι T.w T.trace S t n X 1) (fineMark T.reader ι T.w T.trace S t n (exp u * X) 1) ≤ ε :=
  (T.eventually_dist_fineMark_le ι le pos).imp fun _ h => ⟨h.1, h.2.mono fun _ k u hu => .of_forall fun S => k u hu S 1⟩

theorem exists_fine_levels (t r : ℕ) : ∃ n : ℕ → ℕ, Tendsto n atTop atTop ∧ ∀ ε > (0 : ℝ), ∃ η > (0 : ℝ),
    ∀ᶠ k in atTop, ∃ θ > (0 : ℝ), ∀ {q : ℕ} {P}, q.Prime → q ∉ W.bad →
      (∀ φ, W.IsFrob q φ → φ ∈ T.coarse ∧ IsWeil r (√q ^ T.w) P ∧ applyPoly (T.ρ φ⁻¹) T.vec P = 0 ∧
        ‖(rootsAt (B.embedding ι) P).sum / (√q ^ T.w : ℝ) - r‖ ≤ η) →
      ∀ᶠ X in atTop, ∀ᶠ S in T.deep, 𝔼 v : S.Place q, (S.atDepth v (θ * X)).dis
        (fineMark T.reader ι T.w T.trace S t (n k) X 1)
        (S.relabel (markAct T.toAdicRep t (n k) (S.frob v)⁻¹) (fineMark T.reader ι T.w T.trace S t (n k) (q * X) 1)) ^ 2 ≤ ε := by
  obtain ⟨f, cont, zero, most⟩ := T.mostly_gap ι t r
  obtain ⟨C, C0, norm⟩ := T.exists_norm_fineMark_le ι t
  have top : Tendsto (fun g => 2 * sizes g 1) atTop atTop :=
    tendsto_atTop_mono' _ ((eventually_ge_atTop 2).mono fun g h => (le_sizes h).trans (Nat.le_mul_of_pos_left _ two_pos)) tendsto_id
  refine ⟨_, top, fun ε pos => ?_⟩
  have lim := Continuous.tendsto' (f := fun δ => 2 * (C + C) * |f δ| + (C + C) ^ 2 * (15 * δ)) (by fun_prop) 0 0 (by simp [zero])
  obtain ⟨δ, hδ, small, le⟩ := ((lim.eventually_le_const pos).and (eventually_le_nhds one_pos)).exists_gt
  obtain ⟨η, hη, most⟩ := most δ hδ le
  refine ⟨η, hη, ?_⟩
  filter_upwards [most, top.eventually_ge_atTop t] with g ⟨θ, hθ, most⟩ ht
  refine ⟨θ, hθ, fun {q P} hq good near => ?_⟩
  filter_upwards [most hq good fun φ h => (near φ h).2, eventually_gt_atTop 0] with X ⟨N, most⟩ X0
  filter_upwards [T.eventually_sees N] with S sees
  have qX : 0 < q * X := mul_pos (mod_cast hq.pos) X0
  simp only [fun v => T.relabel_fineMark ι S ht qX (near _ (S.isFrob hq good v)).1]
  refine (((most S (sees.kernel N le_rfl)).imp fun v h => ?_).expect_le (by positivity) (by positivity) fun v => ?_).trans small
  · exact (Traces.Points.Pairing.localDistance_sq_le_gap ..).trans (mul_le_mul (by grw [norm S _ ht X0, norm S _ ht qX])
      (h.trans (le_abs_self _)) (Traces.Points.Pairing.gap_nonneg ..) (by positivity))
  · exact pow_le_pow_left₀ (Traces.Points.Pairing.inducedDist_nonneg ..) ((Traces.Points.Pairing.pairingDist_le_dist ..).trans
      ((dist_triangle_right _ _ 0).trans (add_le_add (norm S _ ht X0) (norm S _ ht qX)))) 2

end FontaineMazurTheory.Fine.Member
