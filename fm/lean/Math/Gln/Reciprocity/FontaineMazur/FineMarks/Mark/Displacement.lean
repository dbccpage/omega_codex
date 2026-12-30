import Gln.Reciprocity.FontaineMazur.FineMarks.Descent.Defs
import Gln.Reciprocity.FontaineMazur.Boxes.Local.LocalDistance

noncomputable section

open CatZeroCone EuclideanCone FontaineMazurTheory.Traces

namespace FontaineMazurTheory.Fine.Box

variable {P : Points} {Θ S : Type} [AddCommGroup Θ] [Finite Θ] [Finite S] [Nonempty S] (Y Y' : Box P Θ)
  (β : P.Pairing) (d d' : S → Θ)

def translation (d : S → Θ) : Equiv.Perm (Θ × S) :=
  ⟨fun x => (x.1 - d x.2, x.2), fun x => (x.1 + d x.2, x.2), fun _ => by simp, fun _ => by simp⟩

theorem relabel_translation : P.relabel (translation d) (Y.pt (displace id d')) = Y.pt (displace id (d + d')) := by
  rw [Y.relabel_pt]
  exact congrArg Y.pt (funext fun _ => add_assoc ..)

theorem pt_displace_zero' : Y.pt (displace id (0 : S → Θ)) = P.sum (Y.pt id) 0 := by
  rw [← Y.pt_fst]
  exact congrArg Y.pt (funext fun _ => add_zero _)

theorem pt_displace_eq_translation : Y.pt (displace id d) = P.relabel (translation d) (P.sum (Y.pt id) 0) := by
  rw [← pt_displace_zero', relabel_translation, add_zero]

def moved : ℝ := β.gap (Y.pt (displace id d)) (Y.pt (displace id 0))

theorem gap_displace : β.gap (Y.pt (displace id d)) (Y.pt (displace id d')) = Y.moved β (d - d') := by
  rw [← β.gap_relabel (translation (-d')), relabel_translation, relabel_translation, neg_add_cancel, neg_add_eq_sub,
    moved]

theorem moved_add_le : Y.moved β (d + d') ≤ Y.moved β d + Y.moved β d' := by
  simpa [gap_displace] using
    β.gap_triangle (Y.pt (displace id (d + d'))) (Y.pt (displace id d')) (Y.pt (displace id 0))

theorem moved_sum_le {ι : Type} (s : Finset ι) (d : ι → S → Θ) : Y.moved β (∑ i ∈ s, d i) ≤ ∑ i ∈ s, Y.moved β (d i) :=
  Finset.le_sum_of_subadditive _ (by simp [moved]) (Y.moved_add_le β) s d

theorem moved_le_add : Y.moved β d ≤ Y'.moved β d + 2 * β.dis (Y.pt id) (Y'.pt id) := by
  have near (d : S → Θ) : β.gap (Y.pt (displace id d)) (Y'.pt (displace id d)) ≤ β.dis (Y.pt id) (Y'.pt id) :=
    (β.gap_le_localDistance _ _).trans (by simp [pt_displace_eq_translation])
  have := near 0
  rw [β.gap_comm] at this
  unfold moved
  linarith [near d, β.gap_triangle (Y.pt (displace id d)) (Y'.pt (displace id d)) (Y.pt (displace id 0)),
    β.gap_triangle (Y'.pt (displace id d)) (Y'.pt (displace id 0)) (Y.pt (displace id 0))]

theorem disagreement_sq_le_of_moved_le {c ε : ℝ} (norm : ‖Y.pt id‖ ≤ c) (h : Y.moved β (d - d') ≤ ε) :
    β.dis (Y.pt (displace id d)) (Y.pt (displace id d')) ^ 2 ≤ 4 * c * ε := by
  rw [← gap_displace] at h
  refine (β.localDistance_sq_le_gap _ _).trans (mul_le_mul ?_ h (β.gap_nonneg _ _) ?_)
  · simp only [pt_displace_eq_translation, Points.norm_relabel, Points.norm_sum_zero]; linarith
  · linarith [EuclideanCone.norm_nonneg (Y.pt id)]

end FontaineMazurTheory.Fine.Box
