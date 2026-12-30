import Gln.Reciprocity.FontaineMazur.Local.Fibres.SharpCells.MarkingValues
import Gln.Reciprocity.FontaineMazur.Local.Lattice.NormalisedBarycentre

open Real

namespace FontaineMazurTheory.Local

theorem isMarkValue_datum {Λ : DepthSpace} (G : Ground Λ) [Registers G] {A α : Type} [Finite A] [Nonempty A] {L M : ℝ}
    (pos : 0 < L) (card : log (Nat.card A) ≤ L) {s : ℕ} {c : NNReal} (le : 2 * ((c + 1) * (3 * s + 1) * tailConstant) ^ 2 * L ≤ M)
    (kind : Bool) (Z : A → α) (u₀ : ℝ) :
    IsMarkValue u₀ M (Registers.Point.filt (c • Lattice.datum G.points s kind (G.points.noise Z))) := by
  have := one_le_tailConstant
  have root := sqrt_pos.2 pos
  rw [← sq_sqrt pos.le] at card le
  have noise := hasTails_infoSubWhole_for_noise G root card Z
  have tails : HasTails ((3 * s + 1) * (tailConstant * √L)) (Lattice.datum G.points s kind (G.points.noise Z)) := by
    cases kind
    · exact (((noise.coneAdd (hasTails_whole G root card)).smul s).coneAdd (hasTails_neg G root card)).mono (by push_cast; linarith)
    · exact (noise.smul s).mono (by push_cast; linarith [show 0 ≤ (s + 1) * (tailConstant * √L) by positivity])
  exact ((tails.smul c).mono (mul_le_mul_of_nonneg_right (lt_add_one _).le (by positivity))).isMarkValue (by positivity) (by linarith) u₀

end FontaineMazurTheory.Local
