import Gln.Reciprocity.FontaineMazur.FineMarks.ApproximateSubgroup.FloorMultiplication
import Gln.Reciprocity.FontaineMazur.FineMarks.ApproximateSubgroup.SubgroupNoise
import Gln.Reciprocity.FontaineMazur.Boxes.Reading.Basic
import Gln.Reciprocity.FontaineMazur.Boxes.Digits.Levels

noncomputable section

open Function Real CatZeroCone FontaineMazurTheory.Boxes FontaineMazurTheory.Traces

namespace FontaineMazurTheory.Fine.Scale

variable {I : Type*} {S : Scale I} {P : I → Points} [∀ i, (P i).Descends] {B : Base} {A : I → Type}
  [∀ i, AddCommGroup (A i)] [∀ i, Finite (A i)] {t n : I → ℕ}

variable (B) in
theorem Bounded.moderate_level (h : S.Bounded fun i => n i) (M : Type) [AddCommGroup M] [Module B.Adic M]
    [Module.Free B.Adic M] [Module.Finite B.Adic M] : S.Moderate fun i => B.Level M (n i) :=
  ⟨inferInstance, (h.const_mul (Module.finrank B.Adic M * B.unit) (mul_nonneg (Nat.cast_nonneg _)
    (log_natCast_nonneg _))).mono fun i => by rw [B.log_card_level]; linarith⟩

theorem represents_reading_almostKer {ξ : ∀ i, A i → B.Torus} {κ : ∀ i, A i → B.Digits (t i)} (fills : ∀ i, Fills (t i) (ξ i))
    (h : S.IsAlmostHom κ) (close : S.Close (fun i x => B.leading (t i) (ξ i x)) κ) :
    S.Represents (fun i => (P i).reading (t i) (ξ i) ∔ (P i).neg _) fun i => almostKer (κ i) := by
  have k := h.congr close.symm
  refine ((k.represents_ker fun i => (fills i).isUniform_round.congr fun _ _ => B.round_eq_round_iff).congr
    (maps_ker_ker k h (fun _ x => x) close.symm) (maps_ker_ker h k (fun _ x => x) close)).near
    ((S.small_const B.carry).mono fun i => ?_)
  simpa only [Points.noise, Points.dist_coneAdd_neg, dist_comm,
    (P i).info_congr fun x y => B.round_eq_round_iff (t := t i) (x := ξ i x) (y := ξ i y)] using
    (P i).dist_reading_info_sq_le (fills i)

end FontaineMazurTheory.Fine.Scale
