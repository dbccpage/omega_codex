import Gln.Reciprocity.FontaineMazur.FineMarks.Descent.Main
import Gln.Reciprocity.FontaineMazur.FineMarks.Descent.ReadingBarycentres
import Gln.Reciprocity.FontaineMazur.Boxes.Basic
import Gln.Reciprocity.FontaineMazur.Traces.PrimesInIntervals

noncomputable section

open Set Filter Function CatZeroCone EuclideanCone FontaineMazurTheory.Traces FontaineMazurTheory.Boxes
open scoped NNReal

namespace FontaineMazurTheory.Fine

open Descent

variable {Γ : Type} [Group Γ] {B : Base} {W : FrobeniusSetting Γ} {L : AdicRep Γ B} (R : L.Reader)

def Box.IsBoxAtFrequencyAndSheet {S : W.Stage} {N : ℕ} (Y : Box S.toPoints (L.Reg N)) (t : ℕ) (X : ℝ) (γ : Γ) : Prop :=
  Y.IsReadingBarycentre (window 1 X) X (fun _ v => R.weight (γ⁻¹ * S.frob v))
    (fun _ v => B.read N (R.form (γ⁻¹ * S.frob v))) t

namespace Descent

variable (W) in
theorem exists_total_le : ∃ C > (0 : ℝ), ∀ (S : W.Stage) {X : ℝ}, 0 < X → ∀ γ,
    (S.integral (window 1 X) fun _ v => R.weight (γ⁻¹ * S.frob v)) ≤ C := by
  obtain ⟨C, h⟩ := R.exists_weight_le
  refine ⟨4 * C + 1, by positivity, fun S X pos γ => (S.integral_le (c := C) fun _ _ _ => mod_cast h _).trans ?_⟩
  have := Traces.Window.weight_le_four le_rfl pos
  nlinarith [C.cast_nonneg (α := ℝ)]

variable (B) in
theorem eventually_error_le_tiny {C : ℝ} (pos : 0 < C) (M : ℕ) :
    ∀ᶠ g : ℕ in atTop, ∀ T : ℕ, 0 < T → T ≤ g ^ M → C * B.error g ≤ tiny T := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt (M * 1000 * 4) one_lt_two).const_mul (C ^ 4 * (B.holder * B.radius))
  filter_upwards [h.eventually_le_const (u := 1) (by simp)] with g h T hT le
  have := B.error_nonneg g
  rw [tiny, ← one_div, le_div_iff₀ (by positivity), ← pow_le_one_iff_of_nonneg (by positivity) four_ne_zero]
  calc _ ≤ (C * B.error g * ((g : ℝ) ^ M) ^ 1000) ^ 4 := by gcongr; exact mod_cast le
    _ = _ := by rw [mul_pow, mul_pow, B.error_pow]; ring
    _ ≤ 1 := h

variable (W) in
theorem eventually_stage (M : ℕ) : ∀ᶠ g : ℕ in atTop, ∀ {S : W.Stage} {t T n N : ℕ} {X : ℝ} {γ : Γ}
    {Y Y' : Box S.toPoints (L.Reg N)} {β β' : S.Pairing} [β.IsLocal] {π : L.Reg N →+ L.Reg N} {Z : Set (L.Reg N)},
    t ≤ g → g ≤ T → T ≤ g ^ M → T + g ≤ n → n ≤ N → 0 < X → (∀ f, π f = B.gen • f) →
    Y.IsBoxAtFrequencyAndSheet R t X γ → Y'.IsBoxAtFrequencyAndSheet R T X γ → β.pair (L.high S.toPoints n N) (Y.pt id) ≤ tiny T →
    β.pair (L.high S.toPoints n N) (Y'.pt id) ≤ tiny T → Y.Short β' Z (tiny T) →
    Stage β β' Y Y' (B.levelChange₃ L.M n N).toAddMonoidHom π Z g T := by
  obtain ⟨C, pos, total⟩ := exists_total_le W R
  filter_upwards [eventually_error_le_tiny B pos M, B.tendsto_error.eventually_le_const one_pos, eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop C, tendsto_natCast_atTop_atTop.eventually_ge_atTop (C ^ 2 * B.unit)]
    with g error small hg large large'
  intro S t T n N X γ Y Y' β β' _ π Z tg gT TM Tn nN hX hπ y y' e e' short
  replace error := error T (by omega) TM
  have reads {Y : Box S.toPoints (L.Reg N)} {t k : ℕ} (y : Y.IsBoxAtFrequencyAndSheet R t X γ) (tk : t ≤ k) (gk : g ≤ k) (kT : k ≤ T) :
      Y.Reads (range (B.levelChange₃ L.M n N).toAddMonoidHom) k (tiny T) := by
    have anti : B.error (n - t) ≤ B.error g := B.error_anti (by omega)
    have gk' : (g : ℝ) ≤ k := mod_cast gk
    refine (Box.IsReadingBarycentre.reads (n := n) (N := N) (Λ := k) y (total S hX γ) (by omega) (by omega) (fun p v a ha => ?_)
      (fun p v a => ⟨B.exists_read_eq (R.surjective _), by rintro ⟨f, rfl⟩; simp⟩) (anti.trans small)
      (large.trans gk') ?_).mono le_rfl le_rfl (le_trans (by gcongr) error)
    · obtain ⟨f, rfl⟩ := B.exists_read_eq (R.surjective (γ⁻¹ * S.frob v)) ha
      exact ⟨_, ⟨f, rfl⟩, B.read_levelChange₃ nN f⟩
    refine le_of_sq_le_sq ?_ k.cast_nonneg
    rw [mul_pow, Real.sq_sqrt (mul_nonneg t.cast_nonneg B.unit_pos.le), NNReal.coe_natCast]
    linarith [mul_le_mul (large'.trans gk') (Nat.cast_le.2 tk) t.cast_nonneg k.cast_nonneg]
  have fibres (f f' : L.Reg N) : B.gen ^ n • f = B.gen ^ n • f' ↔ f - f' ∈ range (B.levelChange₃ L.M n N).toAddMonoidHom := by
    rw [← sub_eq_zero, ← smul_sub]; exact B.pow_smul_eq_zero_iff nN
  refine ⟨reads y tg le_rfl gT, tame_of_excess (B.levelChange₃_injective nN) (reads y (by omega) gT le_rfl) fibres e,
    tame_of_excess (B.levelChange₃_injective nN) (reads y' le_rfl gT le_rfl) fibres e', fun k hk => le_trans ?_ error, short⟩
  refine Box.IsReadingBarycentre.shears (k := k) y (total S hX γ) y' (fun p v => fills_read (R.surjective _) (by omega))
    (by omega) fun p v f => ?_
  rw [show ⇑π = (B.gen • ·) from funext hπ, smul_iterate_apply, B.read_pow_smul]

end Descent

end FontaineMazurTheory.Fine
