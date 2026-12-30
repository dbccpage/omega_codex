import Gln.Reciprocity.FontaineMazur.FineMarks.Limit.ReadingAtStages
import Gln.Reciprocity.FontaineMazur.FineMarks.Reading.Main

open Filter NumberField FontaineMazurTheory.Boxes

namespace FontaineMazurTheory.Fine

theorem IsCrudeSubgroupUpTo.of_le {P : Traces.Points} {A C : Type} [AddCommGroup A] [Finite A] [AddCommGroup C] [Finite C]
    {e e' d : ℝ} {ι : A →+ C} {x : P.Point C} (h : IsCrudeSubgroupUpTo e d ι x) (le : e ≤ e') : IsCrudeSubgroupUpTo e' d ι x :=
  ⟨h.zero.trans le, h.self.trans le, h.neg.trans le, (sub_le_sub_left le d).trans h.large⟩

theorem Member.frequently_readsAtStages {Γ : Type} [Group Γ] {B : Base} {W : FrobeniusSetting Γ} (T : Member B W)
    (ι : InfinitePlace B.E) {δ : ℝ} (pos : 0 < δ) : ∃ᶠ t : ℕ in atTop, ∀ᶠ n in atTop, T.ReadsAtStages ι (δ * t) t n := by
  obtain ⟨a, C, lt, h⟩ := T.exists_readsAt ι
  have small := ((tendsto_rpow_neg_atTop (sub_pos.2 lt)).const_mul C).eventually_le_const (u := δ) (by simpa)
  refine Eventually.frequently ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually small, eventually_ge_atTop 1] with t small one
  rw [neg_sub, Real.rpow_sub_one (by positivity), ← mul_div_assoc, div_le_iff₀ (by positivity)] at small
  filter_upwards [eventually_ge_atTop t] with n le
  have key {q : ℕ} (hq : q.Prime) (good : q ∉ W.bad) (i : ℕ) {θ : ℝ} (hθ : 0 < θ) {Q : ℝ → W.Stage → Prop}
      (imp : ∀ X S, T.ReadsAt ι S (C * (t : ℝ) ^ a) (T.markGraph ι S t n) q i θ X → Q X S) :
      ∀ᶠ X in atTop, ∀ᶠ S in T.deep, Q X S :=
    (h one le hq good i hθ).mono fun X h => (T.eventually_sees _).mono fun S sees => imp X S (h S sees)
  obtain ⟨q, hq, good⟩ := Nat.infinite_setOf_prime.exists_notMem_finset W.bad
  exact ⟨key hq good 0 one_pos fun _ _ r => r.vector.of_le small, key hq good 0 one_pos fun _ _ r => r.form.of_le small,
    fun hq good θ hθ _ => key hq good 0 hθ fun _ _ r => r.vectorPole.trans small,
    fun hq good θ hθ _ => key hq good 0 hθ fun _ _ r => r.formPole.trans small,
    fun hq good i => key hq good i one_pos fun _ _ r => r.agrees.trans small⟩

end FontaineMazurTheory.Fine
