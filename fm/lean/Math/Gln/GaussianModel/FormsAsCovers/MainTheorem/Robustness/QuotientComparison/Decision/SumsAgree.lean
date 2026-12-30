import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Decision.TwistedSummands
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Summands.Repetition
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Cells.TupleTest

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace FormsAsCovers.Summit.Prime.Inner.Folding

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Finset Maass Matrix Summit.Prime.Strong Summit.Weak.Cone Pairs
open Ground.Cell (limit)
open Robustness.Compare (Wish Facts)

variable {B : Ground} {P J : Type} [Limit.Divisors P] {d N W : ℕ} [NeZero d] [NeZero N] {𝕏 : Model P d} {H : (convex P).Convex} {A : B.Tame tripleUltrafilter} {h : B.SplitsAt tripleUltrafilter}
  {f : 𝕏.self.C →ₒ B.E} [Algebra ℚ (Op A.L)] [∀ (c : B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)]

def Forces {ν : Type} (b : ν → Bundle N W H A h f) (t : ν → ∀ c : B.Cell tripleUltrafilter, c.Sub → c.Sub → ℝ) (Ours : ν → ∀ c, CellChoice f c → Prop) (w : Wish 𝕏 H J) (Q : Inner 𝕏.self H A) (o n k : ℕ)
    {u : ν → Deg H} (cv : ∀ l, Robustness.Covers.Cvx (u l))
    (terms : Finset ν) (r μ δ α : ℝ) : Prop := ∀ {I κ : Type} [Countable I] [Fintype κ] [DecidableEq κ] {𝒰 : Ultrafilter I} {c : B.Cell 𝒰} (s : Summands N W H A h f κ c) (e : κ ⊕ κ → ν),
  (∀ l, e l ∈ terms ∧ s.term l = b (e l) ∧ Ours (e l) _ (s.outlet l)) → Fintype.card κ ≤ k → c.Within r →
  ∑ l, exc (limit (s.Y l)) (limit (s.X l)) < μ → ∑ l, (s.term l).S.tuple.cellKoszulLength (s.cell l) (s.X l) (s.Y l) < δ → 
  (∀ᶠ m in hyperfilter ℕ, ((s.summandsFromRow o).beyond (cv <| e ·)).HaveFacts w Q m ((s.summandsFromRow o).Purges (cv <| e ·) m n δ) μ δ) →
    ∑ l, t (e (.inr l)) (s.cell (.inr l)) (s.X (.inr l)) (s.Y (.inr l)) ≤ ∑ l, t (e (.inl l)) (s.cell (.inl l)) (s.X (.inl l)) (s.Y (.inl l)) + α

set_option maxHeartbeats 1600000 in
variable (d) in
theorem exists_decide (n : ℕ) : ∀ᶠ o : ℕ in atTop, ∃ L : ℕ, 1 ≤ o ∧ o + (n + 1) ≤ L ∧
    ∀ (N : ℕ) [NeZero N], ∀ m > (0 : ℝ), ∀ δ > (0 : ℝ), ∀ᶠ η in 𝓝[>] 0, ∀ {B : Ground} {P J ν ι : Type} [Limit.Divisors P] {W K : ℕ}
    {𝕏 : Model P d} {H} {A : B.Tame tripleUltrafilter} {h} {f : 𝕏.self.C →ₒ B.E} [Algebra ℚ (Op A.L)] [∀ (c : B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)] (b : ν → Bundle N W H A h f) {V : ν → Tuple A}
    {w : Wish 𝕏 H J} [Finite w.Letter] {t Ours Q S k terms r α} {a : ν → w.Letter → _} {e : ι → w.Letter} {u : ν → Deg H} (cv : ∀ l, Robustness.Covers.Cvx (u l)),
    Function.Surjective e → L ≤ K ∧ L ≤ W ∧ N ≤ W ∧ 0 ≤ α → (∀ x, f x ∈ B.consts) → w.IsSupportedOnSites S →
    (∀ l ∈ terms, ((b l).S.tuple.ops ⊆ (V l).ops ∧ (b l).S.tuple.d = (V l).d) ∧ (b l).Q.site = Q.site ∧ w.poles ⊆ (b l).p.degrees ∧ ((b l).S.termFromRow o).AreLetters w n (u l) (a l) ∧
      Robustness.Covers.Cvx (n • (b l).Θ.𝔹.h - u l) ∧
      (∀ a, a ∈ w.rows ∨ a ∈ w.steps → Robustness.Covers.Cvx (n • (b l).Θ.𝔹.h - (a + u l)) ∧ Weak.ample H (u l - d • a)) ∧
      ∀ c, ∃ O : CellChoice f c, O.IsUsual ∧ Nonempty (((b l).S.weak O).FiniteModuleReading K) ∧ Ours l c O) →
    Forces b t Ours w Q o n (k * ⌊m * r⌋₊) cv terms r (3 * m) δ (α * (m / 2)) → Decide A V t (a · <| e ·) η α k terms r := by
  refine (Term.exists_isTorsionReduced d (n + 1)).mono fun o all => ?_
  obtain ⟨L, C, one, range, later⟩ := all
  refine ⟨L, one, range, fun N _ m₀ m0 δ δ0 => ?_⟩
  have tiny (c : ℝ) := (((continuous_mul_const c).tendsto' 0 0 (zero_mul c)).mono_left (nhdsWithin_le_nhds (s := .Ioi 0))).eventually_lt_const δ0
  filter_upwards [tiny (2 * m₀), tiny (C * N * 3 * m₀), Ioc_mem_nhdsGT (half_pos m0)] with η small least i
  obtain ⟨η0, half⟩ := i
  rintro B P J ν ι _ W K 𝕏 H A h f _ _ b V w _ t Ours Q S k terms r α a e u cv onto ⟨long, wide, far, α0⟩ consts sane each forces
  suffices main : DecideAt A V t (a · <| e ·) η α (k * ⌊m₀ * r⌋₊) terms r m₀ by intro I κ _ _; exact DecideAt.decide @main half
  rintro I κ _ _ j 𝒰 c π on X Y Z Z' R T U m few mem ⟨within, -, low, high⟩ good - - - pos size reg cU sub rel
  classical
  obtain _ | ⟨⟨l₀⟩⟩ := isEmpty_or_nonempty κ; · simpa using mul_nonneg α0 pos.le
  choose tuple site poles letters short below O usual read ours using fun l => each _ (mem l)
  choose cover plain eq using fun l => (usual (.inl l₀) (c.along (π (.inl l₀)) (on _))).eq consts (usual l (c.along (π l) (on l)))
  have less l {c X} (x : (V (j l)).IsTrue c X) : (b (j l)).S.tuple.IsTrue c X := x.imp fun _ => .imp_right (.imp_right (.imp_right fun k a i => k a ((tuple l).1 i)))
  let s : Summands N W H A h f κ c := ⟨(b <| j ·), on, O (.inl l₀) (c.along (π (.inl l₀)) (on _)), cover, plain, X, Y, fun l => less l (good l).1, fun l => less l (good l).2.1, (good · |>.2.2)⟩
  replace reg : ∑ l, (s.term l).S.tuple.cellKoszulLength (s.cell l) (X l) (Y l) ≤ η * (2 * m₀) :=
    (sum_congr rfl fun l _ => by simp only [s, Tuple.cellKoszulLength, (tuple l).2]).trans_le (reg.trans (by linarith only [mul_le_mul_of_nonneg_left high η0.le]))
  replace size : ∑ l, exc (limit (Y l)) (limit (X l)) < 3 * m₀ :=
    (sum_congr rfl fun l _ => by rw [excess_eq_rank_sub_rank_inf₂, inf_eq_right.2 (show limit (X l) ≤ limit (Y l) from ultralimit_mono₄ (.of_forall (good l).2.2))]).trans_lt (size.trans_lt (by linarith only [high, m0]))
  obtain ⟨ε, ε0, room⟩ := exists_pos_mul_lt (mul_pos η0 m0) (Fintype.card (κ ⊕ κ))
  refine (forces s j (fun l => ⟨mem l, rfl, (congrArg _ (eq l)).mp (ours l _)⟩) few within size (reg.trans_lt small)
    ((s.summandsFromRow o).eventually_facts (cv <| j ·) (a := (a <| j ·)) (η := η * m) (ε := fun l => C * .ofReal (N * ((s.term l).S.tuple.cellKoszulLength (s.cell l) (X l) (Y l) + ε))) sane Q site ⟨cU, sub⟩
      (fun l => ⟨(b (j l)).S.hasRow_of_add_le (by omega), short l⟩) poles (fun u i l => below l u i) letters size
      (fun l => later (s.term l).S (s.outlet l) ((congrArg (fun O => Nonempty (((b (j l)).S.weak O).FiniteModuleReading K)) (eq l)).mp (read l _)).some ⟨long, wide, far⟩ (s.low l) (s.high l) (s.le l)
        (lt_add_of_pos_right _ ε0)) ?_ { rel with commutes := onto.forall.2 rel.commutes } ((mul_le_mul_of_nonneg_left (by linarith only [high, m0]) η0.le).trans_lt small)
      ⟨δ0.le, by positivity⟩)).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left low α0))
  rw [← mul_sum, ← ENNReal.ofReal_sum_of_nonneg fun l _ => mul_nonneg N.cast_nonneg (add_nonneg (ge_of_tendsto' (Tuple.tendsto_homology h (s.low l) (s.high l) (s.le l)) fun _ => exc_nonneg ..) ε0.le),
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul C.cast_nonneg, ← mul_sum, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
  exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add reg room.le) N.cast_nonneg) C.cast_nonneg).trans (by linarith only [least]))

end FormsAsCovers.Summit.Prime.Inner.Folding
