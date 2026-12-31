import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.MultiplicityDistribution
import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.Basic
import Gln.GaussianModel.RankTwo.Foundations.Weights.Basic

namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Hulls

variable {K : Lin} [Tensor K] {P ι : Type} [Finite ι] {w : Weight P} {N J X : K.Sub ι} {M M' : K.Sub Unit} {A : P → K.Sub ι} {B : P → K.Sub Unit}
  {Λ y ε : ℝ} {S : Set Site}

theorem excess_inf_sup_pow (n : On S N) (a : On S X) (m : On Sᶜ M) (b : On Sᶜ M') : exc (N ⊓ M.pow ι) (X ⊔ M'.pow ι) = exc N X * exc M M' := by
  have l : M'.pow ι ≤ (M ⊔ M').pow ι := fun x h => mem_pow.2 fun i => le_sup_right (a := M) (mem_pow.1 h i)
  rw [show exc M M' = _ from rfl]
  refine .trans ?_ (exc_pow_sup_inf_pow (Q := M ⊔ M') (by sites) (by sites) (by sites) (by sites) le_sup_right)
  rw [← sup_inf_assoc_of_le X l, inf_comm (_ ⊔ X), excess_inf_right_of_le₂ (sup_le l inf_le_right), inf_pow_sup (by sites) (by sites), sup_comm _ X, exc, exc]
  congr 2; order

theorem excess_inf_pow_left (n : On S N) (a : On S X) (m : On Sᶜ M) : exc (N ⊓ M.pow ι) X = exc N X * rk M := by
  rw [← excess_inf_pow₃ ⟨S, n, m⟩ ⟨S, a, m⟩, inf_comm X, excess_inf_right_of_le₂ inf_le_right]

theorem Weight.share_inf_sup_pow (w : Weight P) (n : On S N) (a : ∀ z, On S (A z)) (m : On Sᶜ M) (b : ∀ z, On Sᶜ (B z)) :
    w.share (fun z => A z ⊔ (B z).pow ι) (N ⊓ M.pow ι) = w fun z => exc N (A z) * exc M (B z) := w.congr fun z => excess_inf_sup_pow n (a z) m (b z)

theorem Weight.share_inf_pow (w : Weight P) (n : On S N) (a : ∀ z, On S (A z)) (m : On Sᶜ M) : w.share A (N ⊓ M.pow ι) = w.share A N * rk M := by
  simp [Weight.share, excess_inf_pow_left n (a _) m]

variable [Complete K] [IsRich K]

theorem exists_spectator_pow (c : S.Countable) (m : On Sᶜ M) (X : K.Sub ι) :
    ∃ X' : K.Sub ι, (∀ R ⊆ S, On Rᶜ X → On Rᶜ X') ∧ ∀ Z, On S Z → rk (X' ⊓ Z) * rk M = rk (X ⊓ M.pow ι ⊓ Z) := by
  obtain rfl | z := eq_bot_or_bot_lt M
  · exact ⟨X, by simp [rk_bot, show (⊥ : K.Sub Unit).pow ι = ⊥ from rk_eq_zero.1 (by rw [rk_pow, rk_bot, mul_zero])]⟩
  obtain ⟨T, s, t, o⟩ := On.exists_countable m
  obtain ⟨U, u, p⟩ := exists_on X
  obtain ⟨e, d⟩ := exists_cancel z t (Class.bot _) o (c.union u)
  refine ⟨e.down X, fun _ _ _ => by sites, fun Z q => ?_⟩
  have r := e.pos
  have b : (⊥ : K.Sub Unit).pow ι = ⊥ := rk_eq_zero.1 (by rw [rk_pow, rk_bot, mul_zero])
  rw [← e.down_inf_off (by sites) (b.trans_le bot_le), e.rk_down (by sites)]
  simp only [b, excess_bot₂, rk_bot, sub_zero] at r ⊢
  rw [div_mul_cancel₀ _ r.ne', inf_right_comm]

namespace Weight
variable (w) [HasLim A]

theorem hull_inf_pow (n : On S N) (a : ∀ z, On S (A z)) (m : On Sᶜ M) (l : 0 ≤ Λ := by positivity) : w.hull Λ (N ⊓ M.pow ι) A = w.hull Λ N A * rk M := by
  apply le_antisymm
  · have o := w.on_minimiser Λ n a
    refine (w.hull_le _ _ _ (w.minimiser Λ N A ⊓ M.pow ι)).trans_eq ?_
    rw [excess_inf_pow₃ ⟨S, n, m⟩ ⟨S, o, m⟩, w.share_inf_pow o a m, ← (w.isMinimiser Λ N A).eq]; ring
  refine w.le_hull_of_le fun J i => ?_
  obtain ⟨T, s, c, n', a'⟩ := exists_countable_sites n a
  obtain ⟨J', -, e⟩ := exists_spectator_pow c (On.mono m (Set.compl_subset_compl.2 s)) J
  simp only [inf_eq_left.2 (i.trans inf_le_right)] at e
  have r := e ⊤ (Class.top _)
  simp only [inf_top_eq] at r
  have q : w.share A J' * rk M = w.share A J := by simp only [share, ← mul_const, excess_eq_rank_sub_rank_inf₂, sub_mul, r, e _ (a' _)]
  refine (mul_le_mul_of_nonneg_right (w.hull_le _ _ _ J') (rk_nonneg _)).trans_eq ?_
  rw [add_mul, mul_assoc, q, excess_of_ge₂ i, rk_inf_pow ⟨S, n, m⟩, excess_eq_rank_sub_rank_inf₂, sub_mul, inf_comm N, e N n', inf_eq_left.2 (i.trans inf_le_left)]

variable {w} in
theorem IsMinimiser.inf_pow (i : w.IsMinimiser Λ N A J) (n : On S N) (a : ∀ z, On S (A z)) (o : On S J) (m : On Sᶜ M) (l : 0 ≤ Λ := by positivity) :
    w.IsMinimiser Λ (N ⊓ M.pow ι) A (J ⊓ M.pow ι) := ⟨inf_le_inf_right _ i.le, by
  rw [w.hull_inf_pow n a m, w.share_inf_pow o a m, excess_inf_pow₃ ⟨S, n, m⟩ ⟨S, o, m⟩, ← i.eq]; ring⟩

theorem minimiser_inf_pow_le (n : On S N) (a : ∀ z, On S (A z)) (m : On Sᶜ M) {A' : P → K.Sub ι} (h : ∀ z, A z ≤ A' z) (l : 0 ≤ Λ := by positivity) :
    w.minimiser Λ N A ⊓ M.pow ι ≤ w.minimiser Λ (N ⊓ M.pow ι) A' :=
  ((w.isMinimiser Λ N A).inf_pow n a (w.on_minimiser Λ n a) m).le_minimiser.trans (w.minimiser_mono le_rfl le_rfl h)

theorem mul_hull_le_inf_sup_pow (y : ℝ) (n : On S N) (a : ∀ z, On S (A z)) (m : On Sᶜ M) (b : ∀ z, On Sᶜ (B z)) (l : 0 ≤ Λ := by positivity) :
    y * w.hull Λ N A ≤ w.hull Λ (N ⊓ M.pow ι) (fun z => A z ⊔ (B z).pow ι) + Λ * w fun z => (y - exc M (B z))⁺ * exc N (A z) := by
  rw [← one_mul (w.hull Λ (_ ⊓ _) _)]
  refine w.mul_hull_le_of_tail fun t ⟨p, _⟩ => ?_
  grw [one_mul, w.tail_eq _ _ p, w.tail_eq _ _ p, ← w.minimiser_inf_pow_le n a m (fun _ => le_sup_left) p, w.share_inf_sup_pow (w.on_minimiser t n a) a m b, ← map_add]
  rw [share, ← const_mul]
  refine w.mono fun z => ?_
  linarith [mul_le_mul (le_posPart (y - exc M (B z))) (excess_mono₃ (w.minimiser_le t N A) (le_refl (A z))) (exc_nonneg ..) (posPart_nonneg _)]

theorem hull_inf_sup_pow_const (n : On S N) (a : ∀ z, On S (A z)) (m : On Sᶜ M) (b : On Sᶜ M') (l : 0 ≤ Λ := by positivity) :
    w.hull Λ (N ⊓ M.pow ι) (fun z => A z ⊔ M'.pow ι) = w.hull Λ N A * exc M M' := by
  refine le_antisymm ?_ (by simpa [mul_comm] using w.mul_hull_le_inf_sup_pow (exc M M') n a m (fun _ => b) l)
  have o := w.on_minimiser Λ n a
  have i := inf_le_inf_right (M.pow ι) (w.minimiser_le Λ N A)
  grw [← w.hull_inf_kernel _ _ l, w.hull_le_quot_add _ (w.minimiser Λ N A ⊓ M.pow ι) _, w.share_inf_kernel i, w.share_inf_sup_pow o a m fun _ => b,
    w.hull_le _ _ _ (N ⊓ M.pow ι ⊓ M'.pow ι ⊔ w.minimiser Λ N A ⊓ M.pow ι), w.share_eq_zero fun z => sup_le_sup_right (inf_le_inf_left _ le_sup_right) _,
    exc_sup_eq_sub_of_le i, excess_self_inf₃, excess_inf_right_of_le₂ i, ← (w.isMinimiser Λ N A).eq, excess_of_ge₂ (w.minimiser_le Λ N A), ← bot_sup_eq (M'.pow ι),
    excess_inf_sup_pow n (Class.bot _) m b, excess_inf_sup_pow o (Class.bot _) m b]
  simp only [excess_bot₂, mul_const, share]; linarith

variable {N J : K.Sub Unit} {A : P → K.Sub Unit} [HasLim A]

theorem hull_inf_const (n : On S N) (a : ∀ z, On S (A z)) (m : On Sᶜ M) (l : 0 ≤ Λ := by positivity) : w.hull Λ (N ⊓ M) A = w.hull Λ N A * rk M := by
  simpa only [pow_unit] using w.hull_inf_pow n a m l

variable {w} in
theorem IsMinimiser.inf_const (i : w.IsMinimiser Λ N A J) (n : On S N) (a : ∀ z, On S (A z)) (o : On S J) (m : On Sᶜ M) (l : 0 ≤ Λ := by positivity) :
    w.IsMinimiser Λ (N ⊓ M) A (J ⊓ M) := by simpa only [pow_unit] using i.inf_pow n a o m l

end Weight

namespace Samp
variable (Y Z : Samp K P) (w : Weight P)

theorem mul_hull_le (y : ℝ) (l : 0 ≤ Λ := by positivity) : y * Z.hull w Λ ≤ (Y * Z).hull w Λ + Λ * w fun z => (y - Y.rank z)⁺ * Z.rank z := by
  obtain ⟨N, A, M, B, _, _, S, -, n, a, m, b, rfl, rfl⟩ := exists_pair Z Y
  simpa only [mul_comm (sampledSystem₂ M B), sampledSystem_mul n a m b, hull_sampled _ _ w l, rank_sampledSystem, pow_unit] using w.mul_hull_le_inf_sup_pow y n a m b l

theorem deficit_mul_le (y : ℝ) (l : 0 ≤ Λ := by positivity) : (Y * Z).deficit w Λ ≤ y * Z.deficit w Λ + Λ * w fun z => (Y.rank z - y)⁺ * Z.rank z := by
  have e : w (Y * Z).rank + w (fun z => (y - Y.rank z)⁺ * Z.rank z) = y * w Z.rank + w fun z => (Y.rank z - y)⁺ * Z.rank z := by
    rw [← w.const_mul, ← w.map_add, ← w.map_add]
    refine w.congr fun z => ?_
    rw [rank_mul, ← neg_sub, posPart_neg]; linear_combination -Z.rank z * posPart_sub_negPart (Y.rank z - y)
  unfold deficit; linear_combination mul_hull_le Y Z w y l + Λ * e

theorem hull_const_mul (M M' : K.Sub Unit) (l : 0 ≤ Λ := by positivity) : (sampledSystem₂ M (fun _ => M') * Z).hull w Λ = exc M M' * Z.hull w Λ := by
  obtain ⟨S, s, m, b⟩ := Sys.exists_sites M M'
  obtain ⟨N, A, T, t, d, n, a, -, rfl⟩ := Z.exists_off s
  have := HasLim.of_on t a
  simpa only [mul_comm (sampledSystem₂ M _), mul_comm (exc M _), sampled_mul_of_disjoint d.symm n a m fun _ => b, hull_sampled _ _ w l, pow_unit] using
    w.hull_inf_sup_pow_const n a (On.compl m d.symm) (On.compl b d.symm) l

end Samp
end RankTwoForms
