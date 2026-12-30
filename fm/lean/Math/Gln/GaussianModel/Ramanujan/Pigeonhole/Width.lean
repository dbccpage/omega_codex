import Gln.GaussianModel.Ramanujan.Pigeonhole.Grading
import Gln.GaussianModel.Ramanujan.Pigeonhole.Dephasing

noncomputable section
namespace RamanujanBound
open GaussianFoundations Lin.Sub Finset
open scoped BigOperators

variable {L : Lin} [Ranked L] {ι κ : Type}

section
variable [Finite ι] [Finite κ] (y : GaussianFoundations.Flag (L.Sub ι)) (f g : ι → ℝ)

@[simp] theorem width_neg : wid y (-f) = wid y f := by simp [wid, add_comm]
@[simp] theorem width_zero_left : wid (L := L) 0 f = 0 := by simp [wid]

theorem width_move (e : ι ≃ κ) (f : κ → ℝ) : wid (move e y) f = wid y fun i => f (e i) := by
  rw [wid, ← move_observable e, ← move_observable e, pair_move, pair_move, ← Nat.card_congr e]; rfl

theorem width_rep_snd [Nonempty κ] : (wid (rep κ y) fun p => f p.2) = wid y f := by
  have := Nat.card_pos (α := κ)
  rw [wid, ← repeat_observable, show (-fun p : κ × ι => f p.2) = fun p => (-f) p.2 from rfl, ← repeat_observable, pair_rep, pair_rep, wid, Nat.card_prod]
  push_cast; field_simp

end

variable [Fintype ι] (y z : GaussianFoundations.Flag (L.Sub ι)) (f g : ι → ℝ)

theorem expect_level_sub_le_width (G G' : Grading L ι) : 𝔼 i, f i * (G'.level y i - G.level y i) ≤ wid y f := by
  rw [wid, expect_eq_sum_div_card, Nat.card_eq_fintype_card, card_univ]; gcongr
  have := G'.pair_obs_le_sum_level y (-f)
  simp only [Pi.neg_apply, neg_mul, sum_neg_distrib, mul_sub, sum_sub_distrib] at this ⊢
  linarith [G.pair_obs_le_sum_level y f]

theorem exists_width_eq : ∃ G G' : Grading L ι, wid y f = 𝔼 i, f i * (G'.level y i - G.level y i) := by
  obtain ⟨G, h⟩ := exists_grading L f
  obtain ⟨G', h'⟩ := exists_grading L (-f)
  exact ⟨G, G', by simp [wid, h, h', expect_eq_sum_div_card, mul_sub, ← sub_eq_add_neg]⟩

theorem exists_width_linear : ∃ w : ι → ℝ, wid y f = 𝔼 i, f i * w i ∧ ∀ g, 𝔼 i, g i * w i ≤ wid y g :=
  have ⟨G, G', h⟩ := exists_width_eq y f
  ⟨_, h, fun g => expect_level_sub_le_width y g G G'⟩

@[simp] theorem width_nonneg₂ : 0 ≤ wid y f := by
  obtain ⟨G, -⟩ := exists_grading L f
  simpa using expect_level_sub_le_width y f G G

theorem width_sum_le {α : Type*} (s : Finset α) (f : α → ι → ℝ) : (wid y fun i => ∑ a ∈ s, f a i) ≤ ∑ a ∈ s, wid y (f a) := by
  obtain ⟨w, e, l⟩ := exists_width_linear y fun i => ∑ a ∈ s, f a i
  simp only [e, sum_mul, expect_sum_comm]; gcongr; exact l _

theorem width_add_le : wid y (f + g) ≤ wid y f + wid y g := by
  obtain ⟨w, e, l⟩ := exists_width_linear y (f + g)
  simp only [e, Pi.add_apply, add_mul, expect_add_distrib]; gcongr <;> exact l _

theorem width_const_mul {c : ℝ} (h : 0 ≤ c) : (wid y fun i => c * f i) = c * wid y f := by
  obtain ⟨w, e, l⟩ := exists_width_linear y fun i => c * f i
  obtain ⟨w', e', l'⟩ := exists_width_linear y f
  refine le_antisymm ?_ (by simpa [e', mul_expect, mul_assoc] using l' fun i => c * f i)
  simp only [e, mul_assoc, ← mul_expect]; gcongr; exact l f

theorem abs_width_sub_le : |wid y f - wid z f| ≤ 2 * √(𝔼 i, f i ^ 2) * normalisedDist y z := by
  have n (f : ι → ℝ) : ‖obs (L := L) f‖ = √(∑ i, f i ^ 2) := by rw [← norm_observable_sq (L := L), Real.sqrt_sq (by simp)]
  have a := y.abs_pair_sub_le z (obs f)
  have b := y.abs_pair_sub_le z (obs (-f))
  simp only [n, Pi.neg_apply, neg_sq] at a b
  rw [wid, wid, ← sub_div, abs_div, normalisedDist, expect_eq_sum_div_card, Real.sqrt_div (by positivity), card_univ, Nat.card_eq_fintype_card,
    mul_assoc, div_mul_div_comm, Real.mul_self_sqrt (by positivity), ← mul_div_assoc, Nat.abs_cast]
  gcongr; grind

theorem width_le_mul_ndist : wid y f ≤ 2 * √(𝔼 i, f i ^ 2) * normalisedDist y 0 := by simpa using le_of_abs_le (abs_width_sub_le y 0 f)

variable {y} {β : Type*} {p : ι → β}

theorem Splits.rk_eq {X : L.Sub ι} (h : Splits p X) (B : Set β) : rk (X ⊓ axes (p ⁻¹' B)) + rk (X ⊓ axes (p ⁻¹' B)ᶜ) = rk X := by
  rw [← rk_sup_add_inf, inf_inf_inf_comm, ← axes_inter]
  simp only [Set.inter_compl_self, axes_empty, inf_bot_eq, rk_bot, add_zero]
  refine congrArg rk (le_antisymm (by simp) fun x m => Lin.Sub.mem_sup.2 ?_)
  exact ⟨_, ⟨h B x m, mem_axes.2 (by simp +contextual)⟩, _, ⟨h Bᶜ x m, mem_axes.2 (by simp +contextual)⟩, Set.indicator_self_add_compl ..⟩

theorem Grading.sum_level_of_splits (G : Grading L ι) (h : y.In (Splits p)) (B : Set β) [DecidablePred (p · ∈ B)] :
    ∑ i with p i ∈ B, G.level y i = y.meanOn (axes (p ⁻¹' B)) := by
  have e := ((y.integrates_meanOn (axes (p ⁻¹' B))).add (y.integrates_meanOn (axes (p ⁻¹' B)ᶜ))).unique y.integrates_mean fun t => by
    have a := (h t).rk_eq B
    have b := (isLat_splits (L := L) p).top.rk_eq B
    rw [top_inf_eq, top_inf_eq] at b; split <;> linarith
  have a := G.meanOn_le y {i | p i ∈ B}
  have b := G.meanOn_le y {i | p i ∉ B}
  simp only [coe_filter, mem_univ, true_and] at a b
  rw [← G.sum_level, ← sum_filter_add_sum_filter_not univ (p · ∈ B)] at e
  exact le_antisymm (le_of_add_le_add_right (e.ge.trans (add_le_add le_rfl b))) a

theorem width_eq_zero_of_splits (h : y.In (Splits p)) (f : β → ℝ) : (wid y fun i => f (p i)) = 0 := by
  classical
  obtain ⟨G, G', e⟩ := exists_width_eq y fun i => f (p i)
  rw [e, expect_eq_sum_div_card, ← sum_fiberwise_of_maps_to (g := p) (t := univ.image p) (by simp), sum_eq_zero fun b _ => ?_, zero_div]
  rw [sum_congr rfl fun i m => by rw [(mem_filter.1 m).2], ← mul_sum, sum_sub_distrib]
  have := (G'.sum_level_of_splits h {b}).trans (G.sum_level_of_splits h {b}).symm
  simp_all

end RamanujanBound
