import Gln.GaussianModel.MaassForms.Variety.SlowSequences
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.LinearCombination

namespace SteinbergRankThree.Hodge.Growth
open GaussianFoundations Maass Filter Topology Finset

variable {α : Type*} {δ : ℝ}

structure IsMean [Lattice α] [OrderBot α] (μ : α → ℝ) : Prop where
  bot : μ ⊥ = 0
  le_one (a) : μ a ≤ 1
  mono : Monotone μ
  add (a b) : μ (a ⊔ b) + μ (a ⊓ b) = μ a + μ b

theorem IsMean.exists_blocks [Lattice α] [BoundedOrder α] {μ : α → ℝ} (h : IsMean μ) {B : ℕ → α} (d : 0 < δ) (large : ∀ a, δ ≤ μ (B a)) :
    ∃ M : ℕ → ℕ, ∀ K, 0 < μ ((range K).inf fun k => (Icc k (M k)).sup B) := by
  have (k : ℕ) : ∃ M, ∀ N, μ ((Icc k N).sup B) ≤ μ ((Icc k M).sup B) + δ / 2 ^ (k + 1) := by
    obtain ⟨M, l⟩ := exists_lt_of_lt_ciSup (sub_lt_self (⨆ N, μ ((Icc k N).sup B)) (show 0 < δ / 2 ^ (k + 1) by positivity))
    exact ⟨M, fun N => by linarith [le_ciSup ⟨1, Set.forall_mem_range.2 fun N => h.le_one ((Icc k N).sup B)⟩ N]⟩
  choose M m using this
  have (K : ℕ) : ∀ᶠ b in atTop, δ / 2 ^ K ≤ μ ((range K).inf (fun k => (Icc k (M k)).sup B) ⊓ B b) := by
    induction K with
    | zero => simp [large]
    | succ K ih =>
      filter_upwards [ih, eventually_ge_atTop K, eventually_ge_atTop (M K)] with b ih k l
      rw [range_add_one, inf_insert, inf_assoc]
      generalize (range K).inf (fun k => (Icc k (M k)).sup B) = A at ih ⊢
      have le : (Icc K (M K)).sup B ⊔ A ⊓ B b ≤ (Icc K b).sup B := sup_le (sup_mono (by gcongr)) (inf_le_right.trans (le_sup (by simpa)))
      linear_combination ih + h.mono le + m K b - h.add ((Icc K (M K)).sup B) (A ⊓ B b)
  exact ⟨M, fun K => let ⟨_, l⟩ := (this K).exists; lt_of_lt_of_le (by positivity) (l.trans (h.mono inf_le_left))⟩

theorem exists_selection [Nonempty α] {𝒰 : Ultrafilter ℕ} [Unbounded (𝒰 : Filter ℕ)] {B : ℕ → ℕ → Set α} (d : 0 < δ)
    (h : ∀ K, ∀ᶠ n in 𝒰, ∃ ν : Set α → ℝ, IsMean ν ∧ ∀ a ∈ range K, δ ≤ ν (B a n)) : ∃ X : ℕ → α, ∃ᶠ a in atTop, ∀ᶠ n in 𝒰, X n ∈ B a n := by
  obtain ⟨k, h, top⟩ := ((slow_of_eventually (.of_forall h)).and slow_tendsto).exists
  obtain ⟨ν, h⟩ := h.choice
  have (S : ℕ → Set α) : ∃ m ∈ Set.Icc (0 : ℝ) 1, Tendsto (fun n => ν n (S n)) 𝒰 (𝓝 m) :=
    isCompact_Icc.ultrafilter_le_nhds' (𝒰.map _) (h.mono fun n h => ⟨h.1.bot.ge.trans (h.1.mono bot_le), h.1.le_one _⟩)
  choose μ mem t using this
  have mean : IsMean μ := ⟨tendsto_nhds_unique_of_eventuallyEq (t _) tendsto_const_nhds (h.mono fun _ h => h.1.bot), fun S => (mem S).2,
    fun _ _ l => le_of_tendsto_of_tendsto (t _) (t _) (h.mono fun n h => h.1.mono (l n)),
    fun _ _ => tendsto_nhds_unique_of_eventuallyEq ((t _).add (t _)) ((t _).add (t _)) (h.mono fun _ h => h.1.add ..)⟩
  obtain ⟨M, m⟩ := mean.exists_blocks (B := B) d fun a => ge_of_tendsto (t _) <|
    (h.and (top.eventually_gt_atTop a)).mono fun _ h => h.1.2 a (mem_range.2 h.2)
  have (K : ℕ) : ∀ᶠ n in 𝒰, ∃ x, ∀ k < K, ∃ a ∈ Icc k (M k), x ∈ B a n := by
    filter_upwards [(t _).eventually_const_lt (m K), h] with n l h
    simpa [Set.Nonempty, and_assoc] using Set.nonempty_iff_ne_empty.2 fun e => l.ne' ((congrArg _ e).trans h.1.bot)
  obtain ⟨k, h, top⟩ := ((slow_of_eventually (.of_forall this)).and slow_tendsto).exists
  obtain ⟨X, h⟩ := h.choice
  refine ⟨X, frequently_atTop.2 fun k => ?_⟩
  obtain ⟨a, i, h⟩ := (Ultrafilter.eventually_exists_mem_iff (finite_toSet _)).1 ((h.and (top.eventually_gt_atTop k)).mono fun _ h => h.1 k h.2)
  exact ⟨a, (mem_Icc.1 i).1, h⟩

open Classical in
theorem isMean_sum {ι : Type} [Fintype ι] {p : ι → ℝ} (z : ∀ i, 0 ≤ p i) (one : ∑ i, p i = 1) (X : ι → α) :
    IsMean fun S : Set α => ∑ i, if X i ∈ S then p i else 0 where
  bot := by simp
  le_one _ := one ▸ sum_le_sum fun i _ => by grind
  mono _ _ l := sum_le_sum fun i _ => by have := @l (X i); grind
  add S T := by
    simp only [← sum_add_distrib]
    exact sum_congr rfl fun i _ => by by_cases X i ∈ S <;> by_cases X i ∈ T <;> simp [*]

end SteinbergRankThree.Hodge.Growth
