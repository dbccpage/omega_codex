import Gln.GaussianModel.SteinbergRankThree.Coordinates.SlowVariation.CoefficientOrders
import Gln.GaussianModel.SteinbergRankThree.Labels.Formulas.AnalyticMatrices
import Gln.GaussianModel.SteinbergRankThree.Adic.Rank

noncomputable section

namespace SteinbergRankThree.Coordinates
open Half Maass Filter Topology Matrix
open Fintype (card)
open scoped NNReal

theorem rank_add_le_of_block {F α β : Type} [Field F] [Fintype α] [Fintype β] (a : Matrix α α F) (e : β ↪ α) (h : ∀ u v, a (e u) (e v) = 0) :
    a.rank + 2 * card β ≤ 2 * card α := by
  classical
  let d : Matrix α α F := diagonal fun u => if u ∈ Set.range e then 0 else 1
  have r : d.rank = card α - card β := by
    rw [rank_diagonal, ← Fintype.card_range e, ← Fintype.card_compl_set]; exact Fintype.card_congr (Equiv.subtypeEquivRight (by simp))
  have s : a = d * a + (a - d * a) * d := by
    ext u v
    by_cases p : u ∈ Set.range e <;> by_cases q : v ∈ Set.range e <;> simp [d, p, q, -Set.mem_range]
    obtain ⟨⟨u, rfl⟩, v, rfl⟩ := And.intro p q
    exact h u v
  have t (a b : Matrix α α F) : (a + b).rank ≤ a.rank + b.rank := by
    rw [rank, mulVecLin_add]; exact (Submodule.finrank_mono (LinearMap.range_add_le ..)).trans (Submodule.finrank_add_le_finrank_add_finrank ..)
  grw [s, t, rank_mul_le_left d, rank_mul_le_right _ d]
  have := Fintype.card_le_of_embedding e
  omega

variable [Datum] {σ : Scale} {ι κ : σ → Type} {P : Type} [Leaf P] {𝕜 : Coef} {y : P} {r : ℝ≥0} {η C s : ℝ}

theorem ZeroJet.jetMul_eq {n : ℕ} {f : P → Cl} (h : ZeroJet 𝕜 y n f) : jetMul n y f = 0 := by
  rw [jetMul_congr h.1 (isFn_zero (𝕜 := 𝕜)) (funext fun d => by simpa [jetOf] using h.2 d.1 (mod_cast d.2))]; simp

theorem exists_jet_inverse {α : Type} [Fintype α] [DecidableEq α] {U : P → Matrix α α Cl} {Y : Set P} (f : ∀ u v, IsFn 𝕜 (U · u v))
    (b : ∀ x ∈ Y, ∀ u v, ‖U x u v‖ ≤ 1) (e : U y = 1) (n : ℕ) : ∃ V : P → Matrix α α Cl, (∀ u v, IsFn 𝕜 (V · u v)) ∧
      (∀ x ∈ Y, ∀ u v, ‖V x u v‖ ≤ 1) ∧ (∀ x, Commute (V x) (U x)) ∧ ∀ u v, ZeroJet 𝕜 y n fun x => (V x * U x - 1) u v := by
  have o (u v) : IsFn 𝕜 (fun _ : P => (1 : Matrix α α Cl) u v) ∧ ‖(1 : Matrix α α Cl) u v‖ ≤ 1 := by
    rw [Matrix.one_apply]; split_ifs <;> simp [isFn_one, isFn_zero]
  have h (k : ℕ) (u v) : ZeroJet 𝕜 y k (fun x => ((1 - U x) ^ k) u v) ∧ ∀ x ∈ Y, ‖((1 - U x) ^ k) u v‖ ≤ 1 := by
    induction k generalizing v with
    | zero => simpa using ⟨ZeroJet.of_isFn (o u v).1, fun _ _ => (o u v).2⟩
    | succ k i =>
      simp only [pow_succ, Matrix.mul_apply, Nat.cast_succ, Matrix.sub_apply]
      refine ⟨.sum fun w _ => (i w).1.mul (.of_eq_zero ((o w v).1.sub (f w v)) (by simp [e])), fun x m =>
        IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun w _ => ?_⟩
      grw [norm_mul, (i w).2 x m, sub_eq_add_neg, IsUltrametricDist.norm_add_le_max, norm_neg, (o w v).2, b x m]; simp
  refine ⟨fun x => ∑ k ∈ .range n, (1 - U x) ^ k, ?_, ?_, fun x => .sum_left _ _ _ fun k _ => ((Commute.one_left _).sub_left rfl).pow_left k,
    fun u v => (h n u v).1.neg.congr fun x => ?_⟩
  · simp only [Matrix.sum_apply]; exact fun u v => .sum fun k _ => (h k u v).1.1
  · simp only [Matrix.sum_apply]
    exact fun x m u v => IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun k _ => (h k u v).2 x m
  · have := geom_sum_mul_neg (1 - U x) n
    rw [sub_sub_cancel] at this; simp [this]

theorem ordinary_onJets_of_disc {m : P → ∀ i, Matrix (ι i) (κ i) Cl} (f : ∀ i u v, IsFn 𝕜 (m · i u v)) (k : 𝕜.Has y) (p : 0 < r)
    (l : r * height y < 1) (b : ∀ᶠ i in σ.𝒰, ∀ x ∈ disc y r, ∀ u v, ‖m x i u v‖ ≤ Real.exp (C * σ.N i)) (η) : Ordinary (onJets η y m) := by
  obtain ⟨c, o⟩ := IsOrder.out (o := fun i : σ => ⌊η * σ.N i⌋₊)
  refine .of_le (r := Real.exp C / r ^ c) 𝕜 ?_
  filter_upwards [b, o] with i b o u v
  refine ⟨jetMul_mem (f _ _ _) k _ _, ?_⟩
  rw [onJets, actOn, of_apply, jetMul_apply (f _ _ _)]
  split_ifs
  swap; · rw [norm_zero]; positivity
  have d : (u.1.1 - v.1.1).degree ≤ c * σ.N i := ((Finsupp.degree_mono tsub_le_self).trans u.1.2.le).trans o
  have := ((f i u.2 v.2).cauchy (B := ⟨_, Real.exp_nonneg _⟩) l).1 (b · · _ _) (u.1.1 - v.1.1)
  replace this := (mul_le_mul' le_rfl (pow_le_pow_right_of_le_one' ((le_mul_of_one_le_right' (one_le_height y)).trans l.le) d)).trans this
  rwa [div_pow, le_div_iff₀ (by positivity), ← pow_mul, ← Real.exp_nat_mul, mul_comm _ C]

theorem eventually_nonempty_jet (p : 0 < η) (n : ∀ᶠ i in σ.𝒰, Nonempty (ι i)) : ∀ᶠ i in σ.𝒰, Nonempty (Jet P ⌊η * σ.N i⌋₊ × ι i) := by
  filter_upwards [n, (σ.tendsto_cast.const_mul_atTop p).eventually_ge_atTop 1] with i n l
  exact nonempty_prod.2 ⟨nonempty_jet (Nat.floor_pos.2 l), n⟩

theorem ordRank_onJets_le [∀ i, Fintype (ι i)] [∀ i, Fintype (κ i)] {m : P → ∀ i, Matrix (ι i) (ι i) Cl} (p : 0 < η)
    (n : ∀ᶠ i in σ.𝒰, Nonempty (ι i)) (e : ∀ i, κ i ↪ ι i) (t : Tendsto (fun i => (card (κ i) / card (ι i) : ℝ)) σ.𝒰 (𝓝 s))
    (h : ∀ i u v, ZeroJet 𝕜 y ⌊η * σ.N i⌋₊ fun x => m x i (e i u) (e i v)) : ordRank (onJets η y m) ≤ 2 * (1 - s) := by
  refine ordRank_le_of_rank (eventually_nonempty_jet p n) fun c l => ?_
  filter_upwards [n, t.eventually_const_le (u := 1 - c / 2) (by linarith)] with i n l
  have := rank_add_le_of_block (onJets η y m i) ((Function.Embedding.refl _).prodMap (e i)) fun u v => congrFun₂ (h i u.2 v.2).jetMul_eq _ _
  rw [le_div_iff₀ (by positivity)] at l
  simp only [Fintype.card_prod] at this ⊢
  rify at this ⊢
  linarith [mul_le_mul_of_nonneg_left l (card (Jet P ⌊η * σ.N i⌋₊)).cast_nonneg]

end SteinbergRankThree.Coordinates
