import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.LoomisWhitney.Inequality
import Gln.GaussianModel.RankTwo.FatPointMass.Volumes.HammingBinomialProportion

noncomputable section
namespace SteinbergRankThree.Gauss.LoomisWhitneyProductFibre
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset

variable {L : Lin} [Tensor L] {U T : Set Site} {K J Z : L.Sub Unit} {g : ℕ → Equiv.Perm Site} {y y' γ : ℝ} {j : ℕ}

def power (g : ℕ → Equiv.Perm Site) (K : L.Sub Unit) (j : ℕ) : L.Sub Unit := (range j).sup fun t => perm (g t) K

theorem on_copy (o : On U K) (t : ℕ) : On (⋃ t, g t '' U) (perm (g t) K) := On.mono (On.image o _) (Set.subset_iUnion (g · '' U) t)

theorem on_power (o : On U K) : On (⋃ t, g t '' U) (power g K j) := Class.finsetSup _ fun t _ => on_copy o t

theorem corank_power (c : Copies ∅ T g) (o : On T K) : 1 - rk (power g K j) = (1 - rk K) ^ j := by
  rw [power, rk_finsetSup_indep ((c.indep o o).set_pairwise _)]; simp

def Small (g : ℕ → Equiv.Perm Site) (U : Set Site) (K : L.Sub Unit) (y : ℝ) : Prop :=
  ∀ δ > 0, ∀ᶠ j in atTop, ∃ W, On (⋃ t, g t '' U) W ∧ exc W (power g K j) ≤ δ * (1 - rk K) ^ j ∧ 1 - rk W ≤ y ^ j

theorem Small.of_le (c : Copies ∅ T g) (s : U ⊆ T) (o : On U J) (l : J ≤ K) (h : 1 - rk J ≤ y) : Small g U K y := fun δ p => .of_forall fun j => by
  have := sub_nonneg.2 (rk_le_one K); have := sub_nonneg.2 (rk_le_one J)
  refine ⟨power g J j, on_power o, ?_, by rw [corank_power c (On.mono o s)]; gcongr⟩
  exact (excess_eq_zero₂.2 (sup_mono_fun fun t _ => (perm (g t)).mono l)).trans_le (by positivity)

theorem Small.of_share (c : Copies ∅ T g) (s : U ⊆ T) (k : On T K) (o : On U J) (z : On U Z) (l : J ≤ K) (q : rk K < 1) (h : 1 - rk J ≤ y)
    (p : 0 < γ) (gap : exc Z K / (1 - rk K) + 2 * γ ≤ exc Z J / (1 - rk J)) : Small g U K (Real.exp (-2 * γ ^ 2) * y) := fun δ d => by
  have q₁ := sub_pos.2 q
  have q₂ := sub_pos.2 ((rk_mono l).trans_lt q)
  have lo {X : L.Sub Unit} (q : 0 < 1 - rk X) : 0 ≤ exc Z X / (1 - rk X) := div_nonneg (exc_nonneg ..) q.le
  have hi {X : L.Sub Unit} (q : 0 < 1 - rk X) : exc Z X / (1 - rk X) ≤ 1 := (div_le_one q).2 (sub_le_sub_right (rk_le_one _) _)
  filter_upwards [(tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_nonneg (-2 * γ ^ 2)) (by simp; positivity)).eventually_le_const d] with j e
  let m := ⌈(exc Z K / (1 - rk K) + γ) * j⌉₊
  have rank {X : L.Sub Unit} (o : On T X) (q : 0 < 1 - rk X) :
      exc (atLeast (range j) (fun t => perm (g t) Z) m) (power g X j) = binTail (exc Z X / (1 - rk X)) j m * (1 - rk X) ^ j := by
    simpa [power] using RankTwoForms.Mass.Volumes.excess_atLeast_eq_binTail c (On.mono z s) o (div_mul_cancel₀ _ q.ne').symm (range j) m
  have pow : Real.exp (-2 * γ ^ 2 * j) = Real.exp (-2 * γ ^ 2) ^ j := by rw [mul_comm, Real.exp_nat_mul]
  refine ⟨atLeast (range j) (fun t => perm (g t) Z) m ⊔ power g J j, Class.sup _ (Class.atLeast _ fun t _ => on_copy z t) (on_power o), ?_, ?_⟩
  · rw [exc, sup_assoc, sup_of_le_right (a := power g J j) (b := power g K j) (sup_mono_fun fun t _ => (perm (g t)).mono l), ← exc, rank k q₁]
    gcongr; exact (binTail_hoeffding (lo q₁) (hi q₁) p.le (Nat.le_ceil _)).trans (pow.trans_le e)
  · have h₁ := one_sub_binTail_hoeffding (lo q₂) (hi q₂) (m := j) (k := m) p.le <|
      (Nat.ceil_lt_add_one (by have := lo q₁; positivity)).le.trans (by gcongr ?_ * _ + 1; linarith)
    have h₂ := rank (On.mono o s) q₂
    rw [exc] at h₂; rw [mul_pow, ← pow]
    calc _ = (1 - binTail (exc Z J / (1 - rk J)) j m) * (1 - rk J) ^ j := by linear_combination corank_power (j := j) c (On.mono o s) - h₂
      _ ≤ _ := by gcongr

theorem prod_div_le [Complete L] {α : Type} [Fintype α] {S : α → Set Site} {y : α → ℝ} (c : Copies ∅ T g) (cT : T.Countable) (e : ⋃ i, S i = T)
    (d : Pairwise fun i j => Disjoint (S i) (S j)) (k : On T K) (q : rk K < 1) (p : ∀ i, 0 < y i) (h : ∀ i, Small g (T \ S i) K (y i)) :
    ∏ i, (1 - rk K) / y i ≤ 1 - rk K := by
  replace q := sub_pos.2 q
  have sub i : S i ⊆ T := e ▸ Set.subset_iUnion S i
  have apart {U V} (u : U ⊆ T) (v : V ⊆ T) (d : Disjoint U V) : Disjoint (⋃ t, g t '' U) (⋃ t, g t '' V) := by
    refine Set.disjoint_iUnion_left.2 fun s => Set.disjoint_iUnion_right.2 fun t => ?_
    obtain rfl | n := eq_or_ne s t
    exacts [(Set.disjoint_image_iff (g s).injective).2 d, (c.pairwise n).mono (Set.image_mono u) (Set.image_mono v)]
  obtain ⟨δ, δ0, δ1⟩ := exists_pos_mul_lt one_pos (2 * Fintype.card α : ℝ)
  by_contra! lt
  obtain ⟨j, w, big⟩ := ((eventually_all.2 fun i => h i δ δ0).and <| ((tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div q).2 lt)).const_mul_atTop
    (pow_pos δ0 (Fintype.card α))).eventually_gt_atTop 1).exists
  choose W o small rank using w
  have := prod_le (K := univ.sup W ⊔ power g K j) (c := fun i => δ * ((1 - rk K) / y i) ^ j) (S := fun i => ⋃ t, g t '' S i) (J := W)
    (fun i => Set.countable_iUnion fun t => (cT.mono (sub i)).image _) (fun i j n => apart (sub i) (sub j) (d n))
    (by
      rw [Set.iUnion_comm]; simp only [← Set.image_iUnion, e]
      exact Class.sup _ (Class.finsetSup _ fun i _ => On.mono (o i) (by gcongr; exact Set.sdiff_subset)) (on_power k))
    (fun i => by have := p i; positivity) (fun i => On.compl (o i) (apart (sub i) Set.sdiff_subset Set.disjoint_sdiff_right))
    (fun i => le_sup_of_le_left (le_sup (mem_univ i))) (by
      have h₁ := (apply_sup_le_sum (f := (exc · (power g K j))) (by simp) (excess_sup_le₂ ..) univ).trans (sum_le_card_nsmul _ _ _ fun i _ => small i)
      refine (sum_le_card_nsmul _ _ (δ * (1 - rk K) ^ j) fun i _ => ?_).trans_lt ?_
      · have := p i; grw [rank i]; rw [mul_assoc, ← mul_pow, div_mul_cancel₀ _ this.ne']
      simp only [card_univ, nsmul_eq_mul, exc] at h₁ ⊢
      linear_combination h₁ - corank_power (j := j) c k + (1 - rk K) ^ j * δ1)
  rw [prod_mul_distrib, prod_pow, prod_const, card_univ] at this
  rw [div_pow, ← mul_div_assoc, one_lt_div (by positivity)] at big
  linarith [corank_power (j := j) c k, rk_mono (le_sup_right : _ ≤ univ.sup W ⊔ power g K j)]

end SteinbergRankThree.Gauss.LoomisWhitneyProductFibre
