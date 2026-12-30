import Gln.GaussianModel.RankTwo.Foundations.Weights.Constructions
import Gln.GaussianModel.MaassForms.RichFields.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.Floor

noncomputable section
namespace RankTwoForms.Heights.Sorting
open GaussianFoundations Maass Lin.Sub Filter Topology Finset Real MeasureTheory

variable {s σ τ C : ℝ} {r : ℕ → ℕ}

theorem chernoff (p : ℕ → ℕ → ℝ → Prop) (m : s ∈ Set.Icc 0 1) (t : |τ| ≤ 1) (c : 0 ≤ C) (mono : ∀ {n r a b}, p n r a → a ≤ b → p n r b)
    (step : ∀ {n r a b}, p n (r + 1) a → p n r b → p (n + 1) (r + 1) ((1 - s) * a + s * b))
    (left : ∀ r : ℕ, p 0 r (C * exp (-τ * r))) (right : ∀ n : ℕ, p n 0 (C * exp ((τ * s + τ ^ 2) * n))) :
    ∀ n r : ℕ, p n r (C * exp ((τ * s + τ ^ 2) * n - τ * r))
  | 0, r => by simpa using left r
  | n + 1, 0 => by simpa using right (n + 1)
  | n + 1, r + 1 => by
    have h := chernoff p m t c mono step left right n
    refine mono (step (h _) (h _)) ?_
    have k : 1 - s + s * exp τ ≤ exp (τ * s + τ ^ 2) := by
      nlinarith [add_one_le_exp (τ * s + τ ^ 2), le_of_abs_le (abs_exp_sub_one_sub_id_le t), m.1, m.2, sq_nonneg τ]
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left k (mul_nonneg c (exp_nonneg ((τ * s + τ ^ 2) * n - τ * (r + 1))))).trans_eq ?_) <;>
      simp only [Nat.cast_succ, mul_add_one, exp_sub, exp_add] <;> field

theorem tendsto_chernoff (t : Tendsto (fun n : ℕ => (r n : ℝ) / n) atTop (𝓝 σ)) (h : τ * s + τ ^ 2 < τ * σ) (C) :
    Tendsto (fun n : ℕ => C * exp ((τ * s + τ ^ 2) * n - τ * r n)) atTop (𝓝 0) := by
  refine mul_zero C ▸ (tendsto_exp_atBot.comp ?_).const_mul C
  refine (((t.const_mul τ).const_sub _).neg_mul_atTop (sub_neg.2 h) tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n p using by field

theorem exists_frequently {a : ℕ → ℕ → ℝ} {M c : ℝ} {D : Set ℝ} (p : ∀ n r, 0 ≤ a n r) (h : ∀ n, ∑ r ∈ range n, a n r ≤ n * M) (d : D.Countable)
    (lo : 0 ≤ s) (hi : σ ≤ 1) (o : 0 ≤ c) (l : M < c * (σ - s)) : ∃ x ∈ Set.Ioo s σ \ D, ∃ᶠ n : ℕ in atTop, a n ⌊x * n⌋₊ ≤ c := by
  have f (n : ℕ) : Measurable fun x : ℝ => ENNReal.ofReal (a n ⌊x * n⌋₊) :=
    (Measurable.of_discrete (f := fun r => ENNReal.ofReal (a n r))).comp (measurable_id.mul_const _).nat_floor
  have k (n : ℕ) (z : 0 < n) : ∫⁻ x in Set.Ioo s σ \ D, .ofReal (a n ⌊x * n⌋₊) ≤ .ofReal M := by
    have z : (0 : ℝ) < n := mod_cast z
    refine (setLIntegral_mono' (g := fun x => ∑ r ∈ range n, (Set.Ico (r / n : ℝ) ((r + 1) / n)).indicator (fun _ => .ofReal (a n r)) x)
      (measurableSet_Ioo.diff d.measurableSet) fun x m => ?_).trans ((setLIntegral_le_lintegral ..).trans ?_)
    · have q := mul_nonneg (lo.trans m.1.1.le) z.le
      refine le_trans ?_ (single_le_sum (fun _ _ => bot_le) (mem_range.2 ((Nat.floor_lt q).2 (mul_lt_of_lt_one_left z (m.1.2.trans_le hi)))))
      rw [Set.indicator_of_mem (Set.mem_Ico.2 ⟨(div_le_iff₀ z).2 (Nat.floor_le q), (lt_div_iff₀ z).2 (Nat.lt_floor_add_one _)⟩)]
    rw [lintegral_finsetSum _ fun _ _ => measurable_const.indicator measurableSet_Ico]
    simp only [lintegral_indicator_const measurableSet_Ico, volume_Ico, ← sub_div, add_sub_cancel_left, ← ENNReal.ofReal_mul (p ..), mul_one_div]
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => div_nonneg (p ..) z.le, ← sum_div]
    exact ENNReal.ofReal_le_ofReal ((div_le_iff₀' z).2 (h n))
  by_contra! n
  have := (setLIntegral_mono' (μ := volume) (measurableSet_Ioo.diff d.measurableSet) fun x m =>
    le_liminf_of_le (h := (n x m).mono fun _ l => ENNReal.ofReal_le_ofReal l.le)).trans ((lintegral_liminf_le f).trans
      (liminf_le_of_frequently_le' ((eventually_gt_atTop 0).mono k).frequently))
  rw [setLIntegral_const, measure_sdiff_null (d.measure_zero _), volume_Ioo, ← ENNReal.ofReal_mul o,
    ENNReal.ofReal_le_ofReal_iff ((p 1 0).trans (by simpa using h 1))] at this
  exact l.not_ge this

variable {K : Lin} {P ι : Type} [Finite ι] (w : Weight P) [w.IsMean] (B : P → K.Sub ι) {N J : K.Sub ι}

def chain : List P → ℕ → K.Sub ι
  | _, 0 => ⊤
  | [], _ + 1 => ⊥
  | z :: l, r + 1 => chain l (r + 1) ⊔ chain l r ⊓ B z

def lists : ℕ → Weight (List P)
  | 0 => .dirac []
  | n + 1 => ((lists n).prod w).map fun x => x.2 :: x.1

instance (n) : (lists w n).IsMean := by induction n <;> unfold lists <;> infer_instance

theorem chain_succ_le : ∀ l r, chain B l (r + 1) ≤ chain B l r
  | _, 0 => by simp [chain]
  | [], _ + 1 => by simp [chain]
  | z :: l, r + 1 => sup_le_sup (chain_succ_le l _) (inf_le_inf_right _ (chain_succ_le l _))

variable {B} in
theorem chain_le (h : ∀ z, B z ≤ N) : ∀ l r, chain B l (r + 1) ≤ N
  | [], _ => bot_le
  | z :: l, r => sup_le (chain_le h l r) (inf_le_right.trans (h z))

section
variable (f : K.Sub ι → ℝ) (sub : ∀ X Y, f (X ⊔ Y) + f (X ⊓ Y) ≤ f X + f Y) (pos : ∀ X, 0 ≤ f X)
include sub pos

theorem sum_tail (z l r m) : ∑ k ∈ range m, f (chain B (z :: l) (r + k + 1)) ≤ ∑ k ∈ range m, f (chain B l (r + k + 1)) + f (chain B l r ⊓ B z) := by
  refine (le_add_of_nonneg_right (pos (chain B l (r + m) ⊓ B z))).trans ?_
  induction m with
  | zero => simp
  | succ m h =>
    have := sub (chain B l (r + m + 1)) (chain B l (r + m) ⊓ B z)
    rw [← inf_assoc, inf_eq_left.2 (chain_succ_le B l (r + m))] at this
    rw [sum_range_succ, sum_range_succ, chain, ← add_assoc r]; linarith

theorem sum_head (z l r) : ∑ k ∈ range (r + 1), f (chain B (z :: l) (k + 1)) ≤ ∑ k ∈ range r, f (chain B l (k + 1)) + f (B z ⊔ chain B l (r + 1)) := by
  induction r with
  | zero => simp [chain, sup_comm]
  | succ r h =>
    have := sub (chain B l (r + 1)) (B z ⊔ chain B l (r + 1 + 1))
    rw [← inf_sup_assoc_of_le _ (chain_succ_le ..), sup_left_comm, sup_eq_left.2 (chain_succ_le B l (r + 1)), sup_comm (_ ⊓ _)] at this
    rw [sum_range_succ, sum_range_succ (fun k => f (chain B l (k + 1))), chain]; linarith

theorem sum_mean_le (b : Bdd f) (o : f ⊥ = 0) (n m) : ∑ r ∈ range m, (lists w n fun l => f (chain B l (r + 1))) ≤ n * w fun z => f (B z) := by
  induction n with
  | zero => simp [lists, chain, o]
  | succ n h =>
    have := ((lists w n).prod w).mono fun x => sum_tail B f sub pos x.2 x.1 0 m
    simp [lists, chain.eq_1] at this ⊢; linarith

end

variable [Ranked K] {w B}

theorem excess_submodular₂ (J X Y : K.Sub ι) : exc (X ⊔ Y) J + exc (X ⊓ Y) J ≤ exc X J + exc Y J := by
  have := rk_sup_add_inf (X ⊔ J) (Y ⊔ J)
  rw [← sup_sup_distrib_right] at this
  simp only [exc]; linarith [rk_mono (show X ⊓ Y ⊔ J ≤ (X ⊔ J) ⊓ (Y ⊔ J) by order)]

theorem tendsto_above (le : ∀ z, B z ≤ N) (h : ∀ X ≤ N, (1 - s) * exc X J ≤ w fun z => exc X (B z ⊔ J)) (lo : 0 ≤ s) (lt : s < σ) (hi : σ ≤ 1)
    (t : Tendsto (fun n : ℕ => (r n : ℝ) / n) atTop (𝓝 σ)) : Tendsto (fun n => lists w n fun l => exc (chain B l (r n + 1)) J) atTop (𝓝 0) := by
  obtain ⟨τ, p, q⟩ := exists_between (sub_pos.2 lt)
  have o : exc ⊥ J = 0 := excess_eq_zero₂.2 bot_le
  let u n r m := lists w n fun l => ∑ k ∈ range m, exc (chain B l (r + k + 1)) J
  have add n r m : u (n + 1) r m ≤ u n r m + lists w n fun l => w fun z => exc (chain B l r ⊓ B z) J := by
    simpa [u, lists, -Weight.map_sum] using ((lists w n).prod w).mono fun x =>
      sum_tail B (exc · J) (excess_submodular₂ J) (exc_nonneg · J) x.2 x.1 r m
  have := chernoff (fun n r c => ∀ m, u n r m ≤ c) (τ := τ) (C := Nat.card ι / τ ^ 2) ⟨lo, by linarith⟩ (by rw [abs_of_pos p]; linarith) (by positivity)
    (fun h l m => (h m).trans l) (fun {n r a b} ha hb m => ?_) (fun r m => by simp [u, lists, chain, o]; positivity) fun n m => ?_
  · exact squeeze_zero (fun _ => Weight.nonneg _ fun _ => exc_nonneg ..) (fun n => by simpa [u] using this n (r n) 1)
      (tendsto_chernoff (s := s) (τ := τ) t (by nlinarith) (Nat.card ι / τ ^ 2))
  · have e : u n r (m + 1) = u n (r + 1) m + lists w n fun l => exc (chain B l (r + 1)) J := by simp [u, sum_range_succ', add_assoc, add_comm 1]
    have k X (x : X ≤ N) : (w fun z => exc (X ⊓ B z) J) ≤ s * exc X J := by
      have := w.le_const (c := exc X J) (f := fun z => exc (X ⊓ B z) J + exc X (B z ⊔ J)) fun z => by
        have := excess_submodular₂ J X (B z)
        simp only [exc, sup_assoc] at this ⊢; linarith
      rw [w.map_add] at this; linarith [h X x]
    have k := (lists w n).mono fun l => k _ (chain_le le l r)
    rw [Weight.const_mul] at k
    nlinarith [add n (r + 1) m, ha m, hb (m + 1)]
  · have k : u n 0 m ≤ Nat.card ι * n := by
      induction n with
      | zero => simp [u, lists, chain, o]
      | succ n k =>
        push_cast
        linarith [add n 0 m, (lists w n).le_const fun l => w.le_const fun z => (excess_le_rk₂ (chain B l 0 ⊓ B z) J).trans (rk_le_card _)]
    rw [div_mul_eq_mul_div, mul_div_assoc]
    refine k.trans (mul_le_mul_of_nonneg_left ((le_div_iff₀ (by positivity)).2 ?_) (by positivity))
    linarith [add_one_le_exp ((τ * s + τ ^ 2) * n), show 0 ≤ τ * s * n by positivity]

theorem tendsto_below (h : ∀ X, (w fun z => exc J (B z ⊔ X)) ≤ (1 - s) * exc J X) (lo : 0 ≤ σ) (lt : σ < s) (hi : s ≤ 1)
    (t : Tendsto (fun n : ℕ => (r n : ℝ) / n) atTop (𝓝 σ)) : Tendsto (fun n => lists w n fun l => exc J (chain B l (r n + 1))) atTop (𝓝 0) := by
  obtain ⟨τ, p, q⟩ := exists_between (sub_pos.2 lt)
  let v n k := lists w n fun l => exc J (chain B l (k + 1))
  have z n k : 0 ≤ v n k := Weight.nonneg _ fun _ => exc_nonneg ..
  have := chernoff (fun n r c => ∑ k ∈ range r, v n k ≤ c) (τ := -τ) (C := rk J / τ) ⟨by linarith, hi⟩ (by rw [abs_neg, abs_of_pos p]; linarith)
    (div_nonneg (rk_nonneg _) p.le) le_trans (fun {n r a b} ha hb => ?_) (fun r => ?_) fun n => by have := rk_nonneg J; simp; positivity
  · refine squeeze_zero (fun _ => z ..) (fun n => (single_le_sum (fun k _ => z n k) (self_mem_range_succ _)).trans (this n (r n + 1)))
      (tendsto_chernoff (σ := σ) ?_ (by nlinarith) _)
    simpa [add_div] using t.add (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
  · have k := ((lists w n).prod w).mono fun x => sum_head B (exc J) (fun X Y => by rw [excess_swap₂ (X ⊔ Y), excess_swap₂ (X ⊓ Y), excess_swap₂ X J, excess_swap₂ Y J]; linarith [excess_submodular₂ J X Y, rk_sup_add_inf X Y])
      (exc_nonneg J) x.2 x.1 r
    have k' := (lists w n).mono fun l => h (chain B l (r + 1))
    have : ∑ k ∈ range (r + 1), v (n + 1) k ≤ ∑ k ∈ range r, v n k + (1 - s) * v n r := by simp [v, lists] at k k' ⊢; linarith
    rw [sum_range_succ] at ha; nlinarith
  · simp only [v, lists, Weight.dirac_apply, chain, excess_bot₂, sum_const, card_range, nsmul_eq_mul, neg_neg]
    rw [div_mul_eq_mul_div, le_div_iff₀ p]; nlinarith [add_one_le_exp (τ * r), rk_nonneg J]

theorem tendsto_dist {J : ℝ → K.Sub ι} (le : ∀ z, B z ≤ N) (above : ∀ s ∈ Set.Ioo 0 1, ∀ X ≤ N, (1 - s) * exc X (J s) ≤ w fun z => exc X (B z ⊔ J s))
    (below : ∀ s ∈ Set.Ioo 0 1, ∀ X, (w fun z => exc (J s) (B z ⊔ X)) ≤ (1 - s) * exc (J s) X) (m : σ ∈ Set.Ioo 0 1) (c : ContinuousAt J σ) :
    Tendsto (fun n : ℕ => lists w n fun l => dist (J σ) (chain B l (⌊σ * n⌋₊ + 1))) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun _ l => .of_forall fun _ => l.trans_le (Weight.nonneg _ fun _ => dist_nonneg), fun ε p => ?_⟩
  have p : 0 < ε / 4 := by positivity
  have k := (Metric.tendsto_nhds.1 c _ p).and (Ioo_mem_nhds m.1 m.2)
  obtain ⟨⟨a, la, da, ma⟩, b, lb, db, mb⟩ := And.intro k.exists_lt k.exists_gt
  have t := (tendsto_nat_floor_mul_div_atTop m.1.le).comp tendsto_natCast_atTop_atTop
  filter_upwards [(tendsto_above le (above a ma) ma.1.le la m.2.le t).eventually_lt_const p, (tendsto_below (below b mb) m.1.le lb mb.2.le t).eventually_lt_const p] with n x y
  generalize ⌊σ * n⌋₊ + 1 = r at *
  refine (Weight.mono _ (g := fun l => exc (chain B l r) (J a) + exc (J b) (chain B l r) + ε / 2) fun l => ?_).trans_lt (by simp; linarith)
  rw [dist_eq_excess_add_excess] at da db ⊢
  linarith [excess_triangle₄ (J σ) (J b) (chain B l r), excess_triangle₄ (chain B l r) (J a) (J σ), exc_nonneg (J σ) (J a), exc_nonneg (J b) (J σ)]

end RankTwoForms.Heights.Sorting
