import Gln.GaussianModel.MaassForms.HardSubspace.Charges.Tails

noncomputable section
namespace Maass.HardSubspace₂.Charges
open GaussianFoundations GaussianFoundations.Flag MeasureTheory Set
variable {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] (y z M : GaussianFoundations.Flag α) {c η : ℝ} {n : ℕ}

abbrev piece (c η : ℝ) (k : ℕ) := induce (M (c - η * k)) (M (c - η * ↑(k + 1)))

def up (c η x : ℝ) : ℝ := c - η * (⌈(c - x) / η⌉ - 1)

@[fun_prop] theorem measurable_up : Measurable (up c η) := by unfold up; fun_prop

theorem up_mem (p : 0 < η) (x) : up c η x ∈ Icc x (x + η) := by
  have a := (div_le_iff₀' p).1 (Int.le_ceil ((c - x) / η))
  have b := (lt_div_iff₀' p).1 (sub_lt_iff_lt_add.2 (Int.ceil_lt_add_one ((c - x) / η)))
  unfold up; constructor <;> linarith

structure Mesh (c η : ℝ) (n : ℕ) : Prop where
  pos : 0 < η
  bot : M c = ⊥
  top : M (c - η * n) = ⊤

namespace Mesh
variable {M} (h : Mesh M c η n)
include h

theorem mono : Monotone fun k : ℕ => M (c - η * k) := fun _ _ l => M.antitone (by have := h.pos; gcongr)

theorem grades : Grades (.range n) (fun _ => 1) (piece M c η) := grades_chain h.mono (by simpa using h.bot) h.top

theorem memLp : MemLp (fun p => p.1 - up c η p.2) 2 (joint y M) := by
  simpa [Pi.add_def] using (memLp_sub y M).add (MemLp.of_bound (f := fun p : ℝ × ℝ => p.2 - up c η p.2) (Measurable.aestronglyMeasurable (by fun_prop)) η
    (.of_forall fun p => have := up_mem (c := c) h.pos p.2; abs_le.2 ⟨by linarith [this.2], by linarith [this.1, h.pos]⟩))

theorem tail (a) : (joint y M).real {p | a ≤ p.1 - up c η p.2} = ∑ k ∈ .range n, rk (piece M c η k (y (a + (c - η * k)))) := by
  have p := h.pos
  trans (joint y M).real {p | a ≤ p.1 - up c η p.2 ∧ c - η * n ≤ p.2}
  · exact measureReal_congr ((ae_snd y M (lawSupportedIn_Ici_iff.2 h.top)).mono fun _ m => propext (and_iff_left m).symm)
  replace h := h.bot
  induction n with
  | zero => exact measureReal_mono_null (s₂ := {p | c ≤ p.2}) (fun _ m => by simpa using m.2) (by simp [h])
  | succ n ih =>
    have l : c - η * ↑(n + 1) ≤ c - η * n := by gcongr; simp
    have e x (a : c - η * ↑(n + 1) ≤ x) (b : x < c - η * n) : up c η x = c - η * n := by
      rw [up, (Int.ceil_eq_iff (z := n + 1)).2] <;> push_cast at a ⊢
      exacts [by ring, ⟨(lt_div_iff₀' p).2 (by linarith), (div_le_iff₀' p).2 (by linarith)⟩]
    rw [Finset.sum_range_succ, ← ih, rk_induce (M.antitone l), ← joint_quadrant, ← joint_quadrant,
      ← measureReal_sdiff (prod_mono le_rfl (Ici_subset_Ici.2 l)) (by measurability), ← measureReal_union _ (by measurability)]
    · congr 1; ext q; have := e q.2
      simp only [mem_ofPred, mem_union, mem_sdiff, mem_prod, mem_Ici]; grind
    · rw [disjoint_left]; rintro q a ⟨b, k⟩; exact k ⟨b.1, a.2⟩

end Mesh

structure IsView (c η : ℝ) (n : ℕ) (V : GaussianFoundations.Flag α → GaussianFoundations.Flag α) : Prop extends Mesh M c η n where
  rk_inf (y z a b) : rk (V y a ⊓ V z b) = ∑ k ∈ .range n, rk (piece M c η k (y (a + (c - η * k))) ⊓ piece M c η k (z (b + (c - η * k))))

namespace IsView
variable {M} {V : GaussianFoundations.Flag α → GaussianFoundations.Flag α} (h : IsView M c η n V) {B : ℝ}
include h

theorem rk_eq (a) : rk (V y a) = ∑ k ∈ .range n, rk (piece M c η k (y (a + (c - η * k)))) := by simpa only [inf_idem] using h.rk_inf y y a a

theorem integral (f : ℝ → ℝ) (m : Measurable f := by fun_prop) : ∫ x, f x ∂(V y).law = ∫ p, f (p.1 - up c η p.2) ∂joint y M := by
  rw [law_eq (V y) (μ := (joint y M).map fun p => p.1 - up c η p.2), integral_map (by fun_prop) m.aestronglyMeasurable]
  intro t; rw [map_measureReal_apply (by fun_prop) measurableSet_Ici, h.rk_eq]; exact h.tail y t

theorem beyond_le (a) : beyond (V y) (V z) a ≤ beyond y z a := by
  have i k := integrates_beyond (y.map (piece M c η k)) (z.map (piece M c η k)) a
  refine ((integrates_beyond _ _ a 0).unique (.sum (.range n) fun k => i k (c - η * k)) fun t => ?_).trans_le
    ((Integrates.sum _ (i · 0)).le (integrates_beyond y z a 0) fun t => ?_)
  · simp only [excess_eq_rank_sub_rank_inf₂, h.rk_inf, h.rk_eq, Finset.sum_sub_distrib, Flag.map_apply, add_zero, add_right_comm t a]
  · have e := h.grades.rk_eq (y (t + 0 + a)); have l := h.grades.rk_inf_le (y (t + 0 + a)) (z (t + 0))
    simp only [excess_eq_rank_sub_rank_inf₂, Finset.sum_sub_distrib, Flag.map_apply, one_mul] at e l ⊢; linarith

theorem d2_sq_le : d2 (V y) (V z) ^ 2 ≤ d2 y z ^ 2 := d2_sq_le_of_beyond (h.beyond_le y z) (h.beyond_le z y)

theorem le_mean : y.mean - M.mean - rk (⊤ : α) * η ≤ (V y).mean := by
  refine le_of_eq_of_le (by rw [integral_quad y M 0 0 0 1 (-1) (-η)]; ring) (b := ∫ p, p.1 - p.2 - η ∂joint y M) ?_
  rw [mean, h.integral y fun x => x]
  exact integral_mono (((memLp_sub y M).integrable one_le_two).sub (integrable_const _)) ((h.memLp y).integrable one_le_two)
    fun p => by linarith [(up_mem (c := c) h.pos p.2).2]

theorem le_norm : (1 - η) * d2 y M ^ 2 - rk (⊤ : α) * η ≤ ‖V y‖ ^ 2 := by
  have i := (memLp_sub y M).integrable_sq.const_mul (1 - η)
  refine le_of_eq_of_le (by simp [integral_sub i, integral_const_mul, d2_sq_eq_integral]) (b := ∫ p, (1 - η) * (p.1 - p.2) ^ 2 - η ∂joint y M) ?_
  rw [norm_sq, h.integral y (· ^ 2)]
  refine integral_mono (i.sub (integrable_const _)) (h.memLp y).integrable_sq fun p => ?_
  obtain ⟨a, b⟩ := up_mem (c := c) h.pos p.2
  linarith [mul_nonneg (sub_nonneg.2 a) (sq_nonneg (p.1 - p.2 - 1)), mul_nonneg (sub_nonneg.2 b) (sq_nonneg (p.1 - p.2)), sq_nonneg (p.2 - up c η p.2)]

variable {y}

theorem under (u : Under B y M) : Under B (V y) 0 := fun a p => le_trans (by
  rw [beyond_zero, h.integral y fun x => max (x - a) 0]
  exact integral_mono_of_nonneg (.of_forall fun _ => le_max_right ..) (((memLp_sub y M).integrable one_le_two).sub (integrable_const a)).pos_part
    (.of_forall fun p => max_le_max_right _ (by linarith [(up_mem (c := c) h.pos p.2).1]))) (u a p)

theorem above (u : Under B (M.shift η) y) : Under B 0 (V y) := fun a p => le_trans (by
  rw [zero_beyond, h.integral y fun x => max (-x - a) 0,
    (integrates_beyond (M.shift η) y a 0).unique (integrates_beyond M y (a - η) 0) (by simp [add_sub_assoc]), Flag.integral_swap]
  exact integral_mono_of_nonneg (.of_forall fun _ => le_max_right ..) (((memLp_sub M y).integrable one_le_two).sub (integrable_const _)).pos_part
    (.of_forall fun p => max_le_max_right _ (by linarith [(up_mem (c := c) h.pos p.1).2]))) (u a p)

end IsView

theorem integrates_half : Integrates (fun t => t * (rk (y t) - if t ≤ 0 then rk (⊤ : α) else 0)) (‖y‖ ^ 2 / 2) := by
  refine (integrates_swap (P := y.law) (f := fun _ => 1) (X := fun x => x ^ 2 / 2) (k := fun x t => t * ((Ici t).indicator 1 x - if t ≤ 0 then 1 else 0))
    (measurable_snd.mul (.sub (.ite (measurableSet_le measurable_snd measurable_fst) measurable_const measurable_const)
      (.ite (measurableSet_le measurable_snd measurable_const) measurable_const measurable_const))) measurable_const
    (fun x t => by simp only [indicator_apply, mem_Ici, Pi.one_apply]; split_ifs <;> linarith) (fun x => ?_) (by simpa using y.integrable_sq.div_const 2)).congr (fun t => ?_)
    (by simp [integral_div, norm_sq])
  · have i (a b : ℝ) : Integrates ((Ioc a b).indicator fun t => t) (∫ t in Ioc a b, t) :=
      ⟨continuous_id.integrableOn_Ioc.integrable_indicator measurableSet_Ioc, integral_indicator measurableSet_Ioc⟩
    exact ((i 0 x).sub (i x 0)).congr (fun t => by simp only [indicator_apply, mem_Ici, mem_Ioc, Pi.one_apply]; grind) ((integral_id (a := 0) (b := x)).trans (by simp))
  · simp only [one_mul]
    rw [integral_const_mul, integral_sub ((integrable_const _).indicator measurableSet_Ici) (integrable_const _)]; simp [integral_indicator_one]

theorem meanOn_le_step (A t) : y.meanOn A - t * rk A ≤ y.meanOn (y t) - t * rk (y t) := by
  have i A := (y.integrates_meanOn A).sub ((const t).integrates_meanOn A)
  simp only [meanOn_const] at i
  refine (i _).le (i _) fun s => ?_
  simp only [sub_sub_sub_cancel_right, const_apply]; split_ifs with l
  · simpa [y.antitone l] using rk_mono inf_le_right
  · simpa [y.antitone (not_le.1 l).le] using rk_mono inf_le_left

theorem le_meanOn_sub {A B t} (l : A ≤ B) (h : B ≤ y t ⊔ A) : t * (rk B - rk A) ≤ y.meanOn B - y.meanOn A := by
  have i (y : GaussianFoundations.Flag α) := (y.integrates_meanOn B).sub (y.integrates_meanOn A)
  refine le_of_eq_of_le (by simp [mul_sub]) ((i (const t)).le (i y) fun s => ?_)
  rw [const_apply]; by_cases k : s ≤ t
  · have a := rk_sup_add_inf (y s) B
    rw [le_antisymm (sup_le le_sup_left (h.trans (by gcongr))) (sup_le_sup_left l (y s))] at a
    simp only [k, ite_true, top_inf_eq]; linarith [rk_sup_add_inf (y s) A]
  · simp only [k, ite_false, bot_inf_eq]; linarith [rk_mono (inf_le_inf_left (y s) l)]

variable [CompleteSpace α]

def mid : GaussianFoundations.Flag α := (2⁻¹ : ℝ) • (y + z)

def gap : ℝ := (d2 y M ^ 2 + d2 z M ^ 2) / 2 - d2 y z ^ 2 / 4

theorem norm_mid : ‖mid y z‖ ^ 2 = (‖y‖ ^ 2 + 2 * pair y z + ‖z‖ ^ 2) / 4 := by rw [mid, Flag.norm_smul _ (by simp), mul_pow, Flag.norm_add_sq]; ring

theorem d2_mid : d2 (mid y z) M ^ 2 ≤ gap y z M := by
  simp only [gap, d2_sq, norm_mid]; rw [mid, pair_smul_left _ _ (by simp)]; linarith [le_pair_add_left y z M]

theorem gap_nonneg : 0 ≤ gap y z M := (sq_nonneg _).trans (d2_mid ..)

theorem inf_le_mid : y ⊓ z ≤ mid y z := Flag.le_def.2 fun t => by rw [mid, Flag.smul_apply _ (by simp)]; exact inf_le_add y z (by simp; linarith)

theorem mid_le_sup : mid y z ≤ y ⊔ z := Flag.le_def.2 fun t => by rw [mid, Flag.smul_apply _ (by simp)]; exact add_le_sup y z (by simp; linarith)

theorem mean_le_gap : η * (2 * M.mean - y.mean - z.mean) ≤ gap y z M + rk (⊤ : α) * η ^ 2 := by
  have := gap_nonneg y z (M.shift (-η))
  simp only [gap, d2_sq, pair_shift_right, norm_shift_sq] at this ⊢; linarith

def defect (t : ℝ) : ℝ := 2 * ((mid y z).meanOn (mid y z t) - t * rk (mid y z t)) - (y.meanOn (M t) + z.meanOn (M t) - 2 * t * rk (M t))

theorem integrates_defect : Integrates (defect y z M) (gap y z M) := by
  refine ((((integrates_pair (mid y z) (mid y z)).sub (integrates_half (mid y z))).mul 2).sub
    (((integrates_pair y M).add (integrates_pair z M)).sub ((integrates_half M).mul 2))).congr (fun t => ?_) ?_
  · rw [defect, show (mid y z).mean = _ from mean_smul _ (by simp), mean_add]; split_ifs <;> ring
  · simp only [gap, d2_sq, pair_self, norm_mid]; ring

theorem le_defect (A t) : y.meanOn A - y.meanOn (M t) + (z.meanOn A - z.meanOn (M t)) - 2 * t * (rk A - rk (M t)) ≤ defect y z M t := by
  have : (mid y z).meanOn A = 2⁻¹ * (y + z).meanOn A := by rw [← pair_ind, mid, pair_smul_left _ _ (by simp), pair_ind]
  unfold defect; linarith [meanOn_le_step (mid y z) A t, le_meanOn_add y z A]

theorem defect_nonneg (t) : 0 ≤ defect y z M t := by simpa using le_defect y z M (M t) t

variable {M} in
theorem IsView.meet {V} (h : IsView M c η n V) (a b) : (a + b) * rk (V y a ⊓ V z b) ≤ ∑ k ∈ .range n, defect y z M (c - η * k) := by
  rw [h.rk_inf, Finset.mul_sum]; gcongr with k
  set U := piece M c η k (y (a + (c - η * k))) ⊓ piece M c η k (z (b + (c - η * k)))
  have e : M (c - η * k) ⊓ M (c - η * ↑(k + 1)) = M (c - η * k) := inf_eq_left.2 (h.mono k.le_succ)
  have l := e.ge.trans U.ge
  rw [Between.rk_def, congrArg rk e]
  linarith [le_meanOn_sub y (t := a + (c - η * k)) l (inf_le_left.trans (sup_le_sup inf_le_left inf_le_left)),
    le_meanOn_sub z (t := b + (c - η * k)) l (inf_le_right.trans (sup_le_sup inf_le_left inf_le_left)), le_defect y z M U.1 (c - η * k)]

theorem exists_shift {f v} (h : Integrates f v) (pos : ∀ t, 0 ≤ f t) (p : 0 < η) (b n) : ∃ c ∈ Ioc b (b + η), ∑ k ∈ .range n, f (c - η * k) ≤ v / η := by
  have i (k : ℕ) := h.1.comp_sub_right (η * k)
  obtain ⟨c, m, l⟩ := exists_le_setAverage (s := Ioc b (b + η)) (by simpa) (by simp) (integrable_finsetSum (.range n) fun k _ => i k).integrableOn
  refine ⟨c, m, l.trans ?_⟩
  rw [setAverage_eq, Real.volume_real_Ioc_of_le (by linarith), add_sub_cancel_left, smul_eq_mul, inv_mul_eq_div,
    ← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_finsetSum fun k _ => (i k).intervalIntegrable]
  gcongr
  calc _ = -∑ k ∈ .range n, ∫ t in b + η - η * k..b + η - η * ↑(k + 1), f t := by
        simp only [intervalIntegral.integral_comp_sub_right, ← Finset.sum_neg_distrib, ← intervalIntegral.integral_symm]; congr! 2; push_cast; ring
    _ ≤ _ := by
      rw [intervalIntegral.sum_integral_adjacent_intervals (a := fun k => b + η - η * k) fun _ _ => h.1.intervalIntegrable, ← intervalIntegral.integral_symm,
        intervalIntegral.integral_of_le (by gcongr; simp), ← h.2]
      exact setIntegral_le_integral h.1 (.of_forall pos)

end Maass.HardSubspace₂.Charges
