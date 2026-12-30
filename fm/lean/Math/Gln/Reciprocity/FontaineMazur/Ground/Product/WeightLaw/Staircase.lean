import Gln.Reciprocity.FontaineMazur.Ground.Product.WeightLaw.Basic

noncomputable section

open Filter Topology Set MeasureTheory MetricLattice CompleteMetricLattice CatZeroCone EuclideanCone
open scoped NNReal ENNReal RealInnerProductSpace

namespace FontaineMazurTheory

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {f : ℝ → ℝ} {v C : ℝ}

theorem _root_.Monotone.integrable_of_mem_Icc (mono : Monotone f) {a b : ℝ} (h : ∀ ω, f ω ∈ Icc a b) :
    Integrable f μ := .of_mem_Icc a b mono.measurable.aemeasurable (.of_forall h)

theorem _root_.Monotone.integrable_val {L : Type*} [CompleteMetricLattice L] {S : ℝ → L} (h : Monotone S) :
    Integrable (fun b => val (S b)) μ :=
  (val_mono.comp h).integrable_of_mem_Icc fun _ => ⟨val_nonneg _, val_le_mass _⟩

theorem _root_.Monotone.integrable_relVal {L : Type*} [CompleteMetricLattice L] {S T : ℝ → L}
    (hS : Monotone S) (hT : Monotone T) : Integrable (fun b => relVal (S b) (T b)) μ :=
  hS.integrable_val.sub (hS.inf hT).integrable_val

namespace Staircase

section

variable {N : Type*} [Lattice N] [MetricLattice N] {s r : ℝ → N} (hs : Monotone s) (hr : Antitone r)
  (mono : Monotone f) (bound : ∀ b, f b ∈ Icc 0 C) (prod : ∀ b c, val (s b ⊓ r c) = v + f b * μ.real (Ici c))
include hs hr mono bound prod

theorem exists_step {u : Finset ℝ} (ne : u.Nonempty) : ∃ (V : N) (g : ℝ → ℝ),
    (∀ W, V ≤ W ↔ ∀ b ∈ u, s b ⊓ r b ≤ W) ∧ Integrable g μ ∧ val V = v + ∫ ω, g ω ∂μ ∧
    (∀ ω, 0 ≤ g ω ∧ g ω ≤ f ω) ∧ (∀ b ∈ u, ∀ ω ≥ b, f b ≤ g ω) ∧ ∃ m ∈ u, V ≤ s m ∧ ∀ ω ≥ m, g ω = f m := by
  have int (b c : ℝ) := (integrable_const (μ := μ) c).indicator (measurableSet_Ici (a := b))
  have nonneg (b) := (bound b).1
  induction u using Finset.induction_on_max with
  | empty => simp at ne
  | insert b u lt ih =>
    have le (ω) := @mono b ω
    obtain rfl | ne := u.eq_empty_or_nonempty
    · refine ⟨s b ⊓ r b, _, by simp, int b (f b), by simp [prod, mul_comm], ?_, ?_, b, by simp, inf_le_left, ?_⟩ <;>
        simp only [Set.indicator, mem_Ici] <;> grind
    obtain ⟨V, g, lub, hg, hV, below, above, m, hm, top, last⟩ := ih ne
    have mb := (lt m hm).le
    have := mono mb
    refine ⟨s b ⊓ r b ⊔ V, _, by simp [lub], hg.fun_add (int b (f b - f m)), ?_, ?_, ?_, b, by simp,
      sup_le inf_le_left (top.trans (hs mb)), ?_⟩
    · have e : s b ⊓ r b ⊓ V = s m ⊓ r b :=
        le_antisymm (le_inf (inf_le_of_right_le top) (inf_le_of_left_le inf_le_right))
          (le_inf (inf_le_inf_right _ (hs mb)) ((inf_le_inf_left _ (hr mb)).trans ((lub V).1 le_rfl m hm)))
      have := val_sup_add_val_inf (s b ⊓ r b) V
      rw [e, prod, prod] at this
      rw [integral_add hg (int ..), integral_indicator_const _ measurableSet_Ici, smul_eq_mul]
      linarith
    all_goals clear prod lub int ih; simp only [Set.indicator, mem_Ici]; grind

theorem le_val {W : N} (le : ∀ b, s b ⊓ r b ≤ W) : v + ∫ b, f b ∂μ ≤ val W := by
  obtain ⟨e, he⟩ := countable_iff_exists_subset_range.1
    (mono.countable_not_continuousAt.union (countable_range ((↑) : ℚ → ℝ)))
  choose V g lub hg hV below above _ using fun n : ℕ =>
    exists_step hs hr mono bound prod ((Finset.nonempty_Iic (a := n)).image e)
  have lim (ω) : Tendsto (g · ω) atTop (𝓝 (f ω)) := by
    refine tendsto_order.2 ⟨fun a lt => ?_, fun a lt => .of_forall fun n => (below n ω).2.trans_lt lt⟩
    obtain ⟨_, ⟨k, rfl⟩, le, lt⟩ : ∃ b ∈ range e, b ≤ ω ∧ a < f b := by
      by_cases cont : ContinuousAt f ω
      · obtain ⟨b, hb, lt⟩ := (cont.eventually_const_lt lt).exists_lt
        obtain ⟨q, h₁, h₂⟩ := exists_rat_btwn hb
        exact ⟨q, he (.inr ⟨q, rfl⟩), h₂.le, lt.trans_le (mono h₁.le)⟩
      · exact ⟨ω, he (.inl cont), le_rfl, lt⟩
    exact (eventually_ge_atTop k).mono fun n h =>
      lt.trans_le (above n _ (Finset.mem_image_of_mem _ (Finset.mem_Iic.2 h)) ω le)
  refine le_of_tendsto' ((tendsto_integral_of_dominated_convergence f (fun n => (hg n).1)
    (mono.integrable_of_mem_Icc bound) (fun n => .of_forall fun ω => ?_) (.of_forall lim)).const_add v)
    fun n => hV n ▸ val_mono ((lub n W).2 fun b _ => le b)
  exact (Real.norm_of_nonneg (below n ω).1).trans_le (below n ω).2

end

theorem val_iSup {N : Type*} [CompleteMetricLattice N] {s r : ℝ → N} (hs : Monotone s) (hr : Antitone r)
    (mono : Monotone f) (bound : ∀ b, f b ∈ Icc 0 C) (prod : ∀ b c, val (s b ⊓ r c) = f b * μ.real (Ici c)) :
    val (⨆ b, s b ⊓ r b) = ∫ b, f b ∂μ := by
  replace prod (b c) := (prod b c).trans (zero_add _).symm
  refine le_antisymm ?_ (by simpa using le_val hs hr mono bound prod (le_iSup fun b => s b ⊓ r b))
  rw [iSup_eq_iSup_finset]
  refine le_of_tendsto' ((continuous_val.tendsto _).comp (tendsto_atTop_iSup fun _ _ h => biSup_mono h)) fun u => ?_
  obtain ⟨V, g, lub, hg, hV, below, -⟩ := exists_step hs hr mono bound prod (u.insert_nonempty 0)
  refine (val_mono (iSup₂_le fun b hb => (lub V).1 le_rfl b (Finset.mem_insert_of_mem hb))).trans ?_
  rw [hV, zero_add]
  exact integral_mono hg (mono.integrable_of_mem_Icc bound) fun ω => (below ω).2

end Staircase

end FontaineMazurTheory
