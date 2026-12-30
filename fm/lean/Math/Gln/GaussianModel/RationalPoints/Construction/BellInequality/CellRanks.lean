import Gln.GaussianModel.RationalPoints.Construction.BellInequality.Defs

noncomputable section
namespace GaussianFoundations.Points.Construction.Cells
open Lin.Sub MeasureTheory Galois Poincare Finset
variable {K K₀ : Lin} [Ranked K] [Ranked K₀] {ι : Type} [Finite ι] {ν ν₀ : Measure Chern} {δ d d₀ : ℝ} (C : Cells ν δ) {C₀ : Cells ν₀ δ}
  (u : Label K Chern) {u₀ : Label K₀ Chern} {r : Chern}

theorem measurable_rest : MeasurableSet C.rest := (C.names.measurableSet_biUnion fun r _ => C.measurable r).compl

theorem notMem_rest {g} : g ∉ C.rest ↔ ∃ r ∈ C.names, g ∈ C.cell r := by simp [rest]

abbrev part (X : K.Sub ι) (r : Chern) : K.Sub ι := X ⊓ (u (C.cell r)).pow ι

def glue (Q : Chern → K.Sub ι) : K.Sub ι := C.names.sup fun r => C.part u (Q r) r

theorem pow_le {V V' : Set Chern} (m : MeasurableSet V') (l : V ⊆ V') : (u V).pow ι ≤ (u V').pow ι :=
  fun _ h => mem_pow.2 fun i => u.mono m l (mem_pow.1 h i)

theorem glue_le (Q : Chern → K.Sub ι) : C.glue u Q ≤ (u C.restᶜ).pow ι :=
  Finset.sup_le fun r m => inf_le_right.trans (pow_le u C.measurable_rest.compl fun _ h => C.notMem_rest.2 ⟨r, m, h⟩)

theorem part_glue (Q : Chern → K.Sub ι) (m : r ∈ C.names) : C.part u (C.glue u Q) r = C.part u (Q r) r := by
  refine le_antisymm ?_ (le_inf (le_sup (f := fun r => C.part u (Q r) r) m) inf_le_right)
  have : C.glue u Q ≤ C.part u (Q r) r ⊔ (u (C.cell r)ᶜ).pow ι := Finset.sup_le fun s n => by
    obtain rfl | e := eq_or_ne s r
    exacts [le_sup_left, le_sup_of_le_right (inf_le_right.trans (pow_le u (C.measurable r).compl (C.disjoint n m e).subset_compl_right))]
  refine (inf_le_inf_right _ this).trans ?_
  have := (u.isCompl_pow (ι := ι) (C.measurable r)).symm.inf_eq_bot
  rw [sup_inf_assoc_of_le _ inf_le_right, this, sup_bot_eq]

variable (ι) in
def Splits : Prop := ∀ r ∈ C.names, ∀ X : K.Sub ι, u.Cuts (C.cell r) X

def Near (X : K.Sub ι) (Q : Chern → K.Sub ι) (d : ℝ) : Prop := ∑ r ∈ C.names, dist (C.part u X r) (Q r) + Nat.card ι * u.law.real C.rest ≤ d

variable {C u}

namespace Splits
variable (h : C.Splits ι u)
include h

theorem rk_eq (X : K.Sub ι) : rk X = ∑ r ∈ C.names, rk (C.part u X r) + rk (X ⊓ (u C.rest).pow ι) := by
  classical
  suffices ∀ s ⊆ C.names, rk X = ∑ r ∈ s, rk (C.part u X r) + rk (X ⊓ (u (⋃ r ∈ s, C.cell r)ᶜ).pow ι) from this _ subset_rfl
  intro s l
  induction s using Finset.induction_on with
  | empty => simp [show (⊤ : K.Sub Unit).pow ι = ⊤ by ext; simp]
  | insert r s n ih =>
    rw [insert_subset_iff] at l
    have m := ((insert r s).measurableSet_biUnion fun r _ => C.measurable r).compl
    have d : Disjoint (C.cell r) (⋃ r' ∈ insert r s, C.cell r')ᶜ := Set.disjoint_left.2 (by simp +contextual)
    have e : (⋃ r ∈ s, C.cell r)ᶜ = C.cell r ∪ (⋃ r' ∈ insert r s, C.cell r')ᶜ := by
      ext g
      have (r') (m : r' ∈ s) (h : g ∈ C.cell r) := Set.disjoint_left.1 (C.disjoint l.1 (l.2 m) (by grind)) h
      simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_union, mem_insert]; grind
    have z : C.part u X r ⊓ (X ⊓ (u (⋃ r' ∈ insert r s, C.cell r')ᶜ).pow ι) = ⊥ :=
      ((u.isCompl_pow (C.measurable r)).disjoint.mono inf_le_right (inf_le_right.trans (pow_le u (C.measurable r).compl d.subset_compl_left))).eq_bot
    have := rk_sup_add_inf (C.part u X r) (X ⊓ (u (⋃ r' ∈ insert r s, C.cell r')ᶜ).pow ι)
    rw [z, rk_bot, ← Label.Cuts.inf_union (C.measurable r) m d (h r l.1 X), ← e] at this
    rw [sum_insert n]; linarith [ih l.2]

theorem excess_eq_sum_part_add (X Y : K.Sub ι) : exc X Y = ∑ r ∈ C.names, exc (C.part u X r) Y + exc (X ⊓ (u C.rest).pow ι) Y := by
  simp only [GaussianFoundations.excess_eq_rank_sub_rank_inf₂, sum_sub_distrib, part, inf_right_comm X _ Y]; linarith [h.rk_eq X, h.rk_eq (X ⊓ Y)]

theorem sum_excess_part_le (X Y : K.Sub ι) : ∑ r ∈ C.names, exc (C.part u X r) Y ≤ exc X Y := by rw [h.excess_eq_sum_part_add X Y]; simp

theorem excess_le_sum_part_add (X Y : K.Sub ι) : exc X Y ≤ ∑ r ∈ C.names, exc (C.part u X r) Y + Nat.card ι * u.law.real C.rest := by
  rw [h.excess_eq_sum_part_add X Y, ← u.rk_eq C.measurable_rest, ← rk_pow]; gcongr; exact (excess_le_rk₂ ..).trans (rk_mono inf_le_right)

end Splits

theorem excess_inf_inf_self {α : Type*} [Lattice α] [OrderBot α] [RankLattice α] (X Y E : α) : exc (X ⊓ E) (Y ⊓ E) = exc (X ⊓ E) Y := by
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, show X ⊓ E ⊓ (Y ⊓ E) = X ⊓ E ⊓ Y by order]

theorem Near.abs_le {Y : K.Sub ι} {Q} (n : C.Near u Y Q d) (h : C.Splits ι u) : |rk Y - ∑ r ∈ C.names, rk (Q r)| ≤ d := by
  rw [h.rk_eq Y, add_sub_right_comm, ← sum_sub_distrib]
  refine (abs_add_le ..).trans (le_trans (add_le_add ((abs_sum_le_sum_abs ..).trans (sum_le_sum fun _ _ => abs_rk_sub_le ..)) ?_) n)
  rw [abs_of_nonneg (rk_nonneg _), ← u.rk_eq C.measurable_rest, ← rk_pow]; exact rk_mono inf_le_right

theorem Near.sum_excess_part_graded_le {Y : K.Sub ι} {Y₀ X : K₀.Sub ι} {Q Q₀} (n : C.Near u Y Q d) (n₀ : C₀.Near u₀ Y₀ Q₀ d₀) (h : C.Splits ι u)
    (h₀ : C₀.Splits ι u₀) (gr : Spec K₀ K) (x : ∀ r ∈ C₀.names, C₀.part u₀ (Q₀ r) r ≤ X) :
    ∑ r ∈ C.names, exc (Q r) (C.part u (gr X) r) ≤ d + d₀ + exc Y (gr Y₀) := by
  have a : ∑ r ∈ C.names, exc (Q r) (C.part u (gr X) r) ≤ ∑ r ∈ C.names, (dist (C.part u Y r) (Q r) + exc (C.part u Y r) (gr X)) :=
    sum_le_sum fun r _ => (excess_triangle₄ _ (C.part u Y r) _).trans (add_le_add (dist_comm (Q r) _ ▸ excess_le_dist₂ ..) (excess_inf_inf_self ..).le)
  have b : ∑ r ∈ C₀.names, exc (C₀.part u₀ Y₀ r) X ≤ ∑ r ∈ C₀.names, dist (C₀.part u₀ Y₀ r) (Q₀ r) :=
    sum_le_sum fun r m => (excess_mono₃ le_rfl (x r m)).trans ((excess_inf_inf_self ..).trans_le (excess_le_dist₂ ..))
  have : 0 ≤ Nat.card ι * u.law.real C.rest := by positivity
  simp only [sum_add_distrib, Near] at a n n₀
  linarith [h.sum_excess_part_le Y (gr X), gr.excess_spec_le Y₀ X, h₀.excess_le_sum_part_add Y₀ X, excess_triangle₄ Y (gr Y₀) (gr X)]

variable (C) in
theorem sum_le {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] {g : Ω → Chern} (m : Measurable g) :
    ∑ r ∈ C.names, μ.real (g ⁻¹' C.cell r) ≤ μ.real .univ :=
  sum_measureReal_le_measureReal_univ (fun r _ => m (C.measurable r)) fun _ a _ b n => (C.disjoint a b n).preimage g

end GaussianFoundations.Points.Construction.Cells
