import Gln.GaussianModel.Ramanujan.LengthCategory.CauchyUltraproductComplete
import Gln.GaussianModel.Ramanujan.LengthCategory.SubobjectLattice

noncomputable section
namespace RamanujanBound
open CategoryTheory Limits Filter Topology GaussianFoundations

theorem completeSpace_of_monotone {α : Type*} [Lattice α] [OrderBot α] [RankLattice α] (up : ∀ A : ℕ → α, Monotone A → ∃ B, Tendsto A atTop (𝓝 B))
    (down : ∀ A : ℕ → α, Antitone A → ∃ B, Tendsto A atTop (𝓝 B)) : CompleteSpace α := by
  refine Metric.complete_of_convergent_controlled_sequences (fun n => (1 / 2) ^ n) (fun _ => by positivity) fun A h => ?_
  let S (j) := partialSups fun k => A (j + k)
  choose T t using fun j => up _ (S j).monotone
  have le (j k) : A (j + k) ≤ S j k := le_partialSups (fun k => A (j + k)) k
  have leT (j k) : A (j + k) ≤ T j := (le j k).trans ((S j).monotone.ge_of_tendsto (t j) k)
  have b (j k) : exc (S j k) (A j) ≤ 2 * (1 / 2) ^ j - 2 * (1 / 2) ^ (j + k) := by
    induction k with
    | zero => simp [S]
    | succ k ih =>
      rw [show S j (k + 1) = S j k ⊔ A (j + k + 1) from partialSups_succ _ k, ← add_assoc, pow_succ]
      linarith [excess_triangle₄ (S j k ⊔ A (j + k + 1)) (S j k) (A j), excess_sup_le₂ (S j k) (A (j + k + 1)) (S j k), excess_self₃ (S j k),
        excess_mono₃ (le_refl (A (j + k + 1))) (le j k), excess_le_dist₂ (A (j + k + 1)) (A (j + k)), h (j + k) (j + k + 1) _ (by simp) le_rfl]
  obtain ⟨B, hB⟩ := down T (antitone_nat_of_succ_le fun j => le_of_tendsto' (t _) fun k =>
    partialSups_le _ _ _ fun i _ => by rw [add_assoc]; exact leT ..)
  refine ⟨B, hB.congr_dist (squeeze_zero (g := fun j => 2 * (1 / 2) ^ j) (fun _ => dist_nonneg) (fun j => ?_)
    (summable_geometric_two.mul_left 2).tendsto_atTop_zero)⟩
  refine le_of_tendsto' ((t j).dist tendsto_const_nhds) fun k => ?_
  rw [dist_eq_excess_add_excess, excess_eq_zero₂.2 (show A j ≤ S j k from (le j 0).trans ((S j).monotone k.zero_le))]
  linarith [b j k, pow_pos (one_half_pos (α := ℝ)) (j + k)]

variable {C : Type*} [Category C] [Abelian C] [Length C] [CauchyComplete C] {X : C}

instance instCompleteSpaceSubobject : CompleteSpace (Subobject X) := by
  refine completeSpace_of_monotone (fun A m => ?_) fun A m => ?_
  · have z (n) : (A n).arrow ≫ cokernel.π (A (n + 1)).arrow = 0 := by rw [← Subobject.ofLE_arrow_assoc (m n.le_succ), cokernel.condition, comp_zero]
    have e (n) : isoError (cokernel.desc _ _ (z n)) = rk (A (n + 1)) - rk (A n) := by
      rw [isoError_eq, rank_of_epi]; simp only [len_cokernel, rank_of_mono, rk_subobject]; ring
    obtain ⟨E, g, w, t⟩ := CauchyComplete.cocone (X := fun n => cokernel (A n).arrow) (fun n => cokernel.desc _ _ (z n))
      (summable_of_sum_range_le (c := len X) (fun _ => isoError_nonneg _) fun n => by
        simp only [e]; rw [Finset.sum_range_sub fun n => rk (A n)]; exact (sub_le_self _ (rk_nonneg _)).trans (len_subobject_le _))
    obtain ⟨p, hp⟩ : ∃ p, ∀ n, cokernel.π _ ≫ g n = p := ⟨cokernel.π _ ≫ g 0, fun n => by
      induction n with
      | zero => rfl
      | succ n ih => rw [← ih, ← w n, cokernel.π_desc_assoc]⟩
    refine ⟨kernelSubobject p, tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) t)⟩
    rw [dist_of_le (le_kernelSubobject _ _ (by simp [← hp n])), rk_subobject, rk_subobject, len_kernelSubobject, ← hp n, rank_epi_comp]
    linarith [isoError_eq (g n), rank_le_tgt (g n), len_cokernel (A n).arrow, rank_of_mono (A n).arrow]
  · have e (n : ℕ) : isoError ((A (n + 1)).ofLE _ (m n.le_succ)) = rk (A n) - rk (A (n + 1)) := by
      simp only [isoError_eq, rank_of_mono, rk_subobject]; ring
    obtain ⟨E, g, w, t⟩ := CauchyComplete.cone (X := fun n => (A n : C)) (fun n => (A (n + 1)).ofLE _ (m n.le_succ))
      (summable_of_sum_range_le (c := len X) (fun _ => isoError_nonneg _) fun n => by
        simp only [e]; rw [Finset.sum_range_sub' fun n => rk (A n)]; exact (sub_le_self _ (rk_nonneg _)).trans (len_subobject_le _))
    obtain ⟨p, hp⟩ : ∃ p, ∀ n, g n ≫ (A n).arrow = p := ⟨g 0 ≫ (A 0).arrow, fun n => by
      induction n with
      | zero => rfl
      | succ n ih => rw [← ih, ← w n, Category.assoc, Subobject.ofLE_arrow]⟩
    refine ⟨imageSubobject p, tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) t)⟩
    rw [dist_comm, dist_of_le (imageSubobject_le _ _ (hp n)), rk_subobject, rk_subobject, len_imageSubobject, ← hp n, rank_comp_mono]
    linarith [isoError_eq (g n), rank_le_src (g n)]

end RamanujanBound
