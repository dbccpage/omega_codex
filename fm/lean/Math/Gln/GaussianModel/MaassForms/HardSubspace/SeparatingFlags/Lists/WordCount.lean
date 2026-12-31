import Mathlib

noncomputable section
namespace Maass.HardSubspace₂.SeparatingFlags₂.WordCount
open Real Finset
variable {A : Type} {w : A → ℝ}

def weight : ℕ ⊕ ℕ → ℝ := Sum.elim (fun t => log (4 * (t + 1) ^ 2)) fun i => log (10 * 2 ^ i)

theorem hasSum_inv_four_mul_succ_sq : HasSum (fun t : ℕ => (4 * (t + 1 : ℝ) ^ 2)⁻¹) (π ^ 2 / 24) := by
  convert ((hasSum_nat_add_iff' 1).2 hasSum_zeta_two).div_const 4 using 1
  · ext; simp [div_eq_mul_inv]
  · simp; ring

theorem sum_weight (F : Finset (ℕ ⊕ ℕ)) : ∑ a ∈ F, exp (-weight a) < 2 / 3 := by
  have : HasSum (fun a => exp (-weight a)) (π ^ 2 / 24 + 2 / 10) := by
    refine .sum (hasSum_inv_four_mul_succ_sq.congr_fun fun t => ?_) ((hasSum_geometric_two.div_const 10).congr_fun fun i => ?_) <;>
      simp only [Function.comp, weight, Sum.elim_inl, Sum.elim_inr] <;> rw [exp_neg, exp_log (by positivity)]
    simp [div_eq_mul_inv]
  exact (sum_le_hasSum F (fun _ _ => exp_nonneg _) this).trans_lt (by nlinarith [pi_lt_d2, pi_pos])

theorem sum_words (h : ∀ F, ∑ a ∈ F, exp (-w a) ≤ 2 / 3) (G : Finset (List A)) : ∑ l ∈ G, exp (-(l.map w).sum) ≤ 3 := by
  classical
  obtain ⟨n, k⟩ : ∃ n, ∀ l ∈ G, l.length < n := (G.eventually_all.2 fun l _ => Filter.eventually_gt_atTop _).exists
  induction n generalizing G with
  | zero => simp [eq_empty_of_forall_notMem (by simpa using k)]
  | succ n ih =>
    let F := G.biUnion List.toFinset; let T := (G.erase []).image List.tail
    have s : G.erase [] ⊆ (F ×ˢ T).image fun p => p.1 :: p.2 := by
      rintro (_ | ⟨a, l⟩) m; simp at m
      exact mem_image.2 ⟨(a, l), mem_product.2 ⟨mem_biUnion.2 ⟨_, mem_of_mem_erase m, by simp⟩, mem_image_of_mem _ m⟩, rfl⟩
    grw [sum_le_sum_of_subset_of_nonneg (subset_insert_iff.2 s) fun _ _ _ => exp_nonneg _, sum_insert (by simp), sum_image (by intro; grind), sum_product]
    simp only [List.map_cons, List.sum_cons, neg_add, exp_add, ← sum_mul_sum]
    grw [h F, ih T (by simp only [T, forall_mem_image]; grind)]; norm_num

theorem card_words {r : ℕ} {s : ℝ} (G : Finset (Fin r → List (ℕ ⊕ ℕ))) (h : ∀ γ ∈ G, ∑ i, ((γ i).map weight).sum ≤ s) : #G ≤ 3 ^ r * exp s := by
  rw [← div_le_iff₀ (exp_pos s), div_eq_mul_inv, ← exp_neg, ← nsmul_eq_mul, ← sum_const]
  calc _ ≤ ∑ γ ∈ G, ∏ i, exp (-((γ i).map weight).sum) := sum_le_sum fun γ m => by rw [← exp_sum]; simpa using h γ m
    _ ≤ ∏ i, ∑ l ∈ G.image (· i), exp (-(l.map weight).sum) := by
      rw [prod_univ_sum]; exact sum_le_sum_of_subset_of_nonneg (fun γ m => Fintype.mem_piFinset.2 fun i => mem_image_of_mem _ m) (by intros; positivity)
    _ ≤ ∏ _ : Fin r, 3 := by gcongr; exact sum_words (fun F => (sum_weight F).le) _
    _ = _ := by simp

end Maass.HardSubspace₂.SeparatingFlags₂.WordCount
