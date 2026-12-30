import Gln.GaussianModel.SteinbergRankThree.Lamination.Dimension.Module.Main
import Mathlib.Analysis.Convex.Function

namespace SteinbergRankThree.Lam

open GaussianFoundations Maass RankTwoForms Finset

variable {K : Lin} [Tensor K] [ValuedField K] {M : Type*} [AddCommGroup M] [Module (Bop K)ᵐᵒᵖ M] {ι κ : Type} [Fintype ι] [Fintype κ]

def deficit (c : κ → ι → ℝ) (b : ι → ℝ) : ℝ := ∑ p : κ × ι, max (c p.1 p.2 - b p.2) 0

theorem convexOn_deficit (c : κ → ι → ℝ) : ConvexOn ℝ .univ (deficit c) := by
  refine ⟨convex_univ, fun a _ b _ s t p q e => ?_⟩
  simp only [deficit, smul_eq_mul, mul_sum, ← sum_add_distrib, Pi.add_apply, Pi.smul_apply]
  refine sum_le_sum fun x _ => max_le ?_ (by positivity)
  grw [← le_max_left, ← le_max_left]; linear_combination -c x.1 x.2 * e

theorem dim_le_of_slabs {X : (ι → ℝ) → Submodule (Bop K)ᵐᵒᵖ M} (anti : Antitone X) (top : ∀ a, X a ≤ X 0) (fin : dim (X 0) ≠ ⊤) {c : κ → ι → ℝ} {N}
    (l : N ≤ X 0) (h : ∀ t (B : Finset (ι → ℝ)), (∀ b ∈ B, ∀ k, deficit c (c k ⊔ b) < t) → N ⊓ ⨆ b ∈ B, X b ≤ ⨆ (a) (_ : deficit c a < t), X a)
    {δ : ℝ} (p : 0 < δ) : dim N ≤ dim (⨆ k, X fun n => c k n - δ) := by
  classical
  set Y := ⨆ k, X fun n => c k n - δ
  let F t := ⨆ (a) (_ : deficit c a < t), X a
  have f {A t} (l : A ≤ F t) : dim A ≠ ⊤ := dim_ne_top_of_le fin (l.trans (iSup₂_le fun _ _ => top _))
  have drop (b : ι → ℝ) (k) (x : κ × ι) : max (c x.1 x.2 - (c k ⊔ b) x.2) 0 ≤ max (c x.1 x.2 - b x.2) 0 := by gcongr; exact le_max_right ..
  have step t : realModuleDim₂ (N ⊓ F (t + δ)) - realModuleDim₂ (N ⊓ F t) ≤ realModuleDim₂ (Y ⊓ F (t + δ)) - realModuleDim₂ (Y ⊓ F t) := by
    let B := ⨆ b : {b // deficit c b < t + δ ∧ ∀ k, deficit c (c k ⊔ b) < t}, X b
    have a : B ≤ F (t + δ) := iSup_le fun b => le_iSup₂_of_le b.1 b.2.1 le_rfl
    have b : F t ≤ B := iSup₂_le fun b m => le_iSup_of_le ⟨b, by linarith, fun k => (sum_le_sum fun x _ => drop b k x).trans_lt m⟩ le_rfl
    have d : F (t + δ) ≤ Y ⊓ F (t + δ) ⊔ B := iSup₂_le fun b m => by
      by_cases! e : ∃ k, ∀ n, c k n - δ ≤ b n
      · exact e.elim fun k e => le_sup_of_le_left (le_inf (le_iSup_of_le k (anti e)) (le_iSup₂_of_le b m le_rfl))
      refine le_sup_of_le_right (le_iSup_of_le ⟨b, m, fun k => ?_⟩ le_rfl)
      obtain ⟨n, e⟩ := e k
      have := single_le_sum (fun x _ => sub_nonneg.2 (drop b k x)) (mem_univ (k, n))
      rw [sum_sub_distrib, max_eq_right (a := c k n - (c k ⊔ b) n) (by simp)] at this
      unfold deficit at *; linarith [le_max_left (c k n - b n) 0]
    have e : N ⊓ F (t + δ) ⊓ B ≤ N ⊓ F t := fun x m => by
      obtain ⟨S, s⟩ := Submodule.mem_iSup_iff_exists_finset.1 m.2
      exact ⟨m.1.1, h t (S.image Subtype.val) (forall_mem_image.2 fun b _ => b.2.2) ⟨m.1.1, by rwa [iSup_finset_image]⟩⟩
    linarith [realModuleDim_sup_add_inf₂ (f (inf_le_right (a := N) (b := F (t + δ)))) (f a), realModuleDim_sup_add_inf₂ (f (inf_le_right (a := Y) (b := F (t + δ)))) (f a),
      realModuleDim_mono₂ (f inf_le_right) e, realModuleDim_mono₂ (f (sup_le inf_le_right a)) ((sup_le (inf_le_right (a := N)) a).trans d),
      realModuleDim_mono₂ (f (inf_le_right.trans a)) (le_inf (inf_le_inf_left Y (b.trans a)) (inf_le_right.trans b))]
  have all (m : ℕ) : realModuleDim₂ (N ⊓ F (m * δ)) ≤ realModuleDim₂ (Y ⊓ F (m * δ)) := by
    induction m with
    | zero => have n (a) : ¬deficit c a < 0 := not_lt.2 (by unfold deficit; positivity); simp [F, n]
    | succ m i => rw [Nat.cast_succ, add_one_mul]; linarith [step (m * δ)]
  obtain ⟨m, g⟩ := exists_nat_gt (deficit c 0 / δ)
  have e : N ≤ F (m * δ) := le_iSup₂_of_le 0 ((div_lt_iff₀ p).1 g) l
  have := all m
  rw [inf_eq_left.2 e] at this
  exact ((ENNReal.toReal_le_toReal (f e) (f inf_le_right)).1 this).trans (dim_mono inf_le_left)

end SteinbergRankThree.Lam
