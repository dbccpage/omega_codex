import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.ExactRegularisation.WongHallTheorem

noncomputable section
set_option linter.unusedSectionVars false
namespace FormsAsCovers.Summit.Robustness.Exact
open QuaternionForms Finset

theorem shrink_le {Z L L' : Type} [CompleteLattice L] [CompleteLattice L'] {f : L → ℝ} {A B : L' → ℝ} {k k' m m' : ℝ} (p : Z → L → L') (q : Z → L' → L) (S₀ : Finset Z)
    (mono : ∀ z, Monotone (p z)) (top : ∀ U, f U ≤ m) (bound : ∀ T, B T ∈ Set.Icc 0 m') (bot : B ⊥ ≤ A ⊥)
    (sup : ∀ z U T, A T - B T + f U ≤ A (p z U ⊔ T) - B (p z U ⊔ T) + f (U ⊓ q z T)) (socle : ∀ U, (∀ z ∈ S₀, U ≤ q z ⊥) → f U ≤ k)
    (grows : ∀ S : Finset Z, ∀ᶠ S' : Finset Z in .atTop, ∀ U, A (S.sup (p · U)) ≤ B (S'.sup (p · U)) + k') (U₀) : f U₀ ≤ k + #S₀ * k' := by
  classical
  have key {U τ} (near : ∀ V, f V ≤ f U + τ) {S} (sub : S₀ ⊆ S) : f U ≤ k + #S₀ * (A (S.sup (p · U)) - B (S.sup (p · U)) + #S * τ) := by
    have a (S : Finset Z) (T) : A T - B T ≤ A (S.sup (p · U) ⊔ T) - B (S.sup (p · U) ⊔ T) + #S * τ := by
      induction S using Finset.induction with
      | empty => simp
      | insert z S n ih => rw [sup_insert, card_insert_of_notMem n, sup_assoc]; push_cast; linarith [sup z U (S.sup (p · U) ⊔ T), near (U ⊓ q z (S.sup (p · U) ⊔ T))]
    have b (s) (sub : s ⊆ S) : ∃ V ≤ U, (∀ z ∈ s, V ≤ q z ⊥) ∧ f U ≤ f V + #s * (A (S.sup (p · U)) - B (S.sup (p · U)) + #S * τ) := by
      induction s using Finset.induction with
      | empty => exact ⟨U, by simp⟩
      | insert z s n ih =>
        rw [insert_subset_iff] at sub
        obtain ⟨V, l, h, e⟩ := ih sub.2
        refine ⟨V ⊓ q z ⊥, inf_le_left.trans l, (forall_mem_insert ..).2 ⟨inf_le_right, fun z m => inf_le_left.trans (h z m)⟩, ?_⟩
        have x := a S (p z V); have y := sup z V ⊥
        rw [sup_of_le_left ((mono z l).trans (le_sup (f := (p · U)) sub.1))] at x; rw [sup_bot_eq] at y
        rw [card_insert_of_notMem n]; push_cast; linarith
    obtain ⟨V, -, h, e⟩ := b S₀ sub
    linarith [socle V h]
  have chain (n : ℕ) : ∃ S, S₀ ⊆ S ∧ ∃ c : ℝ, ∀ {U τ}, (∀ V, f V ≤ f U + τ) → n * (f U - (k + #S₀ * k')) ≤ #S₀ * B (S.sup (p · U)) + c * τ := by
    induction n with
    | zero => exact ⟨S₀, subset_rfl, 0, fun _ => by simpa using mul_nonneg (#S₀).cast_nonneg (bound _).1⟩
    | succ n ih =>
      obtain ⟨S, sub, c, ih⟩ := ih
      obtain ⟨S', big, h⟩ := ((Filter.eventually_ge_atTop S₀).and (grows S)).exists
      exact ⟨S', big, c + #S₀ * #S, fun {U τ} near => by push_cast; linarith [ih near, key near sub, mul_le_mul_of_nonneg_left (h U) (#S₀).cast_nonneg]⟩
  by_contra! lt
  obtain ⟨n, big⟩ := exists_nat_gt ((#S₀ * m' + 1) / (f U₀ - (k + #S₀ * k')))
  obtain ⟨S, -, c, h⟩ := chain n
  obtain ⟨τ, pos, small⟩ := exists_pos_mul_lt one_pos c
  obtain ⟨U, l, near⟩ : ∃ U, f U₀ ≤ f U ∧ ∀ V, f V ≤ f U + τ := by
    obtain ⟨U, l⟩ := exists_lt_of_lt_ciSup (sub_lt_self (iSup f) pos)
    have b := le_ciSup (f := f) ⟨m, Set.forall_mem_range.2 top⟩
    obtain x | x := le_total (f U₀) (f U)
    exacts [⟨U, x, fun V => by linarith [b V]⟩, ⟨U₀, le_rfl, fun V => by linarith [b V]⟩]
  rw [div_lt_iff₀ (sub_pos.2 lt)] at big
  linarith [h near, mul_le_mul_of_nonneg_left l n.cast_nonneg, mul_le_mul_of_nonneg_left (bound (S.sup (p · U))).2 (#S₀).cast_nonneg]

open Submodule
variable {Λ V₀ V₁ W₀ W₁ α β κ Z : Type} [Ring Λ] (G : Gauge Λ) [AddCommGroup V₀] [Module Λ V₀] [AddCommGroup V₁] [Module Λ V₁] [AddCommGroup W₀] [Module Λ W₀]
  [AddCommGroup W₁] [Module Λ W₁] [Short V₀ G] [Short V₁ G] [Short W₀ G] [Short W₁ G] [Fintype α] [Fintype β] [Fintype κ]

def co (U : Submodule Λ V₀) : ℝ := ln G (⊤ : Submodule Λ V₀) - ln G U

theorem co_nonneg (U : Submodule Λ V₀) : 0 ≤ co G U := sub_nonneg.2 (length_mono_of_le G le_top)

theorem co_range (x : β → α → V₀ →ₗ[Λ] W₀) :
    co G (blk x).range = ln G (blk x).ker + Fintype.card β * ln G (⊤ : Submodule Λ W₀) - Fintype.card α * ln G (⊤ : Submodule Λ V₀) := by
  rw [co, ← length_top_pi_eq_card_mul, ← length_top_pi_eq_card_mul, ← submoduleLength_range_add_ker G (blk x)]; ring

theorem le_ker (x : β → α → V₀ →ₗ[Λ] W₀) {U T : Submodule Λ _} (l : ∀ j i, U ≤ T.comap (x j i)) : Fintype.card α * ln G U ≤ Fintype.card β * ln G T + ln G (blk x).ker := by
  rw [← length_pi_eq_card_mul₂, ← length_pi_eq_card_mul₂]
  exact (length_le_length_add_length_ker G (blk x) (U := pi .univ fun _ => U) (T := pi .univ fun _ => T) fun v m j _ => blk_apply x v j ▸ T.sum_mem fun i _ => l j i (m i trivial)).trans (add_le_add le_rfl (length_mono_of_le G inf_le_right))

variable (w₀ : κ → V₀ →ₗ[Λ] W₀) (w₁ : κ → V₁ →ₗ[Λ] W₁) (x₀ : β → α → V₀ →ₗ[Λ] W₀) (x₁ : β → α → V₁ →ₗ[Λ] W₁) (p : Z → V₀ →ₗ[Λ] V₁) (p' : Z → W₀ →ₗ[Λ] W₁) (S₀ : Finset Z)
  (comm : ∀ k z v, w₁ k (p z v) = p' z (w₀ k v))

theorem eventually_mem (t : β → α → Z → κ → Z) (S : Finset Z) : ∀ᶠ S' : Finset Z in .atTop, ∀ z ∈ S, ∀ j i k, t j i z k ∈ S' := by
  simp only [Filter.eventually_all_finset, Filter.eventually_all]
  exact fun z _ j i k => (Filter.eventually_ge_atTop {t j i z k}).mono fun _ => singleton_subset_iff.1

include comm

theorem shrink_sub (gen : ∀ j i z, ∃ t : κ → Z, ∀ v, x₁ j i (p z v) = ∑ k, w₁ k (p (t k) v)) (socle : ∀ j i v, (∀ z ∈ S₀, p z v = 0) → x₀ j i v = 0) (U : Submodule Λ V₀) :
    Fintype.card α * ln G U - Fintype.card β * ln G (⨆ k, U.map (w₀ k)) ≤ ln G (blk x₀).ker + #S₀ * ln G (blk x₁).ker := by
  have a0 := (Fintype.card α).cast_nonneg (α := ℝ); have b0 := (Fintype.card β).cast_nonneg (α := ℝ)
  choose t gen using gen
  refine shrink_le (f := fun U => Fintype.card α * ln G U - Fintype.card β * ln G (⨆ k, U.map (w₀ k))) (A := fun T => Fintype.card α * ln G T)
    (B := fun T => Fintype.card β * ln G (⨆ k, T.map (w₁ k))) (fun z => Submodule.map (p z)) (fun z => comap (p z)) S₀ (fun _ _ _ => map_mono)
    (fun U => (sub_le_self _ (mul_nonneg b0 (submoduleLength_nonneg ..))).trans (mul_le_mul_of_nonneg_left (length_mono_of_le G le_top) a0))
    (fun T => ⟨mul_nonneg b0 (submoduleLength_nonneg ..), mul_le_mul_of_nonneg_left (length_mono_of_le G le_top) b0⟩) (by simp) (fun z U T => ?_) (fun U h => ?_)
    (fun S => (eventually_mem t S).mono fun S' mem U => le_ker G x₁ fun j i => Finset.sup_le fun z m => map_le_iff_le_comap.2 fun v n => ?_) U
  · have a := submoduleLength_map_sup_add_inf_comap G (p' z) (⨆ k, U.map (w₀ k)) (⨆ k, T.map (w₁ k))
    have b : ⨆ k, (U.map (p z) ⊔ T).map (w₁ k) ≤ (⨆ k, U.map (w₀ k)).map (p' z) ⊔ ⨆ k, T.map (w₁ k) := by
      simp only [Submodule.map_sup, iSup_sup_eq, Submodule.map_iSup, ← map_comp, fun k => show w₁ k ∘ₗ p z = p' z ∘ₗ w₀ k from LinearMap.ext (comm k z), le_refl]
    have c : ⨆ k, (U ⊓ T.comap (p z)).map (w₀ k) ≤ (⨆ k, U.map (w₀ k)) ⊓ (⨆ k, T.map (w₁ k)).comap (p' z) :=
      iSup_le fun k => map_le_iff_le_comap.2 fun v m => ⟨mem_iSup_of_mem k ⟨v, m.1, rfl⟩, mem_iSup_of_mem k ⟨_, m.2, comm ..⟩⟩
    linear_combination (Fintype.card β : ℝ) * (length_mono_of_le G b + length_mono_of_le G c + a) - Fintype.card α * submoduleLength_map_sup_add_inf_comap G (p z) U T
  · have := le_ker G x₀ (U := U) (T := ⊥) fun j i v m => socle j i v fun z n => h z n m
    rw [submoduleLength_bot] at this; linarith [mul_nonneg b0 (submoduleLength_nonneg G (⨆ k, U.map (w₀ k)))]
  · rw [mem_comap, mem_comap, gen]
    exact sum_mem fun k _ => mem_iSup_of_mem k (Submodule.mem_map_of_mem (le_sup (f := fun z => U.map (p z)) (mem z m j i k) (Submodule.mem_map_of_mem n)))

theorem shrink_quot (gen : ∀ j i z, ∃ t : κ → Z, ∀ v, p' z (x₀ j i v) = ∑ k, p' (t k) (w₀ k v))
    (socle : ∀ j i v (T : Submodule Λ W₁), (∀ z ∈ S₀, ∀ u, p' z u ∈ T) → x₁ j i v ∈ T) (T : Submodule Λ W₁) :
    Fintype.card β * co G T - Fintype.card α * co G (⨅ k, T.comap (w₁ k)) ≤ co G (blk x₁).range + #S₀ * co G (blk x₀).range := by
  have a0 := (Fintype.card α).cast_nonneg (α := ℝ); have b0 := (Fintype.card β).cast_nonneg (α := ℝ)
  choose t gen using gen
  refine shrink_le (L := (Submodule Λ W₁)ᵒᵈ) (L' := (Submodule Λ W₀)ᵒᵈ) (f := fun T : Submodule Λ W₁ => Fintype.card β * co G T - Fintype.card α * co G (⨅ k, T.comap (w₁ k)))
    (A := fun T : Submodule Λ W₀ => Fintype.card β * co G T) (B := fun T : Submodule Λ W₀ => Fintype.card α * co G (⨅ k, T.comap (w₀ k))) (fun z => comap (p' z))
    (fun z => Submodule.map (p' z)) S₀ (fun _ _ _ l => comap_mono l)
    (fun U => (sub_le_self _ (mul_nonneg a0 (co_nonneg ..))).trans (mul_le_mul_of_nonneg_left (sub_le_self _ (submoduleLength_nonneg ..)) b0))
    (fun T => ⟨mul_nonneg a0 (co_nonneg ..), mul_le_mul_of_nonneg_left (sub_le_self _ (submoduleLength_nonneg ..)) a0⟩)
    (show _ * co G (⨅ k, comap (w₀ k) ⊤) ≤ _ * co G (⊤ : Submodule Λ W₀) by simp [co]) (fun z (U : Submodule Λ W₁) (T : Submodule Λ W₀) => ?_) (fun (U : Submodule Λ W₁) h => ?_)
    (fun S => (eventually_mem t S).mono fun S' mem (U : Submodule Λ W₁) => ?_) T
  · change _ ≤ _ * co G (U.comap (p' z) ⊓ T) - _ * co G (⨅ k, (U.comap (p' z) ⊓ T).comap (w₀ k)) + (_ * co G (U ⊔ T.map (p' z)) - _ * co G (⨅ k, (U ⊔ T.map (p' z)).comap (w₁ k)))
    rw [inf_comm, sup_comm]
    have a := submoduleLength_map_sup_add_inf_comap G (p z) (⨅ k, T.comap (w₀ k)) (⨅ k, U.comap (w₁ k))
    have b : (⨅ k, T.comap (w₀ k)).map (p z) ⊔ ⨅ k, U.comap (w₁ k) ≤ ⨅ k, (T.map (p' z) ⊔ U).comap (w₁ k) := le_iInf fun k =>
      sup_le (map_le_iff_le_comap.2 fun v m => mem_sup_left ⟨_, (mem_iInf _).1 m k, (comm ..).symm⟩) fun v m => mem_sup_right ((mem_iInf _).1 m k)
    have c : (⨅ k, T.comap (w₀ k)) ⊓ (⨅ k, U.comap (w₁ k)).comap (p z) ≤ ⨅ k, (T ⊓ U.comap (p' z)).comap (w₀ k) := fun v => by simp +contextual [comm]
    simp only [co]
    linear_combination (Fintype.card α : ℝ) * (length_mono_of_le G b + length_mono_of_le G c - a) + Fintype.card β * submoduleLength_map_sup_add_inf_comap G (p' z) T U
  · have := le_ker G x₁ (U := ⊤) (T := U) fun j i v _ => socle j i v U fun z n u => (show Submodule.map (p' z) ⊤ ≤ U from h z n) ⟨u, trivial, rfl⟩
    have := mul_nonneg a0 (co_nonneg G (⨅ k, U.comap (w₁ k)))
    rw [co_range]; simp only [co] at *; linarith
  · change _ * co G (S.inf fun z => U.comap (p' z)) ≤ _ * co G (⨅ k, (S'.inf fun z => U.comap (p' z)).comap (w₀ k)) + _
    have := le_ker G x₀ (U := ⨅ k, (S'.inf fun z => U.comap (p' z)).comap (w₀ k)) (T := S.inf fun z => U.comap (p' z)) fun j i v n => by
      simp only [mem_comap, mem_finsetInf, mem_iInf, gen] at n ⊢
      exact fun z m => sum_mem fun k _ => n k _ (mem z m j i k)
    rw [co_range]; simp only [co]; linarith

end FormsAsCovers.Summit.Robustness.Exact
