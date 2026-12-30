import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.FirstSlices.KoszulRankOnRay
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.SubspaceLattice.RealLengths

noncomputable section

namespace FormsAsCovers.Summit.Products.First

open CategoryTheory GaussianFoundations.Laurent QuaternionForms RamanujanBound Finset Filter
open Summit.Model (block)

variable {ε : ℝ}

theorem growth_rows (e k : ℕ) (pos : 0 < ε) : ∀ᶠ j : ℕ in atTop, ∀ᶠ top : ℕ in atTop, ∀ {K : Type} [OpField K] (V : Graded Kᵐᵒᵖ e) [∀ n, Module.Finite Kᵐᵒᵖ (V.obj n)] {A},
    V.Keeps A → ∀ (I : Submodule Kᵐᵒᵖ (V.obj k)) (J : Submodule Kᵐᵒᵖ (V.obj j)),
      xs (V.gen top I) (V.gen top J ⊔ A top) / top ^ e ≤ xs (V.gen j I) (J ⊔ A j) / j ^ e + ε * xs I (A k) := by
  obtain ⟨n₁, h⟩ := exists_rank e k pos
  filter_upwards [eventually_ge_atTop n₁, eventually_gt_atTop k] with j a b
  filter_upwards [h j] with top h K _ V _ A keeps I J
  obtain ⟨u, -, early, late⟩ := h (G := Rk) ((V.keeps_gen J).sup keeps) Rk_finite I
  have := (late j a).trans (early le_rfl (Nat.add_sub_cancel' b.le) subset_rfl)
  rwa [← Graded.gen_eq (Nat.add_sub_cancel' b.le), Graded.gen_self, show V.gen k J = ⊥ from ite_eq_right b.not_ge, bot_sup_eq,
    ← le_div_iff₀ (pow_pos (mod_cast b.pos) e), sub_le_iff_le_add] at this

section

variable {G B S K : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [OpField K]
  {M : GrMod 𝒜 (ModuleCat.{0} Kᵐᵒᵖ)} {e k top : ℕ} {h : G} {z : Fin (e + 1) → Subring.center B} {a : ℕ → G}

theorem IsRay.keeps (ρ : IsRay 𝒜 a h z) (A : GradedSubmodules M) : (ρ.on M).Keeps fun _ => A.1 _ := fun _ _ _ _ _ _ => Submodule.map_le_iff_le_comap.2 (A.2 _ _ _)

theorem excess_top_bot_step (A Z : GradedSubmodules M) (g) : xs (⊤ : Submodule Kᵐᵒᵖ ((GradedSubmodules.step A Z).obj g)) ⊥ = xs (Z.1 g) (A.1 g) :=
  congrArg ENNReal.toReal ((Rk.top_bot_subtype _).trans ((Rk.map_bot ..).trans (congrArg _ (Submodule.ker_mkQ _))))

theorem abs_fault_le [∀ a, Module.Finite Kᵐᵒᵖ (M.obj a)] {κ : Type} [Fintype κ] (A Z : GradedSubmodules M) (b : κ → G) (Y : Submodule Kᵐᵒᵖ (∀ i, (GradedSubmodules.step A Z).obj (b i))) :
    |∑ i, xs (⊤ : Submodule Kᵐᵒᵖ ((GradedSubmodules.step A Z).obj (b i))) ⊥ - 2 * xs Y ⊥| ≤ ∑ i, xs (Z.1 (b i)) (A.1 _) := by
  have fin i : Rk (⊤ : Submodule Kᵐᵒᵖ ((GradedSubmodules.step A Z).obj (b i))) ⊥ ≠ ⊤ := (Rk.map_eq (Submodule.injective_subtype _) ..).symm.trans_ne (Rk_finite _ _)
  have l := ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun i _ => fin i) ((Rk.mono (X := Y) (Y := ⊥) (by simp) (by simp)).trans (Rk.pi (fun _ => ⊤) fun _ => ⊥).le)
  rw [ENNReal.toReal_sum fun i _ => fin i] at l
  simp only [← excess_top_bot_step A Z]; unfold xs
  exact abs_le.2 ⟨by linarith, by simp⟩

theorem IsRay.relLength_gen_of_isRay (ρ : IsRay 𝒜 a h z) (A Z : GradedSubmodules M) (l : k ≤ top) :
    xs ((ρ.on M).gen top (k := k) (Z.1 _)) (A.1 _) ≤ xs ((ρ.on (GradedSubmodules.step A Z)).gen top (k := k) ⊤) ⊥ := by
  refine le_of_eq (congrArg ENNReal.toReal ?_)
  rw [← Rk.map_eq (Submodule.injective_subtype _) _ ⊥, Submodule.map_bot]
  refine ((congrArg _ (Submodule.ker_mkQ _)).symm.trans (Rk.map_bot ..).symm).trans (congrArg (Rk · ⊥) ?_)
  simp only [Graded.gen_eq (Nat.add_sub_cancel' l), Graded.span, Finset.sup_eq_iSup, Submodule.map_iSup]
  refine iSup_congr fun α => iSup_congr fun _ => le_antisymm ?_ ?_
  · rintro _ ⟨_, ⟨v, m, rfl⟩, rfl⟩; exact ⟨_, ⟨⟨_, v, m, rfl⟩, trivial, rfl⟩, rfl⟩
  · rintro _ ⟨_, ⟨⟨_, v, m, rfl⟩, -, rfl⟩, rfl⟩; exact ⟨_, ⟨v, m, rfl⟩, rfl⟩

end

theorem fault_rows (e k : ℕ) (pos : 0 < ε) : ∃ n₁, ∀ T, ∀ᶠ top : ℕ in atTop, ∀ {G B S K : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B]
    {𝒜 : G → S} [GradedRing 𝒜] [OpField K] {M : GrMod 𝒜 (ModuleCat.{0} Kᵐᵒᵖ)} [∀ a, Module.Finite Kᵐᵒᵖ (M.obj a)] {a h} {z x : Fin (e + 1) → Subring.center B}
    (ρ : IsRay 𝒜 a h z) (A Z : GradedSubmodules M) {j p : ℕ} {b : Finset (Fin (e + 1)) → G}, n₁ ≤ j → k + (e + 1) * p ≤ j → j + (e + 1) * p ≤ T → (∀ i, x i = z i ^ p) →
    (∀ U, a (j + #U * p) = b U) → ∑ U : Finset (Fin (e + 1)), (xs ((ρ.on M).gen top (k := k) (Z.1 _)) (A.1 _) / top ^ e - ε * xs (Z.1 (a k)) (A.1 _)) * (j + #U * p : ℕ) ^ e ≤
      2 * xs (block (GradedSubmodules.step A Z) b b fun U T => (Koszul.coef x U T).1).range ⊥ := by
  refine (exists_rank e k pos).imp fun n₁ h T => ?_
  filter_upwards [h T, eventually_ge_atTop k] with top h c G B S K _ _ _ _ _ 𝒜 _ _ M _ a _ z x ρ A Z j p b l big small pow row
  obtain rfl := funext row
  obtain ⟨m, rfl⟩ := exists_add_of_le (le_self_add.trans big)
  have fin {g} (Y Y' : Submodule Kᵐᵒᵖ ((GradedSubmodules.step A Z).obj g)) : Rk Y Y' ≠ ⊤ := Rk.map_eq (Submodule.injective_subtype _) Y Y' ▸ Rk_finite _ _
  obtain ⟨u, q, early, late⟩ := h (G := Rk) (V := ρ.on (GradedSubmodules.step A Z)) (N := fun _ => ⊥) (fun _ _ _ _ _ _ => by simp) fin ⊤
  have rank := ENNReal.toReal_mono (ne_top_of_le_ne_top (b := Rk (.pi .univ fun _ => ⊤) (.pi .univ fun _ => ⊥))
    (by rw [Rk.pi]; exact ENNReal.sum_ne_top.2 fun _ _ => fin _ _) (Rk.mono (by simp) (by simp))) (ρ.le_koszul Rk (M := GradedSubmodules.step A Z) (k := k) (m := m) pow ⊤)
  rw [ENNReal.toReal_sum fun _ _ => fin _ _] at rank
  replace rank := (sum_le_sum fun U _ => early (A := leading p m U) (le_trans (by gcongr; simpa using card_le_univ U) small) (add_assoc ..).symm (filter_subset ..)).trans rank
  have count := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 (card_leading (e := e) (p := p) (m := m) (by omega))) q
  rw [Nat.cast_mul, Nat.cast_sum, Nat.cast_sum, mul_assoc, sum_mul, sum_mul] at count
  refine le_trans (sum_le_sum fun U _ => ?_) (count.trans (mul_le_mul_of_nonneg_left rank (by simp)))
  refine le_trans ?_ ((late (k + m + #U * p) (by omega)).trans_eq (by rw [add_assoc, Nat.add_sub_cancel_left]))
  rw [← excess_top_bot_step A Z]; unfold xs; gcongr (?_ / _ - _) * _; exact ρ.relLength_gen_of_isRay A Z c

end FormsAsCovers.Summit.Products.First
