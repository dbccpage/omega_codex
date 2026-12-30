import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.NearlyRegular.ChangeOfStep
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.LiftEstimates.SubspaceCopies

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Products.Rough

open CategoryTheory GaussianFoundations.Laurent QuaternionForms RamanujanBound Finset
open First (mat mat_apply)

variable {G B S B' S' K κ : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [Ring B'] [SetLike S' B']
  [AddSubgroupClass S' B'] {𝒜' : G → S'} [GradedRing 𝒜'] [OpField K] {k : ℕ} {M : GrMod 𝒜 (ModuleCat.{0} Kᵐᵒᵖ)} {N : GrMod 𝒜' (ModuleCat.{0} Kᵐᵒᵖ)}
  {z : Fin k → Subring.center B} {a b e : G} [Fintype κ]

theorem koszulDefect_eq_of_act_eq {z' : Fin k → Subring.center B'} {act p q r} (Z : GradedSubmodules (power (⟨N.obj, act, p, q, r⟩ : GrMod 𝒜 (ModuleCat.{0} Kᵐᵒᵖ)) κ)) (W : GradedSubmodules (power N κ)) (eq : W.1 = Z.1)
    (comm : ∀ i a (v : N.obj a), act a (a + e) (z i) v = N.act a (a + e) (z' i) v) : submoduleKoszulLength z' e W a = submoduleKoszulLength z e Z a := by
  have one : Whole.diff (power N κ) z' e a = Whole.diff (power (⟨N.obj, act, p, q, r⟩ : GrMod 𝒜 (ModuleCat.{0} Kᵐᵒᵖ)) κ) z e a := LinearMap.ext fun v => funext fun T =>
    (Whole.diff_apply ..).trans (.trans (sum_congr rfl fun i m => congrArg _ (by
      rw [show a + #T • e = a + #(T.erase i) • e + e by rw [← card_erase_add_one m]; module]; exact funext fun j => (comm i _ (v _ j)).symm))
        (Whole.diff_apply (M := power (⟨N.obj, act, p, q, r⟩ : GrMod 𝒜 (ModuleCat.{0} Kᵐᵒᵖ)) κ) ..).symm)
  rw [submoduleKoszulLength, submoduleKoszulLength, chains_zero, chains_zero, one, eq]

theorem length_map_pi_range_eq_mapRank {ι : Type} [Fintype ι] (V : ι → ModuleCat.{0} Kᵐᵒᵖ) (x : ∀ U T, V T ⟶ V U) (p : ∀ T, κ → κ → Module.End Kᵐᵒᵖ (V T)) (D : Module.End Kᵐᵒᵖ (∀ T, κ → V T))
    (eq : ∀ v U j, D v U j = ∑ T, x U T (v T j)) : dm ((Submodule.pi .univ fun T => (mat (p T)).range).map D) =
      Transport.mapRank (V := fun i : ι × κ => V i.1) (W := fun i : ι × κ => V i.1) fun j i => ModuleCat.ofHom (p i.1 j.2 i.2) ≫ x j.1 i.1 := by
  let f : (∀ T, κ → V T) →ₗ[Kᵐᵒᵖ] ∀ j : ι × κ, V j.1 := ⟨⟨fun v j => v j.1 j.2, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have : (Submodule.pi .univ fun T => (mat (p T)).range) = (LinearMap.piMap fun T => mat (p T)).range := SetLike.ext' (Set.range_piMap fun T => ⇑(mat (p T))).symm
  rw [this, ← length_map_of_injective (f := f) fun _ _ h => funext₂ fun T i => congrFun h (T, i), ← LinearMap.range_comp, ← LinearMap.range_comp]
  refine congrArg dm (.trans (congrArg _ (LinearMap.ext fun v => funext fun j => ?_))
    (LinearMap.range_comp_of_range_eq_top (f := f) _ (LinearMap.range_eq_top.2 fun v => ⟨fun T i => v (T, i), rfl⟩)))
  simp [f, eq, Fintype.sum_prod_type]

variable [HasLengths M]

theorem submoduleKoszulLength_eq_sum_dim_sub_mapRank {Z : GradedSubmodules (power M κ)} (p : ∀ T : Finset (Fin k), κ → κ → Module.End Kᵐᵒᵖ (M.obj (a + #T • e))) (l : ∀ T, Z.1 _ ≤ (mat (p T)).range)
    (null : ∀ T, ex (mat (p T)).range (Z.1 _) = 0) : submoduleKoszulLength z e Z a = ∑ T : Finset (Fin k), dm (Z.1 (a + #T • e)) -
      2 * Transport.mapRank (V := fun i : Finset (Fin k) × κ => M.obj (a + #i.1 • e)) (W := fun i : Finset (Fin k) × κ => M.obj (a + #i.1 • e))
        fun j i => ModuleCat.ofHom (p i.1 j.2 i.2) ≫ M.act _ (a + #j.1 • e) (Koszul.coef z j.1 i.1).1 := by
  rw [submoduleKoszulLength, homol, chains_zero]
  refine congrArg₂ (· - 2 * ·) (by rw [dm, ← Submodule.pi_univ_bot, ex_pi]) ?_
  have := (ex_map_le (Whole.diff (power M κ) z e a) (.pi .univ fun T => (mat (p T)).range) (.pi .univ fun T => Z.1 _)).trans ((ex_pi ..).trans (sum_eq_zero fun T _ => null T)).le
  replace this := this.antisymm (ex_nonneg ..)
  rw [ex_of_le (Submodule.map_mono (Submodule.pi_mono fun T _ => l T)), sub_eq_zero] at this
  exact this.symm.trans (length_map_pi_range_eq_mapRank (fun T : Finset (Fin k) => M.obj (a + #T • e)) (fun U T => M.act _ _ (Koszul.coef z U T).1) p (Whole.diff (power M κ) z e a)
    fun v U j => (congrFun (Summit.Model.block_apply (M := power M κ) ..) j).trans (Finset.sum_apply ..))

theorem ex_step {r} {𝔸 : Axes 𝒜 r} (Z : GradedSubmodules M) (e : a + 𝔸.h = b) {V : Submodule Kᵐᵒᵖ (M.obj a)} {W} (l : ∀ j, V ≤ Submodule.comap (M.act a b (𝔸.x j)).hom W) :
    ex (Z.1 b) W ≤ submoduleKoszulLength 𝔸.cen 𝔸.h Z (a - r • 𝔸.h) + (r + 1) * ex (Z.1 a) V := by
  have := top_le (z := 𝔸.cen) 𝔸.mem Z (a - r • 𝔸.h)
  rw [Nat.add_sub_cancel, succ_nsmul, ← add_assoc, sub_add_cancel, e] at this
  exact (this W).trans (add_le_add le_rfl ((sum_le_card_nsmul _ _ _ fun j _ => ex_mono le_rfl (l j)).trans (by simp)))

def closed (Z : GradedSubmodules M) : GradedSubmodules M := ⟨fun a => (Rk (A := K)).closure (Z.1 a), fun a b x => (Rk.closure_mono (Z.2 a b x)).trans (Rk.closure_comap ..).le⟩

theorem mem_of_eq {V : Type} [AddCommGroup V] [Module Kᵐᵒᵖ V] {W : Submodule Kᵐᵒᵖ V} {x y} (m : y ∈ W) (e : x = y) : x ∈ W := e ▸ m

theorem pass_one [Module ℝ G] {r δ} {𝔸 : Axes 𝒜 r} {A : Language.Rich 𝔸} (𝔹) [Transport.Same 𝔸 𝔹] (eq : 𝔹.h = e) (nef : e ∈ A.nef) (deg : ∀ i, (z i).1 ∈ 𝒜 e) {Z : GradedSubmodules M}
    (pos : 0 ≤ δ) (l : ∀ b ∈ around e a (koszulPassCostBound (r + 1) k (r + 1)), submoduleKoszulLength z e Z b ≤ δ) : submoduleKoszulLength 𝔹.cen e Z a ≤ 2 ^ koszulPassCostBound (r + 1) k (r + 1) * δ := by
  subst eq
  have main := pass (M := GradedSubmodules.mod Z) (β := .rays {a} 𝔹.h (koszulPassCostBound (r + 1) k (r + 1)) pos) (x := 𝔹.cen) (m := k) (n := 0) 𝔹.mem Budget.allows_rays
    (.replicate (r + 1) ⟨z, _, deg⟩) (List.forall_mem_replicate.2 (.inr ⟨le_rfl, Budget.allows_rays, ?_⟩)) (fun y => Transport.mem_span nef (by simp)) a ⟨a, rfl, 0, by simp, by simp⟩
  · rwa [submoduleKoszulLength_top_mod (z := 𝔹.cen) 𝔹.mem, List.length_replicate, zero_add] at main
  rintro _ ⟨_, rfl, j, _, rfl⟩
  rw [pow_zero, one_mul, submoduleKoszulLength_top_mod deg]; exact l _ ⟨j, abs_le.2 (by omega), rfl⟩

omit [HasLengths M] in
theorem gen_le {V : Submodule Kᵐᵒᵖ (M.obj a)} {Z : GradedSubmodules M} : GradedSubmodules.gen V ≤ Z ↔ V ≤ Z.1 a :=
  ⟨fun l v m => l a (Submodule.mem_iSup_of_mem 1 (Submodule.mem_iSup_of_mem (by simpa using SetLike.one_mem_graded 𝒜) ⟨v, m, by simp⟩)),
    fun l b => iSup₂_le fun x _ => Submodule.map_le_iff_le_comap.2 (l.trans (Z.2 a b x))⟩

omit [HasLengths M] in
theorem exists_inside (Γ : Set G) (V : ∀ a, Submodule Kᵐᵒᵖ (M.obj a)) :
    ∃ W : GradedSubmodules M, ∀ a ∈ Γ, (∀ b ∈ Γ, ∀ x ∈ 𝒜 (b - a), V a ≤ (V b).comap (M.act a b x).hom) → W.1 a = V a := by
  refine ⟨sSup {W | ∀ b ∈ Γ, W.1 b ≤ V b}, fun a p l => le_antisymm ?_ (gen_le.1 (le_sSup fun b q => iSup₂_le fun x m => Submodule.map_le_iff_le_comap.2 (l b q x m)))⟩
  rw [CompleteSublattice.coe_sSup, sSup_apply]; exact iSup_le fun ⟨_, _, m, e⟩ => e ▸ m a p

theorem map_gen {N : GrMod 𝒜 (ModuleCat.{0} Kᵐᵒᵖ)} [HasLengths N] (f : M ⟶ N) (V) : GradedSubmodules.map f (GradedSubmodules.gen (a := a) V) = GradedSubmodules.gen (V.map (f.app a).hom) :=
  eq_of_forall_ge_iff fun Z => by rw [(gc f).le_iff_le, gen_le, gen_le, Submodule.map_le_iff_le_comap]; rfl

theorem gen_le_iSup {V : Submodule Kᵐᵒᵖ (M.obj a)} {c} (deg : ∀ i, (z i).1 ∈ 𝒜 e) (eq : c + e = b) (nil : ∀ y ∈ 𝒜 (b - a), y ∈ Ideal.span (.range (z · |>.1))) :
    (GradedSubmodules.gen V).1 b ≤ ⨆ i, ((GradedSubmodules.gen V).1 c).map (M.act c b (z i)).hom := iSup₂_le fun y m => Submodule.map_le_iff_le_comap.2 fun v k => by
  obtain ⟨u, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 (nil y m)
  rw [Submodule.mem_comap, ← Whole.row_of (M := M) (M.act a b _ v), ← Whole.smul_of m (add_sub_cancel ..), sum_smul, map_sum]
  refine sum_mem fun i _ => Submodule.mem_iSup_of_mem i ?_
  rw [Subring.mem_center_iff.1 (z i).2, mul_smul, Whole.row_smul (deg i) eq]
  refine Submodule.mem_map_of_mem ?_
  induction u i using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | add _ _ p q => rw [add_smul, map_add]; exact add_mem p q
  | @homogeneous g x =>
    rw [Whole.row_smul x.2 (sub_add_cancel c g)]
    refine GradedSubmodules.act_mem _ ?_ ..
    generalize c - g = c
    rcases eq_or_ne a c with rfl | n
    exacts [by rw [Whole.row_of]; exact gen_le.1 le_rfl k, (DirectSum.of_eq_of_ne (β := (M.obj ·)) a c v n.symm : Whole.row M c (Whole.of M a v) = 0) ▸ zero_mem _]

end FormsAsCovers.Summit.Products.Rough
