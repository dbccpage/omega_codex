import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.NearlyRegular.HomologyLengths
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.FibreFiltration.TotalModuleExactness

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Products.Rough

open CategoryTheory GaussianFoundations.Laurent QuaternionForms RamanujanBound Finset Submodule
open Summit.Model (block block_apply)

variable {G B S K : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [OpField K] {k p : ℕ}
  {M N : GrMod 𝒜 (ModuleCat.{0} Kᵐᵒᵖ)} {z : Fin k → Subring.center B} {a e s : G} {Z Z' : GradedSubmodules M}

variable (M) in
abbrev HasLengths : Prop := ∀ a, Finite' K (M.obj a)

instance [HasLengths M] : HasLengths (M.twist s) := fun a => inferInstanceAs (Finite' K (M.obj (a + s)))

def chains (e : G) (Z : GradedSubmodules M) (p : ℕ) (a : G) : Submodule Kᵐᵒᵖ (∀ T : Finset (Fin k), M.obj (a + #T • e)) := .pi .univ fun T => if p ≤ #T then Z.1 _ else ⊥

theorem mem_chains {v} : v ∈ chains (k := k) e Z p a ↔ ∀ T, v T ∈ Z.1 _ ∧ (#T < p → v T = 0) := by
  simp only [chains, Submodule.mem_pi, Set.mem_univ, true_imp_iff]
  refine forall_congr' fun T => ?_
  split_ifs with l
  · simp [l.not_gt]
  · simp +contextual [not_le.1 l]

theorem chains_zero : chains (k := k) e Z 0 a = .pi .univ fun _ => Z.1 _ := by simp [chains]

variable (z) in
def submoduleKoszulLength (e : G) (Z : GradedSubmodules M) (a : G) : ℝ := homol (Whole.diff M z e a) (chains e Z 0 a)

variable (z) in
def tail (e : G) (Z : GradedSubmodules M) (p : ℕ) (a : G) : ℝ := ex (chains e Z p a ⊓ (Whole.diff M z e a).ker) ((chains e Z 0 a).map (Whole.diff M z e a))

theorem submoduleKoszulLength_twist : submoduleKoszulLength z e (twist Z s) a = submoduleKoszulLength z e Z (a + s) := by
  rw [submoduleKoszulLength, submoduleKoszulLength, chains_zero, chains_zero]
  exact congrArg (fun b : Finset (Fin k) → G => homol (block M b b fun U T => (Koszul.coef z U T).1) (.pi .univ fun T => Z.1 (b T)))
    (funext fun T => add_right_comm a (#T • e) s)

theorem diff_mem {v} (m : v ∈ chains e Z p a) : Whole.diff M z e a v ∈ chains e Z (p + 1) a := mem_chains.2 fun T => by
  rw [Whole.diff_apply]
  exact ⟨Submodule.sum_mem _ fun i _ => zsmul_mem (GradedSubmodules.act_mem Z (mem_chains.1 m _).1 ..) _, fun l => sum_eq_zero fun i n => by
    rw [(mem_chains.1 m _).2 (by have := card_erase_add_one n; omega)]; simp⟩

theorem chains_le : chains (k := k) e Z p a ≤ chains e Z 0 a := fun _ m => mem_chains.2 fun T => ⟨(mem_chains.1 m T).1, by simp⟩

theorem chains_mono (l : Z ≤ Z') : chains (k := k) e Z p a ≤ chains e Z' p a := fun _ m => mem_chains.2 fun T => (mem_chains.1 m T).imp_left (l _ ·)

theorem chains_last : chains (k := k) e Z (k + 1) a = ⊥ :=
  eq_bot_iff.2 fun _ m => funext fun T => (mem_chains.1 m T).2 (Nat.lt_succ_of_le (card_finset_fin_le T))

theorem tail_last : tail z e Z (k + 1) a = 0 := by simp [tail, chains_last, ex]

@[simp] theorem submoduleKoszulLength_bot : submoduleKoszulLength z e (⊥ : GradedSubmodules M) a = 0 := by simp [submoduleKoszulLength, homol, chains_zero, dm, ex]

abbrev onChains (f : M ⟶ N) (e a : G) : (∀ T : Finset (Fin k), M.obj (a + #T • e)) →ₗ[Kᵐᵒᵖ] ∀ T : Finset (Fin k), N.obj (a + #T • e) := .piMap fun _ => (f.app _).hom

theorem onChains_diff (f : M ⟶ N) (v) : onChains f e a (Whole.diff M z e a v) = Whole.diff N z e a (onChains f e a v) := funext fun T => by
  simp [hom_act]

theorem chains_map (f : M ⟶ N) : chains (k := k) e (GradedSubmodules.map f Z) p a = (chains e Z p a).map (onChains f e a) := by
  refine le_antisymm (fun v m => ?_) (map_le_iff_le_comap.2 fun v m => mem_chains.2 fun T => ⟨⟨_, (mem_chains.1 m T).1, rfl⟩, fun l => by simp [(mem_chains.1 m T).2 l]⟩)
  have (T : Finset (Fin k)) : ∃ w, (w ∈ Z.1 (a + #T • e) ∧ (#T < p → w = 0)) ∧ f.app _ w = v T := by
    obtain ⟨⟨w, n, e⟩, z⟩ := mem_chains.1 m T
    by_cases l : #T < p; exacts [⟨0, by simp [z l]⟩, ⟨w, ⟨n, (l · |>.elim)⟩, e⟩]
  choose w n e using this
  exact ⟨w, mem_chains.2 n, funext e⟩

theorem chains_ker (f : M ⟶ N) : chains (k := k) e (Z ⊓ pre f ⊥) p a = chains e Z p a ⊓ (onChains f e a).ker := by
  ext v; rw [Submodule.mem_inf, mem_chains, mem_chains, LinearMap.mem_ker, funext_iff, ← forall_and]
  exact forall_congr' fun T => and_right_comm

variable [HasLengths M]

theorem abs_submoduleKoszulLength_sub_le_sum (l : Z ≤ Z') (a) : |submoduleKoszulLength z e Z' a - submoduleKoszulLength z e Z a| ≤ ∑ T : Finset (Fin k), ex (Z'.1 (a + #T • e)) (Z.1 _) :=
  (homol_near (chains_mono l)).trans (by rw [chains_zero, chains_zero, ex_pi])

variable (deg : ∀ i, (z i).1 ∈ 𝒜 e)
include deg

theorem diff_diff (v) : Whole.diff M z e a (Whole.diff M z e a v) = 0 := funext fun T => Whole.of_injective <| by
  have := congrFun (Whole.d_of (M := M) deg (Whole.diff M z e a v)) T
  rw [← Whole.d_of deg, Koszul.d_d] at this; simpa only [Pi.zero_apply, map_zero] using this.symm

theorem tail_zero : tail z e Z 0 a = submoduleKoszulLength z e Z a := (homol_eq (diff_diff deg) fun _ m => chains_le (diff_mem m)).symm

theorem submoduleKoszulLength_nonneg (Z : GradedSubmodules M) (a) : 0 ≤ submoduleKoszulLength z e Z a := (ex_nonneg ..).trans (tail_zero deg).le

theorem submoduleKoszulLength_map_two_of_three [HasLengths N] (f : M ⟶ N) (Z a) : submoduleKoszulLength z e Z a ≤ submoduleKoszulLength z e (Z ⊓ pre f ⊥) a + submoduleKoszulLength z e (GradedSubmodules.map f Z) a ∧
    submoduleKoszulLength z e (Z ⊓ pre f ⊥) a ≤ submoduleKoszulLength z e Z a + submoduleKoszulLength z e (GradedSubmodules.map f Z) a ∧ submoduleKoszulLength z e (GradedSubmodules.map f Z) a ≤ submoduleKoszulLength z e Z a + submoduleKoszulLength z e (Z ⊓ pre f ⊥) a := by
  obtain ⟨c, _, _, _, _⟩ := homol_map (U := chains e Z 0 a) (diff_diff deg) (fun _ m => chains_le (diff_mem m)) _ (onChains_diff f)
  simp only [submoduleKoszulLength, chains_map, chains_ker]; refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem tail_map [HasLengths N] (f : M ⟶ N) (Z p a) : tail z e (GradedSubmodules.map f Z) p a ≤ tail z e (Z ⊓ pre f ⊥) (p + 1) a + submoduleKoszulLength z e Z a := by
  simp only [tail, chains_map, chains_ker]
  exact homol_tail (diff_diff deg) (fun _ m => chains_le (diff_mem m)) _ (onChains_diff f) chains_le fun _ => diff_mem

omit deg in
theorem tail_near (l : Z ≤ Z') (p a) : tail z e Z' p a ≤ tail z e Z p a + ∑ T : Finset (Fin k), ex (Z'.1 (a + #T • e)) (Z.1 _) := by
  rw [add_comm]
  refine (ex_triangle _ (chains e Z p a ⊓ (Whole.diff M z e a).ker) _).trans (add_le_add ((Rk.real_inf_inf ..).trans ?_) (ex_mono le_rfl (map_mono (chains_mono l))))
  rw [Rk.real_self, add_zero]
  refine (ex_pi ..).trans_le (sum_le_sum fun T _ => ?_)
  split <;> simp [ex]

theorem koszulDefect_map_of_injective [HasLengths N] (f : M ⟶ N) (i : ∀ a, Function.Injective (f.app a)) (Z a) : submoduleKoszulLength z e (GradedSubmodules.map f Z) a = submoduleKoszulLength z e Z a := by
  have := submoduleKoszulLength_map_two_of_three deg f Z a
  rw [show pre f ⊥ = ⊥ from GradedSubmodules.ext fun a => LinearMap.ker_eq_bot.2 (i a), inf_bot_eq, submoduleKoszulLength_bot] at this; linarith

theorem submoduleKoszulLength_top_mod : submoduleKoszulLength z e (⊤ : GradedSubmodules (GradedSubmodules.mod Z)) = submoduleKoszulLength z e Z := funext fun a =>
  (koszulDefect_map_of_injective deg (GradedSubmodules.incl Z) (fun _ => Subtype.val_injective) ⊤ a).symm.trans (congrArg (submoduleKoszulLength z e · a) (GradedSubmodules.ext fun _ => map_subtype_top _))

theorem socle_le (Z : GradedSubmodules M) (a) : dm (Z.1 a ⊓ ⨅ j, (M.act a (a + e) (z j)).hom.ker) ≤ submoduleKoszulLength z e Z a := by
  suffices ∀ b, a + #(∅ : Finset (Fin k)) • e = b → dm (Z.1 b ⊓ ⨅ j, (M.act b (a + e) (z j)).hom.ker) ≤ submoduleKoszulLength z e Z a from this a (by simp)
  rintro _ rfl
  rw [← tail_zero deg]
  refine le_trans (ex_mono ?_ (map_le_iff_le_comap.2 (map_le_iff_le_comap.2 fun v _ => ?_))) (ex_map_le (.proj (φ := fun T : Finset (Fin k) => M.obj (a + #T • e)) ∅) ..)
  swap; exact (Whole.diff_apply ..).trans sum_empty
  refine fun v ⟨m, n⟩ => ⟨Pi.single (∅ : Finset (Fin k)) v, ⟨mem_chains.2 fun T => ⟨?_, by simp⟩, funext fun T => (Whole.diff_apply ..).trans (sum_eq_zero fun i l => ?_)⟩,
    by rw [LinearMap.proj_apply, Pi.single_eq_same]⟩
  · rcases eq_or_ne T ∅ with rfl | h; exacts [by rwa [Pi.single_eq_same], by simp [h]]
  · have := card_erase_add_one l
    generalize T.erase i = U at this
    rcases eq_or_ne U ∅ with rfl | h; swap; simp [h]
    rw [Pi.single_eq_same, ← this, show a + (#(∅ : Finset (Fin k)) + 1) • e = a + e by simp]
    exact smul_eq_zero_of_right _ ((mem_iInf _).1 n i)

theorem top_le (Z : GradedSubmodules M) (a) (W : Submodule Kᵐᵒᵖ (M.obj (a + k • e))) :
    ex (Z.1 _) W ≤ submoduleKoszulLength z e Z a + ∑ j, ex (Z.1 (a + (k - 1) • e)) (W.comap (M.act _ _ (z j)).hom) := by
  suffices ∀ b, a + #(univ : Finset (Fin k)) • e = b → ∀ W, ex (Z.1 b) W ≤ submoduleKoszulLength z e Z a + ∑ j, ex (Z.1 (a + (k - 1) • e)) (W.comap (M.act _ _ (z j)).hom) from
    this _ (by simp) W
  rintro _ rfl W
  refine (ex_triangle _ (⨆ j, (Z.1 (a + #(univ.erase j) • e)).map (M.act _ _ (z j)).hom) _).trans
    (add_le_add ?_ ((ex_iSup_le ..).trans (sum_le_sum fun j _ => by rw [ex_map, show #(univ.erase j) = k - 1 by simp])))
  rw [← tail_zero deg]
  refine le_trans (ex_mono ?_ (map_le_iff_le_comap.2 (map_le_iff_le_comap.2 fun v m => ?_))) (ex_map_le (.proj univ) ..)
  · refine fun v m => ⟨Pi.single univ v, ⟨mem_chains.2 fun T => ⟨?_, by simp⟩, funext fun T => (Whole.diff_apply ..).trans (sum_eq_zero fun i l => ?_)⟩, Pi.single_eq_same ..⟩
    · rcases eq_or_ne T univ with rfl | h; exacts [by rwa [Pi.single_eq_same], by simp [h]]
    · rw [Pi.single_eq_of_ne fun h : T.erase i = univ => notMem_erase i T (h.ge (mem_univ i))]; simp
  · rw [mem_comap, mem_comap, LinearMap.proj_apply, Whole.diff_apply]
    exact Submodule.sum_mem _ fun j _ => zsmul_mem (mem_iSup_of_mem j (mem_map_of_mem (mem_chains.1 m _).1)) _

theorem exists_contract {v} (m : v ∈ chains e ⊤ p a ⊓ (Whole.diff M z e a).ker) (i) :
    ∃ w ∈ chains e ⊤ (p - 1) (a + e), Whole.diff M z e (a + e) w = fun T => M.act _ _ (z i) (v T) := by
  refine ⟨fun T => Whole.row M _ (Koszul.contract i (fun T => Whole.of M _ (v T)) T), mem_chains.2 fun T => ⟨trivial, fun l => ?_⟩, funext fun T => ?_⟩
  · simp [Koszul.contract, (mem_chains.1 m.1 (insert i T)).2 (by have := card_insert_le i T; omega)]
  · have := Koszul.d_contract z i (fun T => Whole.of M _ (v T)) T
    rw [Whole.d_of deg, show Whole.diff M z e a v = 0 from m.2] at this
    replace this := (add_eq_left.2 (by simp [Koszul.contract])).symm.trans this
    rw [← Whole.row_d deg, this, Subring.smul_def, Whole.row_smul (deg i) (add_right_comm a (#T • e) e), Whole.row_of]

end FormsAsCovers.Summit.Products.Rough
