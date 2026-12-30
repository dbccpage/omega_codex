import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.NearlyRegular.KoszulComparison
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Hodge.NearbyPolarisationRegularity
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Ranks.SubmoduleHull
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.StabilityConditions.Main

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Products.Rough

open CategoryTheory Limits GaussianFoundations.Laurent QuaternionForms RamanujanBound RamanujanBound.Axes Finset Submodule Transport GenericFibreTheory.Rational
open Transport.Frame (rowModuleFunctor rowsOf irreg)
open Robustness.Ranks (cohMap)
open Robustness.Hodge (Idx delta cycles bounds)
open Language.Thick (coh)
open FormsAsCovers.Shear (tw sec)

variable {G B S K : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [OpField K] {r : ℕ} {𝔸 𝔸' : Axes 𝒜 r}
  {M : GrMod 𝒜 (ModuleCat.{0} Kᵐᵒᵖ)} {a g : G} {p q : ℤ} {η : ℝ}

variable (𝔸 M) in
def weight (a : G) (p : ℤ) : (∀ T : Finset (Fin (r + 1)), M.obj (a + #T • 𝔸.h)) →ₗ[Kᵐᵒᵖ] Idx r p → M.obj (a + p • 𝔸.h) :=
  .pi fun T => (M.act _ _ 1).hom ∘ₗ .proj (φ := fun T : Finset (Fin (r + 1)) => M.obj (a + #T • 𝔸.h)) T.1

theorem weight_apply (v T) : weight 𝔸 M a p v T = M.act _ _ 1 (v T.1) := rfl

theorem act_cast {a b c : G} (e : a = b) (y v) : M.act b c y (M.act a b 1 v) = M.act a c y v := by subst e; simp

theorem cast_act {a b c : G} (e : b = c) (y v) : M.act b c 1 (M.act a b y v) = M.act a c y v := by subst e; simp

theorem weight_ext {v w} (e : ∀ p : Fin (r + 2), weight 𝔸 M a p v = weight 𝔸 M a p w) : v = w := funext fun T => by
  have := congrArg (M.act _ (a + #T • 𝔸.h) 1) (congrFun (e ⟨#T, Nat.lt_succ_of_le (card_finset_fin_le T)⟩) ⟨T, rfl⟩)
  rw [weight_apply, weight_apply, act_cast (by simp), act_cast (by simp)] at this; simpa using this

theorem exists_weights {ι : Type} {p : ι → ℤ} (i : Function.Injective p) (w : ∀ i, Idx r (p i) → M.obj (a + p i • 𝔸.h)) : ∃ v, ∀ i, weight 𝔸 M a (p i) v = w i := by
  have (T : Finset (Fin (r + 1))) : ∃ v : M.obj (a + #T • 𝔸.h), ∀ i e, M.act _ _ 1 v = w i ⟨T, e⟩ := by
    by_cases! h : ∃ j, #T = p j; swap; exact ⟨0, fun j e => (h j e).elim⟩
    obtain ⟨j, e⟩ := h
    refine ⟨M.act _ _ 1 (w j ⟨T, e⟩), fun k f => ?_⟩
    obtain rfl := i (e.symm.trans f)
    rw [act_cast (by simp [← e])]; simp
  choose v e using this
  exact ⟨v, fun i => funext fun T => e T.1 i T.2⟩

theorem weight_diff (e : p + 1 = q) (v) : weight 𝔸 M a q (Whole.diff M 𝔸.cen 𝔸.h a v) = delta 𝔸 M p q _ _ (weight 𝔸 M a p v) := by
  refine Eq.trans (funext fun T => ?_) (Robustness.Hodge.delta_part e (by rw [← e]; module) fun T => M.act _ _ 1 (v T)).symm
  rw [weight_apply, Whole.diff_apply, map_sum]
  refine (sum_congr rfl fun i m => ?_).trans (FormsAsCovers.Sheaf.kos_apply ..).symm
  rw [map_zsmul, cast_act (by simp [← T.2]), act_cast (by rw [← natCast_zsmul, show (#(T.1.erase i) : ℤ) = p by have := card_erase_add_one m; have := T.2; omega])]

variable (𝔸 M) in
theorem submoduleKoszulLength_top_eq_sum_homology [HasLengths M] (a) : .ofReal (submoduleKoszulLength 𝔸.cen 𝔸.h (⊤ : GradedSubmodules M) a) = ∑ p ∈ range (r + 2), Robustness.Hodge.homol 𝔸 M p (a + p • 𝔸.h) := by
  have top : chains (k := r + 1) 𝔸.h (⊤ : GradedSubmodules M) 0 a = ⊤ := chains_zero.trans (pi_top _)
  have cyc (p : ℤ) := Robustness.Hodge.cycles_eq (𝔸 := 𝔸) (M := M) (p := p) (b := a + p • 𝔸.h) (c := a + (p + 1) • 𝔸.h) rfl (by module)
  have bd (p : ℤ) := Robustness.Hodge.bounds_eq (𝔸 := 𝔸) (M := M) (b := a + p • 𝔸.h) (a := a + (p - 1) • 𝔸.h) (sub_add_cancel p 1) (by module)
  rw [← tail_zero 𝔸.mem, tail, top, top_inf_eq, Rk.ofReal_real, sum_range]
  simp only [← natCast_zsmul]
  simp only [Robustness.Hodge.homol, Transport.Frame.gauge_eq]
  refine .trans (.trans ?_ (Rk.comap_eq (f := .pi fun p : Fin (r + 2) => weight 𝔸 M a p) (fun w => (exists_weights (Nat.cast_injective.comp Fin.val_injective) w).imp fun _ => funext)
    (.pi .univ fun p => cycles 𝔸 M p _) (.pi .univ fun p => bounds 𝔸 M p _))) (Rk.pi ..)
  congr 1 <;> ext v <;> simp only [mem_comap, Submodule.mem_pi, Set.mem_univ, true_imp_iff, cyc, bd, LinearMap.pi_apply, LinearMap.mem_ker, ← weight_diff rfl]
  · refine ⟨fun h p => by rw [h, map_zero], fun h => weight_ext (Fin.cases (funext fun T => ?_) fun p => (h p.castSucc).trans (map_zero _).symm)⟩
    rw [weight_apply, Whole.diff_apply, sum_eq_zero fun i m => by simp [card_eq_zero.1 (Nat.cast_injective T.2)] at m]; rfl
  · refine ⟨fun ⟨w, _, e⟩ p => ⟨_, e ▸ (weight_diff (sub_add_cancel ..) w).symm⟩, fun h => ?_⟩
    choose w e using h
    obtain ⟨u, k⟩ := exists_weights (p := fun p : Fin (r + 2) => p - 1) (fun _ _ h => by simp only at h; omega) w
    exact ⟨u, trivial, weight_ext fun p => by rw [weight_diff (sub_add_cancel _ 1), k, e]⟩

variable {N N' : GrMod 𝒜 (Spaces Kᵐᵒᵖ)} {X Y Z : 𝔸.Mod Kᵐᵒᵖ}

instance : HasLengths ((rowModuleFunctor _ 𝒜).obj N) := fun a => ⟨(Frame.length_gradedPoints_obj N a).trans_ne ENNReal.ofReal_ne_top⟩

theorem length_top_rowModule (N : GrMod 𝒜 (Spaces Kᵐᵒᵖ)) (a) : dm (⊤ : Submodule Kᵐᵒᵖ (((rowModuleFunctor _ 𝒜).obj N).obj a)) = RamanujanBound.len (N.obj a) :=
  (congrArg ENNReal.toReal (Frame.length_gradedPoints_obj N a)).trans (ENNReal.toReal_ofReal (by simp))

theorem length_range_rowModule_map (f : N ⟶ N') (a) : dm (((rowModuleFunctor _ 𝒜).map f).app a).hom.range = RamanujanBound.rank (f.app a) :=
  (length_top_subtype _).symm.trans ((congrArg ENNReal.toReal (Frame.erank_points (f.app a))).trans (ENNReal.toReal_ofReal (by simp)))

theorem koszulDefect_top_rowModule : submoduleKoszulLength 𝔸.cen 𝔸.h (⊤ : GradedSubmodules ((rowModuleFunctor _ 𝒜).obj N)) a = Robustness.Ranks.koszulHomologyLength₃ 𝔸 N a :=
  (ENNReal.ofReal_eq_ofReal_iff (submoduleKoszulLength_nonneg 𝔸.mem ..) Robustness.Ranks.koszulHomologyLength_nonneg₂).1 ((submoduleKoszulLength_top_eq_sum_homology ..).trans (Robustness.Hodge.koszulHomologyLength_eq_sum_homology ..).symm)

theorem submoduleKoszulLength_rowsOf_le [Same 𝔸 𝔸'] (l : ∀ k < r + 2, irreg X (a + k • 𝔸'.h) ≤ η) : submoduleKoszulLength 𝔸'.cen 𝔸'.h (⊤ : GradedSubmodules (rowsOf X)) a ≤ 2 ^ (r + 1) * (r + 2) * η :=
  koszulDefect_top_rowModule.trans_le (Robustness.Ranks.defect_coh_le_of_irreg_le l)

theorem Budget.BoundedOnLevel.rows [Same 𝔸 𝔸'] {β : Budget G} {n} (l : β.BoundedOnLevel n (irreg X)) (ok : β.Allows 𝔸'.h) : β.BoundedOnLevel (n + 3 * (r + 1)) (submoduleKoszulLength 𝔸'.cen 𝔸'.h (⊤ : GradedSubmodules (rowsOf X))) :=
  fun a m => (submoduleKoszulLength_rowsOf_le fun k _ => l.boundedOnLevel_shift (n := n + (r + 1)) ok k (by omega) a (β.anti (by omega) m)).trans <| by
    have := β.nonneg
    grw [show (r + 2 : ℝ) ≤ 2 ^ (r + 1) from mod_cast Nat.lt_two_pow_self]; exact le_of_eq (by ring)

variable (𝔸 K) in
abbrev rows : 𝔸.Mod Kᵐᵒᵖ ⥤ GrMod 𝒜 (ModuleCat.{0} Kᵐᵒᵖ) := { obj := rowsOf, map f := (rowModuleFunctor _ 𝒜).map (cohMap f) }

instance : (rows K 𝔸).Additive := ⟨((rowModuleFunctor _ 𝒜).congr_map (Robustness.Ranks.cohMap_add ..)).trans (Functor.map_add _)⟩

theorem rows_tri {f : X ⟶ Y} {g : Y ⟶ Z} (t : IsTri f g) (a) : (∀ v, ((rows K 𝔸).map g).app a (((rows K 𝔸).map f).app a v) = 0) ∧
    dm (((rows K 𝔸).map f).app a).hom.ker ≤ irreg Z a ∧ ex (((rows K 𝔸).map g).app a).hom.ker (((rows K 𝔸).map f).app a).hom.range = 0 ∧
      ex ⊤ (((rows K 𝔸).map g).app a).hom.range ≤ irreg X a := by
  have z (v) : ((rows K 𝔸).map g).app a (((rows K 𝔸).map f).app a v) = 0 :=
    congr(($(((rows K 𝔸).map_comp f g).symm.trans (((rows K 𝔸).congr_map (show f ≫ g = 0 from t.zero)).trans (Functor.map_zero ..)))).app a v)
  have le (X : 𝔸.Mod Kᵐᵒᵖ) {j : ℤ} (n : j ≠ 0) : RamanujanBound.len ((coh j X).obj a) ≤ irreg X a := by
    have k J := le_hasSum (Robustness.Ranks.hasSum_side J X a) j fun _ _ => Set.indicator_nonneg (by simp) _
    obtain l | l := n.lt_or_gt
    exacts [((Set.indicator_of_mem (Set.mem_Iio.2 l) _).ge.trans (k _)).trans Robustness.Ranks.neg_le_irreg, 
      ((Set.indicator_of_mem (Set.mem_Ioi.2 l) _).ge.trans (k _)).trans Robustness.Ranks.pos_le_irreg]
  have := dim_range_eq_sub_dim_ker (((rows K 𝔸).map f).app a).hom; have := dim_range_eq_sub_dim_ker (((rows K 𝔸).map g).app a).hom
  have := length_range_rowModule_map (cohMap f) a; have := length_range_rowModule_map (cohMap g) a
  refine ⟨z, by linarith [length_top_rowModule (coh 0 X) a, Robustness.Ranks.ker_le t a, le Z (j := -1) (by simp)], ?_, ?_⟩
  · rw [ex_of_le (LinearMap.range_le_ker_iff.2 (LinearMap.ext z))]; linarith [length_top_rowModule (coh 0 Y) a, Robustness.Ranks.len_tri t a]
  · rw [ex_of_le le_top]; linarith [length_top_rowModule (coh 0 Z) a, Robustness.Ranks.coker_le t a, le X one_ne_zero]

open Hall.Angles.Regular (pow) in
theorem exists_summands {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasBinaryBiproducts D] (X : D) : ∀ n, ∃ (i : Fin n → (X ⟶ pow X n)) (p : Fin n → (pow X n ⟶ X)),
    (∀ j k, i j ≫ p k = if j = k then 𝟙 X else 0) ∧ ∑ j, p j ≫ i j = 𝟙 _
  | 0 => ⟨0, 0, by simp, (isZero_zero D).eq_of_src ..⟩
  | n + 1 => show ∃ (i : Fin (n + 1) → (X ⟶ pow X n ⊞ X)) (p : Fin (n + 1) → (pow X n ⊞ X ⟶ X)), (∀ j k, i j ≫ p k = if j = k then 𝟙 X else 0) ∧ ∑ j, p j ≫ i j = 𝟙 _ by
    obtain ⟨i, p, e, s⟩ := exists_summands X n
    refine ⟨Fin.cons biprod.inr (i · ≫ biprod.inl), Fin.cons biprod.snd (biprod.fst ≫ p ·), by simp [Fin.forall_fin_succ, e, eq_comm], ?_⟩
    rw [← biprod.total]
    simpa [-biprod.total, Fin.sum_univ_succ, Preadditive.sum_comp, Preadditive.comp_sum, add_comm (biprod.snd ≫ biprod.inr)] using congr((biprod.fst : pow X n ⊞ X ⟶ _) ≫ $s ≫ (biprod.inl : _ ⟶ pow X n ⊞ X))

end FormsAsCovers.Summit.Products.Rough
