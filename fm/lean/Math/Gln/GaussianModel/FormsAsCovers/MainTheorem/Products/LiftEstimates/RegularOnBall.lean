import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.NearlyRegular.DirectSumPolynomials
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.NearlyRegular.KoszulComparison
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.LiftEstimates.SubspaceDistance

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Products.Rough

open CategoryTheory GaussianFoundations.Laurent QuaternionForms RamanujanBound Finset

section

variable {G B S K : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [OpField K] {k : ℕ}
  {M N : GrMod 𝒜 (ModuleCat.{0} Kᵐᵒᵖ)} {z : Fin k → Subring.center B} {a e : G} {U Z : GradedSubmodules M} {δ : ℝ}

def scalarDefect (x : Subring.center B) (v : G) (Z : GradedSubmodules M) (a : G) : ℝ := dm (Z.1 (a + v)) - dm (Z.1 a) + 2 * dm (M.act a (a + v) x).hom.ker

variable [HasLengths M]

theorem koszulDefect_le_sum_length (Z : GradedSubmodules M) (a) : submoduleKoszulLength z e Z a ≤ ∑ T : Finset (Fin k), dm (Z.1 (a + #T • e)) := by
  simpa using le_of_abs_le (abs_submoduleKoszulLength_sub_le_sum (z := z) (e := e) (bot_le (a := Z)) a)

theorem koszulDefect_le_add_of_subspaceDist_le (l : ∀ j ≤ k, subspaceDist (Z.1 (a + j • e)) (U.1 _) ≤ δ) : submoduleKoszulLength z e Z a ≤ submoduleKoszulLength z e U a + 2 ^ k * δ := by
  have x := le_of_abs_le (abs_submoduleKoszulLength_sub_le_sum (z := z) (e := e) (inf_le_left (a := Z) (b := U)) a)
  have y := neg_le_of_abs_le (abs_submoduleKoszulLength_sub_le_sum (z := z) (e := e) (inf_le_right (a := Z) (b := U)) a)
  have := sum_le_card_nsmul (univ : Finset (Finset (Fin k))) (fun T => ex (Z.1 (a + #T • e)) ((Z ⊓ U).1 _) + ex (U.1 (a + #T • e)) ((Z ⊓ U).1 _)) δ fun T _ => by
    refine le_trans (le_of_eq ?_) (l #T (card_finset_fin_le T))
    rw [subspaceDist, ex_eq _ (U.1 _), ex_eq _ (Z.1 _), GradedSubmodules.inf_apply, ex_of_le inf_le_left, ex_of_le inf_le_right, inf_comm]
  simp only [sum_add_distrib, card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at this
  linarith only [x, y, this]

theorem abs_koszulDefect_sub_le_sum_shiftDefect (deg : ∀ i, (z i).1 ∈ 𝒜 e) (x v) (Z : GradedSubmodules M) (a) : |submoduleKoszulLength z e Z (a + v) - submoduleKoszulLength z e Z a| ≤ ∑ T : Finset (Fin k), scalarDefect x v Z (a + #T • e) := by
  let f := (Shifted.central M v x).toHom
  have le : GradedSubmodules.map f Z ≤ twist Z v := by rintro a _ ⟨w, m, rfl⟩; exact GradedSubmodules.act_mem Z m _ x
  have each (a) : ex ((twist Z v).1 a) ((GradedSubmodules.map f Z).1 a) + dm ((Z ⊓ pre f ⊥).1 a) ≤ scalarDefect x v Z a := by
    have := dim_submodule_mono (inf_le_right (a := Z.1 a) (b := (f.app a).hom.ker))
    rw [ex_of_le (le a), map_apply, dim_map_eq_sub_dim_inf_ker]
    change _ + dm (Z.1 a ⊓ (f.app a).hom.ker) ≤ dm ((twist Z v).1 a) - dm (Z.1 a) + 2 * dm (f.app a).hom.ker
    linarith only [this]
  have near := abs_le.1 (abs_submoduleKoszulLength_sub_le_sum (z := z) (e := e) le a); have sum := sum_le_sum fun (T : Finset (Fin k)) (_ : T ∈ univ) => each (a + #T • e)
  rw [submoduleKoszulLength_twist] at near; rw [sum_add_distrib] at sum
  refine abs_le.2 ⟨?_, ?_⟩ <;> linarith only [near, sum, submoduleKoszulLength_map_two_of_three deg f Z a, koszulDefect_le_sum_length (z := z) (e := e) (Z ⊓ pre f ⊥) a]

theorem koszulDefect_single_le_shiftDefect (x v) (Z : GradedSubmodules M) (a) : submoduleKoszulLength (fun _ : Fin 1 => x) v Z a ≤ scalarDefect x v Z a := by
  suffices ∀ (r : Finset (Fin 1) → G) b c, r ∅ = b → r {0} = c → homol (Model.block M r r fun U T => (Koszul.coef (fun _ : Fin 1 => x) U T).1) (.pi .univ (Z.1 <| r ·)) ≤
      dm (Z.1 c) - dm (Z.1 b) + 2 * dm (M.act b c x).hom.ker by rw [submoduleKoszulLength, chains_zero]; exact this (a + #· • v) _ _ (by simp) (by simp)
  rintro r _ _ rfl rfl
  set D := Model.block M r r _
  have rank := (ex_mono (U := (Z.1 (r ∅)).map (M.act _ (r {0}) x).hom) (by
    rintro _ ⟨w, m, rfl⟩
    refine ⟨_, ⟨Pi.single ∅ w, Submodule.le_comap_single_pi (Z.1 <| r ·) m, rfl⟩, ?_⟩
    rw [LinearMap.proj_apply, Model.block_apply, Finset.sum_eq_single ∅] <;> simp +contextual [Koszul.coef, Koszul.sign]) (Submodule.map_bot _).le).trans
      (ex_map_le (.proj {0}) (.map D (.pi .univ (Z.1 <| r ·))) ⊥)
  have all := ex_pi (Z.1 <| r ·) fun _ => ⊥
  rw [Submodule.pi_univ_bot, Fintype.sum_eq_add ∅ {0} (by decide) (fun T h => absurd h (by revert T; decide))] at all
  unfold homol; linarith only [rank, all, dim_map_eq_sub_dim_inf_ker (M.act _ (r {0}) x).hom (Z.1 (r ∅)), dim_submodule_mono (inf_le_right (a := Z.1 (r ∅)) (b := (M.act _ (r {0}) x).hom.ker))]

theorem submoduleKoszulLength_le_of_retract (deg : ∀ i, (z i).1 ∈ 𝒜 e) (f : M ⟶ M) (h : ∀ j : ℕ, (∀ v ∈ Z.1 (a + j • e), f.app _ v ∈ U.1 _) ∧ ∀ v ∈ U.1 (a + j • e), v ∈ Z.1 _ ∧ f.app _ v = v) :
    submoduleKoszulLength z e U a ≤ submoduleKoszulLength z e Z a := by
  simp only [← tail_zero deg, tail, chains_zero]
  refine le_trans ?_ (ex_map_le (onChains f e a) ..)
  refine ex_mono (fun v m => ⟨v, ⟨fun T i => ((h _).2 _ (m.1 T i)).1, m.2⟩, funext fun T => ((h _).2 _ (m.1 T trivial)).2⟩) ?_
  rintro _ ⟨_, ⟨v, m, rfl⟩, rfl⟩; exact ⟨onChains f e a v, fun T i => (h _).1 _ (m T i), (onChains_diff f v).symm⟩

end

open FormsAsCovers.Summit.Transport
open Grand.Limit (Divisors IsConvex)

variable {P : Type} [Divisors P] {d k R N : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {M M' : Y.Mod H} {a c e h : Deg H} {δ ε : ℝ} {Z : GradedSubmodules M}

def IsFlat (Z : GradedSubmodules M) (h c : Deg H) (R : ℕ) (δ : ℝ) : Prop :=
  ∀ (𝔸 : Axes (Y.all.deg H) d) [Same (Y.all.axes H) 𝔸], IsConvex 𝔸.h.1 → IsConvex (h - 𝔸.h).1 → ∀ ⦃a⦄, Dom (Y.all.rich H) ((R : ℝ) • h) (a - c) → submoduleKoszulLength 𝔸.cen 𝔸.h Z a ≤ δ

theorem convex_self (h : Deg H) : IsConvex (h - h).1 := (sub_self h).symm ▸ (convex P).Convex.zero_mem

theorem dom_of_le {x : ℝ} (p : IsConvex e.1) (l : IsConvex (h - e).1) (m : |x| ≤ R) (eq : a = x • e := by module) : Dom (Y.all.rich H) ((R : ℝ) • h) a :=
  eq ▸ (Dom.of_abs (A := Y.all.rich H) p m).mono (convex_of (convex_smul l R.cast_nonneg) (smul_sub ..).symm)

namespace IsFlat

variable (f : IsFlat Z h c R δ)
include f

theorem mono (l : δ ≤ ε) : IsFlat Z h c R ε := fun 𝔸 _ p q _ m => (f 𝔸 p q m).trans l

theorem move (p : IsConvex h.1) (m : Dom (Y.all.rich H) ((k : ℝ) • h) (a - c)) (l : N + k ≤ R) : IsFlat Z h a N δ :=
  fun 𝔸 _ x y _ n => f 𝔸 x y (dom_trans p n m (mod_cast l))

theorem iso [HasLengths M] [HasLengths M'] (i : M ≅ M') : IsFlat (GradedSubmodules.map i.hom Z) h c R δ := fun 𝔸 _ p q _ m =>
  (koszulDefect_map_of_injective (z := 𝔸.cen) 𝔸.mem i.hom (fun a => ((GrMod.eval _ _ a).mapIso i).toLinearEquiv.injective) ..).trans_le (f 𝔸 p q m)

variable [HasLengths M]

theorem isNear (p : IsConvex e.1) (q : IsConvex (h - e).1) (l : N ≤ R) : IsNear (GradedSubmodules.mod Z) e (ray e c N) δ := isNear_iff.2 <| by
  rintro 𝔸 _ rfl _ ⟨j, m, rfl⟩; exact f 𝔸 p q (dom_of_le (x := j) p q (by norm_cast; omega))

theorem nonneg (am : IsAmple (Y.all.rich H) h) [NeZero d] : 0 ≤ δ := (f.isNear am.cv (convex_self h) le_rfl).nonneg am

theorem koszulLength_le_two_pow_mul [NeZero d] {z : Fin k → Subring.center (Y.all.Alg H)} (am : IsAmple (Y.all.rich H) h) (large : koszulPassCostBound 1 (d + 1) (d + 1) ≤ R) (deg : ∀ i, (z i).1 ∈ Y.all.deg H e)
    (p : IsConvex e.1) (l : IsConvex (h - (k + 2) • e).1) (nil : ∀ ⦃g : Deg H⦄, IsConvex (g - d • e - e).1 → ∀ y ∈ Y.all.deg H g, y ∈ Ideal.span (.range (z · |>.1))) :
    submoduleKoszulLength z e Z c ≤ 2 ^ koszulPassCostBound k (d + 1) (d + 1) * δ := by
  have δ0 := f.nonneg am
  obtain ⟨𝔸, _, cv, rfl⟩ : ∃ 𝔸, Same (Y.all.axes H) 𝔸 ∧ IsConvex 𝔸.h.1 ∧ (k + 2 : ℝ) • 𝔸.h = h :=
    have a := am.smul (show 0 < (k + 2 : ℝ)⁻¹ by positivity); ⟨a.axes, inferInstance, a.cv, smul_inv_smul₀ (by positivity) h⟩
  replace l : IsConvex (𝔸.h - e).1 := convex_of (convex_smul l (t := (k + 2)⁻¹) (by positivity)) (by match_scalars <;> field_simp)
  obtain ⟨N, hN⟩ : ∃ N, N = koszulPassCostBound k (d + 1) (d + 1) := ⟨_, rfl⟩
  have short : (N : ℝ) ≤ R * (k + 2) := by norm_cast; grw [← large, hN]; unfold koszulPassCostBound; generalize (d + 1) * _ + _ + 2 = x; nlinarith only [Nat.zero_le (k * x)]
  let β : Budget (Deg H) := ⟨fun n => {a | Dom (Y.all.rich H) ((N - n : ℝ) • 𝔸.h) (a - c)}, δ, fun _ _ l _ m => Dom.of_le (A := Y.all.rich H) cv m (by gcongr), δ0⟩
  have ok {s : Deg H} (p : IsConvex s.1) (l : IsConvex (𝔸.h - s).1) : β.Allows s := fun n a m =>
    ⟨dom_trans cv m (dom_of_le (R := 1) (x := 1) p l (by simp) rfl) (by push_cast; linarith only), dom_trans cv m (dom_of_le (R := 1) (x := -1) p l (by simp) rfl) (by push_cast; linarith only)⟩
  have := pass (M := GradedSubmodules.mod Z) (n := 0) (m := d + 1) deg (ok p l) (.replicate (d + 1) ⟨𝔸.cen, 𝔸.h, 𝔸.mem⟩) (List.forall_mem_replicate.2 (.inr
    ⟨le_rfl, ok cv (convex_self _), fun a m => (congrFun (submoduleKoszulLength_top_mod (z := 𝔸.cen) 𝔸.mem) a).trans_le ((f 𝔸 cv (convex_of (convex_nsmul cv (k + 1)))
      ((Dom.of_le (A := Y.all.rich H) (y := R * (k + 2)) cv m (by simpa)).congr (mul_smul ..) rfl)).trans (by simp [β]))⟩))
    (nil (convex_of (convex_nsmul l (d + 1)) (by rw [List.map_replicate, List.sum_replicate]; module)))
  rw [List.length_replicate, zero_add, submoduleKoszulLength_top_mod deg] at this
  exact this c (by simpa [β, hN] using Dom.zero (Y.all.rich H).nef.zero_mem)

end IsFlat

variable (d) in
theorem exists_flat [NeZero d] (R : ℕ) : ∃ N : ℕ, ∃ C ≥ (1 : ℝ), ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {H} {M : Y.Mod H} (𝔸) [Same (Y.all.axes H) 𝔸] {c : Deg H} {Z : GradedSubmodules M} {δ},
    IsSheaf M → IsAmple (Y.all.rich H) 𝔸.h → IsConvex (c - N • 𝔸.h).1 → (∀ a ∈ ray 𝔸.h c N, submoduleKoszulLength 𝔸.cen 𝔸.h Z a ≤ δ) → IsFlat Z 𝔸.h c R (C * δ) :=
  let ⟨N, _, C, one, h⟩ := exists_window d (R + 1)
  ⟨N, C, one, fun 𝔸 _ _ _ _ s am first near 𝔹 _ p q _ m => have := s.lengths
    isNear_iff.1 ((h 𝔸 s am first near (m.of_le am.nef (by simp))).1 p (convex_add q (convex_nsmul am.cv R))) 𝔹 rfl _ rfl⟩

end FormsAsCovers.Summit.Products.Rough
