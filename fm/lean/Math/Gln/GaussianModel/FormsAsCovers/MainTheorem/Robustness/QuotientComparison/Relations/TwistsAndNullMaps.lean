import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Rays.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.ExactRegularisation.SheafQuotientRounding
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankComparison.FreeSheafConversion

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Values

open CategoryTheory QuaternionForms RamanujanBound Filter Transport Transport.Frame Set
open Grand.Limit (Divisors)
open Products.Rough (HasLengths ex dm)
open FormsAsCovers.Shear (tw)

variable {P : Type} [Divisors P] {d K : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {h : Deg H} {η : ℝ}

theorem dim_top_eq_of_off_eq_zero {R V W : Type} [GaussianFoundations.Laurent.OpField R] [AddCommGroup V] [Module Rᵐᵒᵖ V] [AddCommGroup W] [Module Rᵐᵒᵖ W] {u : V →ₗ[Rᵐᵒᵖ] W} (z : Exact.off Rk u = 0) :
    dm (⊤ : Submodule Rᵐᵒᵖ W) = dm (⊤ : Submodule Rᵐᵒᵖ V) := by
  obtain ⟨x, y⟩ := add_eq_zero.1 z
  have := Rk.range_add_ker u
  rw [x, add_zero] at this
  exact congrArg ENNReal.toReal (.trans (le_antisymm ((Rk.triangle _ u.range _).trans_eq (by rw [y, zero_add])) (Rk.mono_left le_top)) this)

theorem Linked.of_null [Fact (X.IsBig H)] {𝕋 : Summit.Near.EvenSiteBaseChange Y} {M M' : GrMod (Y.all.deg H) (ModuleCat.{0} 𝕋.base.Cᵐᵒᵖ)} {F : 𝕋.base.flat.Mod H} {S : Products.GradedSubmodules F}
    (k : Linked h K η M S) (u : M ⟶ M') (null : ∀ a, Exact.off Rk (u.app a).hom = 0) : Linked h K η M' S := by
  obtain ⟨A, Z, R, k⟩ := k
  have top : (Z.map u).image ⊤ = Z.image ⊤ := Z.image_map u ⊤
  have bot a : Rk.closure ((Z.map u).image ⊥ a) = Rk.closure (Z.image ⊥ a) := by
    rw [Z.image_map]
    exact le_antisymm (Rk.le_closure_iff.2 (le_zero_iff.1 ((Rk.closure_left ..).trans_le (Compare.rk_fwd.trans (le_self_add.trans_eq (null a)))))) (Rk.closure_mono (fwd_mono bot_le))
  have cl : A.cl ((Z.map u).image ⊥) = A.cl (Z.image ⊥) := funext fun a => by simp only [Space.cl, Space.plus, Weak.Action.plus, Weak.Action.under, bot]
  have len a (V) : ex V ((Z.map u).image ⊥ a) = ex V (Z.image ⊥ a) := congrArg ENNReal.toReal (by rw [← Rk.closure_right, bot, Rk.closure_right])
  refine ⟨A, Z.map u, R, fun n m => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _⟩ := k n m
  constructor <;> simp only [top, congrFun top, cl, len, dim_top_eq_of_off_eq_zero (null _)] <;> assumption

variable {M M' : Y.Mod H} [HasLengths M] {Q : Y.Cx H}

theorem isClose_of_near {S : Products.GradedSubmodules M} {π} (k : ∀ n ∈ Icc 1 K, Exact.IsNearAt (Q := Q) S π η (n • h)) : IsClose h K (4 * η) (Products.GradedSubmodules.quot S) Q := isClose_of π S fun n m => by
  obtain ⟨a, b, c, e⟩ := k n (by simpa using m)
  have pos := (Products.Rough.ex_nonneg ..).trans b
  have map (U) : dm (.map (π.app (n • h)).hom U) = ex U (π.app (n • h)).hom.ker := congrArg ENNReal.toReal (Rk.map_left ..)
  have all := map ⊤; have le := Products.Rough.ex_triangle ⊤ (π.app (n • h)).hom.ker (S.1 _)
  have size : dm (⊤ : Submodule Y.Cᵐᵒᵖ ((rowsOf Q).obj (n • h))) = len ((Language.Thick.coh 0 Q).obj (n • h)) :=
    (congrArg ENNReal.toReal (length_gradedPoints_obj (Language.Thick.coh 0 Q) (n • h))).trans (ENNReal.toReal_ofReal (RamanujanBound.len_nonneg _))
  rw [Submodule.map_top] at all; rw [Products.Rough.ex_of_le le_top] at b
  rw [map]
  exact ⟨by linarith only [b, c, e, pos, all, le, size], by linarith only [c, pos], by linarith only [a, pos]⟩

theorem IsClose.isClose_twist [HasLengths M'] {j N : ℕ} (k : IsClose h N η M Q) (l : K + j ≤ N) (e : M.twist (j • h) = M') : IsClose h K η M' ((tw _ _ (j • h)).obj Q) := by
  subst e
  obtain ⟨⟨T, u, v, k⟩, ⟨e⟩⟩ := And.intro k (Rate.Fast.rows_tw 0 (j • h) Q)
  refine ⟨T.twist (j • h), (GrMod.twistF _ _ (j • h)).map u, e.hom ≫ (GrMod.twistF _ _ (j • h)).map v, fun n m => ?_⟩
  replace k := k (n + j) (by rw [Finset.mem_Icc] at m ⊢; omega)
  rw [add_smul] at k
  have : IsIso (e.hom.app (n • h)) := ((GrMod.eval _ _ (n • h)).mapIso e).isIso_hom
  exact ⟨k.1, (isoError_iso_comp (e.hom.app (n • h)) _).trans_le k.2.1, (irreg_tw ..).trans_le k.2.2⟩

end FormsAsCovers.Summit.Robustness.Values
