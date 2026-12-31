import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankUniqueness.ModuleRelations

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Robustness.Unique
open CategoryTheory Limits QuaternionForms RamanujanBound RamanujanBound.Axes Finset Filter FormsAsCovers.Summit.Transport Products
open Products.Rough hiding rowLen
open Grand.Limit (Divisors IsConvex)
open GenericFibreTheory.Rational (Spaces)
open Values (spaces onSpaces len_spaces rank_onSpaces)
open scoped Classical

variable {P : Type} [Divisors P] {d N : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {𝔸 : Axes (Y.all.deg H) d} {F U V W : GrMod (Y.all.deg H) (Spaces Y.Cᵐᵒᵖ)}
  {M M' : Y.Mod H} {δ η x : ℝ}

theorem moduleClass_preimage_of_bijective [HasLengths M] [HasLengths M'] (f : M ⟶ M') (b : ∀ a, Function.Bijective (f.app a)) (Z : Products.GradedSubmodules M') : own (GradedSubmodules.mod (pre f Z)) = own (GradedSubmodules.mod Z) :=
  moduleClass_eq_of_bijective (inclusion (A := pre f Z) (Z := Z) f le_rfl) fun a => ⟨fun _ _ e => Subtype.ext ((b a).1 (congrArg Subtype.val e)),
    fun v : Z.1 a => ((b a).2 v.1).elim fun u e => ⟨⟨u, Set.mem_of_eq_of_mem (s := Z.1 a) (x := f.app a u) e v.2⟩, Subtype.ext e⟩⟩

def ownTwist (M : Y.Mod H) [HasLengths M] (g : Deg H) := own (M.twist g)

theorem moduleClass_twist_uncurry_pow [HasLengths M] {κ : Type} [Fintype κ] (n : ℕ) (Z : Products.GradedSubmodules (power M κ)) (o) :
    own (GradedSubmodules.mod (twist (GradedSubmodules.map (Rough.uncurry M (Fin n) κ) (GradedSubmodules.pow _ Z)) o)) = n • own (GradedSubmodules.mod (twist Z o)) := by
  refine .trans (.symm ?_) ((moduleClass_power (Fin n)).trans (by rw [Fintype.card_fin]))
  exact moduleClass_eq_of_bijective ⟨fun a => ModuleCat.ofHom ⟨⟨fun v => ⟨_, (v · |>.1), fun i _ => (v i).2, rfl⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩, fun _ _ _ => rfl⟩ fun a =>
    ⟨fun _ _ e => funext fun i => Subtype.ext (funext fun k => congrArg (·.1 (i, k)) e), fun ⟨_, v, m, e⟩ => ⟨fun i => ⟨v i, m i trivial⟩, Subtype.ext e⟩⟩

theorem moduleClass_twist_pow_unit [HasLengths M] (Z : Products.GradedSubmodules M) (o) : own (GradedSubmodules.mod (twist (GradedSubmodules.pow Unit Z) o)) = own ((GradedSubmodules.mod Z).twist o) :=
  moduleClass_eq_of_bijective ⟨fun a => ModuleCat.ofHom ⟨⟨fun v => ⟨v.1 (), v.2 () trivial⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩, fun _ _ _ => rfl⟩ fun _ =>
    ⟨fun _ _ e => Subtype.ext (funext fun _ => congrArg (·.1) e), fun v => ⟨⟨fun _ => v.1, fun _ _ => v.2⟩, rfl⟩⟩

theorem Under.fit_moduleClass_twist_of_defect_le [HasLengths M] {κ : Type} [Fintype κ] {Z : Products.GradedSubmodules (power M κ)} {o y} (u : Under F 1 (own (M.twist o))) (l : Fintype.card κ ≤ x)
    (f : ∀ n ≤ N, submoduleKoszulLength 𝔸.cen 𝔸.h Z (n • 𝔸.h + o) ≤ y) (s : N * y ≤ x * η) : (setting 𝔸 N F).Fit η x (own (GradedSubmodules.mod (twist Z o))) :=
  Under.fit_own_mod (M := (power M κ).twist o) ((moduleClass_power (M := M.twist o) κ).symm ▸ u.pow _ :) l (fun n m => submoduleKoszulLength_twist.trans_le (f n m)) s

end FormsAsCovers.Summit.Robustness.Unique
