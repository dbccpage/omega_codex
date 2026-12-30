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

theorem valuation_near {I : Type} [HasLengths M] {Γ n} (v : Rough.Valuation 𝔸 M Γ ((1 + 2 * 2 ^ (d + 1)) * δ) n (I →₀ ℝ)) (zero : 0 ∈ Γ) (pos : 0 ≤ δ) {Z U : Products.GradedSubmodules M}
    (l : ∀ a ∈ ray 𝔸.h 0 (n + (d + 1)), submoduleKoszulLength 𝔸.cen 𝔸.h Z a ≤ δ ∧ ex (Z.1 a) (U.1 a) ≤ δ ∧ ex (U.1 a) (Z.1 a) ≤ δ) : v.Has 2 (v.u (GradedSubmodules.pow Unit U) 0 - v.u (GradedSubmodules.pow Unit Z) 0) := by
  have p : 0 ≤ 2 ^ (d + 1) * δ := by positivity
  have x (a) (m : a ∈ ray 𝔸.h 0 n) := abs_le.1 (abs_submoduleKoszulLength_sub_le_of_ray (a := a) 𝔸 (le_sup_left : Z ≤ Z ⊔ U) fun b k => (Rk.real_self_sup ..).trans_le (l b (ray_trans m le_rfl k)).2.2)
  have y (a) (m : a ∈ ray 𝔸.h 0 n) := abs_le.1 (abs_submoduleKoszulLength_sub_le_of_ray (a := a) 𝔸 (le_sup_right : U ≤ Z ⊔ U) fun b k => (Rk.real_sup_self ..).trans_le (l b (ray_trans m le_rfl k)).2.1)
  replace l (a) (m : a ∈ ray 𝔸.h 0 n) := l a (ray_mono (by omega) m)
  have key {V} (le : V ≤ Z ⊔ U) (k : ∀ a ∈ ray 𝔸.h 0 n, submoduleKoszulLength 𝔸.cen 𝔸.h V a ≤ (1 + 2 * 2 ^ (d + 1)) * δ ∧ ex ((Z ⊔ U).1 a) (V.1 a) ≤ δ) :
      v.Has 1 (v.u (GradedSubmodules.pow Unit V) 0 - v.u (GradedSubmodules.pow Unit (Z ⊔ U)) 0) := by
    have sub : GradedSubmodules.pow Unit V ≤ GradedSubmodules.pow Unit (Z ⊔ U) := fun a _ m i t => le a (m i t)
    have := v.compare (f := .ofHom (𝟙 (power M Unit))) (A := ⊥) (A' := ⊥) (Z := GradedSubmodules.pow Unit V) (Z' := GradedSubmodules.pow Unit (Z ⊔ U)) (x := 1) (.inl rfl) zero (by simpa) (by simp) (by simp)
    rw [add_zero, sub_sub_sub_cancel_right, one_mul] at this
    have step := Step.of_hom (Γ := ray 𝔸.h 0 n) (δ := (1 + 2 * 2 ^ (d + 1)) * δ) (𝟙 (power M Unit)) (U := ⊥) (V := ⊥) ⟨bot_le, bot_le⟩ ⟨(gc _).l_le le_rfl, (gc _).l_le sub⟩
      fun a m => ⟨(ex_mono le_rfl (le_sup_of_le_right (Submodule.map_id _).ge)).trans ((ex_power ..).trans_le (by rw [Fintype.card_unit]; push_cast; linarith only [(k a m).2, p])),
        (sub_nonpos.2 (dim_submodule_mono (sub a))).trans (by positivity)⟩
    refine this ⟨step.le, step.maps, fun a m => ?_, fun a m => ?_, step.coker, step.size⟩ <;> simp only [submoduleKoszulLength_bot, koszulDefect_pow, add_zero, Fintype.card_unit, Nat.cast_one, one_mul]
    exacts [⟨by positivity, (k a m).1⟩, ⟨by positivity, by linarith only [x a m, (l a m).1, p]⟩]
  convert v.add (key le_sup_right fun a m => ⟨by linarith only [x a m, y a m, (l a m).1], (Rk.real_sup_self ..).trans_le (l a m).2.1⟩)
    (v.smul (-1) (key le_sup_left fun a m => ⟨by linarith only [(l a m).1, p], (Rk.real_self_sup ..).trans_le (l a m).2.2⟩)) using 1
  exacts [by norm_num, by module]

end FormsAsCovers.Summit.Robustness.Unique
