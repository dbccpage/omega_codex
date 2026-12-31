import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.NearlyRegular.DirectSumPolynomials

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Products.Rough

open CategoryTheory Limits QuaternionForms RamanujanBound RamanujanBound.Axes Finset Filter FormsAsCovers.Summit.Transport
open Summit.Model (dim)
open Summit.Model.Over (Kernels)
open Transport.Frame (rowsOf irreg IsSharp)
open FormsAsCovers.Shear (tw)
open Grand.Limit (Divisors IsConvex)
open Spans (Slide)

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y Y' : X.Over} {H : (convex P).Convex} {M : Y.Mod H} {a c e g h : Deg H} {δ : ℝ}

variable [NeZero d]

structure IsClass (s : IsSheaf M) (T : Y.Cx H → Prop) : Prop where
  base (g : Deg H) (p : IsConvex g.1) : T (s.toSheaf.twist g p).cx
  twist (g : Deg H) {E} : T E → T ((tw _ _ g).obj E)
  cut {h g : Deg H} {C z σ A E B} : IsSharp (Y.all.rich H) h C z σ → IsExt A E B → σ.below (1 / 5) ((tw _ _ g).obj A) → σ.above (-(7 / 4)) ((tw _ _ g).obj B) → T E → T A ∧ T B

set_option maxHeartbeats 400000 in
variable (d) in
theorem exists_input (K : ℕ) : ∃ N ≥ K, ∃ C > (0 : ℝ), ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {H} {M : Y.Mod H} (𝔹) [Same (Y.all.axes H) 𝔹] {h c : Deg H}
    {Z : GradedSubmodules M} {δ} (s : IsSheaf M), IsAmple (Y.all.rich H) h → IsConvex (c - N • h).1 → IsNear (GradedSubmodules.mod Z) h (ray h c N) δ →
    ∃ (A E B : Y.Cx H) (e : M.twist c ⟶ rowsOf ((switch 𝔹).obj E)) (π : M.twist c ⟶ rowsOf ((switch 𝔹).obj B)), IsExt A E B ∧ (∀ T, IsClass s T → T A ∧ T B) ∧
      ∀ a, Dom (Y.all.rich H) ((K : ℝ) • h) a → (irreg E a = 0 ∧ cokerLen e a ≤ 0) ∧ (irreg A a ≤ C * δ ∧ irreg B a ≤ C * δ) ∧ cokerLen π a ≤ C * δ ∧
        ex (Z.1 (a + c)) (π.app a).hom.ker ≤ 0 ∧ ex (π.app a).hom.ker (Z.1 (a + c)) ≤ C * δ := by
  obtain ⟨a, big, near⟩ := exists_near d (2 * K)
  obtain ⟨b, o, n, two, -, w⟩ := Robustness.Ranks.exists_window d big
  obtain ⟨C, one, w⟩ := ((eventually_ge_atTop 1).and (w (constants d).C₀)).exists
  obtain ⟨q, D, D0, near⟩ := near b n C one
  obtain ⟨N, le, B, B1, spread⟩ := exists_window d (K + q + 1)
  refine ⟨N, by omega, D * B + 1, by positivity, fun {P _ X Y H M} 𝔹 _ h c Z δ s am first reg => ?_⟩
  have := s.lengths; have δ0 := reg.nonneg am
  obtain ⟨𝔸, _, rfl⟩ : ∃ 𝔸, Same (Y.all.axes H) 𝔸 ∧ 𝔸.h = h := ⟨am.axes, inferInstance, rfl⟩
  have p := convex_ray (n := 0) first am.cv mem_ray K
  let E := s.toSheaf.twist _ p
  replace w : Robustness.Ranks.IsWindow (Y.all.rich H) 𝔸.h a b n C ((sharp am).comap (tw _ _ (o • 𝔸.h))) := w ⟨Y.all.rich H, ⟨Y.Cᵐᵒᵖ⟩⟩ (Transport.Frame.moves Y H) (isSharp_sharp am)
  have band := (isSharp_sharp am).narrow (isFine_twist_of_two_le am (D := ∅) E nofun two).1
  obtain ⟨z⟩ := nonempty_spanned w ⟨band.1.mono, band.2.mono⟩ (GradedSubmodules.map (unit E) (twist Z _))
  have flaws {a} (m : Dom (Y.all.rich H) ((K : ℝ) • 𝔸.h) a) (j) (l : j ≤ q) : submoduleKoszulLength 𝔸.cen 𝔸.h (GradedSubmodules.map (unit E) (twist Z _)) (a + K • 𝔸.h + j • 𝔸.h) ≤ B * δ :=
    (koszulDefect_map_le_of_kerLen_eq_zero 𝔸 (fun n => (lens_unit E (convex_add m.plus (convex_nsmul am.cv (j + n)) (by module))).1) _).trans <| submoduleKoszulLength_twist.trans_le <|
      isNear_iff.1 ((spread 𝔸 s am first (isNear_iff.1 reg 𝔸 rfl) (dom_trans am.cv m (.refl (convex_smul am.cv j.cast_nonneg)) (by norm_cast; omega)
        (by module))).1 am.cv
        (convex_of (convex_nsmul am.cv (K + q)) (by module))) 𝔸 rfl _ rfl
  obtain ⟨e, π, all⟩ := z.exists_recentre (M := M) 𝔹 (add_sub_cancel (K • 𝔸.h) c)
  refine ⟨_, _, _, e, π, z.T.tri.isExt.map (tw _ _ (K • 𝔸.h)), fun T k => ?_, fun a m => ?_⟩
  · exact (k.cut (g := o • 𝔸.h) (isSharp_sharp am) z.T.tri.isExt z.T.below z.T.above (k.base _ p)).imp (k.twist _) (k.twist _)
  have cv : IsConvex (a + K • 𝔸.h).1 := convex_of m.plus
  exact all a _ _ (irregularity_sheafComplex_eq_zero E cv) (lens_unit E cv) ((near 𝔸 z w (fun _ => irregularity_sheafComplex_eq_zero E) (by
    simpa only [neg_add_cancel, zero_add] using flaws (a := -(K • 𝔸.h)) ((Dom.refl (convex_smul am.cv K.cast_nonneg)).neg.congr rfl (by module)))).2.2
    _ cv (convex_of m.minus (show (2 * K) • 𝔸.h - _ = _ by module)) (flaws m)) (by linarith only [δ0])

theorem Valuation.near {𝔸 : Axes (Y.all.deg H) d} [HasLengths M] {Γ n} (v : Valuation 𝔸 M Γ ((1 + 2 * 2 ^ (d + 1)) * δ) n (Deg H → ℝ)) (zero : 0 ∈ Γ) (pos : 0 ≤ δ) {Z U : GradedSubmodules M}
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

end FormsAsCovers.Summit.Products.Rough
