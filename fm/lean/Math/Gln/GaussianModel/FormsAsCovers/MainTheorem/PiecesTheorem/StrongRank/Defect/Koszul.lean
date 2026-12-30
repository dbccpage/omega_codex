import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Defect.SmallValuation

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Strong.Defect

open Products (GradedSubmodules power Shifted)
open Products.Rough hiding Valuation Valued exists_carry exists_tiny
open CategoryTheory GaussianFoundations.Laurent QuaternionForms RamanujanBound Finset Filter
open Products.Spans (Slide)
open Robustness.Hodge (Idx delta)

variable {G B S K V : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [OpField K] {r c n : ℕ} {𝔸 : Axes 𝒜 r}
  {M : GrMod 𝒜 (ModuleCat.{0} Kᵐᵒᵖ)} [HasLengths M] {κ κ' : Type} [Fintype κ] [Fintype κ'] [AddCommGroup V] [Module ℝ V] {Γ : Set G} {δ x y : ℝ} {o : G}

variable (𝔸 M) in
def kos (p : ℕ) : power M (Idx r p) ⟶ (power M (Idx r (p + 1 : ℕ))).twist 𝔸.h := ⟨fun a => ModuleCat.ofHom (delta 𝔸 M p (p + 1 : ℕ) a (a + 𝔸.h)),
  fun _ _ x => ModuleCat.hom_ext (LinearMap.ext fun v => (Robustness.Hodge.times_delta (𝔸 := 𝔸) (M := M) (p := p) (q := (p + 1 : ℕ)) (s := x) rfl rfl v).symm)⟩

variable (𝔸) in
abbrev cyc (p : ℕ) (Z : GradedSubmodules M) := GradedSubmodules.pow (Idx r p) Z ⊓ pre (kos 𝔸 M p) ⊥

theorem pow_mono {X Y : GradedSubmodules M} (l : X ≤ Y) : GradedSubmodules.pow κ X ≤ GradedSubmodules.pow κ Y := fun a _ m i t => l a (m i t)

theorem kos_le (p) (Z : GradedSubmodules M) : GradedSubmodules.map (kos 𝔸 M p) (GradedSubmodules.pow _ Z) ≤ twist (cyc 𝔸 (p + 1) Z) 𝔸.h := (gc _).l_le fun a v m =>
  ⟨fun U _ => Set.mem_of_eq_of_mem (Robustness.Hodge.delta_apply v U) (sum_mem fun T _ => Z.2 a _ _ (m T trivial)),
    Robustness.Hodge.delta_delta (𝔸 := 𝔸) (M := M) (o := p) (p := (p + 1 : ℕ)) (q := (p + 1 + 1 : ℕ)) rfl rfl rfl rfl v⟩

theorem ex_cyc (Z : GradedSubmodules M) {p : ℕ} {q : ℤ} {a b c} (i : q + 1 = p) (e : b + 𝔸.h = c) (k : a + p • 𝔸.h = c) :
    ex ((cyc 𝔸 p Z).1 c) (((GradedSubmodules.pow (Idx r q) Z).1 b).map (delta 𝔸 M q p b c)) ≤ submoduleKoszulLength 𝔸.cen 𝔸.h Z a := by
  have comm p q a b v : delta 𝔸 M p q a b (v · |>.1) = (delta 𝔸 (GradedSubmodules.mod Z) p q a b v · |>.1) := funext fun _ => by
    rw [Robustness.Hodge.delta_apply, Robustness.Hodge.delta_apply]; erw [Submodule.coe_sum]; rfl
  refine le_trans (ex_mono (fun v m => ?_) ?_) ((ex_map_le ((Z.1 c).subtype.compLeft _) (delta 𝔸 (GradedSubmodules.mod Z) p (p + 1 : ℕ) c (c + 𝔸.h)).ker (delta 𝔸 (GradedSubmodules.mod Z) q p b c).range).trans ?_)
  · exact ⟨fun T => ⟨v T, m.1 T trivial⟩, funext fun U => Subtype.ext (congrFun ((comm p _ c (c + 𝔸.h) fun T => ⟨v T, m.1 T trivial⟩).symm.trans m.2) U), rfl⟩
  · rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩; exact ⟨_, fun T _ => (v T).2, comm ..⟩
  obtain _ | ⟨⟨U, _⟩⟩ := isEmpty_or_nonempty (Idx r p)
  · exact (Rk.real_eq_zero (Subsingleton.elim ..).le).trans_le (submoduleKoszulLength_nonneg 𝔸.mem ..)
  refine ENNReal.toReal_le_of_le_ofReal (submoduleKoszulLength_nonneg 𝔸.mem ..) ?_
  grw [← submoduleKoszulLength_top_mod (z := 𝔸.cen) 𝔸.mem, submoduleKoszulLength_top_eq_sum_homology, ← single_le_sum_of_canonicallyOrdered (i := p) (mem_range.2 (by have := card_finset_fin_le U; omega)), k, Robustness.Hodge.homol,
    Transport.Frame.gauge_eq, Robustness.Hodge.bounds_eq i e]; rfl

namespace Valuation
variable (v : Valuation 𝔸 M Γ δ c V) {A Z : GradedSubmodules (power M κ)} {X Y : GradedSubmodules M}

theorem hom {A' Z' : GradedSubmodules (power M κ')} (f : power M κ ⟶ power M κ') (m : o ∈ Γ) (le : A ≤ Z ∧ A' ≤ Z') (maps : A ≤ pre f A' ∧ Z ≤ pre f Z')
    (small : ∀ a ∈ around 𝔸.h o c, ex (Z'.1 a) ((A' ⊔ GradedSubmodules.map f Z).1 a) ≤ x * δ ∧ ex (Z.1 a) (A.1 a) - ex (Z'.1 a) (A'.1 a) ≤ x * δ) : v.Has x (v.u Z A o - v.u Z' A' o) := by
  simpa using v.compare (f := .ofHom f) m (by simpa) le (fun a => by rw [add_zero, Slide.ofHom_app]; exact ⟨(gc f).l_le maps.1 a, (gc f).l_le maps.2 a⟩)
    fun a => by rw [add_zero, Slide.ofHom_app]; exact small a

theorem iso {A' Z' : GradedSubmodules (power M κ')} (f : power M κ ⟶ power M κ') (m : o ∈ Γ) (top : Z' = A' ⊔ GradedSubmodules.map f Z) (bot : A = Z ⊓ pre f A') : v.Has 0 (v.u Z A o - v.u Z' A' o) := by
  subst top bot
  refine v.hom f m ⟨inf_le_left, le_sup_left⟩ ⟨inf_le_right, (gc f).le_u le_sup_right⟩ fun a _ => ?_
  rw [zero_mul, sub_nonpos]
  exact ⟨(Rk.real_eq_zero le_rfl).le, ((ex_of_le inf_le_left).trans ((Rk.real_self_sup ..).trans ((ex_map ..).trans (ex_eq ..))).symm).le⟩

theorem near {A' Z' : GradedSubmodules (power M κ)} (m : o ∈ Γ) (le : A ≤ Z) (le' : A' ≤ Z') (small : ∀ a ∈ around 𝔸.h o c,
    (ex (Z'.1 a) (Z.1 a) ≤ δ ∧ ex (A'.1 a) (A.1 a) ≤ δ) ∧ ex (Z.1 a) (Z'.1 a) ≤ δ ∧ ex (A.1 a) (A'.1 a) ≤ δ) : v.Has 2 (v.u Z A o - v.u Z' A' o) := by
  have key {A Z A' Z' : GradedSubmodules (power M κ)} (le : A ≤ Z) (le' : A' ≤ Z') (small : ∀ a ∈ around 𝔸.h o c, ex (Z'.1 a) (Z.1 a) ≤ δ ∧ ex (A'.1 a) (A.1 a) ≤ δ) :
      v.Has 1 (v.u Z A o - v.u (Z ⊔ Z') (A ⊔ A') o) := v.hom (𝟙 _) m ⟨le, sup_le_sup le le'⟩ ⟨le_sup_left (b := A'), le_sup_left (b := Z')⟩ fun a m => by
    rw [one_mul, sub_le_iff_le_add']
    exact ⟨(ex_mono le_rfl (le_sup_of_le_right (Submodule.map_id _).ge)).trans ((Rk.real_self_sup ..).trans_le (small a m).1),
      (ex_triangle _ ((A ⊔ A').1 a) _).trans (add_le_add (ex_mono le_sup_left le_rfl) ((Rk.real_self_sup ..).trans_le (small a m).2))⟩
  convert v.add (key le le' (small · · |>.1)) (v.smul (-1) (key le' le (small · · |>.2))) using 1
  exacts [by norm_num, by rw [sup_comm Z, sup_comm A]; module]

theorem many (m : o ∈ Γ) (le : X ≤ Y) (sound : IsSound 𝔸 v.ε (around 𝔸.h o c) δ Y X) :
    v.Has (Fintype.card κ) (v.u (GradedSubmodules.pow κ Y) (GradedSubmodules.pow κ X) o - (Fintype.card κ : ℝ) • v.u (GradedSubmodules.pow Unit Y) (GradedSubmodules.pow Unit X) o) := by
  let e := Fintype.equivFin κ
  have a := v.pow (Fintype.card κ) (x := 1) m (pow_mono (κ := Unit) le) fun a i => by
    rw [koszulDefect_pow, koszulDefect_pow, show ex ((GradedSubmodules.pow Unit Y).1 a) ((GradedSubmodules.pow Unit X).1 a) = _ from ex_power ..]; simpa using sound a i
  have b := v.iso (Z := copies _ (GradedSubmodules.pow Unit Y)) (A := copies _ (GradedSubmodules.pow Unit X)) (Z' := GradedSubmodules.pow κ Y) (A' := GradedSubmodules.pow κ X) (tuple fun k => entry (e k, ())) m
    (le_antisymm (le_sup_of_le_right fun a w h => ⟨_, ⟨fun i _ => w (e.symm i), fun _ _ _ _ => h _ trivial, rfl⟩, funext fun k => congrArg w (e.symm_apply_apply k)⟩)
      (sup_le (pow_mono le) (by rintro a _ ⟨_, ⟨w, h, rfl⟩, rfl⟩ k _; exact h _ trivial _ trivial)))
    (le_antisymm (le_inf ((gc _).monotone_l (pow_mono (pow_mono le))) (by rintro a _ ⟨w, h, rfl⟩ k _; exact h _ trivial _ trivial))
      fun a w h => ⟨fun i u => w (i, u), e.surjective.forall.2 fun k _ _ _ => h.2 k trivial, rfl⟩)
  convert v.add a (v.smul (-1) b) using 1
  exacts [by simp, by module]

set_option maxHeartbeats 800000 in
theorem earlier (mem : ∀ p ≤ r + 2, o + p • 𝔸.h ∈ Γ) (le : X ≤ Y) (sound : ∀ p ≤ r + 1, IsSound 𝔸 v.ε (around 𝔸.h (o + p • 𝔸.h) c) δ Y X) (δ0 : 0 ≤ δ) (y0 : 0 ≤ y)
    (later : ∀ p ≤ r, v.Has y (v.u (GradedSubmodules.pow Unit Y) (GradedSubmodules.pow Unit X) (o + (p + 1) • 𝔸.h))) :
    v.Has ((r + 2) * ((4 * r + 8 + y) * 2 ^ (r + 1) + 2)) (v.u (GradedSubmodules.pow Unit Y) (GradedSubmodules.pow Unit X) o) := by
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = 2 ^ (r + 1) := ⟨_, rfl⟩
  have b0 : 0 ≤ b := by rw [hb]; positivity
  have card (p : ℕ) : (Fintype.card (Idx r p) : ℝ) ≤ b := hb ▸ mod_cast le_of_eq_of_le (by simp [Idx]) (Nat.choose_le_two_pow (r + 1) p)
  have sum {f : Finset (Fin (r + 1)) → ℝ} (l : ∀ T, f T ≤ δ) : ∑ T, f T ≤ b * δ := by grw [l]; simp [hb]
  have rows {a} (m : a ∈ around 𝔸.h o c) p l := sound p l (a + p • 𝔸.h) (m.imp fun _ h => ⟨h.1, by rw [← h.2, add_right_comm]⟩)
  have flaws {Z : GradedSubmodules M} {a} (h : ∀ p ≤ r + 1, submoduleKoszulLength 𝔸.cen 𝔸.h Z (a + p • 𝔸.h) ≤ δ) p (l : p ≤ r + 1) :
      submoduleKoszulLength 𝔸.cen 𝔸.h (GradedSubmodules.pow (Idx r p) Z) (a + p • 𝔸.h) ≤ b * δ ∧ submoduleKoszulLength 𝔸.cen 𝔸.h (cyc 𝔸 p Z) (a + p • 𝔸.h) ≤ (2 * p + 1) * (b * δ) := by
    have whole p (l : p ≤ r + 1) : submoduleKoszulLength 𝔸.cen 𝔸.h (GradedSubmodules.pow (Idx r (p : ℕ)) Z) (a + p • 𝔸.h) ≤ b * δ := by grw [koszulDefect_pow, h p l, card]
    refine ⟨whole p l, ?_⟩
    induction p with
    | zero =>
      have : IsEmpty (Idx r (-1)) := ⟨fun U => by have := U.2; omega⟩
      simpa using le_of_abs_le ((abs_submoduleKoszulLength_sub_le_sum (z := 𝔸.cen) (e := 𝔸.h) (bot_le (a := cyc 𝔸 0 Z)) a).trans (sum fun T => le_trans (by rw [Subsingleton.elim ((GradedSubmodules.pow (Idx r (-1)) Z).1 _) ⊥, Submodule.map_bot]; rfl)
        ((ex_cyc Z (p := 0) (q := -1) (c := a + #T • 𝔸.h) rfl (sub_add_cancel ..) (by simp)).trans (h _ (card_finset_fin_le T)))))
    | succ p ih =>
      have near := le_of_abs_le ((abs_submoduleKoszulLength_sub_le_sum (z := 𝔸.cen) (e := 𝔸.h) (kos_le (𝔸 := 𝔸) p Z) (a + p • 𝔸.h)).trans (sum fun T =>
        (ex_cyc Z (p := p + 1) (q := p) (b := a + p • 𝔸.h + #T • 𝔸.h) rfl rfl (by module)).trans (h _ (card_finset_fin_le T))))
      rw [submoduleKoszulLength_twist, add_assoc, ← succ_nsmul] at near
      rw [Nat.cast_succ (R := ℝ)]; linarith only [near, (submoduleKoszulLength_map_two_of_three (z := 𝔸.cen) 𝔸.mem (kos 𝔸 M p) (GradedSubmodules.pow _ Z) (a + p • 𝔸.h)).2.2, ih (by omega), whole p (by omega)]
  let z (p : ℕ) := v.u (cyc 𝔸 p Y) (cyc 𝔸 p X) (o + p • 𝔸.h)
  have sub p : cyc 𝔸 p X ≤ cyc 𝔸 p Y := inf_le_inf_right _ (pow_mono le)
  have step p (l : p ≤ r + 1) : v.Has ((4 * r + 8) * b + 1) ((Fintype.card (Idx r p) : ℝ) • v.u (GradedSubmodules.pow Unit Y) (GradedSubmodules.pow Unit X) (o + p • 𝔸.h) - z p - z (p + 1)) := by
    have m := mem p (by omega)
    let d := kos 𝔸 M p; let T := GradedSubmodules.pow _ X ⊔ cyc 𝔸 p Y
    have top : T ≤ GradedSubmodules.pow _ Y := sup_le (pow_mono le) inf_le_left
    have image : GradedSubmodules.map d T = GradedSubmodules.map d (GradedSubmodules.pow _ X) := (gc d).l_sup.trans (sup_eq_left.2 (((gc d).l_le inf_le_right).trans bot_le))
    have ker : T ⊓ pre d ⊥ = cyc 𝔸 p Y := (inf_le_inf_right _ top).antisymm (le_inf le_sup_right inf_le_right)
    have good : IsSound 𝔸 v.ε (around 𝔸.h (o + p • 𝔸.h) c) ((4 * r + 7) * b * δ) (GradedSubmodules.pow (Idx r p) Y) (GradedSubmodules.pow _ X) ∧
        ∀ a ∈ around 𝔸.h (o + p • 𝔸.h) c, submoduleKoszulLength 𝔸.cen 𝔸.h T a ≤ (4 * r + 7) * b * δ := by
      refine forall₂_and.1 ?_
      rintro _ ⟨j, i, rfl⟩
      rw [add_right_comm]; specialize rows ⟨j, i, rfl⟩
      have y := flaws (rows · · |>.1.1) p l; have x := flaws (rows · · |>.1.2) p l
      have mid := (submoduleKoszulLength_map_two_of_three (z := 𝔸.cen) 𝔸.mem d T (o + j • 𝔸.h + p • 𝔸.h)).1
      grw [image, ker, (submoduleKoszulLength_map_two_of_three (z := 𝔸.cen) 𝔸.mem d ..).2.2, y.2, x.1, x.2, l] at mid
      have less : b * δ ≤ (4 * r + 7) * b * δ := by rw [← sub_nonneg]; ring_nf; positivity
      refine ⟨⟨⟨y.1.trans less, x.1.trans less⟩, (congrArg _ (ex_power ..)).trans_le ?_⟩, by push_cast at mid; linarith only [mid]⟩
      grw [mul_left_comm, (rows p l).2, card, less]
    have chain := v.chain m le_sup_left top good.1 fun a m => ⟨⟨(good.1 a m).1.1, good.2 a m⟩, (mul_le_mul_of_nonneg_left (ex_mono le_rfl le_sup_left) v.mem.1).trans (good.1 a m).2⟩
    have left := v.iso (Z := cyc 𝔸 p Y) (A := cyc 𝔸 p X) (Z' := T) (A' := GradedSubmodules.pow _ X) (𝟙 _) m (congrArg (GradedSubmodules.pow _ X ⊔ ·) (GradedSubmodules.ext fun _ => (Submodule.map_id _).symm))
      ((le_inf (sub p) inf_le_left).antisymm fun _ _ h => ⟨h.2, h.1.2⟩)
    have right := v.compare (f := slide d) (x := 1) m (by rw [add_assoc, ← succ_nsmul]; exact mem _ (by omega)) ⟨top, sub (p + 1)⟩
      (fun a => by rw [slide_app]; exact ⟨(image.trans_le (kos_le p X)) a, kos_le p Y a⟩) (by
        rintro _ ⟨j, i, e⟩
        have k Z := ex_cyc (𝔸 := 𝔸) (M := M) Z (p := p + 1) (q := p) (a := o + j • 𝔸.h + 0 • 𝔸.h) rfl rfl (show _ = _ + 𝔸.h from .trans (by module) (congrArg (· + 𝔸.h) e))
        replace rows := (rows ⟨j, i, rfl⟩ 0 (by omega)).1
        rw [slide_app, one_mul, sub_le_iff_le_add']
        refine ⟨(ex_mono le_rfl le_sup_right).trans ((k Y).trans rows.1), le_trans ?_ ((ex_triangle ..).trans (add_le_add (ex_mono (kos_le p Y _) le_rfl) ((k X).trans rows.2)))⟩
        refine le_of_le_of_eq (ex_mono le_rfl ?_) ((ex_of_le inf_le_left).trans ((ex_map ..).trans (ex_eq ..)).symm)
        rintro w ⟨h, u, i, e⟩
        exact Submodule.mem_sup.2 ⟨u, i, w - u, ⟨sub_mem h (pow_mono le _ i), (map_sub (d.app _).hom ..).trans (sub_eq_zero.2 e.symm)⟩, add_sub_cancel ..⟩)
    rw [add_assoc, ← succ_nsmul] at right
    refine (congrArg _ ?_).mp (v.mono (v.add (v.add chain right) (v.smul (-1) (v.add left (v.many (κ := Idx r p) m le (sound p l))))) (by simp only [abs_neg, abs_one]; linarith only [card p]))
    simp only [z, T]; module
  have down k p (e : p + k = r + 1) : v.Has (k * ((4 * r + 8 + y) * b + 2)) (z (p + 1)) := by
    induction k generalizing p with
    | zero =>
      have : IsEmpty (Idx r (p + 1 : ℕ)) := ⟨fun U => by have := U.2; have := card_finset_fin_le U.1; omega⟩
      simpa only [z, show cyc 𝔸 (p + 1) Y = cyc 𝔸 _ X from GradedSubmodules.ext fun _ => Subsingleton.elim .., v.self, Nat.cast_zero, zero_mul] using! v.zero
    | succ k ih =>
      refine (congrArg _ (by module)).mp (v.mono (v.add (v.smul (Fintype.card (Idx r (p + 1 : ℕ))) (later p (by omega))) (v.smul (-1) (v.add (step (p + 1) (by omega)) (ih (p + 1) (by omega))))) ?_)
      grw [abs_neg, abs_one, Nat.abs_cast, card]; push_cast; linarith only
  have : IsEmpty (Idx r (-1)) := ⟨fun U => by have := U.2; omega⟩
  have first := v.hom (x := 1) (𝟙 _) (mem 0 (by omega)) ⟨sub 0, le_refl (cyc 𝔸 0 Y)⟩ ⟨sub 0, le_rfl⟩ fun a m => by
    rw [one_mul]
    exact ⟨(Rk.real_eq_zero le_sup_left).trans_le δ0, (sub_le_self _ (ex_nonneg ..)).trans (le_trans (ex_mono le_rfl (by rw [Subsingleton.elim ((GradedSubmodules.pow (Idx r (-1)) Y).1 _) ⊥]; simp))
      ((ex_cyc Y (p := 0) (q := -1) (c := a) rfl (sub_add_cancel ..) (by simp)).trans (sound 0 (by omega) a m).1.1))⟩
  refine (congrArg _ ?_).mp (v.mono (v.add (v.add (step 0 (by omega)) first) (down _ 0 (zero_add _))) (by rw [← hb]; push_cast; linarith only [mul_nonneg y0 b0]))
  rw [show Fintype.card (Idx r (0 : ℕ)) = 1 by simp [Idx]]
  simp only [z, v.self, zero_smul, add_zero, Pi.zero_apply]; module
end Valuation

end FormsAsCovers.Summit.Strong.Defect
