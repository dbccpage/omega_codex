import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Defect.RegularSubquotients
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.Cells.KoszulHomologyBound

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace FormsAsCovers.Summit.Strong.Defect
open Products (GradedSubmodules)
open Products.Rough hiding Valuation Valued exists_carry exists_tiny
open CategoryTheory GaussianFoundations.Laurent QuaternionForms RamanujanBound
open Generic (Part koszul)
section
variable {G B S K : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [OpField K] {d : ℕ}
  {M : GrMod 𝒜 (ModuleCat.{0} Kᵐᵒᵖ)} (𝔸 : Axes 𝒜 d) {X Y : Part M} {a : G}

open Robustness.Hodge (delta) in
open Transport.Frame (gauge_eq) in
theorem koszul_window {W} (f : W ⟶ M) (h : ∀ j : ℤ, -1 ≤ j → j ≤ d + 2 → IsNull f (a + j • 𝔸.h)) : koszul 𝔸 W a = koszul 𝔸 M a := Finset.sum_congr rfl fun p few => by
  have x : IsNull f (a + p • 𝔸.h - 𝔸.h) := by convert h (p - 1) (by omega) (by simp at few; omega) using 1; module
  have y : IsNull f (a + p • 𝔸.h) := by simpa using h p (by omega) (by simp at few; omega)
  have z : IsNull f (a + p • 𝔸.h + 𝔸.h) := by convert h (p + 1) (by omega) (by simp at few; omega) using 1; module
  generalize a + p • 𝔸.h = b at x y z
  refine le_antisymm ?_ (by simpa using (Generic.Shadow.of (W := .univ) f).homol_le (𝔸 := 𝔸) (b := b) p trivial trivial trivial ((gauge_eq ..).trans z.1).le ((gauge_eq ..).trans y.2).le)
  have comm p q a b v : delta 𝔸 M p q a b (f.app a <| v ·) = (f.app b <| delta 𝔸 W p q a b v ·) := funext fun _ => by simp only [Robustness.Hodge.delta_apply, map_sum, hom_act]
  rw [Robustness.Hodge.homol, Robustness.Hodge.homol, gauge_eq, gauge_eq]
  let g := LinearMap.piMap fun _ : Robustness.Hodge.Idx d p => (f.app b).hom; let U := Robustness.Hodge.bounds 𝔸 W p b
  refine (Rk.triangle _ (U ⊔ g.ker) _).trans ((add_le_of_nonpos_right ((Rk.self_sup ..).trans_le ((Rk.anti_right bot_le).trans (null_pi fun _ => y).1.le))).trans ?_)
  rw [← Rk.map_map]
  refine (Rk.triangle _ (Robustness.Hodge.bounds 𝔸 M p b) _).trans ((add_le_of_nonpos_right ((Rk.range_left ..).trans_le ((Rk.anti_right ?_).trans (null_pi fun _ => x).2.le))).trans (Rk.mono_left ?_))
  · rintro _ ⟨v, rfl⟩; exact ⟨_, ⟨v, rfl⟩, (comm ..).symm⟩
  · rintro _ ⟨v, m, rfl⟩; exact (comm _ _ _ _ v).trans (by rw [show delta 𝔸 W p (p + 1) b (b + 𝔸.h) v = 0 from m]; exact funext fun _ => map_zero _)

theorem koszul_near {X' Y' : Part M} (x : X ≤ X') (y : Y ≤ Y') {n : ℕ} (one : 1 ≤ n) (h : ∀ t ≤ n + d + 2, letI a := t • 𝔸.h
    Rk (Y.row a ⊓ X'.row a) (X.row a) = 0 ∧ Rk (Y'.row a) (Y.row a ⊔ X'.row a) = 0) : koszul 𝔸 (Y.mod X) (n • 𝔸.h) = koszul 𝔸 (Y'.mod X') (n • 𝔸.h) := by
  refine koszul_window 𝔸 (GrMod.homMk (fun a => Generic.Part.step (𝟙 _) (y a) (x a)) fun _ _ s m => by
    rw [Generic.Part.act_mod m, Generic.Part.act_mod m]; exact Generic.Part.hom_ext fun _ _ => rfl) fun j lo hi => ?_
  obtain ⟨t, e⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ n + j by omega)
  rw [← natCast_zsmul, ← add_smul, e, natCast_zsmul]
  specialize h t (by omega)
  generalize t • 𝔸.h = a at h
  refine ⟨le_zero_iff.1 (((Rk.comap_le (Submodule.subtype _) ..).trans ((Rk.map_le (X.row a).mkQ ..).trans h.1.le)).trans' (Rk.mono ?_ ?_)),
    le_zero_iff.1 (((Rk.comap_le (Submodule.subtype _) ..).trans ((Rk.map_le (X'.row a).mkQ ..).trans h.2.le)).trans' (Rk.mono (fun v _ => v.2) ?_))⟩
  · rintro ⟨_, v, m, rfl⟩ z; exact ⟨v, ⟨m, (Submodule.Quotient.mk_eq_zero (X'.row a)).1 (congrArg Subtype.val z)⟩, rfl⟩
  · exact fun w m => Subtype.ext ((Submodule.mkQ_map_self _).le m)
  rw [Submodule.map_sup, Submodule.mkQ_map_self, sup_bot_eq]; exact fun w ⟨v, m, e⟩ => ⟨⟨_, v, m, rfl⟩, Subtype.ext e⟩

theorem koszul_sides (fin : ∀ a, elen (M.obj a) ≠ ⊤) (l : X ≤ Y) :
    koszul 𝔸 (Y.mod ⊥) a ≤ koszul 𝔸 (X.mod ⊥) a + koszul 𝔸 (Y.mod X) a ∧ koszul 𝔸 (X.mod ⊥) a ≤ koszul 𝔸 (Y.mod ⊥) a + koszul 𝔸 (Y.mod X) a := by
  have : HasLengths M := fun a => ⟨fin a⟩
  have row (Z : Part M) (a) : (forth (𝟙 M) Z).1 a = Z.row a := (forth_apply ..).trans (Submodule.map_id _)
  simp only [koszul_forth (𝔸 := 𝔸) (a := a) (f := 𝟙 M) _ fun _ _ => ⟨Rk.eq_zero le_rfl, Rk.eq_zero fun v _ => ⟨v, rfl⟩⟩]
  obtain ⟨x, y, l⟩ := And.intro (row X) (And.intro (row Y) (forth_mono (𝟙 M) l))
  generalize forth (𝟙 M) X = U, forth (𝟙 M) Y = V at x y l
  have : HasLengths (GradedSubmodules.quot U) := fun a => inferInstanceAs (Finite' K (_ ⧸ U.1 a))
  let g : Y.mod X ⟶ GradedSubmodules.step U V := GrMod.homMk (fun a => ModuleCat.ofHom ((Submodule.mapQ _ (U.1 a) .id (x a).ge).restrict fun _ ⟨v, i, e⟩ => ⟨v, (y a).ge i, e ▸ rfl⟩))
    fun _ _ s m => by rw [Generic.Part.act_mod m]; exact Generic.Part.hom_ext fun _ _ => rfl
  have null (a) : IsNull g a := by
    constructor <;> apply Rk.eq_zero
    · rintro ⟨_, v, _, rfl⟩ z; exact Subtype.ext ((Submodule.Quotient.mk_eq_zero _).2 ((x a).le ((Submodule.Quotient.mk_eq_zero (U.1 a)).1 (congrArg Subtype.val z))))
    rintro ⟨_, v, m, rfl⟩ -; exact ⟨⟨_, v, (y a).le m, rfl⟩, rfl⟩
  have k := submoduleKoszulLength_map_two_of_three (z := 𝔸.cen) 𝔸.mem (GradedSubmodules.proj U) V a
  rw [show pre (GradedSubmodules.proj U) ⊥ = U from GradedSubmodules.ext fun a => (U.1 a).ker_mkQ, inf_eq_right.2 l] at k
  rw [(koszul_eq (𝔸 := 𝔸) (a := a) g fun _ _ => null _).trans (submoduleKoszulLength_top_eq_sum_homology ..).symm, submoduleKoszulLength_top_mod (z := 𝔸.cen) 𝔸.mem]
  exact ⟨(ENNReal.ofReal_le_ofReal k.1).trans ENNReal.ofReal_add_le, (ENNReal.ofReal_le_ofReal k.2.1).trans ENNReal.ofReal_add_le⟩

end

variable {P K : Type} [OpField K] [Grand.Limit.Divisors P] {d : ℕ} [NeZero d] {𝕏 : Model P d} {𝕐 : 𝕏.Over} {H : (convex P).Convex} {M : GrMod (𝕐.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)}
  (𝔸 : Axes (𝕐.all.deg H) d) {X Y : Part M} {a : Deg H}

theorem koszul_regular (fin : ∀ a, elen (M.obj a) ≠ ⊤) (good : ∀ a : Deg H, Grand.Limit.IsConvex a.1 → (𝕐.all.axes H).Good M a) (same : Transport.Same (𝕐.all.axes H) 𝔸)
    (p : Grand.Limit.IsConvex 𝔸.h.1) (q : Grand.Limit.IsConvex a.1) (l : X ≤ Y) {δ} (x : koszul 𝔸 (Generic.Part.mod ⊤ X) a ≤ δ) (y : koszul 𝔸 (Y.mod X) a ≤ δ) :
    koszul 𝔸 (Y.mod ⊥) a ≤ δ + δ ∧ koszul 𝔸 (X.mod ⊥) a ≤ δ + δ := by
  have top : koszul 𝔸 ((⊤ : Part M).mod ⊥) a = 0 := by
    rw [koszul_eq (⊤ : Part M).incl fun _ _ => ⟨Rk.eq_zero (by rintro ⟨_, v, _, rfl⟩ (rfl : v = 0); rfl), Rk.eq_zero fun v _ => ⟨⟨_, v, trivial, rfl⟩, rfl⟩⟩]
    exact Finset.sum_eq_zero fun j _ => le_zero_iff.1 ((FormsAsCovers.Summit.Prime.homol_le (𝔹 := 𝔸) M a j).trans (Rk.eq_zero (LinearMap.exact_iff.1
      (Model.isExactAt_of_good (𝔸 := 𝔸) p (fun g c => Language.good_of_noZero same.1 same.2 (good g c)) q)).le).le)
  have : koszul 𝔸 (X.mod ⊥) a ≤ δ := (koszul_sides 𝔸 (Y := ⊤) fin fun _ => le_top).2.trans (by rwa [top, zero_add])
  exact ⟨(koszul_sides 𝔸 fin l).1.trans (add_le_add this y), le_add_right this⟩

end FormsAsCovers.Summit.Strong.Defect
