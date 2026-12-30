import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Lifts.PolesAndSocle
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.CellProducts.ChangeOfValues

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Prime.Rays

open CategoryTheory RamanujanBound RamanujanBound.Axes Transport GenericFibreTheory.Rational Generic QuaternionForms Filter
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Rate.Fast (HasRows len_toSpaces)
open Transport.Frame (rowModuleFunctor gauge_eq)
open Robustness.Values (Bed Hall)

local notation "𝔤" => Grand.ParametrisedFamilies.gauge _
open Products.Rough (HasLengths Finite' ex dm convex_of convex_add convex_smul)
open Robustness.Values (convex_nsmul)

variable {P K : Type} [Divisors P] [GaussianFoundations.Laurent.OpField K] {d : ℕ} {𝕏 : Summit.Model P d} {𝕐 : 𝕏.Over} {H : (convex P).Convex} {Q : GrMod (𝕐.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)}
  {a b c g π π' : Deg H} {η δ m : ℝ} {𝔸 : Axes (𝕐.all.deg H) d}
  {L : Type} [GaussianFoundations.Laurent.OpField L] {V : GrMod (𝕐.all.deg H) (ModuleCat.{0} Lᵐᵒᵖ)} {X Y : Generic.Part Q} {X' Y' : Generic.Part V} {o : Deg H} {β : Type} [Fintype β]

variable (X Y X' Y' o) in
structure Moved : Prop where
  finite {a : Deg H} : IsConvex a.1 → elen ((Y.mod X).obj (a + o)) ≠ ⊤
  gap {a : Deg H} : IsConvex a.1 → Rk (Y'.row a) (X'.row a) = Rk (Y.row (a + o)) (X.row _)
  rank {α β : Type} [Fintype α] [Fintype β] {a : α → Deg H} {b : β → Deg H} {s} : (∀ i, IsConvex (a i).1) → (∀ j, IsConvex (b j).1) → (∀ i j, s i j ∈ 𝕐.all.deg H (b j - a i)) →
    Rk (Generic.matrix (Y'.mod X') a b s).range ⊥ = Rk (Generic.matrix (Y.mod X) (a · + o) (b · + o) s).range ⊥

theorem rank_column (s : β → 𝕐.all.Alg H) : Rk (Generic.matrix Q (fun _ : Unit => a) (fun _ => b) fun _ => s).range ⊥ = Rk ⊤ (⨅ j, (Q.act a b (s j)).hom.ker) := by
  rw [← Submodule.map_top, Rk.map_bot, ← Rk.comap_eq (f := LinearMap.proj (φ := fun _ : Unit => Q.obj a) ()) (LinearMap.proj_surjective _)]
  congr 1; ext; simp [Generic.matrix, funext_iff]

theorem rest_eq {A : ModuleCat.{0} Lᵐᵒᵖ} {B : ModuleCat.{0} Kᵐᵒᵖ} {S : Submodule Lᵐᵒᵖ A} {T : Submodule Kᵐᵒᵖ B} (e : elen A = elen B) (f : elen B ≠ ⊤) (k : Rk ⊤ S = Rk ⊤ T) : Rk S ⊥ = Rk T ⊥ := by
  simp only [elen_eq_top_bot, gauge_eq] at e f
  rw [← ENNReal.add_right_inj (ne_top_of_le_ne_top f (Rk.anti_right (bot_le (a := T)))), Rk.add_of_le le_top bot_le, ← k, Rk.add_of_le le_top bot_le, e]

namespace Moved
variable (k : Moved X Y X' Y' o) (p : IsConvex a.1) (q : IsConvex b.1)
include k p

theorem length_mod_obj_twist : elen ((Y'.mod X').obj a) = elen ((Y.mod X).obj (a + o)) := by rw [Generic.Part.elen_mod_obj, Generic.Part.elen_mod_obj, gauge_eq, gauge_eq, k.gap p]

include q

theorem corank {s : β → _} (m : ∀ j, s j ∈ 𝕐.all.deg H (b - a)) : Rk ⊤ (⨅ j, ((Y'.mod X').act a b (s j)).hom.ker) = Rk ⊤ (⨅ j, ((Y.mod X).act (a + o) (b + o) (s j)).hom.ker) := by
  rw [← rank_column, ← rank_column]; exact k.rank (fun _ => p) (fun _ => q) fun _ => m

theorem socle {s : β → _} (m : ∀ j, s j ∈ 𝕐.all.deg H (b - a)) : Rk (⨅ j, ((Y'.mod X').act a b (s j)).hom.ker) ⊥ = Rk (⨅ j, ((Y.mod X).act (a + o) (b + o) (s j)).hom.ker) ⊥ := by
  exact rest_eq (k.length_mod_obj_twist p) (k.finite p) (k.corank p q m)

theorem range {s} (m : s ∈ 𝕐.all.deg H (b - a)) : Rk ((Y'.mod X').act a b s).hom.range ⊥ = Rk ((Y.mod X).act (a + o) (b + o) s).hom.range ⊥ := by
  simpa only [← Submodule.map_top, Rk.map_bot, iInf_const] using k.corank p q fun _ : Unit => m

theorem clear (l : Clear (Y.mod X) (a + o) (b + o) η) : Clear (Y'.mod X') a b η := l.imp fun s ⟨m, l⟩ => by
  rw [add_sub_add_right_eq_sub] at m; exact ⟨m, (k.socle p q m).trans_le l⟩
end Moved

theorem error_le {A B : ModuleCat.{0} Kᵐᵒᵖ} (f : A ⟶ B) (fin : elen A ≠ ⊤) (pos : 0 ≤ δ) (x : Rk f.hom.ker ⊥ ≤ .ofReal δ) (y : (elen B).toReal - (elen A).toReal ≤ δ) : error f ≤ 3 * δ := by
  have : elen A ≤ erank f + .ofReal δ := by rw [elen_eq_top_bot, erank_gauge, gauge_eq, gauge_eq, ← Submodule.map_top, Rk.map_bot]; exact (Rk.triangle ..).trans (add_le_add le_rfl x)
  unfold error; linarith only [y, ENNReal.toReal_le_add this (ne_top_of_le_ne_top fin (imageLength_le_src f)) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal pos]

theorem rank_range_act_le_of_surjective {s} (m : s ∈ 𝕐.all.deg H (b - a)) (onto : Epi (Q.act a b s)) : Rk (Q.act b c (𝕐.all.of g 1)).hom.range ⊥ ≤ Rk (Q.act a (a + g) (𝕐.all.of g 1)).hom.range ⊥ := by
  refine le_trans (Rk.mono ?_ (Submodule.map_bot _).le) (Rk.map_le (Q.act (a + g) c s).hom ..)
  rintro _ ⟨v, rfl⟩
  obtain ⟨v, rfl⟩ := (ModuleCat.epi_iff_surjective _).1 onto v
  exact ⟨_, ⟨v, rfl⟩, (act_central (𝕐.all.cen g 1) (Tests.Filtration.of_mem g 1) m rfl v).symm⟩

theorem range_mod {s} (m : s ∈ 𝕐.all.deg H (b - a)) : Rk ((Y.mod X).act a b s).hom.range ⊥ = Rk ((Y.row a).map (Q.act a b s).hom) (X.row b) := by
  rw [← gauge_eq, ← gauge_eq, ← erank_gauge, Generic.Part.act_mod m, Generic.Part.erank_step]

theorem rank_many {s} (m : s ∈ 𝕐.all.deg H π) (onto : ∀ j : ℕ, Epi (Q.act (a + j • π) (a + (j + 1) • π) s)) (j : ℕ) (e : a + j • π = b) :
    Rk (Q.act b (b + g) (𝕐.all.of g 1)).hom.range ⊥ ≤ Rk (Q.act a (a + g) (𝕐.all.of g 1)).hom.range ⊥ := by
  subst e
  induction j with
  | zero => rw [zero_smul, add_zero]
  | succ j l => exact (rank_range_act_le_of_surjective (by convert m using 2; module) (onto j)).trans l

theorem Moved.image (k : Moved X Y X' Y' o) (p : IsConvex a.1) (q : IsConvex b.1) {s} (m : s ∈ 𝕐.all.deg H (b - a)) (e : b + o = c) :
    Rk ((Y'.mod X').act a b s).hom.range ⊥ = Rk ((Y.row (a + o)).map (Q.act (a + o) c s).hom) (X.row c) := by
  subst e; exact (k.range p q m).trans (range_mod (by rwa [add_sub_add_right_eq_sub]))

theorem casts_less {M κ n k} (c : Casts Q M κ g n η) (le : k ≤ n) (l : η ≤ δ) : Casts Q M κ g k δ :=
  have sub : window κ g k ⊆ window κ g n := fun _ => .imp fun _ => .imp_left (Finset.Icc_subset_Icc_right le ·)
  let ⟨f, small⟩ := c.near; ⟨fun m => c.finite (sub m), f.mono sub, fun j m => (small j (Finset.Icc_subset_Icc_right le m)).trans l⟩

theorem len_casts {M κ n k} (c : Casts Q ((rowModuleFunctor _ _).obj M) κ g n η) (i : k ∈ Finset.Icc 1 n) (pos : 0 ≤ m) (l : Rk (⊤ : Submodule Kᵐᵒᵖ (Q.obj (k • g))) ⊥ ≤ .ofReal m) :
    len (M.obj (k • g)) ≤ m + η := by
  obtain ⟨f, small⟩ := c.near
  specialize small k i
  rw [error, Transport.Frame.length_gradedPoints_obj, ENNReal.toReal_ofReal (len_nonneg _)] at small; rw [← gauge_eq, ← elen_eq_top_bot] at l
  linarith! only [small, ENNReal.toReal_le_of_le_ofReal pos l, ENNReal.toReal_mono (c.finite (rung i).2) (imageLength_le_src (f.app (rung i)))]

theorem isRank_units {ι : Type} {𝒰 : Ultrafilter ι} {𝕋 : ι → Summit.Near.EvenSiteBaseChange 𝕐} {h : ι → Deg H} {am : ∀ i, IsAmple (𝕐.all.rich H) (h i)} {n σ} (κ : ι → _)
    (k : Robustness.Ranks.IsRank 𝒰 (L := fun i => Robustness.Values.stage (𝕋 i) (am i) (bare 𝕐 H)) n σ) : Robustness.Ranks.IsRank 𝒰 (L := fun i => Robustness.Values.stage (𝕋 i) (am i) (κ i)) n σ :=
  have fit {M} (f : Robustness.Ranks.IsFit 𝒰 (L := fun i => Robustness.Values.stage (𝕋 i) (am i) (κ i)) n M) :
    Robustness.Ranks.IsFit 𝒰 (L := fun i => Robustness.Values.stage (𝕋 i) (am i) (bare 𝕐 H)) n M := f.imp fun _ l => l.mono fun _ l j m => ⟨(l j m).1, nofun⟩
  by
    obtain ⟨a, b, c⟩ := k
    constructor <;> intros <;> [apply a; apply b; apply c] <;> first | assumption | exact fit ‹_›

set_option maxHeartbeats 800000 in
theorem casts_onto {G B S R : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [Ring R] [BigLength R]
    {Q Z M : GrMod 𝒜 (ModuleCat.{0} R)} {X Y : Generic.Part Q} {κ : Robustness.Ranks.Kind 𝒜} {g : G} {n} (f : Shadow Q Z (window κ g n))
    (l : ∀ a, Function.Surjective (f.app a) ∧ X.row a = (f.app a).hom.ker ∧ Y.row a = ⊤) (k : Casts (Y.mod X) M κ g n η) : Casts Z M κ g n η := by
  have each (a : window κ g n) : ∃ e : (Y.mod X).obj a ≅ Z.obj a, ∀ v m, (e.inv).hom ((f.app a).hom v) = ⟨_, v, m, rfl⟩ := by
    let e := (LinearEquiv.ofTop ((Y.row a).map (X.row a).mkQ) (by simp [(l a).2.2])).trans ((Submodule.quotEquivOfEq _ _ (l a).2.1).trans ((f.app a).hom.quotKerEquivOfSurjective (l a).1))
    exact ⟨e.toModuleIso, fun v m => e.symm_apply_eq.2 rfl⟩
  choose e eq using each
  obtain ⟨u, small⟩ := k.near
  refine ⟨fun m => (objectLength_congr (e ⟨_, m⟩)).symm.trans_ne (k.finite m), ⟨fun a => (e a).inv ≫ u.app a, fun a b s m => ?_⟩, fun j i => le_of_eq_of_le ?_ (small j i)⟩
  · rw [Category.assoc, ← u.comm a b m, ← Category.assoc, ← Category.assoc, Generic.Part.act_mod m]
    refine congrArg (· ≫ _) (ModuleCat.hom_ext (LinearMap.ext ((l a).1.forall.2 fun v => ?_)))
    exact (congrArg (e b).inv.hom congr($(f.comm a b m) v).symm).trans ((eq b _ ((l b).2.2.ge trivial)).trans (by rw [ModuleCat.hom_comp, LinearMap.comp_apply, eq a v ((l a).2.2.ge trivial)]; rfl))
  rw [error, error, imageLength_epi_comp, objectLength_congr (e _)]

end FormsAsCovers.Summit.Prime.Rays
