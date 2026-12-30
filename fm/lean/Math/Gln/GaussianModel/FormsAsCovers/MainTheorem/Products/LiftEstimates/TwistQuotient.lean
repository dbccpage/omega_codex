import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.LiftEstimates.TwistedMapCopies

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Products.Rough

open CategoryTheory Limits GaussianFoundations.Laurent QuaternionForms RamanujanBound RamanujanBound.Axes Finset Filter Topology FormsAsCovers.Summit.Transport
open Transport.Frame (rowsOf irreg IsSharp)
open FormsAsCovers.Shear (tw)
open Grand (PolyFun)
open Grand.Limit (Divisors IsConvex)
open First (mat mat_apply entries mat_entries entries_mat mat_comp range_mat limAll limAll_mat limAll_comp copied subspaceCopy_mono subspaceCopy_le_of_excess_eq_zero subspaceCopy_range exists_le_range_excess_eq_zero subspaceCopy_map
  subspaceCopy_bot subspaceCopy_sup length_subspaceCopy excess_subspaceCopy subspaceCopy_subspaceCopy)
open Spans (Slide)

variable {P κ ι α β : Type} [Divisors P] {d m n R : ℕ} {X : Summit.Model P d} {Y Y₁ Y' : X.Over} {H : (convex P).Convex} {M : Y.Mod H} {M₁ : Y₁.Mod H} {M' : Y'.Mod H} {w δ ε : ℝ}
  {a b c h s t : Deg H} [Fintype κ] [Fintype ι] [Fintype α] [Fintype β]

variable (M M' h m) in
structure Lifting where
  nef : IsConvex h.1
  copy : Copy 1 M M'
  node : Fin m → Deg H → Deg H
  node_add (k : Fin m) (a t : Deg H) : node k a + t = node k (a + t)
  between (k : Fin m) (a : Deg H) : IsConvex (node k a - a).1 ∧ IsConvex (a + h - node k a).1
  hom {t : Deg H} : Shifted M t → Shifted M' t
  cover (k : Fin m) (a : Deg H) : M'.obj (node k a) →ₗ[Y'.Cᵐᵒᵖ] M'.obj a
  onto {a : Deg H} : IsConvex (a - h).1 → ∀ v, ∃ x : ∀ k, M'.obj (node k a), ∀ ⦃t b : Deg H⦄ (u : Shifted M t), IsConvex b.1 → a + t = b →
    (hom u).app a b (∑ k, cover k a (x k)) = (hom u).app a b v
  natural {k : Fin m} {t a b : Deg H} (u : Shifted M t) : IsConvex (a - h).1 → IsConvex (b - h).1 → a + t = b → cover k b ∘ₗ copy.lim _ _ (u.app _ _) = (hom u).app a b ∘ₗ cover k a

variable (M) in
def Copy.itself : Copy 1 M M := ⟨fun _ _ => .id _, fun _ _ _ _ => rfl, fun _ _ _ => (one_mul _).symm, id, fun _ _ _ _ => rfl⟩

namespace Lifting

variable (M) in
def itself (nef : IsConvex h.1) : Lifting 1 M M h :=
  ⟨nef, .itself M, fun _ a => a, fun _ _ _ => rfl, fun _ _ => ⟨convex_zero, convex_of nef⟩, id, fun _ _ => .id, fun _ v => ⟨fun _ => v, by simp⟩, fun _ _ _ _ => rfl⟩

variable (L : Lifting m M M' h)

def row (V : Rows κ M) : Rows κ M' := fun a => ⨆ k, (copied L.copy (V (L.node k a))).map ((L.cover k a).compLeft κ)

def slide (u : Slide (power M α) (power M κ) t) : Slide (power M' α) (power M' κ) t := slides fun j i => L.hom (cells u j i)

theorem slide_apply (u : Slide (power M α) (power M κ) t) (v j) : (L.slide u).app a b v j = ∑ i, (L.hom (cells u j i)).app a b (v i) :=
  mat_apply (fun j i => (L.hom (cells u j i)).app a b) v j

theorem convex_node (p : IsConvex (a - h).1) (k) : IsConvex (L.node k a).1 := convex_add (convex_add p L.nef rfl) (L.between k a).1

theorem slide_cover (u : Slide (power M α) (power M κ) t) (p : IsConvex (a - h).1) (q : IsConvex (b - h).1) (e : a + t = b) (k v) :
    (L.slide u).app a b ((L.cover k a).compLeft α v) = (L.cover k b).compLeft κ (limAll L.copy (u.app _ _) v) := funext fun j => by
  change _ = L.cover k b (limAll L.copy (u.app _ _) v j)
  rw [slide_apply, limAll, mat_apply, map_sum]
  exact sum_congr rfl fun i _ => (LinearMap.congr_fun (L.natural (k := k) (cells u j i) p q e) (v i)).symm

theorem exists_cover (p : IsConvex (a - h).1) (v : α → M'.obj a) : ∃ x : ∀ k, α → M'.obj (L.node k a), ∀ {κ : Type} [Fintype κ] {t b : Deg H} (u : Slide (power M α) (power M κ) t),
    IsConvex (b - h).1 → a + t = b → (L.slide u).app a b v = ∑ k, (L.cover k b).compLeft κ (limAll L.copy (u.app _ _) (x k)) := by
  choose x k using fun i => L.onto p (v i)
  refine ⟨fun k i => x i k, fun u q e => .trans ?_ ((map_sum ..).trans (sum_congr rfl fun _ _ => L.slide_cover u p q e ..))⟩
  funext j; rw [slide_apply, slide_apply]
  exact sum_congr rfl fun i _ => by rw [← k i _ (convex_add q L.nef) e, Finset.sum_apply]; rfl

theorem slide_fix (u : Slide (power M α) (power M κ) t) (e : Slide (power M α) (power M α) 0) (p : IsConvex (a - h).1) (q : IsConvex (b - h).1) (eq : a + t = b)
    (fix : ∀ x y, IsConvex (x - a).1 → x + t = y → u.app x y ∘ₗ e.app x x = u.app x y) : (L.slide u).app a b ∘ₗ (L.slide e).app a a = (L.slide u).app a b := LinearMap.ext fun v => by
  obtain ⟨x, k⟩ := L.exists_cover p v
  rw [LinearMap.comp_apply, k e p (add_zero a), k u q eq, map_sum]
  refine sum_congr rfl fun k _ => (L.slide_cover u p q eq ..).trans (congrArg _ ?_)
  exact congr($((limAll_comp L.copy (L.convex_node p k) (L.convex_node p k) ..).symm.trans (congrArg _ (fix _ _ (L.between k a).1 (eq ▸ L.node_add ..)))) _)

variable [∀ a, IsLat Y.C (M.obj a)] {U V : Rows κ M}

theorem row_mono (l : ∀ b, IsConvex (b - a).1 → U b ≤ V b) : L.row U a ≤ L.row V a := iSup_mono fun k => Submodule.map_mono (subspaceCopy_mono _ (l _ (L.between k a).1))

theorem row_congr (l : ∀ b, IsConvex (b - a).1 → U b = V b) : L.row U a = L.row V a := iSup_congr fun k => by rw [l _ (L.between k a).1]

theorem row_bot (p : IsConvex (a - h).1) : L.row (fun _ => ⊥ : Rows κ M) a = ⊥ := by simp [row, subspaceCopy_bot _ (L.convex_node p _)]

theorem row_sup (p : IsConvex (a - h).1) : L.row (fun b => U b ⊔ V b) a = L.row U a ⊔ L.row V a := by
  simp only [row, subspaceCopy_sup _ (L.convex_node p _), Submodule.map_sup, iSup_sup_eq]

theorem row_map {U : Rows α M} (u : Slide (power M α) (power M κ) t) (p : IsConvex (a - h).1) (q : IsConvex (b - h).1) (e : a + t = b)
    (l : ∀ x y, IsConvex (x - a).1 → x + t = y → V y = (U x).map (u.app x y)) : L.row V b = (L.row U a).map ((L.slide u).app a b) := by
  refine .trans (iSup_congr fun k => ?_) (Submodule.map_iSup ..).symm
  rw [l _ (L.node k b) (L.between k a).1 (e ▸ L.node_add ..), subspaceCopy_map _ (L.convex_node p k) (L.convex_node q k), ← Submodule.map_comp, ← Submodule.map_comp]
  exact congrArg (Submodule.map · _) (LinearMap.ext (L.slide_cover u p q e k)).symm

theorem map_row_le {U : Rows α M} (u : Slide (power M α) (power M κ) t) (p : IsConvex (a - h).1) (q : IsConvex (b - h).1) (e : a + t = b)
    (l : ∀ x, IsConvex (x - a).1 → (U x).map (u.app x (x + t)) ≤ V _) : (L.row U a).map ((L.slide u).app a b) ≤ L.row V b := by
  refine (L.row_map (V := fun y => (U (y - t)).map (u.app _ y)) u p q e (by rintro x _ - rfl; rw [add_sub_cancel_right])).ge.trans (L.row_mono fun y c => ?_)
  have := l (y - t) (convex_of c (by rw [← e]; module))
  rwa [sub_add_cancel] at this

theorem row_range (u : Slide (power M α) (power M κ) t) (p : IsConvex (b - t - h).1) (q : IsConvex (b - h).1) : L.row u.range.1 b = (L.slide u).range.1 b := by
  refine ((L.row_map (U := fun _ => ⊤) u p q (sub_add_cancel ..) fun _ _ _ e => (u.range_apply e).trans (Submodule.map_top _).symm).trans_le LinearMap.map_le_range).antisymm ?_
  rintro _ ⟨v, rfl⟩
  obtain ⟨x, k⟩ := L.exists_cover p v
  rw [k u q (sub_add_cancel ..)]
  refine Submodule.sum_mem_iSup fun k => Submodule.mem_map_of_mem ?_
  rw [u.range_apply ((L.node_add k (b - t) t).trans (by rw [sub_add_cancel])), subspaceCopy_range _ (L.convex_node p k) (L.convex_node q k)]; exact ⟨_, rfl⟩

theorem row_itself (nef : IsConvex h.1) (V : Rows κ M) (a) : (itself M nef).row V a = copied (.itself M) (V a) := by
  rw [row, iSup_unique]; exact Submodule.map_id _

variable [∀ a, IsLat Y'.C (M'.obj a)]

set_option maxHeartbeats 400000 in
theorem ex_row (p : IsConvex (a - h).1) (l : ∀ b ∈ ball h a 1, ex (U b) (V b) ≤ δ) : ex (L.row U a) (L.row V a) ≤ m * δ := by
  unfold row
  refine (ex_iSup_le ..).trans ((sum_le_card_nsmul _ _ δ fun k _ => ?_).trans (by simp))
  refine (ex_mono le_rfl (le_iSup _ k)).trans ((ex_map_le ..).trans ?_)
  rw [excess_subspaceCopy _ (L.convex_node p k), one_mul]; exact l _ (ball_above L.nef (L.between k a).1 (convex_of (L.between k a).2))

theorem fills (k : Fills U V h c (R + 1) δ) (p : IsConvex (c - (R + 1) • h).1) : Fills (L.row U) (L.row V) h c R (m * δ) :=
  ⟨fun q => L.row_mono fun _ r => k.le (convex_add (convex_add q r rfl) L.nef), fun q => L.ex_row (convex_add p q.1) fun _ r => k.dense (ball_trans L.nef q r)⟩

end Lifting

end FormsAsCovers.Summit.Products.Rough
