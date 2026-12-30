import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.LiftEstimates.SubspaceCopies
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.NearlyRegular.DirectSumPolynomials
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.NearlyRegular.ChangeOfOrigin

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

def slides (u : κ → α → Shifted M t) : Slide (power M α) (power M κ) t := ⟨fun a b => mat fun j i => (u j i).app a b, fun a b a' b' p q x v => funext fun j => by
  change mat (fun j i => (u j i).app b b') (fun i => M.act a b x (v i)) j = M.act a' b' x (mat (fun j i => (u j i).app a a') v j)
  rw [mat_apply, mat_apply, map_sum]; exact sum_congr rfl fun i _ => (u j i).comm p q x (v i)⟩

def cells (u : Slide (power M α) (power M κ) t) (j : κ) (i : α) : Shifted M t := ⟨fun a b => entries (u.app a b) j i, fun a b _ _ p q x v => by
  classical
  refine .trans (congrArg (u.app _ _ · j) ?_) (congrFun (u.comm p q x (Pi.single i v)) j)
  exact Pi.single_op (fun _ => M.act a b x) (fun _ => map_zero _) i v⟩

variable (f : Copy w M M')

def Copy.slide (u : Slide (power M α) (power M κ) t) : Slide (power M' α) (power M' κ) t := slides fun j i => f.hom (cells u j i)

theorem Copy.slide_app (u : Slide (power M α) (power M κ) t) (p : IsConvex a.1) (q : IsConvex b.1) (e : a + t = b) : (f.slide u).app a b = limAll f (u.app a b) := by
  subst e; exact congrArg (mat (α := α) (γ := κ)) (funext₂ fun _ _ => f.app _ p q)

theorem Copy.slide_range [∀ a, IsLat Y.C (M.obj a)] (u : Slide (power M α) (power M κ) t) (p : IsConvex (b - t).1) (q : IsConvex b.1) :
    (f.slide u).range.1 b = copied f (u.range.1 b) := (congrArg _ (f.slide_app u p q (sub_add_cancel ..))).trans (subspaceCopy_range f p q _).symm

theorem mapRank_entries {a : α → Deg H} {b : β → Deg H} (u : ∀ j i, (power M κ).obj (a i) ⟶ (power M κ).obj (b j)) :
    mapRank u = mapRank (V := fun q : α × κ => M.obj (a q.1)) (W := fun p : β × κ => M.obj (b p.1)) fun p q => ModuleCat.ofHom (entries (u p.1 q.1).hom p.2 q.2) := by
  let e {α} (a : α → Deg H) : (∀ i, κ → M.obj (a i)) ≃ₗ[Y.Cᵐᵒᵖ] ∀ q : α × κ, M.obj (a q.1) :=
    ⟨⟨⟨fun v q => v q.1 q.2, fun _ _ => rfl⟩, fun _ _ => rfl⟩, fun v i k => v (i, k), fun _ => rfl, fun _ => rfl⟩
  refine (length_map_of_injective (f := (e b).1) (e b).injective _).symm.trans (congrArg dm ((LinearMap.range_comp ..).symm.trans (.trans (congrArg _ ?_) ((e a).range_comp _))))
  refine LinearMap.ext fun v => funext fun p => ?_
  simpa [e, Fintype.sum_prod_type] using sum_congr rfl fun i _ => (congr($(mat_entries (u p.1 i).hom) (v i) p.2)).symm.trans (mat_apply ..)

theorem limAll_eq [DecidableEq α] (u : (α → M.obj a) →ₗ[Y.Cᵐᵒᵖ] κ → M.obj b) :
    (LinearMap.pi fun i => ∑ j, f.lim a b (.proj (φ := fun _ => M.obj b) i ∘ₗ u ∘ₗ .single _ (fun _ => M.obj a) j) ∘ₗ .proj (φ := fun _ => M'.obj a) j) = limAll f u := by
  unfold limAll mat entries; congr!

theorem limAll_add (u v : (α → M.obj a) →ₗ[Y.Cᵐᵒᵖ] κ → M.obj b) : limAll f (u + v) = limAll f u + limAll f v :=
  LinearMap.ext fun _ => funext fun _ => by simp [limAll, entries, LinearMap.add_comp, LinearMap.comp_add, sum_add_distrib]

def ball (h c : Deg H) (R : ℕ) : Set (Deg H) := {a | IsConvex ((R : ℝ) • h + (a - c)).1 ∧ IsConvex ((R : ℝ) • h - (a - c)).1}

theorem convex_zero (e : a = 0 := by module) : IsConvex a.1 := e ▸ (convex P).Convex.zero_mem

theorem convex_less (nef : IsConvex h.1) (p : IsConvex (c - n • h).1) (m : ℕ) (l : m ≤ n := by omega) : IsConvex (c - m • h).1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le l; exact convex_add p (convex_nsmul nef k)

theorem ball_trans (nef : IsConvex h.1) (p : a ∈ ball h c m) (q : b ∈ ball h a n) (l : m + n ≤ R := by omega) : b ∈ ball h c R := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le l
  exact ⟨convex_add (convex_add p.1 q.1 rfl) (convex_nsmul nef k), convex_add (convex_add p.2 q.2 rfl) (convex_nsmul nef k)⟩

theorem mem_ball (nef : IsConvex h.1) : c ∈ ball h c R := ⟨convex_of (convex_nsmul nef R), convex_of (convex_nsmul nef R)⟩

theorem ball_mono (nef : IsConvex h.1) (p : a ∈ ball h c m) (l : m ≤ R := by omega) : a ∈ ball h c R := ball_trans (n := 0) nef p (mem_ball nef)

theorem ball_congr (p : a ∈ ball h c R) (e : b - s = a - c := by module) : b ∈ ball h s R := by rwa [ball, Set.mem_ofPred_eq, e]

theorem ball_above (nef : IsConvex h.1) (p : IsConvex (b - a).1) (q : IsConvex (a + R • h - b).1) : b ∈ ball h a R := ⟨convex_add (convex_nsmul nef R) p, convex_of q⟩

theorem ball_step (nef : IsConvex h.1) (l : n ≤ R) : a + n • h ∈ ball h a R :=
  ball_mono nef (ball_above (R := n) nef (convex_of (convex_nsmul nef n)) convex_zero)

theorem ball_ray (nef : IsConvex s.1) (le : IsConvex (h - s).1) (p : a ∈ ray s c R) : a ∈ ball h c R := by
  obtain ⟨j, l, rfl⟩ := p
  rw [abs_le] at l
  exact ⟨convex_add (convex_nsmul le R) (convex_smul nef (t := R + j) (by norm_cast; omega)), convex_add (convex_nsmul le R) (convex_smul nef (t := R - j) (by norm_cast; omega))⟩

theorem convex_above (nef : IsConvex h.1) (p : IsConvex (c - n • h).1) (q : IsConvex ((R : ℝ) • h + (a - c)).1) (m : ℕ) (l : R + m ≤ n := by omega) : IsConvex (a - m • h).1 :=
  convex_add (convex_less nef p (R + m)) q

theorem convex_row (nef : IsConvex h.1) (p : IsConvex (c - n • h).1) (q : IsConvex ((R : ℝ) • h + (a - c)).1) (l : R ≤ n := by omega) : IsConvex a.1 :=
  convex_add (convex_less nef p R) q

variable (M κ) in
abbrev Rows := ∀ a, Submodule Y.Cᵐᵒᵖ (κ → M.obj a)

structure Fills (U V : Rows κ M) (h c : Deg H) (R : ℕ) (δ : ℝ) : Prop where
  le {b : Deg H} : IsConvex ((R : ℝ) • h + (b - c)).1 → U b ≤ V b
  dense {b : Deg H} : b ∈ ball h c R → ex (V b) (U b) ≤ δ

theorem Fills.mono {U V : Rows κ M} (k : Fills U V h c R δ) (nef : IsConvex h.1) (l : δ ≤ ε) (s : n ≤ R := by omega) : Fills U V h c n ε :=
  ⟨fun p => k.le (convex_add p (convex_smul nef (t := R - n) (by simpa))), fun p => (k.dense (ball_mono nef p)).trans l⟩

abbrev Copy.rows (Z : GradedSubmodules (power M κ)) : Rows κ M' := fun a => copied f (Z.1 a)

end FormsAsCovers.Summit.Products.Rough
