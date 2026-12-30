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

variable {Y'' : X.Over} {M'' : Y''.Mod H} {w' : ℝ} in
def Copy.trans (f : Copy w M M') (g : Copy w' M' M'') : Copy (w' * w) M M'' where
  lim a b := (g.lim a b).comp (f.lim a b)
  comp p q u v := by simp [f.comp p q, g.comp p q]
  rank u p q := (g.rank (fun j i => ModuleCat.ofHom (f.lim _ _ (u j i).hom)) p q).trans (by rw [mul_assoc, ← f.rank u p q])
  hom u := g.hom (f.hom u)
  app u _ p q := by simp [g.app _ p q, f.app _ p q]

def Copy.pow (f : Copy w M M') (κ : Type) [Fintype κ] [DecidableEq κ] : Copy w (power M κ) (power M' κ) where
  lim a b := .mk' (fun u => .pi fun i => ∑ j, f.lim a b (.proj (φ := fun _ => M.obj b) i ∘ₗ u ∘ₗ .single _ (fun _ => M.obj a) j) ∘ₗ .proj (φ := fun _ => M'.obj a) j)
    fun u v => (limAll_eq f (u + v)).trans ((limAll_add f u v).trans (congrArg₂ _ (limAll_eq f u) (limAll_eq f v)).symm)
  comp p q u v := (limAll_eq f (v ∘ₗ u)).trans ((limAll_comp f p q u v).trans (congrArg₂ _ (limAll_eq f v) (limAll_eq f u)).symm)
  rank {α β _ _ a b} u p q := by
    rw [mapRank_entries u, ← f.rank _ (fun i : α × κ => p i.1) fun j : β × κ => q j.1, mapRank_entries]
    exact congrArg _ (funext₂ fun j i => congrArg _ ((congrArg (entries · j.2 i.2) (limAll_eq f (u j.1 i.1).hom)).trans (by simp only [limAll, entries_mat]; rfl)))
  hom u := letI v := f.slide ⟨u.app, u.comm⟩; ⟨v.app, v.comm⟩
  app _ _ p q := (f.slide_app _ p q rfl).trans (limAll_eq ..).symm

def Copy.twist (f : Copy w M M') {g : Deg H} (c : IsConvex g.1) : Copy w (M.twist g) (M'.twist g) where
  lim a b := f.lim (a + g) (b + g)
  comp p q := f.comp (Divisors.add_mem p c) (Divisors.add_mem q c)
  rank {_ _ _ _ a b} u p q := f.rank (a := (a · + g)) (b := (b · + g)) u (fun i => Divisors.add_mem (p i) c) fun j => Divisors.add_mem (q j) c
  hom {s} u := letI v := (exists_untwist (M := M) (N := M) (c := g) (e := s) ⟨u.app, u.comm⟩).choose
    ⟨fun a b => (f.hom ⟨v.app, v.comm⟩).app (a + g) (b + g), fun _ _ _ _ p q => (f.hom _).comm (p ▸ add_right_comm ..) (q ▸ add_right_comm ..)⟩
  app {s} u a p q := by
    have k (v : Shifted M s) {b} (e : a + g + s = b) (q : IsConvex b.1) : (f.hom v).app (a + g) b = f.lim _ _ (v.app _ b) := by subst e; exact f.app v (Divisors.add_mem p c) q
    exact (k _ (add_right_comm ..) (Divisors.add_mem q c)).trans (congrArg _ ((exists_untwist (M := M) (N := M) (c := g) (e := s) ⟨u.app, u.comm⟩).choose_spec ..))

end FormsAsCovers.Summit.Products.Rough
