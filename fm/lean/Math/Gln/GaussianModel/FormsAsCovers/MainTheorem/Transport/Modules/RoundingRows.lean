import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.Modules.FreeResolution
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.Modules.Basic

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Transport.Rounding
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large FormsAsCovers.Language GenericFibreTheory.Rational
open Language.Thick (coh len_coh)
open Rate.Roof (Rows Row toRows isIso_toRows)
open FormsAsCovers.Tests.Mods (row)

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {M : GrMod 𝒜 (ModuleCat.{0} R)} {Δ Δ' : Set G} (L : Rounding 𝔸 Δ M) {h a b : G} {j : ℤ}

abbrev mono (l : Δ' ⊆ Δ) : Rounding 𝔸 Δ' M := ⟨L.K, L.fin, fun a m => L.saturated a (l m), fun a m => L.acyclic a (l m), L.π, fun a m => L.iso a (l m)⟩

theorem hl_cx_eq_zero_of_ne (m : a ∈ Δ) (n : j ≠ 0) : L.cx.obj.hl a j = 0 := (homologyLength_of_saturated (L.saturated a m) j).trans (elength_zero (L.acyclic a m j n))

theorem regular [Module ℝ G] {A : Rich 𝔸} (l : ∀ ⦃a⦄, Dom A h a → a ∈ Δ) : Regular A h L.cx := fun _ d _ => L.hl_cx_eq_zero_of_ne (l d)

variable (m : a ∈ Δ) (n : b ∈ Δ)

def rowIso : (toQuot R).obj (M.obj a) ≅ (Row 𝔸 R a 0).obj L.cx.obj :=
  (toQuot R).mapIso (@asIso _ _ _ _ _ (L.iso a m)).symm ≪≫ @asIso _ _ _ _ _ (isIso_toRows (L.saturated a m) 0)

@[reassoc] theorem π_rowIso : (toQuot R).map (L.π.app a) ≫ (L.rowIso m).hom = ((toRows 𝔸 R 0).app L.K).app a :=
  ((toQuot R).mapIso (@asIso _ _ _ _ _ (L.iso a m))).hom_inv_id_assoc _

@[reassoc] theorem rowIso_act (s : B) : (L.rowIso m).hom ≫ ((Rows 𝔸 R 0).obj L.cx.obj).act a b s = (toQuot R).map (M.act a b s) ≫ (L.rowIso n).hom := by
  have := L.iso a m
  rw [← cancel_epi ((toQuot R).map (L.π.app a)), π_rowIso_assoc, ← Functor.map_comp_assoc, ← L.π.comm, Functor.map_comp_assoc, π_rowIso]
  exact (((toRows 𝔸 R 0).app L.K).comm ..).symm

include m

theorem hl_cx_zero_eq_elen : L.cx.obj.hl a 0 = elen (M.obj a) := (homologyLength_of_saturated (L.saturated a m) 0).trans (objectLength_congr (@asIso _ _ _ _ _ (L.iso a m)))

theorem len_eq : len ((coh 0 L.cx).obj a) = (elen (M.obj a)).toReal := by rw [len_coh, L.hl_cx_zero_eq_elen m]

theorem len_eq_zero (n : j ≠ 0) : len ((coh j L.cx).obj a) = 0 := by rw [len_coh, L.hl_cx_eq_zero_of_ne m n]; rfl

theorem chi_eq : L.cx.obj.chi a = (elen (M.obj a)).toReal :=
  (finsum_eq_single _ 0 fun j n => by rw [L.hl_cx_eq_zero_of_ne m n]; simp).trans (by rw [L.hl_cx_zero_eq_elen m]; simp)

theorem row_eq : row L.cx a = (elen (M.obj a)).toReal := ((hasSum_row ..).unique (hasSum_single 0 fun _ => L.len_eq_zero m)).trans (L.len_eq m)

include n

theorem rank_eq (s : B) : rank ((coh 0 L.cx).act a b s) = (erank (M.act a b s)).toReal :=
  Thick.rank_eq_erank _ _ (Arrow.isoMk' _ _ (L.rowIso m) (L.rowIso n) (L.rowIso_act m n s)).symm

theorem lossAt_eq (s : B) : lossAt a b s L.cx = (elen (M.obj a)).toReal + (elen (M.obj b)).toReal - 2 * (erank (M.act a b s)).toReal :=
  ((hasSum_lossAt ..).unique (hasSum_single 0 fun _ k => le_antisymm (by rw [isoError_eq, L.len_eq_zero m k, L.len_eq_zero n k]; simp) (isoError_nonneg _))).trans
    (by rw [isoError_eq, L.len_eq m, L.len_eq n, L.rank_eq m n])

end FormsAsCovers.Summit.Transport.Rounding
