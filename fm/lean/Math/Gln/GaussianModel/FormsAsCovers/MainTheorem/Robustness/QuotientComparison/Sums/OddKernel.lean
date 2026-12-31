import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Sums.EventualRowKernel

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Sums

open CategoryTheory GaussianFoundations QuaternionForms RamanujanBound Ram Grand.Variety Matrix
open GaussianFoundations.Laurent hiding reach
open GaussianFoundations.TestsBoundedBy (spare)
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Rate.Fast (HasRows)
open Summit.Generic (Shadow)
open Robustness.Values (Bed Hall)
open Robustness.Compare (hit sectionAction_sectionAction)

variable {P K : Type} [Divisors P] [OpField K] {d : ℕ} {𝕏 : Summit.Model P d} {𝕐 : 𝕏.Over} {H : (convex P).Convex} {𝕋 : Summit.Near.EvenSiteBaseChange 𝕐} {S : Set (Deg H)} {a t u : Deg H}

theorem liesOn_eventualKernel (Γ : Bed H 𝕋) {M W : GrMod (𝕐.all.deg H) (ModuleCat.{0} 𝕋.base.Cᵐᵒᵖ)} {ι} (of : Γ.R.IsRowMatrixModel M ι) (g : M ⟶ W) (p : Γ.G a) (q : Γ.G u)
    (odd : Compare.LiesOn (.range TestsBoundedBy.odd) ((g.app u).hom.ker.map (ι u))) : Compare.LiesOn (.range TestsBoundedBy.odd) (((eventualKernel g t u).1 a).map (ι a)) := by
  obtain ⟨Q, lies, eq⟩ := odd
  have one i j : Laurent.Lies (.range TestsBoundedBy.odd) (Γ.R.act a a 1 i j) :=
    (Weak.lies_of_spare Set.countable_empty fun g _ => congrFun₂ ((Γ.smul g (Γ.R.one a)).symm.trans (congrArg _ (smul_one g))) i j).mono (by simp)
  have kept {n} {A : Matrix (Fin n) (Fin n) 𝕋.base.C} (l : ∀ i j, Laurent.Lies (.range TestsBoundedBy.odd) (A i j)) (γ) : ∀ v ∈ Mx.img A, spare γ • v ∈ Mx.img A := by
    rintro _ ⟨v, rfl⟩; exact ⟨spare γ • v, ((spare_move γ A v).trans (congrArg (· *ᵥ _) (Matrix.ext fun i j => (l i j).fixed (by simp)))).symm⟩
  let Z := Mx.img (Γ.R.act a a 1) ⊓ ⨅ (s ∈ 𝕐.all.sec ↑(t - a)) (r ∈ 𝕐.all.sec ↑(u - t)), (Mx.img Q).comap (Mx.lin (Γ.R.act a u (r * s)))
  have mem {w} : w ∈ Z ↔ w ∈ Mx.img (Γ.R.act a a 1) ∧ ∀ s ∈ 𝕐.all.sec ↑(t - a), ∀ r ∈ 𝕐.all.sec ↑(u - t), Γ.R.act a u (r * s) *ᵥ w ∈ Mx.img Q := by
    simp only [Z, Submodule.mem_inf, Submodule.mem_iInf, Submodule.mem_comap, Mx.lin_apply]
  have sat : Saturated Z := fun A z => le_inf (saturated_iff_fg.2 (Mx.fg_img _) (le_zero_iff.1 ((Rk.anti_right inf_le_left).trans z.le))) <| le_iInf₂ fun s i => le_iInf₂ fun r j =>
    Submodule.map_le_iff_le_comap.1 (saturated_iff_fg.2 (Mx.fg_img Q) ((Rk.map_left ..).trans (le_zero_iff.1 (le_trans (Rk.anti_right fun w m => (mem.1 m).2 s i r j) z.le))))
  have back : (Mx.img Q).comap (ι u) = Rk.closure (g.app u).hom.ker := by
    rw [eq, ← Rk.closure_comap, Submodule.comap_map_eq]
    exact le_antisymm (Rk.le_closure_iff.2 ((Rk.closure_left ..).trans (le_zero_iff.1 ((Rk.sup_le_add ..).trans
      (add_nonpos (Rk.self _).le ((Rk.anti_right bot_le).trans (of.shows q).ker.le)))))) (Rk.closure_mono le_sup_left)
  have same : (eventualKernel g t u).1 a = Z.comap (ι a) := Submodule.ext fun v => mem_eventualKernel.trans (.trans (forall₄_congr fun s i r j => by
    rw [of.comm p q (𝕐.all.mul_mem_sub i j), ← back]; rfl) (mem.trans (and_iff_right ⟨_, (of.shows p).fix v⟩)).symm)
  obtain ⟨E, e⟩ := Weak.exists_odd_img sat fun γ w m => mem.2 ⟨kept one γ w (mem.1 m).1, fun s i r j => by
    have := kept lies γ _ ((mem.1 m).2 _ (𝕐.hasSwaps.copy γ⁻¹ i) _ (𝕐.hasSwaps.copy γ⁻¹ j))
    rwa [spare_move, ← smul_mul', ← Γ.smul γ (𝕐.hasSwaps.copy γ⁻¹ (𝕐.all.mul_mem_sub i j)), smul_inv_smul] at this⟩
  refine ⟨E.map od, fun _ _ => lies_range_odd_oddEmbedding _, ?_⟩
  rw [e, same, Submodule.map_comap_eq]
  exact le_antisymm (Rk.le_closure_iff.2 ((Rk.inf_self ..).trans (le_zero_iff.1 ((Rk.mono_left inf_le_left).trans (of.shows p).dense.le))))
    (sat ((Rk.closure_left ..).trans (Rk.eq_zero inf_le_right)))

end FormsAsCovers.Summit.Robustness.Sums
