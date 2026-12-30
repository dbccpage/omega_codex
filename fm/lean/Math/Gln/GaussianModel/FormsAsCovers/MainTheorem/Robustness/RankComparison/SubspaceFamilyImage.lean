import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankComparison.SubspaceFamilyTransfer
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankComparison.RoundingOnRay
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.ExactRegularisation.ThickComplexes

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Compare

open CategoryTheory GaussianFoundations.Laurent RamanujanBound RamanujanBound.Axes Filter Topology Transport Values Tests.Filtration
open QuaternionForms (Rk)
open Grand.Limit (Divisors IsConvex)
open Transport.Frame (rowsOf irreg Below IsSharp rowModuleFunctor gauge_eq)
open Summit.Near (EvenSiteBaseChange)
open Summit.Model.Over (mul)
open FormsAsCovers.Shear (tw)
open Weak (ample)
open Products.Rough (ex dm HasLengths submoduleKoszulLength hom_act convex_of convex_smul)
open scoped ENNReal

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {a b c h : Deg H} {s t : Y.Ring} {η δ ε : ℝ≥0∞}

theorem off_le_lossAt (E : Y.Cx H) (x) : Exact.off Rk ((rowsOf E).act a b x).hom ≤ .ofReal (lossAt a b x E) := by
  grw [← le_hasSum (hasSum_lossAt ..) 0 fun _ _ => isoError_nonneg _, ← Hodge.shiftDefect_rowModule_eq_isoError, Hodge.kernelCokernelLength₂, gauge_eq, gauge_eq]; rfl

theorem coker_le_lossAt (E : Y.Sheaf H) (p : IsConvex a.1) (q : IsConvex b.1) (x) : Rk ⊤ (E.M.act a b x).hom.range ≤ .ofReal (lossAt a b x E.cx) := by
  let e := HomologicalComplex.singleObjHomologySelfIso (.up ℤ) 0 E.M
  let L : Rounding (Y.all.axes H) {a | IsConvex a.1} E.M := ⟨(HomologicalComplex.single _ (.up ℤ) 0).obj E.M, E.cx.2, E.regular,
    fun a _ j n => (GrMod.eval _ _ a).map_isZero (HomologicalComplex.isZero_single_obj_homology _ _ _ _ n), e.hom, fun a _ => ((GrMod.eval _ _ a).mapIso e).isIso_hom⟩
  rw [← Rk.ofReal_real]
  refine ENNReal.ofReal_le_ofReal (le_of_le_of_eq ?_ (L.lossAt_eq p q x).symm)
  rw [Sub.erank_eq]; change ex _ _ ≤ dm ⊤ + dm ⊤ - 2 * dm _
  have := Products.Rough.ex_map_le (E.M.act a b x).hom ⊤ ⊥
  rw [Submodule.map_top, Submodule.map_bot] at this
  rw [Products.Rough.ex_of_le le_top]; linarith only [this]

variable {G : Y.Mod H} {N : Bool → Y.Mod H} (π : ∀ k, G ⟶ N k) {U : Submodule Y.Cᵐᵒᵖ (G.obj a)} {W : Submodule Y.Cᵐᵒᵖ (G.obj b)}

variable (a) in
abbrev toBoth : G.obj a →ₗ[Y.Cᵐᵒᵖ] (Covers.total N).obj a := LinearMap.pi fun k => ((π k).app a).hom

theorem mul_both (v) : mul (Covers.total N) a b s (toBoth a π v) = toBoth b π (mul G a b s v) := funext fun k => (Covers.act_total ..).trans (hom_act (π k) ..).symm

theorem both_le (l : ∀ v ∈ U, mul G a b s v ∈ W) : U.map (toBoth a π) ≤ (W.map (toBoth b π)).comap (mul (Covers.total N) a b s).hom :=
  Submodule.map_le_iff_le_comap.2 fun v m => ⟨_, l v m, (mul_both ..).symm⟩

theorem rank_fraction_le : Rk (((U.map (toBoth a π)).comap (mul (Covers.total N) c a s).hom).map (mul (Covers.total N) c b t).hom) (W.map (toBoth b π)) ≤
    Rk ⊤ (mul G c a s).hom.range + ∑ k, Exact.off Rk (mul (N k) c a s).hom + Rk (U.comap (mul G c a s).hom) (W.comap (mul G c b t).hom) := by
  have le {b s} (W : Submodule _ (G.obj b)) := both_le π (U := W.comap (mul G c b s).hom) (W := W) fun _ => id
  rw [Rk.map_left]
  refine (Rk.triangle ..).trans (add_le_add ((Exact.gauge_le_map Rk (mul (Covers.total N) c a s).hom le_top le_top).trans (add_le_add ?_ ?_)) ((Rk.anti_right (le W)).trans (Rk.map_le ..)))
  · refine (Rk.mono (Submodule.map_comap_le ..) ?_).trans ((Rk.map_le ..).trans ((Rk.self_inf U _).trans_le (Rk.mono_left le_top)))
    rintro _ ⟨_, ⟨m, v, rfl⟩, rfl⟩; exact ⟨_, ⟨v, m, rfl⟩, mul_both ..⟩
  exact le_trans (Rk.mono (X' := .pi .univ fun k => (mul (N k) c a s).hom.ker) (fun v m k _ => (Covers.act_total _ v k).symm.trans (congrFun m.2 k)) Submodule.pi_univ_bot.le)
    ((Rk.pi (fun k => (mul (N k) c a s).hom.ker) _).trans_le (Finset.sum_le_sum fun _ _ => le_self_add))

theorem rank_comap_comap_le {V : Type} [AddCommGroup V] [Module Y.Cᵐᵒᵖ V] (j : ∀ a, G.obj a →ₗ[Y.Cᵐᵒᵖ] V) {σ τ : Module.End Y.Cᵐᵒᵖ V} {F U W : Submodule Y.Cᵐᵒᵖ V} (l : Rk (F ⊓ U.comap σ) (W.comap τ) ≤ δ)
    (p : ∀ v, j a (mul G c a s v) = σ (j c v)) (q : ∀ v, j b (mul G c b t v) = τ (j c v)) (m : ∀ v, j c v ∈ F) :
    Rk ((U.comap (j a)).comap (mul G c a s).hom) ((W.comap (j b)).comap (mul G c b t).hom) ≤ δ :=
  ((Rk.comap_le (j c) ..).trans l).trans' (Rk.mono (fun v k => ⟨m v, Set.mem_of_eq_of_mem (s := U) (p v).symm k⟩) fun v k => Set.mem_of_eq_of_mem (s := W) (q v) k)

theorem IsNearIsoToQuotients.projectionDefect_of_isNearIsoToQuotients (h : IsNearIsoToQuotients ⊤ U (fun k => ((π k).app a).hom.ker) η) (k) :
    Exact.projectionDefect (V := fun k => (N k).obj a) Rk k (U.map (toBoth a π)) ≤ Rk ⊤ ((π k).app a).hom.range + η + (η + η) := by
  simp only [IsNearIsoToQuotients, gauge_eq] at h
  refine add_le_add ((Rk.triangle ..).trans (add_le_add le_rfl ?_)) (le_trans (Rk.mono ?_ ?_) ((Rk.map_le (toBoth a π) ..).trans ((Rk.inf_le_add ..).trans (add_le_add ((h k).2 false) ((h k).2 true)))))
  · rw [← Submodule.map_top, Rk.map_left, ← Submodule.map_comp]
    exact (Rk.anti_right (sup_le (inf_le_left.trans (Submodule.le_comap_map ..)) (LinearMap.ker_le_comap _))).trans (h k).1
  · rintro _ ⟨⟨v, m, rfl⟩, z⟩; exact ⟨v, ⟨m, z⟩, rfl⟩
  rintro _ ⟨v, m, rfl⟩; exact funext (Bool.forall_bool.2 m)

end FormsAsCovers.Summit.Robustness.Compare
