import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Sums.EventualRowKernel
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Sums.Coordinates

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

theorem exists_finite (d : ℕ) [NeZero d] : ∃ q ≥ (1 : ℕ), ∀ {P K : Type} [Divisors P] [OpField K] [Algebra ℚ Kᵐᵒᵖ] {𝕏 : Summit.Model P d} {𝕐 : 𝕏.Over} {H}
    {M W : GrMod (𝕐.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} (g : M ⟶ W) {S : Set (Deg H)} {t}, (∀ a : Deg H, IsConvex a.1 → elen (W.obj a) ≠ ⊤) → t ∈ S → Transport.IsAmple (𝕐.all.rich H) t →
    (∀ a ∈ S, IsConvex (t - a).1) → HasRows (Products.GradedSubmodules.quot (eventualKernel ((Generic.Part.spanned M S).ι ≫ g) t (q • t))) := by
  refine (Prime.Rays.exists_faithful d).imp fun q => .imp_right fun main P K _ _ _ 𝕏 𝕐 H M W g S t fin top am le a => ?_
  obtain ⟨N, rows, e, null⟩ := main ⟨𝕐.all.rich H, ⟨Kᵐᵒᵖ⟩⟩ am W fin top le
  obtain ⟨p, eq⟩ := ((Shadow.of g).comp e).exists_hom ⟨t, top⟩
  refine ne_top_of_le_ne_top (Prime.Rays.rows_quot rows (.vanishingSubmodule N t) a) ((Rk.top_bot_quotient _).trans_le (Link.gauge_le Rk (p.app a).hom fun v _ => ⟨trivial, fun (z : _ = _) => ?_⟩))
  refine eventualKernel_iff.2 fun s i r _ => Rk.le_closure_iff.2 ((Transport.Frame.gauge_eq ..).symm.trans (null _)) ⟨_, ?_, rfl⟩
  have := (eq ⟨t, top⟩ (hit _ a t s v)).symm.trans ((Products.Rough.hom_act p _ v).trans ((congrArg _ z).trans (map_zero _)))
  replace this := (Submodule.mem_iInf _).1 ((Submodule.Quotient.mk_eq_zero ((Generic.Part.vanishingSubmodule N t).row t)).1 this) ⟨1, (sub_self t).symm ▸ SetLike.one_mem_graded _⟩
  rw [LinearMap.mem_ker, N.act_one] at this
  rw [← Products.Rough.hom_act]; exact this

theorem spanned_le (V : GrMod (𝕐.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)) (b) : ((Generic.Part.spanned V S).ι.app b).hom.range ≤ ⨆ (a : S) (s : 𝕐.all.sec ↑(b - a.1)), (hit V a b s).range :=
  (Submodule.range_subtype _).le.trans <| iSup₂_le <| by
    rintro a ⟨_, mem⟩ _ ⟨_, ⟨w, -, rfl⟩, rfl⟩
    obtain ⟨s, m, rfl⟩ := Tests.Filtration.exists_of mem
    exact Submodule.mem_iSup_of_mem a (Submodule.mem_iSup_of_mem ⟨s, m⟩ ⟨w, rfl⟩)

theorem eventualKernel_comp {M V W : GrMod (𝕐.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} (i : M ⟶ V) (g : V ⟶ W) : (eventualKernel (i ≫ g) t u).1 = fun a => ((eventualKernel g t u).1 a).comap (i.app a).hom :=
  funext fun a => Submodule.ext fun v => by rw [Submodule.mem_comap, eventualKernel_iff, eventualKernel_iff]; rfl

theorem exists_cover (Γ : Bed H 𝕋) {V : GrMod (𝕐.all.deg H) (ModuleCat.{0} 𝕋.base.Cᵐᵒᵖ)} {ι} (of : Γ.R.IsRowMatrixModel V ι) (good : ∀ a ∈ S, Γ.G a) (t u : Deg H) 
    {W : Bool → GrMod (𝕐.all.deg H) (ModuleCat.{0} 𝕋.base.Cᵐᵒᵖ)} (g : ∀ j, V ⟶ W j)
    (fin : ∀ j N (f : N ⟶ W j), HasRows (Products.GradedSubmodules.quot (eventualKernel ((Generic.Part.spanned N S).ι ≫ f) t u))) : ∃ (M : GrMod (𝕐.all.deg H) (ModuleCat.{0} 𝕋.base.Cᵐᵒᵖ)) (i : M ⟶ V) (Δ : Bed H 𝕋) 
    (ι' : ∀ a, M.obj a →ₗ[𝕋.base.Cᵐᵒᵖ] Fin (Δ.n a) → 𝕋.base.C), Δ.R.IsRowMatrixModel M ι' ∧
    (∀ a, Δ.R.dim a ≤ Γ.R.dim a ∧ ∀ v ω, Hall Γ.R a v ω → Hall Δ.R a v ω) ∧ (∀ a ∈ S, Function.Surjective (i.app a).hom) ∧
    (∀ ⦃a R U⦄, a ∈ S → Compare.LiesOn R (Submodule.map (ι a) U) → Compare.LiesOn R ((U.comap (i.app a).hom).map (ι' a))) ∧ ∀ j, HasRows (Products.GradedSubmodules.quot (eventualKernel (i ≫ g j) t u)) := by
  obtain ⟨M, i, inj, onto, span, fin⟩ : ∃ (M : GrMod (𝕐.all.deg H) (ModuleCat.{0} 𝕋.base.Cᵐᵒᵖ)) (i : M ⟶ V), (∀ a, Function.Injective (i.app a).hom) ∧ (∀ a ∈ S, Function.Surjective (i.app a).hom) ∧
      (∀ b, (i.app b).hom.range ≤ ⨆ (a : S) (s : 𝕐.all.sec ↑(b - a.1)), (hit V a b s).range) ∧ ∀ j, HasRows (Products.GradedSubmodules.quot (eventualKernel (i ≫ g j) t u)) :=
    ⟨_, (Generic.Part.spanned V S).ι, fun _ => Subtype.val_injective, fun a m v => ⟨⟨v, (Shadow.of (W := S) (𝟙 V)).le_gen ⊤ ⟨a, m⟩ (x := v) trivial⟩, rfl⟩, spanned_le V, fun j => fin j _ (g j)⟩
  obtain ⟨Δ, ι', same, shown, less⟩ := exists_spanned Γ of i good inj onto span
  refine ⟨_, i, Δ, ι', shown, less, onto, fun a R U m k => same (by rwa [Submodule.map_comp, Submodule.map_comap_eq_of_surjective (onto a m)]), fin⟩

theorem exists_finite_span₂ [NeZero d] {M : GrMod (𝕐.all.deg H) (ModuleCat.{0} 𝕋.base.Cᵐᵒᵖ)} (D : Products.GradedSubmodules M) (fin : HasRows (Products.GradedSubmodules.quot D)) {E} (eq : D.1 = E) :
    ∃ (V : GrMod (𝕐.all.deg H) (GenericFibreTheory.Rational.Spaces 𝕋.base.Cᵐᵒᵖ)) (p : M ⟶ (Transport.Frame.rowModuleFunctor _ _).obj V), ∀ a, Rk ⊤ (p.app a).hom.range = 0 ∧ E a ≤ (p.app a).hom.ker ∧
      Rk (p.app a).hom.ker (E a) = 0 ∧ ∀ b x, (∀ v, (M.act a b x).hom v ∈ E b) → ((Transport.Frame.rowModuleFunctor _ _).obj V).act a b x = 0 := by
  subst eq
  have : Products.Rough.HasLengths (Products.GradedSubmodules.quot D) := fun a => ⟨fin a⟩
  obtain ⟨u, null⟩ := Exact.exists_points (N := Products.GradedSubmodules.quot D) (Iso.refl (Generic.spaces fin))
  refine ⟨_, Products.GradedSubmodules.proj D ≫ u, fun a => ?_⟩
  obtain ⟨x, y⟩ := add_eq_zero.1 (null a)
  refine ⟨(congrArg (Rk ⊤) (LinearMap.range_comp_of_range_eq_top (u.app a).hom (D.1 a).range_mkQ)).trans y, (D.1 a).ker_mkQ.ge.trans (LinearMap.ker_le_ker_comp _ (u.app a).hom),
    le_zero_iff.1 ((Rk.anti_right (D.1 a).ker_mkQ.le).trans ((Rk.comap_le (D.1 a).mkQ ..).trans x.le)), fun b s z => ?_⟩
  have := Prime.Rays.zero_spaces fin (a := a) (b := b) (x := s) (ModuleCat.hom_ext (Submodule.linearMap_qext _ (LinearMap.ext fun v => (Submodule.Quotient.mk_eq_zero _).2 (z v))))
  exact (congrArg ((GenericFibreTheory.Rational.isFinite 𝕋.base.Cᵐᵒᵖ).ι ⋙ Transport.Frame.points 𝕋.base.Cᵐᵒᵖ).map this).trans (Functor.map_zero ..)

end FormsAsCovers.Summit.Robustness.Sums
