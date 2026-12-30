import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.SideComparison.ExactLattices.LatticeCover
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankFunctions.FreeSheafQuotients
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.CoveredQuotients.GroundModuleConversion

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Robustness.Covers
open CategoryTheory GaussianFoundations QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Ram Filter Topology Summit.Model Summit.Model.Over Tests.Filtration MulOpposite
open GaussianFoundations.Laurent hiding reach
open Summit.Transport (Dom IsAmple cost)
open scoped ENNReal
open Diagonal (flatGroundFieldEmbedding)
open Summit.Products (power)
open Summit.Products.Rough (HasLengths)
variable {P V : Type} [Divisors P] {d n : ℕ} {X : Summit.Model P d} {Y Y' : X.Over} {H : (convex P).Convex} {a b h : Deg H} [AddCommGroup V] {J : Site ↪ Site} {γ : 𝔖} {B : ℝ}

section
variable [Module Y.Cᵐᵒᵖ V] {ρ : Y.Fn →+* Module.End Y.Cᵐᵒᵖ V} {M : Y.Mod H} (e : Into M ρ) (plain : IsPlain M) (closed : Saturated (⊥ : Submodule Y.Cᵐᵒᵖ V))

def Into.range : Part H ρ where
  row a := (e.val a).range
  ne_top a _ := ne_top_of_le_ne_top (plain.isOver a).finite ((Rk.mono (Submodule.map_top _).ge ((Submodule.map_bot _).trans_le bot_le)).trans (Rk.map_le (e.val a) ⊤ ⊥))
  maps _ _ _ m := fun _ ⟨v, k⟩ => ⟨_, k ▸ e.comm m v⟩

def Into.toRange : M ⟶ (e.range plain).mod := homOf (fun a => (e.val a).rangeRestrict) fun _ _ _ m v => Subtype.ext ((e.comm m v).trans ((e.range plain).val_mul m ((e.val _).rangeRestrict v)).symm)

theorem Into.fg (a) : ((e.range plain).row a).FG := have := plain.space a; Submodule.fg_range (e.val a)

theorem Part.isFinite (N : Part H ρ) : (N.read J γ).IsFinite := fun _ => (Rk_site γ _ ⊥).trans_ne (N.ne_top _ ⊥)

include closed

theorem Into.isClosed (a) : Rk.Closed ((e.range plain).row a) := sup_bot_eq ((e.range plain).row a) ▸ closed.sup_of_field (e.fg plain a)

theorem Into.isLaid : (e.range plain).IsClosedPlainImage := ⟨M, e, 0, plain, fun a => ⟨e.isClosed plain closed a, (add_zero a).symm ▸ Rk.le_closure _⟩⟩

theorem Into.isPlain : IsPlain (e.range plain).mod := ⟨fun a => closed.isLat_of_fg (e.fg plain a),
  fun a => (plain.isOver a).quot (e.toRange plain) (Rk.eq_zero fun v _ => (e.val a).surjective_rangeRestrict v)⟩

omit closed

def Part.subs (N Z : Part H ρ) (b : Deg H) : Summit.Products.GradedSubmodules (N.mod.twist b) := ⟨fun a => (Z.row a).comap (N.row (a + b)).subtype, fun u v x ξ m => by
  obtain ⟨s, i, eq⟩ := exists_of (DirectSum.decompose (Y.all.deg H) x (v - u)).2
  rw [Submodule.mem_comap, Submodule.mem_comap, ← GrMod.act_decompose, ← eq]
  exact Set.mem_of_eq_of_mem (s := Z.row _) ((N.into.comp (𝟙 _)).comm i ξ) (Z.maps i m)⟩

def Into.power (κ : Type) : Into (power M κ) (Robustness.onColumns κ ρ) := ⟨fun a => (e.val a).compLeft κ, fun _ _ _ m _ => funext fun _ => e.comm m _⟩
end

section
variable [Module Y.flat.Cᵐᵒᵖ V] {ρ : Y.flat.Fn →+* Module.End Y.flat.Cᵐᵒᵖ V}

theorem reading_eq_siteEnd_of_mem_sec {s} (m : s ∈ X.self.all.sec a) : reading J γ ρ (X.self.fn (X.self.all.value (X.self.all.of a s))) = siteEnd γ (ρ (Y.flat.fn (pullRing Y.flat J s))) := by
  rw [value_of m, reading_fn_eq_siteEnd]

variable (J γ) in
def Part.grounds (N Z : Part H ρ) (b : Deg H) : Values.Grounds (𝕋 := flatGroundFieldEmbedding Y) J γ (Summit.Products.GradedSubmodules.quot (N.subs Z b)) (((N.twist b).read J γ).mod (Z.read J γ)) where
  j _ := .refl _
  smul _ := Quotient.ind fun _ => rfl
  act {u v s} m := Quotient.ind fun ξ => ((Summit.Products.Rough.hom_act (((N.twist b).read J γ).toMod (Z.read J γ)) _ ξ).symm.trans (congrArg (Sub.cls v) (Subtype.ext
    ((Sub.val_act _ (of_mem ..) ξ).trans ((LinearMap.congr_fun (reading_eq_siteEnd_of_mem_sec m) _).trans ((N.into.comp (𝟙 _)).comm (pull_mem _ J m) ξ).symm)))))

variable [NeZero d] (k : RenumbersToEven J γ) (closed : Saturated (⊥ : Submodule Y.flat.Cᵐᵒᵖ V)) (big : 0 ≤ H.1)
include k closed big

theorem Part.IsClosedPlainImage.exists_free {N : Part H ρ} (h : N.IsClosedPlainImage) : ∃ (Γ : Values.Bed H (flatGroundFieldEmbedding Y)) (ι : _), Γ.G = ⊤ ∧ Γ.IsFree ∧ Γ.R.IsRowMatrixModel (N.read J γ).itself ι ∧
    (∀ a, Γ.R.dim a ≤ (Rk (N.row a) ⊥).toReal) ∧ ∀ a (c : Y.flat.C) v w, Subtype.val w = ρ (emb _ _ (moveHom J c)) (Subtype.val v) → ι a w = Variety.ev c • ι a v := by
  obtain ⟨Γ, ι, ⟨all, of, hall⟩, even⟩ := h.exists_freeCoverSubspace_of_lattice k closed big
  refine ⟨Γ, ι, all, fun _ _ _ x => hall _ _ 0 (.inr x) le_rfl, of, fun a => (ENNReal.ofReal_le_iff_le_toReal (N.ne_top a ⊥)).1 ?_, even⟩
  refine le_of_le_of_eq ?_ ((Rk.top_bot_subtype _).trans (Rk_site γ _ ⊥))
  have le := Rk.map_le (ι a) ⊤ ⊥
  rw [Submodule.map_top, Submodule.map_bot] at le
  exact (Mx.Rk_img _).ge.trans ((Rk.triangle _ (ι a).range _).trans (add_le_of_nonpos_of_le (of.shows (a := a) (by rw [all]; trivial)).dense.le le))

theorem Into.oddBed {M : Y.flat.Mod H} (e : Into M ρ) (plain : IsPlain M) (inj : ∀ a, Function.Injective (e.val a))
    (size : ∀ x ∈ Set.Icc (1 : ℝ) n, (Rk (e.val (x • h)).range ⊥).toReal ≤ B) : Values.IsOddFreeCover (𝕋 := flatGroundFieldEmbedding Y) n J γ h B M := by
  obtain ⟨Γ, ι, -, free, of, dim, even⟩ := (e.isLaid plain closed).exists_free k closed big
  let u (a) : M.obj a ≃+ ((e.range plain).read J γ).itself.obj a := (LinearEquiv.ofInjective _ (inj a)).toAddEquiv
  let g : Values.Grounds (𝕋 := flatGroundFieldEmbedding Y) J γ M ((e.range plain).read J γ).itself := {
    j a := (u a).symm
    smul {a} c v := by
      obtain ⟨v, rfl⟩ := (u a).surjective v
      rw [AddEquiv.symm_apply_apply, AddEquiv.symm_apply_eq]; exact Subtype.ext ((e.val a).map_smul ..).symm
    act {a b s} m v := by
      obtain ⟨v, rfl⟩ := (u a).surjective v
      rw [AddEquiv.symm_apply_apply, AddEquiv.symm_apply_eq]
      exact Subtype.ext ((Sub.val_act _ (of_mem ..) _).trans ((LinearMap.congr_fun (reading_eq_siteEnd_of_mem_sec m) _).trans (e.comm (pull_mem _ J m) v).symm)) }
  refine ⟨_, g, Γ, ι, free, of, fun x m => (dim _).trans (size x m), fun c => ?_⟩
  obtain ⟨c, rfl⟩ := UltraPower.mk_surjective late c
  refine ⟨Y.flat.const c, Free.const_mem _ c, fun a v => even _ _ _ _ ?_⟩
  obtain ⟨v, rfl⟩ := (u a).surjective v
  dsimp only [g]
  rw [AddEquiv.symm_apply_apply]
  refine (e.comm ((Values.onSites Y.flat H J).mem (const_mem_sub c a)) v).trans (congrArg (ρ · (e.val a v)) ?_)
  exact (Variety.move_mk ..).symm.trans ((congrArg (QuaternionForms.move J) (Y.flat.fn_const c)).trans (Transport.hom_move ..).symm)
end

namespace Presented
variable {c : Numbers} {δ : ℝ} {g : Degrees X H} {𝒵 : Set (P → ℝ)} {M : Bool → Y.Mod H} {R : ∀ a, Submodule Y.Cᵐᵒᵖ ((total M).obj a)} (S : Presented g c δ 𝒵 R Y')

structure Frame where
  part : Part H S.ρ
  closed_plain_image : part.IsClosedPlainImage
  plain : IsPlain part.mod
  regular : Over.IsRegular part.mod
  eq {a : Deg H} : Cvx a → part.row a = S.Γ a

def frame : S.Frame := Classical.choice <| by
  obtain ⟨E, -, -, e, inj, eq⟩ := S.free
  exact ⟨e.range E.plain, e.isLaid _ S.closed, e.isPlain _ S.closed, E.regular.of_iso (e.toRange _) fun a x => (ConcreteCategory.isIso_iff_bijective _).2
      ⟨fun _ _ k => inj trivial x (congrArg Subtype.val k), (e.val a).surjective_rangeRestrict⟩,
    fun x => ((Rk.le_closure _).antisymm (e.isClosed E.plain S.closed _ (Rk.le_closure_iff.1 le_rfl))).trans (eq _ x).symm⟩

abbrev sheaf : Y'.flat.Sheaf H := ⟨_, S.frame.plain, S.frame.regular, S.frame.regular.thick S.frame.part.finite fun _ z =>
  ⟨1, one_pos, fun s m u => (S.frame.part.kernels _ _ s m u).trans (add_le_add le_rfl z.le)⟩⟩

theorem frame_len (x : Cvx a) : Rk (S.frame.part.row a) ⊥ = .ofReal (c.m / X.vol g.u * X.vol a) := S.frame.eq x ▸ (S.free.len x).2 trivial

theorem frame_eq (w : Window g c.T) (x : Cvx (a + b)) : S.frame.part.row (a + (b - g.h)) = S.upper.row (a + b) :=
  add_sub_assoc a b g.h ▸ (S.frame.eq ((w.cvx x).add (g.cu.smul c.quarter.le)).congr).trans (S.upper_eq (w.cvx x)).symm

end Presented
end FormsAsCovers.Summit.Robustness.Covers
