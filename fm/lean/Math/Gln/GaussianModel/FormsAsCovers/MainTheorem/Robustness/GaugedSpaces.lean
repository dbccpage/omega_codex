import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.SubquotientMaps
import Gln.GaussianModel.FormsAsCovers.QuantitativeTransport.OrdinaryComplexes.ApproximateModules

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Robustness
open CategoryTheory Limits QuaternionForms RamanujanBound GenericFibreTheory.Rational ZeroObject
open FormsAsCovers.Rate.Fast (HasRows toSpaces len_toSpaces rank_toSpaces)
open scoped ENNReal

class Gauged (R : Type) [Ring R] [BigLength R] where
  gauge : Gauge R
  eq (M : ModuleCat.{0} R) : elen M = gauge (⊤ : Submodule R M) ⊥

instance {K : Type} [GaussianFoundations.Laurent.OpField K] : Gauged Kᵐᵒᵖ := ⟨Rk, fun _ => rfl⟩

namespace Sub
variable {G B S : Type} [AddCommGroup G] [Ring B] [SetLike S B] {𝒜 : G → S} {R V V' : Type} [Ring R] [BigLength R] [Gauged R] [AddCommGroup V] [Module R V]
  [AddCommGroup V'] [Module R V'] {φ : B →+* Module.End R V} {φ' : B →+* Module.End R V'} {u : V →ₗ[R] V'} {A C A₁ : Sub 𝒜 φ} {A' C' : Sub 𝒜 φ'} {D : G}
local notation "ℓ" => Gauged.gauge (R := R)

def IsFinite (A : Sub 𝒜 φ) : Prop := ∀ D, ℓ (A.row D) ⊥ ≠ ∞

theorem IsFinite.ne_top (h : A.IsFinite) (Y) : ℓ (A.row D) Y ≠ ∞ := ne_top_of_le_ne_top (h D) (Gauge.anti_right _ bot_le)
theorem IsFinite.mono (h : A.IsFinite) (l : A₁ ≤ A) : A₁.IsFinite := fun D => ne_top_of_le_ne_top (h D) (Gauge.mono_left _ (l D))
theorem IsFinite.sup (h : A.IsFinite) (k : C.IsFinite) : (A ⊔ C).IsFinite := fun D => ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h D, k D⟩) (Gauge.sup_le_add ..)
theorem IsFinite.map (h : A.IsFinite) (m : IsMap φ φ' u) : (A.map m).IsFinite := fun _ => (Gauge.map_left ..).trans_ne (h.ne_top _)

variable [DecidableEq G] [AddSubgroupClass S B] [GradedRing 𝒜]

theorem IsFinite.hasRows (h : A.IsFinite) (C : Sub 𝒜 φ) : HasRows (A.mod C) := fun _ => ((Gauged.eq _).trans (len_mod _)).trans_ne (h.ne_top _)

open Classical in
variable (A C) in
def sp : GrMod 𝒜 (Spaces R) := if h : HasRows (A.mod C) then toSpaces.obj ⟨_, h⟩ else 0

theorem erank_eq {M N : ModuleCat.{0} R} (f : M ⟶ N) : erank f = ℓ f.hom.range ⊥ := (Gauged.eq _).trans (Gauge.top_bot_subtype ..)

namespace IsFinite
variable (h : A.IsFinite)
include h

theorem sp_eq (C) : A.sp C = toSpaces.obj ⟨_, h.hasRows C⟩ := by simp [sp, h.hasRows C]

theorem len_sp_obj_eq_toReal : len ((A.sp C).obj D) = (ℓ (A.row D) (C.row D)).toReal := by rw [h.sp_eq, len_toSpaces, Gauged.eq, len_mod]

theorem rank_act {a b x} (m : x ∈ 𝒜 (b - a)) : rank ((A.sp C).act a b x) = (ℓ ((A.row a).map (φ x)) (C.row b)).toReal := by
  rw [h.sp_eq, Language.Thick.rank_eq_erank _ ((A.mod C).act a b x) (.refl _), erank_eq,
    ← LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 (cls_surjective a)), Gauge.range_left, Gauge.map_left, ← Gauge.top_comap_subtype _ (A.row a)]
  congr 2; ext ξ; exact (act_cls m ξ).congr_left.trans cls_eq_zero

theorem exists_hom (k : A'.IsFinite) (m : IsMap φ φ' u) (top : A.map m ≤ A') (bot : C.map m ≤ C') :
    ∃ f : A.sp C ⟶ A'.sp C', ∀ D, rank (f.app D) = (ℓ ((A.row D).map u) (C'.row D)).toReal := by
  rw [h.sp_eq, k.sp_eq]
  exact ⟨toSpaces.map ⟨hom m (fun D => Submodule.map_le_iff_le_comap.1 (top D)) fun D => Submodule.map_le_iff_le_comap.1 (bot D)⟩, fun D => by
    rw [rank_toSpaces, erank_eq, len_range]⟩

theorem exists_short (l : A₁ ≤ A) (C) : ∃ (f : A₁.sp C ⟶ A.sp C) (g : _ ⟶ A.sp (A₁ ⊔ C)) (z : _), (ShortComplex.mk f g z).ShortExact := by
  rw [h.sp_eq, h.sp_eq, (h.mono l).sp_eq]
  refine ⟨toSpaces.map ⟨(sequence l C).f⟩, toSpaces.map ⟨(sequence l C).g⟩, (toSpaces.map_comp ..).symm.trans
    ((congrArg toSpaces.map (ObjectProperty.hom_ext _ (sequence l C).zero)).trans (toSpaces.map_zero ..)), (GrMod.shortExact_iff _).2 fun D => ?_⟩
  exact ShortExact.reflects_shortExact_of_faithful (isFinite R).ι ((exact_row l C D).map_of_exact (toQuot R))

theorem nonempty_sum {W : Type} [AddCommGroup W] [Module R W] {χ : B →+* Module.End R W} {X Y : Sub 𝒜 χ} (k : A'.IsFinite) (x : X.IsFinite)
    (e : X.mod Y ≅ A.mod C ⊞ A'.mod C') : Nonempty (X.sp Y ≅ A.sp C ⊞ A'.sp C') := by
  rw [h.sp_eq, k.sp_eq, x.sp_eq]
  let T : BinaryBicone (C := HasRows.FullSubcategory) ⟨_, h.hasRows C⟩ ⟨_, k.hasRows C'⟩ := ⟨⟨_, x.hasRows Y⟩, ⟨e.hom ≫ biprod.fst⟩, ⟨e.hom ≫ biprod.snd⟩,
    ⟨biprod.inl ≫ e.inv⟩, ⟨biprod.inr ≫ e.inv⟩, ObjectProperty.hom_ext _ (by simp), ObjectProperty.hom_ext _ (by simp), ObjectProperty.hom_ext _ (by simp),
    ObjectProperty.hom_ext _ (by simp)⟩
  refine ⟨biprod.uniqueUpToIso _ _ (b := toSpaces.mapBinaryBicone T) (isBinaryBilimitOfTotal _ ?_)⟩
  have total : T.fst ≫ T.inl + T.snd ≫ T.inr = 𝟙 _ := ObjectProperty.hom_ext _ <| by
    change (e.hom ≫ biprod.fst) ≫ biprod.inl ≫ e.inv + (e.hom ≫ biprod.snd) ≫ biprod.inr ≫ e.inv = 𝟙 _
    simpa [-biprod.total] using congrArg (e.hom ≫ · ≫ e.inv) biprod.total
  simpa using! congrArg toSpaces.map total

end IsFinite
end Sub
end FormsAsCovers.Summit.Robustness
