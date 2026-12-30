import Gln.Results.Clauses.AbelianVarieties.Statements.SubgroupSteps
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.GroupLaws
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.ClosedSubgroupLemmas

set_option autoImplicit false

noncomputable section
namespace MainClauses.AbelianCuspForms
open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry MonObj NeronModelInfra GoodReductionJacobian

namespace PGroups

theorem exists_law {R : Type} [CommRing R] {X G : Scheme.{0}} {f : X ⟶ Spec (.of R)} (L : RelativeGroupLaw R f) (κ : G ⟶ X) [Mono κ]
    (h1 : ∀ {T : Scheme.{0}} (t : T ⟶ Spec (.of R)), ∃ z : SchemeHomOver t (κ ≫ f), NeronModelInfra.schemeHomOverComp z ⟨κ, rfl⟩ = L.one t)
    (hi : ∀ {T : Scheme.{0}} (t : T ⟶ Spec (.of R)) (x : SchemeHomOver t (κ ≫ f)), ∃ z : SchemeHomOver t (κ ≫ f),
      NeronModelInfra.schemeHomOverComp z ⟨κ, rfl⟩ = L.inv t (NeronModelInfra.schemeHomOverComp x ⟨κ, rfl⟩))
    (hm : ∀ {T : Scheme.{0}} (t : T ⟶ Spec (.of R)) (x y : SchemeHomOver t (κ ≫ f)), ∃ z : SchemeHomOver t (κ ≫ f),
      NeronModelInfra.schemeHomOverComp z ⟨κ, rfl⟩ = L.mul t (NeronModelInfra.schemeHomOverComp x ⟨κ, rfl⟩) (NeronModelInfra.schemeHomOverComp y ⟨κ, rfl⟩)) :
    ∃ M : RelativeGroupLaw R (κ ≫ f), Additive' M L ⟨κ, rfl⟩ := by
  choose o ho using @h1
  choose i hi using @hi
  choose m hm using @hm
  have inj : ∀ {T : Scheme.{0}} {t : T ⟶ Spec (.of R)} {x y : SchemeHomOver t (κ ≫ f)},
      NeronModelInfra.schemeHomOverComp x (⟨κ, rfl⟩ : SchemeHomOver (κ ≫ f) f) = NeronModelInfra.schemeHomOverComp y ⟨κ, rfl⟩ → x = y :=
    fun h => Subtype.ext ((cancel_mono κ).1 (congrArg Subtype.val h))
  have nat : ∀ {T T' : Scheme.{0}} {t : T ⟶ Spec (.of R)} {t' : T' ⟶ Spec (.of R)} (ψ : T' ⟶ T) (hψ : ψ ≫ t = t') (x : SchemeHomOver t (κ ≫ f)),
      NeronModelInfra.schemeHomOverComp (GoodReductionJacobian.schemeHomOverComp ψ hψ x) (⟨κ, rfl⟩ : SchemeHomOver (κ ≫ f) f) =
        GoodReductionJacobian.schemeHomOverComp ψ hψ (NeronModelInfra.schemeHomOverComp x ⟨κ, rfl⟩) :=
    fun ψ _ x => Subtype.ext (Category.assoc ψ x.1 κ)
  exact ⟨{
    mul := fun t x y => m t x y
    one := fun t => o t
    inv := fun t x => i t x
    mul_assoc := fun t x y z => inj (by rw [hm, hm, hm, hm, L.mul_assoc])
    one_mul := fun t x => inj (by rw [hm, ho, L.one_mul])
    mul_one := fun t x => inj (by rw [hm, ho, L.mul_one])
    inv_mul_cancel := fun t x => inj (by rw [hm, hi, ho, L.inv_mul_cancel])
    mul_natural := fun t t' ψ hψ x y => inj (by rw [nat, hm, hm, nat, nat, L.mul_natural]) }, fun t x y => hm t x y⟩

theorem exists_lift {R : Type} [CommRing R] {X : Over (Spec (.of R))} {G T : Scheme.{0}} (κ : G ⟶ X.left) (t : T ⟶ Spec (.of R)) (x : Over.mk t ⟶ X) (h : ∃ s, s ≫ κ = x.left) :
    ∃ z : SchemeHomOver t (κ ≫ X.hom), NeronModelInfra.schemeHomOverComp z (⟨κ, rfl⟩ : SchemeHomOver (κ ≫ X.hom) X.hom) = homAsPoint x := by
  obtain ⟨s, hs⟩ := h
  exact ⟨⟨s, by rw [← Category.assoc, hs]; exact Over.w x⟩, Subtype.ext hs⟩

theorem tensorPow_add {X : Scheme.{0}} (𝓛 : X.Modules) (a b : ℕ) : Nonempty (𝓛.tensorPow (a + b) ≅ 𝓛.tensorPow a ⊗ 𝓛.tensorPow b) := by
  induction b with
  | zero => exact ⟨(ρ_ (𝓛.tensorPow a)).symm⟩
  | succ b ih => exact ⟨whiskerRightIso ih.some 𝓛 ≪≫ α_ _ _ _⟩

end PGroups
open PGroups

theorem subgroup_law : St_subgroup_law := by
  intro K _ A
  refine ⟨fun G κ h => ?_, fun B φ hφ => kernel_isSubgroupScheme A B φ hφ⟩
  have := h.1
  refine exists_law (law A.X) κ (fun t => exists_lift κ t 1 (h.2 (Over.mk t)).1) (fun t x => ?_) (fun t x y => ?_)
  · let a : Over.mk t ⟶ A.X := Over.homMk (x.1 ≫ κ) ((Category.assoc _ _ _).trans x.2)
    exact exists_lift κ t a⁻¹ (subgroup_closed h _ a ⟨x.1, rfl⟩).1
  · let a : Over.mk t ⟶ A.X := Over.homMk (x.1 ≫ κ) ((Category.assoc _ _ _).trans x.2)
    let b : Over.mk t ⟶ A.X := Over.homMk (y.1 ≫ κ) ((Category.assoc _ _ _).trans y.2)
    exact exists_lift κ t (a * b) ((subgroup_closed h _ b ⟨y.1, rfl⟩).2 a ⟨x.1, rfl⟩)

theorem tensor_pow : St_tensor_pow := by
  intro X 𝓛
  refine ⟨fun a b => ⟨tensorPow_add 𝓛 a b, ?_⟩, fun 𝓝 e h => ⟨fun x => ?_⟩⟩
  · induction b with
    | zero => exact ⟨Iso.refl _⟩
    | succ b ih => exact ⟨whiskerRightIso ih.some (𝓛.tensorPow a) ≪≫ (tensorPow_add 𝓛 (a * b) a).some.symm⟩
  · obtain ⟨U, hU, ⟨i⟩⟩ := h.1 x
    exact ⟨U, hU, ⟨(Scheme.Modules.pullback U.ι).mapIso e.some ≪≫ i⟩⟩

end MainClauses.AbelianCuspForms
