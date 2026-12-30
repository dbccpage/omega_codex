import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Covers.SubspaceLimits
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.FreeAction.TwistedBaseChange

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Robustness.Covers
open CategoryTheory GaussianFoundations QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Filter Topology Summit.Model Summit.Model.Over Tests.Filtration MulOpposite
open GaussianFoundations.Laurent hiding reach
open scoped ENNReal
local notation "I" => ℕ × ℕ × ℕ

variable {K V V' : Type} [OpField K] [AddCommGroup V] [Module Kᵐᵒᵖ V] [AddCommGroup V'] [Module Kᵐᵒᵖ V'] (γ : 𝔖)

theorem exists_perm (J J' : Site ↪ Site) : ∃ γ : 𝔖, ∀ {K : Type} [OpField K] (c : K), γ • ev (QuaternionForms.move J c) = ev (QuaternionForms.move J' c) := by
  have large (J : Site ↪ Site) : Cardinal.mk ↥(Set.range (J.trans TestsBoundedBy.even))ᶜ = .mk Site := (Cardinal.mk_set_le _).antisymm
    ((Cardinal.mk_range_eq _ TestsBoundedBy.odd.injective).ge.trans (Cardinal.mk_le_mk_of_subset (disjoint_halves.mono_left (Set.range_comp_subset_range ..)).subset_compl_left))
  let e := Equiv.ofInjective _ (J.trans TestsBoundedBy.even).injective
  obtain ⟨γ, eq⟩ := Cardinal.extend_function (e.symm.toEmbedding.trans (J'.trans TestsBoundedBy.even)) (Cardinal.eq.1 (by
    rw [large, show Set.range (e.symm.toEmbedding.trans (J'.trans TestsBoundedBy.even)) = _ from e.symm.surjective.range_comp ⇑(J'.trans TestsBoundedBy.even), large]))
  refine ⟨γ, fun c => (congrArg _ (Transport.move_trans ..)).trans (.trans ?_ (Transport.move_trans ..).symm)⟩
  exact Variety.smul_move (fun s => (eq (e s)).trans (by simp)) c

def Sited (_ : 𝔖) (V : Type) : Type := V

instance : AddCommGroup (Sited γ V) := ‹AddCommGroup V›
instance : Module Kᵐᵒᵖ (Sited γ V) := .compHom V (MulSemiringAction.toRingHom 𝔖 K γ).op

def site : Submodule Kᵐᵒᵖ V ≃o Submodule Kᵐᵒᵖ (Sited γ V) where
  toFun A := ⟨A.toAddSubmonoid, fun _ _ => A.smul_mem _⟩
  invFun A := ⟨A.toAddSubmonoid, fun c (v : V) m => (congrArg (fun c : K => (op c • v : V) ∈ A) (smul_inv_smul γ c.unop)).mp (A.smul_mem (op (γ⁻¹ • c.unop)) m)⟩
  map_rel_iff' := .rfl

def siteMap (f : V →ₗ[Kᵐᵒᵖ] V') : Sited γ V →ₗ[Kᵐᵒᵖ] Sited γ V' := ⟨f.toAddHom, fun _ => f.map_smul _⟩

def siteEnd : Module.End Kᵐᵒᵖ V →+* Module.End Kᵐᵒᵖ (Sited γ V) := .mk' ⟨⟨siteMap γ, rfl⟩, fun _ _ => rfl⟩ fun _ _ => rfl

theorem Rk_site (A B : Submodule Kᵐᵒᵖ V) : Rk (site γ A) (site γ B) = Rk A B :=
  (Free.Rk_transport (M := Sited γ V) (N := V) (MulSemiringAction.toRingEquiv 𝔖 K γ) (.refl V) (fun _ _ => rfl) (X := site γ A) (Y := site γ B) (fun _ => .rfl) fun _ => .rfl).symm

theorem closed_sited (h : Saturated (⊥ : Submodule Kᵐᵒᵖ V)) : Saturated (⊥ : Submodule Kᵐᵒᵖ (Sited γ V)) :=
  fun A z => h ((Rk_site γ ((site γ).symm A) ⊥).symm.trans z)

end FormsAsCovers.Summit.Robustness.Covers
