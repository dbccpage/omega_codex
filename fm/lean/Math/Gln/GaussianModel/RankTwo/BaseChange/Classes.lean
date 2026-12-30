import Gln.GaussianModel.RankTwo.BaseChange.Defs
import Gln.GaussianModel.RankTwo.TameSystems.Basic
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

noncomputable section
namespace RankTwoForms.Surf
open GaussianFoundations GaussianFoundations.Galois Maass
open scoped RealInnerProductSpace

variable {k : Lin} [Tensor k] [Complete k] (S : Surf k)

def degrees (X : Sys (Fun k)) (i : Fin 2) : ℝ := S.V.family.degree i (S.V.family.cls fun _ => X)

structure Primitive where
  H : Type
  [group : NormedAddCommGroup H]
  [space : InnerProductSpace ℝ H]
  [complete : CompleteSpace H]
  of : Sys (Fun k) → H
  dense : (Submodule.span ℝ (.range of)).topologicalClosure = ⊤
  inter (X Y : Sys (Fun k)) : S.V.family.inter ((S.V.family.cls fun _ => X) * S.V.family.cls fun _ => Y) =
    S.degrees X 0 * S.degrees Y 1 + S.degrees X 1 * S.degrees Y 0 - 2 * ⟪of X, of Y⟫
  proj : S.V.family.Cl →ₗ[ℝ] H
  proj_cls (X : Sys (Fun k)) : proj (S.V.family.cls fun _ => X) = of X
  inter_proj (X : Sys (Fun k)) (ξ : S.V.family.Cl) : S.V.family.inter ((S.V.family.cls fun _ => X) * ξ) =
    S.degrees X 0 * S.V.family.degree 1 ξ + S.degrees X 1 * S.V.family.degree 0 ξ - 2 * ⟪of X, proj ξ⟫
  sq_le (ξ : S.V.family.Cl) : S.V.family.inter (ξ * ξ) ≤ 2 * (S.V.family.degree 0 ξ * S.V.family.degree 1 ξ - ‖proj ξ‖ ^ 2)

open Varieties in
theorem nonempty_primitive : Nonempty S.Primitive := by
  let 𝓕 := S.V.family
  obtain ⟨p, e⟩ : ∃ p : 𝓕.Cl →ₗ[ℝ] UniformSpace.Completion 𝓕.Cl, ∀ ξ η : 𝓕.Cl,
      𝓕.inter (ξ * η) = 𝓕.degree 0 ξ * 𝓕.degree 1 η + 𝓕.degree 1 ξ * 𝓕.degree 0 η - 2 * ⟪p ξ, p η⟫ := by
    refine ⟨UniformSpace.Completion.toComplₗᵢ.toLinearMap ∘ₗ ((√2)⁻¹ • (.id - ∑ i, (𝓕.degree i).smulRight (𝓕.ruling i))), fun ξ η => ?_⟩
    simp only [LinearMap.comp_apply, LinearIsometry.coe_toLinearMap, UniformSpace.Completion.coe_toComplₗᵢ, UniformSpace.Completion.inner_coe]
    simp [inner_eq_dot, ← dot_apply, dot_rulings, dot_comm ξ (𝓕.ruling _), dot_ruling, degree_ruling]
    field_simp; simp; ring
  let H := (Submodule.span ℝ (.range fun X => p (𝓕.cls fun _ => X))).topologicalClosure
  let f X : H := ⟨p (𝓕.cls fun _ => X), subset_closure (Submodule.subset_span ⟨X, rfl⟩)⟩
  refine ⟨H, f, ?_, fun _ _ => e _ _, H.orthogonalProjectionOnto.toLinearMap ∘ₗ p, fun X => H.orthogonalProjectionOnto_mem_subspace_eq_self (f X), fun X ξ => ?_, fun ξ => ?_⟩
  · refine top_unique fun v _ => closure_subtype.2 ?_
    change v.1 ∈ closure (Submodule.map H.subtype (.span ℝ (.range f)) : Set _)
    rw [Submodule.map_span, ← Set.range_comp]
    exact v.2
  · exact (e _ _).trans (congrArg (_ - 2 * ·) (H.inner_orthogonalProjectionOnto_eq_of_mem_left (f X) (p ξ)).symm)
  · have : ‖(H.orthogonalProjectionOnto.toLinearMap ∘ₗ p) ξ‖ ^ 2 ≤ ‖p ξ‖ ^ 2 := by gcongr; exact H.norm_orthogonalProjectionOnto_apply_le _
    linarith [e ξ ξ, real_inner_self_eq_norm_sq (p ξ)]

@[irreducible] def primitive : S.Primitive := S.nonempty_primitive.some

def Prim : Type := S.primitive.H

instance : NormedAddCommGroup S.Prim := S.primitive.group
instance : InnerProductSpace ℝ S.Prim := S.primitive.space
instance : CompleteSpace S.Prim := S.primitive.complete

abbrev SystemClass₂ : Type := (Fin 2 → ℝ) × S.Prim

def cls (X : Sys (Fun k)) : S.SystemClass₂ := (S.degrees X, S.primitive.of X)

variable {S}

def dot (α β : S.SystemClass₂) : ℝ := α.1 0 * β.1 1 + α.1 1 * β.1 0 - 2 * ⟪α.2, β.2⟫

def Nef (α : S.SystemClass₂) : Prop := α ∈ closure (.range S.cls)

def IsTrue (D : S.Prim) : Prop := ∃ a, Nef (a, D) ∧ Nef (a, -D)

variable (S) in
def chern (Y : (Fun k).Sub Unit) : S.SystemClass₂ := (1 - rk Y) • S.cls (sys ⊤ Y)

theorem dot_cls (X Y : Sys (Fun k)) : dot (S.cls X) (S.cls Y) = S.V.family.inter ((S.V.family.cls fun _ => X) * S.V.family.cls fun _ => Y) :=
  (S.primitive.inter X Y).symm

end RankTwoForms.Surf
