import Gln.GaussianModel.QuaternionForms.LocalFactors.ExplicitFormulaFields
import Gln.GaussianModel.QuaternionForms.LocalFactors.MotiveExtensions

noncomputable section
namespace QuaternionForms
open GaussianFoundations Laurent Set Function Translations
variable {K : Type} [CField K] {α : Translations K Flow.line}

section
variable {Λ : Lin} [World Λ] [Integers.Large Λ] {Θ : Integers.Theta Λ} {φ : OpsIn K Λ} (h : φ.PresentsCover Θ.cover α)
include h

theorem theoremC (H : α.Hypothesis) (m : Modularity) : α.LocalGroupsTheorem univ := have := h.integral; H.theoremC fun p _ => H.prime m p

theorem theoremC_weak (H : α.Hypothesis) : α.LocalGroupsTheorem ∅ := have := h.integral; H.theoremC nofun

theorem theoremC_of_motives [Sheaves Λ] [Places Λ] {F} (T : SlidingFunctions.FrobeniusSystemProperties Θ F) : α.LocalGroupsTheorem univ := have := h.integral; (h.hypothesis T).theoremC fun p _ => h.hasSpin T p

end

theorem theoremC_exists : ∃ (Λ : Lin) (_ : World Λ) (_ : Integers.Large Λ) (Θ : Integers.Theta Λ) (K : Type) (_ : CField K) (α : Translations K Flow.line)
    (φ : OpsIn K Λ), φ.PresentsCover Θ.cover α ∧ α.Hypothesis ∧ α.LocalGroupsTheorem univ := by
  obtain ⟨Λ, _, _, _, Θ, F, l, -, T, -⟩ := Fourth.main
  obtain ⟨K, _, α, φ, h⟩ := exists_presentsCover Θ.cover
  exact ⟨Λ, _, l, Θ, K, _, α, φ, h, h.hypothesis T, theoremC_of_motives h T⟩

variable (α) in
theorem Translations.exists_closure : ∃ (L G : Type) (_ : CField L) (_ : Group G) (_ : TopologicalSpace G) (β : Translations L (Flow.line × G)) (i : K →ₒ L),
    AlgClosed L ∧ IsTopologicalGroup G ∧ CompactSpace G ∧ β.Extends α i (.fst _ G) := by
  have o := AlgClosure.galois K
  let _ := CField.along _ o.constants
  obtain ⟨γ, e, c⟩ : ∃ γ : OpAction Flow.line (AlgClosure K), (∀ t a, γ t (AlgClosure.emb K a) = AlgClosure.emb K (α t⁻¹ a)) ∧
      ∀ t d a, γ t (AlgClosure.action K d a) = AlgClosure.action K d (γ t a) := o.exists_flow (AlgClosure.faithful K)
    (⟨fun t => α t⁻¹, by simp, by simp [α.mul_apply], fun a => (α.continuous a).comp continuous_inv⟩ : OpAction Flow.line K)
  refine ⟨AlgClosure K, AbsGal K, _, _, _, ⟨fun σ => (γ σ.1⁻¹).comp (AlgClosure.action K σ.2⁻¹), by simp, by simp [OpAction.mul_apply, c], ?_, fun a => ?_, fun σ h => ?_⟩,
    AlgClosure.emb K, inferInstance, inferInstance, inferInstance, Prod.fst_surjective, isProperMap_fst_of_compactSpace.isCompact_preimage isCompact_singleton, .rfl,
    by simp [o.fixes, e], fun h => o.mem_range.2 fun d => by simpa using h (1, d⁻¹) rfl⟩
  · rintro σ _ ⟨a, m, rfl⟩; exact (congrArg _ (o.fixes _ a)).trans ((e ..).trans (congrArg _ (α.const _ m)))
  · exact continuous_prod_of_continuous_lipschitzWith' (fun x : Flow.line × _ => γ x.1 x.2) 1 (fun t => (γ t).isometry.lipschitzWith) γ.continuous |>.comp
      (continuous_inv.prodMap (((AlgClosure.action K).continuous a).comp continuous_inv))
  have : σ.1 = 1 := α.faithful _ fun a => (AlgClosure.emb K).injective (by simpa [o.fixes, e] using h (AlgClosure.emb K a))
  exact Prod.ext this (inv_eq_one.1 (AlgClosure.faithful K _ (by simpa [this] using h)))

end QuaternionForms
