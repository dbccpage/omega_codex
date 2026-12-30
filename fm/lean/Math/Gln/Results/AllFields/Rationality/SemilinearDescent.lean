import Gln.Reciprocity.LocalLanglands.Conjugates.FixedLine
import Gln.Reciprocity.AllWeights.AutomorphicForms.GaloisConjugates.ComplexAutomorphisms

set_option autoImplicit false

namespace SectionsAndComplements.Close.RationalityOfParameters
open AutomorphicComparison (Rp)
open LocalLanglandsTheory.ConjugatesUnderAutComplex (IsDefinedOver)

theorem definedOver_of_fixed {H : Type} [Group H] {ρ : Rp H} (irr : SymplecticTransfer.Irred ρ.π) {y : ρ.Y} (y0 : y ≠ 0) (Γ : Set (ℂ ≃+* ℂ)) (E : IntermediateField ℚ ℂ)
    (fix : ∀ a, (∀ γ ∈ Γ, γ a = a) → a ∈ E)
    (h : ∀ γ ∈ Γ, ∃ e : ρ.Y →+ ρ.Y, (∀ (c : ℂ) z, e (c • z) = γ c • e z) ∧ (∀ g z, e (ρ.π g z) = ρ.π g (e z)) ∧ e y = y) : IsDefinedOver ρ E := by
  classical
  obtain ⟨l, h1⟩ := Module.Projective.exists_dual_eq_one ℂ y0
  obtain ⟨I, a, -, hs, hi⟩ := exists_linearIndependent' ℂ fun g => ρ.π g y
  have s : Submodule.span ℂ (Set.range fun g => ρ.π g y) = ⊤ := LocalLanglandsTheory.ConjugatesUnderAutComplex.top_of_mem irr h1 _
    (fun g _ hz => (Submodule.span_le (p := Submodule.comap (ρ.π g) (.span ℂ (Set.range fun g => ρ.π g y)))).2 (by rintro _ ⟨k, rfl⟩; exact Submodule.subset_span ⟨g * k, by simp⟩) hz)
    (Submodule.subset_span ⟨1, by simp⟩)
  obtain ⟨b, hb⟩ : ∃ b : Module.Basis I ℂ ρ.Y, ∀ i, b i = ρ.π (a i) y := ⟨.mk hi (hs.trans s).ge, Module.Basis.mk_apply _ _⟩
  refine ⟨I, b, fun g i j => fix _ fun σ hσ => ?_⟩
  obtain ⟨e, he, hg, ht⟩ := h σ hσ
  have eb (i) : e (b i) = b i := by rw [hb, hg, ht]
  have r (z) : b.repr (e z) j = σ (b.repr z j) := by
    obtain ⟨c, rfl⟩ := b.repr.symm.surjective z
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add c d hc hd => simp only [map_add, Finsupp.add_apply, hc, hd]
    | single i c => by_cases q : i = j <;> simp [he, eb, q]
  rw [← r, hg, eb]

end SectionsAndComplements.Close.RationalityOfParameters
