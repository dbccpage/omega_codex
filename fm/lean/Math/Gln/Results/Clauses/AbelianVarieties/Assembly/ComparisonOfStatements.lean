import Gln.Motives.Shtukas.AbelianVarieties.Statement.Hypotheses
import Gln.Results.Clauses.AbelianVarieties.Statements.Hypotheses

set_option autoImplicit false

noncomputable section
namespace MainClauses.AbelianCuspForms.Bridge

section varieties
variable {K : Type} [Field K]

abbrev toCol (A : ShtukaTheory.Abelian.AbelianVariety K) : MainClauses.AbelianCuspForms.AbelianVariety K :=
  @MainClauses.AbelianCuspForms.AbelianVariety.mk K _ A.X A.group A.proper A.integral

abbrev toAbelianVarietyModel (A : MainClauses.AbelianCuspForms.AbelianVariety K) : ShtukaTheory.Abelian.AbelianVariety K :=
  @ShtukaTheory.Abelian.AbelianVariety.mk K _ A.X A.grp A.isProper A.geomIntegral

variable {L : Type} [Field L] [Algebra K L] {ℓ : ℕ} [Fact ℓ.Prime] {V : Type} [AddCommGroup V] [Module ℚ_[ℓ] V]
  {ρ : Representation ℚ_[ℓ] (L ≃ₐ[K] L) V}

def tateToCol {A : ShtukaTheory.Abelian.AbelianVariety K} (S : ShtukaTheory.Abelian.TateModule A ρ) : MainClauses.AbelianCuspForms.TateModule (toCol A) ρ :=
  ⟨S.point, S.point_add, S.range, S.kernel, S.galois⟩

def tateModuleToModel {A : MainClauses.AbelianCuspForms.AbelianVariety K} (S : MainClauses.AbelianCuspForms.TateModule A ρ) : ShtukaTheory.Abelian.TateModule (toAbelianVarietyModel A) ρ :=
  ⟨S.point, S.point_add, S.range, S.kernel, S.galois⟩

def tateModuleOfModel {A : MainClauses.AbelianCuspForms.AbelianVariety K} (S : ShtukaTheory.Abelian.TateModule (toAbelianVarietyModel A) ρ) : MainClauses.AbelianCuspForms.TateModule A ρ :=
  ⟨S.point, S.point_add, S.range, S.kernel, S.galois⟩
end varieties

theorem isGaloisRepK {K : Type} [Field K] [NumberField K] {k V : Type} [Field k] [TopologicalSpace k] [AddCommGroup V] [Module k V]
    {ρ : Representation k (MainClauses.AbelianCuspForms.GaloisGroup K) V} (h : MainClauses.AbelianCuspForms.IsAlmostUnramifiedGaloisRep ρ) : Weights.Statement.IsNumberFieldGaloisRepresentation ρ :=
  ⟨h.continuous, h.unramified⟩

end MainClauses.AbelianCuspForms.Bridge

namespace MainClauses.AbelianCuspForms

theorem twoAdic_hypothesis_of_shtuka_formulation : ShtukaTheory.Abelian.TheoremB 2 → MainClauses.AbelianCuspForms.TheoremB 2 := by
  intro h K V _ _ _ _ _ ρ hρ hs hm
  have hm' : Weights.Statement.MostlySmallOverNumberField ρ (1 / 2) := hm
  obtain ⟨V₀, V₁, hc, hf, n, A, hn, ⟨S⟩⟩ := h K V ρ (MainClauses.AbelianCuspForms.Bridge.isGaloisRepK hρ) hs hm'
  exact ⟨V₀, V₁, hc, hf, n, MainClauses.AbelianCuspForms.Bridge.toCol A, hn, ⟨MainClauses.AbelianCuspForms.Bridge.tateToCol S⟩⟩

theorem citedAbelianVarietyFacts_of_cited : ShtukaTheory.Abelian.NumberFieldAbelianVarietyTheorems → MainClauses.AbelianCuspForms.CitedAbelianVarietyFacts := by
  intro h K _ _ A
  have hA : ShtukaTheory.Abelian.AbelianVariety.AbelianVarietyTheorems (MainClauses.AbelianCuspForms.Bridge.toAbelianVarietyModel A) := (h K).2 (MainClauses.AbelianCuspForms.Bridge.toAbelianVarietyModel A)
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨g, r, hg, H⟩ := hA.homology
    refine ⟨g, r, hg, ?_⟩
    intro ℓ _
    obtain ⟨ρ, S, hc, hS⟩ := H ℓ
    exact ⟨ρ, MainClauses.AbelianCuspForms.Bridge.tateModuleOfModel S, hc, hS⟩
  · intro ℓ _ n ρ S
    exact hA.semisimple (MainClauses.AbelianCuspForms.Bridge.tateModuleToModel S)
  · intro ℓ _ n ρ S u hu
    exact hA.tate (MainClauses.AbelianCuspForms.Bridge.tateModuleToModel S) u hu

theorem of_known : ShtukaTheory.Abelian.AbelianVarietyHypotheses → (ShtukaTheory.Abelian.AbelianVarietyHypotheses → ShtukaTheory.Abelian.TheoremB 2) →
    MainClauses.AbelianCuspForms.CitedAbelianVarietyFacts ∧ MainClauses.AbelianCuspForms.TheoremB 2 :=
  fun hK hB => ⟨MainClauses.AbelianCuspForms.citedAbelianVarietyFacts_of_cited hK.numberFieldTheorems, MainClauses.AbelianCuspForms.twoAdic_hypothesis_of_shtuka_formulation (hB hK)⟩

end MainClauses.AbelianCuspForms
