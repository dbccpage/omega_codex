import Gln.Results.Clauses.LFunctions.Varieties.Statement
import Gln.Results.Clauses.PadicHodgeTheory.HodgeNumbers.Statement

set_option autoImplicit false

open NumberField AlgebraicGeometry CategoryTheory ReciprocityAllWeights.EtaleCohomologyOfVarieties

namespace MainClauses.ArithmeticGeometry.Variety

open Etale Hodge

def WithHodgeNumbers : Prop :=
  ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (X : Scheme.{0}) (f : X ⟶ Spec (.of k)) (d : ℕ), IsVariety d f → ∃ b P, IsWeilSystem d f b P ∧
    (∃ (n : ℕ) (e : X ⟶ Space k n), IsClosedImmersion e ∧ e ≫ Space.π k n = f) ∧
    ∀ i, ∃ A U D m, IsLFunctionOfCohomology d f (P i) (b := b i) i A U D m ∧
      ∀ (n : ℕ) (e : X ⟶ Space k n), IsClosedImmersion e → e ≫ Space.π k n = f →
        (∀ τ, HasHodgeDecomposition (cone e τ) i ∧ b i = betti (cone e τ) i ∧ D.hodge τ = hodgeTypes (cone e τ) i) ∧
        (∀ v, D.plus v + D.minus v = if Even i then hodgeNumber (cone e v.1.embedding) i (i / 2) else 0) ∧ D.gamma i = gamma e i D.plus D.minus

theorem withHodgeNumbers_of (main : HasseWeilSerre) (hodge : HodgeTate) : WithHodgeNumbers := by
  intro k _ X f d hf
  obtain ⟨b, P, h, each⟩ := main k X f d hf
  refine ⟨b, P, h, (hodge k X f d hf).1, fun i => ?_⟩
  obtain ⟨A, U, D, m, has⟩ := each i
  refine ⟨A, U, D, m, has, fun n e closed eq => ?_⟩
  obtain ⟨-, ⟨c⟩, all⟩ := has
  obtain ⟨⟨σ⟩, all⟩ := all 2
  obtain ⟨ρ, coh⟩ := h.cohomology 2 i
  obtain ⟨dec, tate⟩ := (hodge k X f d hf).2 n e closed eq i
  have tate := (tate 2).2.2.2 _ ρ coh
  obtain ⟨a, rest⟩ := (tate.serre σ).2 D (all c σ ρ coh).realises.factors
  exact ⟨fun τ => ⟨dec τ, tate.rank τ, a τ⟩, rest⟩

end MainClauses.ArithmeticGeometry.Variety
