import Gln.Results.AllFields.Descent.ArithmeticRepresentations
import Gln.Results.Clauses.NumberFields.ReciprocityModels.Main
import Gln.Results.Clauses.GaloisRepresentations.WeightMonodromy.Main
import Gln.Results.Clauses.AutomorphicForms.CuspFormCorrespondence.GaloisMain

set_option autoImplicit false

open NumberField IsDedekindDomain Filter

namespace MainClauses.ArithmeticGeometry.DescentOverNumberFields
open CharactersWithLocalConditions (Fld Qb)
open Model (Geometric IsTransport comp_symm semisimple_iff)

variable {F : Type} [Field F] [NumberField F] {ℓ r : ℕ} [Fact ℓ.Prime] {ι : PadicAlgCl ℓ ≃+* ℂ} {ρ : Galois F (PadicAlgCl ℓ) r}

variable (ρ) in
def HasArithmeticConstituents : Prop := ∃ (s : ℕ) (n : Fin s → ℕ) (τ : ∀ j, Galois F (PadicAlgCl ℓ) (n j)),
  (∀ g, (ρ g).val.charpoly = ∏ j, (τ j g).val.charpoly) ∧ ∀ j, Continuous (τ j) ∧ IsIrreducible (τ j) ∧ ∃ w m, HasArithmeticTwist (τ j) w m

theorem HasArithmeticConstituents.comp {K : Type} [Field K] [NumberField K] {σ : K ≃+* F} {θ} (t : IsTransport σ θ) :
    HasArithmeticConstituents ρ → HasArithmeticConstituents (ρ.comp θ.toMonoidHom) := fun ⟨s, n, τ, u, v⟩ =>
  ⟨s, n, fun j => (τ j).comp θ.toMonoidHom, fun g => u (θ g), fun j => ⟨(v j).1.comp t.continuous, (semisimple_iff θ _).2.2 (v j).2.1,
    (v j).2.2.imp fun _ => .imp fun _ => .comp t⟩⟩

variable {k : Fld} [NumberField k] {σ : k ≃+* F}

variable (ρ) in
theorem exists_transport {χ} (x : Field.IsChart σ χ) : ∃ (i : Qb ≃ₐ[k] AlgebraicClosure k) (θ : _), IsTransport σ θ ∧
    ρ.comp χ.toMonoidHom = (ρ.comp θ.toMonoidHom).comp i.autCongr.toMonoidHom := (Etale.nonempty_equiv k).elim fun i =>
  ⟨i, _, ((Field.st_galois F k σ).2.2.2.2 χ x).1 i, MonoidHom.ext fun g => congrArg (fun y => ρ (χ y)) (i.autCongr.symm_apply_apply g).symm⟩

section
variable {θ : Gal(AlgebraicClosure k/k) ≃* Gal(AlgebraicClosure F/F)} (t : IsTransport σ θ)
include t

omit [NumberField F] [NumberField k] in
theorem geometric_iff : Geometric ρ ↔ IsGeometric (ρ.comp θ.toMonoidHom) :=
  (Model.geometric_iff t).trans ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2, h.3⟩⟩

variable (i : Qb ≃ₐ[k] AlgebraicClosure k) (c : Continuous ρ) (ss : IsSemisimple ρ)
include c ss

theorem geometric_iff_arithmetic : Geometric ρ ↔ GeneralLinearForms.MainStatements₂.Arithmetic (K := F) ⟨ρ, c⟩ :=
  have D := (galois_rep_definitions_comparison_holds k).2.2.1 ℓ r ⟨ρ.comp θ.toMonoidHom, c.comp t.continuous⟩ fun W => (semisimple_iff θ ρ).1.2 ss W
  (geometric_iff t).trans ((arithmetic_iff t c).trans D.1).symm

include i

theorem geometric_iff_constituents (ι : PadicAlgCl ℓ ≃+* ℂ) : Geometric ρ ↔ HasArithmeticConstituents ρ :=
  have M := (WeightMonodromyEveryPrime.fontaineMazur k i ℓ ι r (ρ.comp θ.toMonoidHom) (c.comp t.continuous) ((semisimple_iff θ ρ).1.2 ss)).1.out 1 6
  (geometric_iff t).trans (M.trans ⟨fun h => comp_symm (θ := θ) (ρ := ρ) ▸ HasArithmeticConstituents.comp t.symm h, .comp t⟩)

theorem geometric_of_companion {ℓ₁ : ℕ} [Fact ℓ₁.Prime] {ι₁ : PadicAlgCl ℓ₁ ≃+* ℂ} {ρ₁ : Galois F (PadicAlgCl ℓ₁) r} (g : Geometric ρ₁)
    (h : ∀ᶠ v : HeightOneSpectrum (𝓞 F) in cofinite, ∀ 𝔓 : Ideal (𝓞 (AlgebraicClosure F)), 𝔓.IsMaximal → 𝔓.LiesOver v.asIdeal → ∀ g, IsFrobenius v 𝔓 g →
      (ρ g⁻¹).val.charpoly.map ι.toRingHom = (ρ₁ g⁻¹).val.charpoly.map ι₁.toRingHom) : Geometric ρ := by
  have M := (WeightMonodromyEveryPrime.fontaineMazur k i ℓ ι r (ρ.comp θ.toMonoidHom) (c.comp t.continuous) ((semisimple_iff θ ρ).1.2 ss)).1.out 1 5
  exact (geometric_iff t).2 (M.2 ⟨ℓ₁, ‹_›, ι₁, _, (geometric_iff t).1 g, (Model.eventually_equiv (AutomorphicRepresentationsGL.plE σ) _).1
    (h.mono fun v => (forall_frobenius t (fun g => (ρ g).val.charpoly.map ι.toRingHom = (ρ₁ g).val.charpoly.map ι₁.toRingHom) v).1)⟩)
end

theorem st_fontaineMazur : St_fontaineMazur := fun a ε rec L F _ _ ℓ r _ ι ρ c ss => by
  have R := modelsAdic.2 a ε rec L F ℓ r ι
  have has {k : Fld} [NumberField k] (σ : k ≃+* F) (ψ) := (((models.2.2.2.2 a ε rec L).1 k F σ).1.isobaric r ψ).2.1.1
  have M {k : Fld} [NumberField k] {σ : k ≃+* F} {θ} (t : IsTransport σ θ) (i) :=
    WeightMonodromyEveryPrime.fontaineMazur k i ℓ ι r (ρ.comp θ.toMonoidHom) (c.comp t.continuous) ((semisimple_iff θ ρ).1.2 ss)
  obtain ⟨k, _, ⟨σ⟩⟩ := Model.inputs.models.1 F
  obtain ⟨χ, x⟩ := (Field.st_galois F k σ).2.2.2.1
  obtain ⟨i, θ, t, e⟩ := exists_transport ρ x
  refine ⟨?_, fun w => ?_⟩
  · tfae_have 1 → 2 := fun g => (R.automorphic ρ g ss).imp fun ψ h => ⟨h.1, (R.cuspidal ρ ψ g ss h.1 h.2).1, h.2⟩
    tfae_have 2 → 1 := fun ⟨ψ, I, u, m⟩ => by
      obtain ⟨A, h⟩ := has σ ψ I
      obtain ⟨g, v, n, -⟩ := (R.models k σ).2.2 θ ρ ψ A t h
      have b := (M t i).1.out 1 2
      exact g.2 (b.2 ⟨A, v.1 u, n.1 m⟩)
    tfae_have 1 → 4 := fun g => (R.automorphic ρ g ss).imp fun ψ ⟨I, m⟩ k _ σ χ x => (has σ ψ I).imp fun A h => by
      obtain ⟨i, θ, t, e⟩ := exists_transport ρ x
      rw [e]
      exact ⟨h, ((R.models k σ).2.2 θ ρ ψ A t h).2.2.2 g ss m i⟩
    tfae_have 4 → 3 := fun ⟨ψ, h⟩ => by
      obtain ⟨A, -, ⟨wt, ex⟩, -⟩ := h k σ χ x
      exact ⟨k, ‹_›, σ, χ, A, wt, x, ex⟩
    tfae_have 3 → 1 := fun ⟨k, _, σ, χ, A, wt, x, ex⟩ => by
      obtain ⟨i, θ, t, e⟩ := exists_transport ρ x
      have b := (M t i).1.out 1 3
      rw [geometric_iff t, b, ← e]
      exact ⟨A, wt, ex⟩
    tfae_have 1 → 5 := fun g k _ σ θ i t => by
      have b := (M t i).1.out 1 4
      refine (b.1 ((geometric_iff t).1 g)).imp fun 𝒮 h => ⟨h.1, fun ℓ₁ _ ι₁ => ?_⟩
      obtain ⟨τ, m⟩ := h.2 ℓ₁ ι₁
      obtain ⟨τ, rfl⟩ := exists_comp θ τ
      exact ⟨τ, m⟩
    tfae_have 5 → 1 := fun h => (h k σ θ i t).elim fun _ m => (geometric_iff t).2 m.1.geometric
    tfae_have 1 ↔ 6 := ⟨fun g => ⟨ℓ, ‹_›, ι, ρ, g, .of_forall fun _ _ _ _ _ _ => rfl⟩, fun ⟨_, _, _, _, g, h⟩ => geometric_of_companion t i c ss g h⟩
    tfae_have 1 ↔ 7 := geometric_iff_constituents t i c ss ι
    tfae_have 1 ↔ 8 := geometric_iff_arithmetic t c ss
    tfae_finish
  · rw [geometric_iff t, (((Field.st_galois F k σ).2.2.2.2 χ x).2.2 ℓ r ρ).2.1, e, (M t i).2]
    exact exists_congr fun m => (hasArithmeticTwist_iff t).symm

end MainClauses.ArithmeticGeometry.DescentOverNumberFields
