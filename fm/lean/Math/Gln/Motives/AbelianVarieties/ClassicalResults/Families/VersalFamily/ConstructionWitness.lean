import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.Statements
import Gln.Results.Clauses.AbelianVarieties.WeilPairing.RiemannForm

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.VersalFamily
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonObj Matrix Polynomial NeronModelInfra GoodReductionJacobian
open ShtukaTheory.Abelian (HomologyBasisIndex Qbar GalQ Same HaveSameReduction Near intMat Family IsPrimeOver IsFrob)
open MainClauses.AbelianCuspForms (Coord AbelianScheme IsBaseChange IsForm IsRootSystem Ample Analytic law homAsPoint specAlongRingHom)
open scoped ComplexConjugate

attribute [local instance] MvPolynomial.gradedAlgebra

namespace VersalFamilyExistenceWitness

theorem extend {A B C : Type*} [Nonempty C] {f : A → B} (hf : Function.Injective f) (P : A → C → Prop) (h : ∀ a, ∃ c, P a c) :
    ∃ g : B → C, ∀ a, P a (g (f a)) := by
  choose c hc using h
  exact ⟨Function.extend f c fun _ => Classical.arbitrary C, fun a => by rw [hf.extend_apply]; exact hc a⟩

theorem nonempty_period (g : ℕ) : Nonempty ((HomologyBasisIndex g → ℝ) ≃ₗ[ℝ] E g) :=
  ⟨LinearEquiv.ofFinrankEq _ _ (by
    rw [finrank_real_of_complex, finrank_euclideanSpace_fin, Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin, two_mul])⟩

theorem ofType (h : LType) {g d : ℕ} (hd : 0 < d) (U : Univ g d) {k : Type} [Field k] [IsAlgClosed k] [CharZero k] (φ : U.R →+* k)
    (F : Fibre (toAbelianScheme U.𝒜) φ) : OfType F.B (F.pull U.𝒜.pol) g d :=
  ((h g U.N d U.R k U.𝒜 φ U.hN (Nat.cast_ne_zero.2 hd.ne')).2.1 F).1 (U.good.2 k φ)

variable {ℓ : ℕ} [Fact ℓ.Prime]

theorem choice (h₂ : AbelianSchemeFibreProperties) (h₃ : LType) (h₄ : TateModuleSymplecticBasis₂ ℓ) {g d : ℕ} (hd : ¬ ℓ ∣ d) (U : Univ g d) {ζ : ℕ → Qbar} (hζ : IsRootSystem ℓ ζ) {ε : ℤ}
    (hε : ∀ (g : ℕ) (B : AV ℂ) (𝓛 : B.X.left.Modules), OfType B 𝓛 g d → ∃ u : Unif B g, u.Normal 𝓛 d ε) : Nonempty (Choice ℓ U ζ ε) := by
  have hd0 : 0 < d := Nat.pos_of_ne_zero fun h => hd (h ▸ dvd_zero ℓ)
  have fq (φ : U.R →+* Qbar) : Fibre (toAbelianScheme U.𝒜) φ := ((h₂ g U.N U.R U.𝒜).2.2 Qbar φ).1.some
  have fc (φ : U.R →+* ℂ) : Fibre (toAbelianScheme U.𝒜) φ := ((h₂ g U.N U.R U.𝒜).2.2 ℂ φ).1.some
  choose S hS using fun φ => h₄ g d Qbar (fq φ).B ((fq φ).pull U.𝒜.pol) ζ (Nat.cast_ne_zero.2 (Fact.out : ℓ.Prime).ne_zero) hd
    (ofType h₃ hd0 U φ (fq φ)) hζ
  choose u hu using fun φ => hε g (fc φ).B ((fc φ).pull U.𝒜.pol) (ofType h₃ hd0 U φ (fc φ))
  exact ⟨⟨fq, S, hS, fc, u, hu⟩⟩

theorem data (h₅ : LCoords) (h₆ : LOn) (h₇ : SpecialisationMatrixExists ℓ) (h₈ : LGalBetti ℓ) {g d : ℕ} {U : Univ g d} {ζ : ℕ → Qbar} (hζ : IsRootSystem ℓ ζ) {ε : ℤ}
    (C : Choice ℓ U ζ ε) : Nonempty (Data ℓ U ζ ε) := by
  have iq := (h₆ g d U).1 Qbar
  have ic := (h₆ g d U).1 ℂ
  have := nonempty_period g
  obtain ⟨torsion, htorsion⟩ := extend iq (fun φ (t : (HomologyBasisIndex g → ℚ_[ℓ]) → Fin (U.N + 1) → Qbar) => ∀ a, IsCoords (C.tp φ a ≫ U.𝒜.frame.toProj) (t a))
    fun φ => Classical.skolem.1 fun a => (h₅ U.R Qbar U.N).1 _ inferInstance
  choose gal hgal using fun σ : GalQ => extend iq (fun φ F => C.IsGal σ φ F) fun φ => (h₈ g d U ζ ε C φ).1 σ
  choose red hred using fun v : AbsoluteValue Qbar ℝ => extend (iq.prodMap iq)
    (fun φ F => ∀ p, IsPrimeOver p v → p ≠ ℓ → Near v (U.co φ.1) (U.co φ.2) → C.IsRed v φ.1 φ.2 F ∧ F ∈ symplecticGroup (Fin g) ℤ_[ℓ])
    fun φ => by
      by_cases H : ∃ p, IsPrimeOver p v ∧ p ≠ ℓ ∧ Near v (U.co φ.1) (U.co φ.2)
      · obtain ⟨p, a, b, c⟩ := H
        obtain ⟨F, hF⟩ := h₇ g d U ζ ε C p v φ.1 φ.2 hζ a b c
        exact ⟨F, fun _ _ _ _ => hF⟩
      · exact ⟨1, fun p a b c => (H ⟨p, a, b, c⟩).elim⟩
  obtain ⟨period, hperiod⟩ := extend ic (fun φ P => P = (C.unif φ).period) fun φ => ⟨_, rfl⟩
  obtain ⟨theta, htheta⟩ := extend ic (fun φ (t : E g → Fin (U.N + 1) → ℂ) => ∀ w, IsCoords (C.up φ w ≫ U.𝒜.frame.toProj) (t w))
    fun φ => Classical.skolem.1 fun a => (h₅ U.R ℂ U.N).1 _ inferInstance
  choose betti hbetti using fun e : Qbar →+* ℂ => extend iq (fun φ F => C.IsBetti φ e F) fun φ => (h₈ g d U ζ ε C φ).2 e
  exact ⟨⟨C, torsion, gal, fun v x y => red v (x, y), period, theta, fun x e => betti e x, htorsion, hgal,
    fun {p v} φ φ' => hred v (φ, φ') p, hperiod, htheta, fun φ e => hbetti e φ⟩⟩

end VersalFamilyExistenceWitness

theorem witness (ℓ : ℕ) [Fact ℓ.Prime] (h₁ : VersalFamilyExists) (h₂ : AbelianSchemeFibreProperties) (h₃ : LType) (h₄ : TateModuleSymplecticBasis₂ ℓ) (h₅ : LCoords) (h₆ : LOn) (h₇ : SpecialisationMatrixExists ℓ)
    (h₈ : LGalBetti ℓ) : HWitness ℓ := by
  rintro d hd ⟨ε, hε, H⟩
  have hd0 : 0 < d := Nat.pos_of_ne_zero fun h => hd (h ▸ dvd_zero ℓ)
  obtain ⟨ζ, hζ⟩ := (MainClauses.AbelianCuspForms.form Qbar ℓ (Nat.cast_ne_zero.2 (Fact.out : ℓ.Prime).ne_zero)).1
  choose U hU using fun g => h₁ g d hd0
  exact ⟨⟨ζ, hζ, ε, hε, U, fun g => (hU g).some,
    fun g => (VersalFamilyExistenceWitness.data h₅ h₆ h₇ h₈ hζ (VersalFamilyExistenceWitness.choice h₂ h₃ h₄ hd (U g) hζ H).some).some⟩⟩

end AbelianMotives.ClassicalResults₂.VersalFamily
