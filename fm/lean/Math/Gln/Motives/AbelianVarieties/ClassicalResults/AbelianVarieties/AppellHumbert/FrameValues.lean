import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.AppellHumbert.HomogeneousCoordinates

noncomputable section
namespace AbelianMotives.ClassicalResults₂.AppellHumbert₂.Lift
open ShtukaTheory.Abelian CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

theorem pos {g d : ℕ} (U : VersalFamily.Univ g d) (φ : U.R →+* ℂ) : 0 < d := Nat.pos_of_ne_zero fun h => by
  have := U.good.1.map φ
  rw [map_natCast] at this
  exact this.ne_zero (Nat.cast_eq_zero.2 h)

theorem core (h1 : StLine) (h2 : StPull) (h7 : StFunctor) (h9 : StSections) {g N : ℕ} {R : Type} [CommRing R]
    (𝒜 : VersalFamily.Framed g N R) {φ : R →+* ℂ} {X : AV g} (pr : X.A ⟶ 𝒜.A) (hpr : IsPullback pr X.f 𝒜.f (VersalFamily.sp φ))
    {u : Unif X} {T χ τ} (hu : IsAppellHumbertTrivialisation u (pb pr 𝒜.pol) T χ τ) :
    ∃ ϑ : Fin (N + 1) → E g → ℂ, (∀ i, Theta u.Ω T χ (ϑ i)) ∧ LinearIndependent ℂ ϑ ∧
      ∀ w, VersalFamily.IsCoords ((u.e w ≫ pr) ≫ 𝒜.frame.toProj) (ϑ · w) := by
  let σ : Fin (N + 1) → Γ(pb pr 𝒜.pol, ⊤) := fun i => pullbackLocalSection pr (𝒜.frame.σ i)
  have hb : IsSectionBasisOn X.f (pb pr 𝒜.pol) ⊤ σ :=
    (GoodReductionJacobian.AbelianSchemePropertyBundle.sections_finite_projective_basis_pullback_universe_zero 𝒜.L
      𝒜.bundle 𝒜.pol 𝒜.pol_isInvertible 𝒜.pol_veryAmple).2.2.1 𝒜.frame.σ 𝒜.frame_basis ℂ φ _ _ pr hpr
  refine ⟨fun i w => τ w ⊤ (σ i), fun i => h7.theta (σ i) hu, ?_, fun w => ?_⟩
  · refine h9.indep σ hu.inv hu.triv fun c hc => hb.1 (hc.trans ?_)
    refine (Finset.sum_eq_zero fun i _ => ?_).symm
    rw [Pi.zero_apply, map_zero, map_zero, zero_smul]
  · exact isCoords h1 𝒜.frame (h2.push pr 𝒜.pol_isInvertible (hu.triv.isEv w trivial)).1

end AbelianMotives.ClassicalResults₂.AppellHumbert₂.Lift
