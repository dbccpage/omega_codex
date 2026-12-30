import Gln.Results.Clauses.NumberFields.HasseWeilTransport.Steps
import Gln.Results.Clauses.NumberFields.HasseWeilTransport.Schemes
import Gln.Results.Clauses.NumberFields.HasseWeilTransport.LocalRings

set_option autoImplicit false

open NumberField IsDedekindDomain AlgebraicGeometry CategoryTheory ReciprocityAllWeights.EtaleCohomologyOfVarieties

namespace MainClauses.ArithmeticGeometry.Field
open CharactersWithLocalConditions (Fld Qb)
open AutomorphicRepresentationsGL (plE)
open UnitarySimilitudeShimura (spectrumMap₂)

namespace Geometry

variable {F : Type} [Field F] [NumberField F] {k : Fld} [NumberField k] (σ : k ≃+* F) (v : HeightOneSpectrum (𝓞 F))

variable {X Y : Scheme.{0}} {f : X ⟶ Spec (.of F)} {d : ℕ}

theorem model {f₀ : Y ⟶ Spec (.of (Localization.AtPrime v.asIdeal))} (h : IsModelAt d f v f₀) :
    Etale.IsModelAt d (toModel f σ) (plE σ v) (f₀ ≫ spectrumMap₂ (loc σ v).toRingHom) := by
  obtain ⟨h₀, φ, p, sq⟩ := h
  exact ⟨variety _ h₀, p, square (loc σ v) σ (toK_plE_eq_loc σ v φ) sq⟩

theorem good : HasGoodReduction d f v ↔ Etale.HasGoodReduction d (toModel f σ) (plE σ v) :=
  ⟨fun ⟨Y, _, h⟩ => ⟨Y, _, model σ v h⟩, fun ⟨Y, _, h₀, p, sq⟩ =>
    ⟨Y, _, variety (loc σ v).symm h₀, localRingToField σ v, p, square_back (loc σ v) σ (toK_plE_eq_loc σ v (localRingToField σ v)) sq⟩⟩

theorem chart {θ} (h : IsChart σ θ) (ℓ r i : ℕ) [Fact ℓ.Prime] (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)) :
    IsCohomology f i ρ ↔ IsCohomology (toModel f σ) i (ρ.comp θ.toMonoidHom) := by
  obtain ⟨J, hJ, hθ⟩ := h
  exact cohomology σ J hJ θ hθ f i ρ

theorem cone {n : ℕ} (e : X ⟶ Space F n) (he : IsClosedImmersion e) : ∃ e' : X ⟶ Space k n, IsClosedImmersion e' ∧
    e' ≫ Space.π k n = toModel (e ≫ Space.π F n) σ ∧ ∀ τ : F →+* ℂ, Hodge.cone e' (τ.comp σ.toRingHom) = Hodge.cone e τ := by
  obtain ⟨e', he', base, coords⟩ := space σ e he
  refine ⟨e', he', base, fun τ => Set.ext fun a => ⟨?_, ?_⟩⟩
  · rintro ⟨⟨x, hx⟩, ha⟩
    exact ⟨⟨x, (point σ _ τ x).1 ((congrArg (x ≫ ·) base).symm.trans hx)⟩, (coords _ x a).1 ha⟩
  · rintro ⟨⟨x, hx⟩, ha⟩
    exact ⟨⟨x, (congrArg (x ≫ ·) base).trans ((point σ _ τ x).2 hx)⟩, (coords _ x a).2 ha⟩

theorem system (G : St_galois) {b P} (W : Etale.IsWeilSystem d (toModel f σ) b P) : IsWeilSystem d f b fun i v => P i (plE σ v) := by
  obtain ⟨norm, -, -, ⟨θ, hθ⟩, rest⟩ := G F k σ
  obtain ⟨-, primes, words⟩ := rest θ hθ
  have almost := (plE σ).injective.tendsto_cofinite
  exact {
    good := (almost.eventually W.good).mono fun v h => (good σ v).2 h
    cohomology := fun ℓ _ i => by
      obtain ⟨ρ, h⟩ := W.cohomology ℓ i
      have same : (ρ.comp θ.symm.toMonoidHom).comp θ.toMonoidHom = ρ := MonoidHom.ext fun g => congrArg ρ (θ.symm_apply_apply g)
      exact ⟨ρ.comp θ.symm.toMonoidHom, (chart σ hθ ℓ _ i _).2 (by rw [same]; exact h)⟩
    independent := fun ℓ _ i r ρ h => by
      obtain ⟨rank, cont, poly⟩ := W.independent ℓ i r _ ((chart σ hθ ℓ r i ρ).1 h)
      exact ⟨rank, (words ℓ r ρ).1.2 cont, fun v hv away =>
        ((words ℓ r ρ).2.2.2.1 v _).2 (poly _ ((good σ v).1 hv) (mt ((norm v).2 ℓ).1 away))⟩
    above := W.above
    monic := fun i v h => W.monic i _ ((good σ v).1 h)
    pure := fun i v h => by rw [← (norm v).1]; exact W.pure i _ ((good σ v).1 h)
    dual := fun i j v h => by rw [← (norm v).1]; exact W.dual i j _ ((good σ v).1 h)
    count := fun v Y f₀ h m => counts (loc σ v) (IsLocalRing.ResidueField.mapEquiv (loc σ v)) (fun _ => rfl) (W.count _ Y _ (model σ v h) m)
    model := by
      obtain ⟨Y, n, e, he, p, sq⟩ := W.model
      obtain ⟨e', he', base, -⟩ := space (RingOfIntegers.mapRingEquiv σ).symm e he
      exact ⟨Y, n, e', he', p, by rw [base]; exact square_back (RingOfIntegers.mapRingEquiv σ) σ (fun _ => rfl) sq⟩
    trace := by
      rintro Y n e ⟨he, p, sq⟩
      obtain ⟨e', he', base, -⟩ := space (RingOfIntegers.mapRingEquiv σ) e he
      have formula := W.trace Y n e' ⟨he', p, by rw [base]; exact square (RingOfIntegers.mapRingEquiv σ) σ (fun _ => rfl) sq⟩
      refine (almost.eventually formula).mono fun v h K _ φ m ker card => ?_
      have h' := h K (φ.comp (RingOfIntegers.mapRingEquiv σ).toRingHom) m (by rw [← RingHom.comap_ker, ker]; exact Ideal.ext fun _ => Iff.rfl)
        (by rw [card, (norm v).1])
      rw [base, card_points, (norm v).1] at h'
      refine ⟨h'.1, fun ℓ _ H away coh 𝔓 g max lies frob => ?_⟩
      obtain ⟨g, rfl⟩ := θ.surjective g
      obtain ⟨𝔔, max', lies', same⟩ := primes v 𝔓 max lies
      rw [← map_inv θ, ← map_pow θ]
      exact h'.2 ℓ (fun i => (H i).comp θ.toMonoidHom) (mt ((norm v).2 ℓ).1 away) (fun i => (chart σ hθ ℓ _ i _).1 (coh i)) 𝔔 g max' lies' ((same g _).1 frob) }

end Geometry

theorem st_geometry : St_geometry := fun G _ _ _ _ _ σ _ _ _ =>
  ⟨Geometry.variety σ, fun v => Geometry.good σ v, fun _ e he base => (by subst base; exact Geometry.cone σ e he), fun _ h ℓ r i _ ρ => Geometry.chart σ h ℓ r i ρ,
    fun _ _ W => Geometry.system σ G W⟩

end MainClauses.ArithmeticGeometry.Field
