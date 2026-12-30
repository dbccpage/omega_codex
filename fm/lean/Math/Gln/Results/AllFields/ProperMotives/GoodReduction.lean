import Gln.Results.AllFields.ProperMotives.Statement
import Gln.Results.Clauses.EtaleCohomology.SmoothProper.LFunctionMain

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField IsDedekindDomain AlgebraicGeometry CategoryTheory ReciprocityAllWeights.EtaleCohomologyOfVarieties

namespace MainClauses.ArithmeticGeometry.Complete

open AutomorphicRepresentationsGL (plE)
open Proper hiding HasGoodReduction GoodReduction
open _root_.MainClauses.ArithmeticGeometry.Field (toModel inputs st_galois)

namespace Good

section

variable {k : CharactersWithLocalConditions.Fld} [NumberField k] {S S' : Finset (HeightOneSpectrum (𝓞 k))} {P P' : HeightOneSpectrum (𝓞 k) → Polynomial ℤ} {b i m : ℕ} {A : AutomorphicTensorProduct.Isob k}
  {U : ∀ v, WeilDeligneTheory.WeilDeligneRep₂ (WeilDeligneTheory.ptV k v).k (WeilDeligneTheory.ptV k v).P ℂ b} {D : LocalFactors k} (e : ∀ v ∉ S', v ∉ S ∧ P v = P' v)
include e

theorem mono (h : IsLFunction S P i A U D m) : IsLFunction S' P' i A U D m :=
  { h with
    polynomial := fun v g => (e v g).2 ▸ h.polynomial v (e v g).1
    euler := fun v => (h.euler v).imp fun _ q => ⟨q.1, q.2.1, q.2.2.1, fun g => (q.2.2.2 (e v g).1).trans (e v g).2⟩
    satake := fun v g => (e v g).2 ▸ h.satake v (e v g).1 }

theorem mono' {ℓ : ℕ} [Fact ℓ.Prime] {c σ} {ρ : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin b) (PadicAlgCl ℓ)} (h : IsGaloisSide S P i A U D m c σ ρ) : IsGaloisSide S' P' i A U D m c σ ρ :=
  { h with
    polynomial := fun v g => (e v g).2 ▸ h.polynomial v (e v g).1
    unramified := fun v V g => (e v g).2 ▸ h.unramified v V (e v g).1
    crystalline := fun v x g => h.crystalline v x (e v g).1 }

end

theorem smoothProper {R R' : Type} [CommRing R] [CommRing R'] (s : R ≃+* R') {X : Scheme.{0}} {f : X ⟶ Spec (.of R')} {d : ℕ} (h : IsSmoothProper d f) :
    IsSmoothProper d (f ≫ UnitarySimilitudeShimura.spectrumMap₂ s.toRingHom) :=
  haveI := Field.Geometry.isIso s
  haveI := h.1
  haveI := h.2
  ⟨inferInstanceAs (SmoothOfRelativeDimension (d + 0) (f ≫ UnitarySimilitudeShimura.spectrumMap₂ s.toRingHom)), inferInstance⟩

variable {ε : LocalCorrespondence.EpsilonFactorFunction} {rec : LocalCorrespondence.Rec} {F : Type} [Field F] [NumberField F] {k : CharactersWithLocalConditions.Fld} [NumberField k] (σ : k ≃+* F) {X : Scheme.{0}} {f : X ⟶ Spec (.of F)} {d i b m : ℕ}

open Field.Geometry in
theorem good (v) : HasGoodReduction d f v ↔ Proper.HasGoodReduction d (toModel f σ) (plE σ v) :=
  ⟨fun ⟨Y, _, φ, p, h₀, sq⟩ => ⟨Y, _, p, smoothProper (loc σ v) h₀, square (loc σ v) σ (toK_plE_eq_loc σ v φ) sq⟩, fun ⟨Y, _, p, h₀, sq⟩ =>
    ⟨Y, _, localRingToField σ v, p, smoothProper (loc σ v).symm h₀, square_back (loc σ v) σ (toK_plE_eq_loc σ v (localRingToField σ v)) sq⟩⟩

theorem back {θ} (t : Field.IsChart σ θ) {ℓ r : ℕ} [Fact ℓ.Prime] {R : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin r) (PadicAlgCl ℓ)} (q : IsCohomology (toModel f σ) i R) :
    ∃ ρ, IsCohomology f i ρ ∧ ρ.comp θ.toMonoidHom = R :=
  have same : (R.comp θ.symm.toMonoidHom).comp θ.toMonoidHom = R := MonoidHom.ext fun g => congrArg R (θ.symm_apply_apply g)
  ⟨_, (Field.Geometry.chart σ t ℓ _ i _).2 (by rw [same]; exact q), same⟩

theorem betti (h : HasBettiNumber (AlgebraicClosure F) f i b) : HasBettiNumber CharactersWithLocalConditions.Qb (toModel f σ) i b := fun ℓ _ => by
  obtain ⟨θ, t⟩ := (st_galois F k σ).2.2.2.1
  obtain ⟨⟨ρ, q⟩, rank⟩ := h ℓ
  exact ⟨⟨_, (Field.Geometry.chart σ t ℓ _ i ρ).1 q⟩, fun r R q => (back σ t q).elim fun ρ x => rank r ρ x.1⟩

variable {ψ : AutomorphicRepresentation.Fam F b} {D : Field.Factors F} {S : Finset (HeightOneSpectrum (𝓞 F))} {P : HeightOneSpectrum (𝓞 F) → Polynomial ℤ}

theorem down (W : HasBettiNumber (AlgebraicClosure F) f i b) (h : IsLFunctionOverField ε rec ψ D m f S P i) :
    ∃ (T : Finset (HeightOneSpectrum (𝓞 F))) (Q : _), (∀ v ∈ T, ¬ IsUnramifiedAway (toModel f σ) i (plE σ v)) ∧ ∀ T', T ⊆ T' → IsLFunctionOverField ε rec ψ D m f T' Q i := by
  obtain ⟨norm, -, -, ⟨θ, t⟩, rest⟩ := st_galois F k σ
  obtain ⟨c⟩ := Etale.nonempty_equiv k
  have coh := Field.Geometry.chart (f := f) σ t
  obtain ⟨A, U, has, x⟩ := h.models k σ
  obtain ⟨T, Q, bad, Z, side⟩ := shrink k _ i b A U _ m (betti σ W) x
  refine ⟨T.map (plE σ).symm.toEmbedding, fun v => Q (plE σ v), fun v hv => bad _ (Finset.mem_map_equiv.1 hv), fun T' le => ?_⟩
  have good {v} (g : v ∉ T') : plE σ v ∉ T := fun mem => g (le (Finset.mem_map_equiv.2 mem))
  refine ⟨h.main, fun ℓ _ ι ρ q => ⟨(h.galois ℓ ι ρ q).1, fun v g away => ?_⟩, fun v g => ?_, fun v => ?_, fun v g => ?_, h.equation, h.models⟩
  · exact (((rest θ t).2.2 ℓ b ρ).2.2.2.1 v _).2 ((side ℓ c ι _ ((coh ℓ _ i ρ).1 q)).polynomial _ (good g) (mt ((norm v).2 ℓ).1 away))
  · rw [← (norm v).1]
    exact Z.polynomial _ (good g)
  · obtain ⟨Q, x, y, z, u⟩ := Z.euler (plE σ v)
    rw [(norm v).1] at y z
    exact ⟨Q, x, fun s => (congrFun (congrArg D.linv ((plE σ).symm_apply_apply v)) s).symm.trans (y s), z, fun g => u (good g)⟩
  · obtain ⟨x, y⟩ := Z.satake _ (good g)
    exact (TransferCuspidality.R.LocalFrobeniusEigenvalues.eigAt σ v _ _ (has.1 v) _).2 ⟨(Field.unramified x).1, (Field.unramified x).2.trans y⟩

theorem up (W : HasBettiNumber (AlgebraicClosure F) f i b) (h : IsLFunctionOverField ε rec ψ D m f S P i) : ∃ A U, Model.Has σ ψ A ∧
    IsLFunction (b := b) (S.map (plE σ).toEmbedding) (fun v => P ((plE σ).symm v)) i A U (D.along σ) m ∧
    ∀ (ℓ : ℕ) [Fact ℓ.Prime] (c ι) (ρ : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin b) (PadicAlgCl ℓ)), IsCohomology (toModel f σ) i ρ →
      IsGaloisSide (S.map (plE σ).toEmbedding) (fun v => P ((plE σ).symm v)) i A U (D.along σ) m c ι ρ := by
  have := Etale.isGalois k
  obtain ⟨norm, -, -, ⟨θ, t⟩, rest⟩ := st_galois F k σ
  obtain ⟨c⟩ := Etale.nonempty_equiv k
  obtain ⟨A, U, has, x⟩ := h.models k σ
  obtain ⟨T, Q, bad, Z, side⟩ := shrink k _ i b A U _ m (betti σ W) x
  have e : ∀ v ∉ S.map (plE σ).toEmbedding, v ∉ T ∧ Q v = P ((plE σ).symm v) := fun v g => by
    obtain ⟨v, rfl⟩ := (plE σ).surjective v
    have g : v ∉ S := fun mem => g (Finset.mem_map_of_mem _ mem)
    have poly (ℓ : ℕ) [Fact ℓ.Prime] (R : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin b) (PadicAlgCl ℓ)) (q : IsCohomology (toModel f σ) i R) (away : (ℓ : 𝓞 k) ∉ (plE σ v).asIdeal) :
        Etale.HasPolynomial R (plE σ v) (P v) := by
      obtain ⟨ρ, q', rfl⟩ := back σ t q
      obtain ⟨ι⟩ := Etale.nonempty_ringEquiv ℓ
      exact (((rest θ t).2.2 ℓ b ρ).2.2.2.1 v _).1 ((h.galois ℓ ι ρ q').2 v g (mt ((norm v).2 ℓ).2 away))
    have out : plE σ v ∉ T := fun mem => bad _ mem fun ℓ _ r R q away 𝔓 max lies => by
      obtain rfl := (betti σ W ℓ).2 r R q
      exact (poly ℓ R q away 𝔓 max lies).1
    obtain ⟨ℓ, prime, away⟩ := Etale.exists_away (plE σ v)
    have : Fact ℓ.Prime := ⟨prime⟩
    obtain ⟨ι⟩ := Etale.nonempty_ringEquiv ℓ
    obtain ⟨R, q⟩ := (betti σ W ℓ).1
    rw [Equiv.symm_apply_apply]
    exact ⟨out, ((side ℓ c ι R q).polynomial _ out away).unique (poly ℓ R q away)⟩
  exact ⟨A, U, has, mono e Z, fun ℓ _ c ι ρ q => mono' e (side ℓ c ι ρ q)⟩

end Good

open Good in
theorem goodReduction (a ε rec) (L : LocalCorrespondence.IsLocalLanglandsData a ε rec) (F : Type) [Field F] [NumberField F] : GoodReduction ε rec F := fun X f d hf => by
  classical
  refine ⟨fun v ⟨Y, f₀, h, φ, p, sq⟩ => ⟨Y, f₀, φ, p, ⟨h.1, h.isProper⟩, sq⟩,
    fun k _ σ => ⟨hf.toModel σ, good σ, fun θ t ℓ r i _ ρ => Field.Geometry.chart σ t ℓ r i ρ⟩, ?_⟩
  obtain ⟨k, _, ⟨σ⟩⟩ := Field.exists_model F inputs
  choose b W above ψ D m S P h using (lFunctions.1.2.2.2.2.2 a ε rec L F).2 X f d hf
  choose T Q bad all using fun i => down σ (W i) (h i)
  have le (i) : T i ⊆ (Finset.range (2 * d + 1)).biUnion T := fun v mem => Finset.mem_biUnion.2 ⟨i, Finset.mem_range.2 (by
    by_contra big
    refine bad i v mem fun ℓ _ r R q _ _ _ _ _ _ => ?_
    obtain rfl : r = 0 := ((betti σ (W i) ℓ).2 r R q).trans (above i (by omega))
    exact Units.ext (Subsingleton.elim _ _)), mem⟩
  refine ⟨_, fun v mem g => ?_, fun i => ⟨b i, W i, above i, ψ i, D i, m i, Q i, all i _ (le i), fun k' _ σ' => up σ' (W i) (all i _ (le i))⟩⟩
  obtain ⟨i, -, mem⟩ := Finset.mem_biUnion.1 mem
  exact bad i v mem (inertia (fun _ _ _ _ _ _ u _ f _ => pbc u f) k _ d i _ ((good σ v).1 g))

end MainClauses.ArithmeticGeometry.Complete
