import Gln.Results.Clauses.PadicHodgeTheory.PeriodRingComparison.Statement
import Gln.Results.Clauses.EtaleCohomology.Automorphy.Statement
import Gln.Results.Clauses.PadicHodgeTheory.HodgeNumbers.Statement
import Gln.Reciprocity.AllWeights.GaloisRepresentations.WeightMonodromy.PurityDefs

set_option autoImplicit false

noncomputable section

open Matrix Polynomial NumberField IsDedekindDomain AlgebraicGeometry CategoryTheory ReciprocityAllWeights.EtaleCohomologyOfVarieties

namespace MainClauses.ArithmeticGeometry.Ring

section

variable {p n : ℕ} [Fact p.Prime] (K : PadicHodge.PadicCoeffField p) (ρ : PadicHodge.Γ p → GL (Fin n) (PadicHodge.Qp p))

def HasFrobeniusPolynomial (f : ℕ) (P : (PadicHodge.Qp p)[X]) : Prop :=
  ∀ τ : PadicHodge.Γ p, ∃ (b : (Fin n → PadicHodge.Qp p) →ₗ[PadicHodge.Qp p] _) (Φ : Matrix (Fin n) (Fin n) (PadicHodge.Qp p)), Function.Injective b ∧
    LinearMap.range b = stPart K ρ τ ∧ (∀ y, (semistableFrobenius p _ n ^ f) (b y) = b (Φ *ᵥ y)) ∧ Φ.charpoly = P

structure IsPure (w : ℕ) : Prop where
  rep : IsRep K ρ
  deRham : IsDeRham K ρ
  semistable : (∃ L, IsSplitting K ρ L) ∧ ∀ L, IsSplitting K ρ L → WeaklyAdmissible L ρ
  weil : (∃ r N, IsFontaineWeilDeligne K ρ r N) ∧ (∃ Φ ∈ K.fixingSubgroup, ∃ j, 0 < j ∧ HasDegree Φ 0 j) ∧
    ∀ r N, IsFontaineWeilDeligne K ρ r N → ∀ Φ ∈ K.fixingSubgroup, ∀ j, 0 < j → HasDegree Φ 0 j → ReciprocityAllWeights.WeightMonodromy₂.IsPure (r Φ) N (p ^ j) w

end

def OverLocalFields : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : PadicHodge.PadicCoeffField p) [FiniteDimensional ℚ_[p] K] (X : Scheme.{0}) (f : X ⟶ Spec (.of K)) (d : ℕ), IsVariety d f → ∀ i : ℕ,
    (∃ (r : ℕ) (R : Gal(PadicAlgCl p/K) →* GL (Fin r) (PadicAlgCl p)) (ρ : PadicHodge.Γ p → GL (Fin r) (PadicHodge.Qp p)),
      IsCohomology f i R ∧ ∀ g : Gal(PadicAlgCl p/K), ρ (g.restrictScalars ℚ_[p]) = R g) ∧
    ∀ (r : ℕ) (R : Gal(PadicAlgCl p/K) →* GL (Fin r) (PadicAlgCl p)) (ρ : PadicHodge.Γ p → GL (Fin r) (PadicHodge.Qp p)),
      IsCohomology f i R → (∀ g : Gal(PadicAlgCl p/K), ρ (g.restrictScalars ℚ_[p]) = R g) → IsPure K ρ i

def OverNumberFields : Prop :=
  ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (X : Scheme.{0}) (f : X ⟶ Spec (.of k)) (d : ℕ), IsVariety d f → ∃ b P, Etale.IsWeilSystem d f b P ∧
    (∃ (m : ℕ) (ε : X ⟶ Space k m), IsClosedImmersion ε ∧ ε ≫ Space.π k m = f) ∧
    ∀ (ℓ : ℕ) [Fact ℓ.Prime], (∀ v : HeightOneSpectrum (𝓞 k), (ℓ : 𝓞 k) ∈ v.asIdeal → ∃ e : CharactersWithLocalConditions.Qb →+* PadicAlgCl ℓ, ReciprocityAllWeights.LocalGlobalCompatibility.IsOver v e) ∧
      ∀ (i : ℕ) (R : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin (b i)) (PadicAlgCl ℓ)), IsCohomology f i R → ∀ e : CharactersWithLocalConditions.Qb →+* PadicAlgCl ℓ,
        let K := completion k e
        let ρ := ReciprocityAllWeights.LocalGlobalCompatibility.localRep R e
        IsPure K ρ i ∧ ∀ (m : ℕ) (ε : X ⟶ Space k m), IsClosedImmersion ε → ε ≫ Space.π k m = f → ∀ σ : k →+* ℂ,
          let h := Hodge.hodgeTypes (Hodge.cone ε σ) i
          (∀ τ a, gradedPieceDim (deRhamEmbeddingPart K ρ τ) a = h.count a) ∧
          ∀ v, ReciprocityAllWeights.LocalGlobalCompatibility.IsOver v e → Etale.HasGoodReduction d f v → IsCrystalline K ρ ∧
            let f₀ := Module.finrank ℚ_[ℓ] (unramifiedPart K)
            let Q := (P i v).map (Int.castRingHom (PadicAlgCl ℓ))
            Ideal.absNorm v.asIdeal = ℓ ^ f₀ ∧ HasFrobeniusPolynomial K ρ f₀ Q

def IsCompatibleAtEll {F : CharactersWithLocalConditions.Fld} [NumberField F] {ℓ r : ℕ} [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ)
    (R : Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin r) (PadicAlgCl ℓ)) (P : AutomorphicRepresentationsGL.Cusp F (Fin r)) : Prop :=
  (∀ v : HeightOneSpectrum (𝓞 F), (ℓ : 𝓞 F) ∈ v.asIdeal → ∃ e : CharactersWithLocalConditions.Qb →+* PadicAlgCl ℓ, PadicHodge.Ind e (WeilDeligneTheory.ptV F v).P) ∧
  ∃ w : ℤ, ∀ e : CharactersWithLocalConditions.Qb →+* PadicAlgCl ℓ,
    let K := completion F e
    let ρ := ReciprocityAllWeights.LocalGlobalCompatibility.localRep R e
    IsRep K ρ ∧ IsDeRham K ρ ∧
    (∃ h : Multiset ℤ, h.card = r ∧ (∀ a, gradedPieceDim (deRhamEmbeddingPart K ρ 1) a = h.count a) ∧
      P.parameterAtEmbedding (σ.toRingHom.comp (e.comp (algebraMap F CharactersWithLocalConditions.Qb))) = h.map fun a => (w - 2 * a, -(w : ℂ) / 2)) ∧
    ∀ v : HeightOneSpectrum (𝓞 F),
      (ReciprocityAllWeights.LocalGlobalCompatibility.IsOver v e → ((P.loc v).Sph ↔ IsCrystalline K ρ) ∧ (ReciprocityAllWeights.LocalGlobalCompatibility.IwahoriSpherical P v ↔ IsSemistable K ρ)) ∧
      (PadicHodge.Ind e (WeilDeligneTheory.ptV F v).P →
        let Obj14 (V : WeilDeligneTheory.WeilDeligneRep₂ F (WeilDeligneTheory.ptV F v).P (PadicAlgCl ℓ) r) := IsFontaineWeilDeligne K ρ (fun g => WeilDeligneTheory.subgroupExtendByZero₃ (fun w => V.ρ w) (PadicHodge.res e g)) V.N
        (∃ V, Obj14 V) ∧ ∀ V, Obj14 V → V.IsFrobeniusSemisimple ∧ WeilDeligneTheory.WeilDeligneRep₂.par (V.map σ.toRingHom) = AutomorphicRepresentationsGL.Cusp.par (WeilDeligneTheory.ptV F v) P)

def Applications : Prop :=
  OverLocalFields ∧ OverNumberFields ∧ ReciprocityAllWeights.GaloisAwayFromEll.Reciprocity ∧ ReciprocityAllWeights.LocalGlobalCompatibility.ForMatchingPairs IsCompatibleAtEll

end MainClauses.ArithmeticGeometry.Ring
