import Gln.Results.Clauses.GaloisRepresentations.SatoTateConjugacy.Statement
import Gln.Results.Clauses.NumberFields.HasseWeilTransport.Statement

set_option autoImplicit false

noncomputable section

open NumberField MeasureTheory Filter AlgebraicGeometry
open FontaineMazurTheory.SatoTate (IsEquidistributed IsMaximalCompact algebraicGroup coordinates cyclotomic Represents)
open GeneralLinearForms.MainStatements₂ (PrimeSum Equidistributed unitaryMatrixEigenvalues fixedDim)
open GeneralLinearForms.MainStatements₂.Sato2 (FiniteDet twist SatoTateGroupClassification Projection Full Monomial Klein)
open GeneralLinearForms.Unique.Image (LowRank)

namespace SectionsAndComplements.Close.Gb
open LocalLanglandsTheory MainClauses.ArithmeticGeometry
open CharactersWithLocalConditions (Fld)
open AutomorphicRepresentation (Fam)
open CompletedLFunctionResults (HasFrobeniusEigenvalues)
open Lift (U)
open Transfer (Grp)
open MainClauses.ArithmeticGeometry.Param (Rep mat)
open Model (Has Isobaric Geometric Matching)
open Joint (family image toImage HasLogarithmicMean primeNumberMainTerm)
open Name (IsComponents KeepsLaws Carries Aligned IsRigid)

variable (ε : LocalCorrespondence.EpsilonFactorFunction) (rec : LocalCorrespondence.Rec) {D : Datum} {k : Fld} [NumberField k] {F : Type} [Field F] [NumberField F] (σ : k ≃+* F) {n : ℕ}

def IsNormalised (ψ : Fam F n) : Prop := ∃ (r : ℕ) (m : Fin r → ℕ) (π : ∀ i, AutomorphicRepresentation.Rep F (m i)), ψ.Sum rec π ∧
  ∀ i (t : ℝ) (z : GL (Fin (m i)) (AutomorphicRepresentation.InfiniteAdeleSpace F)), z.val = Real.exp t • 1 → ∀ φ ∈ (π i).V, AutomorphicRepresentation.rt (AutomorphicRepresentation.jArch z) φ = φ
def IsTwist (ψ ψ' : Fam F 2) (η : Fam F 1) : Prop := η.Cuspidal rec ∧ ψ'.IsTensorFamily η ψ
def Dihedral (ψ : Fam F 2) : Prop := ∃ η, ¬HasFrobeniusEigenvalues η (fun _ => {1}) ∧ IsTwist rec ψ ψ η
def HasNonscalarInfinitesimalCharacter (ψ : Fam F n) : Prop := ∃ τ l u l' u', CompletedLFunctionResults.wt (ψ.inf τ) l u ≠ ⊥ ∧ CompletedLFunctionResults.wt (ψ.inf τ) l' u' ≠ ⊥ ∧ u + l / 2 ≠ u' + l' / 2
def IsUnitaryPart (a : RamanujanSelberg.Pl F → Multiset ℂ) (β : Fam F n) : Prop := Isobaric rec β {0} ∧ HasFrobeniusEigenvalues β fun v => (a v).map fun α : ℂ => α / ‖α‖

variable (F) in
def Twists : Prop := ∀ (n : ℕ) (ψ : Fam F n), (IsNormalised rec ψ → Isobaric rec ψ {0}) ∧ (Isobaric rec ψ .univ → ∃ a, HasFrobeniusEigenvalues ψ a) ∧ ∀ a, ψ.Cuspidal rec → HasFrobeniusEigenvalues ψ a →
  (∀ t : ℝ, ∃ β : Fam F n, β.Cuspidal rec ∧ HasFrobeniusEigenvalues β (twist a t)) ∧ (∃! t : ℝ, ∃ β : Fam F n, IsNormalised rec β ∧ HasFrobeniusEigenvalues β (twist a t)) ∧
  ((FiniteDet a ∨ ∀ᶠ v in cofinite, ∀ z ∈ a v, IsAlgebraic ℚ z) → IsNormalised rec ψ)

def embedding : F →+* Qb := (inc k).comp σ.symm.toRingHom
def IsParameter (ψ : Fam F n) (ρ : Rep D k n) : Prop := ∃ A, Has σ ψ A ∧ Param.IsParameter A ρ
def IsFrobenius (v : RamanujanSelberg.Pl F) (z : Grp D k) : Prop := ∃ p x g c, D.Weil (embedding σ) v p x g (-1) ∧ z = D.loc p x g c

variable (D) in
structure Parameters : Prop where
  representation (n : ℕ) (ψ : Fam F n) : Isobaric rec ψ {0} ↔ ∃ ρ : Rep D k n, IsParameter σ ψ ρ
  automorphic (n : ℕ) (ρ : Rep D k n) : ∃ ψ, IsParameter σ ψ ρ
  unique (n : ℕ) (ψ) (ρ : Rep D k n) : IsParameter σ ψ ρ → (∀ ψ', IsParameter σ ψ' ρ ↔ ψ.Iso ψ') ∧ (∀ ρ' : Rep D k n, IsParameter σ ψ ρ' ↔ ∃ a, ∀ z, ρ' z = a * ρ z * a⁻¹) ∧
    (ψ.Cuspidal rec ↔ WeilDeligneTheory.Irred ((Submonoid.subtype _).comp ρ.toMonoidHom))
  weak (n : ℕ) (ψ) (ρ : Rep D k n) : IsParameter σ ψ ρ ↔ Isobaric rec ψ {0} ∧ ∃ a, HasFrobeniusEigenvalues ψ a ∧ ∀ᶠ v in cofinite, D.Unr (embedding σ) (mat ρ) v (a v)
  model (k' : Fld) [NumberField k'] (σ' : k' ≃+* F) : (∃ x, ∀ a, embedding σ' a = D.gal x (embedding σ a)) ∧
    (∀ x, (∀ a, embedding σ' a = D.gal x (embedding σ a)) → ∀ n ψ (ρ : Rep D k n) (ρ' : Rep D k' n), IsParameter σ ψ ρ →
      (IsParameter σ' ψ ρ' ↔ Param.Iso (mat ρ') fun z => mat ρ (x⁻¹ * z * x))) ∧
    ∀ (J : Type) (n : J → ℕ) (ψ : ∀ i, Fam F (n i)) (ρ : ∀ i, Rep D k (n i)) (ρ' : ∀ i, Rep D k' (n i)), (∀ i, IsParameter σ (ψ i) (ρ i) ∧ IsParameter σ' (ψ i) (ρ' i)) →
      ∃ a, ∀ y, y ∈ image (family ρ) ↔ a * y * a⁻¹ ∈ image (family ρ')

section
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (φ : Grp D k →ₜ* H)
def Untwisted : Prop := ∀ (χ : image φ →ₜ* U 1) (t : ℝ) η, IsParameter σ η (χ.comp (toImage φ)) → HasFrobeniusEigenvalues η (CompletedLFunctionResults.contra t fun _ => {1}) → t = 0

structure Distribution (g : RamanujanSelberg.Pl F → image φ) : Prop where
  compact : CompactSpace (image φ)
  logarithmic [MeasurableSpace (image φ)] [BorelSpace (image φ)] (μ : Measure (image φ)) [μ.IsHaarMeasure] [IsProbabilityMeasure μ] (f : image φ → ℂ) :
    Continuous f → (∀ x y, f (x * y * x⁻¹) = f y) → HasLogarithmicMean (fun v => f (g v)) (∫ x, f x ∂μ)
  primes (d : ℕ) (r : image φ →ₜ* U d) : ∃ β T, IsParameter σ β (r.comp (toImage φ)) ∧ (0 < d → Model.Riemann ε β T) ∧ PrimeSum (fun v => (r (g v)).val.trace) (primeNumberMainTerm T) ∧
    T.count 0 = fixedDim fun x => (r x).val
  natural : (Equidistributed g ↔ Untwisted σ φ) ∧ (IsEquidistributed g ↔ Untwisted σ φ)
def Chebotarev : Prop := ∀ z : RamanujanSelberg.Pl F → Grp D k, (∀ v, IsFrobenius σ v (z v)) → Distribution ε σ φ fun v => toImage φ (z v)
end

section
variable {ℓ : ℕ} [Fact ℓ.Prime] (ρ : Rep D k n) (ι : PadicAlgCl ℓ ≃+* ℂ) (R : Gal(AlgebraicClosure F/F) →* GL (Fin n) (PadicAlgCl ℓ))
def Governs : Prop := FontaineMazurTheory.SatoTate.Law ι.toRingHom R ∧ ∀ G, IsMaximalCompact (algebraicGroup ι.toRingHom R) G →
  (Set.range fun x : G => x.val.val.charpoly) = (Set.range fun x : image ρ => x.val.val.charpoly) ∧
  ∀ [MeasurableSpace G] [BorelSpace G] (ν : Measure G) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
    [MeasurableSpace (image ρ)] [BorelSpace (image ρ)] (μ : Measure (image ρ)) [μ.IsHaarMeasure] [IsProbabilityMeasure μ],
    ν.map (fun x => Law.coefficients x.val.val) = μ.map fun x => Law.coefficients x.val.val
def IsPartOf : Prop := Geometric R ∧ ∃ ψ a β, Isobaric rec ψ .univ ∧ Matching ι R ψ ∧ HasFrobeniusEigenvalues ψ a ∧ IsUnitaryPart rec a β ∧ IsParameter σ β ρ

def LiesOver (S : Set Gal(AlgebraicClosure F/F)) (x : GL (Fin n) ℂ) : Prop := ∀ f : MvPolynomial (Option (Fin n × Fin n)) ℂ,
  (∀ g ∈ S, f.eval (coordinates ((R g).val.map ι) (ι (cyclotomic ℓ g))) = 0) → f.eval (coordinates x.val 1) = 0

structure IsField (θ : Gal(Qb/k) ≃* Gal(AlgebraicClosure F/F)) (L : IntermediateField F (AlgebraicClosure F)) (q : image ρ →* Gal(L/F)) : Prop where
  finite : FiniteDimensional F L
  galois : IsGalois F L
  components : IsComponents q
  gal (z) (a : L) : (q (toImage ρ z) a : AlgebraicClosure F) = θ (k.fixingSubgroupEquiv ⟨D.gal z, z.2⟩) a
  generated (y : image ρ) : q y = 1 ↔ y.val ∈ (Subgroup.closure {u : U n | ∃ x t, u.val = mat ρ (x⁻¹ * D.ι t * x)}).topologicalClosure

variable {ρ} in
structure Agree {L : IntermediateField F (AlgebraicClosure F)} {K : Subgroup (GL (Fin n) ℂ)} (p : K →* Gal(L/F)) (e : ConjClasses K ≃ ConjClasses (image ρ)) : Prop where
  components : IsComponents p
  gal (x s) : p x = s ↔ LiesOver ι R {g | ∀ a : L, g a = s a} x
  laws : KeepsLaws e
  frobenius : ∀ᶠ v in cofinite, ∀ φ (x : K) z, FontaineMazurTheory.SatoTate.IsFrobenius v φ → Represents ι.toRingHom R φ x → IsFrobenius σ v z → e (.mk x) = .mk (toImage ρ z)
end

variable (D)

structure Sums : Prop where
  frobenius (v) : ∃ z : Grp D k, IsFrobenius σ v z
  satake (n : ℕ) (ψ) (ρ : Rep D k n) : IsParameter σ ψ ρ → (∀ a, HasFrobeniusEigenvalues ψ a → ∀ᶠ v in cofinite, ∀ z, IsFrobenius σ v z → unitaryMatrixEigenvalues (ρ z) = a v) ∧
    ∀ (r : ℕ) (m : Fin r → ℕ) (π : ∀ i, AutomorphicRepresentation.Rep F (m i)) v (a : Fin r → _) z, ψ.Sum rec π → (∀ i, (π i).HasSatakeParameters v (a i)) → IsFrobenius σ v z → unitaryMatrixEigenvalues (ρ z) = ∑ i, a i
  single (n : ℕ) (ρ : Rep D k n) : Chebotarev ε σ ρ ∧ ∀ ψ, IsParameter σ ψ ρ → IsNormalised rec ψ → Untwisted σ ρ
  joint (J : Type) [Fintype J] (n : J → ℕ) (ρ : ∀ i, Rep D k (n i)) : Chebotarev ε σ (family ρ) ∧ (∀ i, (image (family ρ)).map (Pi.evalMonoidHom _ i) = image (ρ i)) ∧
    ∀ ψ : ∀ i, Fam F (n i), (∀ i, IsParameter σ (ψ i) (ρ i) ∧ IsNormalised rec (ψ i)) → Untwisted σ (family ρ)

structure Groups : Prop where
  named (n : ℕ) (ψ a) (ρ : Rep D k n) : IsParameter σ ψ ρ → ψ.Cuspidal rec → HasFrobeniusEigenvalues ψ a → Untwisted σ ρ → SatoTateGroupClassification a (image ρ)
  projection (J : Type) [Fintype J] (n : J → ℕ) (ψ : ∀ i, Fam F (n i)) (a : J → _) (ρ : ∀ i, Rep D k (n i)) (i) : (∀ i, IsParameter σ (ψ i) (ρ i) ∧ HasFrobeniusEigenvalues (ψ i) (a i)) → Untwisted σ (family ρ) →
    (ψ i).Cuspidal rec → Projection a (image (family ρ)) i
  two (ψ) (ρ : Rep D k 2) : IsParameter σ ψ ρ → ψ.Cuspidal rec → Untwisted σ ρ → (HasNonscalarInfinitesimalCharacter ψ → (¬Dihedral rec ψ → Full (image ρ)) ∧ (Dihedral rec ψ → Monomial (image ρ))) ∧
    (¬HasNonscalarInfinitesimalCharacter ψ → ∃ p r, Klein (image ρ ⧸ Subgroup.center (image ρ)) p r)
  product (J : Type) [Fintype J] (ψ : J → Fam F 2) (ρ : J → Rep D k 2) : (∀ i, IsParameter σ (ψ i) (ρ i) ∧ (ψ i).Cuspidal rec ∧ HasNonscalarInfinitesimalCharacter (ψ i) ∧ ¬Dihedral rec (ψ i)) → Untwisted σ (family ρ) →
    (Pairwise fun i j => ¬∃ η, IsTwist rec (ψ i) (ψ j) η) → ∀ s : J → U 2, (∀ i, (s i).val.det = 1) → s ∈ image (family ρ)

def Algebraic : Prop := ∀ n : ℕ,
  (∀ (ψ : Fam F n) a, Isobaric rec ψ .univ → Model.Algebraic ψ → HasFrobeniusEigenvalues ψ a → ∃ β : Fam F n, (∀ β', IsUnitaryPart rec a β' ↔ β.Iso β') ∧ IsNormalised rec β ∧
    ∀ (ℓ : ℕ) [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ), ∃ R, Matching ι R ψ ∧ ∀ ρ : Rep D k n, IsPartOf rec σ ρ ι R ↔ IsParameter σ β ρ) ∧
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ) R, (Geometric R → ∃ ρ : Rep D k n, IsPartOf rec σ ρ ι R) ∧ ∀ ρ : Rep D k n, IsPartOf rec σ ρ ι R → Untwisted σ ρ ∧ Governs ρ ι R

def Cohomology : Prop := ∀ (X : Scheme.{0}) (f : X ⟶ Spec (.of F)) (d : ℕ), ReciprocityAllWeights.EtaleCohomologyOfVarieties.IsVariety d f → ∃ b P, Field.IsWeilSystem d f b P ∧
  ∀ i, ∃ β : Fam F (b i), IsUnitaryPart rec (fun v => (P i v).aroots ℂ) β ∧ IsNormalised rec β ∧
    ∀ (ρ : Rep D k (b i)) (ℓ : ℕ) [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ) R, IsParameter σ β ρ → ReciprocityAllWeights.EtaleCohomologyOfVarieties.IsCohomology f i R → IsPartOf rec σ ρ ι R ∧ Governs ρ ι R

structure Components : Prop where
  field (θ) (n : ℕ) (ρ : Rep D k n) : Field.IsChart σ θ → ∃ L q, IsField ρ θ L q
  unique (k' : Fld) [NumberField k'] (σ' : k' ≃+* F) (θ θ') (n : ℕ) (ψ) (ρ : Rep D k n) (ρ' : Rep D k' n) (L L' q q') : Field.IsChart σ θ → Field.IsChart σ' θ' →
    IsParameter σ ψ ρ → IsParameter σ' ψ ρ' → IsField ρ θ L q → IsField ρ' θ' L' q' → L = L'
  agree (θ) (n : ℕ) (ρ : Rep D k n) (L : IntermediateField F (AlgebraicClosure F)) (q) (ℓ : ℕ) [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ) (R) (K : Subgroup (GL (Fin n) ℂ)) : Field.IsChart σ θ → IsField ρ θ L q → IsPartOf rec σ ρ ι R →
    IsMaximalCompact (algebraicGroup ι.toRingHom R) K → (∃ (p : K →* Gal(L/F)) (e : _), Agree σ ι R p e ∧ Aligned p q e) ∧
      (IsRigid (image ρ) → ∃ (p : K →* Gal(L/F)) (e : _) (b : _), Agree σ ι R p e ∧ Carries p q e b ⊤)
  cases (n : ℕ) (ψ) (ρ : Rep D k n) : IsParameter σ ψ ρ → ((∃ (r : ℕ) (m : Fin r → ℕ) (π : ∀ i, AutomorphicRepresentation.Rep F (m i)), ψ.Sum rec π ∧ ∀ i, Squarefree (m i)) ∨ (ψ.Cuspidal rec ∧ LowRank n) ∨
    ∀ x ∈ connectedComponent (1 : image ρ), ∀ y ∈ connectedComponent (1 : image ρ), Commute x y) → IsRigid (image ρ)

variable {D} (F) in
def SatoTate : Prop := LanglandsGroup ∧ Field.Choices F ∧ Twists rec F ∧ ∀ D : Datum, D.IsLanglands → ∀ (k : Fld) [NumberField k] (σ : k ≃+* F),
  Parameters rec D σ ∧ Sums ε rec D σ ∧ Groups rec D σ ∧ Algebraic rec D σ ∧ Cohomology rec D σ ∧ Components rec D σ

end SectionsAndComplements.Close.Gb
