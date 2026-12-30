import Gln.Results.Clauses.AutomorphicForms.JointSatoTate.Defs
import Gln.Results.Clauses.AutomorphicForms.JointSatoTate.LawsStatement
import Gln.Results.Clauses.AutomorphicForms.LanglandsParameters.Statement
import Gln.Results.Clauses.AutomorphicForms.Newforms.Statement
import Gln.Results.Clauses.EtaleCohomology.Automorphy.Statement

set_option autoImplicit false

noncomputable section

open NumberField MeasureTheory Filter Topology Complex AlgebraicGeometry FontaineMazurTheory.Elliptic
open FontaineMazurTheory.SatoTate (IsEquidistributed IsMaximalCompact algebraicGroup)
open GeneralLinearForms.MainStatements₂ (PrimeSum Equidistributed unitaryMatrixEigenvalues fixedDim)
open GeneralLinearForms.MainStatements₂.Classical2 (Kind Normal nm)
open GeneralLinearForms.MainStatements₂.Sato2 (IsDihedral FiniteDet twist SatoTateGroupClassification Projection Full Monomial Klein)

namespace MainClauses.ArithmeticGeometry.Joint
open LocalLanglandsTheory MainClauses.ArithmeticGeometry.Param
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (CF Isob satI SphI twI)
open Lift (U)
open Transfer (Grp)

variable {D : Datum} {k : Fld} [NumberField k]

def IsFrobenius (v : RamanujanSelberg.Pl k) (z : Grp D k) : Prop := ∃ p x σ c, D.Weil (inc k) v p x σ (-1) ∧ z = D.loc p x σ c
def IsNormalised (A : Isob k) : Prop := ∀ π ∈ A, AutomorphicRepresentationsGL.Cen π.f.1 0
def family {J : Type} {n : J → ℕ} (ρ : ∀ i, Rep D k (n i)) : Grp D k →ₜ* ∀ i, U (n i) :=
  ⟨MonoidHom.pi fun i => (ρ i).toMonoidHom, continuous_pi fun i => (ρ i).continuous⟩

section
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (φ : Grp D k →ₜ* H)
def image : Subgroup H := φ.toMonoidHom.range.topologicalClosure
def toImage : Grp D k →ₜ* image φ := ⟨φ.toMonoidHom.codRestrict _ fun z => Subgroup.le_topologicalClosure _ ⟨z, rfl⟩, φ.continuous.subtype_mk _⟩
def Untwisted : Prop := ∀ (χ : image φ →ₜ* U 1) (t : ℝ), IsParameter {normPower k (t * I)} (χ.comp (toImage φ)) → t = 0

structure Distribution (g : RamanujanSelberg.Pl k → image φ) : Prop where
  compact : CompactSpace (image φ)
  logarithmic [MeasurableSpace (image φ)] [BorelSpace (image φ)] (μ : Measure (image φ)) [μ.IsHaarMeasure] [IsProbabilityMeasure μ] (f : image φ → ℂ) :
    Continuous f → (∀ x y, f (x * y * x⁻¹) = f y) → HasLogarithmicMean (fun v => f (g v)) (∫ x, f x ∂μ)
  primes (d : ℕ) (r : image φ →ₜ* U d) : ∃ B, IsParameter B (r.comp (toImage φ)) ∧ PrimeSum (fun v => (r (g v)).val.trace) (primeNumberMainTerm (poles B)) ∧
    (poles B).count 0 = fixedDim fun x => (r x).val
  natural : (Equidistributed g ↔ Untwisted φ) ∧ (IsEquidistributed g ↔ Untwisted φ)
def Chebotarev : Prop := ∀ z : RamanujanSelberg.Pl k → Grp D k, (∀ v, IsFrobenius v (z v)) → Distribution φ fun v => toImage φ (z v)
end

variable (k) in
def Twists : Prop := ∀ π : CF k, (IsNormalised {π} → π.f.Unitary) ∧ (π.f.Unitary → (∃! t : ℝ, IsNormalised {normTwist (t * I) π}) ∧
  (∀ t : ℝ, satI {normTwist (t * I) π} =ᶠ[cofinite] twist (satI {π}) t) ∧ ((FiniteDet (satI {π}) ∨ ∀ᶠ v in cofinite, ∀ z ∈ satI {π} v, IsAlgebraic ℚ z) → IsNormalised {π}))

def IsTwist (π π' : CF k) (χ : AutomorphicRepresentationsGL.Hecke k) : Prop := BaseChangeAndInduction.UH χ ∧ twI χ {π'} = {π}
def Dihedral (π : CF k) : Prop := ∃ χ, χ.χ ≠ 1 ∧ IsTwist π π χ
def HasNonscalarInfChar (π : CF k) : Prop := ∃ τ, ∃ z ∈ π.f.inf τ, ∃ w ∈ π.f.inf τ, z ≠ w
def IsUnitaryPart (a : RamanujanSelberg.Pl k → Multiset ℂ) (B : Isob k) : Prop := AutomorphicTensorProduct.Unit B ∧ ∀ᶠ v in cofinite, satI B v = (a v).map fun α : ℂ => α / ‖α‖

def Governs {n ℓ : ℕ} [Fact ℓ.Prime] (ρ : Rep D k n) (σ : PadicAlgCl ℓ ≃+* ℂ) (R : Gal(AlgebraicClosure k/k) →* GL (Fin n) (PadicAlgCl ℓ)) : Prop :=
  FontaineMazurTheory.SatoTate.Law σ.toRingHom R ∧ ∀ G, IsMaximalCompact (algebraicGroup σ.toRingHom R) G →
    (Set.range fun x : G => x.val.val.charpoly) = (Set.range fun x : image ρ => x.val.val.charpoly) ∧
    ∀ [MeasurableSpace G] [BorelSpace G] (ν : Measure G) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
      [MeasurableSpace (image ρ)] [BorelSpace (image ρ)] (μ : Measure (image ρ)) [μ.IsHaarMeasure] [IsProbabilityMeasure μ],
      ν.map (fun x => Law.coefficients x.val.val) = μ.map fun x => Law.coefficients x.val.val

variable (D k)

structure Sums : Prop where
  frobenius (v) : ∃ z : Grp D k, IsFrobenius v z
  satake (n A) (ρ : Rep D k n) : IsParameter A ρ → (∀ᶠ v in cofinite, SphI A v) ∧ ∀ v z, SphI A v → IsFrobenius v z → unitaryMatrixEigenvalues (ρ z) = satI A v
  single (n) (ρ : Rep D k n) : Chebotarev ρ ∧ ∀ A, IsParameter A ρ → IsNormalised A → Untwisted ρ
  joint (J : Type) [Fintype J] (n : J → ℕ) (ρ : ∀ i, Rep D k (n i)) : Chebotarev (family ρ) ∧ (∀ i, (image (family ρ)).map (Pi.evalMonoidHom _ i) = image (ρ i)) ∧
    ∀ A : J → Isob k, (∀ i, IsParameter (A i) (ρ i) ∧ IsNormalised (A i)) → Untwisted (family ρ)

structure Groups : Prop where
  named (n) (π : CF k) (ρ : Rep D k n) : IsParameter {π} ρ → Untwisted ρ → SatoTateGroupClassification (satI {π}) (image ρ)
  projection (J : Type) [Fintype J] (n : J → ℕ) (A : J → Isob k) (ρ : ∀ i, Rep D k (n i)) (i) : (∀ i, IsParameter (A i) (ρ i)) → Untwisted (family ρ) → (A i).card = 1 →
    Projection (fun i => satI (A i)) (image (family ρ)) i
  two (π : CF k) (ρ : Rep D k 2) : IsParameter {π} ρ → Untwisted ρ → (HasNonscalarInfChar π → (¬Dihedral π → Full (image ρ)) ∧ (Dihedral π → Monomial (image ρ))) ∧
    (¬HasNonscalarInfChar π → ∃ p r, Klein (image ρ ⧸ Subgroup.center (image ρ)) p r)
  product (J : Type) [Fintype J] (π : J → CF k) (ρ : J → Rep D k 2) : (∀ i, IsParameter {π i} (ρ i) ∧ HasNonscalarInfChar (π i) ∧ ¬Dihedral (π i)) → Untwisted (family ρ) →
    (Pairwise fun i j => ¬∃ χ, IsTwist (π i) (π j) χ) → ∀ s : J → U 2, (∀ i, (s i).val.det = 1) → s ∈ image (family ρ)

def Algebraic : Prop := ∀ A : Isob k, IsLAlgebraic A → ∃ B, (∀ B', IsUnitaryPart (satI A) B' ↔ B' = B) ∧ IsNormalised B ∧ AutomorphicTensorProduct.rank B = AutomorphicTensorProduct.rank A ∧
  ∀ (ℓ : ℕ) [Fact ℓ.Prime], Nonempty (PadicAlgCl ℓ ≃+* ℂ) ∧ ∀ σ : PadicAlgCl ℓ ≃+* ℂ,
    (∃ R : Gal(AlgebraicClosure k/k) →* GL (Fin (AutomorphicTensorProduct.rank A)) (PadicAlgCl ℓ), IsGeometric R ∧ MainClauses.ArithmeticGeometry.Matches σ R A) ∧
    ∀ n (ρ : Rep D k n) R, IsParameter B ρ → IsGeometric R → MainClauses.ArithmeticGeometry.Matches σ R A → Governs ρ σ R

def Cohomology : Prop := ∀ (X : Scheme.{0}) (f : X ⟶ Spec (.of k)) (d : ℕ), ReciprocityAllWeights.EtaleCohomologyOfVarieties.IsVariety d f → ∃ b P, Etale.IsWeilSystem d f b P ∧ Nonempty (Qb ≃ₐ[k] AlgebraicClosure k) ∧
  ∀ i, ∃ B, IsUnitaryPart (fun v => (P i v).aroots ℂ) B ∧ IsNormalised B ∧ AutomorphicTensorProduct.rank B = b i ∧
    ∀ (ρ : Rep D k (b i)) (ℓ : ℕ) [Fact ℓ.Prime] (c : Qb ≃ₐ[k] AlgebraicClosure k) (σ : PadicAlgCl ℓ ≃+* ℂ) R, IsParameter B ρ → ReciprocityAllWeights.EtaleCohomologyOfVarieties.IsCohomology f i R →
      Governs ρ σ (R.comp c.autCongr.symm.toMonoidHom)

def EllipticCurves : Prop := (∀ (W : WeierstrassCurve k) [W.IsElliptic], ∃ B, (∀ B', IsUnitaryPart (eigenvalues W) B' ↔ B' = B) ∧ IsNormalised B ∧ AutomorphicTensorProduct.rank B = 2 ∧
    ∀ (ρ : Rep D k 2) (ℓ : ℕ) [Fact ℓ.Prime] (ι : PadicAlgCl ℓ →+* ℂ) T G, IsParameter B ρ → IsTateRep W T → IsMaximalCompact (algebraicGroup ι (cohomology T)) G →
      ∃ g, ∀ x, x ∈ G ↔ ∃ y ∈ image ρ, y.val = (g * x * g⁻¹).val) ∧
  ∀ (J : Type) [Fintype J] (W : J → WeierstrassCurve k) [∀ i, (W i).IsElliptic] (B : J → Isob k) (ρ : J → Rep D k 2),
    (∀ i, IsUnitaryPart (eigenvalues (W i)) (B i) ∧ IsParameter (B i) (ρ i) ∧ ∀ (e : k →+* ℂ) α, ¬HasComplexMultiplier ((W i).map e) α) →
    (Pairwise fun i j => ¬Twisted (fun v => traceAt (W i) v) fun v => traceAt (W j) v) → ∀ s, s ∈ image (family ρ) ↔ ∀ i, (s i).val.det = 1

def ModularForms : Prop := Nonempty (k ≃+* ℚ) → ∀ (J : Type) [Fintype J] (κ : J → Kind) (N : J → ℕ) (χ : ∀ i, DirichletCharacter ℂ (N i)) (f : J → _) (b : J → ℕ → ℂ) (e : J → ℕ) (η : J → ℂ)
  (A : J → Isob k) (ρ : J → Rep D k 2), (∀ i, Normal (κ i) (χ i) (f i) (b i) (e i) (η i) ∧ (κ i).s ≠ 0 ∧ Newform.HasEigenvalues (χ i) (b i) (A i) ∧ IsParameter (A i) (ρ i)) →
    (∀ i, IsNormalised (A i) ∧ (¬IsDihedral (b i) → ∀ s, s ∈ image (ρ i) ↔ ∃ m : ℕ, s.val.det = χ i m) ∧ (IsDihedral (b i) → Monomial (image (ρ i)) ∧
      (χ i = 1 → ∃ g : GL (Fin 2) ℂ, ∀ x : GL (Fin 2) ℂ, (∃ y ∈ image (ρ i), y.val = x.val) ↔ g * x * g⁻¹ ∈ Law.NormaliserU1))) ∧
    ((∀ i, ¬IsDihedral (b i)) → (Pairwise fun i j => ¬Twisted (fun v : RamanujanSelberg.Pl ℚ => b i (nm v)) fun v => b j (nm v)) →
      ∀ s, s ∈ image (family ρ) ↔ ∃ m : ℕ, ∀ i, (s i).val.det = χ i m)

structure OverField : Prop where
  sums : Sums D k
  groups : Groups D k
  algebraic : Algebraic D k
  cohomology : Cohomology D k
  ellipticCurves : EllipticCurves D k
  modularForms : ModularForms D k

def Result : Prop := GlobalCorrespondence ∧ Newform.LocalGlobal ∧ Laws ∧ (∀ (k : Fld) [NumberField k], Twists k) ∧
  ∀ D : Datum, D.IsLanglands → ∀ (k : Fld) [NumberField k], OverField D k

end MainClauses.ArithmeticGeometry.Joint
