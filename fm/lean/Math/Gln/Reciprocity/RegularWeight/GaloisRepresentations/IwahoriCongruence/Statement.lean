import Gln.Reciprocity.RegularWeight.AutomorphicForms.DefiniteUnitary.IwahoriEigenvectors
import Gln.Functoriality.SmallRank.GaloisRepresentations.RankOne.Families
open scoped NumberField Matrix Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
open NonPolarizableAndCovers (HasIwahoriEigenvector refinementEigenvalue fundamentalCoweight)
set_option linter.unusedVariables false
noncomputable section
namespace EichlerShimuraIwahori
section
variable {k : Fld} [NumberField k] {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) {N : ℕ}
abbrev ms (α : Fin N → ℂ) : Multiset ℂ := Finset.univ.val.map α
def IwN (k : Fld) (P : Ideal Zb) (r : Rep N (Ol p)) (H : ℂ[X]) : Prop :=
  (∀ φ, IsFrob k P φ → IsNilpotent (aeval (gen r φ⁻¹).val (H.map ι.symm.toRingHom))) ∧
  ∀ s ∈ Ine P ⊓ Gal k, IsNilpotent ((gen r s).val - 1)
variable [IsCMField k]
def IwahoriRelationSupercuspidal (E₀ : Fld) {n : ℕ} (a : (k →+* ℂ) → Fin (n + 1) → ℤ) {w : Pl k} (v : UnitarySimilitudeShimura.Over k w) (w₀ : Pl k) : Prop :=
  ∀ (P : Cusp k (Fin (n + 1))) (r : Rep (n + 1) (Ol p)) α, Coh a P → SphIn P → AutomorphicRepresentationsGL.SC (P.loc w₀) → HasIwahoriEigenvector (P.loc w) α →
    AtS ι E₀ (ovP k p ∪ {w | ¬ (P.loc w).Sph}) (fun w => AutomorphicTensorProduct.sat (P.loc w)) r → IwN ι k v.P r (NormalizedHeckePolynomial (n + 1) w (ms α))
end
def RefinementsAsMultisets : Prop := ∀ (E : Fld) [NumberField E] (w : Pl E) (N : ℕ) (ρ : Rp (GLv (Fin N) w)) α, 0 < N → ρ.Good → HasIwahoriEigenvector ρ α →
  (∀ α', HasIwahoriEigenvector ρ α' → ms α' = ms α) ∧ (LocalHarmonicAnalysis.IsUnitarizableSmooth ρ.π → (ms α).map (starRingEnd ℂ) = (ms α).map (·⁻¹))
def TracePolynomialIdentityLimit : Prop := ∀ (l : ℕ) [Fact l.Prime] (N : ℕ) (k : Fld) [NumberField k] (r : Rep N (Ol l)) (a : ℕ → Ol l),
  IsRep (Gal k) r → ∀ (Mem : Rep N (Ol l) → (ℕ → Ol l) → Prop),
  (∀ m : ℕ, ∃ (J : Type) (_ : Fintype J) (ρ : J → Rep N (Ol l)) (b : J → ℕ → Ol l) (D : Set G),
    D ⊆ Gal k ∧ (Gal k : Set G) ⊆ closure D ∧ (∀ j, IsRep (Gal k) (ρ j) ∧ Mem (ρ j) (b j)) ∧
    ∀ Q : MvPolynomial (D ⊕ ℕ) (Ol l), (∀ j, MvPolynomial.eval (Sum.elim (fun g : D => (ρ j g).val.trace) (b j)) Q = 0) →
      (l : Ol l) ^ m ∣ MvPolynomial.eval (Sum.elim (fun g : D => (r g).val.trace) a) Q) →
  (∀ Q : MvPolynomial (Gal k ⊕ ℕ) (Ol l),
    (∀ ρ b, IsRep (Gal k) ρ → Mem ρ b → MvPolynomial.eval (Sum.elim (fun g : Gal k => (ρ g).val.trace) b) Q = 0) →
    MvPolynomial.eval (Sum.elim (fun g : Gal k => (r g).val.trace) a) Q = 0) ∧
  ∀ g ∈ Gal k, ∀ F : (MvPolynomial ℕ (Ol l))[X],
    (∀ ρ b, IsRep (Gal k) ρ → Mem ρ b → IsNilpotent (aeval (ρ g).val (F.map (MvPolynomial.eval b)))) →
    IsNilpotent (aeval (r g).val (F.map (MvPolynomial.eval a)))
def FsI : Prop := AllL fun k _ _ p _ ι => ∀ n (l l' : AlgebraicWeight₂ (A0 k n)) (D : DefiniteUnitaryForms₂ l) (D' : DefiniteUnitaryForms₂ l') Y (S : Finset (Pl k)) lam w₀ w ρ α,
  UnitaryLift.Unr k → (∀ u ∈ ovP k p, cP u ≠ u ∧ u ∈ S) → w₀ ∈ ovP k p → (∀ u ∈ S, cP u ∈ S) → w ∈ S → w ∉ ovP k p → cP w ≠ w →
  IsIrreducibleSubrepresentation D.M Y → IsSphericalAtInertPlaces D.q D.M Y → D.Off Y S lam → IsSplitLocalComponent D.q D.M Y w ρ → HasIwahoriEigenvector ρ α →
  ∃ (a : Ix (n + 1) S → Ol p) (u : ℕ → Ol p), IsEv ι lam a ∧ (∀ j ≤ n + 1, ι (u j) = refinementEigenvalue w α (fundamentalCoweight (n + 1) j)) ∧
    ∀ m : ℕ, ∃ (J : Type) (_ : Fintype J) (Y' : J → Submodule ℂ D'.M.Y) (lam' : J → Pl k → Multiset ℂ)
      (b : J → Ix (n + 1) S → Ol p) (α' : J → Fin (n + 1) → ℂ) (u' : J → ℕ → Ol p),
      (∀ j, IsIrreducibleSubrepresentation D'.M (Y' j) ∧ IsSphericalAtInertPlaces D'.q D'.M (Y' j) ∧ (∃ ρ, IsSplitLocalComponent D'.q D'.M (Y' j) w₀ ρ ∧ AutomorphicRepresentationsGL.SC ρ) ∧ D'.Off (Y' j) S (lam' j) ∧
        IsEv ι (lam' j) (b j) ∧ (∃ ρ', IsSplitLocalComponent D'.q D'.M (Y' j) w ρ' ∧ HasIwahoriEigenvector ρ' (α' j)) ∧
        ∀ i ≤ n + 1, ι (u' j i) = refinementEigenvalue w (α' j) (fundamentalCoweight (n + 1) i)) ∧
      ∀ Q : MvPolynomial (Ix (n + 1) S ⊕ Fin (n + 2)) (Ol p),
        (∀ j, MvPolynomial.eval (Sum.elim (b j) fun i : Fin (n + 2) => u' j i) Q = 0) →
        (p : Ol p) ^ m ∣ MvPolynomial.eval (Sum.elim a fun i : Fin (n + 2) => u i) Q
def IwahoriCongruenceImplication₂ : Prop := LocalInputs₃ → HeckePreservesSpherical → LocalTraceProperties → UnitarySpectralExpansion → SupercuspidalForcingCharacters → NonPolarizableAndCovers.IwahoriOperatorsMultiply → NonPolarizableAndCovers.IwahoriRefinements → FsI
def CuspidalToDefiniteTransfer : Prop := AllL fun k _ _ p _ ι => ∀ (E₀ : Fld) n (l l' : AlgebraicWeight₂ (A0 k n)) (D : DefiniteUnitaryForms₂ l) (D' : DefiniteUnitaryForms₂ l') Y (S : Set (Pl k)) lam
  (r : Rep (n + 1) (Ol p)) (w : Pl k) (v : UnitarySimilitudeShimura.Over k w) (w₀ : Pl k) ρ α, UnitarySimilitudeShimura.Base k E₀ → IsLargeCMField k (n + 1) →
  (∀ u ∈ ovP k p, cP (E := k) u ≠ u) → IsIrreducibleSubrepresentation D.M Y → IsSphericalAtInertPlaces D.q D.M Y → S.Finite → D.Off Y S lam → AtS ι E₀ S lam r →
  w ∉ ovP k p → cP w ≠ w → w₀ ∈ ovP k p → IsSplitLocalComponent D.q D.M Y w ρ → HasIwahoriEigenvector ρ α → IwahoriRelationSupercuspidal ι E₀ l'.a v w₀ →
  IwN ι k v.P r (NormalizedHeckePolynomial (n + 1) w (ms α))
def IwahoriCongruenceImplication : Prop := SpectralInputs → Up → WeakGaloisRepresentationsOfCuspForms → FsI → TracePolynomialIdentityLimit → CuspidalToDefiniteTransfer
def IwahoriRelationWeightZeroOddRank : Prop := AllL fun k _ _ p _ ι => ∀ (E₀ : Fld) (n : ℕ) (w : Pl k) (v : UnitarySimilitudeShimura.Over k w) (s : Pl k), UnitarySimilitudeShimura.Base k E₀ → UnitaryLift.Unr k →
  Even n → 0 < n → cP s ≠ s → w ∉ ovP k p → UnitarySimilitudeShimura.SplitE E₀ w → IwahoriRelationSupercuspidal ι E₀ (0 : (k →+* ℂ) → Fin (n + 1) → ℤ) v s
def EvI : Prop := ∀ n, Even (n + 1) → ∃ k₀, 1 ≤ k₀ ∧ AllK fun E _ _ => IsLargeCMField E (n + 1 + 1) → ∀ (l : AlgebraicWeight₂ (A0 E n)) (l₁ : AlgebraicWeight₂ (A0 E 0))
  (L : AlgebraicWeight₂ (A0 E (n + 1))) (D : DefiniteUnitaryForms₂ L), IsArithmeticProgressionWeight k₀ (wt L) → (∀ i j, wt L i j.succ = wt l i j) → (∀ i, wt l₁ i 0 = wt L i 0 + (n + 1)) →
  ∀ (P : Cusp E (Fin (n + 1))) (P₁ : Cusp E (Fin (0 + 1))), Coh l.a P → SphIn P → Coh l₁.a P₁ → SphIn P₁ →
  ∀ μ R, IsSplittingCharacter μ → UnrOff μ R → ∀ u, cP u ≠ u → u ∉ R → cP u ∉ R → (P.loc u).Sph → (P₁.loc u).Sph →
  ∀ w₁ α, cP w₁ ≠ w₁ → w₁ ∉ R → cP w₁ ∉ R → w₁ ≠ u → w₁ ≠ cP u → HasIwahoriEigenvector (P.loc w₁) α → (P₁.loc w₁).Sph →
  ∃ Y, IsIrreducibleSubrepresentation D.M Y ∧ IsSphericalAtInertPlaces D.q D.M Y ∧ (∃ ρ α', IsSplitLocalComponent D.q D.M Y w₁ ρ ∧ HasIwahoriEigenvector ρ α' ∧
      ms α' = twistedParameterSum μ (n + 1) 1 w₁ (ms α) (AutomorphicTensorProduct.sat (P₁.loc w₁))) ∧
    ∀ w, cP w ≠ w → w ∉ R → cP w ∉ R → w ≠ u → w ≠ cP u → w ≠ w₁ → w ≠ cP w₁ → (P.loc w).Sph → (P₁.loc w).Sph →
      ∃ ρ, IsSplitLocalComponent D.q D.M Y w ρ ∧ ρ.Sph ∧ AutomorphicTensorProduct.sat ρ = twistedParameterSum μ (n + 1) 1 w (AutomorphicTensorProduct.sat (P.loc w)) (AutomorphicTensorProduct.sat (P₁.loc w))
def IwahoriEigenvectorTransferOfInputs : Prop := SpectralInputs → Key → Up → Down → AnisotropicFrameExistence → EulerPoincareTraceIsTrace₂ → ConjugatePlaceComponent → NonPolarizableAndCovers.IwahoriOperatorsMultiply → NonPolarizableAndCovers.IwahoriRefinements → EvI
def IwB : Prop := AllL fun k _ _ p _ ι => ∀ (E₀ : Fld) (n : ℕ) (P : Cusp k (Fin (n + 1))) a (S : Set (Pl k))
  (r : Rep (n + 1) (Ol p)) (w : Pl k) (v : UnitarySimilitudeShimura.Over k w) α, 0 < n → IsLargeBaseField k E₀ (n + 1) p → Coh a P → SphIn P → S.Finite →
  AtS ι E₀ S (fun w => AutomorphicTensorProduct.sat (P.loc w)) r → w ∉ ovP k p → UnitarySimilitudeShimura.SplitE E₀ w → HasIwahoriEigenvector (P.loc w) α →
  IwN ι k v.P r (NormalizedHeckePolynomial (n + 1) w (ms α))
def IwahoriRelationBaseFieldOfInputs (ExistsTwoCharactersOfWeight : Prop) : Prop := SpectralInputs → Up → Down → WeakGaloisRepresentationsOfCuspForms → GaloisAlgebraicCharacter → CharactersUnramifiedAtPlaces → ExistsTwoCharactersOfWeight → EvI → CuspidalToDefiniteTransfer → IwahoriRelationWeightZeroOddRank → RefinementsAsMultisets → IwB
def EichlerShimuraIwahoriAnyRank : Prop := AllL fun k _ _ p _ ι => ∀ (n : ℕ) (P : Cusp k (Fin (n + 1))) (r : Rep (n + 1) (Ol p)),
  P.IsRegularAlgebraicConjSelfDual → IsRep (Gal k) r → AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal k) (gen r) →
  (∀ᶠ w in cofinite, ∀ v : UnitarySimilitudeShimura.Over k w, UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P r (NormalizedHeckePolynomial (n + 1) w (AutomorphicTensorProduct.sat (P.loc w)))) →
  ∀ (w : Pl k) (v : UnitarySimilitudeShimura.Over k w) α, w ∉ ovP k p → cP w ≠ w → HasIwahoriEigenvector (P.loc w) α → IwN ι k v.P r (NormalizedHeckePolynomial (n + 1) w (ms α))
def IwahoriTowerImplication : Prop := SpectralInputs → QuadraticStepExistence → PlaceSplittingProperties → ConjugateSelfDualPolarisation → WeakGaloisRepresentationsOfCuspForms → RefinementsAsMultisets → NonPolarizableAndCovers.IwahoriRefinements → IwB → EichlerShimuraIwahoriAnyRank
def CharpolyFrobeniusIwahori : Prop := AllL fun k _ _ p _ ι => ∀ (n : ℕ) (P : Cusp k (Fin (n + 1))) (r : Rep (n + 1) (Ol p)),
  P.IsRegularAlgebraicConjSelfDual → IsRep (Gal k) r → AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal k) (gen r) →
  (∀ᶠ w in cofinite, ∀ v : UnitarySimilitudeShimura.Over k w, UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P r (NormalizedHeckePolynomial (n + 1) w (AutomorphicTensorProduct.sat (P.loc w)))) →
  ∀ (w : Pl k) (v : UnitarySimilitudeShimura.Over k w) α, w ∉ ovP k p → cP w ≠ w → HasIwahoriEigenvector (P.loc w) α →
    (∀ φ, IsFrob k v.P φ → (gen r φ⁻¹).val.charpoly.map ι.toRingHom = NormalizedHeckePolynomial (n + 1) w (ms α)) ∧
    ∀ s ∈ Ine v.P ⊓ Gal k, IsNilpotent ((gen r s).val - 1)
end EichlerShimuraIwahori
