import Gln.Reciprocity.RegularWeight.GaloisRepresentations.IwahoriCongruence.Statement
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.IwahoriPatching.Statements
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DefiniteUnitary.DoubleCosetComposition
import Gln.Functoriality.SmallRank.PadicGroups.Characters.GeneralLinearGroup
import Gln.Functoriality.SmallRank.PadicGroups.Characters.ConvolutionOperators
import Gln.Functoriality.SmallRank.Analysis.IntegralTransforms.GammaVerticalStrips
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.PowerSumsTriangularMatrices
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalData.Transport
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableDeformations.PurityStatements
import Gln.Functoriality.SmallRank.PadicHodgeTheory.TameInertiaWeights.EmbeddingsKrasner
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableLattices.ChangeOfWeightLifting
section
open scoped NumberField Matrix Classical Pointwise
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
namespace EichlerShimuraIwahori.IwahoriCharpolyStatements
section
variable {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) {N : ℕ}
def HasCharpolyAtPrime (k : Fld) (P : Ideal Zb) (r : Rep N (Ol p)) (H : ℂ[X]) : Prop :=
  ∀ φ, IsFrob k P φ → (gen r φ⁻¹).val.charpoly.map ι.toRingHom = H
def IsStronglyIrreducible (k : Fld) (r : Rep N (Ol p)) : Prop := ∀ K : Fld, FiniteDimensional ℚ K → Gal K ≤ Gal k → Irr (Gal K) (gen r)
end
def PrimeRankApproximant (k : Fld) [NumberField k] [IsCMField k] (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (n : ℕ) (P : Cusp k (Fin (n + 1)))
    (r : Rep (n + 1) (Ol p)) : Prop :=
  (n + 1).Prime ∧ Odd (n + 1) ∧ n + 1 ≠ p ∧ (∃ w₀ ∈ ovP k p, AutomorphicRepresentationsGL.SC (P.loc w₀)) ∧
  P.IsRegularAlgebraicConjSelfDual ∧ IsRep (Gal k) r ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal k) (gen r) ∧
  ∀ᶠ w in cofinite, ∀ v : UnitarySimilitudeShimura.Over k w, UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P r (NormalizedHeckePolynomial (n + 1) w (AutomorphicTensorProduct.sat (P.loc w)))
def ApproximantIwahoriCharpoly : Prop := AllL fun k _ _ p _ ι => ∀ (n : ℕ) (P : Cusp k (Fin (n + 1))) (r : Rep (n + 1) (Ol p)),
  PrimeRankApproximant k p ι n P r → ∀ (w : Pl k) (v : UnitarySimilitudeShimura.Over k w) α, w ∉ ovP k p → cP w ≠ w → HasIwahoriEigenvector (P.loc w) α →
    HasCharpolyAtPrime ι k v.P r (NormalizedHeckePolynomial (n + 1) w (ms α))
def PolRed : Prop := ApproximantIwahoriCharpoly → CharpolyFrobeniusIwahori
def IwahoriCharpolyReductionImplication : Prop := SpectralInputs → QuadraticStepExistence → PlaceSplittingProperties → ConjugateSelfDualPolarisation → WeakGaloisRepresentationsOfCuspForms → RefinementsAsMultisets → NonPolarizableAndCovers.IwahoriRefinements → Up → Down → TracePolynomialIdentityLimit → FsI → EvI → EichlerShimuraIwahoriAnyRank → PolRed
def ApproximantIrreducible : Prop := AllL fun k _ _ p _ ι => ∀ (n : ℕ) (P : Cusp k (Fin (n + 1))) (r : Rep (n + 1) (Ol p)),
  PrimeRankApproximant k p ι n P r → Irr (Gal k) (gen r)
def PolInd : Prop := AllL fun k _ _ p _ ι => ∀ (n : ℕ) (P : Cusp k (Fin (n + 1))) (r : Rep (n + 1) (Ol p)),
  PrimeRankApproximant k p ι n P r → Irr (Gal k) (gen r) → ¬ IsStronglyIrreducible k r → ∀ (w : Pl k) (v : UnitarySimilitudeShimura.Over k w) α, w ∉ ovP k p → cP w ≠ w →
    HasIwahoriEigenvector (P.loc w) α → HasCharpolyAtPrime ι k v.P r (NormalizedHeckePolynomial (n + 1) w (ms α))
def EichlerShimuraAllFields : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (K : Fld) [NumberField K] (ι : Ql l ≃+* ℂ), FramedDeformation.IwahoriSelfPatching.EichlerShimuraAllForms l m K ι
def EichlerShimuraAllFieldsOfIwahori : Prop := EichlerShimuraIwahoriAnyRank → EichlerShimuraAllFields
def SplitBaseChangeEigenvalue : Prop := AllL fun k _ _ p _ ι => ∀ (n : ℕ) (P : Cusp k (Fin (n + 1))) (r : Rep (n + 1) (Ol p)),
  PrimeRankApproximant k p ι n P r → IsStronglyIrreducible k r → ∀ (w : Pl k) (v : UnitarySimilitudeShimura.Over k w) α, w ∉ ovP k p → cP w ≠ w → HasIwahoriEigenvector (P.loc w) α →
  ∃ (K : Fld) (_ : NumberField K) (wt : (K →+* ℂ) → Fin (n + 1) → ℤ) (π : Cusp K (Fin (n + 1)))
    (r' : Rep (n + 1) (Ol p)) (B : Finset ℕ) (U : Set (Ideal Zb)) (w' : TameTaylorWilesSystems.Pl K) (ϖ : (TameTaylorWilesSystems.Fv w')ˣ) (u : ℕ → Ql p),
    (∃ X : GL (Fin (n + 1)) (Ql p), ∀ g ∈ Gal K, gen r' g = X * gen r g * X⁻¹) ∧ FramedDeformation.IwahoriSelfPatching.Ready K ι wt π r' B U ∧ v.P ∈ U ∧ (∀ P' ∈ U, ∃ g ∈ Gal (PolarisedDeformation.kp K), g • v.P = P') ∧ TameTaylorWilesSystems.Ov w' v.P ∧ TameTaylorWilesSystems.Unif ϖ ∧
    FramedDeformation.IwahoriSelfPatching.HasIwahoriEigenvector₂ ι π w' ϖ u ∧
    Finset.univ.val.map (fun i : Fin (n + 1) => ι (FramedDeformation.IwahoriSelfPatching.aU w' u i)) =
      (ms α).map (fun a => (SymplecticTransfer.qv w : ℂ) ^ ((((n + 1 : ℕ) : ℂ) - 1) / 2) * a) ∧
    ∀ φ, IsFrob k v.P φ → ∃ φ' ∈ loc K v.P, TameTaylorWilesSystems.rc w' v.P φ'⁻¹ = ϖ ∧
      (gen r φ⁻¹).val.charpoly = (gen r' φ'⁻¹).val.charpoly
def SplitBaseChangeOfEichlerShimura : Prop := EichlerShimuraIwahoriAnyRank → SplitBaseChangeEigenvalue
section
open Crystallinity
def EvGI : Prop := ∀ n, 0 < n → ∃ k₀, 1 ≤ k₀ ∧ AllK fun E _ _ => IsLargeCMField E (n + 1 + 1) → 3 ≤ Fintype.card (AutomorphicRepresentationsGL.CP E) →
  ∀ (l : AlgebraicWeight₂ (A0 E n)) (l₁ : AlgebraicWeight₂ (A0 E 0)) (L : AlgebraicWeight₂ (A0 E (n + 1))) (D : DefiniteUnitaryForms₂ L) (i₀ i₁ : AutomorphicRepresentationsGL.CP E)
    (pos : AutomorphicRepresentationsGL.CP E → Fin (n + 1 + 1)) (W : UnitaryTraceComparison.Half E), i₀ ≠ i₁ → IsArithmeticProgressionAt k₀ (wt L) i₀ → IsArithmeticProgressionAt k₀ (wt L) i₁ →
  (∀ i, wt l i = sub (wt L i) {pos i}ᶜ (n + 1)) → (∀ i, wt l₁ i = sub (wt L i) {pos i} 1) →
  ∀ (P : Cusp E (Fin (n + 1))) (P₁ : Cusp E (Fin (0 + 1))), Coh l.a P → SphIn P → Coh l₁.a P₁ → SphIn P₁ →
  ∀ μ R, IsSplittingCharacter μ → UnrOff μ R → centralSignProduct W μ (n + 1) 1 * ∏ i, (-1 : ℂ) ^ (pos i : ℕ) = 1 →
  ∀ u, cP u ≠ u → u ∉ R → cP u ∉ R → (P.loc u).Sph → (P₁.loc u).Sph →
  ∀ w₁ α, cP w₁ ≠ w₁ → w₁ ∉ R → cP w₁ ∉ R → w₁ ≠ u → w₁ ≠ cP u → HasIwahoriEigenvector (P.loc w₁) α → (P₁.loc w₁).Sph →
  ∃ Y, IsIrreducibleSubrepresentation D.M Y ∧ IsSphericalAtInertPlaces D.q D.M Y ∧ (∃ ρ α', IsSplitLocalComponent D.q D.M Y w₁ ρ ∧ HasIwahoriEigenvector ρ α' ∧
      ms α' = twistedParameterSum μ (n + 1) 1 w₁ (ms α) (AutomorphicTensorProduct.sat (P₁.loc w₁))) ∧
    ∀ w, cP w ≠ w → w ∉ R → cP w ∉ R → w ≠ u → w ≠ cP u → w ≠ w₁ → w ≠ cP w₁ → (P.loc w).Sph → (P₁.loc w).Sph →
      ∃ ρ, IsSplitLocalComponent D.q D.M Y w ρ ∧ ρ.Sph ∧ AutomorphicTensorProduct.sat ρ = twistedParameterSum μ (n + 1) 1 w (AutomorphicTensorProduct.sat (P.loc w)) (AutomorphicTensorProduct.sat (P₁.loc w))
def IwahoriEigenvalueImplication : Prop := SpectralInputs → Key → Up → Down → ConjugatePlaceComponent → NonPolarizableAndCovers.IwahoriOperatorsMultiply → NonPolarizableAndCovers.IwahoriRefinements → EvGI
end
end EichlerShimuraIwahori.IwahoriCharpolyStatements
end
end
section
open scoped NumberField Matrix Classical Pointwise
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
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori.SolubleBaseChangeStatements₂

def SolubleBaseChangeExists : Prop := AllL fun k _ _ p _ ι => ∀ (n : ℕ) (P : Cusp k (Fin (n + 1))) (r : Rep (n + 1) (Ol p)),
  IwahoriCharpolyStatements.PrimeRankApproximant k p ι n P r → IwahoriCharpolyStatements.IsStronglyIrreducible k r → ∀ (w : Pl k) (v : UnitarySimilitudeShimura.Over k w) α, w ∉ ovP k p → cP w ≠ w →
  HasIwahoriEigenvector (P.loc w) α →
  ∃ (K : Fld) (_ : NumberField K) (wt : (K →+* ℂ) → Fin (n + 1) → ℤ) (π : Cusp K (Fin (n + 1)))
    (r' : Rep (n + 1) (Ol p)) (B : Finset ℕ) (U : Set (Ideal Zb)) (w' : TameTaylorWilesSystems.Pl K) (ϖ : (TameTaylorWilesSystems.Fv w')ˣ) (u : ℕ → Ql p),
    (∃ X : GL (Fin (n + 1)) (Ql p), ∀ g ∈ Gal K, gen r' g = X * gen r g * X⁻¹) ∧ FramedDeformation.IwahoriSelfPatching.Ready K ι wt π r' B U ∧
    v.P ∈ U ∧ (∀ P' ∈ U, ∃ g ∈ Gal (PolarisedDeformation.kp K), g • v.P = P') ∧ TameTaylorWilesSystems.Ov w' v.P ∧ TameTaylorWilesSystems.Unif ϖ ∧
    FramedDeformation.IwahoriSelfPatching.HasIwahoriEigenvector₂ ι π w' ϖ u ∧ (∀ j ≤ n + 1, ι (u j) = refinementEigenvalue w α (fundamentalCoweight (n + 1) j)) ∧
    Ideal.absNorm w'.asIdeal = Ideal.absNorm w.asIdeal ∧ Dec v.P ⊓ Gal k ≤ Gal K ∧
    ∀ φ, IsFrob k v.P φ → ∃ t ∈ Ine v.P ⊓ Gal k, TameTaylorWilesSystems.rc w' v.P (t * φ⁻¹) = ϖ

def SplitBaseChangeOfExistence : Prop := EichlerShimuraIwahoriAnyRank → SolubleBaseChangeExists → IwahoriCharpolyStatements.SplitBaseChangeEigenvalue

end EichlerShimuraIwahori.SolubleBaseChangeStatements₂
end
end
section
open NumberField Matrix MeasureTheory
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer SymplecticTransfer.LB LocalHarmonicAnalysis.Jac AutomorphicRepresentationsGL SimpleTraceFormula SimpleTraceFormula.Iw
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori.IwahoriEigenvalueOfEigenvector
theorem omg_antitone (N k : ℕ) : Antitone (NonPolarizableAndCovers.fundamentalCoweight N k) := fun i j hij => by
  have := Fin.le_iff_val_le_val.1 hij
  simp only [NonPolarizableAndCovers.fundamentalCoweight]; split_ifs <;> omega
theorem hasIwahoriEigenvector_of_eig (E : CharactersWithLocalConditions.Fld) [NumberField E] (w : Pl E) (N : ℕ) (ρ : Rp (GLv (Fin N) w)) (g : ρ.Good)
    (y : ρ.Y) (hy : y ∈ UnitaryBaseChange.fx ρ (AutomorphicRepresentationsGL.Iw w N)) (y0 : y ≠ 0) (c : ℕ → ℂ)
    (hc : ∀ k ≤ N, UnitaryBaseChange.hk ρ (AutomorphicRepresentationsGL.Iw w N) (SymplecticTransfer.tμ N w (NonPolarizableAndCovers.fundamentalCoweight N k)) y = c k • y) :
    ∃ α, NonPolarizableAndCovers.HasIwahoriEigenvector ρ α ∧ ∀ k ≤ N, c k = NonPolarizableAndCovers.refinementEigenvalue w α (NonPolarizableAndCovers.fundamentalCoweight N k) := by
  let m : MeasurableSpace (GLv (Fin N) w) := borel _
  have : BorelSpace (GLv (Fin N) w) := ⟨rfl⟩
  have : LG (GLv (Fin N) w) := SimpleTraceFormula.locallyCompactGroup_generalLinear
  obtain ⟨μ, uμ⟩ := SimpleTraceFormula.exists_isTwoSidedHaarMeasure_generalLinear (v := w) (n := N)
  have O := SimpleTraceFormula.operatorDatum
  have hs := g.1
  have := fd_adm (LocalHarmonicAnalysis.admissible_of_smooth_irreducible_GL w ρ.π g.1 g.2) (I_open (v := w) (n := N))
  let y' : fx ρ.π (AutomorphicRepresentationsGL.Iw w N) := ⟨y, fun k hk => hy ⟨k, hk⟩⟩
  let W : Submodule ℂ (fx ρ.π (AutomorphicRepresentationsGL.Iw w N)) := ⨅ (k : ℕ) (_ : k ≤ N),
    Module.End.eigenspace (IwahoriHeckeOperator₃ hs (NonPolarizableAndCovers.fundamentalCoweight N k)) (((qv w : ℂ) ^ SS' 0 (mu N) (mu N) (NonPolarizableAndCovers.fundamentalCoweight N k))⁻¹ * c k)
  have mW : ∀ x, x ∈ W ↔ ∀ k ≤ N, IwahoriHeckeOperator₃ hs (NonPolarizableAndCovers.fundamentalCoweight N k) x =
      (((qv w : ℂ) ^ SS' 0 (mu N) (mu N) (NonPolarizableAndCovers.fundamentalCoweight N k))⁻¹ * c k) • x := fun x => by
    simp only [W, Submodule.mem_iInf, Module.End.mem_eigenspace_iff]
  have yW : y' ∈ W := (mW y').2 fun k hk => Subtype.ext (by
    have := NonPolarizableAndCovers.IwahoriCharacterEigenvector.hecke_eq_smul_iwahoriOperator μ O hs (omg_antitone N k) y'
    rw [hc k hk] at this
    rw [Submodule.coe_smul, mul_smul, show y'.1 = y from rfl, this, inv_smul_smul₀ (zpow_ne_zero _ q0)])
  obtain ⟨χ, x, xW, x0, hx⟩ := NonPolarizableAndCovers.CommutingJointCharacters.eig_sub (fun a : {a : Fin N → ℤ // Antitone a} => IwahoriHeckeOperator₃ hs a.1)
    (NonPolarizableAndCovers.IwahoriCharacterEigenvector.commute_iwahoriOperators hs) W (fun a x hx => (mW _).2 fun k hk => by
      show IwahoriHeckeOperator₃ hs (NonPolarizableAndCovers.fundamentalCoweight N k) (IwahoriHeckeOperator₃ hs a.1 x) = _ • IwahoriHeckeOperator₃ hs a.1 x
      rw [← Module.End.mul_apply, (NonPolarizableAndCovers.IwahoriCharacterEigenvector.commute_iwahoriOperators hs ⟨NonPolarizableAndCovers.fundamentalCoweight N k, omg_antitone N k⟩ a).eq,
        Module.End.mul_apply, (mW x).1 hx k hk, map_smul])
    y' yW (fun e => y0 (congrArg Subtype.val e))
  obtain ⟨α, hα, he⟩ := NonPolarizableAndCovers.IwahoriCharacterEigenvector.ev_of_char μ O hs x x0 χ hx
  refine ⟨α, hα, fun k hk => ?_⟩
  have e2 : χ ⟨NonPolarizableAndCovers.fundamentalCoweight N k, omg_antitone N k⟩ = ((qv w : ℂ) ^ SS' 0 (mu N) (mu N) (NonPolarizableAndCovers.fundamentalCoweight N k))⁻¹ * c k :=
    smul_left_injective ℂ x0 ((hx ⟨NonPolarizableAndCovers.fundamentalCoweight N k, omg_antitone N k⟩).symm.trans ((mW x).1 xW k hk))
  rw [← he ⟨NonPolarizableAndCovers.fundamentalCoweight N k, omg_antitone N k⟩, e2, mul_inv_cancel_left₀ (zpow_ne_zero _ q0)]
end EichlerShimuraIwahori.IwahoriEigenvalueOfEigenvector
end
end
section
open CharactersWithLocalConditions Polynomial NumberField
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical
noncomputable section
namespace EichlerShimuraIwahori.FrobeniusCosetHeckeRoot

theorem frob_coset {F : Fld} [NumberField F] {w : TameTaylorWilesSystems.Pl F} {P : Ideal Zb} (hO : TameTaylorWilesSystems.Ov w P) {φ φ' : G}
    (hφ : IsFrob F P φ) {ϖ : (TameTaylorWilesSystems.Fv w)ˣ} (hϖ : TameTaylorWilesSystems.Unif ϖ) (hφr : TameTaylorWilesSystems.rc w P φ' = ϖ) : φ'⁻¹ * φ⁻¹ ∈ Ine P ⊓ Gal F := by
  have hrc := TameTaylorWilesSystems.T.rc F w P hO
  have h0 : TameTaylorWilesSystems.rc w P φ' ≠ 0 := by rw [hφr]; exact Units.ne_zero _
  have hv1 : Valued.v (TameTaylorWilesSystems.rc w P φ⁻¹) = WithZero.exp (-1 : ℤ) := hrc.2.2.2 φ hφ
  have hv2 : Valued.v (TameTaylorWilesSystems.rc w P φ') = WithZero.exp (-1 : ℤ) := by rw [hφr]; exact hϖ
  have h1 : TameTaylorWilesSystems.rc w P φ⁻¹ ≠ 0 := fun h => by rw [h, map_zero] at hv1; exact WithZero.exp_ne_zero hv1.symm
  have e1 : TameTaylorWilesSystems.rc w P φ'⁻¹ = (TameTaylorWilesSystems.rc w P φ')⁻¹ := (hrc.2.2.1 φ' φ' h0 h0).2
  have h2 : TameTaylorWilesSystems.rc w P φ'⁻¹ ≠ 0 := by rw [e1]; exact inv_ne_zero h0
  have e2 := (hrc.2.2.1 φ'⁻¹ φ⁻¹ h2 h1).1
  have hW' := TameTaylorWilesSystems.ParahoricReciprocityLemmas.mem_of_ne hO h0
  have hWf := TameTaylorWilesSystems.ParahoricReciprocityLemmas.frob_mem hO hφ
  refine TameTaylorWilesSystems.TameInertiaGenerator.mem_I hO (mul_mem (inv_mem hW') (inv_mem hWf)) ?_
  rw [e2, e1, map_mul, map_inv₀, hv1, hv2, inv_mul_cancel₀ WithZero.exp_ne_zero]

theorem isFrob_of_rc {F : Fld} [NumberField F] {w : TameTaylorWilesSystems.Pl F} {P : Ideal Zb} (hO : TameTaylorWilesSystems.Ov w P) {φ : G}
    (hl : φ ∈ loc F P) {ϖ : (TameTaylorWilesSystems.Fv w)ˣ} (hϖ : TameTaylorWilesSystems.Unif ϖ) (h : TameTaylorWilesSystems.rc w P φ⁻¹ = ϖ) : IsFrob F P φ := by
  have := hO.1
  obtain ⟨ψ, hψ⟩ := CharactersWithLocalConditions.exists_frob F P
  have hi := (frob_coset hO hψ hϖ h).1
  rw [inv_inv] at hi
  refine ⟨hl.2, fun x => ?_⟩
  have e : φ • x - x ^ Nat.card (NumberField.RingOfIntegers F ⧸ Ideal.under (NumberField.RingOfIntegers F) P) =
      ((φ * ψ⁻¹) • (ψ • x) - ψ • x) + (ψ • x - x ^ Nat.card (NumberField.RingOfIntegers F ⧸
        Ideal.under (NumberField.RingOfIntegers F) P)) := by
    rw [smul_smul, inv_mul_cancel_right]; ring
  rw [e]
  exact P.add_mem (hi (ψ • x)) (hψ.2 x)

theorem root_of_nil {K : Type} [Field K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (Q : K[X])
    (hQ : IsNilpotent (aeval A Q)) (x : K) (hx : A.charpoly.IsRoot x) : Q.IsRoot x := by
  have hE : Module.End.HasEigenvalue (Matrix.toLin' A) x :=
    (Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).2 (by rw [Matrix.charpoly_toLin']; exact hx)
  obtain ⟨v, hv⟩ := hE.exists_hasEigenvector
  obtain ⟨k, hk⟩ := hQ
  have e : aeval (Matrix.toLin' A) (Q ^ k) = Matrix.toLin' (aeval A (Q ^ k)) :=
    Polynomial.aeval_algHom_apply (Matrix.toLinAlgEquiv' : Matrix (Fin n) (Fin n) K ≃ₐ[K] _).toAlgHom A (Q ^ k)
  have h1 := Module.End.aeval_apply_of_hasEigenvector (p := Q ^ k) hv
  rw [e, map_pow, hk, map_zero, LinearMap.zero_apply, eval_pow] at h1
  have h2 := (smul_eq_zero.1 h1.symm).resolve_right hv.2
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp at h2
  · exact (pow_eq_zero_iff hk0.ne').1 h2
theorem root_HP {k : Fld} [NumberField k] [IsCMField k] {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (N : ℕ)
    (w : AdelicSymplecticBasics.Pl k) (s : Multiset ℂ) (y : Ql p) (h : ((UnitaryTraceFormula.NormalizedHeckePolynomial N w s).map ι.symm.toRingHom).IsRoot y) :
    ∃ a ∈ s, ι y = (SymplecticTransfer.qv w : ℂ) ^ (((N : ℂ) - 1) / 2) * a := by
  rw [UnitaryTraceFormula.NormalizedHeckePolynomial, Polynomial.map_multiset_prod, IsRoot, eval_multiset_prod, Multiset.prod_eq_zero_iff,
    Multiset.map_map, Multiset.map_map, Multiset.mem_map] at h
  obtain ⟨a, ha, e⟩ := h
  refine ⟨a, ha, ?_⟩
  simp only [Function.comp, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, eval_sub, eval_X, eval_C,
    sub_eq_zero] at e
  rw [e]
  simp
end EichlerShimuraIwahori.FrobeniusCosetHeckeRoot
end
end
section

open scoped Matrix
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement LarsenPink

noncomputable section
namespace EichlerShimuraIwahori.HodgeTateLocalCondition
variable {l : ℕ} [Fact l.Prime] {n : ℕ}

theorem isHodgeTateLocal_of_sSt (hL : SemistableCompatibility.T.SemistableLocalLaws) {H : Subgroup (Γ l)} {x : LRep l n} (h : SSt H x) : IsHodgeTateLocal H x :=
  (PadicHodge.local_admissibility_laws l).hodgeTateOfDeRham _ _ _ ((hL l).1.dR _ _ _ h)

theorem side (hL : SemistableCompatibility.T.SemistableLocalLaws) {K : Fld} {P : Ideal Zb} {j : Qb →+* Ql l} (hP : Ind j P)
    {Rr : AutomorphyLiftingStatement.Rep n (Ol l)} {μr : LocalLiftingRing.HodgeTateWeightFamily l} (dr : PadicHodge.deRhamWithHodgeTateWeights n l K P Rr μr) {H' : Subgroup (Γ l)}
    (le : H' ≤ localGaloisComap j K P) {x : LRep l n} {J : Matrix (Fin n) (Fin n) ℤ} (hS : SSt H' x) (hT : SemistableCompatibility.TyL J H' x)
    (hI : IsIntegralRepOn H' x) (r : SemistableCompatibility.OrbitConnected J x (localPullbackRep j Rr)) (w : Γ l → Multiset ℤ) (hw : ∀ δ, HasHT H' x δ (w δ)) :
    (∀ δ : Γ l, w δ = μr ((δ : Ql l →+* Ql l).comp j)) ∧
      ∃ H'' ≤ H', IsOpen (H'' : Set (Γ l)) ∧ SSt H'' (localPullbackRep j Rr) := by
  obtain ⟨H'', le', s'', -, -, e⟩ := (hL l).2.2.1.wt n J x (localPullbackRep j Rr) H' hS hT hI r
  have o : IsOpen (H'' : Set (Γ l)) := s''.1.1
  refine ⟨fun δ => ?_, H'', le', o, s''⟩
  have a1 : HasHT H'' x δ (w δ) := ((LocalPropertyRestriction.rs o le').2.2.1 (isHodgeTateLocal_of_sSt hL hS)).2 δ _ |>.1 (hw δ)
  have d := (dr.2 j hP).1
  have a2 : HasHT H'' (localPullbackRep j Rr) δ (μr ((δ : Ql l →+* Ql l).comp j)) :=
    ((LocalPropertyRestriction.rs o (le'.trans le)).2.2.1 ((PadicHodge.local_admissibility_laws l).hodgeTateOfDeRham _ _ _ d)).2 δ _ |>.1 (dr.ht hP δ)
  exact ((e δ _).1 a1).uniq a2

end EichlerShimuraIwahori.HodgeTateLocalCondition
end
end
section

open scoped Matrix
open PadicHodge

noncomputable section
namespace EichlerShimuraIwahori.CrystallineRestrictionMonotone
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem crystalline_restrict_openSubgroup {H H' : Subgroup (Γ p)} {ρ : LRep p n} (o : IsOpen (H' : Set (Γ p))) (le : H' ≤ H)
    (h : Crys H ρ) : Crys H' ρ :=
  ((PadicHodge.local_admissibility_laws p).res n H H' ρ ρ 1 1 o (fun g hg => by simpa using le hg) (fun g _ => by simp)).1 h

theorem galN_restrict_openSubgroup {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {lam : Sg E → Fin n → ℕ} {A : Type} [CommRing A]
    [Algebra ℤ_[p] A] {o : OE E →ₐ[ℤ_[p]] A} {δ : PadicHodge.Dat lam o} {N : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)}
    {H H' : Subgroup (Γ p)} {ρ : Γ p → GL (Fin n) A} (h : SemistableCompatibility.GalN δ N H ρ) (le : H' ≤ H)
    (op : IsOpen (H' : Set (Γ p))) : SemistableCompatibility.GalN δ N H' ρ where
  mon := h.mon
  op := op
  hom a ha b hb := h.hom a (le ha) b (le hb)
  one g hg := h.one g (le hg)
  cont k := by
    obtain ⟨U, hU, e⟩ := h.cont k
    exact ⟨U, hU, fun g hg hg' => e g hg (le hg')⟩
  inv g hg := h.inv g (le hg)
  fixN g hg := h.fixN g (le hg)
  fixγ g hg := h.fixγ g (le hg)
  fixE g hg := h.fixE g (le hg)

theorem goodC_restrict_openSubgroup {m : ℕ} {H H' : Subgroup (Γ p)} {C : LRep p m} {J : Matrix (Fin m) (Fin m) ℤ} {G : ℕ}
    (h : SemistableCompatibility.IsRealisedByMonodromyDatum H C J G) (le : H' ≤ H) (o : IsOpen (H' : Set (Γ p))) : SemistableCompatibility.IsRealisedByMonodromyDatum H' C J G := by
  obtain ⟨h1, h2, ⟨r, hr⟩, E, fd, lam, δ, N, F, hF, ε, α, ν, cs, blk, lev, β, a1, a2, a3, a4, a5, a6,
    ⟨ρ₀, g1, g2⟩, a7⟩ := h
  exact ⟨(LocalPropertyRestriction.rs o le).1 h1, fun g hg => h2 g (le hg), ⟨r, (LocalPropertyRestriction.rs o le).2.2.2 _ _ hr⟩, E, fd, lam, δ, N, F,
    hF, ε, α, ν, cs, blk, lev, β, a1, a2, a3, fun x hx => a4 x (le hx), a5, a6,
    ⟨ρ₀, galN_restrict_openSubgroup g1 le o, fun g hg => g2 g (le hg)⟩, a7⟩

theorem chr_mono {n₀ : ℕ} {H H' : Subgroup (Γ p)} {χ : Fin n₀ → Γ p → (Qp p)ˣ} {a : Γ p → Fin n₀ → ℤ}
    (h : PhiModuleTheory.P.Chr H χ a) (le : H' ≤ H) (o : IsOpen (H' : Set (Γ p))) : PhiModuleTheory.P.Chr H' χ a := fun l' =>
  ⟨crystalline_restrict_openSubgroup o le (h l').1, fun γ => ((LocalPropertyRestriction.rs o le).2.2.1
    ((PadicHodge.local_admissibility_laws p).hodgeTateOfDeRham _ _ _ ((PadicHodge.local_admissibility_laws p).cris_dR _ _ _ (h l').1))).2 γ _ |>.1 ((h l').2 γ)⟩

theorem isClusteredCrystallineTuple_mono {n₀ m G : ℕ} {H H' : Subgroup (Γ p)} {χ : Fin n₀ → Γ p → (Qp p)ˣ}
    (h : SemistableCompatibility.IsClusteredCrystallineTuple H m G χ) (le : H' ≤ H) (o : IsOpen (H' : Set (Γ p))) : SemistableCompatibility.IsClusteredCrystallineTuple H' m G χ := by
  obtain ⟨a, h1, h2, h3⟩ := h
  exact ⟨a, chr_mono h1 le o, fun g hg => h2 g (le hg), h3⟩

end EichlerShimuraIwahori.CrystallineRestrictionMonotone
end
end
section

namespace EichlerShimuraIwahori
namespace PairOrderRank
variable {n₀ : ℕ}

def ClAt (u : Fin n₀ → ℤ) (m G : ℕ) (S : Finset (Fin n₀)) : Prop :=
  2 * S.card = n₀ ∧ (∀ x y, (x ∈ S ↔ y ∈ S) → |u x - u y| + 4 * n₀ * m < G) ∧ ∀ x ∈ S, ∀ y ∉ S, u x + m * G < u y

def rk (u : Fin n₀ → ℤ) (x : Fin n₀) : ℕ := (Finset.univ.filter fun y => u y < u x).card

def ordTr (u w : Fin n₀ → ℤ) : Fin n₀ → ℤ := w ∘ Tuple.sort w ∘ (Tuple.sort u).symm

theorem strictMono_sort {u : Fin n₀ → ℤ} (hu : Function.Injective u) : StrictMono (u ∘ Tuple.sort u) :=
  (Tuple.monotone_sort u).strictMono_of_injective (hu.comp (Tuple.sort u).injective)

theorem lt_iff_sort {u : Fin n₀ → ℤ} (hu : Function.Injective u) (x y : Fin n₀) :
    u x < u y ↔ (Tuple.sort u).symm x < (Tuple.sort u).symm y := by
  have h := (strictMono_sort hu).lt_iff_lt (a := (Tuple.sort u).symm x) (b := (Tuple.sort u).symm y)
  simp only [Function.comp_apply, Equiv.apply_symm_apply] at h
  exact h

theorem ordTr_lt {u w : Fin n₀ → ℤ} (hu : Function.Injective u) (hw : Function.Injective w) (x y : Fin n₀) :
    u x < u y ↔ ordTr u w x < ordTr u w y := by
  rw [lt_iff_sort hu]
  exact ((strictMono_sort hw).lt_iff_lt).symm

theorem ordTr_inj {u w : Fin n₀ → ℤ} (hw : Function.Injective w) : Function.Injective (ordTr u w) :=
  hw.comp ((Tuple.sort w).injective.comp (Tuple.sort u).symm.injective)

theorem ordTr_range (u w : Fin n₀ → ℤ) : Set.range (ordTr u w) = Set.range w := by
  ext z; constructor
  · rintro ⟨x, rfl⟩; exact ⟨_, rfl⟩
  · rintro ⟨x, rfl⟩; exact ⟨Tuple.sort u ((Tuple.sort w).symm x), by simp [ordTr]⟩

theorem ordTr_perm (u w : Fin n₀ → ℤ) : ∃ π : Equiv.Perm (Fin n₀), ordTr u w = w ∘ π :=
  ⟨(Tuple.sort u).symm.trans (Tuple.sort w), rfl⟩

theorem clAt_perm {u : Fin n₀ → ℤ} {m G : ℕ} {S : Finset (Fin n₀)} (h : ClAt u m G S) (π : Equiv.Perm (Fin n₀)) :
    ClAt (u ∘ π) m G (S.map π.symm.toEmbedding) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by rw [Finset.card_map]; exact h1, fun x y hxy => ?_, fun x hx y hy => ?_⟩
  · simp only [Finset.mem_map_equiv, Equiv.symm_symm] at hxy
    exact h2 _ _ hxy
  · simp only [Finset.mem_map_equiv, Equiv.symm_symm] at hx hy
    exact h3 _ hx _ hy

theorem mem_iff_rk {u : Fin n₀ → ℤ} {m G : ℕ} {S : Finset (Fin n₀)} (h : ClAt u m G S) (x : Fin n₀) : x ∈ S ↔ rk u x < S.card := by
  obtain ⟨-, -, h3⟩ := h
  have hm : (0 : ℤ) ≤ m * G := by positivity
  constructor
  · intro hx
    apply Finset.card_lt_card
    refine ⟨fun y hy => ?_, fun hsub => ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      by_contra hyS
      have := h3 x hx y hyS; omega
    · have := hsub hx
      simp at this
  · intro hr
    by_contra hx
    have hsub : S ⊆ Finset.univ.filter fun y => u y < u x := fun y hy => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have := h3 y hy x hx; omega
    have := Finset.card_le_card hsub
    unfold rk at hr; omega

theorem rk_eq {u v : Fin n₀ → ℤ} (h : ∀ x y, u x < u y ↔ v x < v y) (x : Fin n₀) : rk u x = rk v x := by
  unfold rk; congr 1; ext y; simp [h y x]

theorem cl_eq {u v : Fin n₀ → ℤ} {m G m' G' : ℕ} {S T : Finset (Fin n₀)} (hS : ClAt u m G S) (hT : ClAt v m' G' T)
    (h : ∀ x y, u x < u y ↔ v x < v y) : S = T := by
  have hc : S.card = T.card := by have := hS.1; have := hT.1; omega
  ext x; rw [mem_iff_rk hS, mem_iff_rk hT, rk_eq h, hc]

theorem pair_lt {u : Fin n₀ → ℤ} {m G : ℕ} {S : Finset (Fin n₀)} (h : ClAt u m G S) (x y : Fin n₀) (j j' : ℕ)
    (hj : j < m) (hj' : j' < m) :
    u x + j * G < u y + j' * G ↔ ((x ∈ S ↔ y ∈ S) ∧ (j < j' ∨ (j = j' ∧ u x < u y))) ∨ (x ∈ S ∧ y ∉ S) := by
  obtain ⟨-, h2, h3⟩ := h
  have hG0 : (0 : ℤ) ≤ 4 * n₀ * m := by positivity
  have hGp : (0 : ℤ) ≤ G := by positivity
  by_cases hxy : x ∈ S ↔ y ∈ S
  · have hd := h2 x y hxy
    have hab := abs_lt.1 (lt_of_le_of_lt (le_add_of_nonneg_right hG0) hd)
    constructor
    · intro hlt
      refine Or.inl ⟨hxy, ?_⟩
      rcases lt_trichotomy j j' with hl | rfl | hl
      · exact Or.inl hl
      · exact Or.inr ⟨rfl, by linarith⟩
      · exfalso
        have h5 : (j' : ℤ) + 1 ≤ j := by exact_mod_cast hl
        have h4 : ((j' : ℤ) + 1) * G ≤ j * G := mul_le_mul_of_nonneg_right h5 hGp
        linarith [hab.1]
    · rintro (⟨-, hl | ⟨rfl, hlt⟩⟩ | ⟨hx, hy⟩)
      · have h5 : (j : ℤ) + 1 ≤ j' := by exact_mod_cast hl
        have h4 : ((j : ℤ) + 1) * G ≤ j' * G := mul_le_mul_of_nonneg_right h5 hGp
        linarith [hab.2]
      · linarith
      · exact absurd (hxy.1 hx) hy
  · have hm1 : (j : ℤ) * G ≤ ((m : ℤ) - 1) * G := mul_le_mul_of_nonneg_right (by omega) hGp
    have hm2 : (j' : ℤ) * G ≤ ((m : ℤ) - 1) * G := mul_le_mul_of_nonneg_right (by omega) hGp
    have hj0 : (0 : ℤ) ≤ j * G := by positivity
    have hj0' : (0 : ℤ) ≤ j' * G := by positivity
    by_cases hx : x ∈ S
    · have hy : y ∉ S := fun hy => hxy ⟨fun _ => hy, fun _ => hx⟩
      have := h3 x hx y hy
      refine ⟨fun _ => Or.inr ⟨hx, hy⟩, fun _ => ?_⟩
      linarith
    · have hy : y ∈ S := by by_contra hy; exact hxy ⟨fun a => absurd a hx, fun a => absurd a hy⟩
      have := h3 y hy x hx
      refine ⟨fun hlt => ?_, fun hr => ?_⟩
      · linarith
      · rcases hr with ⟨hh, -⟩ | ⟨hh, -⟩
        · exact absurd hh hxy
        · exact absurd hh hx

theorem pair_lt_iff {u v : Fin n₀ → ℤ} {m G : ℕ} {S : Finset (Fin n₀)} (hu : ClAt u m G S) (hv : ClAt v m G S)
    (h : ∀ x y, u x < u y ↔ v x < v y) (x y : Fin n₀) (j j' : ℕ) (hj : j < m) (hj' : j' < m) :
    u x + j * G < u y + j' * G ↔ v x + j * G < v y + j' * G := by
  rw [pair_lt hu x y j j' hj hj', pair_lt hv x y j j' hj hj', h]

end PairOrderRank
end EichlerShimuraIwahori
end
