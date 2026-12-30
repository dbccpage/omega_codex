import Gln.Reciprocity.RegularWeight.Statements.LocalGlobalCompatibility.HeckeRingsGaloisPoints
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriFaces.CellFiltration
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DefiniteUnitary.IwahoriEigenvectors
import Gln.Reciprocity.RegularWeight.AutomorphicForms.AutomorphyLifting.CMFieldStatements
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.Satake.IwahoriSatake
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.LocalField
section
open scoped NumberField Matrix Classical
open NumberField MvPolynomial
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅)
open UnitaryCusps.Face (iwahoriPairLevel TIw IsIwahoriOperatorAction HIw uVar sPlus satI)
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
section defs
variable {F : Fld} [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime]
abbrev IwahoriUnitaryHeckeRing (n : ℕ) (S : Finset (Pl F)) (v : Pl F) : Type := MvPolynomial (UnitaryTraceFormula.Ix (2 * n) (sPlus S v) ⊕ Fin (n + 1)) (Ol p)
def twistedIwahoriSiegelSatake (n : ℕ) (S : Finset (Pl F)) (v : Pl F) (j : ℤ) : IwahoriUnitaryHeckeRing p n S v →ₐ[Ol p] TIw p n S v :=
  aeval (Sum.elim (fun x => rename Sum.inl (siegelSatake p n (sPlus S v) j (X x))) fun k =>
    C ((((qu p v : (Ol p)ˣ) ^ ((k : ℤ) * n + j * k)) : (Ol p)ˣ) : Ol p) * uVar p n S v k)
variable (ι : Ql p ≃+* ℂ)
structure IwahoriRefinedGaloisPoint (E₀ : Fld) (n : ℕ) (S : Finset (Pl F)) (v : Pl F) extends GPt p ι E₀ (2 * n) (sPlus S v) where
  u : Fin (n + 1) → Ol p
  α : Fin (2 * n) → ℂ
  ne : ∀ i, α i ≠ 0
  refinementEigenvalue : ∀ k : Fin (n + 1), ι (u k) = NonPolarizableAndCovers.refinementEigenvalue v α (NonPolarizableAndCovers.fundamentalCoweight (2 * n) k)
  frob : ∀ (o : UnitarySimilitudeShimura.Over F v) φ, IsFrob F o.P φ → (AutomorphyLiftingStatement.gen r φ⁻¹).val.charpoly.map ι.toRingHom = UnitaryTraceFormula.NormalizedHeckePolynomial (2 * n) v (Finset.univ.val.map α)
  uni : ∀ (o : UnitarySimilitudeShimura.Over F v), ∀ s ∈ Ine o.P ⊓ Gal F, IsNilpotent ((AutomorphyLiftingStatement.gen r s).val - 1)
def iwahoriFamilyVanishingIdeal {E₀ : Fld} {n : ℕ} {S : Finset (Pl F)} {v : Pl F} {J : Type} (x : J → IwahoriRefinedGaloisPoint p ι E₀ n S v) : Ideal (IwahoriUnitaryHeckeRing p n S v) :=
  ⨅ j, RingHom.ker (MvPolynomial.eval (Sum.elim (x j).b (x j).u))
def gII {n : ℕ} {S : Finset (Pl F)} {v : Pl F} (ℓ : ℕ) (I : Ideal (IwahoriUnitaryHeckeRing p n S v)) : Ideal (IwahoriUnitaryHeckeRing p n S v) :=
  Ideal.span {(p : IwahoriUnitaryHeckeRing p n S v) * rename Sum.inl (gen p (2 * n) (sPlus S v) ℓ)} * I
end defs
def IwahoriTorsionGaloisFamily (n : ℕ) : Prop := ∀ d B : ℕ, ∃ N : ℕ, ∀ (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime]
  (ι : Ql p ≃+* ℂ) (E₀ : Fld) (S : Finset (Pl F)) (v : Pl F), Fintype.card (AutomorphicRepresentationsGL.CP F) = d → UnitarySimilitudeShimura.Base F E₀ → UnitaryTraceFormula.IsLargeCMField F (2 * n) →
  (∀ w ∈ S, cP w ≠ w ∧ cP w ∈ S) → UnitaryTraceFormula.ovP F p ⊆ S → v ∉ S → cP v ≠ v → v ∉ UnitaryTraceFormula.ovP F p → UnitarySimilitudeShimura.SplitE E₀ v →
  ∀ m₀ : Pl F → ℕ, (∀ w, m₀ (cP w) = m₀ w) → ∃ bad : Finset ℕ, ∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ bad →
  MiddleDegreeVanishing.SplitsCompletelyIn F ℓ → ∀ (k : ℕ) (m : Pl F → ℕ), (∀ w ∉ UnitaryTraceFormula.ovP F p, m w = m₀ w) → (∀ w ∈ UnitaryTraceFormula.ovP F p, k * Module.finrank ℚ F ≤ m w) →
  ∀ (σ : Finset ℕ) (a : (iwahoriPairLevel p n S v).Act (TIw p n S v)), IsIwahoriOperatorAction p a → ∃ (J : Type) (_ : Fintype J)
    (x : J → IwahoriRefinedGaloisPoint p ι E₀ n S v), ∀ q ≤ B, Kills (((gII p ℓ (iwahoriFamilyVanishingIdeal p ι x)) ^ N).map (twistedIwahoriSiegelSatake p n S v 0))
      (HIw p a (cong n S m ⊓ AutomorphicCohomology.standardParabolic F n σ) k q)
def IwahoriCuspGaloisRepresentation : Prop := UnitaryTraceFormula.AllL fun F _ _ p _ ι => ∀ (E₀ : Fld) (N : ℕ) (P : AutomorphicRepresentationsGL.Cusp F (Fin N)) (wt : (F →+* ℂ) → Fin N → ℤ)
  (S : Finset (Pl F)) (v : Pl F) (α : Fin N → ℂ), 0 < N → UnitarySimilitudeShimura.Base F E₀ → UnitaryTraceFormula.IsLargeCMField F (2 * N) → (∀ w ∈ S, cP w ≠ w ∧ cP w ∈ S) →
  UnitaryTraceFormula.ovP F p ⊆ S → v ∉ S → cP v ≠ v → v ∉ UnitaryTraceFormula.ovP F p → UnitarySimilitudeShimura.SplitE E₀ v → P.Wt wt →
  (∀ w ∉ sPlus S v, (P.loc w).Sph) → NonPolarizableAndCovers.HasIwahoriEigenvector (P.loc v) α → AutomorphicRepresentationsGL.Fixes (P.loc (cP v)) (AutomorphicRepresentationsGL.Iw (cP v) N) →
  ∃ r : Rep N (Ol p), UnitaryTraceFormula.AtS ι E₀ (sPlus S v : Set (Pl F)) (fun w => AutomorphicTensorProduct.sat (P.loc w)) r ∧
    (∀ (o : UnitarySimilitudeShimura.Over F v) φ, IsFrob F o.P φ → (AutomorphyLiftingStatement.gen r φ⁻¹).val.charpoly.map ι.toRingHom = UnitaryTraceFormula.NormalizedHeckePolynomial N v (Finset.univ.val.map α)) ∧
    ∀ (o : UnitarySimilitudeShimura.Over F v), ∀ s ∈ Ine o.P ⊓ Gal F, IsNilpotent ((AutomorphyLiftingStatement.gen r s).val - 1)
def twI (p : ℕ) [Fact p.Prime] {F : Fld} [NumberField F] [IsCMField F] (n : ℕ) (S : Finset (Pl F)) (v : Pl F) (j : ℤ) :
    TIw p n S v →ₐ[Ol p] TIw p n S v :=
  aeval (Sum.elim (fun x => rename Sum.inl (tw p n (sPlus S v) j (X x))) fun k =>
    C ((((qu p v : (Ol p)ˣ) ^ (j * (k : ℕ))) : (Ol p)ˣ) : Ol p) * X (Sum.inr k))
def IwahoriTwistAnnihilation : Prop := ∀ (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Finset (Pl F)) (v : Pl F)
  (m : Pl F → ℕ) (Γ : Subgroup (ArithmeticGroupCohomology.GLq F n)) (a : (iwahoriPairLevel p n S v).Act (TIw p n S v)) (k q : ℕ) (j : ℤ) (I : Ideal (TIw p n S v)),
  UnitaryTraceFormula.ovP F p ⊆ S → v ∉ S → (∀ w ∈ UnitaryTraceFormula.ovP F p, k * Module.finrank ℚ F ≤ m w) → Γ ≤ cong n S m → IsIwahoriOperatorAction p a →
  Kills I (HIw p a Γ k q) → Kills (I.map (twI p n S v j)) (HIw p a Γ k q)
def FlagStdI : Prop := ∀ (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Finset (Pl F)) (v : Pl F)
  (m' : Pl F → ℕ) (Γ : Subgroup (ArithmeticGroupCohomology.GLq F n)) (a : (iwahoriPairLevel p n S v).Act (TIw p n S v)) (k q : ℕ)
  (Fl : Finset (Submodule F (Fin n → F))), IsIwahoriOperatorAction p a → cong n S m' ≤ Γ → Γ ≤ cong n S (fun _ => 0) → Fl.Nonempty →
  (∀ W ∈ Fl, W ≠ ⊤ ∧ W ≠ ⊥) → (∀ W ∈ Fl, ∀ W' ∈ Fl, W ≤ W' ∨ W' ≤ W) →
  ∃ σ : Finset ℕ, σ.Nonempty ∧ (∀ j ∈ σ, 0 < j ∧ j < n) ∧ ∀ I : Ideal (TIw p n S v),
    (∀ j ≤ q, Kills I (HIw p a (cong n S m' ⊓ AutomorphicCohomology.standardParabolic F n σ) k j)) →
    Kills (I ^ (q + 1)) (groupCohomology (Rep.res (IntegralDuality.subspaceFamilyStabilizer ((IntegralDuality.stdRep F (Fin n)).comp Γ.subtype) ↑Fl).subtype
      (AutomorphicCohomology.coefficientModule a (1 : Representation (Ol p) Γ (Ok p k)) ((ArithmeticGroupCohomology.rationalToAdelicGL₅ F n).comp Γ.subtype))) q)
def FamProdI : Prop := ∀ (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (E₀ : Fld) (a b : ℕ)
  (S : Finset (Pl F)) (v : Pl F), 0 < a → 0 < b → (∀ w ∈ S, cP w ≠ w ∧ cP w ∈ S) → UnitaryTraceFormula.ovP F p ⊆ S → v ∉ S → cP v ≠ v →
  ∃ j₁ j₂ : ℤ, ∀ (ℓ : ℕ) (J₁ J₂ : Type) [Fintype J₁] [Fintype J₂] (x₁ : J₁ → IwahoriRefinedGaloisPoint p ι E₀ a S v) (x₂ : J₂ → IwahoriRefinedGaloisPoint p ι E₀ b S v),
  ℓ.Prime → MiddleDegreeVanishing.SplitsCompletelyIn F ℓ → ∃ (J : Type) (_ : Fintype J) (x : J → IwahoriRefinedGaloisPoint p ι E₀ (a + b) S v),
    ∀ c : Finset (Fin (a + b)), c.card = a →
      ((gII p ℓ (iwahoriFamilyVanishingIdeal p ι x)).map (twistedIwahoriSiegelSatake p (a + b) S v 0)).map (satI p a b S v c) ≤
        ((gII p ℓ (iwahoriFamilyVanishingIdeal p ι x₁)).map (twistedIwahoriSiegelSatake p a S v j₁)).map (rename Sum.inl) ⊔
          ((gII p ℓ (iwahoriFamilyVanishingIdeal p ι x₂)).map (twistedIwahoriSiegelSatake p b S v j₂)).map (rename Sum.inr)
def InteriorIwahoriGaloisFamily (n : ℕ) : Prop := ∀ d B : ℕ, ∃ N : ℕ, ∀ (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime]
  (ι : Ql p ≃+* ℂ) (E₀ : Fld) (S : Finset (Pl F)) (v : Pl F), Fintype.card (AutomorphicRepresentationsGL.CP F) = d → UnitarySimilitudeShimura.Base F E₀ → UnitaryTraceFormula.IsLargeCMField F (2 * n) →
  (∀ w ∈ S, cP w ≠ w ∧ cP w ∈ S) → UnitaryTraceFormula.ovP F p ⊆ S → v ∉ S → cP v ≠ v → v ∉ UnitaryTraceFormula.ovP F p → UnitarySimilitudeShimura.SplitE E₀ v →
  ∀ m₀ : Pl F → ℕ, (∀ w, m₀ (cP w) = m₀ w) → ∃ bad : Finset ℕ, ∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ bad →
  MiddleDegreeVanishing.SplitsCompletelyIn F ℓ → ∀ (k : ℕ) (m : Pl F → ℕ), (∀ w ∉ UnitaryTraceFormula.ovP F p, m w = m₀ w) → (∀ w ∈ UnitaryTraceFormula.ovP F p, k * Module.finrank ℚ F ≤ m w) →
  ∃ (Γ : Subgroup (ArithmeticGroupCohomology.GLq F n)) (m' : Pl F → ℕ), Γ ≤ cong n S m ∧ (Γ.subgroupOf (cong n S m)).Normal ∧ cong n S m' ≤ Γ ∧
    (∀ w, m w ≤ m' w) ∧ (∀ w ∉ UnitaryTraceFormula.ovP F p, m' w = m₀ w) ∧
    ∀ (a : (iwahoriPairLevel p n S v).Act (TIw p n S v)), IsIwahoriOperatorAction p a → ∃ (J : Type) (_ : Fintype J) (x : J → IwahoriRefinedGaloisPoint p ι E₀ n S v),
      ∀ q ≤ B, ∀ t ∈ ((gII p ℓ (iwahoriFamilyVanishingIdeal p ι x)) ^ N).map (twistedIwahoriSiegelSatake p n S v 0),
        ∀ y ∈ IntegralDuality.InteriorCohomology (IntegralDuality.InvariantSubspaceFamily.prop ((IntegralDuality.stdRep F (Fin n)).comp Γ.subtype)).spanDownwardFamily
          (AutomorphicCohomology.coefficientModule a (1 : Representation (Ol p) Γ (Ok p k)) ((ArithmeticGroupCohomology.rationalToAdelicGL₅ F n).comp Γ.subtype)) q, t • y = 0
def IwahoriRefinementLimits : Prop := UnitaryTraceFormula.AllL fun F _ _ p _ ι => ∀ (E₀ : Fld) (n : ℕ) (S : Finset (Pl F)) (v : Pl F)
  (lam : Pl F → Multiset ℂ) (b : UnitaryTraceFormula.Ix (2 * n) (sPlus S v) → Ol p) (u : Fin (n + 1) → Ol p) (α : Fin (2 * n) → ℂ),
  UnitarySimilitudeShimura.Base F E₀ → UnitaryTraceFormula.ovP F p ⊆ S → v ∉ S → cP v ≠ v → v ∉ UnitaryTraceFormula.ovP F p → UnitarySimilitudeShimura.SplitE E₀ v → UnitaryTraceFormula.IsEv ι lam b → (∀ i, α i ≠ 0) →
  (∀ k : Fin (n + 1), ι (u k) = NonPolarizableAndCovers.refinementEigenvalue v α (NonPolarizableAndCovers.fundamentalCoweight (2 * n) k)) →
  (∃ E' : IntermediateField ℚ_[p] (Ql p), FiniteDimensional ℚ_[p] E' ∧ (∀ x, (b x : Ql p) ∈ E') ∧ ∀ k, (u k : Ql p) ∈ E') →
  (∀ m : ℕ, ∃ (J : Type) (_ : Fintype J) (x : J → IwahoriRefinedGaloisPoint p ι E₀ n S v),
    ∀ Q, (∀ j, MvPolynomial.eval (Sum.elim (x j).b (x j).u) Q = 0) → (p : Ol p) ^ m ∣ MvPolynomial.eval (Sum.elim b u) Q) →
  ∃ r : Rep (2 * n) (Ol p), UnitaryTraceFormula.AtS ι E₀ (sPlus S v : Set (Pl F)) lam r ∧
    (∀ (o : UnitarySimilitudeShimura.Over F v) φ, IsFrob F o.P φ → ∃ β : Fin (2 * n) → ℂ, (∀ i, β i ≠ 0) ∧
      (AutomorphyLiftingStatement.gen r φ⁻¹).val.charpoly.map ι.toRingHom = UnitaryTraceFormula.NormalizedHeckePolynomial (2 * n) v (Finset.univ.val.map β) ∧
      ∀ k : Fin (n + 1), ι (u k) = NonPolarizableAndCovers.refinementEigenvalue v β (NonPolarizableAndCovers.fundamentalCoweight (2 * n) k)) ∧
    ∀ (o : UnitarySimilitudeShimura.Over F v), ∀ s ∈ Ine o.P ⊓ Gal F, IsNilpotent ((AutomorphyLiftingStatement.gen r s).val - 1)
def DivGalI : Prop := Div → MultisetEqOfPowerSumsEq → UnitaryTraceFormula.AllL fun F _ _ p _ ι => ∀ (E₀ : Fld) (N : ℕ) (S : Finset (Pl F)) (v : Pl F)
  (α β : Pl F → Multiset ℂ) (e₀ e₁ : ℤ) (γ : Fin N → ℂ), UnitarySimilitudeShimura.Base F E₀ → 0 < N → UnitaryTraceFormula.ovP F p ⊆ S → v ∉ S → cP v ≠ v →
  v ∉ UnitaryTraceFormula.ovP F p → UnitarySimilitudeShimura.SplitE E₀ v → (∀ i, γ i ≠ 0) →
  (∀ w ∉ sPlus S v, (α w).card = N ∧ (β w).card = N ∧ 0 ∉ α w ∧ 0 ∉ β w) →
  (∀ i ≤ 2 * N + 1, ∃ R : Rep (2 * N) (Ol p), UnitaryTraceFormula.AtS ι E₀ (sPlus S v : Set (Pl F))
    (fun w => (α w).map (· * (SymplecticTransfer.qv w : ℂ) ^ (((e₀ + i : ℤ) : ℂ) - (N : ℂ) / 2)) +
      (β w).map (· * (SymplecticTransfer.qv w : ℂ) ^ (((e₁ - i : ℤ) : ℂ) - (N : ℂ) / 2))) R ∧
    (∀ (o : UnitarySimilitudeShimura.Over F v) φ, IsFrob F o.P φ → ∃ δ : Multiset ℂ,
      (AutomorphyLiftingStatement.gen R φ⁻¹).val.charpoly.map ι.toRingHom = (UnitaryTraceFormula.NormalizedHeckePolynomial (2 * N) v ((Finset.univ.val.map γ).map
        (· * (SymplecticTransfer.qv v : ℂ) ^ (((e₀ + i : ℤ) : ℂ) - (N : ℂ) / 2))) * (δ.map fun z => Polynomial.X - Polynomial.C z).prod)) ∧
    ∀ (o : UnitarySimilitudeShimura.Over F v), ∀ s ∈ Ine o.P ⊓ Gal F, IsNilpotent ((AutomorphyLiftingStatement.gen R s).val - 1)) →
  ∃ r : Rep N (Ol p), UnitaryTraceFormula.AtS ι E₀ (sPlus S v : Set (Pl F)) α r ∧
    (∀ (o : UnitarySimilitudeShimura.Over F v) φ, IsFrob F o.P φ → (AutomorphyLiftingStatement.gen r φ⁻¹).val.charpoly.map ι.toRingHom = UnitaryTraceFormula.NormalizedHeckePolynomial N v (Finset.univ.val.map γ)) ∧
    ∀ (o : UnitarySimilitudeShimura.Over F v), ∀ s ∈ Ine o.P ⊓ Gal F, IsNilpotent ((AutomorphyLiftingStatement.gen r s).val - 1)
def IwahoriGaloisFamilyInduction : Prop := (∀ n, 0 < n → InteriorIwahoriGaloisFamily n) → FlagStdI → UnitaryCusps.Face.ParKillI → IntegralDuality.BdK → HochschildSerreIdealPower → FamProdI → IwahoriTwistAnnihilation →
  UnitaryCusps.Face.IwahoriOperatorsAct → ∀ n, 0 < n → IwahoriTorsionGaloisFamily n
def IwahoriCuspGaloisOfInputs : Prop := (∀ n, 0 < n → IwahoriTorsionGaloisFamily n) → IwahoriTwistAnnihilation → AutomorphicCohomology.EigPiJ → PureSat → UnitaryCusps.Face.IwahoriOperatorsAct → IwahoriRefinementLimits → DivGalI → Div → MultisetEqOfPowerSumsEq → IwahoriCuspGaloisRepresentation
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
variable {F : Fld} [NumberField F] [IsCMField F]
def integersInclusion {p : ℕ} [Fact p.Prime] (E : Cf p) : OE E →+* Ol p where
  toFun o := ⟨o.1, o.2.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
def ComparisonPlaces₃ (l c : ℕ) (E₀ : Fld) (S : Finset (Pl F)) : Set (Pl F) :=
  {w | w ∉ S ∧ cP w ≠ w ∧ UnitarySimilitudeShimura.SplitE E₀ w ∧ ¬ l ^ (c + 1) ∣ Ideal.absNorm w.asIdeal ^ 2 - 1}
def OnW {p : ℕ} [Fact p.Prime] {n : ℕ} {S : Finset (Pl F)} (W : Set (Pl F)) (t : HeckeRingGLAwayS p n S) : Prop :=
  ∀ x ∈ t.vars, x.1.1 ∈ W
def UnrOff (S : Finset (Pl F)) {m p : ℕ} [Fact p.Prime] (R : Rep m (Ol p)) : Prop :=
  ∀ (w : Pl F) (P : Ideal Zb), w ∉ S → TameTaylorWilesSystems.Ov w P → Unram F P R
def KillsContractedIdeal {p : ℕ} [Fact p.Prime] {m : ℕ} {S : Finset (Pl F)} {E E' : Cf p} {K : ℕ} {ι : Type}
    (x : MvPolynomial ι (OE E) →+* FramedDeformation.Trc E' K) (I : Ideal (MvPolynomial ι (Ol p))) : Prop :=
  ∀ t : MvPolynomial ι (OE E), t.map (integersInclusion E) ∈ I → x t = 0
def IsLargePrimeExponent (F : Fld) [NumberField F] (p c B : ℕ) : Prop :=
  ∃ w : Pl F, (p : 𝓞 F) ∉ w.asIdeal ∧ ∀ e : ℕ, 0 < e → e ≤ B → ¬ p ^ (c + 1) ∣ Ideal.absNorm w.asIdeal ^ (2 * e) - 1
def bdI {p : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {E₀ : Fld} {a b : ℕ} {S : Finset (Pl F)} {J₁ J₂ : ℤ → Type} (j₀ : ℤ) (k : ℕ)
    (X₁ : ∀ j, J₁ j → GPt p ι E₀ (2 * a) S) (X₂ : ∀ j, J₂ j → GPt p ι E₀ (2 * b) S) : Ideal (HeckeRingGLAwayS p (a + b) S) :=
  ((⨆ j ∈ Finset.Icc j₀ (j₀ + 2 * ((a + b : ℕ) : ℤ) + 1), (galoisPointVanishingIdeal p ι (X₁ j)).map (siegelSatake p a S j)).map (rename Sum.inl) ⊔
    (⨆ j ∈ Finset.Icc j₀ (j₀ + 2 * ((a + b : ℕ) : ℤ) + 1), (galoisPointVanishingIdeal p ι (X₂ j)).map (siegelSatake p b S j)).map (rename Sum.inr) ⊔
    Ideal.span {(p : LeviHeckeRing p a b S) ^ k}).comap (parabolicSatake p a b S)
def LocalGlobalPoint : Prop := ∀ (m : ℕ) (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (E₀ : Fld)
  (S₀ : Finset (Pl F)) (qx : ℕ) (E : Cf p) (R' R₂ : Rep m (Ol p)) (c : ℕ) (j₀ : ℤ), 0 < m → UnitarySimilitudeShimura.Base F E₀ → IsLargePrimeExponent F p c 2 →
  FiniteDimensional ℚ_[p] E → (∀ g ∈ Gal F, ∀ i i', ((AutomorphyLiftingStatement.gen R' g).val i i' : Ql p) ∈ OE E) → IsRep (Gal F) R' →
  UnrOff S₀ R' → Submodule.span (Ql p) ((fun g => (AutomorphyLiftingStatement.gen R' g).val) '' FramedDeformation.CyclotomicTowerGroup p F) = ⊤ →
  (∀ g ∈ Gal F, ∀ i i', ((AutomorphyLiftingStatement.gen R₂ g).val i i' : Ql p) ∈ OE E) → IsRep (Gal F) R₂ → UnrOff S₀ R₂ →
  Submodule.span (Ql p) ((fun g => (AutomorphyLiftingStatement.gen R₂ g).val) '' FramedDeformation.CyclotomicTowerGroup p F) = ⊤ →
  ∃ (ε' : ℝ → ℝ) (Kf : ℝ → ℕ → ℕ), (∀ ε > 0, 0 < ε' ε) ∧ ∀ (S : Finset (Pl F)), S₀ ⊆ S → (S \ S₀).card ≤ 2 * qx →
  (∀ w ∈ S, cP w ≠ w ∧ cP w ∈ S) → UnitaryTraceFormula.ovP F p ⊆ S → ∀ (ε : ℝ) (K' K : ℕ), 0 < ε → Kf ε K' ≤ K → K' ≤ K →
  ∀ (E' : Cf p) (hE : E ≤ E') (x : MvPolynomial (IxG m S) (OE E) →+* FramedDeformation.Trc E' K) (J : ℤ → Type) (_ : ∀ j, Fintype (J j))
    (Xf : ∀ j, J j → GPt p ι E₀ (2 * m) S), FiniteDimensional ℚ_[p] E' → (∀ o, x (MvPolynomial.C o) = NormFunctor.mkT E' K (NormFunctor.incO hE o)) →
    (∀ j i, UnrOff S (Xf j i).r) →
    (∀ j, j₀ ≤ j → j ≤ j₀ + 2 * m + 1 → KillsContractedIdeal (m := m) (S := S) x ((galoisPointVanishingIdeal p ι (Xf j)).map (siegelSatake p m S j))) →
    (∀ (w : Pl F) (hw : w ∈ ComparisonPlaces₃ p c E₀ S) (P : Ideal Zb) (φ : G), TameTaylorWilesSystems.Ov w P → IsFrob F P φ →
      ∃ o : OE E', Ideal.Quotient.mk _ o = x (MvPolynomial.X (⟨w, hw.1, hw.2.1⟩, ⟨1 % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩, true)) ∧
        ‖(o : Ql p) - ((AutomorphyLiftingStatement.gen R' φ⁻¹).val.trace : Ql p)‖ ≤ ε' ε) →
    (∀ (w : Pl F) (hw : w ∈ ComparisonPlaces₃ p c E₀ S) (hw' : cP w ∉ S ∧ cP (cP w) ≠ cP w) (P : Ideal Zb) (φ : G), TameTaylorWilesSystems.Ov w P → IsFrob F P φ →
      ∃ o : OE E', Ideal.Quotient.mk _ o = x (MvPolynomial.X (⟨cP w, hw'.1, hw'.2⟩, ⟨1 % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩, false)) ∧
        ‖(o : Ql p) - ((AutomorphyLiftingStatement.gen R₂ φ⁻¹).val.trace : Ql p)‖ ≤ ε' ε) →
    ∃ (ρ ρ₂ : G → Matrix (Fin m) (Fin m) (FramedDeformation.Trc E' K')) (κ : G → (FramedDeformation.Trc E' K')ˣ), IsHom (Gal F) ρ ∧ ρ 1 = 1 ∧ LocalLiftingRing.Sm (Gal F) ρ ∧
      IsHom (Gal F) ρ₂ ∧ ρ₂ 1 = 1 ∧ LocalLiftingRing.Sm (Gal F) ρ₂ ∧ IsHom (Gal F) κ ∧ LocalLiftingRing.Sm (Gal F) κ ∧
      (∀ (w : Pl F) (P : Ideal Zb) (φ : G), w ∉ S → TameTaylorWilesSystems.Ov w P → IsFrob F P φ →
        ((κ φ⁻¹ : (FramedDeformation.Trc E' K')ˣ) : FramedDeformation.Trc E' K') = (Ideal.absNorm w.asIdeal : FramedDeformation.Trc E' K')) ∧
      (∀ (w : Pl F) (P : Ideal Zb) (φ : G) (hw : w ∉ S ∧ cP w ≠ w) (hw' : cP w ∉ S ∧ cP (cP w) ≠ cP w) (j : ℤ),
        UnitarySimilitudeShimura.SplitE E₀ w → TameTaylorWilesSystems.Ov w P → IsFrob F P φ → ∃ o₁ o₂ : OE E',
          Ideal.Quotient.mk _ o₁ = x (MvPolynomial.X (⟨w, hw.1, hw.2⟩, ⟨1 % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩, true)) ∧
          Ideal.Quotient.mk _ o₂ = x (MvPolynomial.X (⟨cP w, hw'.1, hw'.2⟩, ⟨1 % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩, false)) ∧
          NormFunctor.mkT E' K' o₁ * (Ideal.absNorm w.asIdeal : FramedDeformation.Trc E' K') ^ m * ((κ φ⁻¹ ^ j : (FramedDeformation.Trc E' K')ˣ) : FramedDeformation.Trc E' K') +
            NormFunctor.mkT E' K' o₂ * ((κ φ⁻¹ ^ (-j) : (FramedDeformation.Trc E' K')ˣ) : FramedDeformation.Trc E' K') =
          (ρ φ⁻¹).trace * (Ideal.absNorm w.asIdeal : FramedDeformation.Trc E' K') ^ m * ((κ φ⁻¹ ^ j : (FramedDeformation.Trc E' K')ˣ) : FramedDeformation.Trc E' K') +
            (ρ₂ φ⁻¹).trace * ((κ φ⁻¹ ^ (-j) : (FramedDeformation.Trc E' K')ˣ) : FramedDeformation.Trc E' K')) ∧
      (∀ (w : Pl F) (P : Ideal Zb), w ∉ S → TameTaylorWilesSystems.Ov w P → ∀ g ∈ Ine P ⊓ Gal F, ρ g = 1 ∧ ρ₂ g = 1) ∧
      (∀ g ∈ Gal F, ∀ i i', ∃ o : OE E', Ideal.Quotient.mk _ o = ρ g i i' ∧ ‖(o : Ql p) - ((AutomorphyLiftingStatement.gen R' g).val i i' : Ql p)‖ ≤ ε) ∧
      (∀ g ∈ Gal F, ∀ i i', ∃ o : OE E', Ideal.Quotient.mk _ o = ρ₂ g i i' ∧ ‖(o : Ql p) - ((AutomorphyLiftingStatement.gen R₂ g).val i i' : Ql p)‖ ≤ ε) ∧
      ∀ (w : Pl F) (hw : w ∈ ComparisonPlaces₃ p c E₀ S) (P : Ideal Zb) (φ : G) (i : Fin (m + 1)), 0 < (i : ℕ) → TameTaylorWilesSystems.Ov w P → IsFrob F P φ →
        ∃ o : OE E', Ideal.Quotient.mk _ o = x (MvPolynomial.X (⟨w, hw.1, hw.2.1⟩, i, true)) ∧
          ((Ideal.absNorm w.asIdeal : FramedDeformation.Trc E' K') ^ ((i : ℕ) * ((i : ℕ) - 1) / 2)) * Ideal.Quotient.mk _ o =
            (-1) ^ (i : ℕ) * (ρ φ⁻¹).charpoly.coeff (m - i)
def TaylorZ : Prop := ∀ (K Γ : Type) [Field K] [IsAlgClosed K] [CharZero K] [Group Γ] (N : ℕ) (T : Γ → K),
  (∀ Q : MvPolynomial Γ ℤ, (∀ (L : Type) [Field L] [CharZero L] (ρ : Γ →* Matrix (Fin N) (Fin N) L),
    MvPolynomial.eval (fun g => (ρ g).trace) (Q.map (Int.castRingHom L)) = 0) →
    MvPolynomial.eval T (Q.map (Int.castRingHom K)) = 0) →
  ∃ ρ : Γ →* Matrix (Fin N) (Fin N) K, (∀ g, (ρ g).trace = T g) ∧ AutomorphicRepresentationsGL.GaloisRepresentationBasics.IsSemisimpleMatrixRep ρ
def DivW : Prop := ∀ (K Γ : Type) [Field K] [IsAlgClosed K] [CharZero K] [Group Γ] (N : ℕ) (s ψ : Γ →* Kˣ)
  (R : ℕ → Γ →* Matrix (Fin N) (Fin N) K), (∀ e : ℕ, 0 < e → s ^ e ≠ 1) →
  (∀ e : ℕ, 0 < e → e ≤ (6 * N) ^ 2 → ψ ^ e ≠ 1) → (∀ i ≤ N + 1, AutomorphicRepresentationsGL.GaloisRepresentationBasics.IsSemisimpleMatrixRep (R i)) →
  (∀ i ≤ N + 1, ∀ g, ψ g ≠ 1 → (1 - (s g : K)) * ((R 0 g).trace - (R i g).trace) =
    (1 - (s g : K) ^ i) * ((R 0 g).trace - (R 1 g).trace)) →
  ∃ (a b : ℕ) (A : Γ →* Matrix (Fin a) (Fin a) K) (B : Γ →* Matrix (Fin b) (Fin b) K), a + b = N ∧ AutomorphicRepresentationsGL.GaloisRepresentationBasics.IsSemisimpleMatrixRep A ∧ AutomorphicRepresentationsGL.GaloisRepresentationBasics.IsSemisimpleMatrixRep B ∧
    ∀ i ≤ N + 1, ∀ g, (R i g).trace = (A g).trace + (s g : K) ^ i * (B g).trace
def ultrafilterNullSequences (p : ℕ) [Fact p.Prime] (U : Ultrafilter ℕ) : Set (ℕ → Ol p) :=
  {f | ∀ k : ℕ, ∀ᶠ n in (U : Filter ℕ), ‖((f n : Ol p) : Ql p)‖ ≤ ‖(p : Ql p)‖ ^ k}
def ultrafilterNullIdeal (p : ℕ) [Fact p.Prime] (U : Ultrafilter ℕ) : Ideal (ℕ → Ol p) := Ideal.span (ultrafilterNullSequences p U)
def UltraO : Prop := ∀ (p : ℕ) [Fact p.Prime] (U : Ultrafilter ℕ), (U : Filter ℕ) ≤ Filter.cofinite →
  ((ultrafilterNullIdeal p U : Set (ℕ → Ol p)) = ultrafilterNullSequences p U) ∧ (ultrafilterNullIdeal p U).IsPrime ∧ ∀ z : ℤ, (fun _ => (z : Ol p)) ∈ ultrafilterNullIdeal p U → z = 0
def SeqRep : Prop := ∀ (p : ℕ) [Fact p.Prime] (U : Ultrafilter ℕ) (N : ℕ) (t : ℕ → G → Ol p) (K : ℕ → ℕ) (hU : (ultrafilterNullIdeal p U).IsPrime),
  (U : Filter ℕ) ≤ Filter.cofinite → Filter.Tendsto K (U : Filter ℕ) Filter.atTop →
  (∀ Q : MvPolynomial (ℕ → G) ℤ, (∀ (L : Type) [Field L] [CharZero L] (ρ : (ℕ → G) →* Matrix (Fin N) (Fin N) L),
      MvPolynomial.eval (fun γ => (ρ γ).trace) (Q.map (Int.castRingHom L)) = 0) →
    ∀ᶠ n in (U : Filter ℕ),
      ‖((MvPolynomial.eval (fun γ => t n (γ n)) (Q.map (Int.castRingHom (Ol p))) : Ol p) : Ql p)‖ ≤ ‖(p : Ql p)‖ ^ K n) →
  haveI := hU
  ∃ ρ : (ℕ → G) →* Matrix (Fin N) (Fin N) (AlgebraicClosure (FractionRing ((ℕ → Ol p) ⧸ ultrafilterNullIdeal p U))),
    AutomorphicRepresentationsGL.GaloisRepresentationBasics.IsSemisimpleMatrixRep ρ ∧ ∀ γ, (ρ γ).trace = algebraMap (FractionRing ((ℕ → Ol p) ⧸ ultrafilterNullIdeal p U)) _
      (algebraMap ((ℕ → Ol p) ⧸ ultrafilterNullIdeal p U) (FractionRing ((ℕ → Ol p) ⧸ ultrafilterNullIdeal p U)) (Ideal.Quotient.mk (ultrafilterNullIdeal p U) fun n => t n (γ n)))
def twistedTorsionCondition {p N m : ℕ} [Fact p.Prime] (C : FramedDeformation.LocalRepCondition p N) (χ : G → (Ol p)ˣ) (e : ℤ) : NormFunctor.TorsionLocalCondition p (Fin m) := fun k P E' K ρ =>
  ∃ (κ : Type) (_ : Fintype κ) (σ : κ → Rep N (Ol p)) (D : Set G), D ⊆ AutomorphyLiftingStatement.loc k P ∧
    (AutomorphyLiftingStatement.loc k P : Set G) ⊆ closure D ∧ (∀ j, C k P (σ j)) ∧
    ∀ c : G →₀ ℤ_[p], (∀ g ∈ c.support, g ∈ D) →
      (∀ j, (c.sum fun g a => (a : Ql p) • (((χ g ^ e : (Ol p)ˣ) : Ol p) : Ql p) • (AutomorphyLiftingStatement.gen (σ j) g).val) = 0) →
      ∀ ρ' : G → Matrix (Fin m) (Fin m) (OE E'), (∀ g ∈ D, (ρ' g).map (NormFunctor.mkT E' K) = ρ g) →
        FramedDeformation.CrystallineBox.Small K (c.sum fun g a => (a : Ql p) • (ρ' g).map ((↑) : OE E' → Ql p))
def SeqRepH : Prop := ∀ (p : ℕ) [Fact p.Prime] (U : Ultrafilter ℕ) (H : Type) [Group H] (N : ℕ) (t : ℕ → H → Ol p) (K : ℕ → ℕ)
  (hU : (ultrafilterNullIdeal p U).IsPrime), (U : Filter ℕ) ≤ Filter.cofinite → Filter.Tendsto K (U : Filter ℕ) Filter.atTop →
  (∀ Q : MvPolynomial (ℕ → H) ℤ, (∀ (L : Type) [Field L] [CharZero L] (ρ : (ℕ → H) →* Matrix (Fin N) (Fin N) L),
      MvPolynomial.eval (fun γ => (ρ γ).trace) (Q.map (Int.castRingHom L)) = 0) →
    ∀ᶠ n in (U : Filter ℕ),
      ‖((MvPolynomial.eval (fun γ => t n (γ n)) (Q.map (Int.castRingHom (Ol p))) : Ol p) : Ql p)‖ ≤ ‖(p : Ql p)‖ ^ K n) →
  haveI := hU
  ∃ ρ : (ℕ → H) →* Matrix (Fin N) (Fin N) (AlgebraicClosure (FractionRing ((ℕ → Ol p) ⧸ ultrafilterNullIdeal p U))),
    AutomorphicRepresentationsGL.GaloisRepresentationBasics.IsSemisimpleMatrixRep ρ ∧ ∀ γ, (ρ γ).trace = algebraMap (FractionRing ((ℕ → Ol p) ⧸ ultrafilterNullIdeal p U)) _
      (algebraMap ((ℕ → Ol p) ⧸ ultrafilterNullIdeal p U) (FractionRing ((ℕ → Ol p) ⧸ ultrafilterNullIdeal p U)) (Ideal.Quotient.mk (ultrafilterNullIdeal p U) fun n => t n (γ n)))
def LocalGlobalLocalCondition : Prop := ∀ (m : ℕ) (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (E₀ : Fld)
  (E : Cf p) (R' R₂ : Rep m (Ol p)) (C : FramedDeformation.LocalRepCondition p (2 * m)) (χ : G → (Ol p)ˣ), 0 < m → UnitarySimilitudeShimura.Base F E₀ →
  IsHom (Gal F) χ → ContinuousOn (fun g => (((χ g : (Ol p)ˣ) : Ol p) : Ql p)) (Gal F) →
  IsRep (Gal F) R' → IsRep (Gal F) R₂ → ∀ a : ℕ, ∃ (Lb : ℕ) (ε₀ : ℝ), 0 < ε₀ ∧
  ∀ (S : Finset (Pl F)) (K : ℕ) (E' : Cf p) (hE : E ≤ E') (x : MvPolynomial (IxG m S) (OE E) →+* FramedDeformation.Trc E' K) (J : Type)
    (_ : Fintype J) (Y : J → GPt p ι E₀ (2 * m) S) (j' : ℤ) (ρ ρ₂ : G → Matrix (Fin m) (Fin m) (FramedDeformation.Trc E' K))
    (κ : G → (FramedDeformation.Trc E' K)ˣ) (P : Ideal Zb), Lb ≤ K → P.IsMaximal → (p : Zb) ∈ P →
    (∀ w ∈ S, cP w ≠ w ∧ cP w ∈ S) → UnitaryTraceFormula.ovP F p ⊆ S → (∀ o, x (MvPolynomial.C o) = NormFunctor.mkT E' K (NormFunctor.incO hE o)) →
    (∀ (w : Pl F) (P' : Ideal Zb) (φ : G), w ∉ S → TameTaylorWilesSystems.Ov w P' → IsFrob F P' φ → ((χ φ⁻¹ : (Ol p)ˣ) : Ol p) = Ideal.absNorm w.asIdeal) →
    (∀ X : Matrix (Fin m) (Fin m) (Ol p), ∃ y : G →₀ Ol p, (∀ h ∈ y.support, h ∈ Gal F) ∧
      (y.sum fun h b => ((b : Ql p) * (((χ h ^ ((m : ℤ) + j') : (Ol p)ˣ) : Ol p) : Ql p)) • (AutomorphyLiftingStatement.gen R' h).val) =
        ((p : Ql p) ^ a) • X.map ((↑) : Ol p → Ql p) ∧
      (y.sum fun h b => ((b : Ql p) * (((χ h ^ (-j') : (Ol p)ˣ) : Ol p) : Ql p)) • (AutomorphyLiftingStatement.gen R₂ h).val) = 0) →
    (∀ X : Matrix (Fin m) (Fin m) (Ol p), ∃ y : G →₀ Ol p, (∀ h ∈ y.support, h ∈ Gal F) ∧
      (y.sum fun h b => ((b : Ql p) * (((χ h ^ ((m : ℤ) + j') : (Ol p)ˣ) : Ol p) : Ql p)) • (AutomorphyLiftingStatement.gen R' h).val) = 0 ∧
      (y.sum fun h b => ((b : Ql p) * (((χ h ^ (-j') : (Ol p)ˣ) : Ol p) : Ql p)) • (AutomorphyLiftingStatement.gen R₂ h).val) =
        ((p : Ql p) ^ a) • X.map ((↑) : Ol p → Ql p)) →
    (∀ i, C F P (Y i).r) → (∀ i, UnrOff S (Y i).r) →
    KillsContractedIdeal (m := m) (S := S) x ((galoisPointVanishingIdeal p ι Y).map (siegelSatake p m S j')) →
    IsHom (Gal F) ρ → IsHom (Gal F) ρ₂ → IsHom (Gal F) κ → LocalLiftingRing.Sm (Gal F) ρ → LocalLiftingRing.Sm (Gal F) ρ₂ → LocalLiftingRing.Sm (Gal F) κ →
    (∀ g ∈ Gal F, ∃ o : OE E', ((κ g : (FramedDeformation.Trc E' K)ˣ) : FramedDeformation.Trc E' K) = Ideal.Quotient.mk _ o ∧ (o : Ql p) = (((χ g : (Ol p)ˣ) : Ol p) : Ql p)) →
    (∀ g ∈ Gal F, ∀ i i', ∃ o : OE E', Ideal.Quotient.mk _ o = ρ g i i' ∧ ‖(o : Ql p) - ((AutomorphyLiftingStatement.gen R' g).val i i' : Ql p)‖ ≤ ε₀) →
    (∀ g ∈ Gal F, ∀ i i', ∃ o : OE E', Ideal.Quotient.mk _ o = ρ₂ g i i' ∧ ‖(o : Ql p) - ((AutomorphyLiftingStatement.gen R₂ g).val i i' : Ql p)‖ ≤ ε₀) →
    (∀ (w : Pl F) (P' : Ideal Zb) (φ : G) (hw : w ∉ S ∧ cP w ≠ w) (hw' : cP w ∉ S ∧ cP (cP w) ≠ cP w),
      UnitarySimilitudeShimura.SplitE E₀ w → TameTaylorWilesSystems.Ov w P' → IsFrob F P' φ →
      x (MvPolynomial.X (⟨w, hw.1, hw.2⟩, ⟨1 % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩, true)) *
          (Ideal.absNorm w.asIdeal : FramedDeformation.Trc E' K) ^ m * ((κ φ⁻¹ ^ j' : (FramedDeformation.Trc E' K)ˣ) : FramedDeformation.Trc E' K) +
        x (MvPolynomial.X (⟨cP w, hw'.1, hw'.2⟩, ⟨1 % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩, false)) *
          ((κ φ⁻¹ ^ (-j') : (FramedDeformation.Trc E' K)ˣ) : FramedDeformation.Trc E' K) =
      (ρ φ⁻¹).trace * (Ideal.absNorm w.asIdeal : FramedDeformation.Trc E' K) ^ m * ((κ φ⁻¹ ^ j' : (FramedDeformation.Trc E' K)ˣ) : FramedDeformation.Trc E' K) +
        (ρ₂ φ⁻¹).trace * ((κ φ⁻¹ ^ (-j') : (FramedDeformation.Trc E' K)ˣ) : FramedDeformation.Trc E' K)) →
    twistedTorsionCondition C χ (-((m : ℤ) + j')) F P E' (K - Lb)
      (fun g => (ρ g).map (Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ (Nat.sub_le K Lb)))))
def BdPt : Prop := ∀ (a b : ℕ) (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (E₀ : Fld)
  (c : ℕ) (j₀ : ℤ) (S : ℕ → Finset (Pl F)) (U : Ultrafilter ℕ) (E E' : Cf p) (hE : E ≤ E') (Kn k : ℕ → ℕ)
  (x : ∀ n, MvPolynomial (IxG (a + b) (S n)) (OE E) →+* FramedDeformation.Trc E' (Kn n)) (J₁ J₂ : ℕ → ℤ → Type) (_ : ∀ n j, Fintype (J₁ n j))
  (_ : ∀ n j, Fintype (J₂ n j)) (X₁ : ∀ n j, J₁ n j → GPt p ι E₀ (2 * a) (S n)) (X₂ : ∀ n j, J₂ n j → GPt p ι E₀ (2 * b) (S n))
  (ρ : (ℕ → G) → Matrix (Fin (a + b)) (Fin (a + b)) (Ql p)),
  0 < a → 0 < b → UnitarySimilitudeShimura.Base F E₀ → IsLargePrimeExponent F p c ((2 * (a + b)) ^ 2) → FiniteDimensional ℚ_[p] E → (∀ n, ∀ w ∈ S n, cP w ≠ w ∧ cP w ∈ S n) → (∀ n, UnitaryTraceFormula.ovP F p ⊆ S n) →
  (U : Filter ℕ) ≤ Filter.cofinite → Filter.Tendsto Kn (U : Filter ℕ) Filter.atTop →
  (∀ n o, x n (MvPolynomial.C o) = NormFunctor.mkT E' (Kn n) (NormFunctor.incO hE o)) →
  (∀ γ γ' : ℕ → G, (∀ n, γ n ∈ Gal F) → (∀ n, γ' n ∈ Gal F) → ρ (γ * γ') = ρ γ * ρ γ') →
  Submodule.span (Ql p) (ρ '' {γ | ∀ n, γ n ∈ Gal F}) = ⊤ →
  (∀ K : ℕ, ∃ (ρn : ℕ → G → Matrix (Fin (a + b)) (Fin (a + b)) (Ol p)) (M : ℕ → Fld), (∀ n, FiniteDimensional ℚ (M n)) ∧
    (∀ᶠ n in (U : Filter ℕ), ∀ g ∈ Gal F, ∀ g' ∈ Gal F, g⁻¹ * g' ∈ Gal (M n) →
      ∀ i i', ‖(((ρn n g i i' : Ol p) : Ql p) - ((ρn n g' i i' : Ol p) : Ql p))‖ ≤ ‖(p : Ql p)‖ ^ K) ∧
    ∀ γ : ℕ → G, (∀ n, γ n ∈ Gal F) → ∀ᶠ n in (U : Filter ℕ), ∀ i i',
      ‖((ρn n (γ n) i i' : Ol p) : Ql p) - ρ γ i i'‖ ≤ ‖(p : Ql p)‖ ^ K) →
  (∀ᶠ n in (U : Filter ℕ), KillsContractedIdeal (m := a + b) (S := S n) (x n) (bdI j₀ (k n) (X₁ n) (X₂ n))) →
  (∀ (w : ℕ → Pl F) (hw : ∀ n, w n ∈ ComparisonPlaces₃ p c E₀ (S n)) (P : ℕ → Ideal Zb) (φ : ℕ → G), (∀ n, TameTaylorWilesSystems.Ov (w n) (P n) ∧ IsFrob F (P n) (φ n)) →
    ∀ k : ℕ, ∀ᶠ n in (U : Filter ℕ), ∃ o : OE E',
      Ideal.Quotient.mk _ o = x n (MvPolynomial.X (⟨w n, (hw n).1, (hw n).2.1⟩, ⟨1 % (a + b + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩, true)) ∧
      ‖(o : Ql p) - (ρ fun n => (φ n)⁻¹).trace‖ ≤ ‖(p : Ql p)‖ ^ k) → False
def ProperFaceAnnihilatorPoints : Prop := ∀ (m B : ℕ) (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (E₀ : Fld)
  (c cg : ℕ) (j₀ : ℤ) (S : ℕ → Finset (Pl F)) (U : Ultrafilter ℕ) (E E' : Cf p) (hE : E ≤ E') (Kn k : ℕ → ℕ) (mm : ℕ → Pl F → ℕ)
  (A : ∀ n, (hyperspecialAwayLevel p m (S n)).Act (HeckeRingGLAwayS p m (S n))) (x : ∀ n, MvPolynomial (IxG m (S n)) (OE E) →+* FramedDeformation.Trc E' (Kn n))
  (ρ : (ℕ → G) → Matrix (Fin m) (Fin m) (Ql p)),
  1 < m → UnitarySimilitudeShimura.Base F E₀ → IsLargePrimeExponent F p c ((2 * m) ^ 2) → FiniteDimensional ℚ_[p] E → UnitaryTraceFormula.IsLargeCMField F (2 * m) → (∀ n, ∀ w ∈ S n, cP w ≠ w ∧ cP w ∈ S n) → (∀ n, UnitaryTraceFormula.ovP F p ⊆ S n) →
  (∀ n, ∀ w ∈ UnitaryTraceFormula.ovP F p, k n * Module.finrank ℚ F ≤ mm n w) → (∀ n, IsSphG p (A n)) →
  (U : Filter ℕ) ≤ Filter.cofinite → Filter.Tendsto Kn (U : Filter ℕ) Filter.atTop → Filter.Tendsto k (U : Filter ℕ) Filter.atTop →
  (∀ n o, x n (MvPolynomial.C o) = NormFunctor.mkT E' (Kn n) (NormFunctor.incO hE o)) →
  (∀ᶠ n in (U : Filter ℕ), ∃ σ : Finset ℕ, σ.Nonempty ∧ (∀ j ∈ σ, 0 < j ∧ j < m) ∧ ∃ q ≤ B,
    KillsContractedIdeal (m := m) (S := S n) (x n) (Module.annihilator (HeckeRingGLAwayS p m (S n)) (HeckeCohomologyGL p (A n) (cong m (S n) (mm n) ⊓ AutomorphicCohomology.standardParabolic F m σ) (k n) q))) →
  (∀ n (bad : Finset ℕ), ∃ ℓ : ℕ, ℓ.Prime ∧ ℓ ∉ bad ∧ MiddleDegreeVanishing.SplitsCompletelyIn F ℓ ∧ ∀ j : ℤ, j₀ - m ≤ j → j ≤ j₀ + 2 * m + 1 →
    ∃ g : MvPolynomial (IxG m (S n)) (OE E), g.map (integersInclusion E) = siegelSatake p m (S n) j (gen p (2 * m) (S n) ℓ) ∧
      ∃ o : OE E', Ideal.Quotient.mk _ o = x n g ∧ ‖(p : Ql p)‖ ^ cg ≤ ‖(o : Ql p)‖) →
  (∀ γ γ' : ℕ → G, (∀ n, γ n ∈ Gal F) → (∀ n, γ' n ∈ Gal F) → ρ (γ * γ') = ρ γ * ρ γ') →
  Submodule.span (Ql p) (ρ '' {γ | ∀ n, γ n ∈ Gal F}) = ⊤ →
  (∀ K : ℕ, ∃ (ρn : ℕ → G → Matrix (Fin (m)) (Fin (m)) (Ol p)) (M : ℕ → Fld), (∀ n, FiniteDimensional ℚ (M n)) ∧
    (∀ᶠ n in (U : Filter ℕ), ∀ g ∈ Gal F, ∀ g' ∈ Gal F, g⁻¹ * g' ∈ Gal (M n) →
      ∀ i i', ‖(((ρn n g i i' : Ol p) : Ql p) - ((ρn n g' i i' : Ol p) : Ql p))‖ ≤ ‖(p : Ql p)‖ ^ K) ∧
    ∀ γ : ℕ → G, (∀ n, γ n ∈ Gal F) → ∀ᶠ n in (U : Filter ℕ), ∀ i i',
      ‖((ρn n (γ n) i i' : Ol p) : Ql p) - ρ γ i i'‖ ≤ ‖(p : Ql p)‖ ^ K) →
  (∀ (w : ℕ → Pl F) (hw : ∀ n, w n ∈ ComparisonPlaces₃ p c E₀ (S n)) (P : ℕ → Ideal Zb) (φ : ℕ → G), (∀ n, TameTaylorWilesSystems.Ov (w n) (P n) ∧ IsFrob F (P n) (φ n)) →
    ∀ (i : Fin (m + 1)), 0 < (i : ℕ) → ∀ K : ℕ, ∀ᶠ n in (U : Filter ℕ), ∃ o : OE E',
      Ideal.Quotient.mk _ o = x n (MvPolynomial.X (⟨w n, (hw n).1, (hw n).2.1⟩, i, true)) ∧
      ‖((Ideal.absNorm (w n).asIdeal : ℕ) : Ql p) ^ ((i : ℕ) * ((i : ℕ) - 1) / 2) * (o : Ql p) -
        (-1) ^ (i : ℕ) * (ρ fun n => (φ n)⁻¹).charpoly.coeff (m - i)‖ ≤ ‖(p : Ql p)‖ ^ K) → False
def BdFin : Prop := ∀ (a b : ℕ) (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (E₀ : Fld)
  (E : Cf p) (R' : Rep (a + b) (Ol p)) (c : ℕ) (j₀ : ℤ), 0 < a → 0 < b → UnitarySimilitudeShimura.Base F E₀ → IsLargePrimeExponent F p c 2 →
  FiniteDimensional ℚ_[p] E → IsRep (Gal F) R' →
  Submodule.span (Ql p) ((fun g => (AutomorphyLiftingStatement.gen R' g).val) '' FramedDeformation.CyclotomicTowerGroup p F) = ⊤ →
  ∃ (ε₀ : ℝ) (K₀ : ℕ), 0 < ε₀ ∧ ∀ (S : Finset (Pl F)) (K k : ℕ) (E' : Cf p) (hE : E ≤ E')
    (x : MvPolynomial (IxG (a + b) S) (OE E) →+* FramedDeformation.Trc E' K) (J₁ J₂ : ℤ → Type) (_ : ∀ j, Fintype (J₁ j)) (_ : ∀ j, Fintype (J₂ j))
    (X₁ : ∀ j, J₁ j → GPt p ι E₀ (2 * a) S) (X₂ : ∀ j, J₂ j → GPt p ι E₀ (2 * b) S), K₀ ≤ K →
    (∀ w ∈ S, cP w ≠ w ∧ cP w ∈ S) → UnitaryTraceFormula.ovP F p ⊆ S → (∀ o, x (MvPolynomial.C o) = NormFunctor.mkT E' K (NormFunctor.incO hE o)) →
    KillsContractedIdeal (m := a + b) (S := S) x (bdI j₀ k X₁ X₂) →
    (∀ (w : Pl F) (hw : w ∈ ComparisonPlaces₃ p c E₀ S) (P : Ideal Zb) (φ : G), TameTaylorWilesSystems.Ov w P → IsFrob F P φ → ∃ o : OE E',
      Ideal.Quotient.mk _ o = x (MvPolynomial.X (⟨w, hw.1, hw.2.1⟩, ⟨1 % (a + b + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩, true)) ∧
        ‖(o : Ql p) - ((AutomorphyLiftingStatement.gen R' φ⁻¹).val.trace : Ql p)‖ ≤ ε₀) → False
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryCusps.Face (iwahoriPairLevel TIw IsIwahoriOperatorAction HIw uVar sPlus iwahoriAtConjugatePair IxI)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace IwahoriEigensystemShift

def iwahoriEigensystem {F : Fld} [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (N : ℕ) (S : Finset (Pl F))
    (v : Pl F) (P : AutomorphicRepresentationsGL.Cusp F (Fin N)) (α : Fin N → ℂ) : TIw p N S v →ₐ[Ol p] Ql p :=
  aeval (Sum.elim (fun x => ι.symm (UnitaryTraceFormula.ev x.1.1 N x.2.1
    (if x.2.2 then AutomorphicTensorProduct.sat (P.loc x.1.1) else (AutomorphicTensorProduct.sat (P.loc x.1.1)).map (·⁻¹))))
    fun k => ι.symm (NonPolarizableAndCovers.refinementEigenvalue v α (NonPolarizableAndCovers.fundamentalCoweight N k)))

def plI {F : Fld} [NumberField F] [IsCMField F] (N : ℕ) (S : Finset (Pl F)) (v : Pl F) : IxI N S v → Pl F :=
  Sum.elim (fun x => x.1.1) fun _ => v

def zI {F : Fld} [NumberField F] [IsCMField F] (N : ℕ) (S : Finset (Pl F)) (v : Pl F) :
    ∀ x : IxI N S v, MonoidAlgebra ℤ (GL (Fin N) (Fv F (plI N S v x)))
  | Sum.inl x => ArithmeticGroupCohomology.dbl ℤ (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup x.1.1 (Fin N))
      (if x.2.2 then UnitaryTraceFormula.tk x.1.1 N x.2.1 else (UnitaryTraceFormula.tk x.1.1 N x.2.1)⁻¹)
  | Sum.inr k => ArithmeticGroupCohomology.dbl ℤ (MonoidHom.id _) (AutomorphicRepresentationsGL.Iw v N) (UnitaryTraceFormula.tk v N k)

def shI {F : Fld} [NumberField F] (w : Pl F) (N : ℕ) (α : Fin N → ℂ) (j : ℤ) : Fin (2 * N) → ℂ :=
  fun i => if h : (i : ℕ) < N then α ⟨i, h⟩ * (SymplecticTransfer.qv w : ℂ) ^ ((N : ℂ) / 2 + (j : ℂ)) else 1

def LocVecI : Prop := ∀ (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (N : ℕ)
  (P : AutomorphicRepresentationsGL.Cusp F (Fin N)) (S : Finset (Pl F)) (v : Pl F) (α : Fin N → ℂ), 0 < N → v ∉ S → cP v ≠ v →
  (∀ w ∉ sPlus S v, (P.loc w).Sph) → NonPolarizableAndCovers.HasIwahoriEigenvector (P.loc v) α → AutomorphicRepresentationsGL.Fixes (P.loc (cP v)) (AutomorphicRepresentationsGL.Iw (cP v) N) →
  ∃ y : ∀ w, (P.loc w).Y, (∀ w ∉ S, y w ≠ 0 ∧ ∀ g ∈ iwahoriAtConjugatePair v N w, (P.loc w).π g (y w) = y w) ∧
    ∀ x : IxI N S v, (P.loc (plI N S v x)).π.asAlgebraHom
      (MonoidAlgebra.mapRingHom _ (Int.castRingHom ℂ) (zI N S v x)) (y (plI N S v x)) =
        ι (iwahoriEigensystem p ι N S v P α (X x)) • y (plI N S v x)

def IwahoriConjugatePairIsLevel : Prop := ∀ (F : Fld) [NumberField F] [IsCMField F] (v : Pl F) (N : ℕ), ArithmeticGroupCohomology.IsLev (iwahoriAtConjugatePair v N)

def IntegralOperatorsMapToIwahori : Prop := ∀ (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (N : ℕ) (w : Pl F)
  (K : Subgroup (GL (Fin N) (Fv F w))) (t : GL (Fin N) (Fv F w)), (K = SymplecticTransfer.IntegralGLSubgroup w (Fin N) ∨ K = AutomorphicRepresentationsGL.Iw w N) →
  MonoidAlgebra.mapDomain (ArithmeticGroupCohomology.localToAdelicGL w) (MonoidAlgebra.mapRingHom _ (Int.castRingHom (Ol p)) (ArithmeticGroupCohomology.dbl ℤ (MonoidHom.id _) K t)) =
    ArithmeticGroupCohomology.dbl (Ol p) (ArithmeticGroupCohomology.localToAdelicGL w) K t

def QuI : Prop := ∀ (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (w : Pl F),
  w ∉ UnitaryTraceFormula.ovP F p → ∀ e : ℤ, ι ((((qu p w : (Ol p)ˣ) ^ e : (Ol p)ˣ) : Ol p) : Ql p) = (SymplecticTransfer.qv w : ℂ) ^ e

def TwistedSatakeEigenvalueShift : Prop := ∀ (F : Fld) [NumberField F] (w : Pl F) (N : ℕ) (α : Fin N → ℂ) (j : ℤ) (k : ℕ), k ≤ N →
  (SymplecticTransfer.qv w : ℂ) ^ ((k : ℤ) * N + j * k) * NonPolarizableAndCovers.refinementEigenvalue w α (NonPolarizableAndCovers.fundamentalCoweight N k) = NonPolarizableAndCovers.refinementEigenvalue w (shI w N α j) (NonPolarizableAndCovers.fundamentalCoweight (2 * N) k)

def Bridge : Prop := ∀ (F : Fld) [NumberField F] [IsCMField F] (w : Pl F) (N : ℕ) (α β : Fin (2 * N) → ℂ),
  (∀ i, α i ≠ 0) → (∀ i, β i ≠ 0) → (∀ k ≤ N, NonPolarizableAndCovers.refinementEigenvalue w α (NonPolarizableAndCovers.fundamentalCoweight (2 * N) k) = NonPolarizableAndCovers.refinementEigenvalue w β (NonPolarizableAndCovers.fundamentalCoweight (2 * N) k)) →
  ∃ δ : Multiset ℂ, UnitaryTraceFormula.NormalizedHeckePolynomial (2 * N) w (Finset.univ.val.map β) =
    UnitaryTraceFormula.NormalizedHeckePolynomial (2 * N) w (Finset.univ.val.map fun i : Fin N => α (Fin.castLE (by omega) i)) *
      (δ.map fun z => Polynomial.X - Polynomial.C z).prod

end IwahoriEigensystemShift
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryCusps.Face (iwahoriPairLevel TIw IsIwahoriOperatorAction HIw uVar sPlus iwahoriAtConjugatePair IxI)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace IwahoriSiegelSatake
open IwahoriEigensystemShift
variable {F : Fld} [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime]

theorem twistedIwahoriSiegelSatake_inl (n : ℕ) (S : Finset (Pl F)) (v : Pl F) (j : ℤ) (t : HeckeRingUnitaryAwayS p (2 * n) (sPlus S v)) :
    twistedIwahoriSiegelSatake p n S v j (rename Sum.inl t) = rename Sum.inl (siegelSatake p n (sPlus S v) j t) := by
  have h : (twistedIwahoriSiegelSatake p n S v j).comp (rename Sum.inl) = (rename Sum.inl).comp (siegelSatake p n (sPlus S v) j) := by
    apply MvPolynomial.algHom_ext
    intro x
    simp [twistedIwahoriSiegelSatake]
  exact congrArg (fun f => f t) h

theorem twistedIwahoriSiegelSatake_inr (n : ℕ) (S : Finset (Pl F)) (v : Pl F) (j : ℤ) (k : Fin (n + 1)) :
    twistedIwahoriSiegelSatake p n S v j (X (Sum.inr k)) =
      C ((((qu p v : (Ol p)ˣ) ^ ((k : ℤ) * n + j * k)) : (Ol p)ˣ) : Ol p) * X (Sum.inr k) := by
  simp [twistedIwahoriSiegelSatake, uVar, Fin.is_le]

theorem twI_rename_inl (n : ℕ) (S : Finset (Pl F)) (v : Pl F) (j : ℤ) (t : HeckeRingGLAwayS p n (sPlus S v)) :
    twI p n S v j (rename Sum.inl t) = rename Sum.inl (tw p n (sPlus S v) j t) := by
  have h : (twI p n S v j).comp (rename Sum.inl) = (rename Sum.inl).comp (tw p n (sPlus S v) j) := by
    apply MvPolynomial.algHom_ext
    intro x
    simp [twI]
  exact congrArg (fun f => f t) h

theorem twI_twistedIwahoriSiegelSatake (n : ℕ) (S : Finset (Pl F)) (v : Pl F) (j : ℤ) (t : IwahoriUnitaryHeckeRing p n S v) :
    twI p n S v j (twistedIwahoriSiegelSatake p n S v 0 t) = twistedIwahoriSiegelSatake p n S v j t := by
  have h : (twI p n S v j).comp (twistedIwahoriSiegelSatake p n S v 0) = twistedIwahoriSiegelSatake p n S v j := by
    apply MvPolynomial.algHom_ext
    rintro (x | k)
    · simp only [AlgHom.comp_apply]
      have := twistedIwahoriSiegelSatake_inl p n S v 0 (X x)
      have h2 := twistedIwahoriSiegelSatake_inl p n S v j (X x)
      rw [rename_X] at this h2
      rw [this, h2, twI_rename_inl, TwistedSatakeMultiset.tw_siegelSatake_zero]
    · simp only [AlgHom.comp_apply, twistedIwahoriSiegelSatake_inr, map_mul, algHom_C]
      simp only [twI, aeval_X, Sum.elim_inr, algebraMap_eq, ← mul_assoc, ← C_mul]
      congr 2
      rw [← Units.val_mul, ← zpow_add]
      congr 2
      ring
  exact congrArg (fun f => f t) h

variable (ι : Ql p ≃+* ℂ)

theorem iwahoriEigensystem_inl (N : ℕ) (S : Finset (Pl F)) (v : Pl F) (P : AutomorphicRepresentationsGL.Cusp F (Fin N)) (α : Fin N → ℂ)
    (t : HeckeRingGLAwayS p N (sPlus S v)) : iwahoriEigensystem p ι N S v P α (rename Sum.inl t) = thP p ι N (sPlus S v) P t := by
  have h : (iwahoriEigensystem p ι N S v P α).comp (rename Sum.inl) = thP p ι N (sPlus S v) P := by
    apply MvPolynomial.algHom_ext
    intro x
    simp [iwahoriEigensystem, thP]
  exact congrArg (fun f => f t) h

theorem iwahoriEigensystem_twistedIwahoriSiegelSatake_inl (N : ℕ) (S : Finset (Pl F)) (v : Pl F) (P : AutomorphicRepresentationsGL.Cusp F (Fin N)) (α : Fin N → ℂ) (j : ℤ)
    (t : HeckeRingUnitaryAwayS p (2 * N) (sPlus S v)) :
    iwahoriEigensystem p ι N S v P α (twistedIwahoriSiegelSatake p N S v j (rename Sum.inl t)) = thP p ι N (sPlus S v) P (siegelSatake p N (sPlus S v) j t) := by
  rw [twistedIwahoriSiegelSatake_inl, iwahoriEigensystem_inl]

theorem iwahoriEigensystem_C (N : ℕ) (S : Finset (Pl F)) (v : Pl F) (P : AutomorphicRepresentationsGL.Cusp F (Fin N)) (α : Fin N → ℂ) (c : Ol p) :
    iwahoriEigensystem p ι N S v P α (C c) = (c : Ql p) := by
  rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]; rfl

theorem iwahoriEigensystem_twistedIwahoriSiegelSatake_inr (N : ℕ) (S : Finset (Pl F)) (v : Pl F) (P : AutomorphicRepresentationsGL.Cusp F (Fin N)) (α : Fin N → ℂ) (j : ℤ)
    (k : Fin (N + 1)) : iwahoriEigensystem p ι N S v P α (twistedIwahoriSiegelSatake p N S v j (X (Sum.inr k))) =
      ((((qu p v : (Ol p)ˣ) ^ ((k : ℤ) * N + j * k) : (Ol p)ˣ) : Ol p) : Ql p) * ι.symm (NonPolarizableAndCovers.refinementEigenvalue v α (NonPolarizableAndCovers.fundamentalCoweight N k)) := by
  rw [twistedIwahoriSiegelSatake_inr, map_mul, iwahoriEigensystem_C]
  simp [iwahoriEigensystem]

theorem eval_lift {σ : Type} (φ : MvPolynomial σ (Ol p) →ₐ[Ol p] Ql p) (a : σ → Ol p)
    (ha : ∀ y, (a y : Ql p) = φ (X y)) (Q : MvPolynomial σ (Ol p)) : ((MvPolynomial.eval a Q : Ol p) : Ql p) = φ Q := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp only [eval_C]; exact (φ.commutes c).symm
  | add f g hf hg => rw [map_add, map_add, ← hf, ← hg]; rfl
  | mul_X f y hf => rw [map_mul, map_mul, eval_X, ← hf, ← ha]; rfl

theorem iwahoriEigensystem_X_inr (N : ℕ) (S : Finset (Pl F)) (v : Pl F) (P : AutomorphicRepresentationsGL.Cusp F (Fin N)) (α : Fin N → ℂ) (k : Fin (N + 1)) :
    iwahoriEigensystem p ι N S v P α (X (Sum.inr k)) = ι.symm (NonPolarizableAndCovers.refinementEigenvalue v α (NonPolarizableAndCovers.fundamentalCoweight N k)) := by
  simp [iwahoriEigensystem]

omit [Fact p.Prime] in
theorem sPlus_cl {S : Finset (Pl F)} {v : Pl F} (hS : ∀ w ∈ S, cP w ≠ w ∧ cP w ∈ S) (hv : cP v ≠ v) :
    ∀ w ∈ sPlus S v, cP w ≠ w ∧ cP w ∈ sPlus S v := by
  intro w hw
  simp only [sPlus, Finset.mem_insert] at hw ⊢
  rcases hw with rfl | rfl | hw
  · exact ⟨hv, Or.inr (Or.inl rfl)⟩
  · rw [UnitaryLift.conjPlace_conjPlace₆]; exact ⟨fun h => hv h.symm, Or.inl rfl⟩
  · exact ⟨(hS w hw).1, Or.inr (Or.inr (hS w hw).2)⟩

omit [Fact p.Prime] in
theorem sub_sPlus (S : Finset (Pl F)) (v : Pl F) : S ⊆ sPlus S v := fun w hw => by
  simp only [sPlus, Finset.mem_insert]; exact Or.inr (Or.inr hw)

include ι in
theorem qv_ne_zero₂ (hQu : QuI) (w : Pl F) (hw : w ∉ UnitaryTraceFormula.ovP F p) : (SymplecticTransfer.qv w : ℂ) ≠ 0 := by
  intro h0
  have h1 := hQu F p ι w hw 1
  rw [zpow_one, zpow_one, h0, map_eq_zero_iff _ ι.injective] at h1
  have h2 : ((qu p w : (Ol p)ˣ) : Ol p) = 0 := Subtype.ext h1
  exact (Units.ne_zero _) h2

end IwahoriSiegelSatake
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryCusps.Face (iwahoriPairLevel TIw IsIwahoriOperatorAction HIw uVar sPlus iwahoriAtConjugatePair IxI)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace IwahoriEigenvalues
open IwahoriEigensystemShift

theorem eigI (hLV : LocVecI) (hLev : IwahoriConjugatePairIsLevel) (hDZ : IntegralOperatorsMapToIwahori) (hEig : AutomorphicCohomology.EigPiJ) (hAct : UnitaryCusps.Face.IwahoriOperatorsAct)
    {F : Fld} [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (N : ℕ)
    (P : AutomorphicRepresentationsGL.Cusp F (Fin N)) (wt : (F →+* ℂ) → Fin N → ℤ) (S : Finset (Pl F)) (v : Pl F) (α : Fin N → ℂ)
    (hN : 0 < N) (hWt : P.Wt wt) (hScl : ∀ w ∈ S, cP w ≠ w ∧ cP w ∈ S) (hovP : UnitaryTraceFormula.ovP F p ⊆ S) (hvS : v ∉ S)
    (hcv : cP v ≠ v) (hSph : ∀ w ∉ sPlus S v, (P.loc w).Sph) (hIw : NonPolarizableAndCovers.HasIwahoriEigenvector (P.loc v) α)
    (hFix : AutomorphicRepresentationsGL.Fixes (P.loc (cP v)) (AutomorphicRepresentationsGL.Iw (cP v) N)) :
    ∃ (q c : ℕ) (m₀ : Pl F → ℕ) (a0 : (iwahoriPairLevel p N S v).Act (TIw p N S v)), IsIwahoriOperatorAction p a0 ∧
      q ≤ N ^ 2 * Fintype.card (AutomorphicRepresentationsGL.CP F) ∧ (∀ w, m₀ (cP w) = m₀ w) ∧
      (∀ (k : ℕ) (m : Pl F → ℕ), (∀ w ∉ UnitaryTraceFormula.ovP F p, m w = m₀ w) → (∀ w ∈ UnitaryTraceFormula.ovP F p, k * Module.finrank ℚ F ≤ m w) →
        ∀ I : Ideal (TIw p N S v), (∀ j ≤ q, Kills I (HIw p a0 (cong N S m) k j)) → ∀ Q ∈ I,
          ∃ o : Ol p, iwahoriEigensystem p ι N S v P α Q ^ (q + 1) = ((p : Ql p) ^ (k - c)) * (o : Ql p)) ∧
      ∃ E' : IntermediateField ℚ_[p] (Ql p), FiniteDimensional ℚ_[p] E' ∧ ∀ x, iwahoriEigensystem p ι N S v P α (X x) ∈ E' := by
  obtain ⟨y, hy1, hy2⟩ := hLV F p ι N P S v α hN hvS hcv hSph hIw hFix
  obtain ⟨q, c, m₀, hq, hsym, hEJ⟩ := hEig F p ι N P wt S (iwahoriAtConjugatePair v N) y hN hWt (fun w hw => (hScl w hw).2) hovP
    (hLev F v N) hy1
  obtain ⟨a0, ha0⟩ := hAct F p N S v hvS hcv
  have hcond : ∀ x : IxI N S v, plI N S v x ∉ S ∧ a0.op (X x) - MonoidAlgebra.mapDomain (ArithmeticGroupCohomology.localToAdelicGL (plI N S v x))
      (MonoidAlgebra.mapRingHom _ (Int.castRingHom (Ol p)) (zI N S v x)) ∈ (iwahoriPairLevel p N S v).ideal ∧
      (P.loc (plI N S v x)).π.asAlgebraHom (MonoidAlgebra.mapRingHom _ (Int.castRingHom ℂ) (zI N S v x))
        (y (plI N S v x)) = ι (iwahoriEigensystem p ι N S v P α (X x)) • y (plI N S v x) := by
    rintro (x | k)
    · refine ⟨fun h => x.1.2.1 (IwahoriSiegelSatake.sub_sPlus S v h), ?_, hy2 _⟩
      have := ha0.1 x
      rwa [← hDZ F p N x.1.1 (SymplecticTransfer.IntegralGLSubgroup x.1.1 (Fin N)) _ (Or.inl rfl)] at this
    · refine ⟨hvS, ?_, hy2 _⟩
      have := ha0.2 k
      rwa [← hDZ F p N v (AutomorphicRepresentationsGL.Iw v N) _ (Or.inr rfl)] at this
  obtain ⟨hkill, E', hE'f, hE'⟩ := hEJ (TIw p N S v) (IxI N S v) a0 X (plI N S v) (zI N S v)
    (fun x => iwahoriEigensystem p ι N S v P α (X x)) hcond
  have hθ : MvPolynomial.aeval (fun x => iwahoriEigensystem p ι N S v P α (X x)) = iwahoriEigensystem p ι N S v P α :=
    (MvPolynomial.aeval_unique _).symm
  refine ⟨q, c, m₀, a0, ha0, hq, hsym, fun k m hm1 hm2 I hI Q hQ => ?_, E', hE'f, hE'⟩
  have h := hkill k m hm1 hm2 I hI Q (by rwa [MvPolynomial.aeval_X_left_apply])
  rwa [hθ] at h

end IwahoriEigenvalues
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryCusps.Face (iwahoriPairLevel TIw IsIwahoriOperatorAction HIw uVar sPlus iwahoriAtConjugatePair IxI)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace IwahoriGaloisKeyStep
open IwahoriEigensystemShift GaloisOfStatements

theorem keyI (hT : ∀ n, 0 < n → IwahoriTorsionGaloisFamily n) (hTw : IwahoriTwistAnnihilation) {F : Fld} [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime]
    (ι : Ql p ≃+* ℂ) (E₀ : Fld) (N : ℕ) (P : AutomorphicRepresentationsGL.Cusp F (Fin N)) (S : Finset (Pl F)) (v : Pl F) (α : Fin N → ℂ)
    (hN : 0 < N) (hBase : UnitarySimilitudeShimura.Base F E₀) (hBs : UnitaryTraceFormula.IsLargeCMField F (2 * N)) (hScl : ∀ w ∈ S, cP w ≠ w ∧ cP w ∈ S)
    (hovP : UnitaryTraceFormula.ovP F p ⊆ S) (hvS : v ∉ S) (hcv : cP v ≠ v) (hvp : v ∉ UnitaryTraceFormula.ovP F p) (hspl : UnitarySimilitudeShimura.SplitE E₀ v)
    (q c : ℕ) (m₀ : Pl F → ℕ) (a0 : (iwahoriPairLevel p N S v).Act (TIw p N S v)) (ha0 : IsIwahoriOperatorAction p a0)
    (hq : q ≤ N ^ 2 * Fintype.card (AutomorphicRepresentationsGL.CP F)) (hsym : ∀ w, m₀ (cP w) = m₀ w)
    (hkill : ∀ (k : ℕ) (m : Pl F → ℕ), (∀ w ∉ UnitaryTraceFormula.ovP F p, m w = m₀ w) → (∀ w ∈ UnitaryTraceFormula.ovP F p, k * Module.finrank ℚ F ≤ m w) →
        ∀ I : Ideal (TIw p N S v), (∀ j ≤ q, Kills I (HIw p a0 (cong N S m) k j)) → ∀ Q ∈ I,
          ∃ o : Ol p, iwahoriEigensystem p ι N S v P α Q ^ (q + 1) = ((p : Ql p) ^ (k - c)) * (o : Ql p)) :
    ∃ (N' : ℕ) (bad : Finset ℕ), ∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ bad → MiddleDegreeVanishing.SplitsCompletelyIn F ℓ → ∀ (j : ℤ) (k : ℕ),
      ∃ (J : Type) (_ : Fintype J) (x : J → IwahoriRefinedGaloisPoint p ι E₀ N S v), ∀ Q ∈ iwahoriFamilyVanishingIdeal p ι x,
        ∃ o : Ol p, (iwahoriEigensystem p ι N S v P α (twistedIwahoriSiegelSatake p N S v j ((p : IwahoriUnitaryHeckeRing p N S v) * rename Sum.inl (gen p (2 * N) (sPlus S v) ℓ))) *
          iwahoriEigensystem p ι N S v P α (twistedIwahoriSiegelSatake p N S v j Q)) ^ ((N' + 1) * (q + 1)) = (p : Ql p) ^ (k - c) * (o : Ql p) := by
  obtain ⟨N', hN'⟩ := hT N hN (Fintype.card (AutomorphicRepresentationsGL.CP F)) (N ^ 2 * Fintype.card (AutomorphicRepresentationsGL.CP F))
  obtain ⟨bad, hbad⟩ := hN' F p ι E₀ S v rfl hBase hBs hScl hovP hvS hcv hvp hspl m₀ hsym
  refine ⟨N', bad, fun ℓ hℓ hℓbad hℓs j k => ?_⟩
  let m : Pl F → ℕ := fun w => if w ∈ UnitaryTraceFormula.ovP F p then k * Module.finrank ℚ F else m₀ w
  have hm1 : ∀ w ∉ UnitaryTraceFormula.ovP F p, m w = m₀ w := fun w hw => if_neg hw
  have hm2 : ∀ w ∈ UnitaryTraceFormula.ovP F p, k * Module.finrank ℚ F ≤ m w := fun w hw => by simp only [m, if_pos hw, le_refl]
  obtain ⟨J, hJ, x, hx⟩ := hbad ℓ hℓ hℓbad hℓs k m hm1 hm2 ∅ a0 ha0
  refine ⟨J, hJ, x, fun Q hQ => ?_⟩
  have hK : ∀ q' ≤ q, Kills ((((gII p ℓ (iwahoriFamilyVanishingIdeal p ι x)) ^ N').map (twistedIwahoriSiegelSatake p N S v 0)).map (twI p N S v j))
      (HIw p a0 (cong N S m) k q') := fun q' hq' => by
    have h1 := hx q' (hq'.trans hq)
    rw [TwistedSatakeMultiset.cong_inf_parS_empty] at h1
    exact hTw F p N S v m (cong N S m) a0 k q' j _ hovP hvS hm2 le_rfl ha0 h1
  have hmem : ((p : IwahoriUnitaryHeckeRing p N S v) * rename Sum.inl (gen p (2 * N) (sPlus S v) ℓ) * Q) ∈ gII p ℓ (iwahoriFamilyVanishingIdeal p ι x) :=
    Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton _)) hQ
  have ht : twI p N S v j (twistedIwahoriSiegelSatake p N S v 0
      (((p : IwahoriUnitaryHeckeRing p N S v) * rename Sum.inl (gen p (2 * N) (sPlus S v) ℓ) * Q) ^ (N' + 1))) ∈
      (((gII p ℓ (iwahoriFamilyVanishingIdeal p ι x)) ^ N').map (twistedIwahoriSiegelSatake p N S v 0)).map (twI p N S v j) := by
    refine Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ ?_)
    rw [pow_succ]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hmem N')
  obtain ⟨o, ho⟩ := hkill k m hm1 hm2 _ hK _ ht
  refine ⟨o, ?_⟩
  rw [IwahoriSiegelSatake.twI_twistedIwahoriSiegelSatake, map_pow, map_pow, map_mul, map_mul, ← pow_mul] at ho
  exact ho

end IwahoriGaloisKeyStep
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryCusps.Face (iwahoriPairLevel TIw IsIwahoriOperatorAction HIw uVar sPlus iwahoriAtConjugatePair IxI)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace IwahoriGaloisAssembly
open IwahoriEigensystemShift GaloisOfStatements

theorem iwahoriCuspGaloisOfInputs_of (hE : ExistsEll) (hSP : SatPar) (hSE : SatEv) (hG : GenericElementNonzero) (hI : IntegralityOfPowerDivisibility) (hD : PadicDivisibilityBound)
    (hF : SatakeValuesInIntermediateField) (hLV : LocVecI) (hLev : IwahoriConjugatePairIsLevel) (hDZ : IntegralOperatorsMapToIwahori) (hQu : QuI) (hUS : TwistedSatakeEigenvalueShift) (hBr : Bridge) :
    IwahoriCuspGaloisOfInputs := by
  intro hT hTw hEig hPure hAct hGaloisLimitsAndTwists hDG hDiv hPS F _ _ p _ ι E₀ N P wt S v α hN hBase hBs hScl hovP hvS hcv hvp hspl hWt hSph hIw hFix
  have hScl' := IwahoriSiegelSatake.sPlus_cl hScl hcv
  have hovP' : UnitaryTraceFormula.ovP F p ⊆ sPlus S v := hovP.trans (IwahoriSiegelSatake.sub_sPlus S v)
  obtain ⟨q, c, m₀, a0, ha0, hq, hsym, hkill, E', hE'f, hE'⟩ :=
    IwahoriEigenvalues.eigI hLV hLev hDZ hEig hAct p ι N P wt S v α hN hWt hScl hovP hvS hcv hSph hIw hFix
  obtain ⟨N', bad, key⟩ := IwahoriGaloisKeyStep.keyI hT hTw p ι E₀ N P S v α hN hBase hBs hScl hovP hvS hcv hvp hspl
    q c m₀ a0 ha0 hq hsym hkill
  obtain ⟨ℓ, hℓ, hℓbad, hℓs, hℓS⟩ := hE F bad (sPlus S v)
  obtain ⟨j₀, hj₀⟩ := hG hPure F p ι N P wt (sPlus S v) ℓ hN hWt hScl' hovP' hSph hℓ hℓs hℓS
  have key' := key ℓ hℓ hℓbad hℓs
  have hGnz : ∀ j ≥ j₀, iwahoriEigensystem p ι N S v P α (twistedIwahoriSiegelSatake p N S v j
      ((p : IwahoriUnitaryHeckeRing p N S v) * rename Sum.inl (gen p (2 * N) (sPlus S v) ℓ))) ≠ 0 := by
    intro j hj
    rw [map_mul, map_mul, map_natCast, map_natCast, IwahoriSiegelSatake.iwahoriEigensystem_twistedIwahoriSiegelSatake_inl]
    exact mul_ne_zero (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero) (hj₀ j hj)
  have hint : ∀ j ≥ j₀, ∀ y : UnitaryTraceFormula.Ix (2 * N) (sPlus S v) ⊕ Fin (N + 1),
      ∃ a : Ol p, (a : Ql p) = iwahoriEigensystem p ι N S v P α (twistedIwahoriSiegelSatake p N S v j (X y)) := by
    intro j hj y
    refine hI p _ _ ((N' + 1) * (q + 1)) c (hGnz j hj) (by positivity) fun k => ?_
    obtain ⟨J, hJ, x, hx⟩ := key' j k
    refine ⟨J, hJ, fun i => Sum.elim (x i).b (x i).u y, ?_⟩
    have hQ : (∏ i, (X y - C (Sum.elim (x i).b (x i).u y)) : IwahoriUnitaryHeckeRing p N S v) ∈ iwahoriFamilyVanishingIdeal p ι x := by
      refine (Submodule.mem_iInf _).2 fun i => ?_
      rw [RingHom.mem_ker, map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    obtain ⟨o, ho⟩ := hx _ hQ
    refine ⟨o, ?_⟩
    have hc : ∀ b : Ol p, iwahoriEigensystem p ι N S v P α (twistedIwahoriSiegelSatake p N S v j (C b)) = (b : Ql p) := fun b => by
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes]; rfl
    rw [map_prod, map_prod] at ho
    simpa only [map_sub, hc] using ho
  have hqv : (SymplecticTransfer.qv v : ℂ) ≠ 0 := IwahoriSiegelSatake.qv_ne_zero₂ p ι hQu v hvp
  have hα' : ∀ (j : ℤ) i, shI v N α j i ≠ 0 := by
    intro j i
    unfold shI
    split_ifs
    · exact mul_ne_zero (hIw.1 _) (by rw [Ne, Complex.cpow_eq_zero_iff]; exact fun h => hqv h.1)
    · exact one_ne_zero
  have hE'' : ∀ x, thP p ι N (sPlus S v) P (X x) ∈ E' := fun x => by
    rw [← IwahoriSiegelSatake.iwahoriEigensystem_inl p ι N S v P α (X x), rename_X]; exact hE' _
  have hR : ∀ i : ℕ, ∃ R : Rep (2 * N) (Ol p), UnitaryTraceFormula.AtS ι E₀ (sPlus S v : Set (Pl F)) (doubledSatakeMultiset N P (j₀ + i)) R ∧
      (∀ (o : UnitarySimilitudeShimura.Over F v) φ, IsFrob F o.P φ → ∃ δ : Multiset ℂ,
        (AutomorphyLiftingStatement.gen R φ⁻¹).val.charpoly.map ι.toRingHom = UnitaryTraceFormula.NormalizedHeckePolynomial (2 * N) v ((Finset.univ.val.map α).map
          (· * (SymplecticTransfer.qv v : ℂ) ^ ((N : ℂ) / 2 + ((j₀ + i : ℤ) : ℂ)))) * (δ.map fun z => Polynomial.X - Polynomial.C z).prod) ∧
      ∀ (o : UnitarySimilitudeShimura.Over F v), ∀ s ∈ Ine o.P ⊓ Gal F, IsNilpotent ((AutomorphyLiftingStatement.gen R s).val - 1) := by
    intro i
    have hj : j₀ + i ≥ j₀ := by omega
    choose a ha using hint (j₀ + i) hj
    have hu : ∀ k : Fin (N + 1), ι (a (Sum.inr k)) = NonPolarizableAndCovers.refinementEigenvalue v (shI v N α (j₀ + i)) (NonPolarizableAndCovers.fundamentalCoweight (2 * N) k) := by
      intro k
      rw [ha (Sum.inr k), IwahoriSiegelSatake.iwahoriEigensystem_twistedIwahoriSiegelSatake_inr, map_mul, ι.apply_symm_apply, hQu F p ι v hvp,
        hUS F v N α (j₀ + i) k (Fin.is_le k)]
    have hEv : UnitaryTraceFormula.IsEv ι (doubledSatakeMultiset N P (j₀ + i)) fun y => a (Sum.inl y) := by
      refine fun x => ⟨TwistedSatakeMultiset.card_doubledSatakeMultiset hSP P hScl' hSph _ x.1.2.1, ?_⟩
      have h1 := IwahoriSiegelSatake.iwahoriEigensystem_twistedIwahoriSiegelSatake_inl p ι N S v P α (j₀ + i) (X x)
      rw [rename_X] at h1
      rw [ha (Sum.inl x), h1]
      exact hSE F p ι N P (sPlus S v) _ hN hScl' hovP' hSph x
    have hfin : ∃ E₁ : IntermediateField ℚ_[p] (Ql p), FiniteDimensional ℚ_[p] E₁ ∧
        (∀ y, ((a (Sum.inl y) : Ol p) : Ql p) ∈ E₁) ∧ ∀ k, ((a (Sum.inr k) : Ol p) : Ql p) ∈ E₁ := by
      refine ⟨E', hE'f, fun y => ?_, fun k => ?_⟩
      · have h1 := IwahoriSiegelSatake.iwahoriEigensystem_twistedIwahoriSiegelSatake_inl p ι N S v P α (j₀ + i) (X y)
        rw [rename_X] at h1
        rw [ha (Sum.inl y), h1]
        exact hF F p ι N P (sPlus S v) E' hE'' _ y
      · rw [ha (Sum.inr k), IwahoriSiegelSatake.iwahoriEigensystem_twistedIwahoriSiegelSatake_inr, ← IwahoriSiegelSatake.iwahoriEigensystem_X_inr]
        exact mul_mem (HeckeFieldFiniteness.coe_zpow_mem E' _ (HeckeFieldFiniteness.qu_mem_intermediateField E' v) _) (hE' _)
    have hfam : ∀ mm : ℕ, ∃ (J : Type) (_ : Fintype J) (x : J → IwahoriRefinedGaloisPoint p ι E₀ N S v),
        ∀ Q, (∀ t, MvPolynomial.eval (Sum.elim (x t).b (x t).u) Q = 0) →
          (p : Ol p) ^ mm ∣ MvPolynomial.eval (Sum.elim (fun y => a (Sum.inl y)) fun k => a (Sum.inr k)) Q := by
      intro mm
      obtain ⟨K, hK⟩ := hD p _ ((N' + 1) * (q + 1)) mm c (hGnz _ hj) (by positivity)
      obtain ⟨J, hJ, x, hx⟩ := key' (j₀ + i) K
      refine ⟨J, hJ, x, fun Q hQ => ?_⟩
      have hQ' : Q ∈ iwahoriFamilyVanishingIdeal p ι x := (Submodule.mem_iInf _).2 fun t => RingHom.mem_ker.2 (hQ t)
      obtain ⟨o, ho⟩ := hx Q hQ'
      refine hK K le_rfl _ o ?_
      have hab : (Sum.elim (fun y => a (Sum.inl y)) fun k => a (Sum.inr k)) = a := Sum.elim_comp_inl_inr a
      rw [hab, IwahoriSiegelSatake.eval_lift p ((iwahoriEigensystem p ι N S v P α).comp (twistedIwahoriSiegelSatake p N S v (j₀ + i))) a (fun y => ha y) Q]
      exact ho
    obtain ⟨R, hAt, hFr, hIn⟩ := hGaloisLimitsAndTwists F p ι E₀ N S v (doubledSatakeMultiset N P (j₀ + i)) (fun y => a (Sum.inl y))
      (fun k => a (Sum.inr k)) (shI v N α (j₀ + i)) hBase hovP hvS hcv hvp hspl hEv (hα' _) hu hfin hfam
    refine ⟨R, hAt, fun o φ hφ => ?_, hIn⟩
    obtain ⟨β, hβ, hcp, hβu⟩ := hFr o φ hφ
    obtain ⟨δ, hδ⟩ := hBr F v N _ β (hα' _) hβ fun k hk =>
      (hu ⟨k, Nat.lt_succ_of_le hk⟩).symm.trans (hβu ⟨k, Nat.lt_succ_of_le hk⟩)
    refine ⟨δ, ?_⟩
    rw [hcp, hδ, Multiset.map_map]
    congr 3
    funext l
    simp [shI, l.isLt]
  refine hDG hDiv hPS F p ι E₀ N S v (fun w => AutomorphicTensorProduct.sat (P.loc w)) (fun w => (AutomorphicTensorProduct.sat (P.loc (cP w))).map (·⁻¹))
    ((N : ℤ) + j₀) (-j₀) α hBase hN hovP hvS hcv hvp hspl hIw.1 ?_ ?_
  · intro w hw
    obtain ⟨h1, h2⟩ := hSP F N P w (hSph w hw)
    obtain ⟨h3, h4⟩ := hSP F N P (cP w) (hSph _ (TwistedSatakeMultiset.cP_not_mem₂ hScl' hw))
    refine ⟨h1, by simpa using h3, h2, ?_⟩
    intro h0
    obtain ⟨z, hz, hz0⟩ := Multiset.mem_map.1 h0
    exact h4 (by rwa [inv_eq_zero.1 hz0] at hz)
  · intro i hi
    obtain ⟨R, hR1, hR2, hR3⟩ := hR i
    refine ⟨R, ?_, fun o φ hφ => ?_, hR3⟩
    · convert hR1 using 2
      simp only [doubledSatakeMultiset]
      congr 2 <;> funext z <;> congr 2 <;> push_cast <;> ring
    · obtain ⟨δ, hδ⟩ := hR2 o φ hφ
      refine ⟨δ, ?_⟩
      rw [hδ]
      congr 4
      funext z
      congr 2
      push_cast
      ring

end IwahoriGaloisAssembly
end WeightedShifting
end
end
section
namespace WeightedShifting
open GaloisOfStatements IwahoriEigensystemShift

theorem iwahoriCuspGaloisOfInputs_holds (hE : ExistsEll) (hSP : SatPar) (hSE : SatEv) (hG : GenericElementNonzero) (hLV : LocVecI) (hLev : IwahoriConjugatePairIsLevel)
    (hDZ : IntegralOperatorsMapToIwahori) (hQu : QuI) (hUS : TwistedSatakeEigenvalueShift) (hBr : Bridge) : IwahoriCuspGaloisOfInputs :=
  IwahoriGaloisAssembly.iwahoriCuspGaloisOfInputs_of hE hSP hSE hG IntegralHeckePolynomial.integralityOfPowerDivisibility_holds IntegralHeckePolynomial.pDiv_holds HeckeFieldFiniteness.satakeValuesInIntermediateField_holds hLV hLev hDZ hQu hUS hBr

end WeightedShifting
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace RefinementEigenvalueFilter
open IwahoriEigensystemShift

theorem uev_omg_eq_prod_filter {F : Fld} [NumberField F] (w : Pl F) (M : ℕ) (α : Fin M → ℂ) (k : ℕ) :
    NonPolarizableAndCovers.refinementEigenvalue w α (NonPolarizableAndCovers.fundamentalCoweight M k) = (SymplecticTransfer.qv w : ℂ) ^ (∑ i ∈ Finset.univ.filter (fun i : Fin M => (i : ℕ) < k), AutomorphicRepresentationsGL.rhoB M i) *
      ∏ i ∈ Finset.univ.filter (fun i : Fin M => (i : ℕ) < k), α i := by
  unfold NonPolarizableAndCovers.refinementEigenvalue NonPolarizableAndCovers.fundamentalCoweight
  rw [Finset.sum_filter, Finset.prod_filter]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  · refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs <;> simp

theorem filter_succ (M k : ℕ) (hk : k < M) : Finset.univ.filter (fun i : Fin M => (i : ℕ) < k + 1) =
    insert ⟨k, hk⟩ (Finset.univ.filter (fun i : Fin M => (i : ℕ) < k)) := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
  omega

theorem uev_omg_succ {F : Fld} [NumberField F] (w : Pl F) (M : ℕ) (α : Fin M → ℂ) (k : ℕ) (hk : k < M)
    (hq : (SymplecticTransfer.qv w : ℂ) ≠ 0) : NonPolarizableAndCovers.refinementEigenvalue w α (NonPolarizableAndCovers.fundamentalCoweight M (k + 1)) =
      NonPolarizableAndCovers.refinementEigenvalue w α (NonPolarizableAndCovers.fundamentalCoweight M k) * ((SymplecticTransfer.qv w : ℂ) ^ AutomorphicRepresentationsGL.rhoB M ⟨k, hk⟩ * α ⟨k, hk⟩) := by
  have hn : (⟨k, hk⟩ : Fin M) ∉ Finset.univ.filter (fun i : Fin M => (i : ℕ) < k) := by simp
  rw [uev_omg_eq_prod_filter, uev_omg_eq_prod_filter, filter_succ M k hk, Finset.sum_insert hn, Finset.prod_insert hn,
    Complex.cpow_add _ _ hq]
  ring

theorem uev_omg_ne_zero {F : Fld} [NumberField F] (w : Pl F) (M : ℕ) (α : Fin M → ℂ) (k : ℕ) (hα : ∀ i, α i ≠ 0)
    (hq : (SymplecticTransfer.qv w : ℂ) ≠ 0) : NonPolarizableAndCovers.refinementEigenvalue w α (NonPolarizableAndCovers.fundamentalCoweight M k) ≠ 0 := by
  rw [uev_omg_eq_prod_filter]
  exact mul_ne_zero (fun h => hq ((Complex.cpow_eq_zero_iff _ _).1 h).1)
    (Finset.prod_ne_zero_iff.2 fun i _ => hα i)

theorem bridge_holds : Bridge := by
  intro F _ _ w N α β hα hβ h
  have hq : (SymplecticTransfer.qv w : ℂ) ≠ 0 := by exact_mod_cast SymplecticTransfer.residueCard_ne_zero₄ w
  have heq : ∀ j : Fin N, α (Fin.castLE (by omega) j) = β (Fin.castLE (by omega) j) := by
    intro j
    have hk : (j : ℕ) < 2 * N := by omega
    have h1 := h ((j : ℕ) + 1) j.isLt
    have h0 := h j (le_of_lt j.isLt)
    rw [uev_omg_succ w _ _ _ hk hq, uev_omg_succ w _ _ _ hk hq, h0] at h1
    have h2 := mul_left_cancel₀ (uev_omg_ne_zero w _ β j hβ hq) h1
    have hc : (SymplecticTransfer.qv w : ℂ) ^ AutomorphicRepresentationsGL.rhoB (2 * N) ⟨j, hk⟩ ≠ 0 := fun h => hq ((Complex.cpow_eq_zero_iff _ _).1 h).1
    exact mul_left_cancel₀ hc h2
  have hNN : N + N = 2 * N := by ring
  refine ⟨(Finset.univ : Finset (Fin N)).val.map fun j =>
    (SymplecticTransfer.qv w : ℂ) ^ ((((2 * N : ℕ) : ℂ) - 1) / 2) * β (Fin.cast hNN (Fin.natAdd N j)), ?_⟩
  unfold UnitaryTraceFormula.NormalizedHeckePolynomial
  rw [Multiset.map_map, Multiset.map_map, Multiset.map_map, Finset.prod_map_val, Finset.prod_map_val,
    Finset.prod_map_val, ← Fin.prod_congr' _ hNN, Fin.prod_univ_add]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [Function.comp_apply]
  rw [heq j]
  rfl

theorem twistedSatakeEigenvalueShift_holds : TwistedSatakeEigenvalueShift := by
  intro F _ w N α j k hk
  have hq : (SymplecticTransfer.qv w : ℂ) ≠ 0 := by exact_mod_cast SymplecticTransfer.residueCard_ne_zero₄ w
  induction k with
  | zero => simp [NonPolarizableAndCovers.refinementEigenvalue, NonPolarizableAndCovers.fundamentalCoweight]
  | succ k ih =>
    have hk1 : k < N := by omega
    rw [uev_omg_succ w N α k hk1 hq, uev_omg_succ w (2 * N) _ k (by omega) hq, ← ih (by omega)]
    have hs : shI w N α j ⟨k, by omega⟩ = α ⟨k, hk1⟩ * (SymplecticTransfer.qv w : ℂ) ^ ((N : ℂ) / 2 + (j : ℂ)) := by
      simp [shI, hk1]
    rw [hs]
    have key : (SymplecticTransfer.qv w : ℂ) ^ (((((k + 1 : ℕ) : ℤ) * N + j * ((k + 1 : ℕ) : ℤ) : ℤ)) : ℂ) *
        (SymplecticTransfer.qv w : ℂ) ^ AutomorphicRepresentationsGL.rhoB N ⟨k, hk1⟩ = (SymplecticTransfer.qv w : ℂ) ^ ((((k : ℤ) * N + j * (k : ℤ) : ℤ)) : ℂ) *
        (SymplecticTransfer.qv w : ℂ) ^ AutomorphicRepresentationsGL.rhoB (2 * N) ⟨k, by omega⟩ * (SymplecticTransfer.qv w : ℂ) ^ ((N : ℂ) / 2 + (j : ℂ)) := by
      rw [← Complex.cpow_add _ _ hq, ← Complex.cpow_add _ _ hq, ← Complex.cpow_add _ _ hq]
      congr 1
      simp only [AutomorphicRepresentationsGL.rhoB]
      push_cast
      ring
    rw [Complex.cpow_intCast, Complex.cpow_intCast] at key
    linear_combination (NonPolarizableAndCovers.refinementEigenvalue w α (NonPolarizableAndCovers.fundamentalCoweight N k) * α ⟨k, hk1⟩) * key

theorem cop_norm {F : Fld} [NumberField F] (p : ℕ) [hp : Fact p.Prime] (w : Pl F) (hw : w ∉ UnitaryTraceFormula.ovP F p) :
    p.Coprime (Ideal.absNorm w.asIdeal) := by
  rw [Nat.Prime.coprime_iff_not_dvd hp.out]
  intro hd
  have hc : Nat.card (𝓞 F ⧸ w.asIdeal) = Ideal.absNorm w.asIdeal := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  have hne : Nat.card (𝓞 F ⧸ w.asIdeal) ≠ 0 := by
    rw [hc]; intro h; apply SymplecticTransfer.residueCard_ne_zero₄ w; unfold SymplecticTransfer.qv; rw [h]; simp
  have : Finite (𝓞 F ⧸ w.asIdeal) := Nat.finite_of_card_ne_zero hne
  let _ : Fintype (𝓞 F ⧸ w.asIdeal) := Fintype.ofFinite _
  have : w.asIdeal.IsMaximal := w.isMaximal
  let _ : Field (𝓞 F ⧸ w.asIdeal) := Ideal.Quotient.field _
  rw [← hc, Nat.card_eq_fintype_card] at hd
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card p hd
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [addOrderOf_zero] at hx
    exact hp.out.one_lt.ne hx
  have h1 : (p : 𝓞 F ⧸ w.asIdeal) * x = 0 := by
    rw [← nsmul_eq_mul, ← hx, addOrderOf_nsmul_eq_zero]
  have h2 : (p : 𝓞 F ⧸ w.asIdeal) = 0 := by
    rcases mul_eq_zero.1 h1 with h | h
    · exact h
    · exact absurd h hx0
  apply hw
  show (p : 𝓞 F) ∈ w.asIdeal
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
  exact h2

theorem quI_holds : QuI := by
  intro F _ _ p _ ι w hw e
  have hcop := cop_norm p w hw
  set n := Ideal.absNorm w.asIdeal with harderNarasimhan_def
  have hn1 : ‖((n : ℕ) : Ql p)‖ = 1 := by
    rw [show ((n : ℕ) : Ql p) = (((n : ℕ) : ℚ_[p]) : Ql p) from (map_natCast (algebraMap ℚ_[p] (Ql p)) n).symm,
      PadicAlgCl.norm_extends, Padic.norm_natCast_eq_one_iff]
    exact hcop
  have hn0 : ((n : ℕ) : Ql p) ≠ 0 := by
    intro h; rw [h, norm_zero] at hn1; exact zero_ne_one hn1
  have hcoe : (((n : ℕ) : Ol p) : Ql p) = ((n : ℕ) : Ql p) := map_natCast (Ol p).subtype n
  have hU : IsUnit ((n : ℕ) : Ol p) := by
    refine isUnit_iff_exists_inv.2 ⟨⟨((n : ℕ) : Ql p)⁻¹, ?_⟩, Subtype.ext ?_⟩
    · refine (Valuation.mem_valuationSubring_iff _ _).2 ?_
      rw [PadicAlgCl.valuation_def, ← NNReal.coe_le_coe, coe_nnnorm, norm_inv, hn1]
      simp
    · show (((n : ℕ) : Ol p) : Ql p) * ((n : ℕ) : Ql p)⁻¹ = 1
      rw [hcoe, mul_inv_cancel₀ hn0]
  have hq : (((qu p w : (Ol p)ˣ) : Ol p) : Ql p) = ((n : ℕ) : Ql p) := by
    unfold qu
    rw [dif_pos hU, IsUnit.unit_spec, hcoe]
  let φ : (Ol p)ˣ →* ℂˣ := Units.map ((ι : Ql p →+* ℂ).comp (Ol p).subtype).toMonoidHom
  have hφ : ∀ u : (Ol p)ˣ, ((φ u : ℂˣ) : ℂ) = ι ((u : Ol p) : Ql p) := fun u => rfl
  rw [← hφ, map_zpow, Units.val_zpow_eq_zpow_val, hφ, hq, map_natCast]
  unfold SymplecticTransfer.qv
  rw [harderNarasimhan_def]
  push_cast
  rfl

end RefinementEigenvalueFilter
end WeightedShifting
end
end
