import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.PatchedHeckeAlgebra
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.GaloisPoints.TorsionToGalois
import Gln.Reciprocity.RegularWeight.AutomorphicForms.GeneralLinearCohomology.Statements
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.AbstractAutomorphicData
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.Defs
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedLifting.Statement
import Gln.Reciprocity.RegularWeight.GroupTheory.Characters.Division
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.EmbeddingsAndPlaces
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.Completions
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.IntermediateStatements
import Gln.Reciprocity.RegularWeight.Lattices.IntegralStructures.StableLattice
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.AuxiliaryPrimeChoice
import Gln.Functoriality.SmallRank.AutomorphicForms.WeightCongruences.FrobeniusDensity
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.FrobeniusEigenvalues
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineBox.Statements
section

open scoped Matrix Classical NumberField
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open AutomorphyLiftingStatement hiding Pl
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (Cusp)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL IsLev)
open FramedDeformation (Trc HasRepresentativeNear TaylorWilesPrimes CyclotomicTowerGroup)
set_option linter.unusedVariables false

attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
noncomputable section
namespace NormFunctor
section gl
variable (L : Fld) [NumberField L] (m : ℕ)
abbrev LvJ : Type := ∀ w : Pl L, Subgroup (GL (Fin m) (Fv L w))
variable {L m} (l : ℕ) (J : LvJ L m)
def levelArithmeticSubgroup : Subgroup (GLq L m) := ⨅ w ∈ UnitaryTraceFormula.ovP L l, (J w).comap ((localComponentGL w).comp (rationalToAdelicGL₅ L m))
def levelAwayFromPrime : Subgroup (GLa L m) := prodGL fun w => if w ∈ UnitaryTraceFormula.ovP L l then ⊤ else J w
def arithmeticSubgroupEmbedding : levelArithmeticSubgroup l J →* GLa L m := (rationalToAdelicGL₅ L m).comp (levelArithmeticSubgroup l J).subtype
def sphX (m : ℕ) (w : Pl L) (k : ℕ) : Multiset (GLa L m) :=
  if h : (MulAction.orbit (SymplecticTransfer.IntegralGLSubgroup w (Fin m)) (UnitaryTraceFormula.tk w m k : _ ⧸ SymplecticTransfer.IntegralGLSubgroup w (Fin m))).Finite then
    h.toFinset.val.map fun c => localToAdelicGL w c.out else 0
abbrev IxS (m : ℕ) (S : Finset (Pl L)) : Type := {w : Pl L // w ∉ S} × Fin m
def sphericalHeckeMultiset (m : ℕ) (S : Finset (Pl L)) (x : IxS m S) : Multiset (GLa L m) := sphX m x.1.1 (x.2.val + 1)
structure IsHyperspecialOutsideLevel (S : Finset (Pl L)) : Prop where
  lev : IsLev J
  neat : ArithmeticGroupCohomology.IsTorsionFreeLevel (rationalToAdelicGL₅ L m) (prodGL J)
  off : ∀ w ∉ S, J w = SymplecticTransfer.IntegralGLSubgroup w (Fin m)
  ell : ∀ w ∈ UnitaryTraceFormula.ovP L l, w ∈ S
variable {l J} [Fact l.Prime] {E : Cf l}
def LatOf (ι : Ql l ≃+* ℂ) {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (GLq L m) V) {d : ℕ}
    (W : levelArithmeticSubgroup l J →* Matrix (Fin d) (Fin d) (OE E)) : Prop :=
  ∃ e : V ≃ₗ[ℂ] (Fin d → ℂ), ∀ (γ : levelArithmeticSubgroup l J) v, e (ρ γ v) = (W γ).map (fun o => ι (o : Ql l)) *ᵥ e v
def IsHeckeEigenvalueOfRep (R : Rep m (Ol l)) (w : Pl L) (k : ℕ) (c : Ql l) : Prop := ∀ P φ, TameTaylorWilesSystems.Ov w P → IsFrob L P φ →
  (Ideal.absNorm w.asIdeal : Ql l) ^ (k * (k - 1) / 2) * c = (-1) ^ k * (gen R φ⁻¹).val.charpoly.coeff (m - k)
variable [IsCMField L]
def heckeComparisonPlaces₂ (l c : ℕ) (E₀ : Fld) (L : Fld) [NumberField L] [IsCMField L] : Set (Pl L) :=
  {w | UnitarySimilitudeShimura.SplitE E₀ w ∧ ¬ l ^ (c + 1) ∣ Ideal.absNorm w.asIdeal ^ 2 - 1}
def placesOverSplitPrimes (E₀ : Fld) (L : Fld) [NumberField L] [IsCMField L] : Set (Pl L) := {w | UnitarySimilitudeShimura.SplitE E₀ w}
structure TwOf {S : Finset (Pl L)} {q n : ℕ} (Y : TaylorWilesLevelData E L m q n (GLa L m) (levelAwayFromPrime l J) (sphericalHeckeMultiset m S)) (Q : TaylorWilesPrimes q)
    (Iw : Set (Pl L)) : Prop where
  ov : ∀ i, TameTaylorWilesSystems.Ov (Y.w i) (Q.P i)
  uni : ∀ i, (Y.ϖ i : TameTaylorWilesSystems.Fv (Y.w i)) = TameTaylorWilesSystems.rc (Y.w i) (Q.P i) (Q.φ i)⁻¹
  dia : ∀ i, (Y.u i : TameTaylorWilesSystems.Fv (Y.w i)) = TameTaylorWilesSystems.rc (Y.w i) (Q.P i) (Q.τ i)
  proj : ∀ g i, Y.D.p g i = localComponentGL (Y.w i) g
  emb : ∀ g w', (∀ i, w' ≠ Y.w i) → localComponentGL w' (Y.D.j g) = 1
  inj : Function.Injective Y.inj
  rng : ∀ x, x ∈ Set.range Y.inj ↔ x.1.1 ∈ Iw ∧ ∀ i, x.1.1 ≠ Y.w i
  sph : ∀ z, (Y.sph z).1.1 = Y.w z.1 ∧ (Y.sph z).2 = z.2
structure TorsionRepOfLevel (L : Fld) (T : Finset (Ideal Zb)) (R' : Rep m (Ol l)) (𝒯 : TorsionLocalCondition l (Fin m)) {q : ℕ} (Q : TaylorWilesPrimes q) (ε : ℝ)
    {E' : Cf l} {K : ℕ} (t δ : Fin q × Fin m → Trc E' K) (ρ : G → Matrix (Fin m) (Fin m) (Trc E' K)) : Prop where
  hom : IsHom (Gal L) ρ
  one : ρ 1 = 1
  sm : Sm (Gal L) ρ
  unr : ∀ P : Ideal Zb, P.IsMaximal → GreenbergWilesCohomology.Out (kp L) T P → (∀ i, ¬ Same L (Q.P i) P) → ∀ g ∈ Ine P ⊓ Gal L, ρ g = 1
  near : ∀ g ∈ Gal L, ∀ i j, HasRepresentativeNear ε (ρ g i j) ((gen R' g).val i j)
  frob : ∀ i, (ρ (Q.φ i)⁻¹).charpoly = ∏ s, (Polynomial.X - Polynomial.C (t (i, s)))
  tame : ∀ i (j : ℕ), (ρ (Q.τ i) * ρ (Q.φ i)⁻¹ ^ j).trace = ∑ s, δ (i, s) * t (i, s) ^ j
  box : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → 𝒯 L P E' K ρ
def torBox (l : ℕ) [Fact l.Prime] (m : ℕ) (lo hi : ℤ) : TorsionLocalCondition l (Fin m) := fun k P E' K ρ =>
  ∃ (κ : Type) (_ : Fintype κ) (n : κ → ℕ) (σ : ∀ j, Rep (n j) (Ol l)) (D : Set G), D ⊆ AutomorphyLiftingStatement.loc k P ∧
    (AutomorphyLiftingStatement.loc k P : Set G) ⊆ closure D ∧ (∀ j, AutomorphyLifting.X.IsCrystallineWeightsIn (n j) lo hi k P (σ j)) ∧
    ∀ c : G →₀ ℤ_[l], (∀ g ∈ c.support, g ∈ D) → (∀ j, (c.sum fun g a => a • (gen (σ j) g).val) = 0) →
      ∀ ρ' : G → Matrix (Fin m) (Fin m) (OE E'), (∀ g ∈ D, (ρ' g).map (mkT E' K) = ρ g) →
        FramedDeformation.CrystallineBox.Small K (c.sum fun g a => a • (ρ' g).map ((↑) : OE E' → Ql l))
def IsPrincipalCongruenceLevel (l : ℕ) (J : LvJ L m) : Prop :=
  ∃ k : Pl L → ℕ, (∀ w, k (UnitaryLift.cP w) = k w) ∧ ∀ w ∉ UnitaryTraceFormula.ovP L l, J w = UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w m (k w)
structure AdmissibleFieldData (l m : ℕ) (L E₀ : Fld) [NumberField L] [IsCMField L] (S : Finset (Pl L)) : Prop where
  fd : Fd L
  bl : UnitaryTraceFormula.IsLargeBaseField L E₀ (2 * m) l
  real : ∃ k₀ : Fld, k₀ ≤ kp L ∧ Module.finrank ℚ k₀ = 2 ∧ ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal k₀
  split : ∀ w ∈ S, UnitarySimilitudeShimura.SplitE E₀ w ∧ UnitaryLift.cP w ∈ S
def DegreeShiftingLevel {S : Finset (Pl L)} {d q n : ℕ} (W : levelArithmeticSubgroup l J →* Matrix (Fin d) (Fin d) (OE E)) (θ' : IxS m S → OE E)
    (T : Finset (Ideal Zb)) (𝒯 : TorsionLocalCondition l (Fin m)) (R' : Rep m (Ol l)) (N₁ cg : ℕ) (ε' : ℝ → ℝ) (Kf : ℝ → ℕ → ℕ)
    (Cw : Set (Pl L)) (b : ℕ) (Q : TaylorWilesPrimes q) (Y : TaylorWilesLevelData E L m q n (GLa L m) (levelAwayFromPrime l J) (sphericalHeckeMultiset m S)) {s : ℕ} (g : MvPolynomial Y.I (OE E))
    (𝔍 : Fin (s + 1) → Ideal Y.T₁) : Prop :=
  ‖(l : Ql l)‖ ^ cg ≤ ‖((aeval (θ' ∘ Y.inj) g : OE E) : Ql l)‖ ∧
    (∀ f ∈ (Ideal.span {rename Sum.inl g} * ∏ i, 𝔍 i) ^ N₁, ∀ j, AnnihilatesLatticeCohomology Y.a₁ (arithmeticSubgroupEmbedding l J) W (IntegersModPrimePow E b) j f) ∧
    ∀ (i : Fin (s + 1)) (ε : ℝ) (K K' : ℕ) (E' : Cf l) (hE : E ≤ E') (x : Y.T₁ →+* Trc E' K)
      (t δ : Fin q × Fin m → OE E'), 0 < ε → Kf ε K' ≤ K → K ≤ b → FiniteDimensional ℚ_[l] E' →
      𝔍 i ≤ RingHom.ker x → (∀ o, x (C o) = mkT E' K (incO hE o)) → (∀ z, IsUnit (t z)) →
      (∀ z, x (X (Sum.inr (Sum.inl z))) = mkT E' K (δ z)) →
      (∀ z : Fin q × Fin m, x (X (Sum.inr (Sum.inr z))) = mkT E' K (∏ a ∈ TameTaylorWilesSystems.firstS m (z.2.val + 1), t (z.1, a))) →
      (∀ a, HasRepresentativeNear (ε' ε) (x (X (Sum.inl a))) (θ' (Y.inj a))) → (∀ z, ‖(δ z : Ql l) - 1‖ ≤ ε' ε) →
      (∀ z : Fin q × Fin m, ‖((elementarySymmetricValue (fun a => t (z.1, a)) (z.2.val + 1) : OE E') : Ql l) - θ' (Y.sph z)‖ ≤ ε' ε) →
      ∃ ρ : G → Matrix (Fin m) (Fin m) (Trc E' K'),
        TorsionRepOfLevel L T R' 𝒯 Q ε (fun z => mkT E' K' (t z)) (fun z => mkT E' K' (δ z)) ρ ∧
        ∀ a P φ, (Y.inj a).1.1 ∈ Cw → (Y.inj a).2.val = 0 → TameTaylorWilesSystems.Ov (Y.inj a).1.1 P → IsFrob L P φ → Cmn (x (X (Sum.inl a))) (ρ φ⁻¹).trace
def DegreeShiftingLocalGlobal₂ (ι : Ql l ≃+* ℂ) (wt : (L →+* ℂ) → Fin m → ℤ) (J : LvJ L m) (S : Finset (Pl L)) (E₀ : Fld)
    (𝒯 : TorsionLocalCondition l (Fin m)) (R' : Rep m (Ol l)) : Prop :=
  ∀ (M : Fld) (u : ℕ) (h : Fin u → G) (δ₀ : ℝ), FiniteDimensional ℚ M → GalOver (kp L) M → L ≤ M →
  (∀ g ∈ Gal M, ∀ i j, ‖((gen R' g).val - 1) i j‖ < 1) → (∀ i, h i ∈ CyclotomicTowerGroup l L) → 0 < δ₀ →
  ∃ (E₂ : Cf l) (h' : Fin u → G) (Kn : ℕ → Fld) (c₀ : ℕ), FiniteDimensional ℚ_[l] E₂ ∧
    (∀ i, h' i ∈ CyclotomicTowerGroup l L ∧ (h i)⁻¹ * h' i ∈ Gal M) ∧ (∀ n, FiniteDimensional ℚ (Kn n)) ∧
    (∀ n, ∀ g ∈ Gal L, ∀ g' ∈ Gal L, g * g' * g⁻¹ * g'⁻¹ ∈ Gal (Kn n)) ∧
  ∀ c ≥ c₀, ∀ E : Cf l, E₂ ≤ E → FiniteDimensional ℚ_[l] E → (∀ g ∈ Gal L, ∀ i j, (gen R' g).val i j ∈ OE E) →
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (ρC : Representation ℂ (GLq L m) V) (d : ℕ)
    (W : levelArithmeticSubgroup l J →* Matrix (Fin d) (Fin d) (OE E)) (θ' : IxS m S → OE E) (T : Finset (Ideal Zb)) (q : ℕ) (ιq : Fin q → Fin u),
    AutomorphicCohomology.IsWt wt ρC → LatOf ι ρC W → (∀ x, IsHeckeEigenvalueOfRep R' x.1.1 (x.2.val + 1) (θ' x)) →
    (∀ w P, TameTaylorWilesSystems.Ov w P → (GreenbergWilesCohomology.Out (kp L) T P ↔ w ∉ S)) →
  ∃ (s N₁ cg : ℕ) (ε' : ℝ → ℝ) (Kf : ℝ → ℕ → ℕ), (∀ ε > 0, 0 < ε' ε) ∧
  ∀ (n b : ℕ) (Q : TaylorWilesPrimes q) (Y : TaylorWilesLevelData E L m q n (GLa L m) (levelAwayFromPrime l J) (sphericalHeckeMultiset m S)), b ≤ n → Q.Ok l n (kp L) L T →
    (∀ i, Dec (Q.P i) ≤ Gal L ∧ (h' (ιq i))⁻¹ * Q.φ i ∈ Gal M ⊓ Gal (Kn n) ∧ δ₀ ≤ ‖(gen R' (Q.φ i)).val.charpoly.discr‖) →
    TwOf Y Q (placesOverSplitPrimes E₀ L) →
  ∃ (g : MvPolynomial Y.I (OE E)) (𝔍 : Fin (s + 1) → Ideal Y.T₁), DegreeShiftingLevel W θ' T 𝒯 R' N₁ cg ε' Kf (heckeComparisonPlaces₂ l c E₀ L) b Q Y g 𝔍
end gl

def AllG (Φ : ∀ (L : Fld) [NumberField L] [IsCMField L] (m l : ℕ) [Fact l.Prime], (Ql l ≃+* ℂ) → Prop) : Prop :=
  ∀ (L : Fld) [NumberField L] [IsCMField L] (m l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ), 0 < m → Φ L m l ι
def TopFin : Prop := AllG fun L _ _ m l _ ι => ∀ (J : LvJ L m) S (E : Cf l) (d : ℕ)
  (W : levelArithmeticSubgroup l J →* Matrix (Fin d) (Fin d) (OE E)) (K' : Subgroup (GLa L m)), IsHyperspecialOutsideLevel l J S → FiniteDimensional ℚ_[l] E →
  K' ≤ levelAwayFromPrime l J → (∃ J', IsLev J' ∧ levelAwayFromPrime l J' ≤ K') → FinAt E (arithmeticSubgroupEmbedding l J) W K' (Fintype.card (AutomorphicRepresentationsGL.CP L) * m ^ 2 - 1)
def TorsionSystemsToEigenclasses : Prop := AllG fun L _ _ m l _ ι => ∀ (J : LvJ L m) S (E : Cf l) (d : ℕ)
  (W : levelArithmeticSubgroup l J →* Matrix (Fin d) (Fin d) (OE E)) (V : Type) [AddCommGroup V] [Module ℂ V] (ρC : Representation ℂ (GLq L m) V)
  (a₀ : (Level.triv (OE E) (levelAwayFromPrime l J)).Act (MvPolynomial (IxS m S) (OE E)))
  (aC : (Level.triv ℂ (prodGL J)).Act (MvPolynomial (IxS m S) ℂ)) (θ : IxS m S → Ql l) (j : ℕ), IsHyperspecialOutsideLevel l J S →
  FiniteDimensional ℚ_[l] E → LatOf ι ρC W → IsSys a₀ (sphericalHeckeMultiset m S) → IsSys aC (sphericalHeckeMultiset m S) →
  ((∀ f, (∀ r, AnnihilatesLatticeCohomology a₀ (arithmeticSubgroupEmbedding l J) W (IntegersModMaximalPow E r) j f) → aeval θ f = 0) ↔
    ∃ x : AutomorphicCohomology.coefficientCohomology aC ρC (rationalToAdelicGL₅ L m) j, x ≠ 0 ∧
      ∀ i, (X i : MvPolynomial (IxS m S) ℂ) • x = (C (ι (θ i)) : MvPolynomial (IxS m S) ℂ) • x)
def DegreeShiftingLocalGlobal : Prop := ∀ m A : ℕ, ∃ lo hi : ℤ, lo ≤ hi ∧ ∀ (L : Fld) [NumberField L] [IsCMField L] (l : ℕ) [Fact l.Prime]
  (ι : Ql l ≃+* ℂ) (wt : (L →+* ℂ) → Fin m → ℤ) (J : LvJ L m) (S : Finset (Pl L)) (E₀ : Fld) (R' : Rep m (Ol l))
  (π' : Cusp L (Fin m)), 1 < m → (∀ z : Qb, z ^ l = 1 → z ∈ L) → (∀ τ i, |wt τ i| ≤ A) → AdmissibleFieldData l m L E₀ S → IsHyperspecialOutsideLevel l J S →
  (∀ w ∈ UnitaryTraceFormula.ovP L l, J w = SymplecticTransfer.IntegralGLSubgroup w (Fin m)) → π'.Wt wt → IsUnitaryConjSelfDual π' → IsAttachedHalfExponent π' ι (hf m) R' →
  Submodule.span (Ql l) ((fun g => (gen R' g).val) '' CyclotomicTowerGroup l L) = ⊤ →
  IsPrincipalCongruenceLevel l J → (∀ w, ∃ y : (π'.loc w).Y, y ≠ 0 ∧ ∀ z ∈ J w, (π'.loc w).π z y = y) →
  (∀ w ∉ S, ∀ P, TameTaylorWilesSystems.Ov w P → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι L P R' (UnitaryTraceFormula.NormalizedHeckePolynomial m w (AutomorphicTensorProduct.sat (π'.loc w)))) → DegreeShiftingLocalGlobal₂ ι wt J S E₀ (torBox l m lo hi) R'
def GalAe : Prop := AllG fun L _ _ m l _ ι => ∀ π : Cusp L (Fin m), π.IsRegularAlgebraic →
  ∃ r : Rep m (Ol l), AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal L) (gen r) ∧ IsAttachedHalfExponent π ι (hf m) r
end NormFunctor
end
end
section

open scoped Matrix Classical NumberField Pointwise
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open AutomorphyLiftingStatement hiding Pl
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (Cusp)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL IsLev)
open FramedDeformation (Trc HasRepresentativeNear TaylorWilesPrimes CyclotomicTowerGroup BlockMatrix₃ GlobalLiftingData BlockLocalCondition OPt)
set_option linter.unusedVariables false

noncomputable section
namespace NormFunctor
variable {l : ℕ} [Fact l.Prime] {m : ℕ}
def bothBlocksCondition (𝒯 : TorsionLocalCondition l (Fin m)) : TorsionLocalCondition l (Fin m ⊕ Fin m) := fun k P E' K r =>
  𝒯 k P E' K (fun g => (r g).toBlocks₁₁) ∧ 𝒯 k P E' K fun g => (r g).toBlocks₂₂
def TrT (𝒯 : TorsionLocalCondition l (Fin m)) : Prop := ∀ (k : Fld) (γ : G) (P : Ideal Zb) (E' : Cf l) (K : ℕ)
  (B C : Matrix (Fin m) (Fin m) (Trc E' K)) (ρ ρ₂ : G → Matrix (Fin m) (Fin m) (Trc E' K)), FiniteDimensional ℚ k →
  (∀ g, g ∈ Gal k ↔ γ * g * γ⁻¹ ∈ Gal k) → B * C = 1 → (∀ g ∈ AutomorphyLiftingStatement.loc k P, ρ₂ g = C * ρ (γ * g * γ⁻¹) * B) →
  𝒯 k (γ • P) E' K ρ → 𝒯 k P E' K ρ₂
section
variable {L : Fld} [NumberField L]
def HasLocalFixedVectors (π : Cusp L (Fin m)) (J : LvJ L m) : Prop :=
  ∀ w, ∃ y : (π.loc w).Y, y ≠ 0 ∧ ∀ z ∈ J w, (π.loc w).π z y = y
structure SeedAt (ι : Ql l ≃+* ℂ) (wt : (L →+* ℂ) → Fin m → ℤ) (π' : Cusp L (Fin m)) (J : LvJ L m) (S : Finset (Pl L))
    (R' : Rep m (Ol l)) : Prop where
  wt : π'.Wt wt
  good : IsHyperspecialOutsideLevel l J S
  fix : HasLocalFixedVectors π' J
  rep : IsRep (Gal L) R'
  mat : ∀ w ∉ S, ∀ P, TameTaylorWilesSystems.Ov w P → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι L P R' (UnitaryTraceFormula.NormalizedHeckePolynomial m w (AutomorphicTensorProduct.sat (π'.loc w)))
variable [IsCMField L]
def frobS (L : Fld) (A : Set (Pl L)) : Set G := {g | ∃ w ∈ A, ∃ P, TameTaylorWilesSystems.Ov w P ∧ IsFrob L P g⁻¹}
structure IsCyclotomicCongruenceField (l m c : ℕ) [Fact l.Prime] (L E₀ L₁ : Fld) [NumberField L] [IsCMField L] : Prop where
  fin : FiniteDimensional ℚ L₁
  norm : GalOver L L₁
  inf : CyclotomicTowerGroup l L ≤ Gal L₁
  three : ∀ γ ∈ Gal L, ∃ σ ∈ Gal L, σ ∉ Gal L₁ ∧ σ * γ ∉ Gal L₁
  den : ∀ Z : Set (Pl L), Z.Finite → (Gal L : Set G) \ Gal L₁ ⊆ closure (frobS L (heckeComparisonPlaces₂ l c E₀ L \ Z))
  div : ∀ A B : Rep m (Ol l), IsRep (Gal L) A → IsRep (Gal L) B → AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal L) (gen A) → AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal L) (gen B) →
    (∀ᶠ w in cofinite, w ∈ heckeComparisonPlaces₂ l c E₀ L → ∀ P φ, TameTaylorWilesSystems.Ov w P → IsFrob L P φ → (gen A φ⁻¹).val.trace = (gen B φ⁻¹).val.trace) →
    Iso (Gal L) (gen A) (gen B)
end

namespace C
def SysEx : Prop := AllG fun L _ _ m l _ ι => ∀ (J : LvJ L m) S, IsHyperspecialOutsideLevel l J S →
  (∀ (A : Type) [CommRing A], ∃ a : (Level.triv A (levelAwayFromPrime l J)).Act (MvPolynomial (IxS m S) A), IsSys a (sphericalHeckeMultiset m S)) ∧
  ∃ a : (Level.triv ℂ (prodGL J)).Act (MvPolynomial (IxS m S) ℂ), IsSys a (sphericalHeckeMultiset m S) ∧
    ∀ x : IxS m S, AutomorphicCohomology.ActsAsSphericalHeckeOperator a x.1.1 (x.2.val + 1) (X x)
def TLevEx : Prop := AllG fun L _ _ m l _ ι => ∀ (J : LvJ L m) S (E : Cf l) (q n : ℕ) (Q : TaylorWilesPrimes q) (T : Finset (Ideal Zb))
  (Iw : Set (Pl L)), Fd L → IsHyperspecialOutsideLevel l J S → Q.Ok l n (kp L) L T → (∀ w P, TameTaylorWilesSystems.Ov w P → (GreenbergWilesCohomology.Out (kp L) T P ↔ w ∉ S)) →
  ∃ Y : TaylorWilesLevelData E L m q n (GLa L m) (levelAwayFromPrime l J) (sphericalHeckeMultiset m S), TwOf Y Q Iw ∧
    (∃ J', IsLev J' ∧ levelAwayFromPrime l J' ≤ Y.D.lev (IwQ Y.w m)) ∧
    ∀ i, l ^ n ∣ Ideal.absNorm (Y.w i).asIdeal - 1 ∧ IsFrob L (Q.P i) (Q.φ i) ∧
      Ideal.absNorm (UnitaryLift.cP (Y.w i)).asIdeal = Ideal.absNorm (Y.w i).asIdeal
def LatEx : Prop := AllG fun L _ _ m l _ ι => ∀ wt : (L →+* ℂ) → Fin m → ℤ, (∀ τ, Antitone (wt τ)) →
  ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (ρC : Representation ℂ (GLq L m) V) (E₁ : Cf l), AutomorphicCohomology.IsWt wt ρC ∧
    FiniteDimensional ℚ_[l] E₁ ∧ ∀ E : Cf l, E₁ ≤ E → FiniteDimensional ℚ_[l] E → ∀ J : LvJ L m, IsLev J →
      ∃ (d : ℕ) (W : levelArithmeticSubgroup l J →* Matrix (Fin d) (Fin d) (OE E)), LatOf ι ρC W
def PsiEx : Prop := WeightedShifting.TraceEqOfEqOffCharacterKernel → AllG fun L _ _ m l _ ι => ∀ E₀ : Fld, ImaginaryQuadratic E₀ → E₀ ≤ L → ∃ c₁, ∀ c ≥ c₁, ∃ L₁, IsCyclotomicCongruenceField l m c L E₀ L₁
def EigenclassOfCuspForm : Prop := AutomorphicCohomology.A2i → AllG fun L _ _ m l _ ι => ∀ wt (π' : Cusp L (Fin m)) (J : LvJ L m) S (R' : Rep m (Ol l)) (E : Cf l)
  (V : Type) [AddCommGroup V] [Module ℂ V] (ρC : Representation ℂ (GLq L m) V)
  (aC : (Level.triv ℂ (prodGL J)).Act (MvPolynomial (IxS m S) ℂ)), SeedAt ι wt π' J S R' → AutomorphicCohomology.IsWt wt ρC →
  (∀ x : IxS m S, AutomorphicCohomology.ActsAsSphericalHeckeOperator aC x.1.1 (x.2.val + 1) (X x)) → (∀ g ∈ Gal L, ∀ i j, (gen R' g).val i j ∈ OE E) →
  ∃ θ' : IxS m S → OE E, (∀ x, IsHeckeEigenvalueOfRep R' x.1.1 (x.2.val + 1) (θ' x)) ∧ ∃ (j : ℕ) (x : AutomorphicCohomology.coefficientCohomology aC ρC (rationalToAdelicGL₅ L m) j), x ≠ 0 ∧
    ∀ i, (X i : MvPolynomial (IxS m S) ℂ) • x = (C (ι (θ' i)) : MvPolynomial (IxS m S) ℂ) • x
def IrreducibleEigenclassIsCuspidal : Prop := AutomorphicCohomology.A2o → GalAe → AllG fun L _ _ m l _ ι => ∀ wt (J : LvJ L m) S (R₀ : Rep m (Ol l)) (E₀ L₁ : Fld) (c : ℕ)
  (V : Type) [AddCommGroup V] [Module ℂ V] (ρC : Representation ℂ (GLq L m) V)
  (aC : (Level.triv ℂ (prodGL J)).Act (MvPolynomial (IxS m S) ℂ)) (θ : IxS m S → Ql l) (j : ℕ)
  (x : AutomorphicCohomology.coefficientCohomology aC ρC (rationalToAdelicGL₅ L m) j), IsHyperspecialOutsideLevel l J S → AutomorphicCohomology.IsWt wt ρC → (∀ x : IxS m S, AutomorphicCohomology.ActsAsSphericalHeckeOperator aC x.1.1 (x.2.val + 1) (X x)) →
  IsCyclotomicCongruenceField l m c L E₀ L₁ → IsRep (Gal L) R₀ → Irr (Gal L) (gen R₀) → x ≠ 0 →
  (∀ i, (X i : MvPolynomial (IxS m S) ℂ) • x = (C (ι (θ i)) : MvPolynomial (IxS m S) ℂ) • x) →
  (∀ w ∈ heckeComparisonPlaces₂ l c E₀ L, w ∉ S → ∀ P φ, TameTaylorWilesSystems.Ov w P → IsFrob L P φ →
    ∃ (i : IxS m S) (P' : Ideal Zb), i.2.val = 0 ∧ TameTaylorWilesSystems.Ov i.1.1 P' ∧ IsFrob L P' φ ∧ (gen R₀ φ⁻¹).val.trace = θ i) →
  (AutomorphicCohomology.cohomologyBottomDegree L m ≤ j ∧ j ≤ AutomorphicCohomology.cohomologyBottomDegree L m + AutomorphicCohomology.lz L m) ∧ ∃ π : Cusp L (Fin m), π.Wt wt ∧ HasLocalFixedVectors π J ∧ IsAttachedHalfExponent π ι (hf m) R₀
def GrInd : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m q n : ℕ) (D : GlobalLiftingData l E m) (R' : Rep m (Ol l)) (𝒯 : TorsionLocalCondition l (Fin m))
  (Q : TaylorWilesPrimes q) (ε : ℝ) (E' : Cf l) (hE : E ≤ E') (K : ℕ) (t δ : Fin q × Fin m → Trc E' K)
  (ρ : G → Matrix (Fin m) (Fin m) (Trc E' K)), D.Ok → ¬ D.pol → D.F = kp D.L → Q.Ok l n D.F D.L D.T → TrT 𝒯 →
  (∀ g ∈ Gal D.L, (D.R' g).toBlocks₁₁.map ((↑) : OE E → Ql l) = (gen R' g).val) → TorsionRepOfLevel D.L D.T R' 𝒯 Q ε t δ ρ →
  ∃ r, TorsionPointOfLevel D (bothBlocksCondition 𝒯) Q ε hE t δ r ∧ ∀ g ∈ Gal D.L, (r g).toBlocks₁₁ = ρ g
def CrystallineBoxClosure : Prop := FramedDeformation.CrystallineBox.AlgBox → FramedDeformation.T.BoxLaw → ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (lo hi lo' hi' : ℤ), lo ≤ hi → lo' ≤ lo → hi ≤ hi' →
  TrT (torBox l m lo hi) ∧ ((FramedDeformation.crystallineBoxCondition l m lo' hi').up2).Inv False ∧ ∀ (F L : Fld) (a : G → Ql l), FiniteDimensional ℚ L → F ≤ L →
    LimitClosureCondition (bothBlocksCondition (torBox l m lo hi)) (FramedDeformation.crystallineBoxCondition l m lo' hi').up2 False F L a
def GalStep : Prop := GrInd → GalOf → ∀ (L : Fld) [NumberField L] [IsCMField L] (m l : ℕ) [Fact l.Prime] (E : Cf l)
  (D : GlobalLiftingData l E m) (R' : Rep m (Ol l)) (𝒯 : TorsionLocalCondition l (Fin m)) (C₀ : BlockLocalCondition l m) (J : LvJ L m) (S : Finset (Pl L)) (d q s N₁ cg : ℕ)
  (W : levelArithmeticSubgroup l J →* Matrix (Fin d) (Fin d) (OE E)) (θ' : IxS m S → OE E) (ε' : ℝ → ℝ) (Kf : ℝ → ℕ → ℕ) (b : ℕ → ℕ)
  (Q : ℕ → TaylorWilesPrimes q) (Y : ∀ n, TaylorWilesLevelData E L m q n (GLa L m) (levelAwayFromPrime l J) (sphericalHeckeMultiset m S)) (g : ∀ n, MvPolynomial (Y n).I (OE E))
  (𝔍 : ∀ n, Fin (s + 1) → Ideal (Y n).T₁) (Iw Cw : Set (Pl L)) (U : Ultrafilter ℕ) (δ₀ : ℝ) (y' : (∀ n, (Y n).PP) →+* OE E)
  (Dn : ℕ → Set G) (ix : ∀ n, G → (Y n).PP),
  D.Ok → ¬ D.pol → D.L = L → D.F = kp L → (∀ g ∈ Gal L, (D.R' g).toBlocks₁₁.map ((↑) : OE E → Ql l) = (gen R' g).val) →
  TrT 𝒯 → LimitClosureCondition (bothBlocksCondition 𝒯) C₀ False D.F D.L (fun g => D.a g) →
  (∀ y : Pt D.R₀, y ∈ V D.R₀ D.J ↔ ∀ P : D.T, (l : Zb) ∈ P.1 → C₀ D.L P.1 fun g => (D.ρ (Sum.inl P) g).map y) →
  (U : Filter ℕ) ≤ atTop → Tendsto b atTop atTop → (∀ ε > 0, 0 < ε' ε) → 0 < δ₀ → (∀ x, IsHeckeEigenvalueOfRep R' x.1.1 (x.2.val + 1) (θ' x)) →
  (∀ n, (Q n).Ok l n D.F D.L D.T ∧ TwOf (Y n) (Q n) Iw ∧ DegreeShiftingLevel W θ' D.T 𝒯 R' N₁ cg ε' Kf Cw (b n) (Q n) (Y n) (g n) (𝔍 n) ∧
    ∀ i, l ^ n ∣ Ideal.absNorm ((Y n).w i).asIdeal - 1 ∧ IsFrob L ((Q n).P i) ((Q n).φ i) ∧
      δ₀ ≤ ‖(gen R' ((Q n).φ i)).val.charpoly.discr‖) →
  (∀ f, Tendsto (fun n => ((aeval θ' ((Y n).β (f n)) : OE E) : Ql l)) (U : Filter ℕ) (nhds (y' f : Ql l))) →
  (∀ n, ∀ γ ∈ Dn n, ∃ a P, ix n γ = X (Sum.inl a) ∧ ((Y n).inj a).1.1 ∈ Cw ∧ ((Y n).inj a).2.val = 0 ∧ TameTaylorWilesSystems.Ov ((Y n).inj a).1.1 P ∧ IsFrob L P γ⁻¹) →
  (∀ n, Nonempty (Y n).I) →
  ∀ ε > (0 : ℝ), ∃ ε₁ > (0 : ℝ), ∀ z : (∀ n, (Y n).PP) →+* Ql l, (∀ o : OE E, z (constantLevelPolyPiHom Y (MvPowerSeries.C o)) = o) →
    (∀ f, y' f = 0 → ‖z f‖ ≤ ε₁) → z (fun n => (Y n).up (g n)) ≠ 0 ∧ ∀ i, TorPt Y U (fun n => 𝔍 n i) z →
      FramedDeformation.GalPt D U (fun _ : Fin 1 => 1) Q Dn ε (fun i _ => z (constantLevelPolyPiHom Y (etaVariable E i))) fun γ => z fun n => ix n (γ n)
def POneC : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (ι : Ql l ≃+* ℂ) (L : Fld) (B : Finset ℕ) (a : G → Ql l)
  (r r' : G → BlockMatrix₃ m (Ql l)) (R R' : Rep m (Ol l)) (C₀ : BlockLocalCondition l m) (𝒯 : TorsionLocalCondition l (Fin m)) (tp : Fld → ℕ) (Y Z E₀ : Fld)
  (Φ : ∀ (L' : Fld) [NumberField L'], Cusp L' (Fin m) → Prop),
  FramedDeformation.Pair False L B a r r' → FramedDeformation.InertiallyConjugateAwayFromEll L B r r' → FramedDeformation.Ext L r R → FramedDeformation.Ext L r' R' → IsRep (Gal L) R → C₀.Inv False →
  FramedDeformation.LocalConditionAtPrime False L a r r' C₀ tp → (∀ L', FieldTower₃ L L' → Fd L' → tp L' ≤ Module.finrank ℚ (kp L') * (m * (m - 1))) →
  FiniteDimensional ℚ Y → GalOver (kp L) Y → FiniteDimensional ℚ Z → ImaginaryQuadratic E₀ → E₀ ≤ L → TrT 𝒯 →
  (∀ L', FieldTower₃ L L' → Fd L' → LimitClosureCondition (bothBlocksCondition 𝒯) C₀ False (kp L') L' a) →
  (∀ (L' : Fld) [NumberField L'] [IsCMField L'], FieldTower₃ L L' → Fd L' →
    Submodule.span (Ql l) ((fun g => (gen R' g).val) '' CyclotomicTowerGroup l L') = ⊤ → LinearlyDisjointFromGalois (kp L) (kp L') Y →
    (∀ P : Ideal Zb, P.IsMaximal → ¬ Off B P → AutomorphyLiftingStatement.loc (kp L') P ≤ Gal L' ⊓ Gal Z) →
    ∃ wt π' J S, SeedAt ι wt π' J S R' ∧ (∀ w P, TameTaylorWilesSystems.Ov w P → (Off B P ↔ w ∉ S)) ∧ DegreeShiftingLocalGlobal₂ ι wt J S E₀ 𝒯 R' ∧
      ∀ π : Cusp L' (Fin m), π.Wt wt → HasLocalFixedVectors π J → Φ L' π) →
  ∃ (L' : Fld) (_ : NumberField L') (π : Cusp L' (Fin m)), FieldTower₃ L L' ∧ Fd L' ∧ LinearlyDisjointFromGalois (kp L) (kp L') Y ∧
    IsAttachedHalfExponent π ι (hf m) R ∧ Φ L' π
end C
end NormFunctor
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField
open ArithmeticGroupCohomology (GLq rationalToAdelicGL₅ localComponentGL IsLev)

noncomputable section
namespace NormFunctor.LatticeIntegralityEvaluation
variable {L : Fld} [NumberField L] [IsCMField L] {m l : ℕ} [Fact l.Prime]

theorem integ {J : LvJ L m} (hJ : IsLev J) (γ : levelArithmeticSubgroup l J) (σ : L →+* Ql l) :
    (∀ i j, ‖σ (γ.1.val i j)‖ ≤ 1) ∧ ‖σ γ.1.val.det‖ = 1 := by
  obtain ⟨pl, ext, -, h2, h3, h4⟩ := (DefiniteUnitaryGroup.tEmb L).1 l
  set w := pl σ
  have hw : w ∈ UnitaryTraceFormula.ovP L l := (h4 w).2 ⟨σ, rfl⟩
  have key : ∀ g : GLq L m, g ∈ levelArithmeticSubgroup l J → (localComponentGL w (rationalToAdelicGL₅ L m g)) ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin m) := by
    intro g hg
    have := Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 hg w) hw
    exact (hJ.1 w).2 this
  have tr : ∀ x : L, ‖σ x‖ ≤ 1 ↔ ‖(algebraMap L (AdelicSymplecticBasics.Fv L w) x)‖ ≤ 1 := by
    intro x
    rw [← h2 σ x, ← h3, WeilDeligneTheory.F.nle]
  have ent : ∀ g : GLq L m, g ∈ levelArithmeticSubgroup l J → ∀ i j, ‖σ (g.val i j)‖ ≤ 1 := by
    intro g hg i j
    rw [tr]
    exact (SymplecticTransfer.mem_integralGLSubgroup.1 (key g hg)).1 i j
  have dt : ∀ g : GLq L m, g ∈ levelArithmeticSubgroup l J → ‖σ g.val.det‖ ≤ 1 := by
    intro g hg
    rw [tr]
    have := SymplecticTransfer.norm_det_integralGLSubgroup (key g hg)
    have e : (localComponentGL w (rationalToAdelicGL₅ L m g)).val = g.val.map (algebraMap L (AdelicSymplecticBasics.Fv L w)) := rfl
    rw [e, show (g.val).map (algebraMap L (AdelicSymplecticBasics.Fv L w)) = (algebraMap L (AdelicSymplecticBasics.Fv L w)).mapMatrix g.val from rfl,
      ← RingHom.map_det] at this
    exact this.le
  refine ⟨ent γ.1 γ.2, le_antisymm (dt γ.1 γ.2) ?_⟩
  have h1 := dt _ (inv_mem γ.2)
  have e : σ γ.1.val.det * σ (γ.1⁻¹).val.det = 1 := by
    rw [← map_mul, ← Matrix.det_mul, Units.mul_inv, Matrix.det_one, map_one]
  have := congrArg norm e
  rw [norm_mul, norm_one] at this
  nlinarith [norm_nonneg (σ γ.1.val.det), norm_nonneg (σ (γ.1⁻¹).val.det)]

theorem eval_mem_and_norm_le_sum_coeff {σ K : Type} [NormedField K] (F : Subfield K) (f : MvPolynomial σ K) (x : σ → K)
    (hc : ∀ d, f.coeff d ∈ F) (hx : ∀ i, x i ∈ F ∧ ‖x i‖ ≤ 1) :
    MvPolynomial.eval x f ∈ F ∧ ‖MvPolynomial.eval x f‖ ≤ ∑ d ∈ f.support, ‖f.coeff d‖ := by
  rw [CompatibilityTheory.MvPolynomial.eval_eq]
  refine ⟨sum_mem fun d _ => mul_mem (hc d) (prod_mem fun i _ => pow_mem (hx i).1 _), ?_⟩
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => ?_)
  rw [norm_mul]
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  refine (Finset.norm_prod_le _ _).trans (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => ?_)
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (hx i).2
end NormFunctor.LatticeIntegralityEvaluation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField
open ArithmeticGroupCohomology (GLq rationalToAdelicGL₅ localComponentGL IsLev)

set_option linter.unusedSectionVars false
noncomputable section
namespace NormFunctor.RationalModelExistence
variable {L : Fld} [NumberField L] [IsCMField L] {m l : ℕ} [Fact l.Prime]

theorem exists_model_of_antitone_weight (wt : (L →+* ℂ) → Fin m → ℤ) (h : ∀ τ, Antitone (wt τ)) : ∃ w : AutomorphicCohomology.GeneralLinearWeight L m, w.a = wt := by
  choose d ξ hξ using fun i : AutomorphicRepresentationsGL.CP L => DefiniteUnitaryGroup.tHW m (wt (AutomorphicRepresentationsGL.coE i)) (h _)
  choose d' ξ' hξ' using fun i : AutomorphicRepresentationsGL.CP L => DefiniteUnitaryGroup.tHW m (wt (ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i))) (h _)
  exact ⟨⟨wt, h, d, d', ξ, ξ', hξ, hξ'⟩, rfl⟩

theorem fldEx (ι : Ql l ≃+* ℂ) (C : Finset ℂ) : ∃ E₁ : Cf l, FiniteDimensional ℚ_[l] E₁ ∧ (∀ c ∈ C, ι.symm c ∈ E₁) ∧
    ∀ (τ : L →+* ℂ) (x : L), ι.symm (τ x) ∈ E₁ := by
  let b := Module.finBasis ℚ L
  let T : Finset (Ql l) := Finset.univ.image fun p : (L →+* ℂ) × Fin (Module.finrank ℚ L) => ι.symm (p.1 (b p.2))
  let U : Finset (Ql l) := C.image ι.symm ∪ T
  refine ⟨IntermediateField.adjoin ℚ_[l] (U : Set (Ql l)), ?_, fun c hc => ?_, fun τ x => ?_⟩
  · exact IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  · exact IntermediateField.subset_adjoin _ _ (Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hc)))
  · have e : ι.symm (τ x) = ∑ i, ((b.repr x i : ℚ) : Ql l) * ι.symm (τ (b i)) := by
      conv_lhs => rw [← b.sum_repr x]
      simp [map_sum, Rat.smul_def, map_mul, map_ratCast]
    rw [e]
    refine sum_mem fun i _ => mul_mem (SubfieldClass.ratCast_mem _ _) (IntermediateField.subset_adjoin _ _ ?_)
    exact Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_image.2 ⟨(τ, i), Finset.mem_univ _, rfl⟩))

theorem entries_mem_and_norm_le {δ : Type} [Fintype δ] [DecidableEq δ] (W : GLq L m →* Matrix δ δ ℂ)
    (R : ((L →+* ℂ) → GL (Fin m) ℂ) →* Matrix δ δ ℂ) (M : ℕ)
    (P : δ → δ → MvPolynomial ((L →+* ℂ) × Fin m × Fin m) ℂ)
    (hP : ∀ x p q, R x p q * (∏ τ, (x τ).val.det) ^ M = MvPolynomial.eval (fun z => (x z.1).val z.2.1 z.2.2) (P p q))
    (hW : ∀ γ, W γ = R fun τ => Matrix.GeneralLinearGroup.map τ γ) (ι : Ql l ≃+* ℂ) (E : Cf l)
    (hc : ∀ p q d, ι.symm ((P p q).coeff d) ∈ E) (hτ : ∀ (τ : L →+* ℂ) x, ι.symm (τ x) ∈ E)
    {J : LvJ L m} (hJ : IsLev J) (γ : levelArithmeticSubgroup l J) (p q : δ) :
    ι.symm (W γ p q) ∈ E ∧ ‖ι.symm (W γ p q)‖ ≤ ∑ d ∈ (P p q).support, ‖ι.symm ((P p q).coeff d)‖ := by
  have h := hP (fun τ => Matrix.GeneralLinearGroup.map τ γ.1) p q
  rw [← hW] at h
  have hd : ∀ τ : L →+* ℂ, (Matrix.GeneralLinearGroup.map τ γ.1).val.det = τ γ.1.val.det := fun τ => by
    rw [show (Matrix.GeneralLinearGroup.map τ γ.1).val = τ.mapMatrix γ.1.val from rfl, ← RingHom.map_det]
  simp only [hd] at h
  have h' := congrArg ι.symm h
  let f := MvPolynomial.map (ι.symm : ℂ →+* Ql l) (P p q)
  let x : (L →+* ℂ) × Fin m × Fin m → Ql l := fun z => ι.symm (z.1 (γ.1.val z.2.1 z.2.2))
  have ev : ι.symm (MvPolynomial.eval (fun z : (L →+* ℂ) × Fin m × Fin m =>
      (Matrix.GeneralLinearGroup.map z.1 γ.1).val z.2.1 z.2.2) (P p q)) = MvPolynomial.eval x f := by
    rw [MvPolynomial.eval_map, MvPolynomial.eval, MvPolynomial.coe_eval₂Hom]
    exact MvPolynomial.eval₂_comp_left (ι.symm : ℂ →+* Ql l) (RingHom.id ℂ) _ (P p q)
  rw [ev, map_mul, map_pow, map_prod] at h'
  have hx : ∀ z, x z ∈ E ∧ ‖x z‖ ≤ 1 := fun z =>
    ⟨hτ _ _, (LatticeIntegralityEvaluation.integ hJ γ ((ι.symm : ℂ →+* Ql l).comp z.1)).1 z.2.1 z.2.2⟩
  obtain ⟨s1, s2⟩ := LatticeIntegralityEvaluation.eval_mem_and_norm_le_sum_coeff E.toSubfield f x (fun d => by
    rw [CompatibilityTheory.MvPolynomial.coeff_map]; exact hc p q d) hx
  have sup : f.support = (P p q).support := MvPolynomial.support_map_of_injective _ ι.symm.injective
  have s2' : ‖MvPolynomial.eval x f‖ ≤ ∑ d ∈ (P p q).support, ‖ι.symm ((P p q).coeff d)‖ := by
    rw [← sup]
    simpa [f, CompatibilityTheory.MvPolynomial.coeff_map] using s2
  set D := ∏ τ : L →+* ℂ, ι.symm (τ γ.1.val.det)
  have Dn : ‖D‖ = 1 := by
    rw [norm_prod]
    exact Finset.prod_eq_one fun τ _ => (LatticeIntegralityEvaluation.integ hJ γ ((ι.symm : ℂ →+* Ql l).comp τ)).2
  have DE : D ∈ E := prod_mem fun τ _ => hτ _ _
  have D0 : D ^ M ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.1 (by rw [Dn]; exact one_ne_zero))
  have ea : ι.symm (W γ p q) = MvPolynomial.eval x f / D ^ M := by
    rw [← h']; field_simp
  rw [ea]
  refine ⟨div_mem s1 (pow_mem DE _), ?_⟩
  rw [norm_div, norm_pow, Dn, one_pow, div_one]
  exact s2'
end NormFunctor.RationalModelExistence
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField
open ArithmeticGroupCohomology (GLq IsLev)

noncomputable section
namespace NormFunctor.C

theorem latExM : NormFunctor.C.LatEx := by
  intro L _ _ m l _ ι hm wt hwt
  obtain ⟨w, hw⟩ := RationalModelExistence.exists_model_of_antitone_weight wt hwt
  obtain ⟨⟨W, hAlg, hWe⟩, -⟩ := (AutomorphicCohomology.highestWeightDecomposition_holds L m).2 w
  obtain ⟨R, M, P, hP, hWR⟩ := hAlg
  let C : Finset ℂ := Finset.univ.biUnion fun pq : w.δ × w.δ => (P pq.1 pq.2).support.image fun d => (P pq.1 pq.2).coeff d
  obtain ⟨E₁, fd₁, hC, hτ⟩ := RationalModelExistence.fldEx (L := L) ι C
  let ρC : Representation ℂ (GLq L m) (w.δ → ℂ) :=
    (Matrix.toLinAlgEquiv' : Matrix w.δ w.δ ℂ ≃ₐ[ℂ] _).toRingEquiv.toMonoidHom.comp W
  have hρ : ∀ γ v, ρC γ v = W γ *ᵥ v := fun γ v => rfl
  obtain ⟨K₀, hK⟩ := Finite.exists_le fun pq : w.δ × w.δ =>
    ∑ d ∈ (P pq.1 pq.2).support, ‖ι.symm ((P pq.1 pq.2).coeff d)‖
  refine ⟨w.δ → ℂ, inferInstance, inferInstance, ρC, E₁, ⟨w, LinearEquiv.refl ℂ _, hw, fun γ v p => ?_⟩, fd₁,
    fun E hE fd J hJ => ?_⟩
  · rw [LinearEquiv.refl_apply, LinearEquiv.refl_apply, hρ, hWe]
    rfl
  · have hc : ∀ p q d, ι.symm ((P p q).coeff d) ∈ E := fun p q d => by
      by_cases hd : d ∈ (P p q).support
      · exact hE (hC _ (Finset.mem_biUnion.2 ⟨(p, q), Finset.mem_univ _, Finset.mem_image_of_mem _ hd⟩))
      · rw [CompatibilityTheory.MvPolynomial.notMem_support_iff.1 hd, map_zero]
        exact zero_mem E
    have hτE : ∀ (τ : L →+* ℂ) x, ι.symm (τ x) ∈ E := fun τ x => hE (hτ τ x)
    have hb : ∀ (γ : levelArithmeticSubgroup l J) p q, ι.symm (W γ p q) ∈ E ∧ ‖ι.symm (W γ p q)‖ ≤ K₀ := by
      intro γ p q
      have t1 := RationalModelExistence.entries_mem_and_norm_le (l := l) W R M P hP hWR ι E hc hτE hJ γ p q
      exact ⟨t1.1, t1.2.trans (hK (p, q))⟩
    obtain ⟨d, Wm, e, he⟩ := StableLattice₃.latGen ι E fd (W.comp (levelArithmeticSubgroup l J).subtype) K₀ hb
    exact ⟨d, Wm, e, fun γ v => by rw [hρ]; exact he γ v⟩
end NormFunctor.C
end
end
section
open scoped NumberField Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace NormFunctor.FiniteLevelCharacter
variable {l : ℕ} [Fact l.Prime]

def cyclotomicCharModPow₂ (l : ℕ) [Fact l.Prime] (n : ℕ) : G →* (ZMod (l ^ n))ˣ :=
  (Units.map (PadicInt.toZModPow (p := l) n).toMonoidHom).comp
    ((cyclotomicCharacter Qb l).comp (MulSemiringAction.toRingAut G Qb))

lemma cyclotomicCharModPow_spec (n : ℕ) (g : G) {z : Qb} (hz : z ^ l ^ n = 1) :
    g z = z ^ (cyclotomicCharModPow₂ l n g : ZMod (l ^ n)).val :=
  cyclotomicCharacter.spec l (n := n) g.toRingEquiv z hz

lemma cyclotomicCharModPow_eq {n : ℕ} {g : G} {k : ℕ} (h : ∀ z : Qb, z ^ l ^ n = 1 → g z = z ^ k) :
    (cyclotomicCharModPow₂ l n g : ZMod (l ^ n)) = k := by
  have hn : l ^ n ≠ 0 := pow_ne_zero _ (Fact.out : l.Prime).ne_zero
  have : NeZero (l ^ n) := ⟨hn⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb (l ^ n)
  have h1 := (cyclotomicCharModPow_spec n g hζ.pow_eq_one).symm.trans (h ζ hζ.pow_eq_one)
  have h2 := (hζ.isUnit hn).unit_spec
  rw [← h2, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, Units.val_inj,
    pow_eq_pow_iff_modEq, ← orderOf_units, h2, ← hζ.eq_orderOf] at h1
  rw [← ZMod.natCast_zmod_val (cyclotomicCharModPow₂ l n g : ZMod (l ^ n)), (ZMod.natCast_eq_natCast_iff _ _ _).2 h1]

lemma cyclotomicCharModPow_eq_one_of_mem_gal {n : ℕ} {g : G} (h : g ∈ Gal (cyc (l ^ n))) : cyclotomicCharModPow₂ l n g = 1 :=
  Units.ext (by simpa using cyclotomicCharModPow_eq (n := n) (k := 1) fun z hz => by simpa using mem_Gal_cyc.1 h z hz)

lemma cyclotomicCharModPow_frobenius {k : Fld} {P : Ideal Zb} (hP : P.IsMaximal) (hl : (l : Zb) ∉ P) {φ : G} (h : IsFrob k P φ)
    (n : ℕ) : (cyclotomicCharModPow₂ l n φ : ZMod (l ^ n)) = Nat.card (𝓞 k ⧸ P.under (𝓞 k)) := cyclotomicCharModPow_eq fun z hz => by
  have l0 : l ^ n ≠ 0 := pow_ne_zero _ (Fact.out : l.Prime).ne_zero
  have hr : ((l ^ n : ℕ) : Zb) ∉ P := by
    rw [Nat.cast_pow]; exact fun a => hl (hP.isPrime.mem_of_pow_mem _ a)
  let y : Zb := ⟨z, IsIntegral.of_pow (Nat.pos_of_ne_zero l0) (hz ▸ isIntegral_one)⟩
  have hy : y ^ l ^ n = 1 := NumberField.RingOfIntegers.ext hz
  have := kummer_eq hr (y := y ^ Nat.card (𝓞 k ⧸ P.under (𝓞 k))) (y' := φ • y)
    (fun a => hP.ne_top (by
      rw [Ideal.eq_top_iff_one, ← hy]
      exact P.pow_mem_of_mem (hP.isPrime.mem_of_pow_mem _ a) _ (Nat.pos_of_ne_zero l0)))
    (by rw [← smul_pow', pow_right_comm, hy, smul_one, one_pow]) (h.2 y)
  exact congrArg (fun x : Zb => (x : Qb)) this

def sqChi (l : ℕ) [Fact l.Prime] (n : ℕ) : G →* (ZMod (l ^ n))ˣ := (powMonoidHom 2).comp (cyclotomicCharModPow₂ l n)
def cyclotomicSqKernel (l : ℕ) [Fact l.Prime] (c : ℕ) (L : Fld) : Subgroup G := Gal L ⊓ (sqChi l (c + 1)).ker

lemma finiteDimensional_cyclotomic_prime_pow (n : ℕ) : FiniteDimensional ℚ (cyc (l ^ n)) := fd_cyc (pow_pos (Fact.out : l.Prime).pos _)

lemma gal_sup_le_cyclotomicSqKernel (c : ℕ) (L : Fld) : Gal (L ⊔ cyc (l ^ (c + 1))) ≤ cyclotomicSqKernel l c L := fun g hg => by
  rw [mem_Gal_sup] at hg
  refine ⟨hg.1, ?_⟩
  simp [sqChi, cyclotomicCharModPow_eq_one_of_mem_gal hg.2]

lemma isOpen_cyclotomicSqKernel (c : ℕ) (L : Fld) [FiniteDimensional ℚ L] : IsOpen (cyclotomicSqKernel l c L : Set G) := by
  have : FiniteDimensional ℚ ↥(L ⊔ cyc (l ^ (c + 1))) := fd_sup inferInstance (finiteDimensional_cyclotomic_prime_pow _)
  exact Subgroup.isOpen_mono (gal_sup_le_cyclotomicSqKernel c L) (isOpen_Gal _)

def cyclotomicSquareKerClosed (l : ℕ) [Fact l.Prime] (c : ℕ) (L : Fld) [FiniteDimensional ℚ L] : ClosedSubgroup G :=
  ⟨cyclotomicSqKernel l c L, Subgroup.isClosed_of_isOpen _ (isOpen_cyclotomicSqKernel c L)⟩

def cyclotomicSqFixedField (l : ℕ) [Fact l.Prime] (c : ℕ) (L : Fld) : Fld := IntermediateField.fixedField (cyclotomicSqKernel l c L)

lemma gal_L1 (c : ℕ) (L : Fld) [FiniteDimensional ℚ L] : Gal (cyclotomicSqFixedField l c L) = cyclotomicSqKernel l c L :=
  InfiniteGalois.fixingSubgroup_fixedField (cyclotomicSquareKerClosed l c L)

lemma fd_L1 (c : ℕ) (L : Fld) [FiniteDimensional ℚ L] : FiniteDimensional ℚ (cyclotomicSqFixedField l c L) := by
  have : FiniteDimensional ℚ ↥(L ⊔ cyc (l ^ (c + 1))) := fd_sup inferInstance (finiteDimensional_cyclotomic_prime_pow _)
  have le : cyclotomicSqFixedField l c L ≤ L ⊔ cyc (l ^ (c + 1)) := fun x hx => mem_of_fixed fun g hg =>
    (IntermediateField.mem_fixedField_iff _ _).1 hx g (gal_sup_le_cyclotomicSqKernel c L hg)
  exact Module.Finite.of_injective (IntermediateField.inclusion le).toLinearMap
    (IntermediateField.inclusion le).injective

lemma galOver_L1 (c : ℕ) (L : Fld) [FiniteDimensional ℚ L] : GalOver L (cyclotomicSqFixedField l c L) := by
  refine ⟨fun x hx => (IntermediateField.mem_fixedField_iff _ _).2 fun g hg => mem_Gal.1 hg.1 x hx,
    fun g hg h hh => ?_⟩
  rw [gal_L1] at hh ⊢
  rw [cyclotomicSqKernel, Subgroup.mem_inf, MonoidHom.mem_ker] at hh ⊢
  refine ⟨mul_mem (mul_mem hg hh.1) (inv_mem hg), ?_⟩
  rw [map_mul, map_mul, hh.2, mul_one, map_inv, mul_inv_cancel]

lemma le_gal_cyclotomicSqFixedField (c : ℕ) (L : Fld) [FiniteDimensional ℚ L] : FramedDeformation.CyclotomicTowerGroup l L ≤ Gal (cyclotomicSqFixedField l c L) := fun g hg => by
  rw [gal_L1]
  refine ⟨hg.1, ?_⟩
  have : g ∈ Gal (cyc (l ^ (c + 1))) := Subgroup.mem_iInf.1 hg.2 (c + 1)
  simp [sqChi, cyclotomicCharModPow_eq_one_of_mem_gal this]

lemma frobenius_mem_cyclotomicSqKernel_iff {c : ℕ} {L : Fld} {P : Ideal Zb} (hP : P.IsMaximal) (hl : (l : Zb) ∉ P) {φ : G}
    (h : IsFrob L P φ) : φ ∈ cyclotomicSqKernel l c L ↔ l ^ (c + 1) ∣ Nat.card (𝓞 L ⧸ P.under (𝓞 L)) ^ 2 - 1 := by
  have e := cyclotomicCharModPow_frobenius hP hl h (c + 1)
  set q := Nat.card (𝓞 L ⧸ P.under (𝓞 L))
  have : Fact (1 < l ^ (c + 1)) := ⟨Nat.one_lt_pow (by omega) (Fact.out : l.Prime).one_lt⟩
  have q0 : q ≠ 0 := fun h0 => by
    rw [h0, Nat.cast_zero] at e
    exact (cyclotomicCharModPow₂ l (c + 1) φ).ne_zero e
  have q1 : 1 ≤ q ^ 2 := Nat.one_le_pow _ _ (Nat.pos_of_ne_zero q0)
  have key : φ ∈ cyclotomicSqKernel l c L ↔ ((cyclotomicCharModPow₂ l (c + 1) φ : ZMod (l ^ (c + 1)))) ^ 2 = 1 := by
    refine ⟨fun hg => ?_, fun hg => ⟨h.1, ?_⟩⟩
    · have : φ ∈ (sqChi l (c + 1)).ker := hg.2
      rw [MonoidHom.mem_ker] at this
      simpa [sqChi] using congrArg (fun u : (ZMod (l ^ (c + 1)))ˣ => (u : ZMod (l ^ (c + 1)))) this
    · show φ ∈ (sqChi l (c + 1)).ker
      rw [MonoidHom.mem_ker]
      exact Units.ext (by simpa [sqChi] using hg)
  rw [key, e, ← ZMod.natCast_eq_zero_iff, Nat.cast_sub q1, Nat.cast_pow, Nat.cast_one, sub_eq_zero]

end NormFunctor.FiniteLevelCharacter
end
end
section
open scoped NumberField Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NormFunctor.FiniteLevelCharacter
noncomputable section
namespace NormFunctor.CyclotomicSquareCharacterKernel
variable {l : ℕ} [Fact l.Prime]

lemma sq_cyc {n : ℕ} (hn : 2 ≤ n) : ∃ C : Subgroup (ZMod (l ^ n))ˣ, IsCyclic C ∧ ∀ u, u ^ 2 ∈ C := by
  by_cases h2 : l = 2
  · subst h2
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    have cop : Nat.Coprime 5 (2 ^ (k + 2)) := Nat.Coprime.pow_right _ (by norm_num)
    let u := ZMod.unitOfCoprime 5 cop
    refine ⟨Subgroup.zpowers u, inferInstance, Subgroup.sq_mem_of_index_two ?_⟩
    have h1 : Nat.card (Subgroup.zpowers u) = 2 ^ k := by
      rw [Nat.card_zpowers, ← orderOf_units]
      simpa [u, ZMod.coe_unitOfCoprime] using ZMod.orderOf_five k
    have h3 : Nat.card (ZMod (2 ^ (k + 2)))ˣ = 2 ^ (k + 1) := by
      rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime_pow_succ Nat.prime_two]
      ring
    have := (Subgroup.zpowers u).card_mul_index
    rw [h1, h3] at this
    have e2 : (2 : ℕ) ^ (k + 1) = 2 ^ k * 2 := pow_succ 2 k
    rw [e2] at this
    exact Nat.eq_of_mul_eq_mul_left (by positivity) this
  · have := ZMod.isCyclic_units_of_prime_pow l Fact.out h2 n
    exact ⟨⊤, inferInstance, fun _ => Subgroup.mem_top _⟩

lemma inj_char {Γ : Type} [Group Γ] [Finite Γ] [IsCyclic Γ] (K : Type) [Field K] [IsAlgClosed K] [CharZero K] :
    ∃ χ : Γ →* Kˣ, Function.Injective χ := by
  obtain ⟨x, hx⟩ := IsCyclic.exists_generator (α := Γ)
  have n0 : 0 < orderOf x := orderOf_pos x
  have : NeZero (orderOf x : K) := ⟨by exact_mod_cast n0.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K (orderOf x)
  let u := (hζ.isUnit n0.ne').unit
  have hu : orderOf u = orderOf x := by
    rw [← orderOf_units, IsUnit.unit_spec, ← hζ.eq_orderOf]
  refine ⟨monoidHomOfForallMemZpowers hx (g' := u) hu.dvd, (injective_iff_map_eq_one _).2 fun y hy => ?_⟩
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hx y)
  rw [map_zpow, monoidHomOfForallMemZpowers_apply_gen, ← orderOf_dvd_iff_zpow_eq_one, hu] at hy
  exact orderOf_dvd_iff_zpow_eq_one.1 hy

lemma frob_ex (L : Fld) [FiniteDimensional ℚ L] : ∃ (P : Ideal Zb) (φ : G), P.IsMaximal ∧ (l : Zb) ∉ P ∧
    IsFrob L P φ ∧ 2 ≤ Nat.card (𝓞 L ⧸ P.under (𝓞 L)) := by
  obtain ⟨P, hP, off, -, φ, hφ, -⟩ := WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂ L L (show FiniteDimensional ℚ L from inferInstance)
    ⟨le_rfl, fun g hg h hh => mul_mem (mul_mem hg hh) (inv_mem hg)⟩ 1 (one_mem _) {l}
    (by simp [(Fact.out : l.Prime)])
  obtain ⟨p, hp, hpP⟩ := exists_prime_under P
  obtain ⟨f, hf, e⟩ := card_pow (k := L) inferInstance hP hp hpP
  refine ⟨P, φ, hP, off l (by simp), hφ, ?_⟩
  rw [e]; exact le_trans hp.two_le (Nat.le_self_pow (by omega) p)

lemma unit_eq_one {N a : ℕ} (u : (ZMod N)ˣ) (h : (u : ZMod N) = a) (ha : 1 ≤ a) : u = 1 ↔ N ∣ a - 1 := by
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub ha, Nat.cast_one, sub_eq_zero, ← h, Units.val_eq_one]

lemma sqChi_eq_one_of_mem_cyclotomicSqKernel {c : ℕ} {L : Fld} {g : G} (h : g ∈ cyclotomicSqKernel l c L) : sqChi l (c + 1) g = 1 := by
  have : g ∈ (sqChi l (c + 1)).ker := h.2
  rwa [MonoidHom.mem_ker] at this

lemma not_mem_cyclotomicSquareKer {c : ℕ} {L : Fld} {g : G} (h : sqChi l (c + 1) g ≠ 1) : g ∉ cyclotomicSqKernel l c L := fun h' => h (sqChi_eq_one_of_mem_cyclotomicSqKernel h')

theorem psi_main (L : Fld) [FiniteDimensional ℚ L] (K : Type) [Field K] [IsAlgClosed K] [CharZero K] (E : ℕ) :
    ∃ c₁, ∀ c ≥ c₁, (∃ ψ : Gal L →* Kˣ, (∀ e, 0 < e → e ≤ E → ψ ^ e ≠ 1) ∧
      ∀ g : Gal L, ψ g ≠ 1 → (g : G) ∉ cyclotomicSqKernel l c L) ∧
      ∀ γ ∈ Gal L, ∃ σ ∈ Gal L, σ ∉ cyclotomicSqKernel l c L ∧ σ * γ ∉ cyclotomicSqKernel l c L := by
  obtain ⟨P, φ, hP, hl, hφ, hq⟩ := frob_ex (l := l) L
  set q := Nat.card (𝓞 L ⧸ P.under (𝓞 L))
  set X := q ^ (2 * (E + 2))
  refine ⟨X + 1, fun c hc => ?_⟩
  have lt : X < l ^ (c + 1) := lt_of_lt_of_le (Nat.lt_pow_self (Fact.out : l.Prime).one_lt)
    (Nat.pow_le_pow_right (Fact.out : l.Prime).pos (by omega))
  set x := sqChi l (c + 1) φ
  have hx : ∀ e, 0 < e → e ≤ E + 2 → x ^ e ≠ 1 := fun e e0 eE h => by
    have v : ((x ^ e : (ZMod (l ^ (c + 1)))ˣ) : ZMod (l ^ (c + 1))) = ((q ^ (2 * e) : ℕ) : ZMod (l ^ (c + 1))) := by
      simp only [x, sqChi, MonoidHom.comp_apply, powMonoidHom_apply, Units.val_pow_eq_pow_val, cyclotomicCharModPow_frobenius hP hl hφ]
      push_cast; ring
    have q1 : 1 < q ^ (2 * e) := Nat.one_lt_pow (by omega) (by omega)
    have d := (unit_eq_one _ v q1.le).1 h
    have le1 : q ^ (2 * e) ≤ X := Nat.pow_le_pow_right (by omega) (by omega)
    have := Nat.le_of_dvd (by omega) d
    omega
  have x1 : x ≠ 1 := by simpa using hx 1 one_pos (by omega)
  have x2 : x ^ 2 ≠ 1 := hx 2 two_pos (by omega)
  refine ⟨?_, fun γ hγ => ?_⟩
  · let f : Gal L →* (ZMod (l ^ (c + 1)))ˣ := (sqChi l (c + 1)).comp (Gal L).subtype
    obtain ⟨C, hC, hsq⟩ := sq_cyc (l := l) (n := c + 1) (by omega)
    have hle : f.range ≤ C := by
      rintro _ ⟨g, rfl⟩
      simpa [f, sqChi] using hsq (cyclotomicCharModPow₂ l (c + 1) g)
    have := Subgroup.isCyclic_of_le hle
    obtain ⟨χ, hχ⟩ := inj_char (Γ := f.range) K
    refine ⟨χ.comp f.rangeRestrict, fun e e0 eE h => ?_, fun g hg hG => hg ?_⟩
    · have h1 := congrArg (fun ψ : Gal L →* Kˣ => ψ ⟨φ, hφ.1⟩) h
      simp only [MonoidHom.pow_apply, MonoidHom.comp_apply, MonoidHom.one_apply, ← map_pow] at h1
      have h2 := hχ (h1.trans (map_one χ).symm)
      have h3 := congrArg (fun y : f.range => (y : (ZMod (l ^ (c + 1)))ˣ)) h2
      simp only [MonoidHom.coe_rangeRestrict, OneMemClass.coe_one] at h3
      have h4 : f ⟨φ, hφ.1⟩ ^ e = 1 := by rw [← map_pow]; exact h3
      exact hx e e0 (by omega) h4
    · have h1 : f.rangeRestrict g = 1 := Subtype.ext (by simpa [f] using sqChi_eq_one_of_mem_cyclotomicSqKernel hG)
      simp [h1]
  · by_cases h1 : x * sqChi l (c + 1) γ = 1
    · refine ⟨φ ^ 2, pow_mem hφ.1 2, not_mem_cyclotomicSquareKer (by simpa [map_pow] using x2), not_mem_cyclotomicSquareKer ?_⟩
      rw [map_mul, map_pow, pow_two, mul_assoc, h1, mul_one]
      exact x1
    · exact ⟨φ, hφ.1, not_mem_cyclotomicSquareKer x1, not_mem_cyclotomicSquareKer (by rwa [map_mul])⟩

end NormFunctor.CyclotomicSquareCharacterKernel
end
end
section
open scoped NumberField Pointwise
open NumberField
open CharactersWithLocalConditions NormFunctor.FiniteLevelCharacter UnitarySimilitudeShimura.FromSplitPrimes UnitarySimilitudeShimura.Cg
open AutomorphyLiftingStatement hiding Pl
open AdelicSymplecticBasics (Pl)
noncomputable section
namespace NormFunctor.FrobeniusDensity₄
variable {l : ℕ} [Fact l.Prime]

theorem den_frob {L : Fld} [NumberField L] [IsCMField L] {E₀ : Fld} (hE : ImaginaryQuadratic E₀) (le : E₀ ≤ L) (c : ℕ)
    (Z : Set (Pl L)) (hZ : Z.Finite) : (Gal L : Set G) \ cyclotomicSqKernel l c L ⊆ closure (frobS L (heckeComparisonPlaces₂ l c E₀ L \ Z)) := by
  obtain ⟨B', hB'⟩ := off_of_finite (k := L) hZ
  have hd := dense_set (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂) (k := L) (insert l B')
  rintro g ⟨hg, hg1⟩
  have o : IsOpen ((cyclotomicSqKernel l c L : Set G)ᶜ) := (Subgroup.isClosed_of_isOpen _ (isOpen_cyclotomicSqKernel c L)).isOpen_compl
  refine closure_mono ?_ (o.inter_closure ⟨hg1, hd hg⟩)
  rintro _ ⟨hn, P, hP, off, dec, φ, hφ, rfl⟩
  have hl : (l : Zb) ∉ P := off l (Finset.mem_insert_self _ _) Fact.out
  have hn' : φ ∉ cyclotomicSqKernel l c L := fun h => hn (inv_mem h)
  rw [frobenius_mem_cyclotomicSqKernel_iff hP hl hφ] at hn'
  refine ⟨(pk L P hP).v, ⟨⟨split_of_dec hE le hP (dec.trans (Gal_anti le)), ?_⟩,
    hB' P hP (off_mono (Finset.subset_insert _ _) off)⟩, P, ⟨hP, rfl⟩, by simpa using hφ⟩
  rwa [Ideal.absNorm_apply, Submodule.cardQuot_apply]

end NormFunctor.FrobeniusDensity₄
end
end
section
open scoped NumberField Pointwise
open NumberField Filter
open CharactersWithLocalConditions NormFunctor.FiniteLevelCharacter
open AutomorphyLiftingStatement hiding Pl
open AdelicSymplecticBasics (Pl)
noncomputable section
namespace NormFunctor.SemisimpleIsomorphism
variable {l : ℕ} [Fact l.Prime]

lemma semisimple_toHom_of_semisimple {m : ℕ} {R : Rep m (Ql l)} {H : Subgroup G} (h : IsHom H R) (s : AutomorphicRepresentationsGL.IsSemisimpleOn₂ H R) :
    AutomorphicRepresentationsGL.GaloisRepresentationBasics.IsSemisimpleMatrixRep (AutomorphicRepresentationsGL.GaloisRepresentationBasics.toH h) :=
  fun U hU => (s U fun g hg => hU ⟨g, hg⟩).imp fun _ h => ⟨fun g => h.1 g g.2, h.2⟩

theorem div_iso {L : Fld} [NumberField L] [IsCMField L] {E₀ : Fld} (hE : ImaginaryQuadratic E₀) (le : E₀ ≤ L) (hD : WeightedShifting.TraceEqOfEqOffCharacterKernel)
    {m c : ℕ} (ψ : Gal L →* (Ql l)ˣ) (hψ : ∀ e, 0 < e → e ≤ (m + m) ^ 2 → ψ ^ e ≠ 1)
    (hψ' : ∀ g : Gal L, ψ g ≠ 1 → (g : G) ∉ cyclotomicSqKernel l c L) (A B : Rep m (Ol l)) (hA : IsRep (Gal L) A)
    (hB : IsRep (Gal L) B) (sA : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal L) (gen A)) (sB : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal L) (gen B))
    (hev : ∀ᶠ w in cofinite, w ∈ heckeComparisonPlaces₂ l c E₀ L → ∀ P φ, TameTaylorWilesSystems.Ov w P → IsFrob L P φ →
      (gen A φ⁻¹).val.trace = (gen B φ⁻¹).val.trace) : Iso (Gal L) (gen A) (gen B) := by
  set Z : Set (Pl L) := {w | ¬ (w ∈ heckeComparisonPlaces₂ l c E₀ L → ∀ P φ, TameTaylorWilesSystems.Ov w P → IsFrob L P φ →
      (gen A φ⁻¹).val.trace = (gen B φ⁻¹).val.trace)}
  have hZ : Z.Finite := Filter.eventually_cofinite.1 hev
  set F := frobS L (heckeComparisonPlaces₂ l c E₀ L \ Z)
  have FG : F ⊆ Gal L := by
    rintro g ⟨w, -, P, -, hφ⟩
    simpa using inv_mem hφ.1
  have eqF : Set.EqOn (fun g => (gen A g).val.trace) (fun g => (gen B g).val.trace) F := by
    rintro g ⟨w, ⟨hw, hwZ⟩, P, hov, hφ⟩
    have := not_not.1 hwZ hw P g⁻¹ hov hφ
    simpa using this
  have ct : ∀ R : Rep m (Ol l), IsRep (Gal L) R → ContinuousOn (fun g => (gen R g).val.trace) (Gal L) :=
    fun R hR => continuous_id.matrix_trace.comp_continuousOn hR.2
  have tG : F ∪ ((Gal L : Set G) \ cyclotomicSqKernel l c L) ⊆ Gal L := Set.union_subset FG Set.sdiff_subset
  have eqt := eqF.of_subset_closure ((ct A hA).mono tG) ((ct B hB).mono tG) Set.subset_union_left
    (Set.union_subset subset_closure (NormFunctor.FrobeniusDensity₄.den_frob hE le c Z hZ))
  have hA' := UnitarySimilitudeShimura.FromSplitPrimes.hom_gen hA.1
  have hB' := UnitarySimilitudeShimura.FromSplitPrimes.hom_gen hB.1
  have tr := hD (Ql l) (Gal L) m m ψ (AutomorphicRepresentationsGL.GaloisRepresentationBasics.toH hA') (AutomorphicRepresentationsGL.GaloisRepresentationBasics.toH hB') hψ (semisimple_toHom_of_semisimple hA' sA) (semisimple_toHom_of_semisimple hB' sB)
    (fun g hg => eqt (Or.inr ⟨g.2, hψ' g hg⟩))
  obtain ⟨X, hX⟩ := AutomorphicRepresentationsGL.GaloisRepresentationBasics.brauer_nesbitt_semisimple₂ (semisimple_toHom_of_semisimple hA' sA) (semisimple_toHom_of_semisimple hB' sB) (funext tr)
  exact ⟨X, fun g hg => by rw [eq_mul_inv_iff_mul_eq]; exact Units.ext (hX ⟨g, hg⟩).symm⟩

end NormFunctor.SemisimpleIsomorphism
end
end
section
open scoped NumberField
open CharactersWithLocalConditions NormFunctor.FiniteLevelCharacter
noncomputable section
namespace NormFunctor.C

theorem psiExM : NormFunctor.C.PsiEx := by
  intro hD L _ _ m l _ ι hm E₀ hE le
  obtain ⟨c₁, hc⟩ := NormFunctor.CyclotomicSquareCharacterKernel.psi_main (l := l) L (AutomorphyLiftingStatement.Ql l) ((m + m) ^ 2)
  refine ⟨c₁, fun c hc₁ => ⟨cyclotomicSqFixedField l c L, ?_⟩⟩
  obtain ⟨⟨ψ, h1, h2⟩, three⟩ := hc c hc₁
  refine ⟨fd_L1 c L, galOver_L1 c L, le_gal_cyclotomicSqFixedField c L, ?_, fun Z hZ => ?_,
    fun A B hA hB sA sB hev => NormFunctor.SemisimpleIsomorphism.div_iso hE le hD ψ h1 h2 A B hA hB sA sB hev⟩
  · rw [gal_L1]; exact three
  · rw [gal_L1]; exact NormFunctor.FrobeniusDensity₄.den_frob hE le c Z hZ

end NormFunctor.C
end
end
section

open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation NumberField

noncomputable section
namespace NormFunctor
namespace ComplexConjugationBasics

theorem conj_sq {F : Fld} {v : InfinitePlace F} {c : G} (h : WeilDeligneTheory.IsConjAt F v c) : c * c = 1 := by
  obtain ⟨φ, -, hφ⟩ := h
  ext z
  apply φ.injective
  simp only [AlgEquiv.mul_apply, AlgEquiv.one_apply, hφ, Complex.conj_conj]

theorem conj_gc {F : Fld} {v : InfinitePlace F} {c : G} (h : WeilDeligneTheory.IsConjAt F v c) : GreenbergWilesCohomology.Conj c :=
  ⟨h.choose, h.choose_spec.2⟩

theorem inv_eq {c : G} (h : c * c = 1) : c⁻¹ = c := (eq_inv_of_mul_eq_one_left h).symm

theorem gal_le {K L : Fld} (h : K ≤ L) : Gal L ≤ Gal K := fun _ hg x => hg ⟨x.1, h x.2⟩

theorem mem_mul_iff {L : Fld} {g h : G} (hh : h ∈ Gal L) : g * h ∈ Gal L ↔ g ∈ Gal L :=
  ⟨fun H => by simpa using mul_mem H (inv_mem hh), fun H => mul_mem H hh⟩

theorem mem_mul_iff' {L : Fld} {g h : G} (hh : h ∈ Gal L) : h * g ∈ Gal L ↔ g ∈ Gal L :=
  ⟨fun H => by simpa using mul_mem (inv_mem hh) H, fun H => mul_mem hh H⟩

section cm
variable {F L : Fld} (hC : CM F L) {c : G} (hcF : c ∈ Gal F) (hcL : c ∉ Gal L)
include hC hcF hcL

theorem off_mul {g : G} (hgF : g ∈ Gal F) (hgL : g ∉ Gal L) : g * c ∈ Gal L := hC.two g hgF c hcF hgL hcL

theorem off_mul' {g : G} (hgF : g ∈ Gal F) (hgL : g ∉ Gal L) : c * g ∈ Gal L := hC.two c hcF g hgF hcL hgL

omit hC hcL in
theorem conj_mem_F {g : G} : g ∈ Gal F ↔ c * g * c⁻¹ ∈ Gal F := by
  constructor
  · intro h; exact mul_mem (mul_mem hcF h) (inv_mem hcF)
  · intro h
    have := mul_mem (mul_mem (inv_mem hcF) h) hcF
    simpa [mul_assoc] using this

theorem conj_mem {g : G} : g ∈ Gal L ↔ c * g * c⁻¹ ∈ Gal L := by
  have hci : c⁻¹ ∉ Gal L := fun h => hcL (by simpa using inv_mem h)
  by_cases hgF : g ∈ Gal F
  · by_cases hgL : g ∈ Gal L
    · refine ⟨fun _ => ?_, fun _ => hgL⟩
      have h1 : c * g ∉ Gal L := fun h => hcL ((mem_mul_iff hgL).1 h)
      exact hC.two _ (mul_mem hcF hgF) _ (inv_mem hcF) h1 hci
    · refine ⟨fun h => absurd h hgL, fun h => ?_⟩
      have h1 : c * g ∈ Gal L := off_mul' hC hcF hcL hgF hgL
      exact absurd ((mem_mul_iff' h1).1 h) hci
  · constructor
    · intro h; exact absurd (gal_le hC.le h) hgF
    · intro h; exact absurd ((conj_mem_F hcF).2 (gal_le hC.le h)) hgF

end cm

theorem conj_mem_inertia_smul₃ {P : Ideal Zb} {g : G} (c : G) (hg : g ∈ Ine P) : c * g * c⁻¹ ∈ Ine (c • P) := by
  have hg' := mem_Ine.1 hg
  refine mem_Ine.2 fun x => ?_
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, smul_sub, ← mul_smul]
  have e : c⁻¹ * (c * g * c⁻¹) = g * c⁻¹ := by group
  rw [e, mul_smul]
  exact hg' (c⁻¹ • x)

theorem smul_max (g : G) {P : Ideal Zb} (hP : P.IsMaximal) : (g • P).IsMaximal := by
  rw [Ideal.pointwise_smul_eq_comap]
  have := hP
  infer_instance

theorem nat_mem (g : G) {P : Ideal Zb} {n : ℕ} (h : (n : Zb) ∈ P) : (n : Zb) ∈ g • P := by
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  have e : g⁻¹ • (n : Zb) = n := map_natCast (MulSemiringAction.toRingHom G Zb g⁻¹) n
  rwa [e]

theorem same_smul {k : Fld} {P P' : Ideal Zb} {c : G} (hc : c ∈ Gal k) (h : Same k P' (c • P)) : Same k P' P := by
  obtain ⟨g, hg, e⟩ := h
  refine ⟨c⁻¹ * g, mul_mem (inv_mem hc) hg, ?_⟩
  rw [mul_smul, ← e, inv_smul_smul]

theorem same_mono {k K : Fld} (h : k ≤ K) {P P' : Ideal Zb} (hs : Same K P P') : Same k P P' := by
  obtain ⟨g, hg, e⟩ := hs
  exact ⟨g, gal_le h hg, e⟩

theorem out_smul {k : Fld} {T : Finset (Ideal Zb)} {P : Ideal Zb} {c : G} (hc : c ∈ Gal k) (h : GreenbergWilesCohomology.Out k T P) :
    GreenbergWilesCohomology.Out k T (c • P) := fun P' hP' hs => h P' hP' (same_smul hc hs)

end ComplexConjugationBasics
end NormFunctor
end
end
section

open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation NumberField
open FramedDeformation (HasRepresentativeNear Trc)

noncomputable section
namespace NormFunctor
namespace ConjugationIntegrality
variable {l : ℕ} [Fact l.Prime]

theorem mem_integers_iff_norm_le_one₇ {x : Ql l} : x ∈ Ol l ↔ ‖x‖ ≤ 1 := by
  rw [Valuation.mem_valuationSubring_iff, ← NNReal.coe_le_coe]; rfl

theorem norm_coe_integers_le_one₅ {E : Cf l} (x : OE E) : ‖(x : Ql l)‖ ≤ 1 := mem_integers_iff_norm_le_one₇.1 (Subring.mem_inf.1 x.2).2

theorem norm_mul_mul_apply_le₅ {α β γ δ : Type} [Fintype β] [Fintype γ] {ε : ℝ} (hε : 0 ≤ ε) (U : Matrix α β (Ql l))
    (X : Matrix β γ (Ql l)) (V : Matrix γ δ (Ql l)) (hU : ∀ i j, ‖U i j‖ ≤ 1) (hV : ∀ i j, ‖V i j‖ ≤ 1)
    (hX : ∀ i j, ‖X i j‖ ≤ ε) (i : α) (j : δ) : ‖(U * X * V) i j‖ ≤ ε := by
  have h1 : ∀ i b, ‖(U * X) i b‖ ≤ ε := fun i b => by
    rw [Matrix.mul_apply]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hε fun a _ => ?_
    rw [norm_mul]
    nlinarith [norm_nonneg (U i a), norm_nonneg (X a b), hU i a, hX a b]
  rw [Matrix.mul_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hε fun b _ => ?_
  rw [norm_mul]
  nlinarith [norm_nonneg ((U * X) i b), norm_nonneg (V b j), hV b j, h1 i b]

abbrev integersToTruncation {E E' : Cf l} (hE : E ≤ E') (K : ℕ) : OE E →+* Trc E' K := (mkT E' K).comp (incO hE)

theorem map_sub_apply {E : Cf l} {α β : Type} (M : Matrix α β (OE E)) (i : α) (j : β) :
    (M.map (OE E).subtype) i j = (M i j : Ql l) := rfl

theorem approx_mul_mul_apply {E E' : Cf l} (hE : E ≤ E') {K : ℕ} {ε : ℝ} {α β γ δ : Type} [Fintype β] [Fintype γ]
    (hε : 0 ≤ ε) (x : Matrix β γ (Trc E' K)) (X : Matrix β γ (OE E)) (U : Matrix α β (OE E)) (V : Matrix γ δ (OE E))
    (h : ∀ i j, HasRepresentativeNear ε (x i j) (X i j : Ql l)) (i : α) (j : δ) :
    HasRepresentativeNear ε ((U.map (integersToTruncation hE K) * x * V.map (integersToTruncation hE K)) i j) ((U * X * V) i j : Ql l) := by
  choose o ho1 ho2 using h
  let O : Matrix β γ (OE E') := Matrix.of o
  refine ⟨(U.map (incO hE) * O * V.map (incO hE)) i j, ?_, ?_⟩
  · have e : (U.map (incO hE) * O * V.map (incO hE)).map (mkT E' K) = U.map (integersToTruncation hE K) * x * V.map (integersToTruncation hE K) := by
      rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_map, Matrix.map_map]
      congr 2
      ext a b
      exact ho1 a b
    exact congrFun (congrFun e i) j
  · have e : ((U.map (incO hE) * O * V.map (incO hE)) i j : Ql l) - ((U * X * V) i j : Ql l) =
        (U.map (OE E).subtype * (O.map (OE E').subtype - X.map (OE E).subtype) * V.map (OE E).subtype) i j := by
      have e1 : ((U.map (incO hE) * O * V.map (incO hE)) i j : Ql l) =
          (U.map (OE E).subtype * O.map (OE E').subtype * V.map (OE E).subtype) i j := by
        rw [show ((U.map (incO hE) * O * V.map (incO hE)) i j : Ql l) =
          (OE E').subtype ((U.map (incO hE) * O * V.map (incO hE)) i j) from rfl, RingHom.map_matrix_mul,
          Matrix.map_mul, Matrix.map_map, Matrix.map_map]
        rfl
      have e2 : ((U * X * V) i j : Ql l) = (U.map (OE E).subtype * X.map (OE E).subtype * V.map (OE E).subtype) i j := by
        rw [show ((U * X * V) i j : Ql l) = (OE E).subtype ((U * X * V) i j) from rfl, RingHom.map_matrix_mul,
          Matrix.map_mul]
      rw [e1, e2, ← Matrix.sub_apply, ← Matrix.sub_mul, ← Matrix.mul_sub]
    rw [e]
    exact norm_mul_mul_apply_le₅ hε _ _ _ (fun a b => norm_coe_integers_le_one₅ _) (fun a b => norm_coe_integers_le_one₅ _) (fun a b => by
        simpa [O, map_sub_apply] using ho2 a b) i j

theorem approx_zero₂ {E' : Cf l} {K : ℕ} {ε : ℝ} (hε : 0 ≤ ε) : HasRepresentativeNear ε (0 : Trc E' K) ((0 : OE E') : Ql l) :=
  ⟨0, map_zero _, by simpa using hε⟩

theorem exists_finiteDimensional_conj_mem_gal (N : Fld) [FiniteDimensional ℚ N] (c : G) :
    ∃ N' : Fld, FiniteDimensional ℚ N' ∧ ∀ g ∈ Gal N', c * g * c⁻¹ ∈ Gal N := by
  refine ⟨N.map (c⁻¹ : G).toAlgHom, ?_, ?_⟩
  · exact LinearEquiv.finiteDimensional (IntermediateField.equivMap N (c⁻¹ : G).toAlgHom).toLinearEquiv
  · intro g hg
    show c * g * c⁻¹ ∈ IntermediateField.fixingSubgroup N
    have hg' : g ∈ IntermediateField.fixingSubgroup (N.map (c⁻¹ : G).toAlgHom) := hg
    rw [IntermediateField.mem_fixingSubgroup_iff] at hg' ⊢
    intro x hx
    have hm : (c⁻¹ : G) x ∈ N.map (c⁻¹ : G).toAlgHom := ⟨x, hx, rfl⟩
    have := hg' _ hm
    simp only [AlgEquiv.mul_apply]
    rw [this]
    simp

theorem gal_sup (K K' : Fld) : Gal (K ⊔ K') = Gal K ⊓ Gal K' := IntermediateField.fixingSubgroup_sup

end ConjugationIntegrality
end NormFunctor
end
end
section

open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation NumberField
open FramedDeformation (BlockMatrix₃)

noncomputable section
namespace NormFunctor
namespace InducedBlockMatrices
variable {m : ℕ} {A : Type} [CommRing A]

def indBlk (L : Fld) (c : G) (B C : Matrix (Fin m) (Fin m) A) (ρ : G → Matrix (Fin m) (Fin m) A) (g : G) : BlockMatrix₃ m A :=
  if g ∈ Gal L then Matrix.fromBlocks (ρ g) 0 0 (C * ρ (c * g * c) * B)
  else Matrix.fromBlocks 0 (ρ (g * c) * B) (C * ρ (c * g)) 0

variable {L : Fld} {c : G} {B C : Matrix (Fin m) (Fin m) A} {ρ : G → Matrix (Fin m) (Fin m) A}

theorem ind_in {g : G} (hg : g ∈ Gal L) :
    indBlk L c B C ρ g = Matrix.fromBlocks (ρ g) 0 0 (C * ρ (c * g * c) * B) := by
  rw [indBlk, if_pos hg]

theorem ind_out {g : G} (hg : g ∉ Gal L) :
    indBlk L c B C ρ g = Matrix.fromBlocks 0 (ρ (g * c) * B) (C * ρ (c * g)) 0 := by
  rw [indBlk, if_neg hg]

theorem conj_mul_of_mul_self_eq_one (hcc : c * c = 1) (g h : G) : c * (g * h) * c = c * g * c * (c * h * c) := by
  calc c * (g * h) * c = c * g * (c * c) * h * c := by rw [hcc]; simp only [mul_assoc, one_mul]
    _ = c * g * c * (c * h * c) := by simp only [mul_assoc]

theorem mul_mul_eq_conj_mul_of_mul_self_eq_one (hcc : c * c = 1) (g h : G) : c * (g * h) = c * g * c * (c * h) := by
  calc c * (g * h) = c * g * (c * c) * h := by rw [hcc]; simp only [mul_assoc, one_mul]
    _ = c * g * c * (c * h) := by simp only [mul_assoc]

theorem mul_mul_eq_mul_conj_of_mul_self_eq_one (hcc : c * c = 1) (g h : G) : g * h * c = g * c * (c * h * c) := by
  calc g * h * c = g * (c * c) * h * c := by rw [hcc]; simp only [mul_assoc, one_mul]
    _ = g * c * (c * h * c) := by simp only [mul_assoc]

theorem mul_eq_mul_mul_mul_of_mul_self_eq_one (hcc : c * c = 1) (g h : G) : g * h = g * c * (c * h) := by
  calc g * h = g * (c * c) * h := by rw [hcc]; simp only [mul_assoc, one_mul]
    _ = g * c * (c * h) := by simp only [mul_assoc]

theorem mul_mul_mul_eq_mul_mul_assoc (g h : G) : c * (g * h) * c = c * g * (h * c) := by
  simp only [mul_assoc]

theorem ind_hom {F : Fld} (hC : CM F L) (hcF : c ∈ Gal F) (hcL : c ∉ Gal L) (hcc : c * c = 1)
    (hBC : B * C = 1) (hρ : IsHom (Gal L) ρ) : IsHom (Gal F) (indBlk L c B C ρ) := by
  have hci : c⁻¹ = c := ComplexConjugationBasics.inv_eq hcc
  have cj : ∀ {g}, g ∈ Gal L → c * g * c ∈ Gal L := fun {g} hg => by
    have := (ComplexConjugationBasics.conj_mem hC hcF hcL (g := g)).1 hg; rwa [hci] at this
  have bc : ∀ X Y : Matrix (Fin m) (Fin m) A, X * B * (C * Y) = X * Y := fun X Y => by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc B, hBC, Matrix.one_mul]
  intro g hgF h hhF
  by_cases hg : g ∈ Gal L <;> by_cases hh : h ∈ Gal L
  · rw [ind_in hg, ind_in hh, ind_in (mul_mem hg hh), Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    rw [hρ g hg h hh, conj_mul_of_mul_self_eq_one hcc, hρ _ (cj hg) _ (cj hh)]
    congr 1
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc B C, hBC, Matrix.one_mul]
  · have hgh : g * h ∉ Gal L := fun H => hh ((ComplexConjugationBasics.mem_mul_iff' hg).1 H)
    have hhc := ComplexConjugationBasics.off_mul hC hcF hcL hhF hh
    have hch := ComplexConjugationBasics.off_mul' hC hcF hcL hhF hh
    rw [ind_in hg, ind_out hh, ind_out hgh, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    rw [show g * h * c = g * (h * c) by simp only [mul_assoc], hρ g hg _ hhc, mul_mul_eq_conj_mul_of_mul_self_eq_one hcc, hρ _ (cj hg) _ hch,
      ← Matrix.mul_assoc, bc]
    simp only [Matrix.mul_assoc]
  · have hgh : g * h ∉ Gal L := fun H => hg ((ComplexConjugationBasics.mem_mul_iff hh).1 H)
    have hgc := ComplexConjugationBasics.off_mul hC hcF hcL hgF hg
    have hcg := ComplexConjugationBasics.off_mul' hC hcF hcL hgF hg
    rw [ind_out hg, ind_in hh, ind_out hgh, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    rw [mul_mul_eq_mul_conj_of_mul_self_eq_one hcc, hρ _ hgc _ (cj hh), show c * (g * h) = c * g * h by simp only [mul_assoc], hρ _ hcg _ hh]
    congr 1
    · simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc B C, hBC, Matrix.one_mul]
    · rw [Matrix.mul_assoc]
  · have hgh : g * h ∈ Gal L := hC.two g hgF h hhF hg hh
    have hgc := ComplexConjugationBasics.off_mul hC hcF hcL hgF hg
    have hcg := ComplexConjugationBasics.off_mul' hC hcF hcL hgF hg
    have hhc := ComplexConjugationBasics.off_mul hC hcF hcL hhF hh
    have hch := ComplexConjugationBasics.off_mul' hC hcF hcL hhF hh
    rw [ind_out hg, ind_out hh, ind_in hgh, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    congr 1
    · rw [bc, ← hρ _ hgc _ hch, ← mul_eq_mul_mul_mul_of_mul_self_eq_one hcc]
    · rw [mul_mul_mul_eq_mul_mul_assoc, hρ _ hcg _ hhc]
      simp only [Matrix.mul_assoc]

theorem ind_one (hcc : c * c = 1) (hCB : C * B = 1) (h1 : ρ 1 = 1) : indBlk L c B C ρ 1 = 1 := by
  rw [ind_in (one_mem _), mul_one, hcc, h1, Matrix.mul_one, hCB, Matrix.fromBlocks_one]

theorem blk_pow (X Y : Matrix (Fin m) (Fin m) A) (j : ℕ) :
    (Matrix.fromBlocks X 0 0 Y) ^ j = Matrix.fromBlocks (X ^ j) 0 0 (Y ^ j) := by
  induction j with
  | zero => simp [Matrix.fromBlocks_one]
  | succ j ih =>
    rw [pow_succ, ih, Matrix.fromBlocks_multiply, pow_succ, pow_succ]
    simp

theorem smooth_inducedBlock {F : Fld} (hC : CM F L) (hcF : c ∈ Gal F) (hcL : c ∉ Gal L) (hcc : c * c = 1) (hCB : C * B = 1)
    (hs : Sm (Gal L) ρ) : Sm (Gal F) (indBlk L c B C ρ) := by
  obtain ⟨N, fN, hN⟩ := hs
  obtain ⟨N1, fN1, hN1⟩ := ConjugationIntegrality.exists_finiteDimensional_conj_mem_gal N c
  have fL := hC.fd
  refine ⟨N ⊔ (L ⊔ N1), inferInstance, fun g _ hg => ?_⟩
  rw [ConjugationIntegrality.gal_sup, ConjugationIntegrality.gal_sup] at hg
  obtain ⟨hgN, hgL, hg1⟩ := hg
  have hci : c⁻¹ = c := ComplexConjugationBasics.inv_eq hcc
  have hcg : c * g * c ∈ Gal L := by
    have := (ComplexConjugationBasics.conj_mem hC hcF hcL (g := g)).1 hgL; rwa [hci] at this
  have hcgN : c * g * c ∈ Gal N := by have := hN1 g hg1; rwa [hci] at this
  rw [ind_in hgL, hN g hgL hgN, hN _ hcg hcgN, Matrix.mul_one, hCB, Matrix.fromBlocks_one]

end InducedBlockMatrices
end NormFunctor
end
end
section

open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation NumberField
open FramedDeformation (BlockMatrix₃ HasRepresentativeNear Trc IsBlockInducedHom)

noncomputable section
namespace NormFunctor
namespace BlockApproximation
variable {m : ℕ} {A : Type} [CommRing A] {pol : Prop} {F L : Fld} {a : G → A} {R : G → BlockMatrix₃ m A} {c : G}

theorem seed_c (h : IsBlockInducedHom pol L (Gal F) a R) (hcF : c ∈ Gal F) (hcL : c ∉ Gal L) (hcc : c * c = 1) :
    R c = Matrix.fromBlocks 0 (R c).toBlocks₁₂ (R c).toBlocks₂₁ 0 ∧
      (R c).toBlocks₁₂ * (R c).toBlocks₂₁ = 1 ∧ (R c).toBlocks₂₁ * (R c).toBlocks₁₂ = 1 := by
  obtain ⟨h11, h22⟩ := h.od c hcF hcL
  have e : R c = Matrix.fromBlocks 0 (R c).toBlocks₁₂ (R c).toBlocks₂₁ 0 := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks (R c)]
    rw [h11, h22]
  refine ⟨e, ?_⟩
  have sq : R c * R c = 1 := by rw [← h.hom c hcF c hcF, hcc, h.one]
  rw [e, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one] at sq
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add] at sq
  have := Matrix.fromBlocks_inj.1 sq
  exact ⟨this.1, this.2.2.2⟩

theorem seed_in (h : IsBlockInducedHom pol L (Gal F) a R) (hC : CM F L) (hcF : c ∈ Gal F) (hcL : c ∉ Gal L) (hcc : c * c = 1)
    {g : G} (hg : g ∈ Gal L) :
    (R g).toBlocks₂₂ = (R c).toBlocks₂₁ * (R (c * g * c)).toBlocks₁₁ * (R c).toBlocks₁₂ := by
  have hci : c⁻¹ = c := ComplexConjugationBasics.inv_eq hcc
  have hcg : c * g * c ∈ Gal L := by
    have := (ComplexConjugationBasics.conj_mem hC hcF hcL (g := g)).1 hg; rwa [hci] at this
  have hgF : c * g * c ∈ Gal F := ComplexConjugationBasics.gal_le hC.le hcg
  have e : R g = R c * R (c * g * c) * R c := by
    rw [← h.hom _ hcF _ hgF, ← h.hom _ (mul_mem hcF hgF) _ hcF]
    congr 1
    calc g = (c * c) * g * (c * c) := by rw [hcc, one_mul, mul_one]
      _ = c * (c * g * c) * c := by simp only [mul_assoc]
  obtain ⟨e12, e21⟩ := h.ev _ hgF hcg
  have eX : R (c * g * c) = Matrix.fromBlocks (R (c * g * c)).toBlocks₁₁ 0 0 (R (c * g * c)).toBlocks₂₂ := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks (R (c * g * c))]
    rw [e12, e21]
  rw [e, eX, (seed_c h hcF hcL hcc).1, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp [Matrix.mul_assoc]

theorem seed_out (h : IsBlockInducedHom pol L (Gal F) a R) (hC : CM F L) (hcF : c ∈ Gal F) (hcL : c ∉ Gal L) (hcc : c * c = 1)
    {g : G} (hgF : g ∈ Gal F) (hg : g ∉ Gal L) :
    (R g).toBlocks₁₂ = (R (g * c)).toBlocks₁₁ * (R c).toBlocks₁₂ ∧
      (R g).toBlocks₂₁ = (R c).toBlocks₂₁ * (R (c * g)).toBlocks₁₁ := by
  have hgc : g * c ∈ Gal L := ComplexConjugationBasics.off_mul hC hcF hcL hgF hg
  have hgcF : g * c ∈ Gal F := mul_mem hgF hcF
  have e : R g = R (g * c) * R c := by
    rw [← h.hom _ hgcF _ hcF, mul_assoc, hcc, mul_one]
  obtain ⟨e12, e21⟩ := h.ev _ hgcF hgc
  have e22 := seed_in h hC hcF hcL hcc hgc
  rw [show c * (g * c) * c = c * g by rw [mul_assoc, mul_assoc, hcc, mul_one]] at e22
  have eX : R (g * c) = Matrix.fromBlocks (R (g * c)).toBlocks₁₁ 0 0 (R (g * c)).toBlocks₂₂ := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks (R (g * c))]
    rw [e12, e21]
  obtain ⟨ec, hBC, -⟩ := seed_c h hcF hcL hcc
  rw [e, eX, ec, Matrix.fromBlocks_multiply, e22]
  simp only [Matrix.toBlocks_fromBlocks₁₂, Matrix.toBlocks_fromBlocks₂₁, Matrix.mul_zero, Matrix.zero_mul,
    add_zero, zero_add]
  refine ⟨rfl, ?_⟩
  simp only [Matrix.mul_assoc, hBC, Matrix.mul_one]

variable {l : ℕ} [Fact l.Prime] {E E' : Cf l} {K : ℕ} {ε : ℝ}

theorem approx_of_toBlocks (x : BlockMatrix₃ m (Trc E' K)) (X : BlockMatrix₃ m (OE E))
    (h11 : ∀ i j, HasRepresentativeNear ε (x.toBlocks₁₁ i j) (X.toBlocks₁₁ i j : Ql l))
    (h12 : ∀ i j, HasRepresentativeNear ε (x.toBlocks₁₂ i j) (X.toBlocks₁₂ i j : Ql l))
    (h21 : ∀ i j, HasRepresentativeNear ε (x.toBlocks₂₁ i j) (X.toBlocks₂₁ i j : Ql l))
    (h22 : ∀ i j, HasRepresentativeNear ε (x.toBlocks₂₂ i j) (X.toBlocks₂₂ i j : Ql l)) : ∀ i j, HasRepresentativeNear ε (x i j) (X i j : Ql l) := by
  rintro (i | i) (j | j)
  · exact h11 i j
  · exact h12 i j
  · exact h21 i j
  · exact h22 i j

theorem approx_zero_of_nonneg (hε : 0 ≤ ε) : HasRepresentativeNear ε (0 : Trc E' K) ((0 : OE E) : Ql l) :=
  ⟨0, map_zero _, by simpa using hε⟩

end BlockApproximation
end NormFunctor
end
end
section

open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation NumberField
open FramedDeformation (BlockMatrix₃ HasRepresentativeNear Trc IsBlockInducedHom)

noncomputable section
namespace NormFunctor
namespace InducedGaloisPoint

theorem grInd_holds : NormFunctor.C.GrInd := by
  intro l _ E m q n D R' 𝒯 Q ε E' hE K t δ ρ hD polarization_condition hF hQ hT hR hM
  have hC := hD.cm
  have fL := hC.fd
  have fF : FiniteDimensional ℚ D.F := hC.tr.1
  have : NumberField D.F := ⟨⟩
  obtain ⟨v⟩ : Nonempty (InfinitePlace D.F) := inferInstance
  have hcF : (D.c v : G) ∈ Gal D.F := (D.c v).2
  have hcc : (D.c v : G) * (D.c v : G) = 1 := ComplexConjugationBasics.conj_sq (hD.conj v)
  have hcL : (D.c v : G) ∉ Gal D.L := hC.cx _ (ComplexConjugationBasics.conj_gc (hD.conj v))
  generalize (D.c v : G) = c at hcF hcc hcL
  have hci : c⁻¹ = c := ComplexConjugationBasics.inv_eq hcc
  have cj : ∀ g, g ∈ Gal D.L ↔ c * g * c ∈ Gal D.L := fun g => by
    have := ComplexConjugationBasics.conj_mem hC hcF hcL (g := g); rwa [hci] at this
  have gh := hD.lift.gh
  obtain ⟨-, hBC', hCB'⟩ := BlockApproximation.seed_c gh hcF hcL hcc
  have hBC : ((D.R' c).toBlocks₁₂.map (ConjugationIntegrality.integersToTruncation hE K)) * ((D.R' c).toBlocks₂₁.map (ConjugationIntegrality.integersToTruncation hE K)) = 1 := by
    rw [← Matrix.map_mul, hBC', Matrix.map_one _ (map_zero _) (map_one _)]
  have hCB : ((D.R' c).toBlocks₂₁.map (ConjugationIntegrality.integersToTruncation hE K)) * ((D.R' c).toBlocks₁₂.map (ConjugationIntegrality.integersToTruncation hE K)) = 1 := by
    rw [← Matrix.map_mul, hCB', Matrix.map_one _ (map_zero _) (map_one _)]
  have hε : 0 ≤ ε := by
    obtain ⟨o, -, h⟩ := hM.near 1 (one_mem _) ⟨0, hD.pos⟩ ⟨0, hD.pos⟩
    exact (norm_nonneg _).trans h
  have hρR : ∀ g ∈ Gal D.L, ∀ i j, HasRepresentativeNear ε (ρ g i j) ((D.R' g).toBlocks₁₁ i j : Ql l) := fun g hg i j => by
    have := hM.near g hg i j
    rw [← hR g hg] at this
    exact this
  have m1 : ((1 : Matrix (Fin m) (Fin m) (OE E)).map (ConjugationIntegrality.integersToTruncation hE K)) = 1 := Matrix.map_one _ (map_zero _) (map_one _)
  have hout : ∀ P, GreenbergWilesCohomology.Out D.F D.T P → GreenbergWilesCohomology.Out (kp D.L) D.T P := fun P h => by rw [← hF]; exact h
  refine ⟨InducedBlockMatrices.indBlk D.L c ((D.R' c).toBlocks₁₂.map (ConjugationIntegrality.integersToTruncation hE K)) ((D.R' c).toBlocks₂₁.map (ConjugationIntegrality.integersToTruncation hE K)) ρ,
    { gh := ⟨InducedBlockMatrices.ind_hom hC hcF hcL hcc hBC hM.hom, InducedBlockMatrices.ind_one hcc hCB hM.one, fun g _ hg => ?_,
        fun g _ hg => ?_, fun h => absurd h polarization_condition⟩
      sm := InducedBlockMatrices.smooth_inducedBlock hC hcF hcL hcc hCB hM.sm
      unr := ?_
      near := ?_
      frob := ?_
      tame := ?_
      conj := ?_
      box := ?_ }, fun g hg => by rw [InducedBlockMatrices.ind_in hg]; simp⟩
  · rw [InducedBlockMatrices.ind_in hg]; simp
  · rw [InducedBlockMatrices.ind_out hg]; simp
  · intro P hP houtP hQP g hg
    have hgL : g ∈ Gal D.L := hC.unr P hP hg
    have h1 : ρ g = 1 := hM.unr P hP (hout P houtP) (fun i hs => hQP i (ComplexConjugationBasics.same_mono hC.le hs)) g ⟨hg.1, hgL⟩
    have h2 : ρ (c * g * c) = 1 := by
      refine hM.unr (c • P) (ComplexConjugationBasics.smul_max c hP) (hout _ (ComplexConjugationBasics.out_smul hcF houtP))
        (fun i hs => hQP i (ComplexConjugationBasics.same_smul hcF (ComplexConjugationBasics.same_mono hC.le hs))) (c * g * c) ⟨?_, (cj g).1 hgL⟩
      have := ComplexConjugationBasics.conj_mem_inertia_smul₃ c hg.1; rwa [hci] at this
    rw [InducedBlockMatrices.ind_in hgL, h1, h2, Matrix.mul_one, hCB, Matrix.fromBlocks_one]
  · intro g hgF
    by_cases hg : g ∈ Gal D.L
    · obtain ⟨e12, e21⟩ := gh.ev g hgF hg
      have e22 := BlockApproximation.seed_in gh hC hcF hcL hcc hg
      rw [InducedBlockMatrices.ind_in hg]
      refine BlockApproximation.approx_of_toBlocks _ _ ?_ ?_ ?_ ?_
      · simpa using hρR g hg
      · intro i j; rw [e12]; simpa using BlockApproximation.approx_zero_of_nonneg (E := E) hε
      · intro i j; rw [e21]; simpa using BlockApproximation.approx_zero_of_nonneg (E := E) hε
      · intro i j; rw [e22, Matrix.toBlocks_fromBlocks₂₂]
        exact ConjugationIntegrality.approx_mul_mul_apply hE hε _ _ _ _ (hρR _ ((cj g).1 hg)) i j
    · obtain ⟨e11, e22⟩ := gh.od g hgF hg
      obtain ⟨e12, e21⟩ := BlockApproximation.seed_out gh hC hcF hcL hcc hgF hg
      have hgc := ComplexConjugationBasics.off_mul hC hcF hcL hgF hg
      have hcg := ComplexConjugationBasics.off_mul' hC hcF hcL hgF hg
      rw [InducedBlockMatrices.ind_out hg]
      refine BlockApproximation.approx_of_toBlocks _ _ ?_ ?_ ?_ ?_
      · intro i j; rw [e11]; simpa using BlockApproximation.approx_zero_of_nonneg (E := E) hε
      · intro i j; rw [e12, Matrix.toBlocks_fromBlocks₁₂]
        have := ConjugationIntegrality.approx_mul_mul_apply hE hε _ _ 1 ((D.R' c).toBlocks₁₂) (hρR _ hgc) i j
        rwa [m1, Matrix.one_mul, Matrix.one_mul] at this
      · intro i j; rw [e21, Matrix.toBlocks_fromBlocks₂₁]
        have := ConjugationIntegrality.approx_mul_mul_apply hE hε _ _ ((D.R' c).toBlocks₂₁) 1 (hρR _ hcg) i j
        rwa [m1, Matrix.mul_one, Matrix.mul_one] at this
      · intro i j; rw [e22]; simpa using BlockApproximation.approx_zero_of_nonneg (E := E) hε
  · intro i
    have hφ : Q.φ i ∈ Gal D.L := ((hQ.split i) (LocalLiftingRing.frob_loc fF (hQ.max i) (hQ.frob i))).1
    rw [InducedBlockMatrices.ind_in (inv_mem hφ), Matrix.toBlocks_fromBlocks₁₁]
    exact hM.frob i
  · intro i j
    have hφ : Q.φ i ∈ Gal D.L := ((hQ.split i) (LocalLiftingRing.frob_loc fF (hQ.max i) (hQ.frob i))).1
    have hτ : Q.τ i ∈ Gal D.L := hC.unr _ (hQ.max i) (hQ.tame i).1
    rw [InducedBlockMatrices.ind_in hτ, InducedBlockMatrices.ind_in (inv_mem hφ), Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₁₁]
    exact hM.tame i j
  · intro _ i
    have hτ : Q.τ i ∈ Gal D.L := hC.unr _ (hQ.max i) (hQ.tame i).1
    have hns : ∀ j, ¬ Same D.L (Q.P j) (c • Q.P i) := by
      intro j hs
      have hji := hQ.inj j i (ComplexConjugationBasics.same_smul hcF (ComplexConjugationBasics.same_mono hC.le hs))
      subst hji
      obtain ⟨h, hh, e⟩ := hs
      have hd : h⁻¹ * c ∈ AutomorphyLiftingStatement.loc D.F (Q.P j) := by
        refine Subgroup.mem_inf.2 ⟨?_, (Gal D.F).mul_mem ((Gal D.F).inv_mem (ComplexConjugationBasics.gal_le hC.le hh)) hcF⟩
        show h⁻¹ * c ∈ MulAction.stabilizer G (Q.P j)
        rw [MulAction.mem_stabilizer_iff, mul_smul, e, inv_smul_smul]
      have := ((hQ.split j) hd).1
      exact hcL (by simpa using mul_mem hh this)
    have h1 : ρ (c * Q.τ i * c) = 1 := by
      refine hM.unr (c • Q.P i) (ComplexConjugationBasics.smul_max c (hQ.max i)) (hout _ (ComplexConjugationBasics.out_smul hcF (hQ.out i))) hns
        (c * Q.τ i * c) ⟨?_, (cj _).1 hτ⟩
      have := ComplexConjugationBasics.conj_mem_inertia_smul₃ c (hQ.tame i).1.1; rwa [hci] at this
    rw [InducedBlockMatrices.ind_in hτ, Matrix.toBlocks_fromBlocks₂₂, h1, Matrix.mul_one, hCB]
  · intro P hPT hl
    have hP : P.IsMaximal := hD.reps.1 P hPT
    refine ⟨?_, ?_⟩
    · refine hT D.L 1 P E' K 1 1 ρ _ fL (fun g => by simp) (Matrix.one_mul 1) (fun g hg => ?_)
        (by rw [one_smul]; exact hM.box P hP hl)
      rw [InducedBlockMatrices.ind_in hg.2]; simp
    · refine hT D.L c P E' K _ _ ρ _ fL (fun g => ComplexConjugationBasics.conj_mem hC hcF hcL) hBC (fun g hg => ?_)
        (hM.box _ (ComplexConjugationBasics.smul_max c hP) (ComplexConjugationBasics.nat_mem c hl))
      rw [InducedBlockMatrices.ind_in hg.2, hci]; simp

end InducedGaloisPoint
end NormFunctor
end
end
section

open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation NumberField
open FramedDeformation (BlockMatrix₃ Trc LocalRepCondition IsIdentityComponentMultiplierOne)
open FramedDeformation.CrystallineBox (Small)

noncomputable section
namespace NormFunctor
namespace CongruenceCloseness
variable {l : ℕ} [Fact l.Prime]

theorem p_le : ‖(l : Ql l)‖ ≤ 1 := by
  have h : ‖(algebraMap ℚ_[l] (Ql l)) (l : ℚ_[l])‖ = ‖(l : ℚ_[l])‖ := norm_algebraMap' _ _
  rw [map_natCast] at h
  rw [h]; simpa using PadicInt.norm_le_one (l : ℤ_[l])

theorem smul_le (a : ℤ_[l]) (x : Ql l) : ‖a • x‖ ≤ ‖x‖ := by
  have h : a • x = (a : ℚ_[l]) • x := rfl
  rw [h, norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one a)

variable {α β : Type}

theorem small_add {K : ℕ} {X Y : Matrix α β (Ql l)} (hX : Small K X) (hY : Small K Y) : Small K (X + Y) :=
  fun i j => (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hX i j) (hY i j))

theorem small_mono {K K' : ℕ} (h : K ≤ K') {X : Matrix α β (Ql l)} (hX : Small K' X) : Small K X :=
  fun i j => (hX i j).trans (pow_le_pow_of_le_one (norm_nonneg _) p_le h)

theorem small_sum (c : G →₀ ℤ_[l]) {K : ℕ} (M : G → Matrix α α (Ql l)) (h : ∀ g ∈ c.support, Small K (M g)) :
    Small K (c.sum fun g a => a • M g) := fun i j => by
  simp only [Finsupp.sum, Matrix.sum_apply, Matrix.smul_apply]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
    fun x hx => (smul_le _ _).trans (h x hx i j)

theorem sum_add (c : G →₀ ℤ_[l]) (M N : G → Matrix α α (Ql l)) :
    (c.sum fun g a => a • (M g + N g)) = (c.sum fun g a => a • M g) + c.sum fun g a => a • N g := by
  simp only [smul_add, Finsupp.sum_add]

theorem sum_conj [Fintype α] (c : G →₀ ℤ_[l]) (M : G → Matrix α α (Ql l)) (U V : Matrix α α (Ql l)) :
    (c.sum fun g a => a • (U * M g * V)) = U * (c.sum fun g a => a • M g) * V := by
  simp only [Finsupp.sum, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]

theorem sum_congr (c : G →₀ ℤ_[l]) (M N : G → Matrix α α (Ql l)) (h : ∀ g ∈ c.support, M g = N g) :
    (c.sum fun g a => a • M g) = c.sum fun g a => a • N g :=
  Finsupp.sum_congr fun g hg => by rw [h g hg]

theorem mk_close {E' : Cf l} {K : ℕ} (a b : OE E') (h : mkT E' K a = mkT E' K b) :
    ‖(a : Ql l) - b‖ ≤ ‖(l : Ql l)‖ ^ K := by
  have hm : a - b ∈ Ideal.span {(l : OE E') ^ K} := Ideal.Quotient.eq.1 h
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 hm
  have e : (a : Ql l) - b = (y : Ql l) * (l : Ql l) ^ K := by
    have := congrArg (OE E').subtype hy
    simp only [map_mul, map_pow, map_natCast, map_sub] at this
    exact this.symm
  rw [e, norm_mul, norm_pow]
  exact mul_le_of_le_one_left (by positivity) (ConjugationIntegrality.norm_coe_integers_le_one₅ y)

end CongruenceCloseness
end NormFunctor
end
end
section

open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation NumberField
open FramedDeformation (BlockMatrix₃ Trc LocalRepCondition)
open FramedDeformation.CrystallineBox (Small)

noncomputable section
namespace NormFunctor
namespace LocalConjugationBoxTransport
variable {l : ℕ} [Fact l.Prime] {m : ℕ}

theorem loc_conj {k : Fld} {γ : G} (hγ : ∀ g, g ∈ Gal k ↔ γ * g * γ⁻¹ ∈ Gal k) {P : Ideal Zb} (g : G) :
    g ∈ AutomorphyLiftingStatement.loc k P ↔ γ * g * γ⁻¹ ∈ AutomorphyLiftingStatement.loc k (γ • P) := by
  have e : (γ * g * γ⁻¹) • (γ • P) = γ • (g • P) := by rw [mul_smul, mul_smul, inv_smul_smul]
  constructor
  · rintro ⟨hd, hg⟩
    refine ⟨?_, (hγ g).1 hg⟩
    show _ ∈ MulAction.stabilizer G _
    have hd' : g • P = P := hd
    rw [MulAction.mem_stabilizer_iff, e, hd']
  · rintro ⟨hd, hg⟩
    refine ⟨?_, (hγ g).2 hg⟩
    have hd' : (γ * g * γ⁻¹) • (γ • P) = γ • P := hd
    rw [e] at hd'
    exact MulAction.injective γ hd'

def lift {E' : Cf l} {K : ℕ} {α β : Type} (X : Matrix α β (Trc E' K)) : Matrix α β (OE E') :=
  X.map fun x => (Ideal.Quotient.mk_surjective x).choose

theorem lift_map {E' : Cf l} {K : ℕ} {α β : Type} (X : Matrix α β (Trc E' K)) : (lift X).map (mkT E' K) = X := by
  ext i j
  exact (Ideal.Quotient.mk_surjective (X i j)).choose_spec

theorem trT_box (hBL : FramedDeformation.T.BoxLaw) {lo hi : ℤ} (hle : lo ≤ hi) : TrT (torBox l m lo hi) := by
  intro k γ P E' K B C ρ ρ₂ fk hγ hBC hρ₂ h𝒯
  obtain ⟨κ, hκ, nn, σ, D, hD, hcl, hbox, hrel⟩ := h𝒯
  have sub : (fun g => γ * g * γ⁻¹) ⁻¹' D ⊆ AutomorphyLiftingStatement.loc k P := fun g hg => (loc_conj hγ g).2 (hD hg)
  refine ⟨κ, hκ, nn, fun j g => σ j (γ * g * γ⁻¹), (fun g => γ * g * γ⁻¹) ⁻¹' D, sub, ?_, ?_, ?_⟩
  · intro g hg
    let h : G ≃ₜ G := (Homeomorph.mulLeft γ).trans (Homeomorph.mulRight γ⁻¹)
    show g ∈ closure (h ⁻¹' D)
    rw [← h.preimage_closure]
    exact hcl ((loc_conj hγ g).1 hg)
  · intro j
    have hTr := (hBL l (nn j) lo hi hle).2.1
    have := hTr γ⁻¹ k k (γ • P) (σ j) (fun g => σ j (γ * g * γ⁻¹)) fk fk (fun g => by
        rw [inv_inv]
        have := hγ (γ⁻¹ * g * γ)
        rw [show γ * (γ⁻¹ * g * γ) * γ⁻¹ = g by group] at this
        exact this.symm) (fun g _ => by
        rw [show γ * (γ⁻¹ * g * γ⁻¹⁻¹) * γ⁻¹ = g by group]) (hbox j)
    rw [inv_smul_smul] at this
    exact this
  · intro cc hsupp hrel' ρ' hρ'
    have hf : Function.Injective fun g : G => γ * g * γ⁻¹ := fun a b h => by simpa using h
    let cc' := cc.mapDomain fun g => γ * g * γ⁻¹
    have hsupp' : ∀ g ∈ cc'.support, g ∈ D := by
      intro g hg
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hg)
      exact hsupp a ha
    have hrel'' : ∀ j, (cc'.sum fun g a => a • (gen (σ j) g).val) = 0 := fun j => by
      rw [Finsupp.sum_mapDomain_index_inj hf]
      exact hrel' j
    have hs := hrel cc' hsupp' hrel'' (fun g => lift (ρ g)) (fun g _ => lift_map _)
    rw [Finsupp.sum_mapDomain_index_inj hf] at hs
    let U := (lift C).map ((↑) : OE E' → Ql l)
    let V := (lift B).map ((↑) : OE E' → Ql l)
    let M : G → Matrix (Fin m) (Fin m) (Ql l) := fun g => (lift (ρ (γ * g * γ⁻¹))).map ((↑) : OE E' → Ql l)
    let Er : G → Matrix (Fin m) (Fin m) (Ql l) := fun g => (ρ' g).map ((↑) : OE E' → Ql l) - U * M g * V
    have hsum : (cc.sum fun g a => a • (ρ' g).map ((↑) : OE E' → Ql l)) =
        U * (cc.sum fun g a => a • M g) * V + cc.sum fun g a => a • Er g := by
      rw [← CongruenceCloseness.sum_conj, ← CongruenceCloseness.sum_add]
      exact CongruenceCloseness.sum_congr _ _ _ fun g _ => by simp only [Er]; abel
    have hEr : ∀ g ∈ cc.support, Small K (Er g) := by
      intro g hg
      have hloc := sub (hsupp g hg)
      have e1 : (ρ' g).map (mkT E' K) = (lift C * lift (ρ (γ * g * γ⁻¹)) * lift B).map (mkT E' K) := by
        rw [hρ' g (hsupp g hg), hρ₂ g hloc, Matrix.map_mul, Matrix.map_mul, lift_map, lift_map, lift_map]
      have e2 : U * M g * V = (lift C * lift (ρ (γ * g * γ⁻¹)) * lift B).map (OE E').subtype := by
        rw [Matrix.map_mul, Matrix.map_mul]
        rfl
      intro i j
      simp only [Er, e2, Matrix.sub_apply]
      exact CongruenceCloseness.mk_close _ _ (congrFun (congrFun e1 i) j)
    rw [hsum]
    refine CongruenceCloseness.small_add (fun i j => ConjugationIntegrality.norm_mul_mul_apply_le₅ (by positivity) _ _ _ (fun a b => ConjugationIntegrality.norm_coe_integers_le_one₅ _)
      (fun a b => ConjugationIntegrality.norm_coe_integers_le_one₅ _) hs i j) (CongruenceCloseness.small_sum cc Er hEr)

end LocalConjugationBoxTransport
end NormFunctor
end
end
