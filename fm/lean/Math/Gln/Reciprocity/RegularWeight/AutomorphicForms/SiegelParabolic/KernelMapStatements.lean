import Gln.Reciprocity.RegularWeight.ClassFieldTheory.RayClassCharacters.Statements
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriHecke.BruhatDecomposition
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.LevelIdeal
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.LevelCochains.FunctionSpaces
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.CochainTowers.ScalarComposite
section

open ChangeOfWeight Filter NumberField MvPolynomial CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open LocalLiftingRing (Cf OE)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL dbl IsLev)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ siegel)
open NormFunctor (LvJ levelAwayFromPrime opS IsHyperspecialOutsideLevel IwahoriPowerSubgroupPi piQ diamondElementPi GQ)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
def kernelSum {Z Z' V : Type} [AddCommGroup V] (k : Z' → Multiset Z) (f : Z → V) : Z' → V := fun z' => ((k z').map f).sum
section
variable {F O A Γ ℋ ℋ' Z Z' : Type} [Field F] [NumberField F] [CommRing O] [CommRing A] [Algebra O A] [Group Γ] [Group ℋ] [Group ℋ']
  [MulAction ℋ Z] [MulAction Γ Z] [MulAction ℋ' Z'] [MulAction Γ Z'] {l q m h : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U}
  {𝒬 : GlobalLevelData Λ m ℋ} {𝒬' : GlobalLevelData Λ m ℋ'} {J : Ideal A} {η : Fin h → A} {c : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m}
def IsEquivariantKernel (𝒬 : GlobalLevelData Λ m ℋ) (𝒬' : GlobalLevelData Λ m ℋ') (Γ : Type) [Group Γ] [MulAction Γ Z] [MulAction Γ Z'] (k : Z' → Multiset Z) : Prop :=
  ∀ n (V : Type) [AddCommGroup V] (f : Z → V), (∀ x ∈ (𝒬.D n).lev ⊥, ∀ z, f (x • z) = f z) →
    (∀ x ∈ (𝒬'.D n).lev ⊥, ∀ z', kernelSum k f (x • z') = kernelSum k f z') ∧
    (∀ g z', kernelSum k (fun z => f ((𝒬.D n).j g • z)) z' = kernelSum k f ((𝒬'.D n).j g • z')) ∧
    ∀ (γ : Γ) z', kernelSum k (fun z => f (γ • z)) z' = kernelSum k f (γ • z')
def KerOp (𝒬 : GlobalLevelData Λ m ℋ) (𝒬' : GlobalLevelData Λ m ℋ') (k : Z' → Multiset Z) (n : ℕ) (i : 𝒬.I n) (i' : 𝒬'.I n) : Prop :=
  ∀ (V : Type) [AddCommGroup V] (f : Z → V), (∀ x ∈ (𝒬.D n).lev ⊥, ∀ z, f (x • z) = f z) → ∀ z',
    kernelSum k (fun z => ((𝒬.X n i).map fun x => f (x⁻¹ • z)).sum) z' = ((𝒬'.X n i').map fun x => kernelSum k f (x⁻¹ • z')).sum
structure IsKernelInducedMap (Pk : CochainPackage 𝒬 J Γ Z η c) (Pk' : CochainPackage 𝒬' J Γ Z' η c) (k : Z' → Multiset Z)
    (τC : ∀ n X, ((Pk.𝒞.F n).obj X).V →+ ((Pk'.𝒞.F n).obj X).V) (τ : ∀ n X, ((Pk.𝒟.F n).obj X).V →+ ((Pk'.𝒟.F n).obj X).V) : Prop where
  val : ∀ n X x, Pk'.e n X (τC n X x) = kernelSum k (Pk.e n X x)
  natC : SemilinearNatMap Pk.𝒞 Pk'.𝒞 (IsIntertwined τC) τC
  nat : SemilinearNatMap Pk.𝒟 Pk'.𝒟 (IsIntertwined τ) τ
  cls : ∀ n X v x, Pk.i n X v = eliminationClass Pk.hE n X x → Pk'.i n X (τ n X v) = eliminationClass Pk'.hE n X (τC n X x)
  gen : ∀ n, (∀ a, IsIntertwined τC n (𝒬.o J n a) (𝒬'.o J n a)) ∧ (∀ z, IsIntertwined τC n (𝒬.δ J n z : 𝒬.R J n) (𝒬'.δ J n z : 𝒬'.R J n) ∧
    IsIntertwined τC n (𝒬.t J n z : 𝒬.R J n) (𝒬'.t J n z : 𝒬'.R J n) ∧ IsIntertwined τC n ((𝒬.t J n z)⁻¹ : (𝒬.R J n)ˣ).val ((𝒬'.t J n z)⁻¹ : (𝒬'.R J n)ˣ).val) ∧
    ∀ i i', KerOp 𝒬 𝒬' k n i i' → IsIntertwined τC n (𝒬.op J n i) (𝒬'.op J n i')
  inv : ∀ n r r', IsIntertwined τC n (InvariantRing.val _ _ r) (InvariantRing.val _ _ r') → IsIntertwined τ n r r'
  lev : ∀ n (X : ModuleCat.{0} A), Finite X → (∀ a (v : X), η a • v = 0) → ∀ v, Pk'.g n X (τ n X v) = kernelSum k (Pk.g n X v)
end
def Cor {A Γ : Type} [CommRing A] [Group Γ] {U : Ultrafilter ℕ} {R R' : ℕ → Type} [∀ n, CommRing (R n)] [∀ n, CommRing (R' n)]
    {𝒳 : PrimeToPFunctor A Γ U R} {𝒴 : PrimeToPFunctor A Γ U R'} (τ : ∀ n X, ((𝒳.F n).obj X).V →+ ((𝒴.F n).obj X).V) (τ' : ∀ n X, ((𝒴.F n).obj X).V →+ ((𝒳.F n).obj X).V)
    (n : ℕ) (r : R n) (r' : R' n) : Prop := IsIntertwined τ n r r' ∧ IsIntertwined τ' n r' r
def OccurrenceTransferHyp {A Γ : Type} [CommRing A] [Group Γ] {U : Ultrafilter ℕ} {R R' : ℕ → Type} [∀ n, CommRing (R n)] [∀ n, CommRing (R' n)]
    (𝒳 : PrimeToPFunctor A Γ U R) (𝒴 : PrimeToPFunctor A Γ U R') (τ : ∀ n X, ((𝒳.F n).obj X).V →+ ((𝒴.F n).obj X).V) (τ' : ∀ n X, ((𝒴.F n).obj X).V →+ ((𝒳.F n).obj X).V)
    (c₀ : ℕ) : Prop := SemilinearNatMap 𝒳 𝒴 (IsIntertwined τ) τ ∧ SemilinearNatMap 𝒴 𝒳 (IsIntertwined τ') τ' ∧ (∀ n X v, τ' n X (τ n X v) = (c₀ : R n) • v) ∧
  (∀ n r', ∃ r, Cor τ τ' n r r') ∧ ∀ n x, Cor τ τ' n (𝒳.s n x) (𝒴.s n x)
def extendLaurent {O : Type} [CommRing O] {q m : ℕ} (x : LaurentRingAtQ O q m) : LaurentRingAtQ O (q + q) m :=
  AddMonoidAlgebra.mapDomain (fun e y => Fin.addCases (motive := fun _ => ℤ) (fun i => e (i, y.2)) (fun _ => 0) y.1) x

namespace T
def KerMap : Prop := Desc → ForallPackage fun O A Γ F ℋ Z _ _ _ _ _ _ _ _ _ l q m h U Λ 𝒬 J η c Pk => ∀ (ℋ' Z' : Type) [Group ℋ'] [MulAction ℋ' Z']
  [MulAction Γ Z'] (𝒬' : GlobalLevelData Λ m ℋ') (Pk' : CochainPackage 𝒬' J Γ Z' η c) (k : Z' → Multiset Z), 0 < m → IsEquivariantKernel 𝒬 𝒬' Γ k → ∃ τC τ, IsKernelInducedMap Pk Pk' k τC τ
def PackageRestriction : Prop := ForallPackage fun O A Γ F ℋ Z _ _ _ _ _ _ _ _ _ l q m h U Λ 𝒬 J η c Pk => ∀ (Γ' : Type) [Group Γ'] [MulAction Γ' Z] (φ : Γ' →* Γ),
  (∀ (γ : Γ') (z : Z), γ • z = φ γ • z) → ∃ Pk' : CochainPackage 𝒬 J Γ' Z η c, Pk'.𝒟 = Pk.𝒟.inf φ ∧ Pk'.𝒞 = Pk.𝒞.inf φ
def ForallSiegelData (Φ : ∀ [Rank] (L : Fld) [NumberField L] [IsCMField L] (l q : ℕ) [Fact l.Prime] (U : Ultrafilter ℕ) (Λ : AuxiliaryLocalData L l q U)
    (Λ₂ : AuxiliaryLocalData L l (q + q) U) (S : Finset (Pl L)) (Jl : LvJ L Rank.r) (Jt : AutomorphicCohomology.LocalLevelFamily L) (𝒬t : GlobalLevelData Λ (2 * Rank.r) (hU l S Jt))
    (𝒬₂ : GlobalLevelData Λ₂ Rank.r (GLa L Rank.r)) (twistedPlaceIndex : ∀ n, 𝒬t.I n → Pl L × ℕ) (ix₂ : ∀ n, 𝒬₂.I n → Pl L × ℕ × Bool) (O E : Type) [CommRing O] [Field E]
    [Algebra O E] [Algebra ℚ_[l] E] (Lc : LocalDataAtPrime l O E) (pv : Lc.V → Pl L) (κ : ∀ v, Lc.K v ≃+* Fv L (pv v)), Glob Lc pv κ → Prop) : Prop :=
  ∀ [Rank] (L : Fld) [NumberField L] [IsCMField L] (l q : ℕ) [Fact l.Prime] (U : Ultrafilter ℕ) (Λ : AuxiliaryLocalData L l q U)
    (Λ₂ : AuxiliaryLocalData L l (q + q) U) (S : Finset (Pl L)) (Jl : LvJ L Rank.r) (Jt : AutomorphicCohomology.LocalLevelFamily L) (𝒬t : GlobalLevelData Λ (2 * Rank.r) (hU l S Jt))
    (𝒬₂ : GlobalLevelData Λ₂ Rank.r (GLa L Rank.r)) (twistedPlaceIndex : ∀ n, 𝒬t.I n → Pl L × ℕ) (ix₂ : ∀ n, 𝒬₂.I n → Pl L × ℕ × Bool) (O E : Type) [CommRing O] [Field E]
    [Algebra O E] [Algebra ℚ_[l] E] (Lc : LocalDataAtPrime l O E) (pv : Lc.V → Pl L) (κ : ∀ v, Lc.K v ≃+* Fv L (pv v)) (𝒢 : Glob Lc pv κ),
    0 < Rank.r → UnitaryLift.Unr L → IsLoc Lc pv κ → IsDbl Λ Λ₂ → UnitaryGlobalData 𝒬t twistedPlaceIndex → GeneralLinearGlobalData 𝒬₂ Jl ix₂ → CompatibleLevels l S Jl Jt 𝒢.prA 𝒢.sA →
    (∀ n i, ∀ a ≤ Rank.r, 0 < a → (∃ j, ix₂ n j = ((twistedPlaceIndex n i).1, a, true)) ∧ ∃ j, ix₂ n j = (cP (twistedPlaceIndex n i).1, a, false)) →
    Φ L l q U Λ Λ₂ S Jl Jt 𝒬t 𝒬₂ twistedPlaceIndex ix₂ O E Lc pv κ 𝒢
def ExistsUnipotentQuotient : Prop := ForallSiegelData fun {_} L _ _ l q _ U Λ Λ₂ S Jl Jt 𝒬t 𝒬₂ twistedPlaceIndex ix₂ O E _ _ _ _ Lc pv κ 𝒢 =>
  ∃ (Z₁ : Type) (_ : MulAction (hU l S Jt) Z₁) (_ : MulAction (siegel L) Z₁) (b : OpenSiegelOrbit (hU l S Jt) → Z₁), IsUnipotentQuotient _ 𝒢.prA Z₁ b ∧
    SMulCommClass (siegel L) (hU l S Jt) Z₁ ∧ 𝒬t.Tame Z₁
def RhoEx : Prop := ForallSiegelData fun {_} L _ _ l q _ U Λ Λ₂ S Jl Jt 𝒬t 𝒬₂ twistedPlaceIndex ix₂ O E _ _ _ _ Lc pv κ 𝒢 => ∀ (A : Type) [CommRing A] (J : Ideal A),
  ∃ ρ ρW, IsRho 𝒬t 𝒬₂ twistedPlaceIndex ix₂ J ρ ∧ IsRhoW 𝒬t 𝒬₂ J ρ ρW
def LeviRestriction : Prop := Five → Desc → ForallSiegelData fun {_} L _ _ l q _ U Λ Λ₂ S Jl Jt 𝒬t 𝒬₂ twistedPlaceIndex ix₂ O E _ _ _ _ Lc pv κ 𝒢 =>
  ∀ (O' A Z₁ : Type) [CommRing O'] [CommRing A] [Algebra O' A] [MulAction (hU l S Jt) Z₁] [MulAction (siegel L) Z₁] (b : OpenSiegelOrbit (hU l S Jt) → Z₁)
    (J : Ideal A) (h h₂ : ℕ) (η : Fin h → A) (η₂ : Fin h₂ → A) (c : ℕ → PlaceRankIndex q (2 * Rank.r) → Fin h → LaurentRingAtQ O' q (2 * Rank.r))
    (c₂ : ℕ → PlaceRankIndex (q + q) Rank.r → Fin h₂ → LaurentRingAtQ O' (q + q) Rank.r) (Pk₁ : CochainPackage 𝒬t J (siegel L) Z₁ η c)
    (Pk₂ : CochainPackage 𝒬₂ J (GLq L Rank.r) (AdelicGLBiSet L Rank.r) η₂ c₂) ρ ρW, IsUnipotentQuotient _ 𝒢.prA Z₁ b → (∀ a, η a ∈ J) → (∀ a, η₂ a ∈ J) → (l : A) ∈ J →
    (∀ n, Λ.κ n = 0 ∨ (l : A) ^ n ∈ J ^ Λ.κ n) → IsRho 𝒬t 𝒬₂ twistedPlaceIndex ix₂ J ρ → IsRhoW 𝒬t 𝒬₂ J ρ ρW → IsImageFamily 𝒬t 𝒬₂ J ρ (𝒬t.P J η c) (𝒬₂.P J η₂ c₂) →
    ∃ r, SemilinearNatMap Pk₁.𝒟 (Pk₂.𝒟.inf 𝒢.π) (fun n x y => y = ρW n x) r ∧ IsBijectiveOnFiniteModules r
def UnipotentAwayQuasiIso : Prop := ForallSiegelData fun {_} L _ _ l q _ U Λ Λ₂ S Jl Jt 𝒬t 𝒬₂ twistedPlaceIndex ix₂ O E _ _ _ _ Lc pv κ 𝒢 =>
  ∀ (O' A Z₁ σ : Type) [CommRing O'] [CommRing A] [Algebra O' A] [MulAction (hU l S Jt) Z₁] [MulAction (siegel L) Z₁] (b : OpenSiegelOrbit (hU l S Jt) → Z₁)
    (J : Ideal A) (h : ℕ) (η : Fin h → A) (c : ℕ → PlaceRankIndex q (2 * Rank.r) → Fin h → LaurentRingAtQ O' q (2 * Rank.r)) (Pk₁ : CochainPackage 𝒬t J (siegel L) Z₁ η c)
    (Pk₀ : CochainPackage 𝒬t J (siegel L) (OpenSiegelOrbit (hU l S Jt)) η c) τC τ (P : HeckeMonoidDatum (UUq L) (Lc.G (2 * Rank.r)) σ), IsUnipotentQuotient _ 𝒢.prA Z₁ b → (∀ a, η a ∈ J) →
    (l : A) ∈ J → IsKernelInducedMap Pk₁ Pk₀ (fun z => {b z}) τC τ → UnitaryDataAtPrime l 𝒢.jU Jt P →
    IsQuasiIsoOnFiniteModules τ (P.comapGlobalGroup (siegel L).subtype) IntegralDuality.InvariantDownwardFamily.all (bdP 𝒢.π) ∧ IsQuasiIsoOnFiniteModules (Y := SiegelLinesAndSubspaces 𝒢.π) τ (P.comapGlobalGroup (siegel L).subtype) IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp
def SiegelZigzag : Prop := ForallSiegelData fun {_} L _ _ l q _ U Λ Λ₂ S Jl Jt 𝒬t 𝒬₂ twistedPlaceIndex ix₂ O E' _ _ _ _ Lc pv κ 𝒢 => ∀ (O' A σ : Type) [CommRing O'] [CommRing A]
    [Algebra O' A] (J : Ideal A) (h h₂ : ℕ) (η : Fin h → A) (η₂ : Fin h₂ → A) (c : ℕ → PlaceRankIndex q (2 * Rank.r) → Fin h → LaurentRingAtQ O' q (2 * Rank.r))
    (c₂ : ℕ → PlaceRankIndex (q + q) Rank.r → Fin h₂ → LaurentRingAtQ O' (q + q) Rank.r) (Pkt : CochainPackage 𝒬t J (UUq L) (AdelicUnitaryBiSet (hU l S Jt)) η c)
    (Pk₂ : CochainPackage 𝒬₂ J (GLq L Rank.r) (AdelicGLBiSet L Rank.r) η₂ c₂) ρ ρW (P : HeckeMonoidDatum (UUq L) (Lc.G (2 * Rank.r)) σ), HasPackages Λ O' J η → Eqv c → (∀ a, η a ∈ J) →
    (∀ a, η₂ a ∈ J) → (l : A) ∈ J → IsRho 𝒬t 𝒬₂ twistedPlaceIndex ix₂ J ρ → IsRhoW 𝒬t 𝒬₂ J ρ ρW →
    IsImageFamily 𝒬t 𝒬₂ J ρ (𝒬t.P J η c) (𝒬₂.P J η₂ c₂) → UnitaryDataAtPrime l 𝒢.jU Jt P →
    SiegelZigzag₂ (siegel L).subtype Pkt.𝒟 (Pk₂.𝒟.inf 𝒢.π) (fun n => (ρW n : 𝒬t.WeylInvariantLevelRing J n →+* 𝒬₂.WeylInvariantLevelRing J n)) P (bdP 𝒢.π)
def SiegelZigzagOfParts : Prop := KerMap → PackageRestriction → AuxiliaryLevelDataExists → ExistsUnipotentQuotient → LeviRestriction → Five → Desc → UnipotentAwayQuasiIso → SiegelZigzag
def PackageOfSlowGrowth : Prop := CEx → PackageExists → ∀ (l : ℕ) [Fact l.Prime] (h : ℕ), ∃ n₀ : ℕ → ℕ, ∀ (E : Cf l), FiniteDimensional ℚ_[l] E →
  ∀ (A : Type) [CommRing A] [Algebra (OE E) A] (J : Ideal A) (η : Fin h → A) (F : Type) [Field F] [NumberField F] (q : ℕ) (U : Ultrafilter ℕ)
    (Λ : AuxiliaryLocalData F l q U), (∀ a, η a ∈ J) → (∀ o : OE E, ‖(o : AutomorphyLiftingStatement.Ql l)‖ < 1 → algebraMap _ A o ∈ J) → Slow Λ n₀ → HasPackages Λ (OE E) J η
def ConjugatePlacesExtension : Prop := ForallGLData fun L _ _ m l q h _ U Λ 𝒬 Jl S ix O A 𝒢 σ _ _ _ _ J η c Pk P jp => ∀ (Λ₂ : AuxiliaryLocalData L l (q + q) U)
  (𝒬₂ : GlobalLevelData Λ₂ m (GLa L m)) ix₂ (c₂ : ℕ → PlaceRankIndex (q + q) m → Fin h → LaurentRingAtQ O (q + q) m) (Pk₂ : CochainPackage 𝒬₂ J (GLq L m) (AdelicGLBiSet L m) η c₂), IsDbl Λ Λ₂ →
  GeneralLinearGlobalData 𝒬₂ Jl ix₂ → (∀ n, Λ.κ n = 0 ∨ (l : A) ^ n ∈ J ^ Λ.κ n) → (∀ n j, ∃ i, ix n i = ix₂ n j) →
  (∀ n i, (∀ k ≤ m, 0 < k → ∃ j, ix n j = (cP (Λ.w n i), k, true)) ∧ ∃ j, ix n j = (cP (Λ.w n i), m, false)) →
  (∀ n i b a, c₂ n (Fin.castAdd q i, b) a = extendLaurent (c n (i, b) a) ∧ c₂ n (Fin.natAdd q i, b) a = 0) →
  ∃ τ τ', OccurrenceTransferHyp Pk.𝒟 Pk₂.𝒟 τ τ' (m.factorial ^ q) ∧ (∀ n i j, ix n i = ix₂ n j → Cor τ τ' n (𝒬.tW J n (X i)) (𝒬₂.tW J n (X j))) ∧
    (∀ n (x : LaurentRingAtQ O q m) r r', InvariantRing.val _ _ r = 𝒬.laurentToHecke J n x → InvariantRing.val _ _ r' = 𝒬₂.laurentToHecke J n (extendLaurent x) → Cor τ τ' n r r') ∧
    ∀ n i k j r', ix n j = (cP (Λ.w n i), k, true) → 𝒬₂.IsElementarySymmetricInvariant J n (Fin.natAdd q i) k r' → Cor τ τ' n (𝒬.tW J n (X j)) r'
def LevelChange : Prop := KerMap → ForallGLData fun L _ _ m l q h _ U Λ 𝒬 Jl S ix O A 𝒢 σ _ _ _ _ J η c Pk P jp => ∀ (𝒬' : GlobalLevelData Λ m (GLa L m)) (Jl' : LvJ L m) ix'
  (Pk' : CochainPackage 𝒬' J (GLq L m) (AdelicGLBiSet L m) η c), GeneralLinearGlobalData 𝒬' Jl' ix' →
  (IsLev Jl' → (∀ w, Jl' w ≤ Jl w) → (∀ w ∈ UnitaryTraceFormula.ovP L l, Jl' w = Jl w) → (∀ n j, ∃ i, ix n i = ix' n j) →
    ∃ τ τ' c₀, 0 < c₀ ∧ OccurrenceTransferHyp Pk.𝒟 Pk'.𝒟 τ τ' c₀ ∧ (∀ n i j, ix n i = ix' n j → Cor τ τ' n (𝒬.tW J n (X i)) (𝒬'.tW J n (X j))) ∧
      ∀ n (x : LaurentRingAtQ O q m) r r', InvariantRing.val _ _ r = 𝒬.laurentToHecke J n x → InvariantRing.val _ _ r' = 𝒬'.laurentToHecke J n x → Cor τ τ' n r r') ∧
  (Jl' = Jl → ∀ f : ∀ n, 𝒬.I n → 𝒬'.I n, (∀ n i, ix' n (f n i) = ix n i) → ∃ ρ : ∀ n, 𝒬.WeylInvariantLevelRing J n →+* 𝒬'.WeylInvariantLevelRing J n,
    (∀ n t, ρ n (𝒬.tW J n t) = 𝒬'.tW J n (rename (f n) t)) ∧
    (∀ n (x : LaurentRingAtQ O q m) r, InvariantRing.val _ _ r = 𝒬.laurentToHecke J n x → InvariantRing.val _ _ (ρ n r) = 𝒬'.laurentToHecke J n x) ∧
    ∀ (Y : Type) [MulAction (GLq L m) Y] (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily (GLq L m) Y) (M : ProfiniteCoefficientModule A P.Δ) θ j b,
      ((Pk.𝒟.cy P 𝒜 ℬ M).cone θ).KillsCohomology₂ U j b ↔ ((Pk'.𝒟.cy P 𝒜 ℬ M).cone (piMvPolynomialMap σ ρ θ)).KillsCohomology₂ U j (piMvPolynomialMap σ ρ b))
def Twist : Prop := ForallGLData fun L _ _ m l q h _ U Λ 𝒬 Jl S ix O A 𝒢 σ _ _ _ _ J η c Pk P jp => ∀ (χ : GLa L m →* Oˣ) (χp : 𝒢 →* Oˣ)
  (c' : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m) (Pk' : CochainPackage 𝒬 J (GLq L m) (AdelicGLBiSet L m) η c') (x : ℕ → Fin q → Oˣ), (∀ g ∈ levelAwayFromPrime l Jl, χ g = 1) →
  (∀ γ, χ (rationalToAdelicGL₅ L m γ) * χp (P.ι γ) = 1) → (∀ n i a, χ ((𝒬.D n).j (piQ (Λ.π n) i {a})) = x n i) →
  (∀ n z a, c' n z a = (c n z a).coeff.sum fun e y => AddMonoidAlgebra.single e (y * ((∏ w : PlaceRankIndex q m, (x n w.1)⁻¹ ^ e w : Oˣ) : O))) →
  ∃ ρ : ∀ n, 𝒬.R J n ≃+* 𝒬.R J n, ∃ ρW : ∀ n, 𝒬.WeylInvariantLevelRing J n ≃+* 𝒬.WeylInvariantLevelRing J n, (∀ n r, InvariantRing.val _ _ (ρW n r) = ρ n (InvariantRing.val _ _ r)) ∧
    (∀ n a, ρ n (𝒬.o J n a) = 𝒬.o J n a) ∧ (∀ n z, ρ n (𝒬.δ J n z) = 𝒬.δ J n z ∧
      ρ n (𝒬.t J n z) = 𝒬.o J n (algebraMap O A ((x n z.1)⁻¹ : Oˣ)) * 𝒬.t J n z) ∧
    (∀ n i, ρ n (𝒬.op J n i) = 𝒬.o J n (algebraMap O A ((χ (localToAdelicGL (ix n i).1 (if (ix n i).2.2 then UnitaryTraceFormula.tk (ix n i).1 m (ix n i).2.1
      else (UnitaryTraceFormula.tk (ix n i).1 m (ix n i).2.1)⁻¹)))⁻¹ : Oˣ)) * 𝒬.op J n i) ∧
    ∀ (Y : Type) [MulAction (GLq L m) Y] (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily (GLq L m) Y) (M : ProfiniteCoefficientModule A P.Δ) θ j b,
      ((Pk.𝒟.cy P 𝒜 ℬ M).cone θ).KillsCohomology₂ U j b ↔
      ((Pk'.𝒟.cy P 𝒜 ℬ (twP ((algebraMap O A : O →* A).comp ((Units.coeHom O).comp (χp⁻¹.comp P.Δ.subtype))) M)).cone
        (piMvPolynomialMap σ (fun n => (ρW n : 𝒬.WeylInvariantLevelRing J n →+* 𝒬.WeylInvariantLevelRing J n)) θ)).KillsCohomology₂ U j (piMvPolynomialMap σ (fun n => (ρW n : 𝒬.WeylInvariantLevelRing J n →+* 𝒬.WeylInvariantLevelRing J n)) b)
end T
end Classicality
end
end
section

open ChangeOfWeight Filter

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace T
def VanishingAboveDimension₂ : Prop := ForallGLData fun L _ _ m l q h _ U Λ 𝒬 Jl S ix O A 𝒢 σ _ _ _ _ J η c Pk P jp =>
  let D := Fintype.card (AutomorphicRepresentationsGL.CP L) * m ^ 2 - 1
  QuotientCohomologyVanishesAbove (Y := GLLines L m) Pk.𝒞 P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp D (𝒬.δ J) (𝒬.P J η c) ∧ CohomologyVanishesAbove (Y := GLLines L m) Pk.ℰ P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp D ∧
    ∀ j > D, KillsAllFiniteCohomology (Y := GLLines L m) Pk.ℰ P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp j 1
end T
end Classicality
end
end
section

open ChangeOfWeight Filter CategoryTheory CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace AdjoinVariableDefs
def levelwiseConstants (R : ℕ → Type) [∀ n, CommRing (R n)] (ι : Type) : (∀ n, R n) →+* ∀ n, MvPolynomial ι (R n) :=
  Pi.ringHom fun n => MvPolynomial.C.comp (Pi.evalRingHom R n)
def AdjEx : Prop := ∀ (R : ℕ → Type) [∀ n, CommRing (R n)] (Γ ι : Type) [Group Γ] (𝒩 : RepTower R Γ)
  (Z : ι → ∀ n i, 𝒩.N n i ⟶ 𝒩.N n i), (∀ a b n i, Z a n i ≫ Z b n i = Z b n i ≫ Z a n i) →
  (∀ a n i i' (h : i ≤ i'), Z a n i' ≫ 𝒩.tr n h = 𝒩.tr n h ≫ Z a n i) →
  ∃ (𝒩' : RepTower (fun n => MvPolynomial ι (R n)) Γ) (e : ∀ n i, (𝒩'.N n i).V ≃+ (𝒩.N n i).V), IsAdj 𝒩 Z 𝒩' e
def AdjTw : Prop := T.TwLaw → ∀ (R : ℕ → Type) [∀ n, CommRing (R n)] (U : Ultrafilter ℕ) (Γ Y ι : Type) [Group Γ] [MulAction Γ Y]
  (𝒩 : RepTower R Γ) (Z : ι → ∀ n i, 𝒩.N n i ⟶ 𝒩.N n i) (𝒩' : RepTower (fun n => MvPolynomial ι (R n)) Γ)
  (e : ∀ n i, (𝒩'.N n i).V ≃+ (𝒩.N n i).V), IsAdj 𝒩 Z 𝒩' e →
  (∀ 𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y, ((𝒩.cy 𝒜 ℬ).Bdd U → (𝒩'.cy 𝒜 ℬ).Bdd U) ∧
    (∀ x, (𝒩.cy 𝒜 ℬ).Nil U x → (𝒩'.cy 𝒜 ℬ).Nil U (levelwiseConstants R ι x)) ∧
    (∀ j g, (𝒩.cy 𝒜 ℬ).KillsCohomology₂ U j g → (𝒩'.cy 𝒜 ℬ).KillsCohomology₂ U j (levelwiseConstants R ι g)) ∧
    (∀ (A : Type) [CommRing A] (α : A →+* ∀ n, R n) (p : ℕ) θ j, IsFiniteUpToPower α p (((𝒩.cy 𝒜 ℬ).cone θ).L U j) →
      IsFiniteUpToPower ((levelwiseConstants R ι).comp α) p (((𝒩'.cy 𝒜 ℬ).cone (levelwiseConstants R ι θ)).L U j)) ∧
    ∀ b : ∀ n, MvPolynomial ι (R n), (∀ i, ∀ᶠ n in (U : Filter ℕ), ∀ v : (𝒩'.N n i).V, b n • v = 0) →
      ∀ θ j (v : ((𝒩'.cy 𝒜 ℬ).cone θ).L U j), b • v = 0) ∧
  ∀ (𝒮 : IntegralDuality.InvariantDownwardFamily Γ Y) θ j, ∀ x ∈ LinearMap.range (((𝒩.int 𝒮).cone θ).lm U j),
    ∃ x' ∈ LinearMap.range (((𝒩'.int 𝒮).cone (levelwiseConstants R ι θ)).lm U j), ∀ b, levelwiseConstants R ι b • x' = 0 → b • x = 0
def AdjPt : Prop := T.OperatorQuotientFinite → ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (h : ℕ) (T₀ T M : Type) [CommRing T₀] [CommRing T]
  [AddCommGroup M] [Module T M] (α : PS E h →+* T₀) (φ : T₀ →+* T) (y : T₀ →+* Ql l) (x : M), FiniteDimensional ℚ_[l] E →
  IsFiniteUpToPower (φ.comp α) l M → IsIntegralPoint₂ (α.comp MvPowerSeries.C) y → (∀ b, φ b • x = 0 → y b = 0) →
  ∃ y' : T →+* Ql l, (∀ b, y' (φ b) = y b) ∧ (∃ E' : Cf l, FiniteDimensional ℚ_[l] E' ∧ ∀ t, y' t ∈ OE E') ∧
    ∀ t, t • x = 0 → y' t = 0
end AdjoinVariableDefs
end Classicality
end
end
section

open ChangeOfWeight CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace AdjoinedEvaluationRep
section
variable {S Γ ι : Type} [CommRing S] [Group Γ]

theorem evalCommuting_C {V : Type} [AddCommGroup V] [Module S V] (u : ι → Module.End S V) (hu : ∀ a b, Commute (u a) (u b))
    (r : S) (v : V) : evC (R := S) u hu (MvPolynomial.C r) v = r • v := by
  rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, Module.algebraMap_end_apply]
theorem evalCommuting_natural {V W : Type} [AddCommGroup V] [Module S V] [AddCommGroup W] [Module S W] (u : ι → Module.End S V)
    (hu : ∀ a b, Commute (u a) (u b)) (u' : ι → Module.End S W) (hu' : ∀ a b, Commute (u' a) (u' b)) (f : V →ₗ[S] W)
    (hf : ∀ a v, f (u a v) = u' a (f v)) (p : MvPolynomial ι S) (v : V) :
    f (evC (R := S) u hu p v) = evC (R := S) u' hu' p (f v) := by
  induction p using MvPolynomial.induction_on generalizing v with
  | C r => rw [evalCommuting_C, evalCommuting_C, map_smul]
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | mul_X p a hp => rw [map_mul, map_mul, evalCommuting_X, evalCommuting_X, Module.End.mul_apply, Module.End.mul_apply, hp, hf]
variable (N : Rep.{0} S Γ) (u : ι → (N ⟶ N))
def uE (a : ι) : Module.End S N.V := (u a).hom.toLinearMap
theorem commute_uE (hu : ∀ a b, u a ≫ u b = u b ≫ u a) : ∀ a b, Commute (uE N u a) (uE N u b) := fun a b => LinearMap.ext fun v =>
  (congrArg (fun f : N ⟶ N => f.hom v) (hu b a) : _)
def ev (hu : ∀ a b, u a ≫ u b = u b ≫ u a) : MvPolynomial ι S →ₐ[S] Module.End S N.V := evC (uE N u) (commute_uE N u hu)
def AV (hu : ∀ a b, u a ≫ u b = u b ≫ u a) : Type := N.V
instance (hu : ∀ a b, u a ≫ u b = u b ≫ u a) : AddCommGroup (AV N u hu) := inferInstanceAs (AddCommGroup N.V)
instance (hu : ∀ a b, u a ≫ u b = u b ≫ u a) : Module (MvPolynomial ι S) (AV N u hu) := Module.compHom N.V (ev N u hu).toRingHom
theorem ev_rho (hu : ∀ a b, u a ≫ u b = u b ≫ u a) (γ : Γ) (p : MvPolynomial ι S) (v : N.V) : N.ρ γ (ev N u hu p v) = ev N u hu p (N.ρ γ v) :=
  evalCommuting_natural _ _ _ _ (N.ρ γ) (fun a v => (Rep.hom_comm_apply (u a) γ v).symm) p v
def aLin (hu : ∀ a b, u a ≫ u b = u b ≫ u a) (γ : Γ) : AV N u hu →ₗ[MvPolynomial ι S] AV N u hu where
  toFun v := (N.ρ γ : N.V → N.V) v
  map_add' v w := map_add (N.ρ γ) v w
  map_smul' p v := ev_rho N u hu γ p v
def aRho (hu : ∀ a b, u a ≫ u b = u b ≫ u a) : Representation (MvPolynomial ι S) Γ (AV N u hu) where
  toFun γ := aLin N u hu γ
  map_one' := LinearMap.ext fun v => by simp [aLin]; rfl
  map_mul' γ δ := LinearMap.ext fun v => by simp [aLin]; rfl
abbrev aRep (hu : ∀ a b, u a ≫ u b = u b ≫ u a) : Rep.{0} (MvPolynomial ι S) Γ := Rep.of (aRho N u hu)
end
end AdjoinedEvaluationRep
end Classicality
end
end
section

open CategoryTheory
open NormFunctor (IwahoriPowerSubgroupPi MaximalCompactAtQ)
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace KernelOperatorDoubleCoset
section ker
variable {Z Z' V W : Type} [AddCommGroup V] [AddCommGroup W] (k : Z' → Multiset Z)
theorem kernelSum_add (f g : Z → V) : kernelSum k (f + g) = kernelSum k f + kernelSum k g := by
  funext z'; simp [kernelSum, Multiset.sum_map_add]
theorem kernelSum_map (θ : V →+ W) (f : Z → V) (z' : Z') : kernelSum k (fun z => θ (f z)) z' = θ (kernelSum k f z') := by
  simp only [kernelSum, map_multiset_sum, Multiset.map_map, Function.comp_def]
theorem kernelSum_sum {ι : Type} (s : Finset ι) (f : ι → Z → V) (z' : Z') :
    kernelSum k (fun z => ∑ i ∈ s, f i z) z' = ∑ i ∈ s, kernelSum k (f i) z' := by
  simp only [kernelSum, Finset.sum_eq_multiset_sum]; exact Multiset.sum_map_sum_map _ _
theorem kerZ_multiset_sum (s : Multiset (Z → V)) (z' : Z') :
    kernelSum k (fun z => (s.map fun f => f z).sum) z' = (s.map fun f => kernelSum k f z').sum := by
  simp only [kernelSum]; rw [Multiset.sum_map_sum_map]
end ker
section lev
variable {F : Type} [Field F] [NumberField F] {l q m : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {ℋ ℋ' Γ Z Z' : Type} [Group ℋ]
  [Group ℋ'] [Group Γ] [MulAction ℋ Z] [MulAction Γ Z] [MulAction ℋ' Z'] [MulAction Γ Z'] {𝒬 : GlobalLevelData Λ m ℋ} {𝒬' : GlobalLevelData Λ m ℋ'}
  {k : Z' → Multiset Z}
theorem bot_le (D : NormFunctor.HyperspecialFactorData (Λ.w n) m ℋ 𝒬.K) (J : Subgroup (NormFunctor.GQ (Λ.w n) m)) : D.lev ⊥ ≤ D.lev J := fun x hx =>
  ⟨hx.1, by have h : D.p x ∈ (⊥ : Subgroup _) := hx.2; rw [Subgroup.mem_bot] at h; show D.p x ∈ J; rw [h]; exact J.one_mem⟩
theorem iwahoriPowerSubgroupPi_le (M : ℕ) : IwahoriPowerSubgroupPi (Λ.w n) m M ≤ MaximalCompactAtQ (Λ.w n) m := (NormFunctor.PermutationDoubleCosets.iwahoriPowerSubgroupPi_le_iwahoriPi _).trans NormFunctor.PermutationDoubleCosets.iwahoriPi_le_maximalCompactAtQ
theorem inv_lev (hk : IsEquivariantKernel 𝒬 𝒬' Γ k) (n M : ℕ) {V : Type} [AddCommGroup V] (f : Z → V)
    (hf : ∀ x ∈ (𝒬.D n).lev (IwahoriPowerSubgroupPi (Λ.w n) m M), ∀ z, f (x • z) = f z) :
    ∀ x ∈ (𝒬'.D n).lev (IwahoriPowerSubgroupPi (Λ.w n) m M), ∀ z', kernelSum k f (x • z') = kernelSum k f z' := by
  intro x hx z'
  have hf0 : ∀ x ∈ (𝒬.D n).lev ⊥, ∀ z, f (x • z) = f z := fun x hx => hf x (bot_le _ _ hx)
  obtain ⟨h1, h2, h3⟩ := hk n V f hf0
  set g := (𝒬'.D n).p x
  have hg : g ∈ IwahoriPowerSubgroupPi (Λ.w n) m M := hx.2
  have hy : x * ((𝒬'.D n).j g)⁻¹ ∈ (𝒬'.D n).lev ⊥ := by
    refine ⟨Subgroup.mul_mem _ hx.1 (Subgroup.inv_mem _ ((𝒬'.D n).jK _ (iwahoriPowerSubgroupPi_le M hg))), ?_⟩
    show (𝒬'.D n).p (x * ((𝒬'.D n).j g)⁻¹) ∈ (⊥ : Subgroup _)
    rw [map_mul, map_inv, (𝒬'.D n).pj, mul_inv_cancel]; exact Subgroup.one_mem _
  have hx' : x • z' = (x * ((𝒬'.D n).j g)⁻¹) • ((𝒬'.D n).j g • z') := by rw [smul_smul, inv_mul_cancel_right]
  rw [hx', h1 _ hy, ← h2 g z']
  have hjg : (𝒬.D n).j g ∈ (𝒬.D n).lev (IwahoriPowerSubgroupPi (Λ.w n) m M) := ⟨(𝒬.D n).jK _ (iwahoriPowerSubgroupPi_le M hg),
    Subgroup.mem_comap.2 (by rw [(𝒬.D n).pj]; exact hg)⟩
  simp only [kernelSum]
  congr 1
  exact Multiset.map_congr rfl fun z _ => hf _ hjg z
theorem exists_doubleCoset_system_transfer {J : Subgroup (NormFunctor.GQ (Λ.w n) m)} {g : NormFunctor.GQ (Λ.w n) m} {Y : Multiset ℋ} (hY : (𝒬.D n).IsDoubleCosetList J g Y) :
    ∃ Z₀ : Finset (NormFunctor.GQ (Λ.w n) m), Y = Z₀.val.map (𝒬.D n).j ∧ (𝒬'.D n).IsDoubleCosetList J g (Z₀.val.map (𝒬'.D n).j) := by
  obtain ⟨Z₀, rfl, h1, h2⟩ := hY
  exact ⟨Z₀, rfl, Z₀, rfl, h1, h2⟩
end lev
end KernelOperatorDoubleCoset
end Classicality
end
end
section

open CategoryTheory
open NormFunctor (IwahoriPowerSubgroupPi MaximalCompactAtQ)
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace KernelInducedMap
open KernelOperatorDoubleCoset
variable {F : Type} [Field F] [NumberField F] {l q m : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {ℋ ℋ' Γ Z Z' : Type} [Group ℋ]
  [Group ℋ'] [Group Γ] [MulAction ℋ Z] [MulAction Γ Z] [MulAction ℋ' Z'] [MulAction Γ Z'] {𝒬 : GlobalLevelData Λ m ℋ} {𝒬' : GlobalLevelData Λ m ℋ'}
  {k : Z' → Multiset Z} {A : Type} [CommRing A] {J : Ideal A}
  {𝒞 : PrimeToPFunctor A Γ U (𝒬.R J)} {e : ∀ n (X : ModuleCat.{0} A), ((𝒞.F n).obj X).V →+ (Z → CoefficientReduction Λ J n X)} (hC : IsC 𝒬 J Γ Z 𝒞 e)
  {𝒞' : PrimeToPFunctor A Γ U (𝒬'.R J)} {e' : ∀ n (X : ModuleCat.{0} A), ((𝒞'.F n).obj X).V →+ (Z' → CoefficientReduction Λ J n X)} (hC' : IsC 𝒬' J Γ Z' 𝒞' e')
  (hk : IsEquivariantKernel 𝒬 𝒬' Γ k)
include hC in
theorem invariant_under_level_bot (n : ℕ) (X : ModuleCat.{0} A) (x) : ∀ g ∈ (𝒬.D n).lev ⊥, ∀ z, e n X x (g • z) = e n X x z :=
  fun g hg => (hC.rng n X _).1 ⟨x, rfl⟩ g (bot_le _ _ hg)
include hC hC' hk in
theorem ex (n : ℕ) (X : ModuleCat.{0} A) (x : ((𝒞.F n).obj X).V) : ∃ y, e' n X y = kernelSum k (e n X x) :=
  (hC'.rng n X _).2 (inv_lev hk n (l ^ n) _ ((hC.rng n X _).1 ⟨x, rfl⟩))
def tC (n : ℕ) (X : ModuleCat.{0} A) : ((𝒞.F n).obj X).V →+ ((𝒞'.F n).obj X).V where
  toFun x := Classical.choose (ex hC hC' hk n X x)
  map_zero' := hC'.inj n X (by rw [Classical.choose_spec (ex hC hC' hk n X 0), map_zero, map_zero]; funext z; simp [kernelSum])
  map_add' x y := hC'.inj n X (by
    rw [Classical.choose_spec (ex hC hC' hk n X (x + y)), map_add, map_add, Classical.choose_spec (ex hC hC' hk n X x),
      Classical.choose_spec (ex hC hC' hk n X y), kernelSum_add])
theorem kernelMap_eq_kernelSum (n : ℕ) (X : ModuleCat.{0} A) (x) : e' n X (tC hC hC' hk n X x) = kernelSum k (e n X x) :=
  Classical.choose_spec (ex hC hC' hk n X x)
theorem kernelMap_eq_of_eq_kernelSum (n : ℕ) (X : ModuleCat.{0} A) (x y) (h : e' n X y = kernelSum k (e n X x)) : tC hC hC' hk n X x = y :=
  hC'.inj n X ((kernelMap_eq_kernelSum hC hC' hk n X x).trans h.symm)
theorem kernelMap_natural (n : ℕ) {X Y : ModuleCat.{0} A} (f : X ⟶ Y) (v) :
    tC hC hC' hk n Y (((𝒞.F n).map f).hom v) = ((𝒞'.F n).map f).hom (tC hC hC' hk n X v) := by
  refine hC'.inj n Y (funext fun z' => ?_)
  rw [kernelMap_eq_kernelSum, show e n Y (((𝒞.F n).map f).hom v) = fun z => ((moduleReductionFunctor _).map f).hom (e n X v z) from funext (hC.nat n f v)]
  rw [hC'.nat, kernelMap_eq_kernelSum]
  exact kernelSum_map k ((moduleReductionFunctor _).map f).hom.toAddMonoidHom _ z'
theorem kernelMap_equivariant (n : ℕ) (X : ModuleCat.{0} A) (γ : Γ) (v) :
    tC hC hC' hk n X (((𝒞.F n).obj X).ρ γ v) = ((𝒞'.F n).obj X).ρ γ (tC hC hC' hk n X v) := by
  refine hC'.inj n X (funext fun z' => ?_)
  rw [kernelMap_eq_kernelSum, show e n X (((𝒞.F n).obj X).ρ γ v) = fun z => e n X v (γ⁻¹ • z) from funext (hC.act n X γ v)]
  rw [hC'.act, kernelMap_eq_kernelSum]
  exact (hk n _ _ (invariant_under_level_bot hC n X v)).2.2 γ⁻¹ z'
include hC in
theorem o_val (n : ℕ) (X : ModuleCat.{0} A) (a : A) (x) (z : Z) :
    e n X (𝒬.o J n a • x) z = Ideal.Quotient.mk (J ^ Λ.κ n) a • e n X x z := by
  have h1 := 𝒞.smul n X a x
  rw [hC.s] at h1
  rw [← h1]
  refine (hC.nat n (ModuleCat.ofHom (a • LinearMap.id : X →ₗ[A] X)) x z).trans ?_
  induction e n X x z using Submodule.Quotient.induction_on
  rfl
theorem itw_tC_o (n : ℕ) (a : A) : IsIntertwined (tC hC hC' hk) n (𝒬.o J n a) (𝒬'.o J n a) := fun X v => by
  refine hC'.inj n X (funext fun z' => ?_)
  rw [kernelMap_eq_kernelSum, show e n X (𝒬.o J n a • v) = fun z => Ideal.Quotient.mk (J ^ Λ.κ n) a • e n X v z from funext (o_val hC n X a v)]
  rw [o_val hC', kernelMap_eq_kernelSum]
  exact kernelSum_map k (DistribMulAction.toAddMonoidHom _ (Ideal.Quotient.mk (J ^ Λ.κ n) a)) _ z'
theorem itw_tC_delta (n : ℕ) (y) : IsIntertwined (tC hC hC' hk) n (𝒬.δ J n y : 𝒬.R J n) (𝒬'.δ J n y : 𝒬'.R J n) := fun X v => by
  refine hC'.inj n X (funext fun z' => ?_)
  rw [kernelMap_eq_kernelSum, show e n X ((𝒬.δ J n y : 𝒬.R J n) • v) = fun z => e n X v (((𝒬.D n).j (NormFunctor.diamondElementPi (Λ.u n) y))⁻¹ • z) from
    funext (hC.dia n X y v), hC'.dia, kernelMap_eq_kernelSum]
  simp only [← map_inv]
  exact (hk n _ _ (invariant_under_level_bot hC n X v)).2.1 _ z'
theorem itw_tC_op_of_kerOp (n : ℕ) (i : 𝒬.I n) (i' : 𝒬'.I n) (h : KerOp 𝒬 𝒬' k n i i') : IsIntertwined (tC hC hC' hk) n (𝒬.op J n i) (𝒬'.op J n i') :=
  fun X v => by
  refine hC'.inj n X (funext fun z' => ?_)
  rw [kernelMap_eq_kernelSum, show e n X (𝒬.op J n i • v) = fun z => ((𝒬.X n i).map fun x => e n X v (x⁻¹ • z)).sum from
    funext (hC.operatorDatum n X i v), hC'.operatorDatum]
  simp only [kernelMap_eq_kernelSum]
  exact h _ _ (invariant_under_level_bot hC n X v) z'
end KernelInducedMap
end Classicality
end
end
section

open CategoryTheory
open NormFunctor (IwahoriPowerSubgroupPi MaximalCompactAtQ)
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace IntertwiningClosure
open KernelOperatorDoubleCoset KernelInducedMap
section itw
variable {A Γ : Type} [CommRing A] [Group Γ] {U : Ultrafilter ℕ} {R R' : ℕ → Type} [∀ n, CommRing (R n)] [∀ n, CommRing (R' n)]
  {𝒳 : PrimeToPFunctor A Γ U R} {𝒴 : PrimeToPFunctor A Γ U R'} (τ : ∀ n X, ((𝒳.F n).obj X).V →+ ((𝒴.F n).obj X).V) (n : ℕ)
theorem isIntertwined_one : IsIntertwined τ n 1 1 := fun X v => by rw [one_smul, one_smul]
theorem isIntertwined_mul {r s : R n} {r' s' : R' n} (h : IsIntertwined τ n r r') (h' : IsIntertwined τ n s s') : IsIntertwined τ n (r * s) (r' * s') := fun X v => by
  rw [mul_smul, h, h', mul_smul]
theorem isIntertwined_add {r s : R n} {r' s' : R' n} (h : IsIntertwined τ n r r') (h' : IsIntertwined τ n s s') : IsIntertwined τ n (r + s) (r' + s') := fun X v => by
  rw [add_smul, map_add, h, h', add_smul]
theorem intertwines_units_inv {u : (R n)ˣ} {u' : (R' n)ˣ} (h : IsIntertwined τ n u u') : IsIntertwined τ n (u⁻¹ : (R n)ˣ).val (u'⁻¹ : (R' n)ˣ).val := fun X v => by
  have h1 : τ n X v = u'.val • τ n X ((u⁻¹ : (R n)ˣ).val • v) := by rw [← h, smul_smul, Units.mul_inv, one_smul]
  rw [h1, smul_smul, Units.inv_mul, one_smul]
theorem intertwines_prod {ι : Type} (s : Finset ι) (f : ι → R n) (f' : ι → R' n) (h : ∀ i ∈ s, IsIntertwined τ n (f i) (f' i)) :
    IsIntertwined τ n (∏ i ∈ s, f i) (∏ i ∈ s, f' i) := by
  induction s using Finset.induction_on with
  | empty => simpa using isIntertwined_one τ n
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact isIntertwined_mul τ n (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
theorem intertwines_sum {ι : Type} (s : Finset ι) (f : ι → R n) (f' : ι → R' n) (h : ∀ i ∈ s, IsIntertwined τ n (f i) (f' i)) :
    IsIntertwined τ n (∑ i ∈ s, f i) (∑ i ∈ s, f' i) := by
  induction s using Finset.induction_on with
  | empty => exact fun X v => by simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact isIntertwined_add τ n (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
theorem intertwines_zpow {u : (R n)ˣ} {u' : (R' n)ˣ} (h : IsIntertwined τ n u u') (h' : IsIntertwined τ n (u⁻¹ : (R n)ˣ).val (u'⁻¹ : (R' n)ˣ).val) (k : ℤ) :
    IsIntertwined τ n (u ^ k : (R n)ˣ).val (u' ^ k : (R' n)ˣ).val := by
  have hp : ∀ (v : (R n)ˣ) (v' : (R' n)ˣ), IsIntertwined τ n v v' → ∀ j : ℕ, IsIntertwined τ n (v ^ j : (R n)ˣ).val (v' ^ j : (R' n)ˣ).val := by
    intro v v' hv j
    induction j with
    | zero => simpa using isIntertwined_one τ n
    | succ j ih => rw [pow_succ, pow_succ, Units.val_mul, Units.val_mul]; exact isIntertwined_mul τ n ih hv
  cases k with
  | ofNat j => simpa using hp u u' h j
  | negSucc j => rw [zpow_negSucc, zpow_negSucc, ← inv_pow, ← inv_pow]; exact hp _ _ h' (j + 1)
end itw
end IntertwiningClosure
end Classicality
end
end
section

open CategoryTheory
open NormFunctor (IwahoriPowerSubgroupPi MaximalCompactAtQ)
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace KernelHeckeCompat
open KernelOperatorDoubleCoset KernelInducedMap IntertwiningClosure
theorem intertwines_sub {A Γ : Type} [CommRing A] [Group Γ] {U : Ultrafilter ℕ} {R R' : ℕ → Type} [∀ n, CommRing (R n)] [∀ n, CommRing (R' n)]
    {𝒳 : PrimeToPFunctor A Γ U R} {𝒴 : PrimeToPFunctor A Γ U R'} (τ : ∀ n X, ((𝒳.F n).obj X).V →+ ((𝒴.F n).obj X).V) (n : ℕ) {r s : R n} {r' s' : R' n}
    (h : IsIntertwined τ n r r') (h' : IsIntertwined τ n s s') : IsIntertwined τ n (r - s) (r' - s') := fun X v => by
  rw [sub_smul, map_sub, h, h', sub_smul]
variable {F : Type} [Field F] [NumberField F] {l q m : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {ℋ ℋ' Γ Z Z' : Type} [Group ℋ]
  [Group ℋ'] [Group Γ] [MulAction ℋ Z] [MulAction Γ Z] [MulAction ℋ' Z'] [MulAction Γ Z'] {𝒬 : GlobalLevelData Λ m ℋ} {𝒬' : GlobalLevelData Λ m ℋ'}
  {k : Z' → Multiset Z} {A O : Type} [CommRing A] [CommRing O] [Algebra O A] {J : Ideal A}
  {𝒞 : PrimeToPFunctor A Γ U (𝒬.R J)} {e : ∀ n (X : ModuleCat.{0} A), ((𝒞.F n).obj X).V →+ (Z → CoefficientReduction Λ J n X)} (hC : IsC 𝒬 J Γ Z 𝒞 e)
  {𝒞' : PrimeToPFunctor A Γ U (𝒬'.R J)} {e' : ∀ n (X : ModuleCat.{0} A), ((𝒞'.F n).obj X).V →+ (Z' → CoefficientReduction Λ J n X)} (hC' : IsC 𝒬' J Γ Z' 𝒞' e')
  (hk : IsEquivariantKernel 𝒬 𝒬' Γ k)
include hk in
theorem ker_sys (n : ℕ) {V : Type} [AddCommGroup V] (f : Z → V) (hf0 : ∀ g ∈ (𝒬.D n).lev ⊥, ∀ z, f (g • z) = f z)
    (Z₀ : Finset (NormFunctor.GQ (Λ.w n) m)) (z' : Z') :
    kernelSum k (fun z => ((Z₀.val.map (𝒬.D n).j).map fun h => f (h⁻¹ • z)).sum) z' =
      ((Z₀.val.map (𝒬'.D n).j).map fun h => kernelSum k f (h⁻¹ • z')).sum := by
  simp only [Multiset.map_map, Function.comp_def, kernelSum]
  rw [Multiset.sum_map_sum_map]
  congr 1
  refine Multiset.map_congr rfl fun g _ => ?_
  have h := (hk n V f hf0).2.1 g⁻¹ z'
  simp only [kernelSum, map_inv] at h
  exact h
theorem tC_apply_eq_sum_translates (n : ℕ) (X : ModuleCat.{0} A) (x x' : ((𝒞.F n).obj X).V) (Z₀ : Finset (NormFunctor.GQ (Λ.w n) m))
    (hx : ∀ z, e n X x' z = ((Z₀.val.map (𝒬.D n).j).map fun h => e n X x (h⁻¹ • z)).sum) (z' : Z') :
    e' n X (tC hC hC' hk n X x') z' = ((Z₀.val.map (𝒬'.D n).j).map fun h => e' n X (tC hC hC' hk n X x) (h⁻¹ • z')).sum := by
  rw [kernelMap_eq_kernelSum, funext hx]
  simp only [kernelMap_eq_kernelSum]
  exact ker_sys hk n _ (invariant_under_level_bot hC n X x) Z₀ z'
theorem itw_tC_prod_firstS_t (n : ℕ) (y : PlaceRankIndex q m) : IsIntertwined (tC hC hC' hk) n (∏ i ∈ TameTaylorWilesSystems.firstS m (y.2.val + 1), (𝒬.t J n (y.1, i) : 𝒬.R J n))
    (∏ i ∈ TameTaylorWilesSystems.firstS m (y.2.val + 1), (𝒬'.t J n (y.1, i) : 𝒬'.R J n)) := fun X v => by
  obtain ⟨Y, hY⟩ := NormFunctor.SphericalDoubleCosets₂.exists_doubleCoset_reps_of_finite (𝒬.D n) (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)) (NormFunctor.piQ (Λ.π n) y.1 (TameTaylorWilesSystems.firstS m (y.2.val + 1))) (NormFunctor.AntitoneHeckeRelation.finite_heckeQuotient_iwahoriPowerSubgroupPi _)
  obtain ⟨Z₀, rfl, hY'⟩ := exists_doubleCoset_system_transfer (𝒬' := 𝒬') hY
  refine hC'.inj n X (funext fun z' => ?_)
  rw [hC'.upOperator n X y _ z' _ hY']
  exact tC_apply_eq_sum_translates hC hC' hk n X v _ Z₀ (fun z => hC.upOperator n X y v z _ hY) z'
end KernelHeckeCompat
end Classicality
end
end
