import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineClasses.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.Crystallinity.WeightZeroStatement
import Gln.Functoriality.SmallRank.AbelianVarieties.PotentialGoodReduction.EtaleIsogeny
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineBox.Statements
import Gln.Functoriality.SmallRank.GaloisRepresentations.RankOne.Families
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CongruenceRelation.DeepLevelAction
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineClasses.IntegralExtensionOfPoints
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CongruenceRelation.TowerCohomology
import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitarySimilitude.HeckeEigenvectors
import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitarySimilitude.CentralOperators
import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitarySimilitude.MassTransportAdjoint
import Gln.Functoriality.SmallRank.HeckeAlgebras.HeckePolynomials.EigenvalueUniqueness
import Gln.Functoriality.SmallRank.AutomorphicForms.WeightCongruences.NewtonIdentities
import Gln.Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.EigenformStatements
import Gln.Functoriality.SmallRank.PadicHodgeTheory.TameInertiaWeights.EmbeddingsKrasner
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DecompositionGroup
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineBox.ModuleForm
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.HeckePolynomialLimits
section
open scoped NumberField TensorProduct Matrix Classical
open CategoryTheory AlgebraicGeometry IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial Filter UnitarySimilitudeShimura
set_option linter.unusedVariables false
noncomputable section
namespace EichlerShimuraIwahori
section
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I} {E₀ : Fld}
def HeckeFrobeniusCongruenceRelation {K : Subgroup (UnitarySimilitudeGroupType B C)} {w : Pl k} {ψ : Spl B N w} (M : Model T E₀ K ψ) (v : Over k w) (E : ℕ)
    (φ : ℕ → UnitarySimilitudeGroupType B C → ℤ) : Prop := ∀ p z, ∑ e ∈ Finset.range E, (∑ᶠ δ : UnitarySimilitudeGroupType B C ⧸ K,
  if v.Fr e (M.red v (T.act p δ.out)) z then φ e δ.out else 0) = 0
def SatisfiesEichlerShimura {l : ℕ} [Fact l.Prime] (X : Pack T E₀ l) : Prop := ∀ K (w : Pl k) (ψ : Spl B N w) (M : Model T E₀ K ψ) (v : Over k w)
  (E : ℕ) (φ : ℕ → UnitarySimilitudeGroupType B C → ℤ), T.sm K → (l : Zb) ∈ v.P → (∀ e, HFn K (φ e)) → HeckeFrobeniusCongruenceRelation M v E φ →
  ∀ i n (r : Rep n (Ql l)) Tm, IsSubquotientWithOperators (loc k v.P) (X.ρ i) (subgroupFixedVectors K (X.R i)) E (fun e => hk K (X.R i) (φ e)) r Tm → EST v r E Tm
def HeckePolynomialCoeff (K : Subgroup (UnitarySimilitudeGroupType B C)) {w : Pl k} (ψ : Spl B N w) (c : UnitarySimilitudeGroupType B C) (e : ℕ) (δ : UnitarySimilitudeGroupType B C) : ℤ :=
  (-1) ^ (N - e) * (qw w : ℤ) ^ ((N - e) * (N - e - 1) / 2) * upW K ψ (fun g => HeckeIndicator₂ w N (N - e) g⁻¹) (δ * (c ^ (N - e))⁻¹)
end
def WeightZeroCongruenceRelation : Prop := ∀ (k E₀ : Fld) [NumberField k] [IsCMField k] (B : Type) [DivisionRing B] [Algebra k B]
  [StarRing B] [StarModule k B] [FiniteDimensional k B] (N : ℕ) [NeZero N] (C : AdConj k) (I : Inf k B N)
  (T : Tower C I) (l : ℕ) [Fact l.Prime] (W : Coh l), WeilCoh W → W.Cris → PointRelationTransfer W → (∃ K, T.sm K) →
  ∃ X : Pack T E₀ l, SatisfiesEichlerShimura X
def StF : Prop := ForallShimuraModels fun _ E₀ _ _ B _ _ _ _ _ N _ C _ _ K w ψ M v => ∀ c : UnitarySimilitudeGroupType B C, IsOppositeCentral E₀ w ((qw w : ℚ)⁻¹) c →
  (∀ e, HFn K (HeckePolynomialCoeff K ψ c e)) ∧ HeckeFrobeniusCongruenceRelation M v (N + 1) (HeckePolynomialCoeff K ψ c)
def ConstituentRepEichlerShimura : Prop := ∀ (k E₀ : Fld) [NumberField k] [IsCMField k] (B : Type) [DivisionRing B] [Algebra k B]
  [StarRing B] [StarModule k B] [FiniteDimensional k B] (N : ℕ) [NeZero N] (C : AdConj k) (S : Finset (Pl k))
  (I : Inf k B N) (T : Tower C I) (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (K : Subgroup (UnitarySimilitudeGroupType B C))
  (P : Submodule ℂ (UnitarySimilitudeGroupType B C → ℂ)), Hyp k E₀ B N C S → T.Full E₀ → (∃ X : Pack T E₀ l, SatisfiesEichlerShimura X) → T.sm K →
  ConstU P → P ⊓ subgroupFixedVectors K (rt _) ≠ ⊥ → HasMultiplicityOneRegular P → HasGenericSplitParameters N P →
  ∃ r : Rep N (Ol l), IsRep (Gal k) r ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal k) (gen r) ∧
    ∀ (w : Pl k) (ψ : Spl B N w) (_ : Model T E₀ K ψ) (v : Over k w), SplitE E₀ w → GoodAt E₀ K ψ →
      ((l : Zb) ∈ v.P → CrisBox (N - 1) k v.P r) ∧ ∀ a y α c (z : ℂ), IsInc ψ a → y ∈ P →
        y ≠ 0 → EigV w N ((rt _).comp a) y α → IsOppositeCentral E₀ w ((qw w : ℚ)⁻¹) c → rt _ c y = z • y →
        ((l : Zb) ∉ v.P → HasFrobeniusCharpoly ι k v.P r (∏ i, (X - Polynomial.C (z * (qw w : ℂ) ^ (N - 1) / α i)))) ∧
        ((l : Zb) ∈ v.P → PolynomialKillsDcrisAt ι v r (∏ i, (X - Polynomial.C (z * (qw w : ℂ) ^ (N - 1) / α i))))
def ConstituentRepEichlerShimuraOfInputs : Prop := StF → RDw → (∀ (l : ℕ) [Fact l.Prime], SemisimplificationKilling l ∧ Laws l) → ConstituentRepEichlerShimura
def ShimuraGaloisCongruence : Prop := ∀ (k E₀ : Fld) [NumberField k] [IsCMField k] (B : Type) [DivisionRing B] [Algebra k B]
  [StarRing B] [StarModule k B] [FiniteDimensional k B] (N : ℕ) (C : AdConj k) (S : Finset (Pl k))
  (π : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → Fin 1 → ℂ)) (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ),
  UnitarySimilitudeShimura.Base k E₀ → UnitarySimilitudeShimura.Unr k → Odd N → 1 < N → Datum B N C S → Const (RationalPoints B C) (UnitarySimilitudeShimura.tr1 _) π → UnitarySimilitudeShimura.MultOne C (UnitarySimilitudeShimura.tr1 _) π →
  UnitarySimilitudeShimura.Gen C N (UnitarySimilitudeShimura.tr1 _) π →
  ∃ r : Rep N (Ol l), IsRep (Gal k) r ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal k) (gen r) ∧
    ∀ (w : Pl k) (v : UnitarySimilitudeShimura.Over k w) (ψ : Spl B N w) (H : Polynomial ℂ), UnitarySimilitudeShimura.SplitE E₀ w → UnitarySimilitudeShimura.HasHeckePolynomialAt C (UnitarySimilitudeShimura.tr1 _) π ψ H →
      ((l : Zb) ∉ v.P → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P r H) ∧ ((l : Zb) ∈ v.P → UnitarySimilitudeShimura.CrisBox (N - 1) k v.P r ∧ PolynomialKillsDcrisAt ι v r H)
def HasCrystallineWeilCohomology : Prop := ∀ (l : ℕ) [Fact l.Prime], ∃ W : Coh l, WeilCoh W ∧ W.Cris ∧ PointRelationTransfer W
section
open AdelicSymplecticBasics (Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open UnitaryBaseChange UnitaryTraceFormula
def CuspGaloisCongruence : Prop := AllL fun k _ _ p _ ι => ∀ (E₀ : Fld) (n : ℕ) (P : Cusp k (Fin (n + 1))) (s : AdelicSymplecticBasics.Pl k), UnitarySimilitudeShimura.Base k E₀ → UnitaryLift.Unr k →
  Even n → 0 < n → UnitaryTraceFormula.Coh 0 P → SphIn P → cP s ≠ s → AutomorphicRepresentationsGL.SC (P.loc s) →
  ∃ r : Rep (n + 1) (Ol p), AtS ι E₀ (ovP k p ∪ {w | ¬ (P.loc w).Sph}) (fun w => AutomorphicTensorProduct.sat (P.loc w)) r ∧
    ∀ (w : AdelicSymplecticBasics.Pl k) (v : UnitarySimilitudeShimura.Over k w), w ∈ ovP k p → UnitarySimilitudeShimura.SplitE E₀ w → (P.loc w).Sph →
      UnitarySimilitudeShimura.CrisBox n k v.P r ∧ PolynomialKillsDcrisAt ι v r (NormalizedHeckePolynomial (n + 1) w (AutomorphicTensorProduct.sat (P.loc w)))
end
def ShimuraGaloisImplication : Prop := WeightZeroCongruenceRelation → ConstituentRepEichlerShimura → HasCrystallineWeilCohomology → Crystallinity.ShVarE → RDw → (∀ (l : ℕ) [Fact l.Prime], Laws l) → ShimuraGaloisCongruence
def CuspGaloisImplication : Prop := ShimuraGaloisCongruence → CuspGaloisCongruence
end EichlerShimuraIwahori
end
end
section
open scoped NumberField Matrix Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
open AutomorphyLifting.X (IsCrystallineWeightsIn)
open Crystallinity (IsPlaceOfEmbedding Free)
set_option linter.unusedVariables false
noncomputable section
namespace EichlerShimuraIwahori
def EichlerShimuraModuleTorsionLimit : Prop := ∀ (p : ℕ) [Fact p.Prime] (N E : ℕ) (lo hi : ℤ) (k : Fld) [NumberField k] (w : Pl k) (v : UnitarySimilitudeShimura.Over k w)
  (r : Rep N (Ol p)) (d : Ol p) (a : ℕ → Ol p), lo ≤ hi → (p : Zb) ∈ v.P → IsRep (loc k v.P) r → d ≠ 0 →
  (∀ m : ℕ, ∃ (J : Type) (_ : Fintype J) (n : J → ℕ) (σ : ∀ j, Rep (n j) (Ol p)) (U : ∀ j, Matrix (Fin (n j)) (Fin N) (Ol p))
    (b : J → ℕ → Ol p) (D : Set G), D ⊆ loc k v.P ∧ (loc k v.P : Set G) ⊆ closure D ∧
    (∀ j, IsCrystallineWeightsIn (n j) lo hi k v.P (σ j) ∧ FrobeniusSumKillsDcrisAt v (σ j) E fun e => b j e) ∧
    ∀ c : G →₀ (Fin N → MvPolynomial ℕ (Ol p)), (∀ g ∈ c.support, g ∈ D) →
      (∀ j, (c.sum fun g x => (σ j g).val *ᵥ (U j *ᵥ fun i => MvPolynomial.eval (b j) (x i))) = 0) →
      ∀ i, (p : Ol p) ^ m ∣ d * (c.sum fun g x => (r g).val *ᵥ fun i => MvPolynomial.eval a (x i)) i) →
  FrobeniusSumKillsDcrisAt v r E fun e => a e
def EichlerShimuraSemisimpleLimit : Prop := ∀ (l : ℕ) [Fact l.Prime] (N E : ℕ) (lo hi : ℤ) (k : Fld) [NumberField k] (w : Pl k) (v : UnitarySimilitudeShimura.Over k w)
  (r : Rep N (Ol l)) (a : ℕ → Ol l), lo ≤ hi → (l : Zb) ∈ v.P → IsRep (Gal k) r → AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal k) (gen r) →
  (∀ m : ℕ, ∃ (J : Type) (_ : Fintype J) (ρ : J → Rep N (Ol l)) (b : J → ℕ → Ol l) (D : Set G),
    D ⊆ Gal k ∧ (Gal k : Set G) ⊆ closure D ∧
    (∀ j, IsRep (Gal k) (ρ j) ∧ IsCrystallineWeightsIn N lo hi k v.P (ρ j) ∧ FrobeniusSumKillsDcrisAt v (ρ j) E fun e => b j e) ∧
    ∀ Q : MvPolynomial (D ⊕ ℕ) (Ol l), (∀ j, MvPolynomial.eval (Sum.elim (fun g : D => (ρ j g).val.trace) (b j)) Q = 0) →
      (l : Ol l) ^ m ∣ MvPolynomial.eval (Sum.elim (fun g : D => (r g).val.trace) a) Q) → FrobeniusSumKillsDcrisAt v r E fun e => a e
section
variable {k : Fld} [NumberField k] [IsCMField k] {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ)
def IsScaledHeckeEigenvalue {N : ℕ} (b : ℕ) (T : Finset (Pl k)) {S : Finset (Pl k)} (lam : Pl k → Multiset ℂ) (a : Ix N S → Ol p) : Prop :=
  ∀ x, (lam x.1.1).card = N ∧ ι (a x) = (if x.1.1 ∈ T then (p : ℂ) ^ b else 1) * ev x.1.1 N x.2 (lam x.1.1)
def HasFrobeniusMatrixAt {n : ℕ} {w : Pl k} (v : UnitarySimilitudeShimura.Over k w) (r : Rep n (Ol p)) (A : Matrix (Fin n) (Fin n) (Ql p)) : Prop :=
  ∀ j : Qb →+* Ql p, PadicHodge.Ind j v.P → ∀ f, UnitarySimilitudeShimura.qw w = p ^ f → HasFrobeniusMatrix (PadicHodge.localGaloisComap j k v.P) (PadicHodge.localPullbackRep j r) f A
def EichlerShimuraSupercuspidal (E₀ : Fld) {n : ℕ} (a : (k →+* ℂ) → Fin (n + 1) → ℤ) {w : Pl k} (v : UnitarySimilitudeShimura.Over k w) (w₀ : Pl k) : Prop :=
  ∀ (P : Cusp k (Fin (n + 1))) (r : Rep (n + 1) (Ol p)), Coh a P → SphIn P → AutomorphicRepresentationsGL.SC (P.loc w₀) → (P.loc w).Sph →
    AtS ι E₀ (ovP k p ∪ {w | ¬ (P.loc w).Sph}) (fun w => AutomorphicTensorProduct.sat (P.loc w)) r → PolynomialKillsDcrisAt ι v r (NormalizedHeckePolynomial (n + 1) w (AutomorphicTensorProduct.sat (P.loc w)))
end
def FsX : Prop := AllL fun k _ _ p _ ι => ∀ n (l l' : AlgebraicWeight₂ (A0 k n)) (D : DefiniteUnitaryForms₂ l) (D' : DefiniteUnitaryForms₂ l') Y (S T : Finset (Pl k)) lam w₀,
  UnitaryLift.Unr k → (∀ w ∈ ovP k p, cP w ≠ w ∧ w ∈ S) → w₀ ∈ ovP k p → w₀ ∉ T → (∀ w ∈ S, cP w ∈ S) →
  (∀ w ∈ T, w ∈ ovP k p ∧ cP w ∈ T) → (∀ i w, IsPlaceOfEmbedding ι i w → w ∈ T → wt l i = wt l' i) → IsIrreducibleSubrepresentation D.M Y → IsSphericalAtInertPlaces D.q D.M Y →
  D.Off Y (S \ T : Finset (Pl k)) lam → ∃ (b : ℕ) (a : Ix (n + 1) (S \ T) → Ol p), IsScaledHeckeEigenvalue ι b T lam a ∧
    ∀ m : ℕ, ∃ (J : Type) (_ : Fintype J) (Y' : J → Submodule ℂ D'.M.Y) (lam' : J → Pl k → Multiset ℂ)
      (c : J → Ix (n + 1) (S \ T) → Ol p),
      (∀ j, IsIrreducibleSubrepresentation D'.M (Y' j) ∧ IsSphericalAtInertPlaces D'.q D'.M (Y' j) ∧ (∃ ρ, IsSplitLocalComponent D'.q D'.M (Y' j) w₀ ρ ∧ AutomorphicRepresentationsGL.SC ρ) ∧
        D'.Off (Y' j) (S \ T : Finset (Pl k)) (lam' j) ∧ IsScaledHeckeEigenvalue ι b T (lam' j) (c j)) ∧
      ∀ Q, (∀ j, MvPolynomial.eval (c j) Q = 0) → (p : Ol p) ^ m ∣ MvPolynomial.eval a Q
def SpectralExpansionImplication : Prop := LocalInputs₃ → HeckePreservesSpherical → LocalTraceProperties → UnitarySpectralExpansion → SupercuspidalForcingCharacters → FsX
def R1 : Prop := AllL fun k _ _ p _ ι => ∀ (χ : AutomorphicRepresentationsGL.Hecke k) a (ν : G → (Ol p)ˣ) (w : Pl k) (v : UnitarySimilitudeShimura.Over k w),
  LocalCoefficients.IsRChar ι χ a ν → (p : Zb) ∈ v.P → (∀ x : (Fv k w)ˣ, ‖x.val‖ = 1 → χ.loc w x = 1) →
  PadicHodge.cris 1 p k v.P (r1 ν) ∧ HasFrobeniusMatrixAt v (r1 ν) (Matrix.scalar _ (ι.symm (χ.loc w (SymplecticTransfer.unif w) : ℂ)))
def ExistsTwoCharactersOfWeight : Prop := AllK fun E _ _ => UnitaryLift.Unr E → ∀ (T : Finset (Pl E)) (a : (E →+* ℂ) → Fin 1 → ℤ) (w : Pl E),
  (∀ τ i, a (ComplexEmbedding.conjugate τ) i = -a τ i) → w ∈ T → cP w ≠ w → ∃ χ χ' : AutomorphicRepresentationsGL.Hecke E,
    Coh a χ.cusp ∧ Coh a χ'.cusp ∧ SphIn χ.cusp ∧ SphIn χ'.cusp ∧ (∀ u ∈ T, (χ.cusp.loc u).Sph ∧ (χ'.cusp.loc u).Sph) ∧
    χ.loc w (SymplecticTransfer.unif w) ≠ χ'.loc w (SymplecticTransfer.unif w)
def DOf : Prop := AllL fun k _ _ p _ ι => ∀ (E₀ : Fld) n (l l' : AlgebraicWeight₂ (A0 k n)) (D : DefiniteUnitaryForms₂ l) (D' : DefiniteUnitaryForms₂ l') Y (S : Set (Pl k)) lam
  (r : Rep (n + 1) (Ol p)) (w : Pl k) (v : UnitarySimilitudeShimura.Over k w) (w₀ : Pl k) ρ, 0 < n → UnitarySimilitudeShimura.Base k E₀ → IsLargeCMField k (n + 1) →
  (∀ u ∈ ovP k p, cP (E := k) u ≠ u) → IsIrreducibleSubrepresentation D.M Y → IsSphericalAtInertPlaces D.q D.M Y → S.Finite → D.Off Y S lam → AtS ι E₀ S lam r →
  w ∈ ovP k p → w₀ ∈ ovP k p → w₀ ≠ w → w₀ ≠ cP w → (∀ i, IsPlaceOfEmbedding ι i w ∨ IsPlaceOfEmbedding ι i (cP w) → wt l i = wt l' i) →
  IsSplitLocalComponent D.q D.M Y w ρ → ρ.Sph → EichlerShimuraSupercuspidal ι E₀ l'.a v w₀ → PolynomialKillsDcrisAt ι v r (NormalizedHeckePolynomial (n + 1) w (AutomorphicTensorProduct.sat ρ))
def CongruenceRelationImplication : Prop := SpectralInputs → ConjugatePlaceComponent → Up → WeakGaloisRepresentationsOfCuspForms → FsX → FramedDeformation.CrystallineBox.CrystallineAnyWeight → EichlerShimuraSemisimpleLimit → (∀ (l : ℕ) [Fact l.Prime], Laws l) → DOf
def EsI : Prop := AllL fun k _ _ p _ ι => ∀ (E₀ : Fld) (M n : ℕ) (P : Cusp k (Fin (n + 1))) (l : AlgebraicWeight₂ (A0 k n)) (S : Set (Pl k))
  (r : Rep (n + 1) (Ol p)), Even M → 0 < n → n ≤ M → IsLargeBaseField k E₀ (M + 1) p → Coh l.a P → SphIn P → S.Finite →
  AtS ι E₀ S (fun w => AutomorphicTensorProduct.sat (P.loc w)) r → ∀ (w : Pl k) (v : UnitarySimilitudeShimura.Over k w), w ∈ ovP k p → (P.loc w).Sph → UnitarySimilitudeShimura.SplitE E₀ w →
    Free ι w → (∀ i, IsPlaceOfEmbedding ι i w ∨ IsPlaceOfEmbedding ι i (cP w) → 0 ≤ wt l i (Fin.last n) ∧ wt l i 0 + n ≤ M) →
    PolynomialKillsDcrisAt ι v r (NormalizedHeckePolynomial (n + 1) w (AutomorphicTensorProduct.sat (P.loc w)))
def Lc : Prop := RDw ∧ R1 ∧ FramedDeformation.CrystallineBox.CrystallineAnyWeight ∧ ∀ (l : ℕ) [Fact l.Prime], Laws l ∧ SubQ l
def EichlerShimuraImplication : Prop := SpectralInputs → Up → Down → ConjugatePlaceComponent → WeakGaloisRepresentationsOfCuspForms → CharactersUnramifiedAtPlaces → ExistsTwoCharactersOfWeight → Crystallinity.EvG → DOf → CuspGaloisCongruence → Lc → EsI
def EichlerShimuraOverBaseFields : Prop := AllL fun k _ _ p _ ι => ∀ (E₀ : Fld) (M n : ℕ) (P : Cusp k (Fin (n + 1))) a (S : Set (Pl k))
  (r : Rep (n + 1) (Ol p)), Even M → 0 < n → IsLargeBaseField k E₀ (M + 1) p → Coh a P → (∀ τ, a τ 0 - a τ (Fin.last n) + n ≤ M) → SphIn P →
  S.Finite → AtS ι E₀ S (fun w => AutomorphicTensorProduct.sat (P.loc w)) r → ∀ (w : Pl k) (v : UnitarySimilitudeShimura.Over k w), w ∈ ovP k p →
    (P.loc w).Sph → UnitarySimilitudeShimura.SplitE E₀ w → Free ι w → PolynomialKillsDcrisAt ι v r (NormalizedHeckePolynomial (n + 1) w (AutomorphicTensorProduct.sat (P.loc w)))
def EichlerShimuraBaseFieldOfInputs : Prop := SpectralInputs → WeakGaloisRepresentationsOfCuspForms → ExistsHeckeCharacter → Lc → EsI → EichlerShimuraOverBaseFields
def ForallSphericalPlacesOverP (Q : ∀ (k : Fld) [NumberField k] [IsCMField k] (p : ℕ) [Fact p.Prime] (_ : Ql p ≃+* ℂ) (n : ℕ)
    (_ : Cusp k (Fin (n + 1))) (_ : Rep (n + 1) (Ol p)) (w : Pl k), UnitarySimilitudeShimura.Over k w → Prop) : Prop :=
  AllL fun k _ _ p _ ι => ∀ (n : ℕ) (P : Cusp k (Fin (n + 1))) (r : Rep (n + 1) (Ol p)),
    P.IsRegularAlgebraicConjSelfDual → IsRep (Gal k) r → AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal k) (gen r) →
    (∀ᶠ w in cofinite, ∀ v : UnitarySimilitudeShimura.Over k w, UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P r (NormalizedHeckePolynomial (n + 1) w (AutomorphicTensorProduct.sat (P.loc w)))) →
    ∀ (w : Pl k) (v : UnitarySimilitudeShimura.Over k w), w ∈ ovP k p → (P.loc w).Sph → Q k p ι n P r w v
def EichlerShimuraRankGeTwo : Prop := ForallSphericalPlacesOverP fun k _ _ p _ ι n P r w v => 0 < n → PolynomialKillsDcrisAt ι v r (NormalizedHeckePolynomial (n + 1) w (AutomorphicTensorProduct.sat (P.loc w)))
def EichlerShimuraRankGeTwoOfBaseField : Prop := QuadraticStepExistence → PlaceSplittingProperties → ConjugateSelfDualPolarisation → Crystallinity.PlaceOfEmbeddingExists → (∀ (l : ℕ) [Fact l.Prime], Laws l) → EichlerShimuraOverBaseFields → EichlerShimuraRankGeTwo
def CrystallineFrobeniusDeterminant : Prop := ForallSphericalPlacesOverP fun k _ _ p _ ι n P r w v => (n = 0 → PadicHodge.cris (n + 1) p k v.P r) ∧
  ∀ j : Qb →+* Ql p, PadicHodge.Ind j v.P → ∀ f, UnitarySimilitudeShimura.qw w = p ^ f → ∀ A, HasFrobeniusMatrix (PadicHodge.localGaloisComap j k v.P) (PadicHodge.localPullbackRep j r) f A →
    (AutomorphicTensorProduct.sat (P.loc w)).card = n + 1 ∧
    ι A.det = ((AutomorphicTensorProduct.sat (P.loc w)).map fun α => (SymplecticTransfer.qv w : ℂ) ^ ((((n + 1 : ℕ) : ℂ) - 1) / 2) * α).prod
def FrobeniusDeterminantOfInputs : Prop := SpectralInputs → RDw → R1 → (∀ (l : ℕ) [Fact l.Prime], Laws l) → CrystallineFrobeniusDeterminant
def EsW : Prop := ForallSphericalPlacesOverP fun k _ _ p _ ι n P r w v => PadicHodge.cris (n + 1) p k v.P r ∧ PolynomialKillsDcrisAt ι v r (NormalizedHeckePolynomial (n + 1) w (AutomorphicTensorProduct.sat (P.loc w)))
def WdW : Prop := ForallSphericalPlacesOverP fun k _ _ p _ ι n P r w v => ∀ j : Qb →+* Ql p, PadicHodge.Ind j v.P → ∀ f, UnitarySimilitudeShimura.qw w = p ^ f →
  ∀ R N g, PadicHodge.IsWeilDeligneRepOf (PadicHodge.localGaloisComap j k v.P) (PadicHodge.localPullbackRep j r) R N → g ∈ PadicHodge.localGaloisComap j k v.P → PadicHodge.Deg g 0 f →
    aeval (R g) ((NormalizedHeckePolynomial (n + 1) w (AutomorphicTensorProduct.sat (P.loc w))).map ι.symm.toRingHom) = 0 ∧
    ι (R g).det = ((AutomorphicTensorProduct.sat (P.loc w)).map fun α => (SymplecticTransfer.qv w : ℂ) ^ ((((n + 1 : ℕ) : ℂ) - 1) / 2) * α).prod ∧
    ((∀ t : Multiset ℂ, t.card = n + 1 → (∀ β ∈ t, β ∈ AutomorphicTensorProduct.sat (P.loc w)) → t.prod = (AutomorphicTensorProduct.sat (P.loc w)).prod →
      t = AutomorphicTensorProduct.sat (P.loc w)) → (R g).charpoly.map ι.toRingHom = NormalizedHeckePolynomial (n + 1) w (AutomorphicTensorProduct.sat (P.loc w)))
def EsD : Prop := AllL fun k _ _ p _ ι => ∀ (E₀ : Fld) n (l : AlgebraicWeight₂ (A0 k n)) (D : DefiniteUnitaryForms₂ l) Y (S : Set (Pl k)) lam
  (r : Rep (n + 1) (Ol p)) (w : Pl k) (v : UnitarySimilitudeShimura.Over k w) ρ, 0 < n → UnitarySimilitudeShimura.Base k E₀ → IsLargeCMField k (n + 1) →
  (∀ u ∈ ovP k p, cP (E := k) u ≠ u) → IsIrreducibleSubrepresentation D.M Y → IsSphericalAtInertPlaces D.q D.M Y → S.Finite → D.Off Y S lam → AtS ι E₀ S lam r →
  w ∈ ovP k p → (∃ w₀ ∈ ovP k p, w₀ ≠ w ∧ w₀ ≠ cP w) → IsSplitLocalComponent D.q D.M Y w ρ → ρ.Sph → PolynomialKillsDcrisAt ι v r (NormalizedHeckePolynomial (n + 1) w (AutomorphicTensorProduct.sat ρ))
end EichlerShimuraIwahori
end
end
section
open scoped NumberField TensorProduct Matrix Classical
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup UnitarySimilitudeShimura UnitarySimilitudeShimura.ShimuraTowerCohomology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace EichlerShimuraIwahori.CongruenceRelationDatum
open EichlerShimuraIwahori.DeepNormalLevel EichlerShimuraIwahori.LevelQuotientAction EichlerShimuraIwahori.DeepLevelPointSurjective EichlerShimuraIwahori.CorrespondencePointPermutation
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I}
variable {E₀ : Fld} {K : Subgroup (UnitarySimilitudeGroupType B C)} {w : Pl k} {ψ : Spl B N w}
  {E : ℕ} {φ : ℕ → UnitarySimilitudeGroupType B C → ℤ} {hφ : ∀ e, HFn K (φ e)}
variable (M : Model T E₀ K ψ) (hK : T.sm K) (L : Deep T K E φ hφ)

def datum : EichlerShimuraIwahori.Dat M.f :=
  haveI := normal_of L.nor
  { XK := T.S K
    fK := T.f K
    jX := M.j
    pbX := M.pb
    S := T.S L.K'
    b := T.t 1 L.K' K L.sm hK (one_adm L)
    fe := T.transition_finiteEtale₂ 1 L.K' K L.sm hK (one_adm L)
    c₀ := levelHeckeCorrespondence M hK L 1 (one_adm L)
    j₀ := levelHeckeCorrespondenceMap M hK L 1 (one_adm L)
    pb₀ := by rw [T.t_over]; exact (cSpec M hK L 1 (one_adm L)).1
    ov₀ := (cSpec M hK L 1 (one_adm L)).2.1
    J := HeckeSupportIndex E φ hφ
    c := fun x => levelHeckeCorrespondence M hK L x.2.1.out (L.adm x)
    j := fun x => levelHeckeCorrespondenceMap M hK L x.2.1.out (L.adm x)
    ov := fun x => (cSpec M hK L _ (L.adm x)).2.1
    Δ := ↥K ⧸ L.K'.subgroupOf K
    finΔ := levelQuotientFintype L.sm hK
    t := levelQuotientAct L.sm L.nor
    t_mul := levelQuotientAct_mul L.sm L.nor
    t_over := levelQuotientAct_comp_projection L.sm L.nor hK L.le (one_adm L)
    surj := surjP hK L
    trans := transP hK L
    m := fun x => φ x.1 x.2.1.out
    e := fun x => x.1
    perm := exists_perm_heckeSupportIndex_correspondence M hK L }

theorem datum_rel_of_heckeFrobeniusCongruenceRelation (v : Over k w) (hR : EichlerShimuraIwahori.HeckeFrobeniusCongruenceRelation M v E φ) : (datum M hK L).Rel v := by
  refine ⟨fun z => ?_, fun y x z hx z' => ?_⟩
  · obtain ⟨p, rfl⟩ := M.red_surj v z
    refine ⟨⟨(T.pt K p).1 ≫ M.j, ?_⟩, M.red_spec v p _ rfl⟩
    rw [Category.assoc, M.pb.w, ← Category.assoc, (T.pt K p).2, spectrumMap_comp_localizedIntegers]
  · obtain ⟨p, hp⟩ := yPoint hK L y
    have hz : ∀ a : HeckeSupportIndex E φ hφ, z a = M.red v (T.act p a.2.1.out) := fun a => by
      have h1 := (hx a).1
      have h2 : (x a).1 = (T.pt K (T.act p a.2.1.out)).1 ≫ M.j := by
        rw [h1, hp]
        show (T.pt L.K' p).1 ≫ levelHeckeCorrespondenceMap M hK L _ (L.adm a) ≫ (levelHeckeCorrespondence M hK L _ (L.adm a)).c₁ = _
        rw [(cSpec M hK L _ _).2.2, ← Category.assoc, T.pt_t]
      exact red_unique v M.sp.2 (hx a).2 (M.red_spec v _ _ h2)
    have hR' := hR p z'
    have key : ∀ e : ℕ, (∑ᶠ δ : UnitarySimilitudeGroupType B C ⧸ K, if v.Fr e (M.red v (T.act p δ.out)) z' then φ e δ.out else 0) =
        ∑ δ ∈ HeckeSupportCosets₂ (φ e) (hφ e), if v.Fr e (M.red v (T.act p δ.out)) z' then φ e δ.out else 0 := fun e =>
      finsum_eq_sum_of_support_subset _ (fun δ hδ => by
        rw [Finset.mem_coe, mem_Fs]; intro h0; apply hδ; simp [h0])
    simp_rw [key] at hR'
    refine Eq.trans ?_ hR'
    rw [← Fin.sum_univ_eq_sum_range (fun e => ∑ δ ∈ HeckeSupportCosets₂ (φ e) (hφ e),
      if v.Fr e (M.red v (T.act p δ.out)) z' then φ e δ.out else 0) E]
    show ∑ a : HeckeSupportIndex E φ hφ, (if v.Fr (a.1 : ℕ) (z a) z' then φ a.1 a.2.1.out else 0) = _
    simp_rw [hz]
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun e _ => ?_
    exact Finset.sum_coe_sort (HeckeSupportCosets₂ (φ e) (hφ e))
      (fun δ => if v.Fr (e : ℕ) (M.red v (T.act p δ.out)) z' then φ e δ.out else 0)
end EichlerShimuraIwahori.CongruenceRelationDatum
end
end
section
open scoped NumberField TensorProduct Matrix Classical
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup UnitarySimilitudeShimura UnitarySimilitudeShimura.ShimuraTowerCohomology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace EichlerShimuraIwahori
open EichlerShimuraIwahori.SubrepresentationModel EichlerShimuraIwahori.DeepLevelPointSurjective EichlerShimuraIwahori.CongruenceRelationDatum EichlerShimuraIwahori.HeckeOperatorGenericFibre EichlerShimuraIwahori.HeckeTermIdentity EichlerShimuraIwahori.TowerCohomologyPackage

theorem weightZeroCongruenceRelation_holds : EichlerShimuraIwahori.WeightZeroCongruenceRelation := by
  intro k E₀ _ _ B _ _ _ _ _ N _ C I T l _ W hW hC hPR ⟨K₀, hK₀⟩
  refine ⟨baseLevelCohomologyData hW hC ⟨K₀, hK₀⟩, ?_⟩
  intro K w ψ M v E φ hK hl hφ hR i n r Tm hs
  obtain ⟨L⟩ := deep_ex (T := T) hK E φ hφ
  have h1 : kappa0 M hK L ≫ (datum M hK L).j₀ = pullback.fst _ _ := kap_spec M hK L
  have h2 : ∀ a, gamma0 M hK L a ≫ pullback.fst _ _ = kappa0 M hK L ≫ (datum M hK L).j a ≫ ((datum M hK L).c a).c₁ ∧
      gamma0 M hK L a ≫ pullback.snd _ _ = pullback.snd _ _ := fun x => ⟨gam_fst M hK L x, gam_snd M hK L x⟩
  have h3 : ∀ a, (datum M hK L).e a < E := fun x => x.1.2
  have h4 : ∀ e < E, W.pull (bcMap (LocalizedIntegers.toQ w) (datum M hK L).c₀.c₂ (datum M hK L).c₀.h₂) i ∘ₗ
      HeckeOpGenericFibre M hK hW ⟨K₀, hK₀⟩ (hφ := hφ) e = ∑ a, (if (datum M hK L).e a = e then (datum M hK L).m a else 0) •
      W.pull (gamma0 M hK L a) i := fun e he => ident M hK L hW ⟨K₀, hK₀⟩ e he
  have h5 : IsSubquotientWithOperators (loc k v.P) (W.gal M.f (LocalizedIntegers.toQ w) i) ⊤ E (HeckeOpGenericFibre M hK hW ⟨K₀, hK₀⟩ (hφ := hφ)) r Tm :=
    subT_model M hK hW ⟨K₀, hK₀⟩ v r Tm hs
  exact hPR k w v M.X M.f (N - 1) (datum M hK L) M.sp hl (datum_rel_of_heckeFrobeniusCongruenceRelation M hK L v hR) i E (kappa0 M hK L) (gamma0 M hK L)
    (HeckeOpGenericFibre M hK hW ⟨K₀, hK₀⟩ (hφ := hφ)) h1 h2 h3 h4 n r Tm h5
end EichlerShimuraIwahori

end
end
section
open scoped NumberField TensorProduct Matrix Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
noncomputable section
namespace EichlerShimuraIwahori
namespace CentralHeckeCoefficients
open UnitarySimilitudeShimura UnitarySimilitudeShimura.CC UnitarySimilitudeShimura.B1 FrobeniusReductionTerm
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} {C : AdConj k} {w : Pl k} {ψ : Spl B N w}
  [NeZero N] {I : Inf k B N} {T : Tower C I} {E₀ : Fld} {K : Subgroup (UnitarySimilitudeGroupType B C)}

theorem cen_comm {c : UnitarySimilitudeGroupType B C} (hcc : c ∈ Subgroup.center (UnitarySimilitudeGroupType B C)) (x : UnitarySimilitudeGroupType B C) : c * x = x * c :=
  (Subgroup.mem_center_iff.1 hcc x).symm

theorem HC_eq {c : UnitarySimilitudeGroupType B C} {j : ℕ} (hj : j ≤ N) (δ : UnitarySimilitudeGroupType B C) :
    HeckePolynomialCoeff K ψ c (N - j) δ = SubspaceSumTelescoping.heckePolynomialSignPow (qw w) j * upW K ψ (fun g => HeckeIndicator₂ w N j g⁻¹) (δ * (c ^ j)⁻¹) := by
  have hNj : N - (N - j) = j := by omega
  simp only [HeckePolynomialCoeff, SubspaceSumTelescoping.heckePolynomialSignPow, hNj]

theorem term (J : Inc (C := C) ψ) (hK : GoodAt E₀ K ψ) (M : Model T E₀ K ψ) (v : Over k w) (hsm : T.sm K)
    {c : UnitarySimilitudeGroupType B C} (hcc : c ∈ Subgroup.center (UnitarySimilitudeGroupType B C)) (p : T.Pt) (z : Pts M.f v.toRes)
    {κ : GLw w N} (hκ : κ ∈ IntegralGLSet w N) {j : ℕ} (hj : j ≤ N) :
    ∑ᶠ δ : UnitarySimilitudeGroupType B C ⧸ K, (if v.Fr (N - j) (M.red v (T.act p δ.out)) z then HeckePolynomialCoeff K ψ c (N - j) δ.out else 0) =
      SubspaceSumTelescoping.heckePolynomialSignPow (qw w) j * ∑ S ∈ subs (kw w) N j,
        FrobeniusReductionIndicator J M v (T.act p (J.ι ((zs w N)⁻¹ * κ))) z c j S := by
  set P := T.act p (J.ι ((zs w N)⁻¹ * κ))
  set ε := SubspaceSumTelescoping.heckePolynomialSignPow (qw w) j
  set D : GLw w N → ℤ := fun g => HeckeIndicator₂ w N j g⁻¹
  have hD : HFn (KOs w N) D := HeckeFunctionInverse.heckeFunction_inv hj
  have hU := J.heckeFunction_globalHeckeLift hK hD
  have hcj : c ^ j ∈ Subgroup.center (UnitarySimilitudeGroupType B C) := Subgroup.pow_mem _ hcc j
  have hcji : (c ^ j)⁻¹ ∈ Subgroup.center (UnitarySimilitudeGroupType B C) := Subgroup.inv_mem _ hcj
  have hredK : ∀ q a, a ∈ K → M.red v (T.act q a) = M.red v q := fun q a ha => red_K M v hsm q ha
  let F : UnitarySimilitudeGroupType B C → ℤ := fun δ => if v.Fr (N - j) (M.red v (T.act p δ)) z then HeckePolynomialCoeff K ψ c (N - j) δ else 0
  let F₁ : UnitarySimilitudeGroupType B C → ℤ := fun δ =>
    if v.Fr (N - j) (M.red v (T.act p (δ * c ^ j))) z then ε * upW K ψ D δ else 0
  let F₂ : GLw w N → ℤ := fun g => if v.Fr (N - j) (M.red v (T.act p (J.ι g * c ^ j))) z then ε * D g else 0
  let Φ : Set (Fin N → Ew k w) → ℤ := fun A =>
    if v.Fr (N - j) (M.red v (T.act P (J.ι (hh w N A) * c ^ j))) z then ε else 0
  have hRF : B1.IsRightInvariantUnder₂ K F := fun g a ha => by
    simp only [F]
    rw [T.act_mul, hredK _ _ ha, HC_eq hj, HC_eq hj, mul_assoc, ← cen_comm hcji, ← mul_assoc,
      hr K hU _ a ha]
  have hRF1 : B1.IsRightInvariantUnder₂ K F₁ := fun g a ha => by
    simp only [F₁]
    rw [mul_assoc, ← cen_comm hcj, ← mul_assoc, T.act_mul, hredK _ _ ha, hr K hU _ a ha]
  have hRF2 : B1.IsRightInvariantUnder₂ (KOs w N) F₂ := fun g a ha => by
    simp only [F₂]
    rw [map_mul, mul_assoc, ← cen_comm hcj, ← mul_assoc, T.act_mul, hredK _ _ (J.localEmbedding_mem_level_of_integral hK ha),
      hr (KOs w N) hD _ a ha]
  have hΦ : ∀ S, Φ (Lam S) = ε * FrobeniusReductionIndicator J M v P z c j S := fun S => by
    simp only [Φ, FrobeniusReductionIndicator]; split_ifs <;> simp
  have key : ∀ g, F₂ ((zs w N)⁻¹ * κ * g) = if g ∈ HeckeDoubleCoset₂ w N (N - j) then Φ (lat w N g) else 0 := by
    intro g
    have hκs : κ ∈ KOs w N := mem_integralGL_iff.2 hκ
    have hT : ((zs w N)⁻¹ * κ * g)⁻¹ ∈ HeckeDoubleCoset₂ w N j ↔ g ∈ HeckeDoubleCoset₂ w N (N - j) := by
      rw [inv_T hj, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
      exact ⟨fun h => by simpa using LocalHeckeLift.mul_mem_Tset_left (inv_mem hκs) h, LocalHeckeLift.mul_mem_Tset_left hκs⟩
    have hKg : g⁻¹ * hh w N (lat w N g) ∈ KOs w N := lat_inj (lattice_representative_lattice g)
    have hred : M.red v (T.act p (J.ι ((zs w N)⁻¹ * κ * g) * c ^ j)) =
        M.red v (T.act P (J.ι (hh w N (lat w N g)) * c ^ j)) := by
      have e1 : J.ι (hh w N (lat w N g)) * c ^ j = (J.ι g * c ^ j) * J.ι (g⁻¹ * hh w N (lat w N g)) := by
        rw [mul_assoc (J.ι g), cen_comm hcj, ← mul_assoc, ← map_mul, mul_inv_cancel_left]
      rw [e1, T.act_mul P, hredK _ _ (J.localEmbedding_mem_level_of_integral hK hKg), map_mul, mul_assoc, T.act_mul p]
    simp only [F₂, D, HeckeIndicator₂, Set.indicator_apply, Pi.one_apply, hT, Φ, hred]
    split_ifs <;> simp
  have hNj : N - (N - j) = j := by omega
  calc ∑ᶠ δ : UnitarySimilitudeGroupType B C ⧸ K, F δ.out
      = ∑ᶠ δ : UnitarySimilitudeGroupType B C ⧸ K, F (c ^ j * δ.out) := (fs_lmul K hRF (c ^ j)).symm
    _ = ∑ᶠ δ : UnitarySimilitudeGroupType B C ⧸ K, F₁ δ.out := finsum_congr fun δ => by
        simp only [F, F₁]
        rw [HC_eq hj, cen_comm hcj, mul_inv_cancel_right]
    _ = ∑ᶠ y : GLw w N ⧸ KOs w N, F₁ (J.ι y.out) := J.transfer hK F₁ hRF1
        (fun δ hδ => by simp only [F₁, J.globalHeckeLift_eq_ite hK, if_neg hδ, mul_zero, ite_self])
        (hU.2.subset fun x hx h0 => hx (by simp only [F₁, h0, mul_zero, ite_self]))
    _ = ∑ᶠ y : GLw w N ⧸ KOs w N, F₂ y.out := finsum_congr fun y => by simp only [F₁, F₂, J.globalHeckeLift_localEmbedding hK]
    _ = ∑ᶠ y : GLw w N ⧸ KOs w N, F₂ ((zs w N)⁻¹ * κ * y.out) := (fs_lmul (KOs w N) hRF2 _).symm
    _ = ∑ᶠ y : GLw w N ⧸ KOs w N, (if y.out ∈ HeckeDoubleCoset₂ w N (N - j) then Φ (lat w N y.out) else 0) :=
        finsum_congr fun y => key y.out
    _ = ∑ S ∈ subs (kw w) N (N - (N - j)), Φ (Lam S) := finsum_Tset_eq_sum_subspaces (Nat.sub_le N j) Φ
    _ = _ := by rw [hNj, Finset.mul_sum]; exact Finset.sum_congr rfl fun S _ => hΦ S

end CentralHeckeCoefficients
end EichlerShimuraIwahori
end
end
section
open scoped NumberField TensorProduct Matrix Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
noncomputable section
namespace EichlerShimuraIwahori
open UnitarySimilitudeShimura UnitarySimilitudeShimura.CC UnitarySimilitudeShimura.B1

theorem stF (hS : UnitarySimilitudeShimura.StSoft) : StF := by
  intro k E₀ _ _ B _ _ _ _ _ N _ C S I T K w ψ M v hH hsm hsp hg c hc
  obtain ⟨htg, -, hinc, hcz, -⟩ := hS k E₀ B N C S hH
  have hq : (qw w : ℚ) ≠ 0 := by
    intro h
    have h1 := SymplecticTransfer.one_lt_residueCard₇ w
    rw [SymplecticTransfer.residueCard_eq_card_quotient₂] at h1
    have h2 : qw w = 0 := by exact_mod_cast h
    unfold qw at h2
    rw [h2] at h1
    norm_num at h1
  have hw := (hcz w 1 hsp one_ne_zero).1
  obtain ⟨ι, hι, -, -, hcomm⟩ := hinc w ψ hw
  let J : Inc (C := C) ψ := ⟨ι, hι, hcomm, hw⟩
  have hcc : c ∈ Subgroup.center (UnitarySimilitudeGroupType B C) := by
    obtain ⟨c', -, hc', hu⟩ := (hcz w _ hsp (inv_ne_zero hq)).2
    rw [hu c hc]; exact hc'
  refine ⟨fun e => ?_, fun p z => ?_⟩
  · have hci : (c ^ (N - e))⁻¹ ∈ Subgroup.center (UnitarySimilitudeGroupType B C) :=
      Subgroup.inv_mem _ (Subgroup.pow_mem _ hcc _)
    exact HeckeFunctionInverse.heckeFunction_const_mul K (HeckeFunctionInverse.heckeFunction_translate_central K (J.heckeFunction_globalHeckeLift hg (HeckeFunctionInverse.heckeFunction_inv (Nat.sub_le N e))) _
      (CentralHeckeCoefficients.cen_comm hci)) _
  · obtain ⟨κ, hκ, hP⟩ := SubspaceColumnBasis.base_ex J M v p
    rw [← Finset.sum_range_reflect]
    refine Eq.trans (Finset.sum_congr rfl fun j hj => ?_) (FrobeniusReductionTermSum.sum_frobeniusReductionIndicator J M v _ z hc hcc hP)
    have hjN : j ≤ N := by simpa [Nat.lt_succ_iff] using hj
    rw [show N + 1 - 1 - j = N - j by omega]
    exact CentralHeckeCoefficients.term J hg M v hsm hcc p z hκ hjN

end EichlerShimuraIwahori

end
end
section
open scoped Classical
open UnitarySimilitudeShimura UnitarySimilitudeShimura.Hk
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori
namespace HeckeCoefficientCommutation
section abs
variable {Γ : Type} [Group Γ] {K : Subgroup Γ} {R V : Type} [Field R] [AddCommGroup V] [Module R V]
  {ρ : Γ →* Module.End R V}

theorem hk_central_translate {D D' : Γ → ℤ} (hD : HFn K D) {z : Γ} (hz : ∀ g, z * g = g * z) (e : ∀ g, D' g = D (z * g)) :
    HFn K D' ∧ ∀ y ∈ subgroupFixedVectors K ρ, hk K ρ D' y = ρ z⁻¹ (hk K ρ D y) := by
  have hD' : HFn K D' := by
    refine ⟨fun a ha g => ⟨?_, ?_⟩, ?_⟩
    · rw [e, e, ← mul_assoc, hz, mul_assoc, (hD.1 a ha _).1]
    · rw [e, e, ← mul_assoc, (hD.1 a ha _).2]
    · refine ((sup hD).image (z⁻¹ • ·)).finite_toSet.subset fun δ h => ?_
      refine mem_img hD z⁻¹ δ ?_
      rw [inv_inv, ← e]; exact h
  refine ⟨hD', fun y hy => ?_⟩
  have hA : ∀ δ ∉ sup hD', D' δ.out = 0 := fun δ h => by by_contra h'; exact h ((mem_sup hD').2 h')
  have e1 := LocalHeckeLift.fs_left (U := K) (M := V) z (f := fun u => D u • ρ u y) (fun g a ha => by
    rw [(hD.1 a ha _).2, fix_mul hy _ ha])
  have e2 : ρ z (hk K ρ D' y) = hk K ρ D y := by
    rw [LocalHeckeLift.heckeOperator_eq_finsum hD, ← e1, hk_apply_eq_sum_of_support_subset D' _ hA, map_sum, finsum_eq_sum_of_support_subset (s := sup hD')]
    · refine Finset.sum_congr rfl fun δ _ => ?_
      rw [map_zsmul, e, map_mul, Module.End.mul_apply]
    · intro δ h
      by_contra h'
      exact h (by simp [← e, hA δ h'])
  rw [← e2, ← Module.End.mul_apply, ← map_mul]
  simp

theorem hk_int_mul {D : Γ → ℤ} (hD : HFn K D) (n : ℤ) (x : V) :
    hk K ρ (fun g => n * D g) x = n • hk K ρ D x := by
  have hA : ∀ δ ∉ sup hD, D δ.out = 0 := fun δ h => by by_contra h'; exact h ((mem_sup hD).2 h')
  rw [hk_apply_eq_sum_of_support_subset _ (sup hD) (fun δ h => by simp [hA δ h]), hk_apply_eq_sum_of_support_subset D _ hA, Finset.smul_sum]
  refine Finset.sum_congr rfl fun δ _ => ?_
  rw [mul_smul]
end abs
end HeckeCoefficientCommutation
end EichlerShimuraIwahori

namespace EichlerShimuraIwahori
namespace HeckeCoefficientCommutation
section gu
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} [NeZero N] {C : AdConj k} {K : Subgroup (UnitarySimilitudeGroupType B C)} {w : Pl k} {ψ : Spl B N w}
  {a : GLw w N →* UnitarySimilitudeGroupType B C} {R V : Type} [Field R] [AddCommGroup V] [Module R V] {ρ : UnitarySimilitudeGroupType B C →* Module.End R V}

theorem heckeFunction_localHeckeElement (hI : IsInc ψ a) (S : LocalHeckeLift.Sp (cwG ψ) a K (KOs w N)) {m : ℕ} (hm : m ≤ N) :
    HFn K (upW K ψ (HeckeEigenvectors.AdjointHeckeIndicator w N m)) := by
  rw [LocalHeckeLift.localLift_eq_lift hI]; exact S.heckeFunction_lift (HeckeEigenvectors.isHeckeFunction_adjointHeckeIndicator (w := w) (N := N) hm)

theorem hc_eq (hI : IsInc ψ a) (S : LocalHeckeLift.Sp (cwG ψ) a K (KOs w N)) {c : UnitarySimilitudeGroupType B C}
    (hc : c ∈ Subgroup.center (UnitarySimilitudeGroupType B C)) {e : ℕ} {x : V} (hx : x ∈ subgroupFixedVectors K ρ) :
    hk K ρ (HeckePolynomialCoeff K ψ c e) x = ((-1) ^ (N - e) * (qw w : ℤ) ^ ((N - e) * (N - e - 1) / 2)) •
      ρ (c ^ (N - e)) (hk K ρ (upW K ψ (HeckeEigenvectors.AdjointHeckeIndicator w N (N - e))) x) := by
  have hD := heckeFunction_localHeckeElement hI S (Nat.sub_le N e)
  have hz : ∀ g, (c ^ (N - e))⁻¹ * g = g * (c ^ (N - e))⁻¹ := fun g =>
    ((Subgroup.mem_center_iff.1 (inv_mem (pow_mem hc (N - e)))) g).symm
  obtain ⟨hD', e'⟩ := hk_central_translate (ρ := ρ) hD (z := (c ^ (N - e))⁻¹) hz
    (D' := fun g => upW K ψ (HeckeEigenvectors.AdjointHeckeIndicator w N (N - e)) ((c ^ (N - e))⁻¹ * g)) (fun g => rfl)
  have eHC : HeckePolynomialCoeff K ψ c e = fun δ => ((-1) ^ (N - e) * (qw w : ℤ) ^ ((N - e) * (N - e - 1) / 2)) *
      (fun g => upW K ψ (HeckeEigenvectors.AdjointHeckeIndicator w N (N - e)) ((c ^ (N - e))⁻¹ * g)) δ := by
    funext δ
    simp only [HeckePolynomialCoeff]
    rw [hz δ]
    rfl
  rw [eHC]
  refine (hk_int_mul hD' _ x).trans ?_
  rw [e' x hx, inv_inv]

theorem hc_comm (hI : IsInc ψ a) (S : LocalHeckeLift.Sp (cwG ψ) a K (KOs w N)) {c : UnitarySimilitudeGroupType B C}
    (hc : c ∈ Subgroup.center (UnitarySimilitudeGroupType B C)) {e : ℕ} {φ : UnitarySimilitudeGroupType B C → ℤ} (hφ : HFn K φ) {x : V}
    (hx : x ∈ subgroupFixedVectors K ρ) : hk K ρ (HeckePolynomialCoeff K ψ c e) (hk K ρ φ x) = hk K ρ φ (hk K ρ (HeckePolynomialCoeff K ψ c e) x) := by
  have hT := HeckeEigenvectors.isHeckeFunction_adjointHeckeIndicator (w := w) (N := N) (Nat.sub_le N e)
  rw [hc_eq hI S hc (heckeOperator_mem_fixedVectors₃ hφ hx), hc_eq hI S hc hx, LocalHeckeLift.localLift_eq_lift hI,
    S.heckeOperator_lift_comm hT hφ (fun D hD => LocalHeckeLift.conv_comm hT hD) hx, map_zsmul]
  congr 1
  have hcg : UnitarySimilitudeShimura.D.CommutesWithGroup ρ (ρ (c ^ (N - e))) := fun g => by
    rw [← map_mul, ← map_mul, (Subgroup.mem_center_iff.1 (pow_mem hc (N - e)) g)]
  exact LinearMap.congr_fun (UnitarySimilitudeShimura.D.CommutesWithGroup.hk hcg hφ) _
end gu
end HeckeCoefficientCommutation
end EichlerShimuraIwahori
end
end
section
open scoped Classical
open Polynomial UnitarySimilitudeShimura UnitarySimilitudeShimura.Hk IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori
namespace HeckeCoefficientEigenvalues

theorem prod_scale {ι : Type} (s : Finset ι) (f : ι → ℂ) (z : ℂ) :
    (∏ i ∈ s, (X - C (f i))).scaleRoots z = ∏ i ∈ s, (X - C (f i * z)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, mul_scaleRoots_of_noZeroDivisors, ih, X_sub_C_scaleRoots]

theorem coeff_dual {N q : ℕ} (hq : 0 < q) {t : ℕ → ℂ} {α : Fin N → ℂ} (h : hpoly N q t = ∏ i, (X - C (α i)))
    (hN : t N ≠ 0) (z : ℂ) {e : ℕ} (he : e ≤ N) :
    (∏ i, (X - C (z * (q : ℂ) ^ (N - 1) / α i))).coeff e =
      (-1) ^ (N - e) * (q : ℂ) ^ ((N - e) * (N - e - 1) / 2) * z ^ (N - e) * (t e / t N) := by
  have hd := HeckeEigenvectors.hpoly_dual hq h hN (s := fun j => t (N - j) / t N) (fun j _ => rfl)
  have e1 : ∏ i, (X - C (z * (q : ℂ) ^ (N - 1) / α i)) =
      (hpoly N q fun j => t (N - j) / t N).scaleRoots z := by
    rw [hd, prod_scale]
    refine Finset.prod_congr rfl fun i _ => ?_
    congr 2; ring
  have hdeg : (hpoly N q fun j => t (N - j) / t N).natDegree = N := by
    rw [hd, natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
    simp
  rw [e1, coeff_scaleRoots, hdeg]
  have hc := UnitarySimilitudeShimura.Cg.hpoly_coeff N q (fun j => t (N - j) / t N) (n := N - e) (Nat.sub_le N e)
  simp only [show N - (N - e) = e by omega] at hc
  rw [hc]
  ring

theorem pow_scalar {V : Type} [AddCommGroup V] [Module ℂ V] (f : Module.End ℂ V) {x : V} {z : ℂ}
    (h : f x = z • x) (m : ℕ) : (f ^ m) x = z ^ m • x := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, Module.End.mul_apply, h, map_smul, ih, smul_smul, pow_succ, mul_comm]

variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} [NeZero N] {C : AdConj k}

theorem hc_eig [IsTopologicalGroup (UnitarySimilitudeGroupType B C)] {E₀ : Fld} {K : Subgroup (UnitarySimilitudeGroupType B C)} {w : Pl k} {ψ : Spl B N w}
    {a : GLw w N →* UnitarySimilitudeGroupType B C} (ho : IsOpen (K : Set (UnitarySimilitudeGroupType B C))) (hc : IsCompact (K : Set (UnitarySimilitudeGroupType B C)))
    (hG : GoodAt E₀ K ψ) (hI : IsInc ψ a) (hcm : ∀ g δ, cwG ψ δ = 1 → Commute (a g) δ)
    {P : Submodule ℂ (UnitarySimilitudeGroupType B C → ℂ)} (hP : ConstU P) (hne : P ⊓ subgroupFixedVectors K (rt _) ≠ ⊥)
    (hfd : FiniteDimensional ℂ (DoubleCosetFunctions K (Del B C))) {y : UnitarySimilitudeGroupType B C → ℂ} {α : Fin N → ℂ} (hy : y ∈ P) (hy0 : y ≠ 0)
    (hE : EigV w N ((rt _).comp a) y α) {c : UnitarySimilitudeGroupType B C} (hcc : c ∈ Subgroup.center (UnitarySimilitudeGroupType B C)) {z : ℂ}
    (hz : rt _ c y = z • y) {e : ℕ} (he : e ≤ N) :
    ∀ x ∈ P ⊓ subgroupFixedVectors K (rt _), hk K (rt _) (HeckePolynomialCoeff K ψ c e) x =
      (∏ i, (X - Polynomial.C (z * (qw w : ℂ) ^ (N - 1) / α i))).coeff e • x := by
  intro x hx
  by_cases hx0 : x = 0
  · subst hx0; simp
  have S := LocalHeckeLift.splitting_of_goodAt₂ hG hI hcm
  obtain ⟨α₀, hα₀⟩ := UnitarySimilitudeShimura.D.eig_const ho hc hG hI hcm hP hne hfd
  obtain ⟨hfx, tx, htx, -⟩ := hα₀ x hx
  obtain ⟨hfy, ty, hty, hpy⟩ := hE
  have hirr : HS.Irr (rt (UnitarySimilitudeGroupType B C)) P := ⟨hP.2.1, hP.2.2.1, hP.2.2.2⟩
  have hu := UnitarySimilitudeShimura.HeckeEigenvalueUniqueness.uniq_split (H := GLw w N) (p := cwG ψ) (a := a) (fun g => (hI g).2) hcm
    (UnitarySimilitudeShimura.HeckeEigenvalueUniqueness.kos_open (w := w) (N := N)) (UnitarySimilitudeShimura.HeckeEigenvalueUniqueness.kos_compact (w := w) (N := N)) hirr
    (ι := Fin (N + 1)) (T := fun j => HeckeIndicator₂ w N j) (fun j => LocalHeckeLift.heckeFunction_heckeIndicator j)
    (fun j D hD => LocalHeckeLift.conv_comm (LocalHeckeLift.heckeFunction_heckeIndicator j) hD) hy hx.1 hy0 hx0
    (fun c' hc' => mem_subgroupFixedVectors₂.1 hfy c' hc') (fun c' hc' => mem_subgroupFixedVectors₂.1 hfx c' hc')
    (t := fun j => ty j) (t' := fun j => tx j)
    (fun j => hty j (Nat.lt_succ_iff.1 j.2)) (fun j => htx j (Nat.lt_succ_iff.1 j.2))
  have ht : ∀ j ≤ N, tx j = ty j := fun j hj => (congrFun hu ⟨j, Nat.lt_succ_iff.2 hj⟩).symm
  have hpx : hpoly N (qw w) tx = ∏ i, (X - Polynomial.C (α i)) := (HeckeEigenvectors.hpoly_congr ht).trans hpy
  have h1 : hk (KOs w N) ((rt _).comp a) (HeckeIndicator₂ w N (N - (N - e))) x = tx e • x := by
    rw [show N - (N - e) = e by omega]; exact htx e he
  have hTv := HeckeEigenvectors.hk_Tv_eigenvalue_div (w := w) (N := N) (Nat.sub_le N e) hfx h1 (htx N le_rfl) hx0
  have hloc : hk K (rt _) (upW K ψ (HeckeEigenvectors.AdjointHeckeIndicator w N (N - e))) x = (tx e / tx N) • x := by
    rw [LocalHeckeLift.localLift_eq_lift hI, S.heckeOperator_lift_eq (HeckeEigenvectors.isHeckeFunction_adjointHeckeIndicator (w := w) (N := N) (Nat.sub_le N e)) hx.2]
    exact hTv.2
  have hcz : (rt _ (c ^ (N - e))) x = z ^ (N - e) • x := by
    rw [map_pow]; exact pow_scalar _ (UnitarySimilitudeShimura.D.central_scalar hP hcc hy hy0 hz x hx.1) _
  rw [HeckeCoefficientCommutation.hc_eq hI S hcc hx.2, hloc, map_smul, hcz, smul_smul,
    coeff_dual (HeckeEigenvectors.residueCard_pos₄ w) hpx hTv.1 z he, ← Int.cast_smul_eq_zsmul ℂ, smul_smul]
  congr 1
  push_cast
  ring
end HeckeCoefficientEigenvalues
end EichlerShimuraIwahori
end
end
section
open scoped Classical NumberField TensorProduct Matrix
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement UnitarySimilitudeShimura Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori
namespace RestrictedCongruenceRelation
variable {l : ℕ} [Fact l.Prime] {N : ℕ}

def homOf {k : Fld} (r : Rep N (Ol l)) (hr : IsRep (Gal k) r) : ↥(Gal k) →* GL (Fin N) (Ql l) where
  toFun g := gen r g.1
  map_one' := by simp [gen, IsHom.one hr.1]
  map_mul' a b := by simp only [Subgroup.coe_mul, gen, hr.1 _ a.2 _ b.2, map_mul]

def localGaloisRestriction (j : Qb →+* Ql l) (k : Fld) (P : Ideal Zb) : ↥(PadicHodge.localGaloisComap j k P) →* ↥(Gal k) where
  toFun g := ⟨PadicHodge.res j g.1, (Subgroup.mem_inf.1 g.2).2⟩
  map_one' := Subtype.ext (map_one (PadicHodge.res j))
  map_mul' a b := Subtype.ext (map_mul (PadicHodge.res j) a.1 b.1)

theorem crystalline_eichlerShimura_of {k : Fld} [NumberField k] {w : HeightOneSpectrum (𝓞 k)} (v : Over k w) (hSs : SemisimplificationKilling l)
    {d : ℕ} {r₁ r : Rep N (Ol l)} (hr₁ : IsRep (Gal k) r₁) (hr : IsRep (Gal k) r) (hss : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal k) (gen r))
    (htr : ∀ g ∈ Gal k, (gen r₁ g).val.trace = (gen r g).val.trace) (hcb : CrisBox d k v.P r₁)
    {E : ℕ} {Tm : ℕ → Matrix (Fin N) (Fin N) (Ql l)} {a : ℕ → Ql l}
    (hcg : ∀ e < E, ∀ g ∈ Gal k, Commute (Tm e) (gen r₁ g).val)
    (hcc : ∀ e < E, ∀ e' < E, Commute (Tm e) (Tm e'))
    (hnil : ∀ e < E, IsNilpotent (Tm e - Matrix.scalar (Fin N) (a e)))
    (hest : EST v (gen r₁) E Tm)
    (hRD : ∀ j : Qb →+* Ql l, PadicHodge.Ind j v.P → ∀ f, qw w = l ^ f → ResidueFieldDegreeDivides (PadicHodge.localGaloisComap j k v.P) f) :
    FrobeniusSumKillsDcrisAt v r E a := by
  intro j hj f hf
  refine hSs N (↥(Gal k)) (PadicHodge.localGaloisComap j k v.P) (localGaloisRestriction j k v.P) (homOf r₁ hr₁) (homOf r hr) (PadicHodge.localPullbackRep j r₁) (PadicHodge.localPullbackRep j r)
    f E Tm a (hRD j hj f hf) (fun g => ⟨rfl, rfl⟩) (fun U hU => ?_) (fun g => htr g.1 g.2)
    (fun e he g => hcg e he g.1 g.2) hcc hnil (hcb.1.2 j hj) (hest j hj f hf)
  obtain ⟨U', hU', hc⟩ := hss U fun g hg => hU ⟨g, hg⟩
  exact ⟨U', hc, fun g => hU' g.1 g.2⟩
end RestrictedCongruenceRelation
end EichlerShimuraIwahori
end
end
section
open scoped NumberField Matrix Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori
namespace EichlerShimuraTwist
open UnitarySimilitudeShimura.E PadicHodge
variable {l : ℕ} [Fact l.Prime] {N : ℕ}

lemma isRep_restr {k : Fld} {P : Ideal Zb} {n : ℕ} {r : Rep n (Ol l)} (h : IsRep (Gal k) r) :
    IsRep (AutomorphyLiftingStatement.loc k P) r :=
  ⟨fun a ha b hb => h.1 a ha.2 b hb.2, h.2.mono fun _ hg => hg.2⟩

lemma isRep_one (k : Fld) : IsRep (Gal k) (1 : Rep 1 (Ol l)) := by
  refine ⟨fun a _ b _ => by simp, ?_⟩
  simp only [gen, Pi.one_apply, map_one, Units.val_one]
  exact continuousOn_const

lemma pull_tw_one (j : Qb →+* Ql l) (f : G → (Ol l)ˣ) (g : Γ l) :
    (localPullbackRep j (tw f (1 : Rep 1 (Ol l))) g).val = Matrix.scalar (Fin 1) ((f (res j g) : Ol l) : Ql l) := by
  rw [localPullbackRep, gen_tw]
  simp [gen, Matrix.smul_one_eq_diagonal]

lemma poly_scale {K : Type} [Field K] (b : Fin N → K) (c z : K) (hcz : c * z = 1) :
    (∏ i, (X - C (b i))).comp (C c * X) = C (c ^ N) * ∏ i, (X - C (z * b i)) := by
  have e : ∀ i, (X - C (b i)).comp (C c * X) = C c * (X - C (z * b i)) := fun i => by
    rw [sub_comp, X_comp, C_comp, mul_sub, ← C_mul, ← mul_assoc, hcz, one_mul]
  rw [Polynomial.prod_comp]
  simp only [e, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, C_pow]

theorem polynomialKillsDcrisAt_twist (hLw : Laws l) (hR : RDw) (ι : Ql l ≃+* ℂ) {k : Fld} [NumberField k]
    {w : HeightOneSpectrum (𝓞 k)} (v : UnitarySimilitudeShimura.Over k w) (hl : (l : Zb) ∈ v.P) (f : G → (Ol l)ˣ) (r : Rep N (Ol l))
    (hf : IsHom (Gal k) f) (hfc : ContinuousOn (fun g => (((f g : Ol l)) : Ql l)) (Gal k))
    (hu : ∀ g ∈ Ine v.P ⊓ Gal k, f g = 1) (β : Fin N → ℂ) (z : ℂ)
    (hz : ∀ φ, IsFrob k v.P φ → ι ((f φ⁻¹ : Ol l) : Ql l) * z = 1) {d : ℕ} (hc : UnitarySimilitudeShimura.CrisBox d k v.P r)
    (h : PolynomialKillsDcrisAt ι v r (∏ i, (X - C (z * β i)))) : PolynomialKillsDcrisAt ι v (tw f r) (∏ i, (X - C (β i))) := by
  intro j hj e he
  obtain ⟨hRD, g₀, hg₀, hdeg, hfr⟩ := (hR l k w v hl).2 j hj e he
  have cr : Crys (localGaloisComap j k v.P) (localPullbackRep j r) := hc.1.2 j hj
  have op : IsOpen (localGaloisComap j k v.P : Set (Γ l)) := cr.1.1
  obtain ⟨A, hA⟩ := hLw.ex N _ _ e hRD cr
  have rep1 : IsRepL (localGaloisComap j k v.P) (localPullbackRep j (tw f (1 : Rep 1 (Ol l)))) :=
    LarsenPink.isRepL hj (isRep_restr (isRep_tw f 1 (isRep_one k) hf hfc))
  have un : ∀ g ∈ localGaloisComap j k v.P, Deg g 0 0 → localPullbackRep j (tw f (1 : Rep 1 (Ol l))) g = 1 := fun g hg hd => by
    have h1 : res j g ∈ Ine v.P := ((PadicHodge.trans l).ine _ j g hj).2 hd
    apply Units.ext
    rw [pull_tw_one, hu _ ⟨h1, hg.2⟩]
    simp
  have fm1 := hLw.unr 1 _ _ e g₀ hRD rep1 un hg₀ hdeg
  rw [pull_tw_one] at fm1
  have fm := hLw.tw N _ (localPullbackRep j r) (localPullbackRep j (tw f r)) _ e A _
    (fun g _ => by rw [pull_tw_one]; simp [localPullbackRep, gen_tw]) hA fm1
  have hcz : ((f (res j g₀) : Ol l) : Ql l) * ι.symm z = 1 := by
    have := hz _ hfr
    rw [inv_inv] at this
    apply ι.injective
    simpa using this
  have k0 := (hLw.iff N _ _ e A _ op hRD hA).1 (h j hj e he)
  refine (hLw.iff N _ _ e _ _ op hRD fm).2 ?_
  generalize ((f (res j g₀) : Ol l) : Ql l) = c at hcz ⊢
  have e1 : map ι.symm.toRingHom (∏ i, (X - C (β i))) = ∏ i, (X - C (ι.symm (β i))) := by
    simp [Polynomial.map_prod]
  have e0 : map ι.symm.toRingHom (∏ i, (X - C (z * β i))) = ∏ i, (X - C (ι.symm z * ι.symm (β i))) := by
    simp [Polynomial.map_prod]
  rw [e0] at k0
  rw [e1, show c • A = aeval A (C c * X) by simp [Algebra.smul_def], ← aeval_comp, poly_scale _ c _ hcz,
    map_mul, k0, mul_zero]

theorem eichlerShimura_iso (hLw : Laws l) (ι : Ql l ≃+* ℂ) {k : Fld} [NumberField k] {w : HeightOneSpectrum (𝓞 k)}
    (v : UnitarySimilitudeShimura.Over k w) {r r' : Rep N (Ol l)} {H : ℂ[X]} (e : Iso (Gal k) (gen r') (gen r)) (h : PolynomialKillsDcrisAt ι v r' H) :
    PolynomialKillsDcrisAt ι v r H := by
  intro j hj f hf
  obtain ⟨Y, hY⟩ := e
  exact hLw.res N _ _ (localPullbackRep j r') (localPullbackRep j r) Y f _ le_rfl (fun g hg => hY _ hg.2) (h j hj f hf)
end EichlerShimuraTwist
end EichlerShimuraIwahori
end
end
section
open scoped NumberField Matrix Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori
namespace GoodRepEichlerShimura
open UnitarySimilitudeShimura UnitarySimilitudeShimura.E
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} [NeZero N] {C : AdConj k} {S : Finset (Pl k)} {I : Inf k B N}
  {l : ℕ} [Fact l.Prime]

def IsGoodRepWithEichlerShimura (T : Tower C I) (E₀ : Fld) (ι : Ql l ≃+* ℂ) (K : Subgroup (UnitarySimilitudeGroupType B C)) (P : Submodule ℂ (UnitarySimilitudeGroupType B C → ℂ))
    (r : Rep N (Ol l)) : Prop :=
  TwistedRepLocalProperties T E₀ ι K P r ∧ ∀ w (ψ : Spl B N w) (_ : Model T E₀ K ψ) (v : Over k w),
    SplitE E₀ w → GoodAt E₀ K ψ → (l : Zb) ∈ v.P → ∀ a y α, IsInc ψ a → y ∈ P → y ≠ 0 →
      EigV w N ((rt _).comp a) y α → PolynomialKillsDcrisAt ι v r (∏ i, (X - Polynomial.C ((qw w : ℂ) ^ (N - 1) / α i)))

theorem goodE (hSoft : StSoft) (hCr : CrystallineSemisimplificationTwist) (hD : ConstituentRepEichlerShimura) (hLw : Laws l) (hR : RDw) (T : Tower C I)
    (ι : Ql l ≃+* ℂ) (hy : Hyp k E₀ B N C S) (hfull : T.Full E₀) (hpk : ∃ X : Pack T E₀ l, SatisfiesEichlerShimura X)
    (P : Submodule ℂ (UnitarySimilitudeGroupType B C → ℂ)) (cu : ConstU P) (mu : HasMultiplicityOneRegular P) (gu : HasGenericSplitParameters N P) (ω : WeilDeligneTheory.IdeleGroup₄ k →* ℂˣ)
    (hω : ∀ w (ψ : Spl B N w) (K : Subgroup (UnitarySimilitudeGroupType B C)), SplitE E₀ w → IsOpen (K : Set (UnitarySimilitudeGroupType B C)) →
      IsCompact (K : Set (UnitarySimilitudeGroupType B C)) → GoodAt E₀ K ψ → P ⊓ subgroupFixedVectors K (rt _) ≠ ⊥ → ClassFieldsTheory.UnrAt ω w ∧
      ∀ c (b : (w.adicCompletion k)ˣ), IsOppositeCentral E₀ w ((qw w : ℚ)⁻¹) c → WeilDeligneTheory.F.od b = 1 →
        ∀ y ∈ P, rt _ c y = ((ω (WeilDeligneTheory.F.atI w b) : ℂˣ) : ℂ) • y)
    (χ : Gal k →* ℂˣ) (art : ClassFieldsTheory.IsArt k χ ω) (m : ℕ) (hm0 : 0 < m) (hm : ∀ g, χ g ^ m = 1) {L : Fld}
    (fdL : FiniteDimensional ℚ L) (hL : ∀ g : Gal k, (g : G) ∈ Gal L → χ g = 1)
    (ram : ∀ (v : Pl k) (P : Ideal Zb), P.IsMaximal → P.under (𝓞 k) = v.asIdeal → ClassFieldsTheory.UnrAt ω v →
      ∀ g : Gal k, (g : G) ∈ Ine P → χ g = 1)
    (K : Subgroup (UnitarySimilitudeGroupType B C)) (sK : T.sm K) (hK : P ⊓ subgroupFixedVectors K (rt _) ≠ ⊥) :
    ∃ r : Rep N (Ol l), IsGoodRepWithEichlerShimura T E₀ ι K P r := by
  obtain ⟨r₀, hr₀, ss₀, hD'⟩ := hD k E₀ B N C S I T l ι K P hy hfull hpk sK cu hK mu gu
  set f := chU ι k χ m hm0 hm
  have hrep : IsRep (Gal k) (tw f r₀) := isRep_tw f r₀ hr₀ (isHom_ladicUnitCharacter ι χ m hm0 hm) (continuousOn_ladicUnitCharacter ι χ m hm0 hm fdL hL)
  have loc : ∀ w (ψ : Spl B N w) (M : Model T E₀ K ψ) (v : Over k w), SplitE E₀ w → GoodAt E₀ K ψ →
      ((l : Zb) ∈ v.P → CrisBox (N - 1) k v.P (tw f r₀)) ∧
      ((l : Zb) ∉ v.P → ∀ a y α, IsInc ψ a → y ∈ P → y ≠ 0 → EigV w N ((rt _).comp a) y α →
        HasFrobeniusCharpoly ι k v.P (tw f r₀) (∏ i, (X - Polynomial.C ((qw w : ℂ) ^ (N - 1) / α i))))  ∧
      ((l : Zb) ∈ v.P → ∀ a y α, IsInc ψ a → y ∈ P → y ≠ 0 → EigV w N ((rt _).comp a) y α →
        PolynomialKillsDcrisAt ι v (tw f r₀) (∏ i, (X - Polynomial.C ((qw w : ℂ) ^ (N - 1) / α i)))) := by
    intro w ψ M v hs hg
    have oc := T.small_isOpen_isCompact K sK
    obtain ⟨hun, descentField1⟩ := hω w ψ K hs oc.1 oc.2 hg hK
    have hov : v.P.under (𝓞 k) = w.asIdeal := v.ov.symm
    have hram : ∀ g ∈ Ine v.P ⊓ Gal k, f g = 1 := fun g hg' => by
      apply Units.ext; apply Subtype.ext
      show chO ι k χ g = 1
      simp [chO, ram w v.P v.max hov hun ⟨g, hg'.2⟩ hg'.1]
    obtain ⟨-, c, hc, -, -⟩ := (hSoft k E₀ B N C S hy).2.2.2.1 w ((qw w : ℚ)⁻¹) hs (inv_ne_zero (residueCard_cast_ne_zero₅ v))
    obtain ⟨b, hb⟩ := WeilDeligneTheory.F.ex_pi w
    have hz : ∀ φ, IsFrob k v.P φ → ι ((f φ⁻¹ : Ol l) : Ql l) * (ω (WeilDeligneTheory.F.atI w b) : ℂ) = 1 := fun φ hφ => by
      have hφk : φ ∈ Gal k := hφ.1
      have e := art.2 w v.P v.max hov (fun g hg' => ram w v.P v.max hov hun g hg') ⟨φ, hφk⟩ hφ b
      rw [hb, zpow_one] at e
      show ι (chO ι k χ φ⁻¹) * _ = 1
      rw [chO, dif_pos (inv_mem hφk), RingEquiv.apply_symm_apply, e]
      rw [show (⟨φ⁻¹, inv_mem hφk⟩ : Gal k) = (⟨φ, hφk⟩ : Gal k)⁻¹ from rfl, map_inv, ← Units.val_mul,
        inv_mul_cancel, Units.val_one]
    refine ⟨fun hl => ?_, fun hl a y α ha hy0 hyne he => ?_, fun hl a y α ha hy0 hyne he => ?_⟩
    · have cr := (hD' w ψ M v hs hg).1 hl
      refine (hCr l k v.P N (N - 1) r₀ (tw f r₀) hr₀ hrep cr).2 (fun g => (f g : Ol l)) m hm0
        (fun g _ => ⟨Subtype.ext ?_, tw_val f r₀ g⟩) fun g hg' => by rw [hram g hg', Units.val_one]
      show chO ι k χ g ^ m = 1
      exact ladicCharacter_pow_eq_one ι hm g
    · have hcz := descentField1 c b hc hb y hy0
      have fr := ((hD' w ψ M v hs hg).2 a y α c _ ha hy0 hyne he hc hcz).1 hl
      exact frobeniusCharpoly_twist ι f r₀ (fun i => (qw w : ℂ) ^ (N - 1) / α i) (ω (WeilDeligneTheory.F.atI w b) : ℂ)
        (by simpa only [mul_div_assoc] using fr) hram hz
    · have hcz := descentField1 c b hc hb y hy0
      have es := ((hD' w ψ M v hs hg).2 a y α c _ ha hy0 hyne he hc hcz).2 hl
      exact EichlerShimuraTwist.polynomialKillsDcrisAt_twist hLw hR ι v hl f r₀ (isHom_ladicUnitCharacter ι χ m hm0 hm) (continuousOn_ladicUnitCharacter ι χ m hm0 hm fdL hL) hram
        (fun i => (qw w : ℂ) ^ (N - 1) / α i) _ hz ((hD' w ψ M v hs hg).1 hl)
        (by simpa only [mul_div_assoc] using es)
  exact ⟨tw f r₀, ⟨hrep, semisimple_twist₂ f r₀ ss₀, fun w ψ M v hs hg => ⟨(loc w ψ M v hs hg).1, (loc w ψ M v hs hg).2.1⟩⟩,
    fun w ψ M v hs hg => (loc w ψ M v hs hg).2.2⟩

end GoodRepEichlerShimura
end EichlerShimuraIwahori
end
end
section
open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LarsenPink PadicHodge
noncomputable section
namespace EichlerShimuraIwahori.MonomialRelationImage
open FramedDeformation.CrystallineBox.BoxOfQuotient₂
variable {p : ℕ} [Fact p.Prime] {N n s : ℕ} {j : Qb →+* Ql p}

def cmE (j : Qb →+* Ql p) (x : Fin s → Fin N → Ol p) (c : Γ p × (ℕ →₀ ℕ) →₀ (Fin s → ℤ_[p])) :
    G →₀ (Fin N → MvPolynomial ℕ (Ol p)) :=
  c.sum fun z y => Finsupp.single (res j z.1) fun t => MvPolynomial.monomial z.2 (∑ i, padicIntToIntegralClosure₂ (y i) * x i t)

theorem cmE_support (x : Fin s → Fin N → Ol p) (c : Γ p × (ℕ →₀ ℕ) →₀ (Fin s → ℤ_[p])) {D : Set G}
    (h : ∀ z ∈ c.support, z.1 ∈ res j ⁻¹' D) : ∀ g ∈ (cmE j x c).support, g ∈ D := by
  intro g hg
  obtain ⟨z, hz, hz'⟩ := Finset.mem_biUnion.1 (Finsupp.support_sum hg)
  have := Finsupp.support_single_subset hz'
  rw [Finset.mem_singleton] at this
  subst this
  exact h z hz

theorem co_smul_integral (u : Ol p) (v : Fin n → Ol p) : co n (u • v) = (u : Ql p) • co n v := by
  funext a; rfl

theorem ev_vec (bb : ℕ → Ol p) (x : Fin s → Fin N → Ol p) (z : ℕ →₀ ℕ) (y : Fin s → ℤ_[p]) :
    (fun t => MvPolynomial.eval bb (MvPolynomial.monomial z (∑ i, padicIntToIntegralClosure₂ (y i) * x i t))) =
      (z.prod fun e k => bb e ^ k) • ∑ i, padicIntToIntegralClosure₂ (y i) • x i := by
  funext t
  simp [MvPolynomial.eval_monomial, Finset.sum_apply, mul_comm]
  rw [Finset.mul_sum]

theorem term (τ : Rep n (Ol p)) (V : Matrix (Fin n) (Fin N) (Ol p)) (bb : ℕ → Ol p)
    (x : Fin s → Fin N → Ol p) (z : Γ p × (ℕ →₀ ℕ)) (y : Fin s → ℤ_[p]) :
    co n ((τ (res j z.1)).val *ᵥ (V *ᵥ fun t => MvPolynomial.eval bb (MvPolynomial.monomial z.2
      (∑ i, padicIntToIntegralClosure₂ (y i) * x i t)))) =
      (z.2.prod fun e k => (bb e : Ql p) ^ k) • (localPullbackRep j τ z.1).val *ᵥ ∑ i, y i • co n (V *ᵥ x i) := by
  rw [ev_vec, Matrix.mulVec_smul, Matrix.mulVec_smul, co_smul_integral, co_mulVec, Matrix.mulVec_sum, map_sum]
  have e1 : ((z.2.prod fun e k => bb e ^ k : Ol p) : Ql p) = z.2.prod fun e k => (bb e : Ql p) ^ k := by
    simp [Finsupp.prod]
  rw [e1]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mulVec_smul, co_smul]

theorem cmE_sum (x : Fin s → Fin N → Ol p) (c : Γ p × (ℕ →₀ ℕ) →₀ (Fin s → ℤ_[p])) (τ : Rep n (Ol p))
    (V : Matrix (Fin n) (Fin N) (Ol p)) (bb : ℕ → Ol p) :
    co n ((cmE j x c).sum fun g v => (τ g).val *ᵥ (V *ᵥ fun i => MvPolynomial.eval bb (v i))) =
      c.sum fun z y => (z.2.prod fun e k => (bb e : Ql p) ^ k) • (localPullbackRep j τ z.1).val *ᵥ
        ∑ i, y i • co n (V *ᵥ x i) := by
  rw [cmE, Finsupp.sum_sum_index (fun _ => by simp; exact Matrix.mulVec_zero _) (fun _ _ _ => by
    simp only [Pi.add_apply, map_add]
    rw [← Matrix.mulVec_add, ← Matrix.mulVec_add]; rfl), Finsupp.sum, map_sum, Finsupp.sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finsupp.sum_single_index (by simp; exact Matrix.mulVec_zero _)]
  exact term τ V bb x z (c z)

end EichlerShimuraIwahori.MonomialRelationImage
end
end
section
open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LarsenPink PadicHodge
noncomputable section
namespace EichlerShimuraIwahori.ModuleTorsionLimit
open FramedDeformation.CrystallineBox.BoxOfQuotient₂ EichlerShimuraIwahori.MonomialRelationImage

theorem moduleTorsionLimitRelation_of_torsionLimitEigenvalues (h : ∀ (p : ℕ) [Fact p.Prime], TorsionLimitEigenvalues p) (hr : RDw) : EichlerShimuraModuleTorsionLimit := by
  intro p _ N E lo hi k _ w v r d a hle hp hrep hd hlim j hj f hf
  have hd' : (d : Ql p) ≠ 0 := fun e => hd (Subtype.ext e)
  have hRD := ((hr p k w v hp).2 j hj f hf).1
  refine h p N lo hi f E _ (localPullbackRep j r) (fun e => (a e : Ql p)) hle
    (((PadicHodge.trans p).rep N v.P j k r hj inferInstance).1 hrep) (int_pull _ r) hRD
    (fun e => AutomorphyLiftingStatement.mem_padicClosureIntegers_iff_norm_le_one₂.1 (a e).2) fun m s x hx => ?_
  obtain ⟨e, he⟩ := pow_le_norm hd'
  obtain ⟨J, _, n, σ, U, b, D, hD, hc, hb, hrel⟩ := hlim (m + e)
  let x' : Fin s → Fin N → Ol p := fun i a => ⟨x i a, AutomorphyLiftingStatement.mem_padicClosureIntegers_iff_norm_le_one₂.2 (hx i a)⟩
  refine ⟨J, inferInstance, n, fun i => localPullbackRep j (σ i), fun i l => co _ (U i *ᵥ x' l), fun i e => (b i e : Ql p),
    res j ⁻¹' D, fun g hg => hD hg, dense_pre hj hD hc, fun i => ⟨FramedDeformation.CrystallineBox.WeightBoxEquivalence₂.wt_of_box hj (hb i).1,
      int_pull _ _, fun l a => norm_co _ _, fun e => AutomorphyLiftingStatement.mem_padicClosureIntegers_iff_norm_le_one₂.1 (b i e).2, (hb i).2 j hj f hf⟩,
    fun c hc' hz t => ?_⟩
  obtain ⟨w', hw⟩ := hrel (cmE j x' c) (cmE_support x' c hc')
    (fun i => co_inj (by rw [cmE_sum]; exact (hz i).trans (map_zero _).symm)) t
  have e1 := congrFun (cmE_sum (j := j) x' c r 1 a) t
  simp only [Matrix.one_mulVec] at e1
  have e3 : (c.sum fun z y => (z.2.prod fun e k => (a e : Ql p) ^ k) • (localPullbackRep j r z.1).val *ᵥ ∑ l, y l • x l) t =
      (((cmE j x' c).sum fun g v => (r g).val *ᵥ fun i => MvPolynomial.eval a (v i)) t : Ol p) := e1.symm
  rw [e3]
  refine norm_cancel hd' he ?_
  have e4 := congrArg (Subtype.val) hw
  have e5 : (d : Ql p) * (((cmE j x' c).sum fun g v => (r g).val *ᵥ fun i => MvPolynomial.eval a (v i)) t : Ol p) =
      (p : Ql p) ^ (m + e) * (w' : Ql p) := by simpa using e4
  rw [e5, norm_mul, ← norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg _) (AutomorphyLiftingStatement.mem_padicClosureIntegers_iff_norm_le_one₂.1 w'.2)

end EichlerShimuraIwahori.ModuleTorsionLimit
end
end
section
open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LarsenPink PadicHodge
noncomputable section
namespace EichlerShimuraIwahori.AlgebraicExpansion
def EichlerShimuraAlgebraicLemma : Prop := ∀ (p : ℕ) [Fact p.Prime] (N E : ℕ) (lo hi : ℤ) (k : Fld) [NumberField k]
  (w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers k)) (v : UnitarySimilitudeShimura.Over k w) (r : Rep N (Ol p)) (d : Ql p) (a : ℕ → Ol p),
  lo ≤ hi → (p : Zb) ∈ v.P → IsRep (loc k v.P) r → d ≠ 0 →
  (∀ m : ℕ, ∃ (J : Type) (_ : Fintype J) (n : J → ℕ) (σ : ∀ j, Rep (n j) (Ol p)) (b : J → ℕ → Ol p) (D : Set G),
    D ⊆ loc k v.P ∧ (loc k v.P : Set G) ⊆ closure D ∧
    (∀ j, AutomorphyLifting.X.IsCrystallineWeightsIn (n j) lo hi k v.P (σ j) ∧ FrobeniusSumKillsDcrisAt v (σ j) E fun e => b j e) ∧
    ∀ c : G × (ℕ →₀ ℕ) →₀ ℤ_[p], (∀ z ∈ c.support, z.1 ∈ D) →
      (∀ j, (c.sum fun z t => t • (z.2.prod fun e k => (b j e : Ql p) ^ k) • (gen (σ j) z.1).val) = 0) →
      FramedDeformation.CrystallineBox.Small m (d • c.sum fun z t => t • (z.2.prod fun e k => (a e : Ql p) ^ k) • (gen r z.1).val)) →
  FrobeniusSumKillsDcrisAt v r E fun e => a e
open FramedDeformation.CrystallineBox.BoxOfQuotient₂ FramedDeformation.CrystallineBox.ModuleAlgebraBox
variable {p : ℕ} [Fact p.Prime] {N n s : ℕ} {j : Qb →+* Ql p}

def monomialRelationCoordinate (j : Qb →+* Ql p) (c : Γ p × (ℕ →₀ ℕ) →₀ (Fin s → ℤ_[p])) (l : Fin s) : G × (ℕ →₀ ℕ) →₀ ℤ_[p] :=
  Finsupp.mapDomain (fun z => (res j z.1, z.2)) (c.mapRange (fun y => y l) rfl)

theorem monomialRelationCoordinate_support (c : Γ p × (ℕ →₀ ℕ) →₀ (Fin s → ℤ_[p])) (l : Fin s) {D : Set G}
    (h : ∀ z ∈ c.support, z.1 ∈ res j ⁻¹' D) : ∀ z ∈ (monomialRelationCoordinate j c l).support, z.1 ∈ D := by
  intro g hg
  obtain ⟨g', h1, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hg)
  exact h g' (Finsupp.support_mapRange h1)

theorem monomialRelationCoordinate_sum (c : Γ p × (ℕ →₀ ℕ) →₀ (Fin s → ℤ_[p])) (l : Fin s) (τ : Rep n (Ol p)) (bb : ℕ → Ol p) :
    ((monomialRelationCoordinate j c l).sum fun z t => t • (z.2.prod fun e k => (bb e : Ql p) ^ k) • (gen τ z.1).val) =
      c.sum fun z y => y l • (z.2.prod fun e k => (bb e : Ql p) ^ k) • (localPullbackRep j τ z.1).val := by
  rw [monomialRelationCoordinate, Finsupp.sum_mapDomain_index (by simp) (by simp [add_smul]),
    Finsupp.sum_mapRange_index (by simp)]
  rfl

theorem expandE {Δ : Type} (c : Δ →₀ (Fin s → ℤ_[p])) (wt : Δ → Ql p) (ρ : Δ → Matrix (Fin n) (Fin N) (Ql p))
    (x : Fin s → Fin N → Ql p) :
    (c.sum fun z y => wt z • ρ z *ᵥ ∑ l, y l • x l) = ∑ l, (c.sum fun z y => y l • wt z • ρ z) *ᵥ x l := by
  simp only [Finsupp.sum, sum_mv]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Matrix.mulVec_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.mulVec_smul, Matrix.smul_mulVec, Matrix.smul_mulVec, smul_comm]

end EichlerShimuraIwahori.AlgebraicExpansion
end
end
section
open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LarsenPink PadicHodge
noncomputable section
namespace EichlerShimuraIwahori.AlgebraTorsionLimit
open FramedDeformation.CrystallineBox.BoxOfQuotient₂ FramedDeformation.CrystallineBox.ModuleAlgebraBox EichlerShimuraIwahori.AlgebraicExpansion

theorem eichlerShimuraAlgebraicLemma_of_torsionLimit (h : ∀ (p : ℕ) [Fact p.Prime], TorsionLimitEigenvalues p) (hr : RDw) : EichlerShimuraAlgebraicLemma := by
  intro p _ N E lo hi k _ w v r d a hle hp hrep hd hlim j hj f hf
  have hRD := ((hr p k w v hp).2 j hj f hf).1
  refine h p N lo hi f E _ (localPullbackRep j r) (fun e => (a e : Ql p)) hle
    (((PadicHodge.trans p).rep N v.P j k r hj inferInstance).1 hrep) (int_pull _ r) hRD
    (fun e => AutomorphyLiftingStatement.mem_padicClosureIntegers_iff_norm_le_one₂.1 (a e).2) fun m s x hx => ?_
  obtain ⟨e, he⟩ := pow_le_norm hd
  obtain ⟨J, _, n, σ, b, D, hD, hc, hb, hrel⟩ := hlim (m + e)
  refine ⟨Σ i : J, Fin s × Fin (n i), inferInstance, fun q => n q.1, fun q => localPullbackRep j (σ q.1),
    fun q l => if l = q.2.1 then Pi.single q.2.2 1 else 0, fun q e => (b q.1 e : Ql p), res j ⁻¹' D,
    fun g hg => hD hg, dense_pre hj hD hc,
    fun q => ⟨FramedDeformation.CrystallineBox.WeightBoxEquivalence₂.wt_of_box hj (hb q.1).1, int_pull _ _, fun l t => ?_,
      fun e => AutomorphyLiftingStatement.mem_padicClosureIntegers_iff_norm_le_one₂.1 (b q.1 e).2, (hb q.1).2 j hj f hf⟩, fun c hc' hz t => ?_⟩
  · dsimp only
    split_ifs
    · by_cases e' : t = q.2.2
      · subst e'; simp
      · simp [Pi.single_eq_of_ne e']
    · simp
  have W : ∀ l a' b', ‖(c.sum fun z y => y l • (z.2.prod fun e k => (a e : Ql p) ^ k) • (localPullbackRep j r z.1).val) a' b'‖
      ≤ ‖(p : Ql p)‖ ^ m := by
    intro l a' b'
    refine norm_cancel hd he ?_
    have hz' : ∀ i, (c.sum fun z y => y l • (z.2.prod fun e k => (b i e : Ql p) ^ k) • (localPullbackRep j (σ i) z.1).val) = 0 := by
      intro i
      ext a'' b''
      have := congrFun (hz ⟨i, l, b''⟩) a''
      simp only [u_sum, Matrix.mulVec_smul, Matrix.mulVec_single_one] at this
      simp only [Finsupp.sum, Matrix.sum_apply, Matrix.smul_apply, Matrix.zero_apply]
      simpa [Finsupp.sum, Finset.sum_apply, Algebra.smul_def, mul_left_comm] using this
    have := hrel (monomialRelationCoordinate j c l) (monomialRelationCoordinate_support c l hc') (fun i => by rw [monomialRelationCoordinate_sum]; exact hz' i) a' b'
    rw [monomialRelationCoordinate_sum] at this
    simpa [FramedDeformation.CrystallineBox.Small] using this
  have hC : (0 : ℝ) ≤ ‖(p : Ql p)‖ ^ m := by positivity
  rw [expandE c (fun z => (z.2.prod fun e k => (a e : Ql p) ^ k)) (fun z => (localPullbackRep j r z.1).val) x, Finset.sum_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC fun l _ => ?_
  rw [Matrix.mulVec, dotProduct]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC fun b _ => ?_
  rw [norm_mul]
  simpa using mul_le_mul (W l t b) (hx l b) (norm_nonneg _) hC

end EichlerShimuraIwahori.AlgebraTorsionLimit
end
end
section
open scoped NumberField Matrix Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
open AutomorphyLifting.X (IsCrystallineWeightsIn)
open Crystallinity (IsPlaceOfEmbedding Free)
set_option linter.unusedVariables false
noncomputable section
namespace EichlerShimuraIwahori.HeckePolynomialCongruence
open UnitarySimilitudeShimura (hpoly qw)

theorem hpoly_map {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (N q : ℕ) (t : ℕ → R) :
    (hpoly N q t).map φ = hpoly N q (fun i => φ (t i)) := by
  simp [hpoly, Polynomial.map_sum]

theorem hpoly_congr {R : Type} [CommRing R] (N q : ℕ) {t t' : ℕ → R} (h : ∀ i ≤ N, t i = t' i) :
    hpoly N q t = hpoly N q t' := by
  unfold hpoly
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [h j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))]

theorem hpoly_smul {R : Type} [CommRing R] (N q : ℕ) (c : R) (t : ℕ → R) :
    hpoly N q (fun i => c * t i) = C c * hpoly N q t := by
  simp only [hpoly, Finset.mul_sum, C_mul_monomial]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring_nf

theorem hpoly_deg {R : Type} [CommRing R] (N q : ℕ) (t : ℕ → R) : (hpoly N q t).natDegree ≤ N := by
  unfold hpoly
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_monomial_le _).trans (Nat.sub_le _ _)

variable {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) {k : Fld} [NumberField k] [IsCMField k]

theorem sum_eq (w : Pl k) {n b : ℕ} {s : Multiset ℂ} (hs : s.card = n + 1) {t : ℕ → Ol p}
    (ht : ∀ i ≤ n + 1, ι (t i) = (p : ℂ) ^ b * ev w (n + 1) i s) :
    (∑ e ∈ Finset.range (n + 2), monomial e (((hpoly (n + 1) (qw w) t).coeff e : Ol p) : Ql p)) =
      C (ι.symm ((p : ℂ) ^ b)) * (NormalizedHeckePolynomial (n + 1) w s).map ι.symm.toRingHom := by
  have h1 : (hpoly (n + 1) (qw w) t).map (Ol p).subtype =
      ∑ e ∈ Finset.range (n + 2), monomial e (((hpoly (n + 1) (qw w) t).coeff e : Ol p) : Ql p) := by
    rw [as_sum_range' ((hpoly (n + 1) (qw w) t).map (Ol p).subtype) (n + 2)
      (lt_of_le_of_lt ((natDegree_map_le).trans (hpoly_deg _ _ _)) (Nat.lt_succ_self _))]
    simp [coeff_map]
  rw [← h1, hpoly_map, UnitaryTraceFormula.HeckePolynomialLimits.HP_eq (N := n + 1) w hs (t := fun i => ev w (n + 1) i s) (fun i _ => rfl), hpoly_map,
    ← hpoly_smul]
  refine hpoly_congr _ _ fun i hi => ι.injective ?_
  simp [ht i hi]

theorem polynomialKillsDcrisAt_iff_frobeniusSumKillsDcrisAt (L : Laws p) {w : Pl k} (v : UnitarySimilitudeShimura.Over k w) {n b : ℕ} (σ : Rep (n + 1) (Ol p)) {s : Multiset ℂ}
    (hs : s.card = n + 1) {t : ℕ → Ol p} (ht : ∀ i ≤ n + 1, ι (t i) = (p : ℂ) ^ b * ev w (n + 1) i s) :
    PolynomialKillsDcrisAt ι v σ (NormalizedHeckePolynomial (n + 1) w s) ↔ FrobeniusSumKillsDcrisAt v σ (n + 2) fun e => (((hpoly (n + 1) (qw w) t).coeff e : Ol p) : Ql p) := by
  unfold PolynomialKillsDcrisAt FrobeniusSumKillsDcrisAt
  refine forall₂_congr fun j hj => forall₂_congr fun f hf => ?_
  rw [L.poly, sum_eq ι w hs ht]
  refine ⟨fun h => L.mul _ _ _ _ _ _ h, fun h => ?_⟩
  have e := L.mul _ _ _ _ _ (C (ι.symm (((p : ℂ) ^ b)⁻¹))) h
  have hp : ((p : ℂ) ^ b) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  rwa [← mul_assoc, ← C_mul, ← map_mul, inv_mul_cancel₀ hp, map_one, C_1, one_mul] at e
end EichlerShimuraIwahori.HeckePolynomialCongruence
end
end
section

open scoped NumberField Matrix Classical
open NumberField Polynomial
open PadicHodge
noncomputable section
namespace EichlerShimuraIwahori.AnnihilatingPolynomialGcd
variable {p : ℕ} [Fact p.Prime]

theorem polynomialKillsDcris_of_block {n f : ℕ} {H : Subgroup (Γ p)} {ρ : LRep p n} {ρ' : LRep p (n + 1)} {Q : (Qp p)[X]}
    (U : Γ p → Matrix (Fin 1) (Fin 1) (Qp p)) (hb : ∀ g ∈ H, (ρ' g).val = UnitaryTraceFormula.HeckePolynomialLimits.blk (ρ g).val (U g))
    (h : PolynomialKillsDcris H ρ' f Q) : PolynomialKillsDcris H ρ f Q := by
  intro x hx
  let x' : Fin (n + 1) → BQ p := Fin.snoc (α := fun _ => BQ p) x 0
  have hx' : x' ∈ PeriodModulesAndTowers.PeriodInvariants₃ σB H ρ' := by
    intro g hg
    rw [hb g hg, UnitaryTraceFormula.HeckePolynomialLimits.blk_map]
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [UnitaryTraceFormula.HeckePolynomialLimits.blk_vec_l]
      simp [x']
    · rw [UnitaryTraceFormula.HeckePolynomialLimits.blk_vec_c]
      have := congrFun (hx g hg) j
      simpa [x'] using this
  funext i
  have := congrFun (h x' hx') i.castSucc
  simpa [x', phi, Finset.sum_apply] using this

theorem kil_of_kil_mul_X_sub_C_of_ne (hL : Laws p) {n f : ℕ} {H : Subgroup (Γ p)} {ρ : LRep p n} {Q : (Qp p)[X]} {x y : Qp p}
    (h1 : PolynomialKillsDcris H ρ f (Q * (X - C x))) (h2 : PolynomialKillsDcris H ρ f (Q * (X - C y))) (ne : x ≠ y) : PolynomialKillsDcris H ρ f Q := by
  have h3 := hL.add n H ρ f _ _ h2 (hL.mul n H ρ f _ (C (-1)) h1)
  have h4 := hL.mul n H ρ f _ (C (x - y)⁻¹) h3
  have hn : x - y ≠ 0 := sub_ne_zero.2 ne
  have e : C (x - y)⁻¹ * (Q * (X - C y) + C (-1) * (Q * (X - C x))) = Q := by
    rw [show Q * (X - C y) + C (-1) * (Q * (X - C x)) = C (x - y) * Q by rw [C_neg, C_1, C_sub]; ring]
    rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hn, C_1, one_mul]
  rwa [e] at h4

theorem aeval_smul {n : ℕ} (A : Matrix (Fin n) (Fin n) (Qp p)) (c : Qp p) (t : Multiset (Qp p)) :
    aeval (c • A) (t.map fun β => X - C (c * β)).prod = c ^ Multiset.card t • aeval A (t.map fun β => X - C β).prod := by
  induction t using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    have e : aeval (c • A) (X - C (c * a)) = c • aeval A (X - C a) := by
      simp only [map_sub, aeval_X, aeval_C, map_mul, smul_sub]
      rw [Algebra.smul_def c (algebraMap (Qp p) _ a)]
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    rw [map_mul (aeval (c • A)), e, ih, map_mul (aeval A), pow_succ', smul_mul_smul_comm]

theorem kil_of_kil_scalar_twist (hL : Laws p) {n f : ℕ} {H : Subgroup (Γ p)} (oH : IsOpen (H : Set (Γ p))) (rd : ResidueFieldDegreeDivides H f)
    {ρ ρ' : LRep p n} {χ : LRep p 1} {c : Qp p} (cr : Crys H ρ) (ht : ∀ g ∈ H, (ρ' g).val = (χ g).val 0 0 • (ρ g).val)
    (hc : HasFrobeniusMatrix H χ f (Matrix.scalar _ c)) (t : Multiset (Qp p))
    (h : PolynomialKillsDcris H ρ' f (t.map fun β => X - C (c * β)).prod) : PolynomialKillsDcris H ρ f (t.map fun β => X - C β).prod := by
  obtain ⟨A, hA⟩ := hL.ex n H ρ f rd cr
  have hA' := hL.tw n H ρ ρ' χ f A c ht hA hc
  rw [hL.iff _ _ _ _ _ _ oH rd hA]
  rw [hL.iff _ _ _ _ _ _ oH rd hA', aeval_smul] at h
  have u := hL.unit 1 H χ f _ hc
  have c0 : c ≠ 0 := by
    rintro rfl
    simp at u
  exact (smul_eq_zero.1 h).resolve_left (pow_ne_zero _ c0)
end EichlerShimuraIwahori.AnnihilatingPolynomialGcd
end
end
