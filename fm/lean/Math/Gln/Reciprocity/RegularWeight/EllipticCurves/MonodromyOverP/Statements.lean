import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Nonpolarised.SymmetricPowerTensor
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamCase.InductionLemmas
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableLattices.ChangeOfWeightLifting
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableDeformations.SteinbergForms
import Gln.Reciprocity.RegularWeight.LinearAlgebra.Matrices.UltrametricPerturbation
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineBox.Statements
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.SteinbergBlocks.EquivariantSL2Maps
import Gln.Reciprocity.RegularWeight.EllipticCurves.MonodromyOverP.SL2Triples
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableLattices.FrobeniusFlagSummand
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.Main
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.MainTheorems
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DeRhamLaws
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.WeightChangeAtP.LefschetzShift
import Gln.Reciprocity.RegularWeight.EllipticCurves.CMBase.Reduction
import Gln.Reciprocity.RegularWeight.EllipticCurves.MonodromyOverP.AffineSolutionCounts
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CrystallinePotentialAutomorphy.AdjointUnipotent
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CrystallinePotentialAutomorphy.LocalConditionsCongruence
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.TateTheorem
import Gln.Functoriality.SmallRank.PadicHodgeTheory.TameInertiaWeights.EmbeddingsKrasner
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableFamilies.PeriodMatrixLaws
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.WeilDeligne.Twist
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.Integrality
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TensorInduction.TransportAtP
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.DworkArgument
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace SemistableCompatibility.I
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.N DeRhamReciprocity.F
variable {p n : ℕ} [Fact p.Prime]

def NZp (K : Fld) (P : Ideal Zb) (Y : Rep 2 (Ol p)) : Prop := ∀ j : Qb →+* Ql p, PadicHodge.Ind j P →
  ∃ H : Subgroup (PadicHodge.Γ p), H ≤ PadicHodge.localGaloisComap j K P ∧ IsOpen (H : Set (PadicHodge.Γ p)) ∧ TyL (jordanBlock₂ 2) H (PadicHodge.localPullbackRep j Y)
def HasWp {m : ℕ} (K : Fld) (P : Ideal Zb) (r : Rep m (Ol p)) (x : Multiset ℤ) : Prop :=
  ∀ j : Qb →+* Ql p, PadicHodge.Ind j P → ∃ (H : Subgroup (PadicHodge.Γ p)) (J : Matrix (Fin m) (Fin m) ℤ) (β : Multiset ℕ),
    H ≤ PadicHodge.localGaloisComap j K P ∧ IsOpen (H : Set (PadicHodge.Γ p)) ∧ TyL J H (PadicHodge.localPullbackRep j r) ∧ 0 ∉ β ∧
    (∀ i, rkJ J i = (β.map (· - i)).sum) ∧ blockWeights₃ β = x
def HasMonodromyCharacter {m : ℕ} (K : Fld) (P : Ideal Zb) (r : Rep m (Ol p)) (x : Multiset ℤ) : Prop :=
  if (p : Zb) ∈ P then HasWp K P r x else HasJordanCharacter K P r x
structure IsStableFinitePlaceSet (M : Fld) (U : Set (Ideal Zb)) : Prop where
  max : ∀ P ∈ U, P.IsMaximal
  fin : ∃ B : Finset ℕ, ∀ P ∈ U, ¬ Off B P
  inv : ∀ P ∈ U, ∀ g ∈ Gal M, g • P ∈ U
structure RankTwoBlockWithMonodromy (ι : Ql p ≃+* ℂ) (M : Fld) [NumberField M] (U : Set (Ideal Zb)) (a b : ℤ) (Y : Rep 2 (Ol p))
    (π : Cusp M (Fin 2)) : Prop where
  aut : IsAttachedToUnitaryCuspForm False M ι 1 (fun _ => {a, b}) Y π
  big : HasBigAdjointImage M Y
  nz : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → (InertiaImageInfinite M P Y ↔ P ∈ U)
  nzp : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → (NZp M P Y ↔ P ∈ U)
  sph : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → P ∉ U → Sph π P
  pure : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → IsPureOfWeightAt ι M P Y 1
  dr : DrW M (fun _ => {a, b}) Y
  pure_over_p : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → ∀ j : Qb →+* Ql p, PadicHodge.Ind j P →
    ∃ H : Subgroup (PadicHodge.Γ p), H ≤ PadicHodge.localGaloisComap j M P ∧ IsOpen (H : Set (PadicHodge.Γ p)) ∧ IsWeilDelignePure ι 1 H (PadicHodge.localPullbackRep j Y) ∧
      (P ∉ U → PadicHodge.Crys H (PadicHodge.localPullbackRep j Y) ∧ IsWeilDelignePureZeroMonodromy ι 1 H (PadicHodge.localPullbackRep j Y))
namespace T
def EllipticCurveMultiplicativeOnPlaces : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (M : Fld) [NumberField M] (U : Set (Ideal Zb)), Fd M →
  IsStableFinitePlaceSet M U → U.Nonempty → ∃ (E : Rep 2 (Ol p)) (π : Cusp M (Fin 2)), RankTwoBlockWithMonodromy ι M U 0 1 E π
def BlkSOf : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (M : Fld) [NumberField M],  Fd M →
  (∀ (B₀ : Finset ℕ) (U : Set (Ideal Zb)) (a b : ℤ) (Y : Rep 2 (Ol p)) (π : Cusp M (Fin 2)), (∀ P ∈ U, (p : Zb) ∉ P) →
    Blk ι M B₀ U 1 (fun _ => a) (fun _ => b) Y π → IsRankTwoBlock ι M U a b Y π → RankTwoBlockWithMonodromy ι M U a b Y π) ∧
  ∀ (P₀ : Ideal Zb) (m : ℕ) (ε : ℤˣ) (Y : Rep 2 (Ol p)) (π : Cusp M (Fin 2)), P₀.IsMaximal → (p : Zb) ∈ P₀ →
    IsSteinbergBlock ι M P₀ m ε Y π →
    ∃ π' : Cusp M (Fin 2), RankTwoBlockWithMonodromy ι M {P | P.IsMaximal ∧ Same (kp M) P₀ P} (-(m : ℤ)) ((m : ℤ) + 1) Y π'
end T
end SemistableCompatibility.I
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace SemistableCompatibility.I
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.N DeRhamReciprocity.F
variable {p n : ℕ} [Fact p.Prime]
def HasAtMostOnePlaceOverP (p : ℕ) (M : Fld) (U : Set (Ideal Zb)) : Prop := ∀ P ∈ U, ∀ P' ∈ U, (p : Zb) ∈ P → (p : Zb) ∈ P' →
  ∃ g ∈ Gal M, P' = g • P
def HasLargeJInvariantAt (p : ℕ) [Fact p.Prime] (C : ℝ) (W : WeierstrassCurve Qb) (P : Ideal Zb) : Prop :=
  ∀ j : Qb →+* Ql p, PadicHodge.Ind j P → C < ‖j (W.c₄ ^ 3 / W.Δ)‖
def TUb (p : ℕ) [Fact p.Prime] (C : ℝ) : Prop := ∀ (M : Fld) (W : WeierstrassCurve Qb) e (ρ : Rep 2 ℤ_[p])
  (j : Qb →+* Ql p), EllipticTateModule.IsEllipticCurveOver M W → EllipticTateModule.Tate M W e ρ → C < ‖j (W.c₄ ^ 3 / W.Δ)‖ →
  ∃ (H : Subgroup (PadicHodge.Γ p)) (q ζ : ℕ → PadicHodge.Qp p) (X : GL (Fin 2) ℤ_[p]) (c : PadicHodge.Γ p → ℤ_[p]),
    IsOpen (H : Set (PadicHodge.Γ p)) ∧ (∀ γ ∈ H, PadicHodge.res j γ ∈ Gal M) ∧ q 0 ≠ 0 ∧ ‖q 0‖ < 1 ∧ (∀ γ ∈ H, γ (q 0) = q 0) ∧
    (∀ n, q (n + 1) ^ p = q n) ∧ (∀ n, IsPrimitiveRoot (ζ n) (p ^ n) ∧ ζ (n + 1) ^ p = ζ n) ∧
    ∀ γ ∈ H, (X * ρ (PadicHodge.res j γ) * X⁻¹).val = !![(EllipticTateModule.ez p (PadicHodge.res j γ) : ℤ_[p]), c γ; 0, 1] ∧
      ∀ n, γ (q n) = ζ n ^ (c γ).appr n * q n
def tateUniformizationConstant (p : ℕ) [Fact p.Prime] : ℝ := Classical.epsilon (TUb p)
theorem tateUniformizationConstant_spec (h : DeRhamReciprocity.N.TateModuleIsKummerExtension) (p : ℕ) [Fact p.Prime] : TUb p (tateUniformizationConstant p) := Classical.epsilon_spec (h p)
structure IsMultiplicativeOrdinaryCurve (p : ℕ) [Fact p.Prime] (M : Fld) (U : Set (Ideal Zb)) (W : WeierstrassCurve Qb) : Prop where
  ovr : EllipticTateModule.IsEllipticCurveOver M W
  mul : ∀ P : Ideal Zb, P.IsMaximal → (¬ TotallyRealModularity.IsJIntegralAt W P ↔ P ∈ U)
  ord : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → P ∉ U → ∃ a : ℤ, EllipticTateModule.GoodAt M W P a ∧ ¬ (p : ℤ) ∣ a
  big : ∀ P ∈ U, (p : Zb) ∈ P → HasLargeJInvariantAt p (tateUniformizationConstant p) W P
namespace T
def EllipticCurveOneMultiplicativePlace : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (M : Fld) [NumberField M] (U : Set (Ideal Zb)), Fd M →
  IsStableFinitePlaceSet M U → HasAtMostOnePlaceOverP p M U → (∃ P ∈ U, (p : Zb) ∉ P) → ∃ (E : Rep 2 (Ol p)) (π : Cusp M (Fin 2)), RankTwoBlockWithMonodromy ι M U 0 1 E π
def ExistsMultiplicativeOrdinaryCurve : Prop := ∀ (p : ℕ) [Fact p.Prime] (M : Fld) [NumberField M] (U : Set (Ideal Zb)), Fd M → IsStableFinitePlaceSet M U →
  HasAtMostOnePlaceOverP p M U → (∃ P ∈ U, (p : Zb) ∉ P) → ∃ W : WeierstrassCurve Qb, IsMultiplicativeOrdinaryCurve p M U W
def CurveModularitySphericalOverP : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (M : Fld) [NumberField M] (U : Set (Ideal Zb))
  (W : WeierstrassCurve Qb) e (ρ : Rep 2 ℤ_[p]), Fd M → IsStableFinitePlaceSet M U → (∃ P ∈ U, (p : Zb) ∉ P) → IsMultiplicativeOrdinaryCurve p M U W →
  EllipticTateModule.Tate M W e ρ → ∃ π : Cusp M (Fin 2), IsAttachedToUnitaryCuspForm False M ι 1 (fun _ => ({0, 1} : Multiset ℤ)) (EllipticTateModule.du ρ) π ∧
    ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → P ∉ U → Sph π P
def CurveBigImage : Prop := ∀ (p : ℕ) [Fact p.Prime] (M : Fld) [NumberField M] (U : Set (Ideal Zb))
  (W : WeierstrassCurve Qb) e (ρ : Rep 2 ℤ_[p]), Fd M → IsStableFinitePlaceSet M U → (∃ P ∈ U, (p : Zb) ∉ P) → IsMultiplicativeOrdinaryCurve p M U W →
  EllipticTateModule.Tate M W e ρ → HasBigAdjointImage M (EllipticTateModule.du ρ)
def CurveMonodromyAwayFromP : Prop := ∀ (p : ℕ) [Fact p.Prime] (M : Fld) [NumberField M] (U : Set (Ideal Zb))
  (W : WeierstrassCurve Qb) e (ρ : Rep 2 ℤ_[p]), Fd M → IsStableFinitePlaceSet M U → IsMultiplicativeOrdinaryCurve p M U W → EllipticTateModule.Tate M W e ρ →
  ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → (InertiaImageInfinite M P (EllipticTateModule.du ρ) ↔ P ∈ U)
def EllipticDeRhamWeights : Prop := ∀ (p : ℕ) [Fact p.Prime] (M : Fld) [NumberField M] (U : Set (Ideal Zb))
  (W : WeierstrassCurve Qb) e (ρ : Rep 2 ℤ_[p]), Fd M → IsStableFinitePlaceSet M U → (∃ P ∈ U, (p : Zb) ∉ P) → IsMultiplicativeOrdinaryCurve p M U W →
  EllipticTateModule.Tate M W e ρ → DrW M (fun _ => ({0, 1} : Multiset ℤ)) (EllipticTateModule.du ρ)
def EllipticMonodromyOverP : Prop := ∀ (p : ℕ) [Fact p.Prime] (M : Fld) [NumberField M] (U : Set (Ideal Zb))
  (W : WeierstrassCurve Qb) e (ρ : Rep 2 ℤ_[p]), Fd M → IsStableFinitePlaceSet M U → HasAtMostOnePlaceOverP p M U → (∃ P ∈ U, (p : Zb) ∉ P) → IsMultiplicativeOrdinaryCurve p M U W →
  EllipticTateModule.Tate M W e ρ → ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → (NZp M P (EllipticTateModule.du ρ) ↔ P ∈ U)
def EllipticPureOffP : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (M : Fld) [NumberField M] (U : Set (Ideal Zb))
  (W : WeierstrassCurve Qb) e (ρ : Rep 2 ℤ_[p]), Fd M → IsStableFinitePlaceSet M U → IsMultiplicativeOrdinaryCurve p M U W → EllipticTateModule.Tate M W e ρ →
  ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → IsPureOfWeightAt ι M P (EllipticTateModule.du ρ) 1
def EllipticPureOverP : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (M : Fld) [NumberField M] (U : Set (Ideal Zb))
  (W : WeierstrassCurve Qb) e (ρ : Rep 2 ℤ_[p]), Fd M → IsStableFinitePlaceSet M U → HasAtMostOnePlaceOverP p M U → (∃ P ∈ U, (p : Zb) ∉ P) →
  IsMultiplicativeOrdinaryCurve p M U W → EllipticTateModule.Tate M W e ρ → ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → ∀ j : Qb →+* Ql p, PadicHodge.Ind j P →
    ∃ H : Subgroup (PadicHodge.Γ p), H ≤ PadicHodge.localGaloisComap j M P ∧ IsOpen (H : Set (PadicHodge.Γ p)) ∧ IsWeilDelignePure ι 1 H (PadicHodge.localPullbackRep j (EllipticTateModule.du ρ)) ∧
      (P ∉ U → PadicHodge.Crys H (PadicHodge.localPullbackRep j (EllipticTateModule.du ρ)) ∧ IsWeilDelignePureZeroMonodromy ι 1 H (PadicHodge.localPullbackRep j (EllipticTateModule.du ρ)))
def EllipticBlockOnePlaceOfInputs : Prop := EllipticTateModule.T.TateModuleExistence → ExistsMultiplicativeOrdinaryCurve → CurveModularitySphericalOverP → CurveBigImage → CurveMonodromyAwayFromP → EllipticMonodromyOverP → EllipticDeRhamWeights → EllipticPureOffP → EllipticPureOverP → EllipticCurveOneMultiplicativePlace
end T
end SemistableCompatibility.I
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace SemistableCompatibility.I
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
namespace T
def TateCurvePadicMonodromy : Prop := ∀ (p : ℕ) [Fact p.Prime] (M : Fld) (W : WeierstrassCurve Qb) e (ρ : Rep 2 ℤ_[p]) (P : Ideal Zb),
  EllipticTateModule.IsEllipticCurveOver M W → EllipticTateModule.Tate M W e ρ → P.IsMaximal → (p : Zb) ∈ P → ¬ TotallyRealModularity.IsJIntegralAt W P → ∀ j : Qb →+* Ql p, PadicHodge.Ind j P →
  ∃ (H : Subgroup (PadicHodge.Γ p)) (r : PadicHodge.Γ p → Matrix (Fin 2) (Fin 2) (PadicHodge.Qp p)) (N : Matrix (Fin 2) (Fin 2) (PadicHodge.Qp p)),
    H ≤ PadicHodge.localGaloisComap j M P ∧ IsOpen (H : Set (PadicHodge.Γ p)) ∧ PadicHodge.IsWeilDeligneRepOf H (PadicHodge.localPullbackRep j (EllipticTateModule.du ρ)) r N ∧ N ≠ 0
def TateSh : Prop := ∀ (p : ℕ) [Fact p.Prime] (M : Fld) (W : WeierstrassCurve Qb) e (ρ : Rep 2 ℤ_[p]) (P : Ideal Zb),
  EllipticTateModule.IsEllipticCurveOver M W → EllipticTateModule.Tate M W e ρ → P.IsMaximal → (p : Zb) ∈ P → ¬ TotallyRealModularity.IsJIntegralAt W P → ∀ j : Qb →+* Ql p, PadicHodge.Ind j P →
  ∃ (H : Subgroup (PadicHodge.Γ p)) (X : GL (Fin 2) (PadicHodge.Qp p)), H ≤ PadicHodge.localGaloisComap j M P ∧ IsOpen (H : Set (PadicHodge.Γ p)) ∧
    ∀ g ∈ H, (X * PadicHodge.localPullbackRep j (EllipticTateModule.du ρ) g * X⁻¹).val 1 0 = 0 ∧ (X * PadicHodge.localPullbackRep j (EllipticTateModule.du ρ) g * X⁻¹).val 0 0 = 1 ∧
      (X * PadicHodge.localPullbackRep j (EllipticTateModule.du ρ) g * X⁻¹).val 1 1 = ((PadicHodge.epsL g)⁻¹ : (PadicHodge.Qp p)ˣ)
end T
end SemistableCompatibility.I
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace SemistableCompatibility.I
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
def QuadUnr (M M' : Fld) (P : Ideal Zb) : Prop :=
  M ≤ M' ∧ FiniteDimensional ℚ M' ∧ (Gal M').relIndex (Gal M) = 2 ∧ Ine P ⊓ Gal M ≤ Gal M' ∧ ¬ loc M P ≤ Gal M'
def IsCongruentModPrimePow {m : ℕ} {p : ℕ} [Fact p.Prime] (H : Subgroup (PadicHodge.Γ p)) (n : ℕ) (ρ ρ' : PadicHodge.LRep p m) : Prop :=
  ∃ X : GL (Fin m) (PadicHodge.Qp p), ∀ g ∈ H, ∀ a b, ‖((X * ρ g * X⁻¹).val - (ρ' g).val) a b‖ ≤ ‖(p : PadicHodge.Qp p)‖ ^ n ∧
    ‖(X * ρ g * X⁻¹).val a b‖ ≤ 1
namespace T
def TateShR : Prop := ∀ (p : ℕ) [Fact p.Prime] (M M' : Fld) (W : WeierstrassCurve Qb) e (ρ : Rep 2 ℤ_[p]) (P : Ideal Zb),
  EllipticTateModule.IsEllipticCurveOver M W → EllipticTateModule.Tate M W e ρ → P.IsMaximal → (p : Zb) ∈ P → ¬ TotallyRealModularity.IsJIntegralAt W P → QuadUnr M M' P →
  ∀ j : Qb →+* Ql p, PadicHodge.Ind j P → ∃ X : GL (Fin 2) (PadicHodge.Qp p), ∀ g ∈ PadicHodge.localGaloisComap j M' P,
    (X * PadicHodge.localPullbackRep j (EllipticTateModule.du ρ) g * X⁻¹).val 1 0 = 0 ∧ (X * PadicHodge.localPullbackRep j (EllipticTateModule.du ρ) g * X⁻¹).val 0 0 = 1 ∧
      (X * PadicHodge.localPullbackRep j (EllipticTateModule.du ρ) g * X⁻¹).val 1 1 = ((PadicHodge.epsL g)⁻¹ : (PadicHodge.Qp p)ˣ)
def NoCrysN : Prop := ∀ (p m : ℕ) [Fact p.Prime] (H : Subgroup (PadicHodge.Γ p)) (ρ : PadicHodge.LRep p m) (lo hi : ℤ),
  IsOpen (H : Set (PadicHodge.Γ p)) → PadicHodge.IsRepL H ρ → PadicHodge.IsIntegralRepOn H ρ → ¬ PadicHodge.Crys H ρ → ∃ n : ℕ, ∀ σ : PadicHodge.LRep p m,
    PadicHodge.IsRepL H σ → PadicHodge.IsIntegralRepOn H σ → PerfectRingCohomology.IsCrystallineWithWeights H σ (Set.Icc lo hi) → ¬ IsCongruentModPrimePow H n σ ρ
def ApproxT : Prop := ∀ (p : ℕ) [Fact p.Prime] (M : Fld) (W : WeierstrassCurve Qb) e (ρ : Rep 2 ℤ_[p]) (P : Ideal Zb) (n : ℕ)
  (j : Qb →+* Ql p), EllipticTateModule.IsEllipticCurveOver M W → EllipticTateModule.Tate M W e ρ → P.IsMaximal → (p : Zb) ∈ P → PadicHodge.Ind j P → ∃ ε > (0 : ℝ),
  ∀ (W' : WeierstrassCurve Qb) e' (ρ' : Rep 2 ℤ_[p]), EllipticTateModule.IsEllipticCurveOver M W' → EllipticTateModule.Tate M W' e' ρ' →
    ‖j W'.a₁ - j W.a₁‖ < ε → ‖j W'.a₂ - j W.a₂‖ < ε → ‖j W'.a₃ - j W.a₃‖ < ε → ‖j W'.a₄ - j W.a₄‖ < ε →
    ‖j W'.a₆ - j W.a₆‖ < ε →
    IsCongruentModPrimePow (PadicHodge.localGaloisComap j M P) n (PadicHodge.localPullbackRep j (EllipticTateModule.du ρ')) (PadicHodge.localPullbackRep j (EllipticTateModule.du ρ))
def CurvePadicApproximation : Prop := ∀ (p : ℕ) [Fact p.Prime] (M : Fld) [NumberField M] (U : Set (Ideal Zb)) (S : Finset (Ideal Zb))
  (W₀ : Ideal Zb → WeierstrassCurve Qb) (j : Ideal Zb → Qb →+* Ql p) (ε : ℝ), Fd M → IsStableFinitePlaceSet M U → (∃ P ∈ U, (p : Zb) ∉ P) →
  0 < ε → (∀ P ∈ S, P ∈ U ∧ (p : Zb) ∈ P ∧ EllipticTateModule.IsEllipticCurveOver M (W₀ P) ∧ ¬ TotallyRealModularity.IsJIntegralAt (W₀ P) P ∧ PadicHodge.Ind (j P) P) →
  ∃ W : WeierstrassCurve Qb, IsMultiplicativeOrdinaryCurve p M U W ∧ ∀ P ∈ S,
    ‖j P W.a₁ - j P (W₀ P).a₁‖ < ε ∧ ‖j P W.a₂ - j P (W₀ P).a₂‖ < ε ∧ ‖j P W.a₃ - j P (W₀ P).a₃‖ < ε ∧
    ‖j P W.a₄ - j P (W₀ P).a₄‖ < ε ∧ ‖j P W.a₆ - j P (W₀ P).a₆‖ < ε
def KummerExtensionSemistable₂ : Prop := ∀ (p : ℕ) [Fact p.Prime] (H : Subgroup (PadicHodge.Γ p)) (ρ : PadicHodge.LRep p 2), IsOpen (H : Set (PadicHodge.Γ p)) →
  PadicHodge.IsRepL H ρ → (∀ g ∈ H, (ρ g).val 1 0 = 0 ∧ (ρ g).val 0 0 = 1 ∧ (ρ g).val 1 1 = ((PadicHodge.epsL g)⁻¹ : (PadicHodge.Qp p)ˣ)) →
  PadicHodge.SSt H ρ ∧ PadicHodge.DeR H ρ ∧ ∀ γ, PadicHodge.HasHT H ρ γ {0, 1}
def EllipticBlockGeneral : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (M : Fld) [NumberField M] (U : Set (Ideal Zb)), Fd M →
  IsStableFinitePlaceSet M U → (∃ P ∈ U, (p : Zb) ∉ P) → ∃ (E : Rep 2 (Ol p)) (π : AutomorphicRepresentationsGL.Cusp M (Fin 2)), RankTwoBlockWithMonodromy ι M U 0 1 E π
def EllipticPureOverPGeneral : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (M : Fld) [NumberField M] (U : Set (Ideal Zb))
  (W : WeierstrassCurve Qb) e (ρ : Rep 2 ℤ_[p]), Fd M → IsStableFinitePlaceSet M U → (∃ P ∈ U, (p : Zb) ∉ P) →
  IsMultiplicativeOrdinaryCurve p M U W → EllipticTateModule.Tate M W e ρ → ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → ∀ j : Qb →+* Ql p, PadicHodge.Ind j P →
    ∃ H : Subgroup (PadicHodge.Γ p), H ≤ PadicHodge.localGaloisComap j M P ∧ IsOpen (H : Set (PadicHodge.Γ p)) ∧ IsWeilDelignePure ι 1 H (PadicHodge.localPullbackRep j (EllipticTateModule.du ρ)) ∧
      (P ∉ U → PadicHodge.Crys H (PadicHodge.localPullbackRep j (EllipticTateModule.du ρ)) ∧ IsWeilDelignePureZeroMonodromy ι 1 H (PadicHodge.localPullbackRep j (EllipticTateModule.du ρ)))
def EllipticBlockGeneralOfInputs : Prop := TateCurvePadicMonodromy → TateSh → KummerExtensionSemistable₂ → ExistsMultiplicativeOrdinaryCurve → CurveModularitySphericalOverP → CurveBigImage → CurveMonodromyAwayFromP → EllipticPureOffP → EllipticPureOverPGeneral →
  (∀ (p : ℕ) [Fact p.Prime], SemistableCompatibility.T.WeilDeligneLaws p) → (∀ (p : ℕ) [Fact p.Prime], SemistableCompatibility.T.SemistableRepLaws p) → EllipticBlockGeneral
end T
end SemistableCompatibility.I
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace SemistableCompatibility.I
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.N DeRhamReciprocity.F
section loc
open PadicHodge PH
variable {p : ℕ} [Fact p.Prime]
def twL {N : ℕ} (θ : Γ p → (Qp p)ˣ) (X : LRep p N) : LRep p N := fun g => θ g • X g
namespace T
variable (p)
def PairLoc : Prop := ∀ (N : ℕ) (I : Type) [Fintype I] (H : Subgroup (Γ p)) (X X' : I → LRep p N)
  (J J' : I → Matrix (Fin N) (Fin N) ℤ) (u : I → ℤ), Nonempty I → 0 < N → IsOpen (H : Set (Γ p)) →
  (∀ w, SSt H (X w) ∧ IsIntegralRepOn H (X w) ∧ TyL (J w) H (X w) ∧ DeR H (X w) ∧
    SSt H (X' w) ∧ IsIntegralRepOn H (X' w) ∧ TyL (J' w) H (X' w) ∧ DeR H (X' w)) →
  (∀ k, ∑ w, rkJ (J w) k = ∑ w, rkJ (J' w) k) →
  ∃ G₀ : ℕ, ∀ G ≥ G₀, Even G → ∀ (a : ℕ) (I₂ : Type) [Fintype I₂] (A : LRep p a) (νA : Γ p → Multiset ℤ)
    (H' : Subgroup (Γ p)) (θ : I → I₂ → Γ p → (Qp p)ˣ) (aθ : I → I₂ → Γ p → ℤ)
    (δ₁ δ₂ : Γ p → ℤ) (δc₁ δc₂ : Γ p → (Qp p)ˣ) (μ μ' : I → Γ p → Multiset ℤ)
    (e : Fin (Fintype.card (I × I₂) * N) ≃ (I × I₂) × Fin N)
    (ρ B : LRep p (Fintype.card (I × I₂) * N)) (R R' : LRep p (Fintype.card (I × I₂) * N * a)),
    H' ≤ H → IsOpen (H' : Set (Γ p)) → Crys H' A ∧ IsIntegralRepOn H' A ∧ (∀ γ, HasHT H' A γ (νA γ)) →
    (∀ w γ, HasHT H' (X w) γ (μ w γ) ∧ HasHT H' (X' w) γ (μ' w γ)) →
    (∀ w, CrystallineCharacterClusters H' (θ w) (aθ w)) →
    (∀ γ, ∀ s ∈ H', δ₁ (γ * s) = δ₁ γ ∧ δ₂ (γ * s) = δ₂ γ) →
    (Crys H' (dgL fun _ : Fin 1 => δc₁) ∧ IsIntegralRepOn H' (dgL fun _ : Fin 1 => δc₁) ∧ ∀ γ, HasHT H' (dgL fun _ : Fin 1 => δc₁) γ {δ₁ γ}) →
    (Crys H' (dgL fun _ : Fin 1 => δc₂) ∧ IsIntegralRepOn H' (dgL fun _ : Fin 1 => δc₂) ∧ ∀ γ, HasHT H' (dgL fun _ : Fin 1 => δc₂) γ {δ₂ γ}) → 2 * Fintype.card I * N = Fintype.card I₂ →
    (∀ w γ, Finset.univ.val.map (fun y => aθ w y γ) =
      (grid (Fintype.card I * N) G (δ₁ γ) (δ₂ γ)).map (· + u w)) →
    (∀ γ, ∀ x ∈ multisetSumset (∑ w, (μ w γ).map (· + u w)) (νA γ), ∀ y ∈ multisetSumset (∑ w, (μ w γ).map (· + u w)) (νA γ),
      |x - y| + 4 * (2 * a * (Fintype.card I * N)) * (Fintype.card I * N) < G) →
    (∀ γ, ∀ x ∈ multisetSumset (∑ w, (μ' w γ).map (· + u w)) (νA γ), ∀ y ∈ multisetSumset (∑ w, (μ' w γ).map (· + u w)) (νA γ),
      |x - y| + 4 * (2 * a * (Fintype.card I * N)) * (Fintype.card I * N) < G) →
    (∀ γ, (multisetSumset (∑ w, (μ w γ).map (· + u w)) (νA γ)).Nodup ∧
      (multisetSumset (∑ w, (μ' w γ).map (· + u w)) (νA γ)).Nodup) →
    (∀ γ, ((Fintype.card I * N) * G : ℤ) + 2 * G < |δ₂ γ - δ₁ γ|) →
    (∃ γ₁ γ₂, δ₁ γ₁ < δ₂ γ₁ ∧ δ₂ γ₂ < δ₁ γ₂) →
    IsBlk H' e (fun x => twL (θ x.1 x.2) (X x.1)) ρ → IsBlk H' e (fun x => twL (θ x.1 x.2) (X' x.1)) B →
    IsTensorOn H' ρ A R → IsTensorOn H' B A R' →
    ∃ (C : LRep p (Fintype.card I * N)) (Jc : Matrix (Fin (Fintype.card I * N)) (Fin (Fintype.card I * N)) ℤ)
      (χ χ' : Fin (2 * a * (Fintype.card I * N)) → Γ p → (Qp p)ˣ) (H'' : Subgroup (Γ p)), H'' ≤ H' ∧
      IsRealisedByMonodromyDatum H'' C Jc G ∧ IsClusteredCrystallineTuple H'' (Fintype.card I * N) G χ ∧ IsClusteredCrystallineTuple H'' (Fintype.card I * N) G χ' ∧
      ∀ (h : Fintype.card (I × I₂) * N * a = 2 * a * (Fintype.card I * N) * (Fintype.card I * N))
        (τ τ' : LRep p (2 * a * (Fintype.card I * N) * (Fintype.card I * N))),
        IsTensorOn Set.univ (dgL χ) C τ → IsTensorOn Set.univ (dgL χ') C τ' →
        OrbitConnected (reindexedKronecker₂ 1 Jc) (h ▸ R) τ ∧ OrbitConnected (reindexedKronecker₂ 1 Jc) (h ▸ R') τ'
end T
end loc
end SemistableCompatibility.I
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace SemistableCompatibility.I
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.N DeRhamReciprocity.F
namespace T
def StDens : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (M : Fld) [NumberField M] (P₀ : Ideal Zb) (J : Type)
  [Fintype J] (e : J → ℕ) (τ : ∀ l, Rep (e l) (Ol p)) (ν : J → HodgeTateWeightFamily p), AutomorphyLifting.IsDefiniteUnitaryBaseField p 2 M → ContainsTwoPRootsOfUnity p M → P₀.IsMaximal →
  (p : Zb) ∈ P₀ → (∀ l, IsRep (Gal M) (τ l) ∧ AutomorphyLifting.UnrAe M (τ l) ∧ DrW M (ν l) (τ l)) →
  ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ ε Y π, IsSteinbergBlock ι M P₀ m ε Y π ∧ ∀ l, Dens M Y (τ l)
end T
end SemistableCompatibility.I
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace SemistableCompatibility.AdjointSubquotientSpread
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.N DeRhamReciprocity.F PadicHodge PH
variable {p : ℕ} [Fact p.Prime]

variable (p) in
def AdSubQ : Prop := ∀ (n m : ℕ) (H : Subgroup (PadicHodge.Γ p)) (ρ : LRep p n) (σ : LRep p m)
  (W : Submodule (Qp p) (Matrix (Fin n) (Fin n) (Qp p))) (f : W →ₗ[Qp p] Matrix (Fin m) (Fin m) (Qp p))
  (γ : PadicHodge.Γ p) (M M' : Multiset ℤ), IsOpen (H : Set (PadicHodge.Γ p)) → PadicHodge.DeR H ρ → PadicHodge.DeR H σ →
  PadicHodge.HasHT H ρ γ M → PadicHodge.HasHT H σ γ M' → (∀ X, X.trace = 0 ↔ X ∈ LinearMap.range f) →
  (∀ g ∈ H, ∀ X : W, ∃ h : (ρ g).val * X.1 * (ρ g)⁻¹.val ∈ W, f ⟨_, h⟩ = (σ g).val * f X * (σ g)⁻¹.val) →
  ∀ a ∈ M', ∀ b ∈ M', a ≠ b → ∃ c ∈ M, ∃ d ∈ M, a - b = c - d

def weightDiameter (M : Multiset ℤ) : ℕ := (M.map fun c => (M.map fun d => (c - d).natAbs).sup).sup

theorem le_weightDiameter {M : Multiset ℤ} {c d : ℤ} (hc : c ∈ M) (hd : d ∈ M) : (c - d).natAbs ≤ weightDiameter M :=
  le_trans (Multiset.le_sup (Multiset.mem_map_of_mem (fun d => (c - d).natAbs) hd))
    (Multiset.le_sup (Multiset.mem_map_of_mem (fun c => (M.map fun d => (c - d).natAbs).sup) hc))

end SemistableCompatibility.AdjointSubquotientSpread

namespace SemistableCompatibility.AdjointSubquotientSpread
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.N DeRhamReciprocity.F PadicHodge PH
variable {p : ℕ} [Fact p.Prime]

theorem restr (hLL : PadicHodge.T.HodgeTateDeRhamProperties p) {n : ℕ} {H H' : Subgroup (Γ p)} {ρ : LRep p n} (hop : IsOpen (H' : Set (Γ p)))
    (hle : H' ≤ H) (hd : DeR H ρ) {μ : Multiset ℤ} (hh : HasHT H ρ 1 μ) : DeR H' ρ ∧ HasHT H' ρ 1 μ := by
  have h := hLL.res n H H' ρ ρ 1 1 hop (fun g hg => by simpa using hle hg) (fun g _ => by simp)
  exact ⟨h.2.2.1 hd, (AdjointHodgeTateContradiction.res_one hLL 1 hop hle (fun g _ => by simp)).2.1 (hLL.hodgeTateOfDeRham n H ρ hd) μ hh⟩

theorem no_quo (hLL : PadicHodge.T.HodgeTateDeRhamProperties p) (hT : PadicHodge.T.Trans p) (hQ : AdSubQ p) {M N : Fld} {P₀ : Ideal Zb}
    {j : Qb →+* Ql p} {m n : ℕ} {Y : Rep 2 (Ol p)} {ρ : Rep n (Ol p)} {μ : HodgeTateWeightFamily p}
    (hMN : M ≤ N) (hN : FiniteDimensional ℚ N) (hmax : P₀.IsMaximal) (hp : (p : Zb) ∈ P₀) (hj : PadicHodge.Ind j P₀)
    (hY : DrW M (stW p m) Y) (hρ : DrW M μ ρ) (hq : AdQuo M (Gal N) Y ρ) : 2 * m + 1 ≤ weightDiameter (μ j) := by
  have hM : FiniteDimensional ℚ M := (hY P₀ hmax hp).1.1
  obtain ⟨hY1, hY2⟩ := (hY P₀ hmax hp).2 j hj
  obtain ⟨hρ1, hρ2⟩ := (hρ P₀ hmax hp).2 j hj
  have hopN := hT.op P₀ j N hj hN
  have hopM := hT.op P₀ j M hj hM
  have hle : localGaloisComap j N P₀ ≤ localGaloisComap j M P₀ := by
    rw [hopN.2.1, hopM.2.1]; exact Subgroup.comap_mono (AutomorphicRepresentationsGL.gal_anti hMN)
  obtain ⟨dY, hY'⟩ := restr hLL hopN.1 hle hY1 hY2
  obtain ⟨dρ, hρ'⟩ := restr hLL hopN.1 hle hρ1 hρ2
  obtain ⟨W, f, -, hr, heq⟩ := hq
  have hmem : ∀ g ∈ localGaloisComap j N P₀, PadicHodge.res j g ∈ Gal N := fun g hg => by rw [hopN.2.1] at hg; exact hg
  obtain ⟨c, hc, d, hd, hcd⟩ := hQ n 2 (localGaloisComap j N P₀) (localPullbackRep j ρ) (localPullbackRep j Y) W f 1 (μ j) (stW p m j) hopN.1 dρ dY
    hρ' hY' hr (fun g hg X => heq (PadicHodge.res j g) (hmem g hg) X) ((m : ℤ) + 1) (by simp [stW]) (-(m : ℤ))
    (by simp [stW]) (by omega)
  have h := le_weightDiameter hc hd
  rw [← hcd] at h
  omega

end SemistableCompatibility.AdjointSubquotientSpread

namespace SemistableCompatibility.I
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.N DeRhamReciprocity.F

theorem stDens_of (hF : SemistableCompatibility.T.StF) (hJ : DeRhamReciprocity.JointDensityDichotomy) (hLL : ∀ (p : ℕ) [Fact p.Prime], PadicHodge.T.HodgeTateDeRhamProperties p)
    (hT : ∀ (p : ℕ) [Fact p.Prime], PadicHodge.T.Trans p) (hQ : ∀ (p : ℕ) [Fact p.Prime], SemistableCompatibility.AdjointSubquotientSpread.AdSubQ p) :
    SemistableCompatibility.I.T.StDens := by
  intro p _ ι M _ P₀ J _ e τ ν hBf hMu hmax hp hτ
  obtain ⟨m₁, hm₁⟩ := hF p ι M P₀ hBf hMu hmax hp
  obtain ⟨j, hj⟩ := (hT p).ex P₀ hmax hp
  refine ⟨max m₁ (Finset.univ.sup fun l => SemistableCompatibility.AdjointSubquotientSpread.weightDiameter (ν l j)), fun m hm => ?_⟩
  obtain ⟨ε, Y, π, hs⟩ := hm₁ m (le_of_max_le_left hm)
  refine ⟨ε, Y, π, hs, fun l => ?_⟩
  obtain ⟨-, N, hMN, hN, hadj, hsc⟩ := hs.big
  rcases hJ p 2 (e l) M N Y (τ l) le_rfl hMN hN hs.aut.att.1 (hτ l).1 hadj hsc with h | h
  · exact h
  · exfalso
    have h1 := SemistableCompatibility.AdjointSubquotientSpread.no_quo (hLL p) (hT p) (hQ p) hMN hN hmax hp hj hs.dr (hτ l).2.2 h
    have h2 : SemistableCompatibility.AdjointSubquotientSpread.weightDiameter (ν l j) ≤ Finset.univ.sup fun l => SemistableCompatibility.AdjointSubquotientSpread.weightDiameter (ν l j) :=
      Finset.le_sup (f := fun l => SemistableCompatibility.AdjointSubquotientSpread.weightDiameter (ν l j)) (Finset.mem_univ l)
    have h3 := le_of_max_le_right hm
    omega

end SemistableCompatibility.I

end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace SemistableCompatibility.I
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
namespace T
def KummerExtensionSemistable : Prop := ∀ (p : ℕ) [Fact p.Prime] (H : Subgroup (PadicHodge.Γ p)) (ρ : PadicHodge.LRep p 2) (q ζ : ℕ → PadicHodge.Qp p) (c : PadicHodge.Γ p → ℤ_[p]),
  IsOpen (H : Set (PadicHodge.Γ p)) → PadicHodge.IsRepL H ρ → q 0 ≠ 0 → ‖q 0‖ < 1 → (∀ γ ∈ H, γ (q 0) = q 0) →
  (∀ n, q (n + 1) ^ p = q n) → (∀ n, IsPrimitiveRoot (ζ n) (p ^ n) ∧ ζ (n + 1) ^ p = ζ n) →
  (∀ γ ∈ H, (ρ γ).val = !![((PadicHodge.epsL γ : (PadicHodge.Qp p)ˣ) : PadicHodge.Qp p), (c γ : PadicHodge.Qp p); 0, 1]) →
  (∀ γ ∈ H, ∀ n, γ (q n) = ζ n ^ (c γ).appr n * q n) →
  PadicHodge.SSt H ρ ∧ PadicHodge.DeR H ρ ∧ (∀ γ, PadicHodge.HasHT H ρ γ {0, -1}) ∧
    ∀ H' : Subgroup (PadicHodge.Γ p), H' ≤ H → IsOpen (H' : Set (PadicHodge.Γ p)) → TyL (jordanBlock₂ 2) H' ρ
def TateCurveMonodromyLargeJ : Prop := ∀ (p : ℕ) [Fact p.Prime], ∃ C : ℝ, ∀ (M : Fld) (W : WeierstrassCurve Qb) e (ρ : Rep 2 ℤ_[p])
  (P : Ideal Zb), EllipticTateModule.IsEllipticCurveOver M W → EllipticTateModule.Tate M W e ρ → P.IsMaximal → (p : Zb) ∈ P → HasLargeJInvariantAt p C W P →
  ∀ j : Qb →+* Ql p, PadicHodge.Ind j P →
  ∃ H : Subgroup (PadicHodge.Γ p), H ≤ PadicHodge.localGaloisComap j M P ∧ IsOpen (H : Set (PadicHodge.Γ p)) ∧ PadicHodge.SSt H (PadicHodge.localPullbackRep j (EllipticTateModule.du ρ)) ∧
    PadicHodge.DeR H (PadicHodge.localPullbackRep j (EllipticTateModule.du ρ)) ∧ (∀ γ, PadicHodge.HasHT H (PadicHodge.localPullbackRep j (EllipticTateModule.du ρ)) γ {0, 1}) ∧
    ∀ H' : Subgroup (PadicHodge.Γ p), H' ≤ H → IsOpen (H' : Set (PadicHodge.Γ p)) → TyL (jordanBlock₂ 2) H' (PadicHodge.localPullbackRep j (EllipticTateModule.du ρ))
def ExistsCurveLargeJ : Prop := ∀ (p : ℕ) [Fact p.Prime] (C : ℝ) (M : Fld) [NumberField M] (U : Set (Ideal Zb)), Fd M → IsStableFinitePlaceSet M U →
  (∃ P ∈ U, (p : Zb) ∉ P) → ∃ W : WeierstrassCurve Qb, IsMultiplicativeOrdinaryCurve p M U W ∧ ∀ P ∈ U, (p : Zb) ∈ P → HasLargeJInvariantAt p C W P
def TateCurveMonodromyLargeJOfInputs : Prop := DeRhamReciprocity.N.TateModuleIsKummerExtension → KummerExtensionSemistable → (∀ (p : ℕ) [Fact p.Prime], PadicHodge.T.HodgeTateDeRhamProperties p) →
  (∀ (p : ℕ) [Fact p.Prime], SemistableCompatibility.T.SemistableRepLaws p) → (∀ (p : ℕ) [Fact p.Prime], SemistableCompatibility.T.WeilDeligneLaws p) → TateCurveMonodromyLargeJ
def EllipticCrystallineGoodPlaces : Prop := ∀ (p : ℕ) [Fact p.Prime] (M : Fld) [NumberField M] (U : Set (Ideal Zb))
  (W : WeierstrassCurve Qb) e (ρ : Rep 2 ℤ_[p]), Fd M → IsStableFinitePlaceSet M U → (∃ P ∈ U, (p : Zb) ∉ P) → IsMultiplicativeOrdinaryCurve p M U W →
  EllipticTateModule.Tate M W e ρ → ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → P ∉ U → ∀ j : Qb →+* Ql p, PadicHodge.Ind j P →
    ∃ H : Subgroup (PadicHodge.Γ p), H ≤ PadicHodge.localGaloisComap j M P ∧ IsOpen (H : Set (PadicHodge.Γ p)) ∧ PadicHodge.Crys H (PadicHodge.localPullbackRep j (EllipticTateModule.du ρ)) ∧
      PadicHodge.DeR H (PadicHodge.localPullbackRep j (EllipticTateModule.du ρ)) ∧ ∀ γ, PadicHodge.HasHT H (PadicHodge.localPullbackRep j (EllipticTateModule.du ρ)) γ {0, 1}
def EllipticPureOverPLargeJ : Prop := ∀ (p : ℕ) [Fact p.Prime], ∃ C : ℝ, ∀ (ι : Ql p ≃+* ℂ) (M : Fld) [NumberField M] (U : Set (Ideal Zb))
  (W : WeierstrassCurve Qb) e (ρ : Rep 2 ℤ_[p]), Fd M → IsStableFinitePlaceSet M U → (∃ P ∈ U, (p : Zb) ∉ P) → IsMultiplicativeOrdinaryCurve p M U W →
  (∀ P ∈ U, (p : Zb) ∈ P → HasLargeJInvariantAt p C W P) → EllipticTateModule.Tate M W e ρ → ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P →
  ∀ j : Qb →+* Ql p, PadicHodge.Ind j P →
    ∃ H : Subgroup (PadicHodge.Γ p), H ≤ PadicHodge.localGaloisComap j M P ∧ IsOpen (H : Set (PadicHodge.Γ p)) ∧ IsWeilDelignePure ι 1 H (PadicHodge.localPullbackRep j (EllipticTateModule.du ρ)) ∧
      (P ∉ U → PadicHodge.Crys H (PadicHodge.localPullbackRep j (EllipticTateModule.du ρ)) ∧ IsWeilDelignePureZeroMonodromy ι 1 H (PadicHodge.localPullbackRep j (EllipticTateModule.du ρ)))
def EllipticBlockOfLargeJ : Prop := TateCurveMonodromyLargeJ → ExistsCurveLargeJ → CurveModularitySphericalOverP → CurveBigImage → CurveMonodromyAwayFromP → EllipticPureOffP → EllipticPureOverPLargeJ → EllipticCrystallineGoodPlaces → (∀ (p : ℕ) [Fact p.Prime], SemistableCompatibility.T.WeilDeligneLaws p) →
  (∀ (p : ℕ) [Fact p.Prime], SemistableCompatibility.T.SemistableRepLaws p) → (∀ (p : ℕ) [Fact p.Prime], SemistableCompatibility.T.PurityLaws p) → EllipticBlockGeneral
end T
end SemistableCompatibility.I
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace SemistableCompatibility.LargeJDeRham
variable {p : ℕ} [Fact p.Prime]
open PadicHodge

theorem hasLargeJInvariantAt_mono {C C' : ℝ} {W : WeierstrassCurve Qb} {P : Ideal Zb} (le : C ≤ C') (h : SemistableCompatibility.I.HasLargeJInvariantAt p C' W P) :
    SemistableCompatibility.I.HasLargeJInvariantAt p C W P := fun j hj => lt_of_le_of_lt le (h j hj)

theorem deRham_weights_zero_one_of_local {M : Fld} [FiniteDimensional ℚ M] {P : Ideal Zb} (hP : P.IsMaximal) (hp : (p : Zb) ∈ P)
    {Y : Rep 2 (Ol p)} (hY : IsRep (Gal M) Y)
    (h : ∀ j : Qb →+* Ql p, Ind j P → ∃ H : Subgroup (Γ p), H ≤ localGaloisComap j M P ∧ IsOpen (H : Set (Γ p)) ∧
      DeR H (localPullbackRep j Y) ∧ ∀ γ, HasHT H (localPullbackRep j Y) γ {0, 1}) :
    PadicHodge.D.dR 2 p M P Y (fun _ => ({0, 1} : Multiset ℤ)) := by
  refine dR_of_forall_deR_hasHT ⟨inferInstance, hP, hp⟩ fun j hj => ?_
  obtain ⟨H, le, oH, dH, hH⟩ := h j hj
  have rB : IsRepL (localGaloisComap j M P) (localPullbackRep j Y) := ((trans p).rep 2 P j M Y hj inferInstance).1
    ⟨fun a ha b hb => hY.1 a ha.2 b hb.2, hY.2.mono fun g hg => hg.2⟩
  have ds := (local_admissibility_laws p).desc 2 _ _ _ le rB
  have ht := (local_properties_restrict_iso (local_admissibility_laws p) oH le (ρ := localPullbackRep j Y) (ρ' := localPullbackRep j Y) (X := 1) (by simp)).2.2.2.1
    (ds.2 ((local_admissibility_laws p).hodgeTateOfDeRham _ _ _ dH))
  exact ⟨ds.1 dH, (ht.2 1 _).2 (hH 1)⟩

theorem not_monodromyOverP (hD : SemistableCompatibility.T.WeilDeligneLaws p) (hN : SemistableCompatibility.T.SemistableRepLaws p) {M : Fld} {P : Ideal Zb} {Y : Rep 2 (Ol p)}
    {j : Qb →+* Ql p} (hj : Ind j P)
    (hc : ∃ H : Subgroup (Γ p), H ≤ localGaloisComap j M P ∧ IsOpen (H : Set (Γ p)) ∧ Crys H (localPullbackRep j Y) ∧
      DeR H (localPullbackRep j Y) ∧ ∀ γ, HasHT H (localPullbackRep j Y) γ {0, 1}) : ¬ SemistableCompatibility.I.NZp M P Y := by
  intro hz
  obtain ⟨H1, -, o1, t1⟩ := hz j hj
  obtain ⟨H2, -, o2, c2, -⟩ := hc
  have o3 : IsOpen ((H1 ⊓ H2 : Subgroup (Γ p)) : Set (Γ p)) := by
    rw [Subgroup.coe_inf]; exact o1.inter o2
  have t3 := SemistableCompatibility.I.RankTwoMonodromyRestriction.tyL_jordanBlock_restrict o3 inf_le_left t1
  have c3 := (local_properties_restrict_iso (local_admissibility_laws p) o3 inf_le_right (ρ := localPullbackRep j Y) (ρ' := localPullbackRep j Y) (X := 1) (by simp)).1 c2
  obtain ⟨-, r, hr⟩ := SemistableCompatibility.RestrictedTypeWeight.semistable_and_type_zero_of_crystalline hN (PadicHodge.weilDeligneProperties_holds p) hD c3
  rw [Matrix.map_zero _ (map_zero _)] at hr
  exact SemistableCompatibility.I.RankTwoMonodromyRestriction.not_jordanBlock_type_of_monodromy_zero hD hr t3

end SemistableCompatibility.LargeJDeRham

namespace SemistableCompatibility.I
open SemistableCompatibility.LargeJDeRham

theorem ellipticBlockOfLargeJ_holds : T.EllipticBlockOfLargeJ := by
  intro hMZ hCr hA hB hNz hPu hPp hPc hWD hLN _ p _ ι M _ U hM hU hne
  obtain ⟨C₁, hC₁⟩ := hMZ p
  obtain ⟨C₂, hC₂⟩ := hPp p
  obtain ⟨W, hW, norms_le_uniformBound⟩ := hCr p (max C₁ C₂) M U hM hU hne
  have hb1 : ∀ P ∈ U, (p : Zb) ∈ P → HasLargeJInvariantAt p C₁ W P := fun P hP hp => hasLargeJInvariantAt_mono (le_max_left _ _) (norms_le_uniformBound P hP hp)
  have hb2 : ∀ P ∈ U, (p : Zb) ∈ P → HasLargeJInvariantAt p C₂ W P := fun P hP hp => hasLargeJInvariantAt_mono (le_max_right _ _) (norms_le_uniformBound P hP hp)
  obtain ⟨e, ρ, hρ⟩ := ((EllipticTateModule.L.existenceProperty M W hW.ovr).2.2.2.2 p).1
  have hrep : IsRep (Gal M) (EllipticTateModule.du ρ) := (((EllipticTateModule.L.existenceProperty M W hW.ovr).2.2.2.2 p).2 e ρ hρ).2.1
  have := hW.ovr.fd
  obtain ⟨π, ha, hs⟩ := hA p ι M U W e ρ hM hU hne hW hρ
  refine ⟨EllipticTateModule.du ρ, π, ⟨ha, hB p M U W e ρ hM hU hne hW hρ, hNz p M U W e ρ hM hU hW hρ, ?_, hs,
    hPu p ι M U W e ρ hM hU hW hρ, ?_, hC₂ ι M U W e ρ hM hU hne hW hb2 hρ⟩⟩
  · intro P hP hp
    constructor
    · intro hz
      by_contra hPU
      obtain ⟨j, hj⟩ := (PadicHodge.trans p).ex P hP hp
      exact not_monodromyOverP (hWD p) (hLN p) hj (hPc p M U W e ρ hM hU hne hW hρ P hP hp hPU j hj) hz
    · intro hPU j hj
      obtain ⟨H, le, o, -, -, -, ty⟩ := hC₁ M W e ρ P hW.ovr hρ hP hp (hb1 P hPU hp) j hj
      exact ⟨H, le, o, ty H le_rfl o⟩
  · intro P hP hp
    refine deRham_weights_zero_one_of_local hP hp hrep fun j hj => ?_
    by_cases hPU : P ∈ U
    · obtain ⟨H, le, o, -, d, ht, -⟩ := hC₁ M W e ρ P hW.ovr hρ hP hp (hb1 P hPU hp) j hj
      exact ⟨H, le, o, d, ht⟩
    · obtain ⟨H, le, o, -, d, ht⟩ := hPc p M U W e ρ hM hU hne hW hρ P hP hp hPU j hj
      exact ⟨H, le, o, d, ht⟩

end SemistableCompatibility.I
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain WeierstrassCurve DeRhamReciprocity.F.IntegerRingReduction

noncomputable section
namespace SemistableCompatibility.OrdinaryResidueJ
variable {M : Fld} [NumberField M]

theorem inj_ιF : Function.Injective (ιF M) := fun _ _ h => RingOfIntegers.ext (Subtype.ext h)

def primeUnder₂ (P : Ideal Zb) (hP : P.IsMaximal) : HeightOneSpectrum (𝓞 M) :=
  ⟨P.under (𝓞 M), (Ideal.IsMaximal.under (𝓞 M) P).isPrime,
    Ring.ne_bot_of_isMaximal_of_not_isField (Ideal.IsMaximal.under (𝓞 M) P) (RingOfIntegers.not_isField M)⟩

theorem val_one {O : ValuationSubring Qb} {P : Ideal Zb} (hO : EllipticTateModule.IsValuationRingOf O P) {x : 𝓞 M}
    (hx : x ∉ P.under (𝓞 M)) : O.valuation (ιF M x) = 1 :=
  le_antisymm (le_one hO x) (not_lt.1 fun h => hx ((lt_one hO x).1 h))

theorem div_not_mem {O : ValuationSubring Qb} {P : Ideal Zb} (hO : EllipticTateModule.IsValuationRingOf O P) {y N : 𝓞 M}
    (hy : y ∉ P.under (𝓞 M)) (hN : N ∈ P.under (𝓞 M)) (hN0 : N ≠ 0) : ιF M y / ιF M N ∉ O := fun h => by
  have h0 : ιF M N ≠ 0 := fun e => hN0 (inj_ιF (e.trans (map_zero _).symm))
  have h1 := (O.valuation_le_one_iff _).2 h
  have h3 : O.valuation (ιF M N) < 1 := (lt_one hO _).2 hN
  have : O.valuation (ιF M y) < 1 := by
    rw [← div_mul_cancel₀ (ιF M y) h0, map_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_right h1 zero_le h3
  rw [val_one hO hy] at this
  exact lt_irrefl _ this

theorem div_mem {O : ValuationSubring Qb} {P : Ideal Zb} (hO : EllipticTateModule.IsValuationRingOf O P) (t : 𝓞 M) {s : 𝓞 M}
    (hs : s ∉ P.under (𝓞 M)) : ιF M t / ιF M s ∈ O := by
  rw [← O.valuation_le_one_iff, map_div₀, val_one hO hs, div_one]
  exact le_one hO t

def IsOrdinaryResidueJ (p : ℕ) (I : Ideal (𝓞 M)) [I.IsMaximal] (c : 𝓞 M) : Prop :=
  Ideal.Quotient.mk I c ≠ 0 ∧ Ideal.Quotient.mk I c ≠ 1728 ∧
  letI := Ideal.Quotient.field I
  ¬ (p : ℤ) ∣ ((Nat.card (𝓞 M ⧸ I) : ℤ) + 1 - Nat.card (EllipticTateModule.Pt (ofJNe0Or1728 (Ideal.Quotient.mk I c))))

theorem exists_isOrdinaryResidueJ (hJ : SemistableCompatibility.OrdinaryWeierstrassCurve.ExistsOrdinaryJInvariant) (p : ℕ) (hp : p.Prime) (v : HeightOneSpectrum (𝓞 M)) :
    ∃ c : 𝓞 M, (p : 𝓞 M) ∈ v.asIdeal → @IsOrdinaryResidueJ M p v.asIdeal v.isMaximal c := by
  by_cases h : (p : 𝓞 M) ∈ v.asIdeal
  · haveI := v.isMaximal
    letI := Ideal.Quotient.field v.asIdeal
    haveI : Finite (𝓞 M ⧸ v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ v.ne_bot
    haveI : CharP (𝓞 M ⧸ v.asIdeal) p := (CharP.charP_iff_prime_eq_zero hp).2 (by
      rw [← map_natCast (Ideal.Quotient.mk v.asIdeal), Ideal.Quotient.eq_zero_iff_mem]; exact h)
    obtain ⟨j₀, h0, h1, h2⟩ := hJ (𝓞 M ⧸ v.asIdeal) p hp
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective j₀
    exact ⟨c, fun _ => ⟨h0, h1, h2⟩⟩
  · exact ⟨0, fun h' => absurd h' h⟩

end SemistableCompatibility.OrdinaryResidueJ

end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain WeierstrassCurve DeRhamReciprocity.F.IntegerRingReduction SemistableCompatibility.OrdinaryResidueJ SemistableCompatibility.OrdinaryWeierstrassCurve

noncomputable section
namespace SemistableCompatibility.OrdinaryJExistence

theorem existsOrdinaryJInvariant_holds : ExistsOrdinaryJInvariant := by
  intro K _ _ p _ hp
  have : Fintype K := Fintype.ofFinite K
  have hg : ∃ j₀ : K, j₀ ≠ 0 ∧ j₀ ≠ 1728 ∧
      ∃ N : ℕ, Nat.card (ofJNe0Or1728 j₀).toAffine.Point = N + 1 ∧ (N : K) ≠ 0 := by
    by_cases e2 : p = 2
    · subst e2
      exact SemistableCompatibility.OrdinaryJCharTwoThree.exists_ordinary_j_of_char_two (by exact_mod_cast CharP.cast_eq_zero K 2)
    by_cases e3 : p = 3
    · subst e3
      exact SemistableCompatibility.OrdinaryJCharTwoThree.exists_ordinary_j_of_char_three (by exact_mod_cast CharP.cast_eq_zero K 3)
    have h2 : (2 : K) ≠ 0 := by
      have := (CharP.cast_eq_zero_iff K p 2).not.mpr
        (fun h => e2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))
      exact_mod_cast this
    have h3 : (3 : K) ≠ 0 := by
      have := (CharP.cast_eq_zero_iff K p 3).not.mpr
        (fun h => e3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h))
      exact_mod_cast this
    exact SemistableCompatibility.OrdinaryJCharGeFive.exists_ordinary_j_of_two_three_ne_zero h2 h3
  obtain ⟨j, h0, h1, N, hN, hK⟩ := hg
  exact ⟨j, h0, h1, DeRhamReciprocity.F.WeierstrassPointCount.not_dvd p _ N hN hK⟩

end SemistableCompatibility.OrdinaryJExistence

namespace SemistableCompatibility.I

theorem existsCurveLargeJ_holds : T.ExistsCurveLargeJ := by
  intro p _ C M _ U _ hU hex
  set D := max C (tateUniformizationConstant p) with hD
  let Us : Set (HeightOneSpectrum (𝓞 M)) := {v | ∃ P ∈ U, P.under (𝓞 M) = v.asIdeal}
  obtain ⟨B, hB⟩ := hU.fin
  have hUf : Us.Finite := by
    let Nb : 𝓞 M := ∏ q ∈ B.filter Nat.Prime, (q : 𝓞 M)
    have hNb : Nb ≠ 0 := Finset.prod_ne_zero_iff.2 fun q hq =>
      Nat.cast_ne_zero.2 (Finset.mem_filter.1 hq).2.ne_zero
    refine (DeRhamReciprocity.N.CurveWithPrescribedPoles.PrimePowerChineseRemainder.fin_N hNb).subset ?_
    rintro v ⟨P, hP, e⟩
    have := hB P hP
    simp only [AutomorphyLiftingStatement.Off, not_forall, not_not] at this
    obtain ⟨q, hqB, hq, hqP⟩ := this
    show Nb ∈ v.asIdeal
    rw [← e]
    show (∏ q ∈ B.filter Nat.Prime, (q : 𝓞 M)) ∈ P.under (𝓞 M)
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_filter.2 ⟨hqB, hq⟩)]
    refine Ideal.mul_mem_right _ _ ?_
    rw [Ideal.under, Ideal.mem_comap, map_natCast]; exact hqP
  have hp0 : (p : 𝓞 M) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  let S₁ := hUf.toFinset
  let S₂ := (DeRhamReciprocity.N.CurveWithPrescribedPoles.PrimePowerChineseRemainder.fin_N hp0).toFinset.filter (· ∉ Us)
  have hd : ∀ v ∈ S₁, v ∉ S₂ := fun v h1 h2 => (Finset.mem_filter.1 h2).2 (hUf.mem_toFinset.1 h1)
  choose c hc using exists_isOrdinaryResidueJ (M := M) SemistableCompatibility.OrdinaryJExistence.existsOrdinaryJInvariant_holds p Fact.out
  obtain ⟨_y₀, N₀, _t₀, _s₀, hN₀0, h1₀, h2₀, -, -⟩ := SemistableCompatibility.IdealCongruenceSelection.exists_congruent_mul_eq_mul S₁ S₂ hd c
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := SemistableCompatibility.PowerCongruenceSelection.rho_bound p (ιF M N₀)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / (|D| + 1) by positivity) hρ1
  obtain ⟨y, t, s, h1, h2, h3, hst⟩ := SemistableCompatibility.PowerCongruenceSelection.exists_congruent_mul_eq_mul_of_given S₁ S₂ c (N₀ ^ (k + 1)) (pow_ne_zero _ hN₀0)
    (fun v hv => Ideal.pow_mem_of_mem _ (h1₀ v hv).1 _ k.succ_pos)
    (fun v hv => SemistableCompatibility.PowerCongruenceSelection.pow_sub_one (h2₀ v hv).1 _)
  set N := N₀ ^ (k + 1) with hNdef
  have hN0 : N ≠ 0 := pow_ne_zero _ hN₀0
  have hUs : ∀ P (hP : P.IsMaximal), primeUnder₂ P hP ∈ S₁ ↔ P ∈ U := fun P hP => by
    rw [hUf.mem_toFinset]
    refine ⟨fun ⟨P', hP', e⟩ => ?_, fun h => ⟨P, h, rfl⟩⟩
    have := (hU.max P' hP').isPrime
    have := hP.isPrime
    obtain ⟨g, hg, hgP⟩ := CharactersWithLocalConditions.trans_primes M P' P e
    rw [hgP]; exact hU.inv P' hP' g hg
  obtain ⟨P₀, hP₀U, -⟩ := hex
  obtain ⟨hN₀, hy₀⟩ := h1 _ ((hUs P₀ (hU.max P₀ hP₀U)).2 hP₀U)
  have hy0 : y ≠ 0 := fun e => hy₀ (e ▸ Ideal.zero_mem _)
  have hr0 : y - 1728 * N ≠ 0 := fun e => hy₀ (by
    rw [show y = y - 1728 * N + 1728 * N by ring, e, zero_add]; exact Ideal.mul_mem_left _ _ hN₀)
  have ne : ∀ x : 𝓞 M, x ≠ 0 → ιF M x ≠ 0 := fun x hx e => hx (inj_ιF (e.trans (map_zero _).symm))
  have hΔ : ((curveOfJInvariantRatio y N).map (ιF M)).Δ = ιF M N * ιF M y ^ 2 * ιF M (y - 1728 * N) ^ 9 := by
    rw [map_Δ, crvV_discriminant_eq]; simp only [map_mul, map_pow]
  have hc₄ : ((curveOfJInvariantRatio y N).map (ιF M)).c₄ = ιF M (y - 1728 * N) ^ 3 * ιF M y := by
    rw [map_c₄, crvV_c4_eq]; simp only [map_mul, map_pow]
  have hj : ((curveOfJInvariantRatio y N).map (ιF M)).c₄ ^ 3 / ((curveOfJInvariantRatio y N).map (ιF M)).Δ = ιF M y / ιF M N := by
    rw [hc₄, hΔ, div_eq_div_iff (mul_ne_zero (mul_ne_zero (ne _ hN0) (pow_ne_zero _ (ne _ hy0)))
      (pow_ne_zero _ (ne _ hr0))) (ne _ hN0)]
    ring
  have hB : ∀ P ∈ U, (p : Zb) ∈ P → HasLargeJInvariantAt p D ((curveOfJInvariantRatio y N).map (ιF M)) P := by
    intro P hPU _ φ hφ
    have hPm := hU.max P hPU
    have hv1 := (hUs P hPm).2 hPU
    have hyP := (h1 _ hv1).2
    have hN₀P : N₀ ∈ P.under (𝓞 M) := (h1₀ _ hv1).1
    have hy1 : ‖φ (ιF M y)‖ = 1 :=
      le_antisymm (DefiniteUnitaryGroup.int_norm φ (algebraMap (𝓞 M) Zb y)) (not_lt.1 fun h => hyP (Ideal.mem_comap.2 ((hφ _).2 h)))
    have hN₀1 : ‖φ (ιF M N₀)‖ < 1 := (hφ (algebraMap (𝓞 M) Zb N₀)).1 (Ideal.mem_comap.1 hN₀P)
    have hNle : ‖φ (ιF M N)‖ ≤ ρ ^ k := by
      rw [hNdef, map_pow, map_pow, norm_pow]
      calc ‖φ (ιF M N₀)‖ ^ (k + 1) ≤ ρ ^ (k + 1) := pow_le_pow_left₀ (norm_nonneg _) (hρ φ hN₀1) _
        _ ≤ ρ ^ k := pow_le_pow_of_le_one hρ0 hρ1.le k.le_succ
    have hNpos : 0 < ‖φ (ιF M N)‖ := norm_pos_iff.2 ((map_ne_zero φ).2 (ne _ hN0))
    show D < ‖φ (((curveOfJInvariantRatio y N).map (ιF M)).c₄ ^ 3 / ((curveOfJInvariantRatio y N).map (ιF M)).Δ)‖
    rw [hj, map_div₀, norm_div, hy1, lt_div_iff₀ hNpos]
    have h4 : ‖φ (ιF M N)‖ < 1 / (|D| + 1) := hNle.trans_lt hk
    rw [lt_div_iff₀ (by positivity)] at h4
    nlinarith [mul_le_mul_of_nonneg_right (le_abs_self D) hNpos.le]
  refine ⟨(curveOfJInvariantRatio y N).map (ιF M), ⟨⟨inferInstance, ιF_mem _, ιF_mem _, ιF_mem _, ιF_mem _, ιF_mem _, ?_⟩, ?_, ?_,
    fun P hP hpP φ hφ => (le_max_right _ _).trans_lt (hB P hP hpP φ hφ)⟩,
    fun P hP hpP φ hφ => (le_max_left _ _).trans_lt (hB P hP hpP φ hφ)⟩
  · rw [hΔ]
    exact mul_ne_zero (mul_ne_zero (ne _ hN0) (pow_ne_zero _ (ne _ hy0))) (pow_ne_zero _ (ne _ hr0))
  · intro P hP
    constructor
    · intro hnot
      by_contra hPU
      refine hnot fun O hO => ?_
      rw [hj]
      by_cases hN : N ∈ P.under (𝓞 M)
      · have hs : s ∉ P.under (𝓞 M) := h3 _ (fun h => hPU ((hUs P hP).1 h)) hN
        have hs0 : s ≠ 0 := fun e => hs (e ▸ Ideal.zero_mem _)
        have e : ιF M y / ιF M N = ιF M t / ιF M s := by
          rw [div_eq_div_iff (ne _ hN0) (ne _ hs0), ← map_mul, ← map_mul, mul_comm, hst, mul_comm]
        rw [e]; exact div_mem hO t hs
      · exact div_mem hO y hN
    · intro hPU hint
      obtain ⟨O, hO⟩ := EllipticTateModule.LocalGoodReductionComparison.exO P hP
      have := hint O hO
      rw [hj] at this
      obtain ⟨a, b⟩ := h1 _ ((hUs P hP).2 hPU)
      exact div_not_mem hO b a hN0 this
  · intro P hP hpP hPU
    have hv1 : primeUnder₂ P hP ∉ S₁ := fun h => hPU ((hUs P hP).1 h)
    have hpv : (p : 𝓞 M) ∈ P.under (𝓞 M) := by
      rw [Ideal.under, Ideal.mem_comap, map_natCast]; exact hpP
    have hv2 : primeUnder₂ P hP ∈ S₂ := Finset.mem_filter.2
      ⟨(DeRhamReciprocity.N.CurveWithPrescribedPoles.PrimePowerChineseRemainder.fin_N hp0).mem_toFinset.2 hpv, fun h => hv1 (hUf.mem_toFinset.2 h)⟩
    obtain ⟨hN1, hyc⟩ := h2 _ hv2
    obtain ⟨o0, o1, o2⟩ := hc (primeUnder₂ P hP) hpv
    haveI : (P.under (𝓞 M)).IsMaximal := Ideal.IsMaximal.under _ P
    letI := Ideal.Quotient.field (P.under (𝓞 M))
    have eN : Ideal.Quotient.mk (P.under (𝓞 M)) N = 1 := by
      rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk _), ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
      exact hN1
    have o0' : Ideal.Quotient.mk (P.under (𝓞 M)) (c (primeUnder₂ P hP)) ≠ 0 := o0
    have o1' : Ideal.Quotient.mk (P.under (𝓞 M)) (c (primeUnder₂ P hP)) ≠ 1728 := o1
    have ey : Ideal.Quotient.mk (P.under (𝓞 M)) y = Ideal.Quotient.mk (P.under (𝓞 M)) (c (primeUnder₂ P hP)) := by
      rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]; exact hyc
    have eV : (curveOfJInvariantRatio y N).map (Ideal.Quotient.mk (P.under (𝓞 M))) =
        ofJNe0Or1728 (Ideal.Quotient.mk (P.under (𝓞 M)) (c (primeUnder₂ P hP))) := by
      rw [crvV_map_ringHom, eN, ey, crvV_one_eq_ofJNe0Or1728]
    have hΔ' : (curveOfJInvariantRatio y N).Δ ∉ P.under (𝓞 M) := fun h => by
      rw [← Ideal.Quotient.eq_zero_iff_mem, ← map_Δ, eV, ofJNe0Or1728_Δ] at h
      exact mul_ne_zero (pow_ne_zero _ o0') (pow_ne_zero _ (sub_ne_zero.2 o1')) h
    have G := DeRhamReciprocity.F.GoodMultiplicativeReduction.good (curveOfJInvariantRatio y N) P hP hΔ' (𝓞 M ⧸ P.under (𝓞 M)) (Ideal.Quotient.mk _)
      Ideal.Quotient.mk_surjective (Ideal.mk_ker)
    rw [eV] at G
    exact ⟨_, G, o2⟩

end SemistableCompatibility.I

end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField

noncomputable section
namespace SemistableCompatibility.I
namespace StableLineCharacter
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.N DeRhamReciprocity.F

structure StableLineInCohomology (p : ℕ) [Fact p.Prime] (M : Fld) [NumberField M] (U : Set (Ideal Zb)) (W : WeierstrassCurve Qb)
    (e : ℕ → Fin 2 → EllipticTateModule.Pt W) (ρ : Rep 2 ℤ_[p]) (v : Fin 2 → Ql p) (χ : G → (Ql p)ˣ) : Prop where
  fd : Fd M
  plc : IsStableFinitePlaceSet M U
  ne : ∃ P ∈ U, (p : Zb) ∉ P
  curveCondition : IsMultiplicativeOrdinaryCurve p M U W
  tate : EllipticTateModule.Tate M W e ρ
  nz : v ≠ 0
  eig : ∀ g ∈ Gal M, (gen (EllipticTateModule.du ρ) g).val *ᵥ v = (χ g : Ql p) • v

def StableLineCharacterIsDeRham : Prop := ∀ (p : ℕ) [Fact p.Prime] (M : Fld) [NumberField M] (U : Set (Ideal Zb))
  (W : WeierstrassCurve Qb) (e : ℕ → Fin 2 → EllipticTateModule.Pt W) (ρ : Rep 2 ℤ_[p]) (v : Fin 2 → Ql p) (χ : G → (Ql p)ˣ),
  StableLineInCohomology p M U W e ρ v χ → ∃ μ : RegularReciprocity.HTw p, RegularReciprocity.Geo .dR M μ (RegularReciprocity.chRep χ)

def ExistsGoodPlaceElement : Prop := T.EllipticPureOffP → ∀ (p : ℕ) [Fact p.Prime] (M : Fld) [NumberField M] (U : Set (Ideal Zb))
  (W : WeierstrassCurve Qb) (e : ℕ → Fin 2 → EllipticTateModule.Pt W) (ρ : Rep 2 ℤ_[p]) (v : Fin 2 → Ql p) (χ : G → (Ql p)ˣ),
  StableLineInCohomology p M U W e ρ v χ → ∀ (ι : Ql p ≃+* ℂ) (N : Fld), FiniteDimensional ℚ N → M ≤ N →
    ∃ c, RegularReciprocity.St.IsComplexConjugationElement c ∧ ∃ g ∈ Gal N, ∃ Q : ℝ, 1 < Q ∧ ‖ι (eps p g)‖ = Q ∧
      ‖ι (χ g : Ql p)‖ ^ 2 = Q⁻¹ ∧ ‖ι (χ (c * g * c) : Ql p)‖ ^ 2 = Q⁻¹

def ExistsMultiplicativePlaceElement : Prop := T.EllipticPureOffP → ∀ (p : ℕ) [Fact p.Prime] (M : Fld) [NumberField M] (U : Set (Ideal Zb))
  (W : WeierstrassCurve Qb) (e : ℕ → Fin 2 → EllipticTateModule.Pt W) (ρ : Rep 2 ℤ_[p]) (v : Fin 2 → Ql p) (χ : G → (Ql p)ˣ),
  StableLineInCohomology p M U W e ρ v χ → ∀ (ι : Ql p ≃+* ℂ) (N : Fld), FiniteDimensional ℚ N → M ≤ N →
    ∃ c, RegularReciprocity.St.IsComplexConjugationElement c ∧ ∃ g ∈ Gal N, ∃ Q : ℝ, 1 < Q ∧ ‖ι (eps p g)‖ = Q ∧
      ‖ι (χ g : Ql p)‖ ^ 2 = 1 ∧ (‖ι (χ (c * g * c) : Ql p)‖ ^ 2 = 1 ∨ ‖ι (χ (c * g * c) : Ql p)‖ ^ 2 = Q⁻¹)

end StableLineCharacter
end SemistableCompatibility.I
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace SemistableCompatibility.I
open PadicHodge SemistableCompatibility.I.KummerCocycleJordanBlock

theorem mulZ_at {p : ℕ} [Fact p.Prime] (hK : T.KummerExtensionSemistable) (hL : PadicHodge.T.HodgeTateDeRhamProperties p) (hN : SemistableCompatibility.T.SemistableRepLaws p)
    (hW : SemistableCompatibility.T.WeilDeligneLaws p) {C : ℝ} (hC : TUb p C) {M : Fld} {W : WeierstrassCurve Qb} {e} {ρ : Rep 2 ℤ_[p]}
    {P : Ideal Zb} (hO : EllipticTateModule.IsEllipticCurveOver M W) (hρ : EllipticTateModule.Tate M W e ρ) (hB : HasLargeJInvariantAt p C W P) (j : Qb →+* Ql p)
    (hj : PadicHodge.Ind j P) :
    ∃ H : Subgroup (PadicHodge.Γ p), H ≤ PadicHodge.localGaloisComap j M P ∧ IsOpen (H : Set (PadicHodge.Γ p)) ∧ PadicHodge.SSt H (PadicHodge.localPullbackRep j (EllipticTateModule.du ρ)) ∧
      PadicHodge.DeR H (PadicHodge.localPullbackRep j (EllipticTateModule.du ρ)) ∧ (∀ γ, PadicHodge.HasHT H (PadicHodge.localPullbackRep j (EllipticTateModule.du ρ)) γ {0, 1}) ∧
      ∀ H' : Subgroup (PadicHodge.Γ p), H' ≤ H → IsOpen (H' : Set (PadicHodge.Γ p)) → TyL (jordanBlock₂ 2) H' (PadicHodge.localPullbackRep j (EllipticTateModule.du ρ)) := by
  obtain ⟨H, q, ζ, X, c, hHo, -, hq0, hq1, hqf, hqp, hζ, hX⟩ := hC M W e ρ j hO hρ (hB j hj)
  set Xq : GL (Fin 2) (Qp p) := Matrix.GeneralLinearGroup.map (zq p) X
  set κ : LRep p 2 := fun γ => Xq * rq j ρ γ * Xq⁻¹ with hκd
  have hLo := rep_loc hO hρ hj
  have hτ : IsRepL (H ⊓ localGaloisComap j M P) (localPullbackRep j (EllipticTateModule.du ρ)) := rep_inf hHo hLo
  have hR : IsRepL (H ⊓ localGaloisComap j M P) (rq j ρ) := PadicHodge.W.rep_dual (fun g _ => rq_eq_transpose_inv_pullL_du j ρ g) hτ
  have hκ : IsRepL (H ⊓ localGaloisComap j M P) κ := rep_conj Xq (fun g _ => rfl) hR
  obtain ⟨hS, hD, hHT, hTy⟩ := hK p (H ⊓ localGaloisComap j M P) κ q ζ c hτ.1 hκ hq0 hq1 (fun γ hγ => hqf γ hγ.1) hqp hζ
    (fun γ hγ => conj_rq_val_eq_kummer_matrix j ρ X (c γ) γ (hX γ hγ.1).1) (fun γ hγ => (hX γ hγ.1).2)
  have tr := fun (K : Subgroup (Γ p)) (hK : IsOpen (K : Set (Γ p))) =>
    hL.res 2 K K κ (rq j ρ) Xq⁻¹ 1 hK (fun g hg => by simpa using hg)
      (fun g _ => by simp only [hκd, inv_one, one_mul, mul_one]; group)
  have ed : ∀ g ∈ H ⊓ localGaloisComap j M P, (localPullbackRep j (EllipticTateModule.du ρ) g).val = (rq j ρ g)⁻¹.valᵀ := fun g _ => pullL_du_eq_transpose_inv_rq j ρ g
  have t0 := tr _ hτ.1
  have hRH := t0.2.2.2.1 (hL.hodgeTateOfDeRham 2 _ κ hD)
  have hdu := (hL.dual 2 _ (rq j ρ) _ ed).2.2 hRH.1
  refine ⟨H ⊓ localGaloisComap j M P, inf_le_right, hτ.1, hN.dual 2 _ (rq j ρ) _ ed (t0.2.1 hS),
    (hL.dual 2 _ (rq j ρ) _ ed).2.1 (t0.2.2.1 hD), fun γ => ?_, fun H' hle hH' => ?_⟩
  · have := hdu.2 γ _ ((hRH.2 γ _).1 (by simpa using hHT (γ * 1)))
    simpa using this
  · obtain ⟨r, hr⟩ := hTy H' hle hH'
    have h1 := (tr H' hH').2.2.2.2 r _ hr
    exact RankTwoMonodromyRestriction.tyL_jordanBlock_of_isWD_ne_zero hW (hW.dual 2 H' (rq j ρ) _ _ _ (fun g _ => pullL_du_eq_transpose_inv_rq j ρ g) h1) neg_transpose_jordanBlock_two_ne_zero

theorem mulZpC_of : T.TateCurveMonodromyLargeJOfInputs := fun hT hK hL hN hW p _ =>
  ⟨tateUniformizationConstant p, fun _ _ _ _ _ hO hρ _ _ hB j hj => mulZ_at hK (hL p) (hN p) (hW p) (tateUniformizationConstant_spec hT p) hO hρ hB j hj⟩

end SemistableCompatibility.I
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace SemistableCompatibility
namespace TateCurveLocalLift
open DeRhamReciprocity DeRhamReciprocity.N SemistableCompatibility.I PadicTraceDetConjugation LocalConditionCongr

variable {p : ℕ} [Fact p.Prime]

theorem two_sub {H : Subgroup (PadicHodge.Γ p)} (ψ ε : PadicHodge.Γ p → Ql p) (hψ : ∀ a ∈ H, ∀ b ∈ H, ψ (a * b) = ψ a * ψ b)
    (hε : ∀ a b, ε (a * b) = ε a * ε b) (h : ∀ γ ∈ H, ψ γ = 1 ∨ ψ γ * ε γ = 1) :
    (∀ γ ∈ H, ψ γ = 1) ∨ ∀ γ ∈ H, ψ γ * ε γ = 1 := by
  by_contra hc
  push Not at hc
  obtain ⟨⟨a, ha, hna⟩, ⟨b, hb, hnb⟩⟩ := hc
  have ha' := (h a ha).resolve_left hna
  have hb' := (h b hb).resolve_right hnb
  rcases h (a * b) (mul_mem ha hb) with e | e
  · rw [hψ a ha b hb, hb', mul_one] at e
    exact hna e
  · rw [hψ a ha b hb, hε] at e
    apply hnb
    linear_combination e - ψ b * ε b * ha'

theorem lift_loc {K H' : Subgroup (PadicHodge.Γ p)} {τ : PadicHodge.LRep p 1} (hK : PadicHodge.IsRepL K τ) (hle : H' ≤ K)
    (ho : IsOpen (H' : Set (PadicHodge.Γ p))) {m0 : Multiset ℤ} (hd : PadicHodge.DeR H' τ) (hh : PadicHodge.HasHT H' τ 1 m0) :
    PadicHodge.DeR K τ ∧ PadicHodge.HasHT K τ 1 m0 := by
  have hdK : PadicHodge.DeR K τ := ((PadicHodge.local_admissibility_laws p).desc 1 K H' τ hle hK).1 hd
  have hht : PadicHodge.IsHodgeTateLocal K τ := (PadicHodge.local_admissibility_laws p).hodgeTateOfDeRham 1 K τ hdK
  have := ((PadicHodge.local_admissibility_laws p).res 1 K H' τ τ 1 1 ho (fun g hg => by simpa using hle hg)
    (fun g _ => by simp)).2.2.2.1 hht
  refine ⟨hdK, ?_⟩
  have e := (this.2 1 m0).2 hh
  rwa [one_mul] at e

theorem padicIntToClosure_ez_res_eq_epsL (γ : PadicHodge.Γ p) (j : Qb →+* Ql p) : padicIntToClosure p (EllipticTateModule.ez p (PadicHodge.res j γ) : ℤ_[p]) = (PadicHodge.epsL γ : Ql p) := by
  rw [← PadicHodge.eps_res j γ]
  rfl

variable {M : Fld} [NumberField M] {U : Set (Ideal Zb)} {W : WeierstrassCurve Qb} {e : ℕ → Fin 2 → EllipticTateModule.Pt W}
  {ρ : Rep 2 ℤ_[p]} {v : Fin 2 → Ql p} {χ : G → (Ql p)ˣ}

theorem tateLoc (hT : DeRhamReciprocity.N.TateModuleIsKummerExtension) (hl : StableLineCharacter.StableLineInCohomology p M U W e ρ v χ) (r : Rep 1 (Ol p)) (hr : IsRep (Gal M) r)
    (hre : ∀ g ∈ Gal M, gen r g = RegularReciprocity.chRep χ g) (P : Ideal Zb) (hp : (p : Zb) ∈ P) (hPU : P ∈ U)
    (j : Qb →+* Ql p) (hj : PadicHodge.Ind j P) :
    PadicHodge.DeR (PadicHodge.localGaloisComap j M P) (PadicHodge.localPullbackRep j r) ∧ ∃ m : Multiset ℤ, PadicHodge.HasHT (PadicHodge.localGaloisComap j M P) (PadicHodge.localPullbackRep j r) 1 m ∧
      m.card = 1 := by
  obtain ⟨H, q, ζ, X, c, hHo, -, -, -, -, -, -, hB⟩ :=
    tateUniformizationConstant_spec hT p M W e ρ j hl.curveCondition.ovr hl.tate (hl.curveCondition.big P hPU hp j hj)
  have hK : PadicHodge.IsRepL (PadicHodge.localGaloisComap j M P) (PadicHodge.localPullbackRep j r) :=
    LarsenPink.isRepL hj ⟨fun a ha b hb => hr.1 a ha.2 b hb.2, hr.2.mono fun _ h => h.2⟩
  have hHo' : IsOpen ((H ⊓ PadicHodge.localGaloisComap j M P : Subgroup (PadicHodge.Γ p)) : Set (PadicHodge.Γ p)) := by
    rw [Subgroup.coe_inf]; exact hHo.inter hK.1
  have hpull : ∀ γ ∈ PadicHodge.localGaloisComap j M P, PadicHodge.localPullbackRep j r γ = RegularReciprocity.chRep χ (PadicHodge.res j γ) := fun γ hγ => hre _ hγ.2
  have h00 : ∀ g, (RegularReciprocity.chRep χ g).val 0 0 = χ g := fun g => by simp [RegularReciprocity.chRep]
  have hmul : ∀ a ∈ Gal M, ∀ b ∈ Gal M, (χ (a * b) : Ql p) = χ a * χ b := fun a ha b hb => by
    have e1 : gen r (a * b) = gen r a * gen r b := by simp only [gen, hr.1 a ha b hb, map_mul]
    rw [hre _ (mul_mem ha hb), hre a ha, hre b hb] at e1
    have e2 := congrArg (fun A : GL (Fin 1) (Ql p) => A.val 0 0) e1
    simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_one, h00] at e2
    exact e2
  have hroot : ∀ γ ∈ H ⊓ PadicHodge.localGaloisComap j M P, (χ (PadicHodge.res j γ) : Ql p) = 1 ∨
      (χ (PadicHodge.res j γ) : Ql p) * (PadicHodge.epsL γ : Ql p) = 1 := fun γ hγ => by
    have := root_tri (hB γ hγ.1).1 hl.nz (hl.eig _ hγ.2.2)
    rwa [padicIntToClosure_ez_res_eq_epsL] at this
  rcases two_sub (H := H ⊓ PadicHodge.localGaloisComap j M P) (fun γ => (χ (PadicHodge.res j γ) : Ql p)) (fun γ => (PadicHodge.epsL γ : Ql p))
    (fun a ha b hb => by simp only [map_mul, hmul _ ha.2.2 _ hb.2.2])
    (fun a b => by simp only [PadicHodge.cyclotomicCharacter_map_mul, Units.val_mul]) hroot with h1 | h2
  · have e : ∀ g ∈ H ⊓ PadicHodge.localGaloisComap j M P, (1 : PadicHodge.LRep p 1) g = PadicHodge.localPullbackRep j r g := fun g hg => by
      rw [hpull g hg.2]
      ext i k
      simp [RegularReciprocity.chRep, h1 g hg]
    have ht := (PadicHodge.local_admissibility_laws p).triv 1 _ hHo'
    obtain ⟨hd, hh⟩ := lift_loc hK inf_le_right hHo' (deRham_congr₂ e ((PadicHodge.local_admissibility_laws p).cris_dR 1 _ _ ht.1))
      (hasHodgeTateWeights_congr e (ht.2 1))
    exact ⟨hd, _, hh, by simp⟩
  · have e : ∀ g ∈ H ⊓ PadicHodge.localGaloisComap j M P, (PadicHodge.localPullbackRep j r g).val =
        ((PadicHodge.epsL g ^ (-1 : ℤ) : (PadicHodge.Qp p)ˣ) : PadicHodge.Qp p) • ((1 : PadicHodge.LRep p 1) g).val := fun g hg => by
      rw [hpull g hg.2]
      have e3 : (χ (PadicHodge.res j g) : Ql p) = ((PadicHodge.epsL g : Ql p))⁻¹ := eq_inv_of_mul_eq_one_left (h2 g hg)
      ext i k
      fin_cases i; fin_cases k; simp [RegularReciprocity.chRep, e3]
    have ht := (PadicHodge.local_admissibility_laws p).triv 1 _ hHo'
    have htw := (PadicHodge.local_admissibility_laws p).twist 1 _ 1 (PadicHodge.localPullbackRep j r) (-1) e
    obtain ⟨hd, hh⟩ := lift_loc hK inf_le_right hHo' (htw.2.2.1 ((PadicHodge.local_admissibility_laws p).cris_dR 1 _ _ ht.1))
      (PadicHodge.hasHT_of_epsL_zpow_twist (PadicHodge.local_admissibility_laws p) (-1) e (ht.2 1))
    exact ⟨hd, _, hh, by simp⟩

end TateCurveLocalLift
end SemistableCompatibility
end
end
section

open scoped Matrix
open PadicHodge PadicHodge.Z BreuilKisin Polynomial

namespace SemistableCompatibility.I
noncomputable section
def KummerPeriodExists : Prop := ∀ (p : ℕ) [Fact p.Prime] (H : Subgroup (Γ p)) (q ζ : ℕ → Qp p) (c : Γ p → ℤ_[p]),
  IsOpen (H : Set (Γ p)) → q 0 ≠ 0 → ‖q 0‖ < 1 → (∀ γ ∈ H, γ (q 0) = q 0) →
  (∀ n, q (n + 1) ^ p = q n) → (∀ n, IsPrimitiveRoot (ζ n) (p ^ n) ∧ ζ (n + 1) ^ p = ζ n) →
  (∀ γ ∈ H, ∀ n, γ (q n) = ζ n ^ (c γ).appr n * q n) →
  ∃ (r : ℚ_[p]) (y : BmaxPlusWithCoefficients p ℤ_[p]), r ≠ 0 ∧ ∀ g ∈ H,
    gB ℤ_[p] g y + BreuilKisin.GaloisInvariantsOfPeriods.qA ℤ_[p] r * logKummerCocycle ℤ_[p] g = y + W.zB p ℤ_[p] (c g) * tB p ℤ_[p]
end
end SemistableCompatibility.I

namespace SemistableCompatibility.KummerExtensionCharacter
noncomputable section
variable {p : ℕ} [Fact p.Prime]
def cyclotomicCharUnit (g : Γ p) : ℤ_[p]ˣ := cyclotomicCharacter (Qp p) p g.toRingEquiv
theorem cyclotomicCharUnit_val (g : Γ p) : (cyclotomicCharUnit g : ℤ_[p]) = chi g := rfl
def inverseCyclotomicTwistMatrix (c : Γ p → ℤ_[p]) (g : Γ p) : Matrix (Fin 2) (Fin 2) ℤ_[p] :=
  !![1, c g * ((cyclotomicCharUnit g)⁻¹ : ℤ_[p]ˣ); 0, ((cyclotomicCharUnit g)⁻¹ : ℤ_[p]ˣ)]
theorem isUnit_det_inverseCyclotomicTwistMatrix (c : Γ p → ℤ_[p]) (g : Γ p) : IsUnit (inverseCyclotomicTwistMatrix c g).det := by
  rw [inverseCyclotomicTwistMatrix, Matrix.det_fin_two_of]; simp
def inverseCyclotomicTwistGL (c : Γ p → ℤ_[p]) (g : Γ p) : GL (Fin 2) ℤ_[p] := Matrix.nonsingInvUnit _ (isUnit_det_inverseCyclotomicTwistMatrix c g)
theorem inverseCyclotomicTwistGL_val (c : Γ p → ℤ_[p]) (g : Γ p) : (inverseCyclotomicTwistGL c g).val = inverseCyclotomicTwistMatrix c g := rfl
end
end SemistableCompatibility.KummerExtensionCharacter
end
section

open scoped Matrix
open PadicHodge PadicHodge.Z BreuilKisin BreuilKisin.GaloisInvariantsOfPeriods Polynomial

namespace SemistableCompatibility.KummerPeriodMatrix
noncomputable section
variable {p : ℕ} [Fact p.Prime] (A : Type) [CommRing A] [Algebra ℤ_[p] A]
open SemistableCompatibility.KummerExtensionCharacter
def linearSemistablePeriod (r : ℚ_[p]) (y : B0 p) : SemistablePeriodRing₂ p A := C (qA A r) * X + C (periodRingBaseChange₂ A y)
def matP (r : ℚ_[p]) (y : B0 p) : Matrix (Fin 2) (Fin 2) (SemistablePeriodRing₂ p A) := !![1, -linearSemistablePeriod A r y; 0, tSp p A]
def triangularPeriodMatrix (r : ℚ_[p]) (y : B0 p) : Matrix (Fin 2) (Fin 2) (SemistablePeriodRing₂ p A) := !![tSp p A, linearSemistablePeriod A r y; 0, 1]
def nilpotentMonodromyMatrix (r : ℚ_[p]) : Matrix (Fin 2) (Fin 2) (BmaxPlusWithCoefficients p A) := !![0, qA A r; 0, 0]
def inverseCyclotomicTwistOver (c : Γ p → ℤ_[p]) (g : Γ p) : GL (Fin 2) A := Matrix.GeneralLinearGroup.map (algebraMap ℤ_[p] A) (inverseCyclotomicTwistGL c g)

theorem periodMatrix_mul_eq_t_smul_one (r : ℚ_[p]) (y : B0 p) : matP A r y * triangularPeriodMatrix A r y = tSp p A ^ 1 • (1 : Matrix (Fin 2) (Fin 2) _) := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [matP, triangularPeriodMatrix, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

theorem derivative_matP_eq_neg_mul_nilpotentMonodromyMatrix (r : ℚ_[p]) (y : B0 p) : (matP A r y).map (fun f => derivative f) = -(matP A r y * (nilpotentMonodromyMatrix A r).map C) := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [matP, nilpotentMonodromyMatrix, linearSemistablePeriod, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

theorem jB_qA_padicInt_eq_qA (r : ℚ_[p]) : periodRingBaseChange₂ A (qA ℤ_[p] r) = qA A r := by
  simp only [qA, RingHom.comp_apply]
  rw [mx_B_mx_B_eq_comp]
  congr 2

section inv
variable {A}
theorem per_g {r : ℚ_[p]} {y : B0 p} {g : Γ p} {a : ℤ_[p]}
    (hg : gB ℤ_[p] g y + qA ℤ_[p] r * logKummerCocycle ℤ_[p] g = y + W.zB p ℤ_[p] a * tB p ℤ_[p]) :
    galoisActionPolynomial A g (linearSemistablePeriod A r y) = linearSemistablePeriod A r y + C (W.zB p A a * tB p A) := by
  have h1 : gB A g (periodRingBaseChange₂ A y) = periodRingBaseChange₂ A y + W.zB p A a * tB p A - qA A r * logKummerCocycle A g := by
    have := congrArg (periodRingBaseChange₂ A) hg
    rw [map_add, map_add, map_mul, map_mul, baseChange_padicInt_scalar, coeffMap_period_t, jB_qA_padicInt_eq_qA, (SemistableCompatibility.A.logCocycleLaws_holds p).map ℤ_[p] A, coeffMap_galois_comm] at this
    linear_combination this
  simp only [linearSemistablePeriod, galoisActionPolynomial, coe_eval₂RingHom, eval₂_add, eval₂_mul, eval₂_C, eval₂_X, RingHom.comp_apply, gB_qA_eq, h1]
  simp only [map_add, map_sub, map_mul]
  ring

theorem tau_map (c : Γ p → ℤ_[p]) (g : Γ p) : (inverseCyclotomicTwistOver A c g).val.map (coeffToPolynomialPeriods p A) =
    (inverseCyclotomicTwistMatrix c g).map (C.comp (W.zB p A)) := by
  refine Matrix.ext fun i j => ?_
  rw [Matrix.map_apply, Matrix.map_apply, show (inverseCyclotomicTwistOver A c g).val i j = algebraMap ℤ_[p] A (inverseCyclotomicTwistMatrix c g i j) from
    Matrix.GeneralLinearGroup.map_apply _ i j _]
  exact congrArg C (aB_alg _)

theorem P_map {r : ℚ_[p]} {y : B0 p} {g : Γ p} {a : ℤ_[p]}
    (hg : gB ℤ_[p] g y + qA ℤ_[p] r * logKummerCocycle ℤ_[p] g = y + W.zB p ℤ_[p] a * tB p ℤ_[p]) :
    (matP A r y).map (galoisActionPolynomial A g) = !![1, -(linearSemistablePeriod A r y + C (W.zB p A a) * C (tB p A)); 0,
      C (W.zB p A (chi g)) * C (tB p A)] := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [matP, per_g hg, gSp_C, W.σ_t]

theorem inverseCyclotomicTwistOver_mul_galois_matP {r : ℚ_[p]} {y : B0 p} {g : Γ p} (c : Γ p → ℤ_[p])
    (hg : gB ℤ_[p] g y + qA ℤ_[p] r * logKummerCocycle ℤ_[p] g = y + W.zB p ℤ_[p] (c g) * tB p ℤ_[p]) :
    (inverseCyclotomicTwistOver A c g).val.map (coeffToPolynomialPeriods p A) * (matP A r y).map (galoisActionPolynomial A g) = matP A r y := by
  have hC : C (W.zB p A ((cyclotomicCharUnit g)⁻¹ : ℤ_[p]ˣ)) * C (W.zB p A (chi g)) = 1 := by
    rw [← C_mul, ← map_mul, ← cyclotomicCharUnit_val, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one, C_1]
  rw [tau_map, P_map hg]
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [matP, inverseCyclotomicTwistMatrix, Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply]
  · linear_combination (C (W.zB p A (c g)) * C (tB p A)) * hC
  · linear_combination C (tB p A) * hC
end inv

theorem isUnit_qA_of_ne_zero {r : ℚ_[p]} (hr : r ≠ 0) : IsUnit (qA A r) :=
  IsUnit.of_mul_eq_one (qA A r⁻¹) (by rw [← map_mul, mul_inv_cancel₀ hr, map_one])

theorem monodromyMatrix_type_jordanBlock_two {r : ℚ_[p]} (hr : r ≠ 0) : TyN (jordanBlock₂ 2) (nilpotentMonodromyMatrix A r) := by
  refine ⟨Matrix.nonsingInvUnit (Matrix.diagonal ![qA A r, 1]) (by simpa using isUnit_qA_of_ne_zero A hr), ?_⟩
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [nilpotentMonodromyMatrix, jordanBlock₂, Matrix.mul_apply, Fin.sum_univ_two, Matrix.nonsingInvUnit]
end
end SemistableCompatibility.KummerPeriodMatrix
end
section

open scoped Matrix
open PadicHodge PadicHodge.Z BreuilKisin BreuilKisin.GaloisInvariantsOfPeriods Polynomial

namespace SemistableCompatibility.KummerSemistableType
noncomputable section
variable {p : ℕ} [Fact p.Prime]
open SemistableCompatibility.KummerExtensionCharacter SemistableCompatibility.KummerPeriodMatrix

theorem fdBot : FiniteDimensional ℚ_[p] (⊥ : PadicCoeffField p) := inferInstance

theorem padicInt_coe_eq_algebraMap (a : ℤ_[p]) : ((a : ℤ_[p]) : Qp p) = algebraMap ℤ_[p] (Qp p) a := by
  rw [IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (Qp p)]; rfl

abbrev inverseCyclotomicTwistIntegral (c : Γ p → ℤ_[p]) : Γ p → GL (Fin 2) (OE (⊥ : PadicCoeffField p)) := inverseCyclotomicTwistOver (OE (⊥ : PadicCoeffField p)) c

theorem toL_inverseCyclotomicTwistIntegral_apply (c : Γ p → ℤ_[p]) (g : Γ p) (i j : Fin 2) :
    (toL (inverseCyclotomicTwistIntegral c) g).val i j = algebraMap ℤ_[p] (Qp p) (inverseCyclotomicTwistMatrix c g i j) := by
  simp only [toL, inverseCyclotomicTwistIntegral, inverseCyclotomicTwistOver]
  erw [Matrix.GeneralLinearGroup.map_apply, Matrix.GeneralLinearGroup.map_apply]
  exact AlgHom.commutes _ _

section rho
variable {H : Subgroup (Γ p)} {ρ : LRep p 2} {c : Γ p → ℤ_[p]}
theorem rho_tw (hρv : ∀ γ ∈ H, (ρ γ).val = !![((epsL γ : (Qp p)ˣ) : Qp p), (c γ : Qp p); 0, 1]) :
    ∀ g ∈ H, (ρ g).val = ((epsL g ^ (1 : ℤ) : (Qp p)ˣ) : Qp p) • (toL (inverseCyclotomicTwistIntegral c) g).val := by
  intro g hg
  have hu : algebraMap ℤ_[p] (Qp p) (chi g) * algebraMap ℤ_[p] (Qp p) ((cyclotomicCharUnit g)⁻¹ : ℤ_[p]ˣ) = 1 := by
    rw [← map_mul, ← cyclotomicCharUnit_val, Units.mul_inv, map_one]
  rw [hρv g hg, zpow_one, cyclotomicCharacter_val_eq_algebraMap]
  refine Matrix.ext fun i j => ?_
  rw [Matrix.smul_apply, toL_inverseCyclotomicTwistIntegral_apply]
  have hne : algebraMap ℤ_[p] (Qp p) (cyclotomicCharUnit g : ℤ_[p]) ≠ 0 := left_ne_zero_of_mul_eq_one hu
  fin_cases i <;> fin_cases j <;> simp [inverseCyclotomicTwistMatrix, padicInt_coe_eq_algebraMap, ← cyclotomicCharUnit_val] <;> field_simp

theorem tau_eq (hρv : ∀ γ ∈ H, (ρ γ).val = !![((epsL γ : (Qp p)ˣ) : Qp p), (c γ : Qp p); 0, 1]) :
    ∀ g ∈ H, (toL (inverseCyclotomicTwistIntegral c) g).val = (((epsL g)⁻¹ : (Qp p)ˣ) : Qp p) • (ρ g).val := by
  intro g hg
  rw [rho_tw hρv g hg, zpow_one, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]

theorem det_rho (hρv : ∀ γ ∈ H, (ρ γ).val = !![((epsL γ : (Qp p)ˣ) : Qp p), (c γ : Qp p); 0, 1]) :
    ∀ g ∈ H, (ρ g).val.det = (epsL g : Qp p) := by
  intro g hg
  rw [hρv g hg, Matrix.det_fin_two_of]; ring

theorem rep_tau (hρ : IsRepL H ρ)
    (hρv : ∀ γ ∈ H, (ρ γ).val = !![((epsL γ : (Qp p)ˣ) : Qp p), (c γ : Qp p); 0, 1]) :
    IsRepL H (toL (inverseCyclotomicTwistIntegral c)) := by
  refine ⟨hρ.1, fun a ha b hb => Units.ext ?_, ?_⟩
  · rw [Units.val_mul, tau_eq hρv _ (H.mul_mem ha hb), tau_eq hρv a ha, tau_eq hρv b hb, hρ.2.1 a ha b hb,
      Units.val_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, cyclotomicCharacter_map_mul, mul_inv, Units.val_mul, mul_comm]
  · have hd : ContinuousOn (fun g => (ρ g).val.det) H :=
      (continuous_id.matrix_det).comp_continuousOn hρ.2.2
    have : ContinuousOn (fun g => ((ρ g).val.det)⁻¹ • (ρ g).val) H :=
      (hd.inv₀ fun g hg => by rw [det_rho hρv g hg]; exact Units.ne_zero _).smul hρ.2.2
    refine this.congr fun g hg => ?_
    rw [tau_eq hρv g hg]
    simp only [det_rho hρv g hg, Units.val_inv_eq_inv_val]
end rho

section perX
variable {H : Subgroup (Γ p)} {c : Γ p → ℤ_[p]} {r : ℚ_[p]} {y : B0 p}
theorem semistable_tauE_of_period_relation (hrep : IsRepL H (toL (inverseCyclotomicTwistIntegral c)))
    (hK : ∀ g ∈ H, gB ℤ_[p] g y + qA ℤ_[p] r * logKummerCocycle ℤ_[p] g = y + W.zB p ℤ_[p] (c g) * tB p ℤ_[p]) :
    SSt H (toL (inverseCyclotomicTwistIntegral c)) := by
  refine ((SemistableCompatibility.A.sStMax p) 2 ⊥ H (inverseCyclotomicTwistIntegral c) inferInstance hrep).2
    ⟨⊥, le_rfl, matP _ r y, triangularPeriodMatrix _ r y, 1, 0, inferInstance, periodMatrix_mul_eq_t_smul_one _ r y, fun g hg => ?_⟩
  have e : (coeffToPolynomialPeriods p (OE (⊥ : PadicCoeffField p))).comp (inc (le_refl (⊥ : PadicCoeffField p))).toRingHom = coeffToPolynomialPeriods p _ :=
    RingHom.ext fun x => congrArg _ (Subtype.ext rfl)
  rw [e, pow_zero, one_smul]
  exact inverseCyclotomicTwistOver_mul_galois_matP (A := OE (⊥ : PadicCoeffField p)) c (hK g hg)

theorem tyL_jordanBlock_inverseCyclotomicTwistIntegral (hW : T.WeilDeligneOfPeriodMatrix p) (hrep : IsRepL H (toL (inverseCyclotomicTwistIntegral c))) (hr : r ≠ 0)
    (hK : ∀ g ∈ H, gB ℤ_[p] g y + qA ℤ_[p] r * logKummerCocycle ℤ_[p] g = y + W.zB p ℤ_[p] (c g) * tB p ℤ_[p]) :
    TyL (jordanBlock₂ 2) H (toL (inverseCyclotomicTwistIntegral c)) := by
  obtain ⟨R, N₀, hwd, -, -, hty⟩ := hW ⊥ 2 1 H (inverseCyclotomicTwistIntegral c) (matP _ r y) (triangularPeriodMatrix _ r y) (nilpotentMonodromyMatrix _ r) inferInstance hrep
    (fun g hg => inverseCyclotomicTwistOver_mul_galois_matP (A := OE (⊥ : PadicCoeffField p)) c (hK g hg)) (periodMatrix_mul_eq_t_smul_one _ r y) (derivative_matP_eq_neg_mul_nilpotentMonodromyMatrix _ r y)
  have hrk := (hty (jordanBlock₂ 2)).1 (monodromyMatrix_type_jordanBlock_two _ hr)
  have hL := SemistableCompatibility.A.weilDeligneLaws_holds p
  have hnil := (hL.str 2 H _ R N₀ hwd).1
  have hj := hL.jordanForm (Qp p) 2 N₀ ((jordanBlock₂ 2).map (Int.castRingHom _)) hnil
  obtain ⟨Y, hY⟩ := hj.2.1 fun i => by rw [hrk i, (hj.2.2 (jordanBlock₂ 2)).2 i]
  have h2 := hL.conj 2 H _ R N₀ Y⁻¹ hwd
  have e : (Y⁻¹⁻¹ : GL (Fin 2) (Qp p)).val * N₀ * (Y⁻¹ : GL (Fin 2) (Qp p)).val =
      (jordanBlock₂ 2).map (Int.castRingHom (Qp p)) := by
    rw [inv_inv, ← hY, Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
  rw [e] at h2
  exact ⟨_, h2⟩
end perX
end
end SemistableCompatibility.KummerSemistableType
end
section

open scoped Matrix
open PadicHodge PadicHodge.Z BreuilKisin BreuilKisin.GaloisInvariantsOfPeriods Polynomial

namespace SemistableCompatibility.KummerHodgeTateWeights₂
noncomputable section
variable {p : ℕ} [Fact p.Prime]
open SemistableCompatibility.KummerExtensionCharacter SemistableCompatibility.KummerPeriodMatrix SemistableCompatibility.KummerSemistableType DeRhamReciprocity.N.CurveWithPrescribedPoles.RankTwoDualAdjugate

theorem ht_uniq {H : Subgroup (Γ p)} {ρ : LRep p 2} {γ : Γ p} {M M' : Multiset ℤ}
    (h : HasHT H ρ γ M) (h' : HasHT H ρ γ M') : M = M' := by
  ext i; rw [h i, h' i]

theorem keyG (L : PadicHodge.T.HodgeTateDeRhamProperties p) {H : Subgroup (Γ p)} {ρL : LRep p 2} {N : Multiset ℤ} {γ : Γ p}
    (hd : DeR H ρL) (hh : HasHT H ρL γ N) (hb : ∀ a ∈ N, 0 ≤ a ∧ a ≤ 1)
    (hdet : ∀ g ∈ H, (ρL g).val.det * ((epsL g : (Qp p)ˣ) : Qp p) = 1) : N = {0, 1} := by
  have hHT := L.hodgeTateOfDeRham 2 H ρL hd
  obtain ⟨N', hc, hN'⟩ := hHT.2 γ
  have hNN : N = N' := ht_uniq hh hN'
  let ρ' : LRep p 2 := fun g => quarterTurnGL (Qp p) * ρL (1⁻¹ * g * 1) * (quarterTurnGL (Qp p))⁻¹
  have hr := (L.res 2 H H ρL ρ' (quarterTurnGL (Qp p)) 1 hHT.1.1 (by intro g hg; simpa using hg)
    (fun g _ => rfl)).2.2.2.1 hHT
  have h' : HasHT H ρ' γ N := (hr.2 γ N).1 (by simpa using hh)
  let τ : LRep p 2 := fun g => ⟨((ρL g)⁻¹.val)ᵀ, (ρL g).valᵀ,
    by rw [← Matrix.transpose_mul]; simp, by rw [← Matrix.transpose_mul]; simp⟩
  have hdu := ((L.dual 2 H ρL τ (fun g _ => rfl)).2.2 hHT).2 γ N hh
  have htw := (L.twist 2 H ρ' τ 1 (fun g hg => by
    show ((ρL g)⁻¹.val)ᵀ = _
    rw [dual_eq (ρL g) _ (hdet g hg)]
    show _ = ((epsL g ^ (1 : ℤ) : (Qp p)ˣ) : Qp p) •
      ((quarterTurnGL _).val * (ρL (1⁻¹ * g * 1)).val * (quarterTurnGL (Qp p))⁻¹.val)
    rw [quarterTurnGL_val, quarterTurnGL_inv_val, zpow_one, inv_one, one_mul, mul_one])).2.2.2 γ
  refine multiset_eq_zero_one_of_card_two_of_symm N (hNN ▸ hc) hb fun i => ?_
  rw [hdu i, htw i, h' (i + 1)]

theorem det_tau (c : Γ p → ℤ_[p]) (g : Γ p) :
    (toL (inverseCyclotomicTwistIntegral c) g).val.det * ((epsL g : (Qp p)ˣ) : Qp p) = 1 := by
  rw [Matrix.det_fin_two, toL_inverseCyclotomicTwistIntegral_apply, toL_inverseCyclotomicTwistIntegral_apply, toL_inverseCyclotomicTwistIntegral_apply, toL_inverseCyclotomicTwistIntegral_apply, cyclotomicCharacter_val_eq_algebraMap]
  simp only [inverseCyclotomicTwistMatrix, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, map_zero, map_one, mul_zero, sub_zero, one_mul]
  rw [← map_mul, ← cyclotomicCharUnit_val, Units.inv_mul, map_one]

theorem count_sh (i : ℤ) : Multiset.count i ({0, -1} : Multiset ℤ) = Multiset.count (i + 1) ({0, 1} : Multiset ℤ) := by
  simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
  split_ifs <;> omega

theorem ht_rho {H : Subgroup (Γ p)} {ρ : LRep p 2} {c : Γ p → ℤ_[p]} {r : ℚ_[p]} {y : B0 p}
    (hrep : IsRepL H (toL (inverseCyclotomicTwistIntegral c)))
    (hK : ∀ g ∈ H, gB ℤ_[p] g y + qA ℤ_[p] r * logKummerCocycle ℤ_[p] g = y + W.zB p ℤ_[p] (c g) * tB p ℤ_[p])
    (hρv : ∀ γ ∈ H, (ρ γ).val = !![((epsL γ : (Qp p)ˣ) : Qp p), (c γ : Qp p); 0, 1]) (γ : Γ p) :
    HasHT H ρ γ {0, -1} := by
  have L := PadicHodge.local_admissibility_laws p
  have hs := semistable_tauE_of_period_relation hrep hK
  have hd := (SemistableCompatibility.A.lawN p).dR 2 H _ hs
  obtain ⟨N, -, hN⟩ := (L.hodgeTateOfDeRham 2 H _ hd).2 γ
  have hW := ((SemistableCompatibility.A.intP1 p) ⊥ 2 1 H (inverseCyclotomicTwistIntegral c) inferInstance hrep).1
    ⟨matP _ r y, triangularPeriodMatrix _ r y, fun g hg => inverseCyclotomicTwistOver_mul_galois_matP (A := OE (⊥ : PadicCoeffField p)) c (hK g hg), periodMatrix_mul_eq_t_smul_one _ r y⟩
  have hb : ∀ a ∈ N, 0 ≤ a ∧ a ≤ 1 := fun a ha => by
    have := hW.2 γ a (by rw [← hN a]; exact Multiset.count_ne_zero.2 ha)
    simpa using this
  have hN01 := keyG L hd hN hb (fun g _ => det_tau c g)
  have htw := (L.twist 2 H (toL (inverseCyclotomicTwistIntegral c)) ρ 1 (rho_tw hρv)).2.2.2 γ
  intro i
  rw [htw i, ← hN (i + 1), hN01, count_sh]
end
end SemistableCompatibility.KummerHodgeTateWeights₂
end
section

open scoped Matrix
open PadicHodge PadicHodge.Z BreuilKisin BreuilKisin.GaloisInvariantsOfPeriods Polynomial

namespace SemistableCompatibility.I
open SemistableCompatibility.KummerExtensionCharacter SemistableCompatibility.KummerPeriodMatrix SemistableCompatibility.KummerSemistableType SemistableCompatibility.KummerHodgeTateWeights₂

theorem kummerExtensionSemistable_of_kummerPeriodExists (hK : KummerPeriodExists) (hW : ∀ (p : ℕ) [Fact p.Prime], SemistableCompatibility.T.WeilDeligneOfPeriodMatrix p) : T.KummerExtensionSemistable := by
  intro p _ H ρ q ζ c ho hρ hq0 hq1 hqH hqp hζ hρv hcq
  obtain ⟨r, y, hr, hy⟩ := hK p H q ζ c ho hq0 hq1 hqH hqp hζ hcq
  have hrep := rep_tau hρ hρv
  have L := PadicHodge.local_admissibility_laws p
  have sρ : SSt H ρ := (L.twist 2 H (toL (inverseCyclotomicTwistIntegral c)) ρ 1 (rho_tw hρv)).2.1 (semistable_tauE_of_period_relation hrep hy)
  refine ⟨sρ, (SemistableCompatibility.A.lawN p).dR 2 H ρ sρ, fun γ => ht_rho hrep hy hρv γ, fun H' hle ho' => ?_⟩
  have hρ' : IsRepL H' ρ := ⟨ho', fun a ha b hb => hρ.2.1 a (hle ha) b (hle hb), hρ.2.2.mono fun x hx => hle hx⟩
  have hρv' : ∀ γ ∈ H', (ρ γ).val = !![((epsL γ : (Qp p)ˣ) : Qp p), (c γ : Qp p); 0, 1] :=
    fun γ hγ => hρv γ (hle hγ)
  obtain ⟨R, hR⟩ := tyL_jordanBlock_inverseCyclotomicTwistIntegral (hW p) (rep_tau hρ' hρv') hr fun g hg => hy g (hle hg)
  obtain ⟨R', hR'⟩ := PhiModuleTheory.G.wdTw p 2 H' (toL (inverseCyclotomicTwistIntegral c)) ρ 1 R _ (rho_tw hρv') hR
  exact ⟨R', hR'⟩
end SemistableCompatibility.I

end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace SemistableCompatibility.I.SteinbergLocalMonodromy
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.N DeRhamReciprocity.F
variable {p : ℕ} [Fact p.Prime]

theorem wd_open {n : ℕ} {H : Subgroup (PadicHodge.Γ p)} {ρ : PadicHodge.LRep p n} {r : PadicHodge.Γ p → Matrix (Fin n) (Fin n) (PadicHodge.Qp p)}
    {N : Matrix (Fin n) (Fin n) (PadicHodge.Qp p)} (h : PadicHodge.IsWeilDeligneRepOf H ρ r N) : ∃ H' ≤ H, IsOpen (H' : Set (PadicHodge.Γ p)) := by
  obtain ⟨-, H', -, ho, hle, -⟩ := h
  exact ⟨H', hle, ho⟩

theorem res_le (hP : SemistableCompatibility.T.PurityLaws p) (ι : PadicHodge.Qp p ≃+* ℂ) (w : ℤ) {n : ℕ} {H H' : Subgroup (PadicHodge.Γ p)} {ρ : PadicHodge.LRep p n}
    (hle : H' ≤ H) (ho : IsOpen (H' : Set (PadicHodge.Γ p))) :
    (SemistableCompatibility.IsWeilDelignePure ι w H ρ → SemistableCompatibility.IsWeilDelignePure ι w H' ρ) ∧ (SemistableCompatibility.IsWeilDelignePureZeroMonodromy ι w H ρ → SemistableCompatibility.IsWeilDelignePureZeroMonodromy ι w H' ρ) ∧
      ∀ J, SemistableCompatibility.TyL J H ρ → SemistableCompatibility.TyL J H' ρ :=
  hP.res ι w n H H' ρ ρ 1 1 ho (by simpa using fun g hg => hle hg) (by simp)

theorem not_tyL_jordanBlock_of_pure0 (hW : SemistableCompatibility.T.WeilDeligneLaws p) {ι : PadicHodge.Qp p ≃+* ℂ} {w : ℤ} {H : Subgroup (PadicHodge.Γ p)} {ρ : PadicHodge.LRep p 2}
    (h0 : SemistableCompatibility.IsWeilDelignePureZeroMonodromy ι w H ρ) (hJ : SemistableCompatibility.TyL (SemistableCompatibility.jordanBlock₂ 2) H ρ) : False := by
  obtain ⟨r, hr, -⟩ := h0
  obtain ⟨r', hr'⟩ := hJ
  obtain ⟨Y, hY, -⟩ := hW.uq 2 H ρ r 0 r' _ hr hr'
  rw [Matrix.mul_zero] at hY
  have h2 : (SemistableCompatibility.jordanBlock₂ 2).map (Int.castRingHom (PadicHodge.Qp p)) = 0 := by
    have := congrArg (· * Y⁻¹.val) hY
    simpa [Matrix.mul_assoc] using this
  have := congrFun (congrFun h2 0) 1
  simp [SemistableCompatibility.jordanBlock₂] at this

theorem sph_p (hM : SemistableCompatibility.T.SphericalCrystallinePure) (hC : DeRhamReciprocity.CrystallineOverP₂) (hI : SemistableCompatibility.T.IrrBigB) (hP : SemistableCompatibility.T.PurityLaws p) (hL : PadicHodge.T.HodgeTateDeRhamProperties p)
    {ι : Ql p ≃+* ℂ} {M : Fld} [NumberField M] {μ : HodgeTateWeightFamily p} {Y : Rep 2 (Ol p)} {π : Cusp M (Fin 2)}
    (fd : Fd M) (A : Aut M ι 1 μ Y π) (big : HasBigAdjointImage M Y) {P : Ideal Zb} (hPm : P.IsMaximal) (hp : (p : Zb) ∈ P)
    (hs : Sph π P) (j : Qb →+* Ql p) (hj : PadicHodge.Ind j P) :
    ∃ H : Subgroup (PadicHodge.Γ p), H ≤ PadicHodge.localGaloisComap j M P ∧ IsOpen (H : Set (PadicHodge.Γ p)) ∧ SemistableCompatibility.IsWeilDelignePure ι 1 H (PadicHodge.localPullbackRep j Y) ∧
      PadicHodge.Crys H (PadicHodge.localPullbackRep j Y) ∧ SemistableCompatibility.IsWeilDelignePureZeroMonodromy ι 1 H (PadicHodge.localPullbackRep j Y) := by
  have irr := hI p M Y big
  obtain ⟨H1, hle1, h0⟩ := hM p 2 ι M 1 μ Y π (by norm_num) fd A irr P hPm hp hs j hj
  obtain ⟨H', hle', ho⟩ := wd_open h0.choose_spec.1
  have hcr : PadicHodge.Crys (PadicHodge.localGaloisComap j M P) (PadicHodge.localPullbackRep j Y) :=
    (hC p 2 ι M μ Y π (by norm_num) fd A irr P hPm hp hs).1.2 j hj
  have h0' := (res_le hP ι 1 hle' ho).2.1 h0
  exact ⟨H', hle'.trans hle1, ho, hP.of0 ι 1 2 H' _ h0', PadicHodge.crys_conj hL 1 ho (hle'.trans hle1) (by simp) hcr, h0'⟩

theorem not_monodromyOverP (hT : PadicHodge.T.Trans p) (hW : SemistableCompatibility.T.WeilDeligneLaws p) (hP : SemistableCompatibility.T.PurityLaws p) {ι : Ql p ≃+* ℂ} {M : Fld}
    {P : Ideal Zb} {Y : Rep 2 (Ol p)} (hPm : P.IsMaximal) (hp : (p : Zb) ∈ P)
    (h : ∀ j, PadicHodge.Ind j P → ∃ H : Subgroup (PadicHodge.Γ p), H ≤ PadicHodge.localGaloisComap j M P ∧ IsOpen (H : Set (PadicHodge.Γ p)) ∧
      SemistableCompatibility.IsWeilDelignePureZeroMonodromy ι 1 H (PadicHodge.localPullbackRep j Y)) : ¬ NZp M P Y := by
  intro hn
  obtain ⟨j, hj⟩ := hT.ex P hPm hp
  obtain ⟨H1, -, o1, p0⟩ := h j hj
  obtain ⟨H2, -, o2, ty⟩ := hn j hj
  have o : IsOpen ((H1 ⊓ H2 : Subgroup (PadicHodge.Γ p)) : Set (PadicHodge.Γ p)) := by
    rw [Subgroup.coe_inf]; exact o1.inter o2
  exact not_tyL_jordanBlock_of_pure0 hW ((res_le hP ι 1 inf_le_left o).2.1 p0) ((res_le hP ι 1 inf_le_right o).2.2 _ ty)

theorem st_loc (hP : SemistableCompatibility.T.PurityLaws p) {ι : Ql p ≃+* ℂ} {H₀ : Subgroup (PadicHodge.Γ p)} {ρ : PadicHodge.LRep p 2}
    (ht : SemistableCompatibility.TyL (SemistableCompatibility.jordanBlock₂ 2) H₀ ρ) (hpl : SemistableCompatibility.IsWeilDelignePure ι 1 H₀ ρ) :
    ∃ H : Subgroup (PadicHodge.Γ p), H ≤ H₀ ∧ IsOpen (H : Set (PadicHodge.Γ p)) ∧ SemistableCompatibility.TyL (SemistableCompatibility.jordanBlock₂ 2) H ρ ∧ SemistableCompatibility.IsWeilDelignePure ι 1 H ρ := by
  obtain ⟨H', hle, ho⟩ := wd_open ht.choose_spec
  exact ⟨H', hle, ho, (res_le hP ι 1 hle ho).2.2 _ ht, (res_le hP ι 1 hle ho).1 hpl⟩

end SemistableCompatibility.I.SteinbergLocalMonodromy
end
end
