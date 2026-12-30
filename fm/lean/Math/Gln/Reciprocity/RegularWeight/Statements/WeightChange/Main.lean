import Gln.Reciprocity.RegularWeight.GaloisRepresentations.GaloisPoints.PointIdeals
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RefinementsAtP.LocalDataOverP
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.DegreeShifting
import Gln.Reciprocity.RegularWeight.Families.Monodromy.WeightsAndCMType
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeformationPaths.GlobalDataStatements
import Gln.Reciprocity.RegularWeight.Statements.ChangeOfWeight.TaylorWilesFrame
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.WeightedShifting.Statement
import Gln.Functoriality.SmallRank.Statements.VanishingBelowMiddleDegree.Statement
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DiagonalPoints.DeepSubgroups

open scoped Matrix Classical NumberField Pointwise
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open AutomorphyLiftingStatement hiding Pl
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (Cusp)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL IsLev)
open FramedDeformation (Trc HasRepresentativeNear TaylorWilesPrimes CyclotomicTowerGroup BlockMatrix₃ GlobalLiftingData BlockLocalCondition OPt)
open NormFunctor
set_option linter.unusedVariables false

noncomputable section
namespace ChangeOfWeight
def IsSemistableInitialPoint {l m : ℕ} [Fact l.Prime] (L : Fld) (R' : Rep m (Ol l)) (iw : Prop) (E : Cf l) : Prop :=
  ∀ (P : Ideal Zb) (j : Qb →+* Ql l) (f : ℕ), P.IsMaximal → (l : Zb) ∈ P → PadicHodge.Ind j P → PeriodModule.RDx (PadicHodge.localGaloisComap j L P) f →
    PadicHodge.SSt (PadicHodge.localGaloisComap j L P) (PadicHodge.localPullbackRep j R') ∧ ∀ α, SemistableCompatibility.IsStableFlagFrobeniusEigenvalues (PadicHodge.localGaloisComap j L P) f (PadicHodge.localPullbackRep j R') α →
      (∀ i, α i ∈ E) ∧ (¬ iw → ∀ i i', α i ≠ (l : Ql l) ^ f * α i')
def SeedPure {l m : ℕ} [Fact l.Prime] (ι : Ql l ≃+* ℂ) (L : Fld) [NumberField L] (S : Finset (Pl L)) (R' : Rep m (Ol l)) : Prop :=
  ∀ w ∉ S, ∀ P φ, TameTaylorWilesSystems.Ov w P → IsFrob L P φ → ∀ α, (gen R' φ⁻¹).val.charpoly.IsRoot α →
    ‖ι α‖ ^ 2 = (Ideal.absNorm w.asIdeal : ℝ) ^ (m - 1)
def HodgeTateGaloisInvariant {l : ℕ} [Fact l.Prime] (L : Fld) (ν : HodgeTateWeightFamily l) : Prop :=
  ∀ (j : Qb →+* Ql l) (g : G), g ∈ Gal L → ν (j.comp (g : Qb →+* Qb)) = ν j
def ConditionImpliesDeRham {l m : ℕ} [Fact l.Prime] (𝒞 : FramedDeformation.LocalRepCondition l m) : Prop :=
  ∀ (k : Fld) (P : Ideal Zb) (σ : Rep m (Ol l)) (j : Qb →+* Ql l), FiniteDimensional ℚ k → PadicHodge.Ind j P → 𝒞 k P σ →
    PadicHodge.DeR (PadicHodge.localGaloisComap j k P) (PadicHodge.localPullbackRep j σ)
def ConditionImpliesCrystalline {l m : ℕ} [Fact l.Prime] (𝒞 : FramedDeformation.LocalRepCondition l m) : Prop :=
  ∀ (k : Fld) (P : Ideal Zb) (σ : Rep m (Ol l)) (j : Qb →+* Ql l), FiniteDimensional ℚ k → PadicHodge.Ind j P → 𝒞 k P σ →
    PadicHodge.Crys (PadicHodge.localGaloisComap j k P) (PadicHodge.localPullbackRep j σ)
namespace T
variable {l : ℕ} [Fact l.Prime]

def WeightMatchesHodgeTate {N : ℕ} (ι : Ql l ≃+* ℂ) (L : Fld) [NumberField L] (e : ℤ) (ν : HodgeTateWeightFamily l) (wt : (L →+* ℂ) → Fin N → ℤ) :
    Prop :=
  ∀ π : Cusp L (Fin N), π.Wt wt → ∀ j : Qb →+* Ql l,
    π.inf (rsC L (ι.toRingHom.comp j)) = (ν j).map fun a : ℤ => (e : ℂ) / 2 - (a : ℂ)

def LiftingWithWeightChange : Prop := ∀ (l : ℕ) [Fact l.Prime] (n₀ m : ℕ) (ι : Ql l ≃+* ℂ) (L : Fld) (B : Finset ℕ) (a : G → Ql l)
  (r r' : G → BlockMatrix₃ (n₀ * m) (Ql l)) (R R' : Rep (n₀ * m) (Ol l)) (ν ν' : HodgeTateWeightFamily l) (𝒞 : FramedDeformation.LocalRepCondition l (n₀ * m))
  (box : ℕ → TorsionLocalCondition l (Fin (n₀ * m))) (𝒞A : ℕ → FramedDeformation.LocalRepCondition l (n₀ * m)) (iw : Prop) (rad : ℝ → ℝ → ℝ) (A₀ : ℕ) (Y Z E₀ : Fld)
  (Φ : ∀ (L' : Fld) [NumberField L'], Cusp L' (Fin (n₀ * m)) → Prop),
  FramedDeformation.Pair False L B a r r' → FramedDeformation.InertiallyConjugateAwayFromEll L B r r' → FramedDeformation.Ext L r R → FramedDeformation.Ext L r' R' → IsRep (Gal L) R → 𝒞.Inv →
  SemistableCompatibility.WeightChangeHypothesisAtL L R' R ν' ν 𝒞 → DworkFamily.IsRegularHodgeTate (n₀ * m) ν → DworkFamily.IsRegularHodgeTate (n₀ * m) ν' → HodgeTateGaloisInvariant L ν → HodgeTateGaloisInvariant L ν' →
  𝒞.Tr → 𝒞.Cut → ConditionImpliesDeRham 𝒞 → (¬ iw → ConditionImpliesCrystalline 𝒞 ∧ m = 1) →
  (∀ (A : ℕ) (k : Fld) (P : Ideal Zb) (σ : Rep (n₀ * m) (Ol l)) (j : Qb →+* Ql l), FiniteDimensional ℚ k →
    PadicHodge.Ind j P → 𝒞A A k P σ → PadicHodge.DeR (PadicHodge.localGaloisComap j k P) (PadicHodge.localPullbackRep j σ)) →
  FiniteDimensional ℚ Y → GalOver (kp L) Y → FiniteDimensional ℚ Z → ImaginaryQuadratic E₀ → E₀ ≤ L → (∀ A, TrT (box A)) →
  (∀ δ₀ ε, 0 < δ₀ → 0 < ε → 0 < rad δ₀ ε) → (∀ A, (𝒞A A).Inv ∧ (𝒞A A).Tr ∧ (𝒞A A).Cut) →
  (∃ aG : ℕ, ∀ L' : Fld, FieldTower₃ L L' → Fd L' → LinearlyDisjointFromGalois (kp L) (kp L') Y → CyclotomicGramBound L' aG R') →
  (∀ A (L' : Fld), FieldTower₃ L L' → Fd L' → LimitClosureCondition (bothBlocksCondition (box A)) (𝒞A A).up2 False (kp L') L' a) →
  (∀ (L' : Fld), FieldTower₃ L L' → Fd L' → LimitClosureCondition (bothBlocksCondition (box A₀)) 𝒞.up2 False (kp L') L' a) →
  1 < n₀ * m → DeRhamReciprocity.ContainsTwoPRootsOfUnity l L → (∃ k₁ : Fld, k₁ ≤ kp L ∧ (n₀ * m) ^ 2 + 14 ≤ Module.finrank ℚ k₁ ∧
    ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal k₁) →
  (∀ j, ∀ x ∈ ν j, |x| + ((n₀ * m : ℕ) : ℤ) ≤ A₀) → (∀ j, ∀ x ∈ ν' j, |x| + ((n₀ * m : ℕ) : ℤ) ≤ A₀) →
  (∀ (L' : Fld) [NumberField L'] [IsCMField L'], FieldTower₃ L L' → Fd L' →
    Submodule.span (Ql l) ((fun g => (gen R' g).val) '' CyclotomicTowerGroup l L') = ⊤ → LinearlyDisjointFromGalois (kp L) (kp L') Y →
    (∀ P : Ideal Zb, P.IsMaximal → ¬ Off B P → AutomorphyLiftingStatement.loc (kp L') P ≤ Gal L' ⊓ Gal Z) →
    ∃ wt' π' J S, SeedAt ι wt' π' J S R' ∧ WeightMatchesHodgeTate ι L' (hf (n₀ * m)) ν' wt' ∧ AdmissibleFieldData l (n₀ * m) L' E₀ S ∧
      IsHyperspecialOutsideLevel l (fun w => if w ∈ UnitaryTraceFormula.ovP L' l then SymplecticTransfer.IntegralGLSubgroup w (Fin (n₀ * m)) else J w) S ∧ SeedPure ι L' S R' ∧ (∃ E₃ : Cf l, FiniteDimensional ℚ_[l] E₃ ∧ IsSemistableInitialPoint L' R' iw E₃) ∧
      (∀ τ i, |wt' τ i| ≤ A₀) ∧ (∀ w ∈ UnitaryTraceFormula.ovP L' l, J w = WeightedShifting.iwahoriOrHyperspecialLevel₂ iw (n₀ * m) w) ∧
      (∀ w P, TameTaylorWilesSystems.Ov w P → (Off B P ↔ w ∉ S)) ∧ (∀ δ₀ : ℝ, 0 < δ₀ → ChangeOfWeight.DegreeShiftingAllWeights ι J S E₀ box R' δ₀ (rad δ₀)) ∧
      ∀ (wt : (L' →+* ℂ) → Fin (n₀ * m) → ℤ), WeightMatchesHodgeTate ι L' (hf (n₀ * m)) ν wt →
        ∀ π : Cusp L' (Fin (n₀ * m)), π.Wt wt → HasLocalFixedVectors π J → Φ L' π) →
  ∃ (L' : Fld) (_ : NumberField L') (π : Cusp L' (Fin (n₀ * m))) (wt : (L' →+* ℂ) → Fin (n₀ * m) → ℤ),
    FieldTower₃ L L' ∧ Fd L' ∧ LinearlyDisjointFromGalois (kp L) (kp L') Y ∧ IsAttachedHalfExponent π ι (hf (n₀ * m)) R ∧ π.Wt wt ∧ WeightMatchesHodgeTate ι L' (hf (n₀ * m)) ν wt ∧
    Φ L' π

def CrystallineLocalData : Prop := ∀ (p n : ℕ) [Fact p.Prime] (K : Fld) [NumberField K] (μ μ' : HodgeTateWeightFamily p) (R R' : Rep (n * 1) (Ol p)),
  1 < n → Fd K → DeRhamReciprocity.IsPotCrystallineWithWeights K μ R → DworkFamily.IsRegularHodgeTate (n * 1) μ → DeRhamReciprocity.IsPotCrystallineWithWeights K μ' R' → DeRhamReciprocity.IsBreakFreeDiagonalisable R → DeRhamReciprocity.IsBreakFreeDiagonalisable R' →
  (∀ g ∈ Gal K, red R g = red R' g) →
  ∃ (L : Fld) (𝒞 : FramedDeformation.LocalRepCondition p (n * 1)), DeRhamReciprocity.Ext K L K ∧ 𝒞.Inv ∧ SemistableCompatibility.WeightChangeHypothesisAtL L R' R μ' μ 𝒞


end T

structure WeightChangeGaloisSetting {l : ℕ} [Fact l.Prime] {n₀ mC : ℕ} (L' M : Fld) (R' : G → BlockMatrix₃ (n₀ * mC) (Ql l)) {u : ℕ} (h : Fin u → G) (δ : ℝ) {E : Cf l}
    (D : GlobalLiftingData l E (n₀ * mC)) (r : G → BlockMatrix₃ (n₀ * mC) (OE E)) (ϖ : OE E) (b c N N₀ dp : ℕ) (A Λ : CompleteNoetherianLocalAlgebra E) (t : A.R)
    (j : Λ.R →ₐ[OE E] A.R ⧸ FramedDeformation.spanAlgebraMapPow ϖ N A.R) (a₀ a₁ : OPt A) (rt : G → BlockMatrix₃ (n₀ * mC) Λ.R) (ε : G → Λ.R)
    (x₀ : D.R₀.R →ₐ[OE E] Λ.R) (y₀ y₁ : OPt D.R₀) (β : Λ.R) (σ₀ : G) (𝒞 : FramedDeformation.LocalRepCondition l (n₀ * mC)) (Ks : ℕ)
    (yk : Fin (Ks + 1) → OPt D.R₀) (ν ν' : LocalLiftingRing.HodgeTateWeightFamily l) : Prop where
  ok : D.Ok
  polarization_condition : ¬ D.pol
  hF : D.F = kp L'
  hL : D.L = L'
  unif : FramedDeformation.Unif ϖ
  isd : FramedDeformation.IsDisc A t
  bc : 3 * b + 3 ≤ c
  cN : c ≤ N
  bN : 6 * b + 6 ≤ N
  ck : (Ks + 7) * b + 4 ≤ c
  rtT : ∀ P : D.T, ∀ g ∈ AutomorphyLiftingStatement.loc D.F P.1, rt g = 1
  tangentBound_eq : dp = Nat.card (FramedDeformation.Omg (n₀ * mC) False) * Nat.card D.PlacesAboveResidueChar₂ +
    ∑ P : D.PlacesAboveResidueChar₂, 2 * (PerfectRingCohomology.deg l L' P.1.1 * (n₀ * mC * (n₀ * mC - 1) / 2))
  real : ∀ (v : InfinitePlace D.F) k, ∀ g ∈ FramedDeformation.dgp D.F D.T D.c (Sum.inr v), (D.ρ (Sum.inr v) g).map (yk k) = D.R' g
  oneMod_awayFromPrime : ∀ P : D.T, (l : Zb) ∉ P.1 → FramedDeformation.OneMod (AutomorphyLiftingStatement.loc D.F P.1) (PolarisedDeformation.maximalIdealExtension E (OE E)) D.R' ∧
    FramedDeformation.BothBlocksGeneric D.pol (AutomorphyLiftingStatement.loc D.F P.1) D.R'
  near : ∀ k (P : D.T), (l : Zb) ∈ P.1 → ∀ g ∈ AutomorphyLiftingStatement.loc D.L P.1, ∀ s t,
    ((D.ρ (Sum.inl P) g).map (yk k) - 1) s t ∈ FramedDeformation.spanAlgebraMapPow ϖ (c + 2) (OE E)
  nearS : ∃ yS : OPt D.R₀, (∀ P : D.T, ∀ g ∈ AutomorphyLiftingStatement.loc D.F P.1,
      (D.ρ (Sum.inl P) g).map x₀ = ((D.ρ (Sum.inl P) g).map yS).map (algebraMap (OE E) Λ.R)) ∧
    (∀ P : D.T, ∀ g ∈ AutomorphyLiftingStatement.loc D.F P.1, (D.ρ (Sum.inl P) g).map yS = 1) ∧
    ∀ k x, yk k x - yS x ∈ FramedDeformation.spanAlgebraMapPow ϖ (c + 1) (OE E)
  path : FramedDeformation.FiniteRingPathData D ϖ N r A Λ j a₀ a₁ rt
  char : (l : Λ.R) ^ N₀ = 0
  cyc : ∀ g ∈ Gal D.F, ∀ n : ℕ, (∀ ζ : Qb, ζ ^ l ^ N₀ = 1 → g ζ = ζ ^ n) → ε g = n
  dvd : (2 * (2 * β) ^ 3) ^ 6 ∣ algebraMap _ Λ.R ϖ ^ b
  pts : ∀ v, ∀ g ∈ FramedDeformation.dgp D.F D.T D.c v, (D.ρ v g).map x₀ = rt g ∧ (D.ρ v g).map y₀ = D.R' g ∧
    (D.ρ v g).map y₁ = r g
  off : ∀ (P : D.T) k, (l : Zb) ∉ P.1 → ∀ g ∈ AutomorphyLiftingStatement.loc D.F P.1, (D.ρ (Sum.inl P) g).map (yk k) = D.R' g
  mem_zeroLocus_iff₂ : ∀ y : Pt D.R₀, y ∈ PolarisedDeformation.V D.R₀ D.J ↔ ∀ P : D.T, (l : Zb) ∈ P.1 → 𝒞.up2 D.L P.1 fun g => (D.ρ (Sum.inl P) g).map y
  tan₀ : FramedDeformation.TanLe D.J (D.dim dp) y₀
  tangent_le₂ : ∀ k, FramedDeformation.TanLe D.J (D.dim dp) (yk k)
  ch₀ : FramedDeformation.Chain ϖ c N D.J (D.dim dp) (j.comp x₀) (y₀, a₀) (yk 0, a₀)
  ch₁ : FramedDeformation.Chain ϖ c N D.J (D.dim dp) (j.comp x₀) (yk (Fin.last Ks), a₀) (y₁, a₁)
  gset : FramedDeformation.IsUnramifiedTorsionGaloisModule l N₀ D.F (FramedDeformation.adW D.pol rt) ε D.T D.c
  fdM : FiniteDimensional ℚ M
  galM : GalOver D.F M
  LM : D.L ≤ M
  rtM : ∀ g ∈ Gal M, rt g = 1
  MF : ∀ g ∈ Gal M, g ∈ Gal D.F
  LF : ∀ g ∈ Gal D.L, g ∈ Gal D.F
  span : ∀ w : FramedDeformation.Omg (n₀ * mC) D.pol → Λ.R, β • w ∈ Submodule.span Λ.R
    {y | ∃ g ∈ Gal D.F, ∃ i b', y = FramedDeformation.adW D.pol rt g *ᵥ FramedDeformation.eW D.pol (fun _ : Fin 1 => 1) rt (h i) b'}
  sig : σ₀ ∈ Gal D.L
  comm : ∀ g ∈ Gal D.L, σ₀ * g * σ₀⁻¹ * g⁻¹ ∈ Gal M
  adS : FramedDeformation.adW D.pol rt σ₀ = 1
  epS : ε σ₀ - 1 ∣ β
  disc : ∀ i, ∀ g ∈ Gal M, δ ≤ ‖(R' (h i * g)).toBlocks₁₁.charpoly.discr‖
  card_infinitePlace₂ : Nat.card (InfinitePlace D.F) = Module.finrank ℚ D.F
  steps : ∃ (c' : ℕ) (W : Type) (_ : Fintype W) (Pw : W → D.T × Bool) (jw : W → Qb →+* Ql l) (H : W → Subgroup (PadicHodge.Γ l))
    (C : W → Fin n₀ → PadicHodge.LRep l mC) (S : W → Fin Ks → SemistableCompatibility.WeightChangeStepData l n₀ mC) (cw : G),
    cw ∈ Gal D.F ∧ cw ∉ Gal D.L ∧
    (∀ w, (l : Zb) ∈ (Pw w).1.1 ∧ PadicHodge.Ind (jw w) (if (Pw w).2 then (Pw w).1.1 else cw • (Pw w).1.1) ∧
      PadicHodge.localGaloisComap (jw w) D.L (if (Pw w).2 then (Pw w).1.1 else cw • (Pw w).1.1) ≤ H w ∧
      SemistableCompatibility.LocalWeightChangeData (H w) (C w) c' Ks (S w)) ∧
    (∀ (P : D.T) (s : Bool), (l : Zb) ∈ P.1 → ∃! w, Pw w = (P, s)) ∧
    (∀ w, ∃ β : GL (Fin (n₀ * mC)) (OE E), ∀ (k : Fin Ks) (e : Fin 2), ∀ γ ∈ H w ⊓
        PadicHodge.localGaloisComap (jw w) D.L (if (Pw w).2 then (Pw w).1.1 else cw • (Pw w).1.1),
      (if (Pw w).2 then
        ((D.ρ (Sum.inl (Pw w).1) (PadicHodge.res (jw w) γ)).map (if e = 0 then yk k.castSucc else yk k.succ)).toBlocks₁₁
      else ((D.ρ (Sum.inl (Pw w).1) (cw⁻¹ * PadicHodge.res (jw w) γ * cw)).map
        (if e = 0 then yk k.castSucc else yk k.succ)).toBlocks₂₂).map ((↑) : OE E → Ql l) * β.val.map ((↑) : OE E → Ql l) =
        β.val.map ((↑) : OE E → Ql l) * ((S w k).pt (C w) (if e = 0 then 0 else 1) γ).val) ∧
    (∀ w, PeriodModule.Big (H w ⊓ PadicHodge.localGaloisComap (jw w) D.L (if (Pw w).2 then (Pw w).1.1 else cw • (Pw w).1.1)) E ∧ (∀ (k : Fin Ks) a, (S w k).bθ a ∈ E) ∧ ∀ (k : Fin Ks) i, (S w k).β i ∈ E) ∧
    (∃ d a : ℕ, ‖(l : Ql l)‖ ^ d ≤ ‖(l : Ql l)‖ ^ 2 * ‖(l : Ql l)‖ ^ a ∧ ϖ ^ (c + 2) ∣ (l : OE E) ^ a ∧
      ∀ w (k : Fin Ks), PeriodModule.StepCongruentAtDepth (S w k) (C w) (PadicHodge.localGaloisComap (jw w) D.L (if (Pw w).2 then (Pw w).1.1 else cw • (Pw w).1.1)) E d) ∧
    (∀ w δ, (∀ k : Fin Ks, k.val = 0 → Finset.univ.val.map ((S w k).wt 0 δ) = ν' ((δ : Ql l →+* Ql l).comp (jw w))) ∧
      (∀ k : Fin Ks, k.val + 1 = Ks → Finset.univ.val.map ((S w k).wt 1 δ) = ν ((δ : Ql l →+* Ql l).comp (jw w))) ∧
      ∀ (k k' : Fin Ks), k'.val = k.val + 1 → Finset.univ.val.map ((S w k').wt 0 δ) = Finset.univ.val.map ((S w k).wt 1 δ)) ∧
    ∀ (T : Type) [Fintype T] (v : T → W) (γ : T → G) (P₀ : Ideal Zb) (N : Fld), FiniteDimensional ℚ N →
      P₀.IsMaximal → (l : Zb) ∈ P₀ → (∀ t, (if (Pw (v t)).2 then (Pw (v t)).1.1 else cw • (Pw (v t)).1.1) = γ t • P₀) →
      ∃ g ∈ Dec P₀ ⊓ Gal N, (∀ i : ℕ, 0 < i → eps l g ^ i ≠ 1) ∧
        ∀ t (k : Fin (Ks + 1)), ∃ lam : Fin (n₀ * mC) → Ql l,
          ((if (Pw (v t)).2 then ((D.ρ (Sum.inl (Pw (v t)).1) (γ t * g * (γ t)⁻¹)).map (yk k)).toBlocks₁₁
              else ((D.ρ (Sum.inl (Pw (v t)).1) (cw⁻¹ * (γ t * g * (γ t)⁻¹) * cw)).map (yk k)).toBlocks₂₂).map ((↑) : OE E → Ql l)).charpoly = ∏ a, (Polynomial.X - Polynomial.C (lam a)) ∧
          (∀ a b (e : ℤ), |e| ≤ 2 * (n₀ * mC) + 2 → (a ≠ b ∨ e ≠ 0) → lam a ≠ eps l g ^ e * lam b) ∧
          ∀ a t' x, ((if (Pw (v t')).2 then ((D.ρ (Sum.inl (Pw (v t')).1) (γ t' * g * (γ t')⁻¹)).map (yk k)).toBlocks₁₁
              else ((D.ρ (Sum.inl (Pw (v t')).1) (cw⁻¹ * (γ t' * g * (γ t')⁻¹) * cw)).map (yk k)).toBlocks₂₂).map ((↑) : OE E → Ql l)).charpoly.IsRoot x →
            lam a * x ∉ Set.range (algebraMap ℚ_[l] (Ql l))

structure PatchingInputRecord (L : Fld) [NumberField L] [IsCMField L] (n₀ mC l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (E : Cf l) : Type 1 where
  D : GlobalLiftingData l E (n₀ * mC)
  r : G → BlockMatrix₃ (n₀ * mC) (OE E)
  R : Rep (n₀ * mC) (Ol l)
  R' : Rep (n₀ * mC) (Ol l)
  ν : HodgeTateWeightFamily l
  ν' : HodgeTateWeightFamily l
  𝒞 : FramedDeformation.LocalRepCondition l (n₀ * mC)
  box : ℕ → TorsionLocalCondition l (Fin (n₀ * mC))
  𝒞A : ℕ → FramedDeformation.LocalRepCondition l (n₀ * mC)
  iw : Prop
  rad : ℝ → ℝ → ℝ
  A₀ : ℕ
  wt' : (L →+* ℂ) → Fin (n₀ * mC) → ℤ
  π' : Cusp L (Fin (n₀ * mC))
  J : LvJ L (n₀ * mC)
  S : Finset (Pl L)
  E₀ : Fld
  q : ℕ
  Q : ℕ → TaylorWilesPrimes q
  δ₀ : ℝ
  M : Fld
  u : ℕ
  h : Fin u → G
  δ : ℝ
  ϖ : OE E
  b : ℕ
  c : ℕ
  N : ℕ
  N₀ : ℕ
  dp : ℕ
  A : CompleteNoetherianLocalAlgebra E
  Λ : CompleteNoetherianLocalAlgebra E
  t : A.R
  j : Λ.R →ₐ[OE E] A.R ⧸ FramedDeformation.spanAlgebraMapPow ϖ N A.R
  a₀ : OPt A
  a₁ : OPt A
  rt : G → BlockMatrix₃ (n₀ * mC) Λ.R
  ε : G → Λ.R
  x₀ : D.R₀.R →ₐ[OE E] Λ.R
  y₀ : OPt D.R₀
  y₁ : OPt D.R₀
  β : Λ.R
  σ₀ : G
  Ks : ℕ
  yk : Fin (Ks + 1) → OPt D.R₀
  K0 : Fld
  δ₁ : ℝ
  ε₀ : ℝ
  one_lt : 1 < n₀ * mC
  Θ : Classicality.ThD l L (n₀ * mC)
  Nθ : ℕ
  Mf : Fld
  cx : G
  zf : @ReciprocityAssembly.A.ZFrame ⟨n₀ * mC, Nat.lt_trans Nat.zero_lt_one one_lt⟩ l _ L _ _ J S E₀ R' Θ Nθ Mf cx
  zq : @ReciprocityAssembly.A.TaylorWilesFrameConditions ⟨n₀ * mC, Nat.lt_trans Nat.zero_lt_one one_lt⟩ l _ L _ _ q E₀ Θ cx Q
  emb : ∀ (σ : L →+* Ql l) x, σ x ∈ E
  fd : Fd L
  top : WeightChangeGaloisSetting L M (fun g => (D.R' g).map ((↑) : OE E → Ql l)) h δ D r ϖ b c N N₀ dp A Λ t j a₀ a₁ rt ε x₀ y₀ y₁ β σ₀ 𝒞 Ks yk ν ν'
  blk : ∀ g ∈ Gal L, (D.R' g).toBlocks₁₁.map ((↑) : OE E → Ql l) = (gen R' g).val ∧
    (r g).toBlocks₁₁.map ((↑) : OE E → Ql l) = (gen R g).val
  rep : IsRep (Gal L) R
  spanR : Submodule.span (Ql l) ((fun g => (gen R g).val) '' CyclotomicTowerGroup l L) = ⊤
  spanR' : Submodule.span (Ql l) ((fun g => (gen R' g).val) '' CyclotomicTowerGroup l L) = ⊤
  reg : DworkFamily.IsRegularHodgeTate (n₀ * mC) ν
  reg' : DworkFamily.IsRegularHodgeTate (n₀ * mC) ν'
  inv : HodgeTateGaloisInvariant L ν ∧ HodgeTateGaloisInvariant L ν'
  cond_deRham : ConditionImpliesDeRham 𝒞
  crys : ¬ iw → ConditionImpliesCrystalline 𝒞 ∧ mC = 1
  cnd : 𝒞.Inv ∧ 𝒞.Tr ∧ 𝒞.Cut
  cond_inv_tr_cut : ∀ A, (𝒞A A).Inv ∧ (𝒞A A).Tr ∧ (𝒞A A).Cut
  trT : ∀ A, TrT (box A)
  deR : ∀ (A : ℕ) (k : Fld) (P : Ideal Zb) (σ : Rep (n₀ * mC) (Ol l)) (j : Qb →+* Ql l), FiniteDimensional ℚ k →
    PadicHodge.Ind j P → 𝒞A A k P σ → PadicHodge.DeR (PadicHodge.localGaloisComap j k P) (PadicHodge.localPullbackRep j σ)
  lat : ∀ wt : (L →+* ℂ) → Fin (n₀ * mC) → ℤ, (∀ τ, Antitone (wt τ)) → ∃ (V' : Type) (_ : AddCommGroup V') (_ : Module ℂ V')
    (ρC' : Representation ℂ (GLq L (n₀ * mC)) V'), AutomorphicCohomology.IsWt wt ρC' ∧
      ∃ (d' : ℕ) (W' : levelArithmeticSubgroup l J →* Matrix (Fin d') (Fin d') (OE E)), LatOf ι ρC' W'
  closA : ∀ A, LimitClosureCondition (bothBlocksCondition (box A)) (𝒞A A).up2 False D.F D.L (fun g => D.a g)
  closureCondition : LimitClosureCondition (bothBlocksCondition (box A₀)) 𝒞.up2 False D.F D.L (fun g => D.a g)
  abs_weight_le₂ : ∀ τ i, |wt' τ i| ≤ A₀
  bdν : ∀ j, ∀ x ∈ ν j, |x| + ((n₀ * mC : ℕ) : ℤ) ≤ A₀
  bdν' : ∀ j, ∀ x ∈ ν' j, |x| + ((n₀ * mC : ℕ) : ℤ) ≤ A₀
  seed : SeedAt ι wt' π' J S R'
  seedW : T.WeightMatchesHodgeTate ι L (hf (n₀ * mC)) ν' wt'
  seedP : IsSemistableInitialPoint L R' iw E
  pure : SeedPure ι L S R'
  fld : AdmissibleFieldData l (n₀ * mC) L E₀ S
  goodH : IsHyperspecialOutsideLevel l (fun w => if w ∈ UnitaryTraceFormula.ovP L l then SymplecticTransfer.IntegralGLSubgroup w (Fin (n₀ * mC)) else J w) S
  fdK0 : FiniteDimensional ℚ K0
  lev : ∀ w ∈ UnitaryTraceFormula.ovP L l, J w = WeightedShifting.iwahoriOrHyperspecialLevel₂ iw (n₀ * mC) w
  out : ∀ w P, TameTaylorWilesSystems.Ov w P → (GreenbergWilesCohomology.Out (kp L) D.T P ↔ w ∉ S)
  δ₀pos : 0 < δ₀
  radius_pos₂ : ∀ δ₁ ε₁, 0 < δ₁ → 0 < ε₁ → 0 < rad δ₁ ε₁
  ds : (∃ c₀ : ℕ, ∀ cP ≥ c₀, (∃ L₁ : Fld, IsCyclotomicCongruenceField l (n₀ * mC) cP L E₀ L₁) ∧
    (∀ θ' : IxS (n₀ * mC) S → OE E, (∀ x, IsHeckeEigenvalueOfRep R' x.1.1 (x.2.val + 1) (θ' x)) → ∀ (dL : ℕ) (cc : Fin dL → Fin dL) (A : ℕ)
    (wt : (L →+* ℂ) → Fin (n₀ * mC) → ℤ) (V' : Type) [AddCommGroup V'] [Module ℂ V']
    (ρC' : Representation ℂ (GLq L (n₀ * mC)) V') (d' : ℕ) (W' : levelArithmeticSubgroup l J →* Matrix (Fin d') (Fin d') (OE E)),
    (∀ τ i, |wt τ i| ≤ A) → (∀ τ, Antitone (wt τ)) → AutomorphicCohomology.IsWt wt ρC' → LatOf ι ρC' W' →
    ∃ (s N₁ : ℕ) (Kf : ℕ → ℝ → ℕ → ℕ) (𝓔 : Finset ℤ) (Γ : MvPolynomial (Option (Fin dL × Fin (n₀ * mC))) ℤ),
      NonvanishingAtGenericRoots l cc 𝓔 Γ ∧ (∀ e ∈ 𝓔, e ≤ -2 * (A : ℤ) ∨ 2 * (((n₀ * mC : ℕ) : ℤ) + A) - 2 ≤ e) ∧
    ∀ (n b : ℕ) (Y : TaylorWilesLevelData E L (n₀ * mC) q n (GLa L (n₀ * mC)) (levelAwayFromPrime l J) (sphericalHeckeMultiset (n₀ * mC) S)), b ≤ n →
      TwOf Y (Q n) (placesOverSplitPrimes E₀ L) →
    ∃ bad : Finset ℕ, ∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ bad → MiddleDegreeVanishing.SplitsCompletelyIn L ℓ →
      (∀ k, 0 < k → k ≤ n₀ * mC → ¬ l ^ (cP + 1) ∣ ℓ ^ (2 * k) - 1) →
      (∀ P : Ideal Zb, P.IsMaximal → (ℓ : Zb) ∈ P → Dec P ≤ Gal K0) →
      ∀ (w : Fin dL → Pl L) (ix : Fin dL × Fin (n₀ * mC) → Y.I), Function.Injective w →
        (∀ v : Pl L, (ℓ : 𝓞 L) ∈ v.asIdeal ↔ v ∈ Set.range w) → (∀ k, w (cc k) = UnitaryLift.cP (w k)) →
        (∀ z, (Y.inj (ix z)).1.1 = w z.1 ∧ (Y.inj (ix z)).2 = z.2) →
      ∃ 𝔍 : Fin (s + 1) → Ideal Y.T₁, DegreeShiftingOneLevel W' θ' D.T (box A) R' N₁ (rad δ₀) Kf
        (heckeComparisonPlaces₂ l cP E₀ L ∪ Set.range fun i => UnitaryLift.cP (Y.w i)) b (Q n) Y
        (aeval (fun o : Option (Fin dL × Fin (n₀ * mC)) => o.elim (ℓ : MvPolynomial Y.I (OE E)) fun z => X (ix z)) Γ) 𝔍))
  ε₀pos : 0 < ε₀
  gram : ∃ g : Fin (n₀ * mC) × Fin (n₀ * mC) → G, (∀ i, g i ∈ CyclotomicTowerGroup l L) ∧ δ₁ ≤ ‖(((Matrix.of fun i j =>
    ((D.R' (g i)).toBlocks₁₁ * (D.R' (g j)).toBlocks₁₁).trace).det : OE E) : Ql l)‖
  exists_regular_element : ∃ h₁ ∈ Gal D.L, ∃ t₁ : Fin (n₀ * mC) → OE E,
    (D.R' h₁).toBlocks₁₁.charpoly = ∏ i, (Polynomial.X - Polynomial.C (t₁ i)) ∧
    ∀ i j, i ≠ j → δ₁ ≤ ‖((t₁ i - t₁ j : OE E) : Ql l)‖
  ball : ‖((ϖ : OE E) : Ql l)‖ ^ (c - (Ks + 3) * b) ≤ min ε₀ (rad δ₀ ε₀)
  lq : AutomorphicCohomology.lz L (n₀ * mC) ≤ q
  injφ : ∀ n, Function.Injective (Q n).φ
  tw : (∀ n, (Q n).Ok l (N₀ + n) D.F D.L D.T ∧
    FramedDeformation.DualKill D.F (FramedDeformation.adW D.pol rt) ε D.T (Q n) (fun i => FramedDeformation.eW D.pol (fun _ : Fin 1 => 1) rt ((Q n).φ i))
      ((2 * β) ^ 3) ∧ ∀ i, Dec ((Q n).P i) ≤ Gal L ∧ δ₀ ≤ ‖(gen R' ((Q n).φ i)).val.charpoly.discr‖)
  mu : DeRhamReciprocity.ContainsTwoPRootsOfUnity l L
  unr : UnitaryLift.Unr L
  many : ∃ k₁ : Fld, k₁ ≤ kp L ∧ (n₀ * mC) ^ 2 + 14 ≤ Module.finrank ℚ k₁ ∧
    ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal k₁

namespace T
def WeightChangeOverFinalField : Prop := ∀ (n₀ mC l : ℕ) [Fact l.Prime] (δ₁ δ₀ : ℝ), 0 < δ₁ → 0 < δ₀ → ∃ ε₁ > (0 : ℝ),
  ∀ (L : Fld) [NumberField L] [IsCMField L] (ι : Ql l ≃+* ℂ) (E : Cf l) (I : PatchingInputRecord L n₀ mC l ι E),
  I.δ₁ = δ₁ → I.δ₀ = δ₀ → I.ε₀ ≤ ε₁ → ∃ (π : Cusp L (Fin (n₀ * mC))) (wt : (L →+* ℂ) → Fin (n₀ * mC) → ℤ), π.Wt wt ∧
    WeightMatchesHodgeTate ι L (hf (n₀ * mC)) I.ν wt ∧ HasLocalFixedVectors π I.J ∧ IsAttachedHalfExponent π ι (hf (n₀ * mC)) I.R
end T
end ChangeOfWeight
