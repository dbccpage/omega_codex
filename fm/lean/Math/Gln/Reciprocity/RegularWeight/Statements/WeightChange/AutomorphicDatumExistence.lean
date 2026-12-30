import Gln.Reciprocity.RegularWeight.Statements.ChangeOfWeight.PatchedFunctorExistence
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.AutomorphicDatum
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.DegreeShifting
import Gln.Reciprocity.RegularWeight.Families.Patching.FiniteSlopeFunctor
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.LocalFamily
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.GaloisPoints.ChangeOfWeight
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.RefinedLimits
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.LocalBase
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.OneParameterDatum
import Gln.Reciprocity.RegularWeight.Families.SiegelStratum.GeneralLinearDatum
import Gln.Reciprocity.RegularWeight.Families.UnitTorsion.NoCompanionPoint
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.FramedDeformations.TangentSpaces
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.HeckeGenerators
import Gln.Reciprocity.RegularWeight.AutomorphicForms.AutomorphyLifting.CMFieldStatements
import Gln.Reciprocity.RegularWeight.AutomorphicForms.GeneralLinearCohomology.Statements
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.GaloisDatum
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.ReciprocityStatements
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter MvPolynomial
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅)
open IwahoriModel (Rank)
open ReciprocityAssembly.A (hyperspecialSubgroup hyperspecialAtResidueCharLevel)

noncomputable section
namespace ChangeOfWeight
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {Λ : AuxiliaryLocalData L l q U} {𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)} {J : LvJ L Rank.r} {hA : ℕ} [IsLocalRing (PS E hA)]
  {O' : Subring E} {LB : LocalDataAtP O'} {𝔇 : PatchedFunctor (PS E hA) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ U}

structure Twin (W : ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇) (𝒬b : GlobalLevelData Λ Rank.r (GLa L Rank.r)) (ιb : ∀ n, 𝒬.I n → 𝒬b.I n)
    (J' : LvJ L Rank.r) (K' : Subgroup (W.LA.G LB.m)) : Prop where
  ex : ∃ (P' : HeckeMonoidDatum (GLq L Rank.r) (W.LA.G LB.m) Unit) (𝔇' : PatchedFunctor (PS E hA) P'.Δ Unit U) (φ' : _) (ε' : _),
    P'.K = K' ∧ (P'.Δ : Set (W.LA.G LB.m)) = K' ∧ GeneralLinearAtP l W.j J' P' ∧
    IsPatchedFunctor (Y := GLLines L Rank.r) W.Pk.𝒟 P' IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp (MulEquiv.refl _) 𝔇' φ' ε' ∧ 𝔇'.I = maximalIdeal (PS E hA) ∧
    ∃ (Pkb : CochainPackage 𝒬b (maximalIdeal (PS E hA)) (GLq L Rank.r) (AdelicGLBiSet L Rank.r) W.η (cStd (OE E) q Rank.r))
      (ρR : ∀ n, 𝒬.R (maximalIdeal (PS E hA)) n →+* 𝒬b.R (maximalIdeal (PS E hA)) n)
      (ρ : ∀ n, 𝒬.WeylInvariantLevelRing (maximalIdeal (PS E hA)) n →+* 𝒬b.WeylInvariantLevelRing (maximalIdeal (PS E hA)) n) (τ : _) (τ' : _),
      (∀ n i, ρR n (𝒬.op _ n i) = 𝒬b.op _ n (ιb n i)) ∧ (∀ n a, ρR n (𝒬.o _ n a) = 𝒬b.o _ n a) ∧
      (∀ n z, ρR n (𝒬.δ (maximalIdeal (PS E hA)) n z).val = (𝒬b.δ (maximalIdeal (PS E hA)) n z).val ∧
        ρR n (𝒬.t (maximalIdeal (PS E hA)) n z).val = (𝒬b.t (maximalIdeal (PS E hA)) n z).val) ∧
      (∀ n r, InvariantRing.val _ _ (ρ n r) = ρR n (InvariantRing.val _ _ r)) ∧
      SemilinearNatMap W.Pk.𝒟 Pkb.𝒟 (fun n r r' => r' = ρ n r) τ ∧ SemilinearNatMap Pkb.𝒟 W.Pk.𝒟 (fun n r' r => r' = ρ n r) τ' ∧
      (∀ n X v, τ' n X (τ n X v) = v) ∧
      (∃ Dt : ℕ, ∀ j, Dt < j → KillsAllFiniteCohomology (Y := GLLines L Rank.r) Pkb.ℰ P' IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp j 1) ∧
      ∃ (𝔇b : PatchedFunctor (PS E hA) P'.Δ Unit U) (φb : _) (εb : _),
        IsPatchedFunctor (Y := GLLines L Rank.r) Pkb.𝒟 P' IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp (MulEquiv.refl _) 𝔇b φb εb ∧ 𝔇b.I = maximalIdeal (PS E hA)

def IsGenericOperatorValues (W : ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇) (lam : LB.Emb → Fin LB.m → ℤ) (val : LB.IwahoriDoubleCoset₃ → Ql l) : Prop :=
  ∀ (v : W.LA.V) (δ : ℕ → LB.IwahoriTorusMonoid), (∀ k ≤ LB.m, (W.D.φ (δ k) : W.LA.G LB.m) =
      W.LA.tor fun v' a => if v' = v ∧ a.val < k then 1 else 0) →
    let u : ℕ → Ql l := fun k => val (LB.cls (δ k)) *
      ∏ e ∈ Finset.univ.filter (fun e => W.LA.pl (W.D.em e) = v), (((LB.τ e LB.ϖp : O') : E) : Ql l) ^
        (∑ a ∈ Finset.univ.filter (fun a : Fin LB.m => a.val < k), lam e a.rev)
    let qv : Ql l := Ideal.absNorm (W.pa v).asIdeal
    (∀ k ≤ LB.m, u k ≠ 0) ∧ ∀ a < LB.m, ∀ b < LB.m, a ≠ b → qv ^ a * u (a + 1) / u a ≠ qv * (qv ^ b * u (b + 1) / u b)

def FrI (w : AdelicSymplecticBasics.Pl L) (γ : G) : Prop := ∃ P, TameTaylorWilesSystems.Ov w P ∧ IsFrob L P γ⁻¹
def DnW (ix : ∀ n, 𝒬.I n → AdelicSymplecticBasics.Pl L × ℕ × Bool) (Q : ℕ → FramedDeformation.TaylorWilesPrimes q) (n : ℕ) : Set G :=
  {γ | (∃ i, γ = ((Q n).φ i)⁻¹) ∨ ∃ a, FrI (ix n a).1 γ}
def HkP (ix : ∀ n, 𝒬.I n → AdelicSymplecticBasics.Pl L × ℕ × Bool) (n : ℕ) (w : AdelicSymplecticBasics.Pl L)
    (x : ℕ → 𝒬.WeylInvariantLevelRing (maximalIdeal (PS E hA)) n) : Prop :=
  ∃ a : Fin Rank.r → 𝒬.I n, (∀ k, ix n (a k) = (w, k.val + 1, true)) ∧
    (∀ k : Fin Rank.r, x (Rank.r - (k.val + 1)) = (-1) ^ (k.val + 1) *
      (Ideal.absNorm w.asIdeal : 𝒬.WeylInvariantLevelRing _ n) ^ ((k.val + 1) * k.val / 2) * 𝒬.tW _ n (X (a k))) ∧
    x Rank.r = 1 ∧ ∀ e > Rank.r, x e = 0

omit [Rank] in
def DegreeShiftingAtEveryWeight {m : ℕ} (ι : Ql l ≃+* ℂ) (J' : LvJ L m) {S : Finset (AdelicSymplecticBasics.Pl L)} (θ' : IxS m S → OE E) (T : Finset (Ideal Zb))
    (box : ℕ → TorsionLocalCondition l (Fin m)) (R' : AutomorphyLiftingStatement.Rep m (Ol l)) (ε' : ℝ → ℝ) (Cw : ℕ → Set (AdelicSymplecticBasics.Pl L)) (Q : ℕ → FramedDeformation.TaylorWilesPrimes q)
    (Y : ∀ n, TaylorWilesLevelData E L m q n (GLa L m) (levelAwayFromPrime l J') (sphericalHeckeMultiset m S)) {dL : ℕ} (cc : Fin dL → Fin dL) (EllOk : ℕ → Prop)
    (OkE : ℕ → Finset ℤ → Prop) : Prop :=
  ∀ (A : ℕ) (wt : (L →+* ℂ) → Fin m → ℤ) (V : Type) [AddCommGroup V] [Module ℂ V] (ρC : Representation ℂ (GLq L m) V)
    (d : ℕ) (W : levelArithmeticSubgroup l J' →* Matrix (Fin d) (Fin d) (OE E)),
    (∀ τ i, |wt τ i| ≤ A) → (∀ τ, Antitone (wt τ)) → AutomorphicCohomology.IsWt wt ρC → LatOf ι ρC W →
  ∃ (s N₁ : ℕ) (Kf : ℕ → ℝ → ℕ → ℕ) (𝓔 : Finset ℤ) (Γ : MvPolynomial (Option (Fin dL × Fin m)) ℤ),
    NonvanishingAtGenericRoots l cc 𝓔 Γ ∧ (m : ℤ) - 1 ∉ 𝓔 ∧ OkE A 𝓔 ∧ ∀ n, ∀ b ≤ n,
  ∃ bad : Finset ℕ, ∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ bad → EllOk ℓ →
    ∀ (w : Fin dL → AdelicSymplecticBasics.Pl L) (ix : Fin dL × Fin m → (Y n).I), Function.Injective w →
      (∀ v : AdelicSymplecticBasics.Pl L, (ℓ : 𝓞 L) ∈ v.asIdeal ↔ v ∈ Set.range w) → (∀ k, w (cc k) = UnitaryLift.cP (w k)) →
      (∀ z, ((Y n).inj (ix z)).1.1 = w z.1 ∧ ((Y n).inj (ix z)).2 = z.2) →
    ∃ 𝔍 : Fin (s + 1) → Ideal (Y n).T₁, DegreeShiftingOneLevel W θ' T (box A) R' N₁ ε' Kf (Cw n) b (Q n) (Y n)
      (aeval (fun o : Option (Fin dL × Fin m) => o.elim (ℓ : MvPolynomial (Y n).I (OE E)) fun z => X (ix z)) Γ) 𝔍

namespace T
omit [Rank] in
def AutDatEx : Prop := ∀ [Rank] (l : ℕ) [Fact l.Prime] (E : Cf l) (L : Fld) [NumberField L] [IsCMField L] (q : ℕ)
  (U : Ultrafilter ℕ) (Λ : AuxiliaryLocalData L l q U) (𝒬 𝒬b : GlobalLevelData Λ Rank.r (GLa L Rank.r)) (ix : ∀ n, 𝒬.I n → AdelicSymplecticBasics.Pl L × ℕ × Bool)
  (ixb : ∀ n, 𝒬b.I n → AdelicSymplecticBasics.Pl L × ℕ × Bool) (ιb : ∀ n, 𝒬.I n → 𝒬b.I n) (J : LvJ L Rank.r) (S : Finset (AdelicSymplecticBasics.Pl L))
  (hA : ℕ) [IsLocalRing (PS E hA)] (O' : Subring E) [IsLocalRing O'] [Algebra O' (PS E hA)] (LB : LocalDataAtP O')
  (𝔇 : PatchedFunctor (PS E hA) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ U) (W : ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇) (s₀ : ℕ) (ϖ : O') (hL : LocalHypotheses₂ LB s₀ ϖ)
  (eb : LB.Emb ≃ (L →+* Ql l)) (iw : Prop) (J' : LvJ L Rank.r) (K' : Subgroup (W.LA.G LB.m))
  (ι : Ql l ≃+* ℂ) (D : FramedDeformation.GlobalLiftingData l E Rank.r) (R' : AutomorphyLiftingStatement.Rep Rank.r (Ol l)) (θ' : IxS Rank.r S → OE E) (Q : ℕ → FramedDeformation.TaylorWilesPrimes q)
  (Y : ∀ n, TaylorWilesLevelData E L Rank.r q n (GLa L Rank.r) (levelAwayFromPrime l J') (sphericalHeckeMultiset Rank.r S)) (ιx : ∀ n, (Y n).I → 𝒬b.I n)
  (Iw : Set (AdelicSymplecticBasics.Pl L)) (Cw : ℕ → Set (AdelicSymplecticBasics.Pl L)) (box : ℕ → TorsionLocalCondition l (Fin Rank.r)) (CA : ℕ → FramedDeformation.BlockLocalCondition l Rank.r)
  (JA : ℕ → Ideal D.R₀.R) (ε' : ℝ → ℝ) (δ₀ : ℝ) (K₀ dL : ℕ) (cc : Fin dL → Fin dL) (EllOk : ℕ → Prop)
  (OkE : ℕ → Finset ℤ → Prop) (Ig : Type) [Finite Ig] (Nr : Ig → ℕ → Fin dL → Set G)
  (Wt : Type) [Countable Wt] (lam : Wt → LB.Emb → Fin LB.m → ℤ) (hlam : ∀ μ e, Antitone (lam μ e))
  (Iμ : Wt → Ideal (PS E hA)) (Aμ : Wt → ℕ) (Vμ : Wt → ProfiniteCoefficientModule (PS E hA) LB.IwahoriTorusMonoid)
  (Ref : Wt → PolarisedDeformation.Pt D.R₀ → (LB.IwahoriDoubleCoset₃ → Ql l) → Prop) (x₀ : (ℕ → G) → Ql l) (u : PS E hA)
  (𝒦 𝒦₀ : DeltaFunctor (𝔇.Tr l) (ProfiniteCoefficientModule (PS E hA) LB.IwahoriTorusMonoid)),
  FiniteDimensional ℚ_[l] E → 0 < Rank.r → (∀ (σ : L →+* Ql l) x, σ x ∈ E) → (U : Filter ℕ) ≤ atTop →
  ((iw ∧ J' = J ∧ K' = W.LA.SemilocalIwahoriSubgroup LB.m) ∨ (¬ iw ∧ J' = hyperspecialAtResidueCharLevel l J ∧ K' = hyperspecialSubgroup W.LA LB.m)) →
  (∀ w ∈ UnitaryTraceFormula.ovP L l, J w = AutomorphicRepresentationsGL.Iw w Rank.r) →
  IsHyperspecialOutsideLevel l J' S → GeneralLinearGlobalData 𝒬 J ix → GeneralLinearGlobalData 𝒬b J ixb → Twin W 𝒬b ιb J' K' → 𝔇.I = maximalIdeal (PS E hA) →
  (∀ a, W.η a ∈ maximalIdeal (PS E hA)) → (∀ x, algebraMap O' (PS E hA) (W.D.oe x) = MvPowerSeries.C x) →
  (∀ e (x : L), eb e x = ((W.LA.τ (W.D.em e) ((W.κa _).symm (algebraMap L _ x)) : E) : Ql l)) →
  (∃ e : ℕ, 0 < e ∧ ∃ w : O'ˣ, ((l : ℕ) : O') = ϖ ^ e * w) → (∀ n a, ixb n (ιb n a) = ix n a) →
  (∀ n a, (ix n a).2.2 = true ∧ 0 < (ix n a).2.1 ∧ (ix n a).1 ∈ Cw n ∧ ∃ y, ((Y n).inj y).1.1 = (ix n a).1) →
  (∀ n y, ((Y n).inj y).1.1 ∈ Cw n → ∃ a, ix n a = (((Y n).inj y).1.1, ((Y n).inj y).2.val + 1, true)) →
  (∀ n, Function.Injective (ix n) ∧ Function.Injective (ixb n) ∧ Function.Injective (Q n).φ) →
  (∀ n, (Q n).Ok l n D.F D.L D.T ∧ TwOf (Y n) (Q n) Iw ∧ (Y n).w = Λ.w n ∧ HEq (Y n).ϖ (Λ.π n) ∧ HEq (Y n).u (Λ.u n) ∧
    (∀ a, ixb n (ιx n a) = (((Y n).inj a).1.1, ((Y n).inj a).2.val + 1, true)) ∧
    ∀ i, l ^ n ∣ Ideal.absNorm ((Y n).w i).asIdeal - 1 ∧ IsFrob L ((Q n).P i) ((Q n).φ i) ∧
      δ₀ ≤ ‖(gen R' ((Q n).φ i)).val.charpoly.discr‖) →
  ¬ D.pol → D.L = L → D.F = kp L → (∀ g ∈ Gal L, (D.R' g).toBlocks₁₁.map ((↑) : OE E → Ql l) = (gen R' g).val) →
  (∀ x, IsHeckeEigenvalueOfRep R' x.1.1 (x.2.val + 1) (θ' x)) →
  (∀ A, TrT (box A) ∧ LimitClosureCondition (bothBlocksCondition (box A)) (CA A) False D.F D.L (fun g => D.a g) ∧ FramedDeformation.GlobalLiftingData.Ok { D with J := JA A } ∧
    ∀ y : PolarisedDeformation.Pt D.R₀, y ∈ PolarisedDeformation.V D.R₀ (JA A) ↔ ∀ P : D.T, (l : Zb) ∈ P.1 → CA A D.L P.1 fun g => (D.ρ (Sum.inl P) g).map y) →
  (∀ ε > 0, 0 < ε' ε) → 0 < K₀ → ‖(l : Ql l)‖ ^ K₀ < δ₀ →
  DegreeShiftingAtEveryWeight ι J' θ' D.T box R' ε' Cw Q Y cc EllOk OkE →
  (∀ i n (bad : Finset ℕ), ∃ ℓ : ℕ, ℓ.Prime ∧ ℓ ∉ bad ∧ EllOk ℓ ∧ ∃ w : Fin dL → AdelicSymplecticBasics.Pl L, Function.Injective w ∧
    (∀ v : AdelicSymplecticBasics.Pl L, (ℓ : 𝓞 L) ∈ v.asIdeal ↔ v ∈ Set.range w) ∧ (∀ k, w (cc k) = UnitaryLift.cP (w k)) ∧
    ∀ k, Ideal.absNorm (w k).asIdeal = ℓ ∧ (∃ a, (ix n a).1 = w k) ∧ {γ | FrI (w k) γ ∧ γ ∈ Nr i n k}.Infinite) →
  (∀ μ, hL.IsStd (lam μ) (hlam μ) (Iμ μ) (Vμ μ) ∧ ∀ e a, |lam μ e a| ≤ Aμ μ) →
  IsAnchoredToCones 𝔇 LB.t0c u l 𝒦 → IsAnchoredToPlainComplexes 𝔇 l 𝒦₀ →
  ∃ (𝒜 : AutDat E Rank.r q 1 D U (fun _ => 1) Q (DnW ix Q) (PS E hA) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ Wt Vμ (fun μ => JA (Aμ μ)) Ref x₀)
    (_ : 𝒜.𝔇 = 𝔇) (thn : ∀ n, G → ℕ → 𝒬.WeylInvariantLevelRing (maximalIdeal (PS E hA)) n) (ℓ : Ig → ℕ → ℕ),
    𝒜.t = LB.t0c ∧ 𝒜.u = u ∧ HEq 𝒜.𝒦 𝒦 ∧ HEq 𝒜.𝒦₀ 𝒦₀ ∧ 𝒜.g = 1 ∧ (∀ i b, 𝒜.η i b = W.η i) ∧
    HEq 𝒜.Th (fun (γ : ℕ → G) (e : ℕ) => algebraMap (∀ n, 𝔇.H n) (𝔇.Tr l) fun n => W.φ n (C (thn n (γ n) e))) ∧
    (∀ γ, 𝒜.X γ = -𝒜.Th γ (Rank.r - 1)) ∧
    (∀ n i, (∀ k : Fin Rank.r, 𝒬.IsElementarySymmetricInvariant _ n i (k.val + 1) ((-1) ^ (k.val + 1) * thn n ((Q n).φ i)⁻¹ (Rank.r - (k.val + 1)))) ∧
      thn n ((Q n).φ i)⁻¹ Rank.r = 1 ∧ ∀ e > Rank.r, thn n ((Q n).φ i)⁻¹ e = 0) ∧
    (∀ n, ∀ γ ∈ DnW ix Q n, (∃ i, γ = ((Q n).φ i)⁻¹) ∨ ∃ a, FrI (ix n a).1 γ ∧ HkP ix n (ix n a).1 (thn n γ)) ∧
    (∀ n a, ∃ γ, FrI (ix n a).1 γ ∧ HkP ix n (ix n a).1 (thn n γ)) ∧
    (∀ n g e, g ∉ DnW ix Q n → thn n g e = 0) ∧
    (∀ ε, ε ≤ ‖(l : Ql l)‖ ^ K₀ → 𝒜.rad ε = ε' ε) ∧
    (∀ γ, (∀ n, γ n ∈ Gal L) → ∀ e, Tendsto (fun n => ((gen R' (γ n)).val.charpoly.coeff e : Ql l)) (U : Filter ℕ)
      (nhds (𝒜.th₀ γ e))) ∧
    (∀ μ (val : LB.IwahoriDoubleCoset₃ → Ql l), iw ∨ IsGenericOperatorValues W (lam μ) val → eval₂ (algebraMap (OE E) (Ql l)) val (𝒜.dlP μ) ≠ 0) ∧
    (∀ μ, OkE (Aμ μ) (𝒜.𝓔 μ)) ∧
    ∃ (eI : Ig ≃ 𝒜.Ig) (hd : 𝒜.dL = dL), (∀ k, (𝒜.cc k).cast hd = cc (k.cast hd)) ∧
      ∀ i, Tendsto (fun n => (ℓ i n : Ql l)) (U : Filter ℕ) (nhds (𝒜.qL (eI i))) ∧
        ∀ n k, 𝒜.γg (eI i) k n ∈ Nr i n (k.cast hd) ∧ ∃ w : AdelicSymplecticBasics.Pl L, FrI w (𝒜.γg (eI i) k n) ∧
          Ideal.absNorm w.asIdeal = ℓ i n
end T
end ChangeOfWeight
end
end
section

open ChangeOfWeight NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation
open ArithmeticGroupCohomology (GLa)
open IwahoriModel (Rank)
open NormFunctor (LvJ)
open scoped Classical

noncomputable section
namespace ChangeOfWeight
structure PlaceComparison {l : ℕ} [Fact l.Prime] {E : Cf l} {O' : Subring E} {LB : LocalDataAtP O'} {LA : Classicality.LocalDataAtPrime l (OE E) E}
    (D : PhiModuleTheory.D.LocalDataDictionary O' LB LA) {R : Type} [CommRing R] (Pd : PlacesOverPData l LB.m R LB.Emb LB.IwahoriDoubleCoset₃) : Type where
  pv : Pd.V ≃ LA.V
  tU : ∀ v, ∀ i ≤ LB.m, ∃ δ : LB.IwahoriTorusMonoid, Pd.tU v i = LB.cls δ ∧
    (D.φ δ : LA.G LB.m) = LA.tor fun v' a => if v' = pv v ∧ a.val < i then 1 else 0
  ex : ∀ t, (∀ v, Pd.ex t v 0 = 0) ∧ ∃ δ : LB.IwahoriTorusMonoid, LB.cls δ = t ∧ (D.φ δ : LA.G LB.m) =
    LA.tor fun v' a => ∑ i : Fin (LB.m + 1), if a.val < i.val then (Pd.ex t (pv.symm v') i : ℤ) else 0
  em : ∀ v, Set.BijOn (Pd.em v) (Pd.T v) {e | LA.pl (D.em e) = pv v}
  π : ∀ v, ∀ δ ∈ Pd.T v, Pd.π v δ = (((LB.τ (Pd.em v δ) LB.ϖp : O') : E) : Ql l)
  q : ∀ v, Nat.card (LA.Ov (pv v) ⧸ Ideal.span {(⟨LA.ϖ (pv v), (LA.mem _).1⟩ : LA.Ov (pv v))}) = l ^ Pd.f v

namespace T
def AdjacentSwapsPreserveGood : Prop := ∀ [Rank] (l : ℕ) [Fact l.Prime] (E : Cf l) (L : Fld) [NumberField L] [IsCMField L] (q : ℕ)
  (U : Ultrafilter ℕ) (Λ : Classicality.AuxiliaryLocalData L l q U) (𝒬 : Classicality.GlobalLevelData Λ Rank.r (GLa L Rank.r)) (J : LvJ L Rank.r) (hA : ℕ)
  [IsLocalRing (PS E hA)] (O' : Subring E) [IsLocalRing O'] (LB : LocalDataAtP O') (𝔇 : PatchedFunctor (PS E hA) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ U)
  (W : Classicality.ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇) (s : ℕ) (ϖ : OE E) [Algebra O' (PS E hA)] (I : Ideal (PS E hA))
  (R : Type) [CommRing R] (Pd : PlacesOverPData l LB.m R LB.Emb LB.IwahoriDoubleCoset₃) (_ : PlaceComparison W.D Pd) (hL : LocalHypotheses₂ LB s (W.D.oe ϖ))
  (lam : LB.Emb → Fin LB.m → ℤ) (hlam : ∀ e, Antitone (lam e)) (V : ProfiniteCoefficientModule (PS E hA) LB.IwahoriTorusMonoid)
  (𝒦 : DeltaFunctor (𝔇.Tr l) (ProfiniteCoefficientModule (PS E hA) LB.IwahoriTorusMonoid)) (δ : ℕ) (z : 𝔇.Tr l →+* Ql l),
  IsNoetherianRing (PS E hA) → Finite (PS E hA ⧸ maximalIdeal (PS E hA)) →
  (∃ (e : ℕ) (w : O'ˣ), 0 < e ∧ ((l : ℕ) : O') = W.D.oe ϖ ^ e * w) →
  (∀ x, algebraMap O' (PS E hA) (W.D.oe x) = MvPowerSeries.C x) → hL.IsStd lam hlam I V → IsAnchoredToPlainComplexes 𝔇 l 𝒦 →
  (∀ f : 𝔇.Tr l, ∃ g ∈ Subring.closure (PrimeToPHeckeImage 𝔇 l ∪ Set.range (𝔇.utT l)), ∃ N : ℕ,
    ∀ j (v : 𝒦.K j V), (((l : ℕ) : 𝔇.Tr l) ^ N * f) • v = g • v) →
  (∀ j, IsFiniteAfterInvertingP (𝔇.alg l) l (𝒦.K j V)) → (∀ o : OE E, z (𝔇.alg l (MvPowerSeries.C o)) = (o : Ql l)) →
  Good 𝒦 V (RingHom.ker z) δ → Pd.IsMultiplicativelyDetermined (fun t => z (𝔇.utT l t)) ∧
  ∀ u', Pd.IsAdjacentSwap lam (fun t => z (𝔇.utT l t)) u' → ∃ z' : 𝔇.Tr l →+* Ql l, (∀ f ∈ PrimeToPHeckeImage 𝔇 l, z' f = z f) ∧
    (∀ t, z' (𝔇.utT l t) = u' t) ∧ Good 𝒦 V (RingHom.ker z') δ
def UValuesNonzeroAtSupport : Prop := ∀ [Rank] (l : ℕ) [Fact l.Prime] (E : Cf l) (L : Fld) [NumberField L] [IsCMField L] (q : ℕ)
  (U : Ultrafilter ℕ) (Λ : Classicality.AuxiliaryLocalData L l q U) (𝒬 : Classicality.GlobalLevelData Λ Rank.r (GLa L Rank.r)) (J : LvJ L Rank.r) (hA : ℕ)
  [IsLocalRing (PS E hA)] (O' : Subring E) [IsLocalRing O'] (LB : LocalDataAtP O') (𝔇 : PatchedFunctor (PS E hA) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ U)
  (W : Classicality.ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇) (s : ℕ) (ϖ : OE E) [Algebra O' (PS E hA)] (I : Ideal (PS E hA))
  (R : Type) [CommRing R] (Pd : PlacesOverPData l LB.m R LB.Emb LB.IwahoriDoubleCoset₃) (_ : PlaceComparison W.D Pd) (hL : LocalHypotheses₂ LB s (W.D.oe ϖ))
  (lam : LB.Emb → Fin LB.m → ℤ) (hlam : ∀ e, Antitone (lam e)) (V : ProfiniteCoefficientModule (PS E hA) LB.IwahoriTorusMonoid)
  (𝒦 : DeltaFunctor (𝔇.Tr l) (ProfiniteCoefficientModule (PS E hA) LB.IwahoriTorusMonoid)) (z : 𝔇.Tr l →+* Ql l) [(RingHom.ker z).IsPrime],
  IsNoetherianRing (PS E hA) → Finite (PS E hA ⧸ maximalIdeal (PS E hA)) →
  (∃ (e : ℕ) (w : O'ˣ), 0 < e ∧ ((l : ℕ) : O') = W.D.oe ϖ ^ e * w) →
  (∀ x, algebraMap O' (PS E hA) (W.D.oe x) = MvPowerSeries.C x) → hL.IsStd lam hlam I V → IsAnchoredToPlainComplexes 𝔇 l 𝒦 →
  (∀ f : 𝔇.Tr l, ∃ g ∈ Subring.closure (PrimeToPHeckeImage 𝔇 l ∪ Set.range (𝔇.utT l)), ∃ N : ℕ,
    ∀ j (v : 𝒦.K j V), (((l : ℕ) : 𝔇.Tr l) ^ N * f) • v = g • v) →
  (∀ j, IsFiniteAfterInvertingP (𝔇.alg l) l (𝒦.K j V)) → (∀ o : OE E, z (𝔇.alg l (MvPowerSeries.C o)) = (o : Ql l)) →
  𝒦.Sup (RingHom.ker z) V → Pd.IsMultiplicativelyDetermined (fun t => z (𝔇.utT l t)) ∧ ∀ t, z (𝔇.utT l t) ≠ 0
def HeckeOperatorMonomial₂ : Prop := ∀ [Rank] (l : ℕ) [Fact l.Prime] (E : Cf l) (L : Fld) [NumberField L] [IsCMField L] (q : ℕ)
  (U : Ultrafilter ℕ) (Λ : Classicality.AuxiliaryLocalData L l q U) (𝒬 : Classicality.GlobalLevelData Λ Rank.r (GLa L Rank.r)) (J : LvJ L Rank.r) (hA : ℕ)
  [IsLocalRing (PS E hA)] (O' : Subring E) (LB : LocalDataAtP O') (𝔇 : PatchedFunctor (PS E hA) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ U)
  (W : Classicality.ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇) (R : Type) [CommRing R] (Pd : PlacesOverPData l LB.m R LB.Emb LB.IwahoriDoubleCoset₃) (_ : PlaceComparison W.D Pd)
  (t : LB.IwahoriDoubleCoset₃) (n : ℕ) (a : FiniteCoefficientModule (PS E hA) LB.IwahoriTorusMonoid) (j : ℕ) (x : (𝔇.D n a).X j),
  𝔇.ut n t • x = (∏ v, ∏ i : Fin (LB.m + 1), 𝔇.ut n (Pd.tU v i) ^ Pd.ex t v i) • x
end T
end ChangeOfWeight
end
end
section

open ChangeOfWeight NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation
open AdelicSymplecticBasics (Fv)
open ArithmeticGroupCohomology (GLa)
open IwahoriModel (Rank)
open NormFunctor (LvJ)
open scoped Classical Matrix

noncomputable section
namespace ChangeOfWeight
structure PlaceGaloisData {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] {O' : Subring E} {LB : LocalDataAtP O'}
    {LA : Classicality.LocalDataAtPrime l (OE E) E} (pa : LA.V → AdelicSymplecticBasics.Pl L) (κa : ∀ v, LA.K v ≃+* Fv L (pa v)) (Dc : PhiModuleTheory.D.LocalDataDictionary O' LB LA)
    (D : GlobalLiftingData l E LB.m) (cx : G) (Pd : PlacesOverPData l LB.m D.R₀.R LB.Emb LB.IwahoriDoubleCoset₃) (C : PlaceComparison Dc Pd) : Type where
  PT : Pd.V → D.T
  b : Pd.V → Bool
  jj : Pd.V → Qb →+* Ql l
  hL : D.L = L
  hk : Pd.k = L
  hP : ∀ v, Pd.P v = (PT v).1
  hρ : ∀ v h, Pd.ρ v h = if b v then (D.ρ (Sum.inl (PT v)) h).toBlocks₁₁ else (D.ρ (Sum.inl (PT v)) h).toBlocks₂₂
  hj : ∀ v x, jj v x = if b v then Pd.j v x else Pd.j v (cx x)
  pl : ∀ v (x : 𝓞 L), x ∈ (pa (C.pv v)).asIdeal ↔ ‖jj v ((x : L) : Qb)‖ < 1
  epl : ∀ v δ, LA.pl (Dc.em (Pd.em v δ)) = C.pv v
  val : ∀ v δ (x : L), ((LA.τ (Dc.em (Pd.em v δ)) ((κa _).symm (algebraMap L _ x)) : E) : Ql l) = δ (jj v (x : Qb))
  pair : ∀ v, ∃ v', PT v' = PT v ∧ b v' = !b v

variable {p : ℕ} [Fact p.Prime]
def PlacesOverPData.DeR {m : ℕ} {R Em Tp : Type} [CommRing R] (Pd : PlacesOverPData p m R Em Tp) (y : R →+* PadicHodge.Qp p) : Prop :=
  ∀ v, ∃ (E' : Cf p) (_ : FiniteDimensional ℚ_[p] E') (ρ₁ : PadicHodge.Γ p → GL (Fin m) (PadicHodge.OE E')) (β : GL (Fin m) (PadicHodge.Qp p)),
    (∀ γ ∈ Pd.H v, (Pd.ρ v (PadicHodge.res (Pd.j v) γ)).map y * β.val = β.val * (ρ₁ γ).val.map (PadicHodge.OE E').val) ∧
    PeriodModule.Rp (Pd.H v) (fun h => (ρ₁ h).val) ∧ ∀ δ, ∃ wt, PhiModuleTheory.T.DBs (PadicHodge.toL ρ₁) δ wt
structure PlacesOverPData.Diag {m : ℕ} {R Em Tp : Type} [CommRing R] (Pd : PlacesOverPData p m R Em Tp) {E : Cf p} (y : R →+* PadicHodge.Qp p)
    (S : Finset Em) (χ : Pd.V → Fin m → PadicHodge.Γ p → (PadicHodge.OE E)ˣ) (α : Pd.V → Fin m → PadicHodge.Qp p)
    (wt : Pd.V → PadicHodge.Γ p → Fin m → ℤ) : Prop where
  cr : ∀ v l, Classicality.IsCrystallineCharacter (Pd.H v) (Pd.f v) (χ v l) (α v l) fun δ => wt v δ l
  cj : ∀ v, ∃ β : GL (Fin m) (PadicHodge.Qp p), ∀ γ ∈ Pd.H v, (Pd.ρ v (PadicHodge.res (Pd.j v) γ)).map y * β.val =
    β.val * Matrix.diagonal fun l => (((χ v l γ : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) : PadicHodge.Qp p)
  ind : Pd.Ind α
  one : ∀ v, (∀ h ∈ Pd.H v, ∀ l, (p : PadicHodge.OE E) ∣ ((χ v l h : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) - 1) ∧
    ∀ h ∈ Pd.H v, (p : ℤ_[p]) ∣ PadicHodge.chi h - 1
  ord : ∀ v δ, (Pd.em v δ ∈ S → StrictMono (wt v δ)) ∧ (Pd.em v δ ∉ S → StrictAnti (wt v δ))

structure PlaceLocalFieldProperties {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] {m : ℕ} (LA : Classicality.LocalDataAtPrime l (OE E) E)
    (pa : LA.V → AdelicSymplecticBasics.Pl L) (κa : ∀ v, LA.K v ≃+* Fv L (pa v)) (D : GlobalLiftingData l E m) (cx : G) : Prop where
  ind : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∃ j : Qb →+* Ql l, PadicHodge.Ind j P
  rd : ∀ (v : LA.V) (j : Qb →+* Ql l) (P : Ideal Zb) (f : ℕ), (∀ x : 𝓞 L, x ∈ (pa v).asIdeal ↔ ‖j ((x : L) : Qb)‖ < 1) →
    PadicHodge.Ind j P → Nat.card (LA.Ov v ⧸ Ideal.span {(⟨LA.ϖ v, (LA.mem v).1⟩ : LA.Ov v)}) = l ^ f →
    PeriodModule.RDx (PadicHodge.localGaloisComap j L P) f ∧ ∀ e, LA.pl e = v →
      ‖((LA.τ e (LA.ϖ (LA.pl e) : LA.K (LA.pl e)) : E) : Ql l)‖ ^ LA.d v = ‖(l : Ql l)‖ ^ f
  cpl : ∀ (v : LA.V) (j : Qb →+* Ql l), (∀ x : 𝓞 L, x ∈ (pa v).asIdeal ↔ ‖j ((x : L) : Qb)‖ < 1) →
    ∃ Φ : LA.K v →ₐ[ℚ_[l]] Ql l, (∀ x : L, Φ ((κa v).symm (algebraMap L _ x)) = j x) ∧
      ∀ y, Φ y ∈ IntermediateField.adjoin ℚ_[l] (Set.range fun x : L => j x)
  rep : ∀ v, ∃ P ∈ D.T, (l : Zb) ∈ P ∧ ∃ b : Bool, ∀ j : Qb →+* Ql l, PadicHodge.Ind j P → ∀ x : 𝓞 L,
    x ∈ (pa v).asIdeal ↔ ‖j (if b then ((x : L) : Qb) else cx ((x : L) : Qb))‖ < 1
  card : ∀ v, ∃ f, Nat.card (LA.Ov v ⧸ Ideal.span {(⟨LA.ϖ v, (LA.mem v).1⟩ : LA.Ov v)}) = l ^ f

namespace T
def PlaceLocalFieldTheory : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) [FiniteDimensional ℚ_[l] E] (L : Fld) [NumberField L] [IsCMField L]
  (m : ℕ) (LA : Classicality.LocalDataAtPrime l (OE E) E) (pa : LA.V → AdelicSymplecticBasics.Pl L) (κa : ∀ v, LA.K v ≃+* Fv L (pa v)) (D : GlobalLiftingData l E m) (cx : G),
  D.Ok → D.L = L → Classicality.IsLocA LA pa κa → AutomorphicRepresentationsGL.IsCx cx → PlaceLocalFieldProperties LA pa κa D cx
def PlaceDataExists : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) [FiniteDimensional ℚ_[l] E] (L : Fld) [NumberField L] [IsCMField L]
  (O' : Subring E) (LB : LocalDataAtP O') (LA : Classicality.LocalDataAtPrime l (OE E) E) (pa : LA.V → AdelicSymplecticBasics.Pl L) (κa : ∀ v, LA.K v ≃+* Fv L (pa v))
  (Dc : PhiModuleTheory.D.LocalDataDictionary O' LB LA) (D : GlobalLiftingData l E LB.m) (cx : G) (j₀ : D.T → Bool → Qb →+* Ql l),
  (∀ P : D.T, (l : Zb) ∈ P.1 → ∀ b, PadicHodge.Ind (j₀ P b) P.1) → D.Ok → D.L = L → Classicality.IsLocA LA pa κa → AutomorphicRepresentationsGL.IsCx cx →
  (∀ (σ : L →+* Ql l) x, σ x ∈ E) → (∀ v (x : ℚ), κa v (algebraMap ℚ_[l] (LA.K v) x) = x) →
  (∀ e e', LA.pl e = LA.pl e' → (∀ x : ∀ v, LA.K v, LA.τ e (x _) = LA.τ e' (x _)) → e = e') →
  (∀ t : LB.IwahoriDoubleCoset₃, ∃ (δ : LB.IwahoriTorusMonoid) (a : LA.V → Fin LB.m → ℤ), LB.cls δ = t ∧ (∀ v, Antitone (a v) ∧ 0 ≤ a v) ∧
    (Dc.φ δ : LA.G LB.m) = LA.tor a) →
  (∀ a : LA.V → Fin LB.m → ℤ, (∀ v, Antitone (a v) ∧ 0 ≤ a v) → ∃ δ : LB.IwahoriTorusMonoid, (Dc.φ δ : LA.G LB.m) = LA.tor a) →
  (∀ v, (Finset.univ.filter fun e => LA.pl e = v).card = LA.d v) → PlaceLocalFieldProperties LA pa κa D cx →
  ∃ (Pd : PlacesOverPData l LB.m D.R₀.R LB.Emb LB.IwahoriDoubleCoset₃) (C : PlaceComparison Dc Pd) (Gl : PlaceGaloisData pa κa Dc D cx Pd C), Pd.Ok E ∧
    (∀ v, Pd.j v = j₀ (Gl.PT v) (Gl.b v)) ∧ (∀ v, (l : Zb) ∈ (Gl.PT v).1) ∧
    (∀ P : D.T, (l : Zb) ∈ P.1 → ∀ b, ∃! v, Gl.PT v = P ∧ Gl.b v = b) ∧
    (∀ v δ δ', Pd.em v δ = Pd.em v δ' → Classicality.SameFixedFieldEmbedding (Pd.H v) δ δ') ∧
    (∀ v, ∀ δ ∈ Pd.T v, Pd.π v δ ≠ 0) ∧
    (∀ v v' (i i' : Fin (LB.m + 1)), 0 < i.val → Pd.tU v i = Pd.tU v' i' → v = v' ∧ i = i') ∧
    (∀ v (i : Fin (LB.m + 1)) v' i', 0 < i.val → Pd.ex (Pd.tU v i) v' i' = if v' = v ∧ i' = i then 1 else 0) ∧
    ∀ v v' i', Pd.ex (Pd.tU v 0) v' i' = 0
variable (p)
def RefinedLimitWeightsAtDiagonal : Prop := ∀ (E : Cf p) [FiniteDimensional ℚ_[p] E] (m : ℕ) (R Em Tp : Type) [CommRing R]
  (Pd : PlacesOverPData p m R Em Tp) (y : R →+* PadicHodge.Qp p) (S : Finset Em) (χ : Pd.V → Fin m → PadicHodge.Γ p → (PadicHodge.OE E)ˣ)
  (α : Pd.V → Fin m → PadicHodge.Qp p) (wt : Pd.V → PadicHodge.Γ p → Fin m → ℤ) (w : Em → Fin m → ℤ) (v : Pd.V) (a : ℕ → PadicHodge.Qp p),
  Pd.Ok E → (∀ δ δ', Pd.em v δ = Pd.em v δ' → Classicality.SameFixedFieldEmbedding (Pd.H v) δ δ') → Pd.Diag y S χ α wt →
  (∀ i ≤ m, a i = ∏ l : Fin m, if l.val < i then α v l else 1) →
  LimAt (Pd.H v) (Pd.f v) (Pd.T v) (Pd.π v) (fun γ => (Pd.ρ v (PadicHodge.res (Pd.j v) γ)).map y) (Pd.hw w v) a →
  ∀ δ, Pd.em v δ ∈ S → Pd.hw w v δ = wt v δ
end T
end ChangeOfWeight
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NumberField
open ArithmeticGroupCohomology (GLa)
open IwahoriModel (Rank)

noncomputable section
namespace ChangeOfWeight
namespace T

def NormalisedHeckeSlopeBound : Prop := ∀ [Rank] (l : ℕ) [Fact l.Prime] (E : Cf l) (L : Fld) [NumberField L] [IsCMField L] (q : ℕ)
  (U : Ultrafilter ℕ) (Λ : AuxiliaryLocalData L l q U) (𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)) (J : NormFunctor.LvJ L Rank.r) (hA : ℕ)
  [IsLocalRing (PS E hA)] {O' : Subring E} (LB : LocalDataAtP O') (𝔇 : PatchedFunctor (PS E hA) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ U)
  (W : ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇) (lam : LB.Emb → Fin LB.m → ℤ) (val : LB.IwahoriDoubleCoset₃ → Ql l) (κ : ℝ) (gap : ℕ), 0 < κ →
  (∀ e, Antitone (lam e)) →
  (∀ v : W.LA.V, ∃ e, W.LA.pl (W.D.em e) = v ∧ (∀ a b : Fin LB.m, a < b → lam e b + gap ≤ lam e a) ∧
    ‖(((LB.τ e LB.ϖp : O') : E) : Ql l)‖ ^ gap < κ ^ 2) →
  (∀ (v : W.LA.V) (δ : LB.IwahoriTorusMonoid) (k : ℕ), k ≤ LB.m →
    (W.D.φ δ : W.LA.G LB.m) = W.LA.tor (fun v' a => if v' = v ∧ a.val < k then 1 else 0) →
    κ ≤ ‖val (LB.cls δ)‖ ∧ ‖val (LB.cls δ)‖ ≤ 1) →
  IsGenericOperatorValues W lam val

def SlopeFac : Prop := ∀ (p : ℕ) [Fact p.Prime] (A Δ Tp : Type) [CommRing A] [Monoid Δ] [One Tp] (U : Ultrafilter ℕ)
  (𝔇 : ChangeOfWeight.PatchedFunctor A Δ Tp U) (t : Tp) (u : A) (𝒦 : DeltaFunctor (𝔇.Tr p) (ChangeOfWeight.ProfiniteCoefficientModule A Δ)) (M : ChangeOfWeight.ProfiniteCoefficientModule A Δ) (z : 𝔇.Tr p →+* Ql p)
  (ι : Type) [Fintype ι] (t' : ι → Tp),
  T.AnchoredAnnihilation → IsAnchoredToCones 𝔇 t u p 𝒦 → (∀ f : 𝔇.Tr p, (∀ j (v : 𝒦.K j M), f • v = 0) → z f = 0) →
  (∀ n (a : ChangeOfWeight.FiniteCoefficientModule A Δ) j (v : (𝔇.D n a).X j), 𝔇.ut n t • v = (∏ i, 𝔇.ut n (t' i)) • v) →
  (∀ s, ‖z (𝔇.utT p s)‖ ≤ 1) →
  ∀ i, ‖z (𝔇.alg p u)‖ ≤ ‖z (𝔇.utT p (t' i))‖

def ConcreteHeckeGeneration : Prop := ∀ [Rank] (l : ℕ) [Fact l.Prime] (E : Cf l) (L : Fld) [NumberField L] [IsCMField L] (q : ℕ)
  (U : Ultrafilter ℕ) (Λ : AuxiliaryLocalData L l q U) (𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)) (ix : ∀ n, 𝒬.I n → Pl L × ℕ × Bool)
  (J : NormFunctor.LvJ L Rank.r) (hA : ℕ) [IsLocalRing (PS E hA)] {O' : Subring E} (LB : LocalDataAtP O')
  (𝔇 : PatchedFunctor (PS E hA) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ U) (W : ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇) (Q : ℕ → FramedDeformation.TaylorWilesPrimes q) (Dn : ℕ → Set G)
  (thn : ∀ n, G → ℕ → 𝒬.WeylInvariantLevelRing (IsLocalRing.maximalIdeal (PS E hA)) n) (nY : ℕ) (tY : Fin nY → LB.IwahoriDoubleCoset₃),
  T.OpGen → Eqv (cStd (OE E) q Rank.r) → 0 < Rank.r → GeneralLinearGlobalData 𝒬 J ix → (∀ n, Function.Injective (ix n)) →
  (∀ n a, (ix n a).2.2 = true ∧ 0 < (ix n a).2.1) →
  (∀ n a, ∃ γ ∈ Dn n, FrI (ix n a).1 γ ∧ HkP ix n (ix n a).1 (thn n γ)) →
  (∀ n i, ((Q n).φ i)⁻¹ ∈ Dn n ∧ ∀ k : Fin Rank.r,
    𝒬.IsElementarySymmetricInvariant _ n i (k.val + 1) ((-1) ^ (k.val + 1) * thn n ((Q n).φ i)⁻¹ (Rank.r - (k.val + 1)))) →
  (∀ t, ∃ e : Fin nY → ℕ, ∀ n (a : FiniteCoefficientModule (PS E hA) LB.IwahoriTorusMonoid) j (v : (𝔇.D n a).X j),
    𝔇.ut n t • v = (∏ i, 𝔇.ut n (tY i) ^ e i) • v) →
  ∀ n (h : 𝔇.H n),
    let S : Set (𝔇.H n) := {x | ∃ γ ∈ Dn n, ∃ e < Rank.r, x = W.φ n (MvPolynomial.C (thn n γ e))} ∪
      Set.range (fun j => 𝔇.ut n (tY j))
    ∃ h' ∈ Subring.closure (Set.range (𝔇.s n) ∪ S ∪ {y | ∃ x ∈ S, x * y = 1}), ∀ (a : FiniteCoefficientModule (PS E hA) LB.IwahoriTorusMonoid),
      (𝔇.I ^ 𝔇.κ n • ⊤ : Submodule (PS E hA) a.X) = ⊥ → ∀ j (v : (𝔇.D n a).X j), h • v = h' • v
end T
end ChangeOfWeight
end
end
section

open ChangeOfWeight NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation
open AdelicSymplecticBasics (Fv)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅)
open IwahoriModel (Rank)
open NormFunctor (LvJ)
open scoped Classical Matrix

noncomputable section
namespace ChangeOfWeight
namespace T
def StdLat : Prop := ∀ [Rank] (l : ℕ) [Fact l.Prime] (E : Cf l) (L : Fld) [NumberField L] [IsCMField L] (q : ℕ)
  (U : Ultrafilter ℕ) (Λ : Classicality.AuxiliaryLocalData L l q U) (𝒬 : Classicality.GlobalLevelData Λ Rank.r (GLa L Rank.r)) (J J' : LvJ L Rank.r) (hA : ℕ)
  [IsLocalRing (PS E hA)] (O' : Subring E) [IsLocalRing O'] (LB : LocalDataAtP O') (𝔇 : PatchedFunctor (PS E hA) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ U)
  (W : Classicality.ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇) (ι : Ql l ≃+* ℂ) (eb : LB.Emb ≃ (L →+* Ql l)) (s : ℕ) (ϖ : O')
  (A : Type) [CommRing A] [IsLocalRing A] [Algebra O' A] (I : Ideal A) (lam : LB.Emb → Fin LB.m → ℤ)
  (V' : ProfiniteCoefficientModule A LB.UniformiserPowerDetMonoid), LocalHypotheses₂ LB s ϖ → (∀ e, Antitone (lam e)) →
  (∀ e (x : L), eb e x = ((W.LA.τ (W.D.em e) ((W.κa _).symm (algebraMap L _ x)) : E) : Ql l)) →
  (∀ w ∈ UnitaryTraceFormula.ovP L l, J' w = SymplecticTransfer.IntegralGLSubgroup w (Fin Rank.r)) → IsStdH LB s lam I V' →
  ∃ (d : ℕ) (Wm : NormFunctor.levelArithmeticSubgroup l J' →* Matrix (Fin d) (Fin d) (OE E))
    (ρC : Representation ℂ (GLq L Rank.r) (Fin d → ℂ)) (wt : (L →+* ℂ) → Fin Rank.r → ℤ)
    (eV : V'.X ≃ₗ[A] (Fin d → A ⧸ I)), AutomorphicCohomology.IsWt wt ρC ∧ NormFunctor.LatOf ι ρC Wm ∧
    (∀ e i, wt ((ι : Ql l →+* ℂ).comp (eb e)) i = lam e (i.cast W.rk.symm)) ∧ (∀ τ, Antitone (wt τ)) ∧
    (∀ (B : ℤ), (∀ e i, |lam e i| ≤ B) → ∀ τ i, |wt τ i| ≤ B) ∧
    ∀ (γ : NormFunctor.levelArithmeticSubgroup l J') (g : LB.UniformiserPowerDetMonoid),
      (∀ v a b, (W.j (rationalToAdelicGL₅ L Rank.r γ) v).val a b = (W.D.op (g.1 a b) v : W.LA.K v)) →
      ∀ x, eV (V'.act g x) = ((Wm γ).map fun o => algebraMap O' (A ⧸ I) (W.D.oe o)) *ᵥ eV x
end T
end ChangeOfWeight
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NumberField IsLocalRing
open ArithmeticGroupCohomology (GLa)
open IwahoriModel (Rank)

noncomputable section
namespace ChangeOfWeight
namespace T

def CenUnit : Prop := ∀ (p : ℕ) [Fact p.Prime] (A Δ Tp : Type) [CommRing A] [IsNoetherianRing A] [Monoid Δ] [One Tp]
  (U : Ultrafilter ℕ) (𝔇 : PatchedFunctor A Δ Tp U) (t₀ : Tp) (u : A) (𝒦 : DeltaFunctor (𝔇.Tr p) (ProfiniteCoefficientModule A Δ)) (M : ProfiniteCoefficientModule A Δ) (δ : Δ) (c : Aˣ)
  (z : 𝔇.Tr p →+* Ql p), IsAnchoredToCones 𝔇 t₀ u p 𝒦 → Function.Injective 𝔇.emb → (∀ g, Commute (𝔇.emb δ) g) →
  (∀ δ', 𝔇.cls δ' = 𝔇.cls δ ↔ ∃ k, 𝔇.cls k = 1 ∧ δ' = δ * k) → (∀ k k', 𝔇.cls k = 1 → 𝔇.cls k' = 1 → 𝔇.cls (k * k') = 1) →
  (∀ n (a : FiniteCoefficientModule A Δ) j (v : (𝔇.D n a).X j), 𝔇.ut n 1 • v = v) → (∀ x, M.act δ x = (c : A) • x) →
  (∀ j, ∃ (s : Finset (Pk.FiniteSlopeCohomologyLimit 𝔇 t₀ u M j)) (e : ℕ), ∀ x, ∃ coef : Pk.FiniteSlopeCohomologyLimit 𝔇 t₀ u M j → A,
    (((p : ℕ) : ∀ n, 𝔇.H n) ^ e) • x = ∑ y ∈ s, (RingHom.pi 𝔇.s) (coef y) • y) →
  (∀ f : 𝔇.Tr p, (∀ j (v : 𝒦.K j M), f • v = 0) → z f = 0) → (∀ a, ‖z (𝔇.alg p a)‖ ≤ 1) →
  ‖z (𝔇.utT p (𝔇.cls δ))‖ = 1

def FixNear : Prop := ∀ {l : ℕ} [Fact l.Prime] (E : Cf l) (m q k : ℕ) (D : FramedDeformation.GlobalLiftingData l E m) (U : Ultrafilter ℕ)
  (ex : Fin k → ℕ) (Q : ℕ → FramedDeformation.TaylorWilesPrimes q) (Dn : ℕ → Set G) (A Δ Tp : Type) [CommRing A] [IsLocalRing A]
  [Algebra (OE E) A] [Monoid Δ] [One Tp] (Wt : Type) (V : Wt → ProfiniteCoefficientModule A Δ) (J : Wt → Ideal D.R₀.R)
  (Ref : Wt → Pt D.R₀ → (Tp → Ql l) → Prop) (x₀ : (ℕ → G) → Ql l)
  (F : FixedWeightSetting E m q k D U A Δ Tp) (𝒜' : AutDat E m q k D U ex Q Dn A Δ Tp Wt V J Ref x₀) (μ₀ : Wt)
  (z₀ : 𝒜'.𝔇.Tr l →+* Ql l) (i : 𝒜'.Ig) (α : Fin 𝒜'.dL → Fin m → Ql l),
  let α'' : MvPolynomial (HeckePolynomialVariable Dn m Tp) F.S.R →+* 𝒜'.𝔇.Tr l := MvPolynomial.eval₂Hom ((𝒜'.𝔇.alg l).comp (F.sA : F.S.R →+* A))
    (Sum.elim (fun x : {γ : ℕ → G // ∀ n, γ n ∈ Dn n} × Fin m => 𝒜'.Th x.1.1 x.2) (𝒜'.𝔇.utT l))
  (∀ (γ : ℕ → G) (e : ℕ), m ≤ e → (∀ n, γ n ∈ Dn n) → ∀ z : 𝒜'.𝔇.Tr l →+* Ql l,
    (∀ o : OE E, z (𝒜'.𝔇.alg l (algebraMap (OE E) A o)) = (o : Ql l)) → z (𝒜'.Th γ e) = if e = m then 1 else 0) →
  (∀ c (e : Fin m), z₀ (𝒜'.Th (𝒜'.γg i c) e) = (∏ s, (Polynomial.X - Polynomial.C (α c s))).coeff e) →
  𝒜'.qL i ≠ 0 → (∀ e, 1 ≤ e → e ≤ 2 * m → 𝒜'.qL i ^ e ≠ 1) → (∀ c s, α c s ≠ 0) →
  (∀ c s s', α c s ≠ 𝒜'.qL i * α c s') → (∀ c s s', ∀ e ∈ 𝒜'.𝓔 μ₀, α c s * α (𝒜'.cc c) s' ≠ 𝒜'.qL i ^ e) →
  (∀ o : OE E, z₀ (𝒜'.𝔇.alg l (algebraMap (OE E) A o)) = (o : Ql l)) →
  MvPolynomial.eval₂ (algebraMap (OE E) (Ql l)) (fun s => z₀ (𝒜'.𝔇.utT l s)) (𝒜'.dlP μ₀) ≠ 0 →
  ∃ ε₁ > (0 : ℝ), ∀ z : 𝒜'.𝔇.Tr l →+* Ql l, 𝒜'.𝒦₀.Sup (RingHom.ker z) F.V →
    (∀ o : OE E, z (𝒜'.𝔇.alg l (algebraMap (OE E) A o)) = (o : Ql l)) →
    (∀ p, ‖z (α'' p) - z₀ (α'' p)‖ ≤ ε₁) →
    (∃ i, z (𝒜'.gW i μ₀) ≠ 0) ∧
      MvPolynomial.eval₂ (algebraMap (OE E) (Ql l)) (fun s => z (𝒜'.𝔇.utT l s)) (𝒜'.dlP μ₀) ≠ 0

def GenCone : Prop := ∀ [Rank] (l : ℕ) [Fact l.Prime] (E : Cf l) (L : Fld) [NumberField L] [IsCMField L] (q : ℕ)
  (U : Ultrafilter ℕ) (Λ : AuxiliaryLocalData L l q U) (𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)) (J : NormFunctor.LvJ L Rank.r) (hA : ℕ)
  [IsLocalRing (PS E hA)] {O' : Subring E} (LB : LocalDataAtP O') (𝔇 : PatchedFunctor (PS E hA) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ U)
  (W : ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇) (lam : LB.Emb → Fin LB.m → ℤ) (u : PS E hA) (gap : ℕ)
  (𝒦 : DeltaFunctor (𝔇.Tr l) (ProfiniteCoefficientModule (PS E hA) LB.IwahoriTorusMonoid)) (M : ProfiniteCoefficientModule (PS E hA) LB.IwahoriTorusMonoid) (z : 𝔇.Tr l →+* Ql l),
  FiniteDimensional ℚ_[l] E → IsAnchoredToCones 𝔇 LB.t0c u l 𝒦 → Module.Finite (PS E hA) M.X →
  (∀ (δ : LB.IwahoriTorusMonoid) (x : LB.Op), δ.1 = Matrix.diagonal (fun _ => x) → ∃ c : (PS E hA)ˣ, ∀ y, M.act δ y = (c : PS E hA) • y) →
  (∀ f : 𝔇.Tr l, (∀ j (v : 𝒦.K j M), f • v = 0) → z f = 0) →
  (∀ a, ‖z (𝔇.alg l a)‖ ≤ 1) → (∀ s, ‖z (𝔇.utT l s)‖ ≤ 1) → z (𝔇.alg l u) ≠ 0 → (∀ e, Antitone (lam e)) →
  (∀ v : W.LA.V, ∃ e, W.LA.pl (W.D.em e) = v ∧ (∀ a b : Fin LB.m, a < b → lam e b + gap ≤ lam e a) ∧
    ‖(((LB.τ e LB.ϖp : O') : E) : Ql l)‖ ^ gap < ‖z (𝔇.alg l u)‖ ^ 2) →
  IsGenericOperatorValues W lam fun s => z (𝔇.utT l s)

def HeckeSlopeNearPoint : Prop := ∀ [Rank] (l : ℕ) [Fact l.Prime] (E : Cf l) (L : Fld) [NumberField L] [IsCMField L] (q k : ℕ)
  (U : Ultrafilter ℕ) (Λ : AuxiliaryLocalData L l q U) (𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)) (J₀ : NormFunctor.LvJ L Rank.r) (hA : ℕ)
  [IsLocalRing (PS E hA)] {O' : Subring E} (LB : LocalDataAtP O') (m : ℕ) (D : FramedDeformation.GlobalLiftingData l E m) (ex : Fin k → ℕ) (Q : ℕ → FramedDeformation.TaylorWilesPrimes q)
  (Dn : ℕ → Set G) (Wt : Type) (V : Wt → ProfiniteCoefficientModule (PS E hA) LB.IwahoriTorusMonoid) (J : Wt → Ideal D.R₀.R)
  (Ref : Wt → Pt D.R₀ → (LB.IwahoriDoubleCoset₃ → Ql l) → Prop) (x₀ : (ℕ → G) → Ql l) (r : ℕ)
  (W : OneParameterSetting E m q k D U ex Q Dn (PS E hA) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ Wt V J Ref x₀ r)
  (𝒜' : AutDat E m q k D U ex Q Dn (PS E hA) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ Wt V J Ref x₀) (C : ConcretePatchedFunctor l E L Λ 𝒬 J₀ hA LB 𝒜'.𝔇)
  (lam : Wt → LB.Emb → Fin LB.m → ℤ) (κ : ℝ) (gap : ℕ),
  let α' : MvPolynomial (HeckePolynomialVariable Dn m LB.IwahoriDoubleCoset₃) (PS E hA) →+* 𝒜'.𝔇.Tr l := MvPolynomial.eval₂Hom (𝒜'.𝔇.alg l)
    (Sum.elim (fun x : {γ : ℕ → G // ∀ n, γ n ∈ Dn n} × Fin m => 𝒜'.Th x.1.1 x.2) (𝒜'.𝔇.utT l))
  T.GenCone → T.LatIso → FiniteDimensional ℚ_[l] E → 𝒜'.t = LB.t0c → 0 < κ →
  (∀ a b c, 𝒜'.𝒦.Ses a b c ↔ ProfiniteCoefficientModule.ShortExactExists a b c) →
  (∀ (x : PS E hA) (N : ProfiniteCoefficientModule (PS E hA) LB.IwahoriTorusMonoid), (∀ v : N.X, x • v = 0) → ∀ j (v : 𝒜'.𝒦.K j N), 𝒜'.𝔇.alg l x • v = 0) →
  (∀ μ (val : LB.IwahoriDoubleCoset₃ → Ql l), IsGenericOperatorValues C (lam μ) val → MvPolynomial.eval₂ (algebraMap (OE E) (Ql l)) val (𝒜'.dlP μ) ≠ 0) →
  (∀ e ∈ W.L.Cls, LatIn l (W.L.Vc e) (V (W.μc e)) ∧ Module.Finite (PS E hA) (V (W.μc e)).X ∧
    (∀ (δ : LB.IwahoriTorusMonoid) (x : LB.Op), δ.1 = Matrix.diagonal (fun _ => x) →
      ∃ c : (PS E hA)ˣ, ∀ y, (V (W.μc e)).act δ y = (c : PS E hA) • y) ∧
    (∀ e', Antitone (lam (W.μc e) e')) ∧
    ∀ v : C.LA.V, ∃ e', C.LA.pl (C.D.em e') = v ∧ (∀ a b : Fin LB.m, a < b → lam (W.μc e) e' b + gap ≤ lam (W.μc e) e' a) ∧
      ‖(((LB.τ e' LB.ϖp : O') : E) : Ql l)‖ ^ gap < κ ^ 2) →
  (∀ (s : Fin 2) (c' : ℕ) (ξ : FramedDeformation.OPt W.𝓔), W.c - W.b ≤ c' → ξ ∈ W.DiagonalGaloisPoints s c' → κ ≤ ‖((ξ (W.aE 𝒜'.u) : OE E) : Ql l)‖) →
  ∀ (s : Fin 2) (c' : ℕ) (ξ : FramedDeformation.OPt W.𝓔), W.c - W.b ≤ c' → ξ ∈ W.DiagonalGaloisPoints s c' → ∃ ε₃ > (0 : ℝ),
    ∀ e ∈ W.L.Cls, ∀ z : 𝒜'.𝔇.Tr l →+* Ql l, 𝒜'.𝒦.Sup (RingHom.ker z) (W.L.Vc e) →
      (∀ o : OE E, z (𝒜'.𝔇.alg l (algebraMap (OE E) (PS E hA) o)) = (o : Ql l)) →
      (∀ p : W.PP, ‖z (α' p) - ((ξ (W.β p) : OE E) : Ql l)‖ ≤ ε₃) →
      MvPolynomial.eval₂ (algebraMap (OE E) (Ql l)) (fun s => z (𝒜'.𝔇.utT l s)) (𝒜'.dlP (W.μc e)) ≠ 0
end T
end ChangeOfWeight
end
end
section

open scoped Classical Pointwise
open CharactersWithLocalConditions LocalLiftingRing PolarisedDeformation Classicality NumberField
open AutomorphyLiftingStatement hiding Pl
open AdelicSymplecticBasics (Pl)

noncomputable section
namespace ChangeOfWeight
namespace T

def EllEx : Prop := ∀ (L : Fld) [NumberField L] [IsCMField L] (dL : ℕ) (cc : Fin dL → Fin dL) (EllOk : ℕ → Prop)
  (Ig : Type) (g₀ : Ig → G) (F : ℕ → Fld) (σ : Fin dL → G) (Iset : ℕ → Set (Pl L)) (bad₀ : ℕ → Finset ℕ)
  (Nr : Ig → ℕ → Fin dL → Set G),
  WeilDeligneTheory.Cheb → (∀ i (τ : G), τ * g₀ i * τ⁻¹ ∈ Gal L) → (∀ n, FiniteDimensional ℚ (F n) ∧ GalOver ⊥ (F n) ∧ L ≤ F n) →
  (∀ i n k, Nr i n k = {γ | ∃ h ∈ Gal (F n), γ = σ k * (g₀ i * h) * (σ k)⁻¹}) →
  (∀ (ℓ : ℕ) (P : Ideal Zb), ℓ.Prime → P.IsMaximal → (ℓ : Zb) ∈ P → (∀ φ (τ : G), IsFrob ⊥ P φ → τ * φ * τ⁻¹ ∈ Gal L) →
    (∀ w : Pl L, (ℓ : 𝓞 L) ∈ w.asIdeal ↔ ∃ k, TameTaylorWilesSystems.Ov w (σ k • P)) ∧
    (∀ k k' (w : Pl L), TameTaylorWilesSystems.Ov w (σ k • P) → TameTaylorWilesSystems.Ov w (σ k' • P) → k = k') ∧
    (∀ k (w : Pl L), TameTaylorWilesSystems.Ov w (σ k • P) → TameTaylorWilesSystems.Ov (UnitaryLift.cP w) (σ (cc k) • P)) ∧
    ∀ k φ, IsFrob ⊥ P φ → IsFrob L (σ k • P) (σ k * φ * (σ k)⁻¹)) →
  (∀ i n (ℓ : ℕ) (P : Ideal Zb), ℓ.Prime → P.IsMaximal → (ℓ : Zb) ∈ P →
    (∀ φ, IsFrob ⊥ P φ → ∃ h ∈ Gal (F n), φ⁻¹ = g₀ i * h) → EllOk ℓ) →
  (∀ n (ℓ : ℕ) (w : Pl L), EllOk ℓ → ℓ ∉ bad₀ n → (ℓ : 𝓞 L) ∈ w.asIdeal → w ∈ Iset n) →
  ∀ i n (bad : Finset ℕ), ∃ ℓ : ℕ, ℓ.Prime ∧ ℓ ∉ bad ∧ EllOk ℓ ∧ ∃ w : Fin dL → Pl L, Function.Injective w ∧
    (∀ v : Pl L, (ℓ : 𝓞 L) ∈ v.asIdeal ↔ v ∈ Set.range w) ∧ (∀ k, w (cc k) = UnitaryLift.cP (w k)) ∧
    ∀ k, Ideal.absNorm (w k).asIdeal = ℓ ∧ w k ∈ Iset n ∧ {γ | FrI (w k) γ ∧ γ ∈ Nr i n k}.Infinite
def TransOf : Prop := ∀ (L : Fld) [NumberField L] [IsCMField L] (dL : ℕ) (cc : Fin dL → Fin dL) (σ : Fin dL → G) (cx : G),
  AutomorphicRepresentationsGL.IsCx cx → (∀ τ : G, ∃! k, τ * (σ k)⁻¹ ∈ Gal L) → (∀ k, cx * σ k * (σ (cc k))⁻¹ ∈ Gal L) →
  ∀ (ℓ : ℕ) (P : Ideal Zb), ℓ.Prime → P.IsMaximal → (ℓ : Zb) ∈ P → (∀ φ (τ : G), IsFrob ⊥ P φ → τ * φ * τ⁻¹ ∈ Gal L) →
    (∀ w : Pl L, (ℓ : 𝓞 L) ∈ w.asIdeal ↔ ∃ k, TameTaylorWilesSystems.Ov w (σ k • P)) ∧
    (∀ k k' (w : Pl L), TameTaylorWilesSystems.Ov w (σ k • P) → TameTaylorWilesSystems.Ov w (σ k' • P) → k = k') ∧
    (∀ k (w : Pl L), TameTaylorWilesSystems.Ov w (σ k • P) → TameTaylorWilesSystems.Ov (UnitaryLift.cP w) (σ (cc k) • P)) ∧
    ∀ k φ, IsFrob ⊥ P φ → IsFrob L (σ k • P) (σ k * φ * (σ k)⁻¹)
end T
end ChangeOfWeight
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter MvPolynomial
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅)
open IwahoriModel (Rank)
open ReciprocityAssembly.A (hyperspecialSubgroup hyperspecialAtResidueCharLevel)

noncomputable section
namespace ChangeOfWeight
namespace T
def AutDatEx2 : Prop := ∀ [Rank] (l : ℕ) [Fact l.Prime] (E : Cf l) (L : Fld) [NumberField L] [IsCMField L] (q : ℕ)
  (U : Ultrafilter ℕ) (Λ : AuxiliaryLocalData L l q U) (𝒬 𝒬b : GlobalLevelData Λ Rank.r (GLa L Rank.r)) (ix : ∀ n, 𝒬.I n → AdelicSymplecticBasics.Pl L × ℕ × Bool)
  (ixb : ∀ n, 𝒬b.I n → AdelicSymplecticBasics.Pl L × ℕ × Bool) (ιb : ∀ n, 𝒬.I n → 𝒬b.I n) (J : LvJ L Rank.r) (S : Finset (AdelicSymplecticBasics.Pl L))
  (hA : ℕ) [IsLocalRing (PS E hA)] (O' : Subring E) [IsLocalRing O'] [Algebra O' (PS E hA)] (LB : LocalDataAtP O')
  (𝔇 : PatchedFunctor (PS E hA) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ U) (W : ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇) (s₀ : ℕ) (ϖ : O') (hL : LocalHypotheses₂ LB s₀ ϖ)
  (eb : LB.Emb ≃ (L →+* Ql l)) (iw : Prop) (J' : LvJ L Rank.r) (K' : Subgroup (W.LA.G LB.m))
  (ι : Ql l ≃+* ℂ) (D : FramedDeformation.GlobalLiftingData l E Rank.r) (R' : AutomorphyLiftingStatement.Rep Rank.r (Ol l)) (θ' : IxS Rank.r S → OE E) (Q : ℕ → FramedDeformation.TaylorWilesPrimes q)
  (Y : ∀ n, TaylorWilesLevelData E L Rank.r q n (GLa L Rank.r) (levelAwayFromPrime l J') (sphericalHeckeMultiset Rank.r S)) (ιx : ∀ n, (Y n).I → 𝒬b.I n)
  (Iw : Set (AdelicSymplecticBasics.Pl L)) (Cw : ℕ → Set (AdelicSymplecticBasics.Pl L)) (box : ℕ → TorsionLocalCondition l (Fin Rank.r)) (CA : ℕ → FramedDeformation.BlockLocalCondition l Rank.r)
  (JA : ℕ → Ideal D.R₀.R) (ε' : ℝ → ℝ) (δ₀ : ℝ) (K₀ dL : ℕ) (cc : Fin dL → Fin dL) (EllOk : ℕ → Prop)
  (OkE : ℕ → Finset ℤ → Prop) (Ig : Type) [Finite Ig] (Nr : Ig → ℕ → Fin dL → Set G)
  (Wt : Type) [Countable Wt] (lam : Wt → LB.Emb → Fin LB.m → ℤ) (hlam : ∀ μ e, Antitone (lam μ e))
  (Iμ : Wt → Ideal (PS E hA)) (Aμ : Wt → ℕ) (Vμ : Wt → ProfiniteCoefficientModule (PS E hA) LB.IwahoriTorusMonoid)
  (Ref : Wt → PolarisedDeformation.Pt D.R₀ → (LB.IwahoriDoubleCoset₃ → Ql l) → Prop) (x₀ : (ℕ → G) → Ql l) (u : PS E hA)
  (𝒦 𝒦₀ : DeltaFunctor (𝔇.Tr l) (ProfiniteCoefficientModule (PS E hA) LB.IwahoriTorusMonoid)),
  FiniteDimensional ℚ_[l] E → 0 < Rank.r → (∀ (σ : L →+* Ql l) x, σ x ∈ E) → (U : Filter ℕ) ≤ atTop →
  ((iw ∧ J' = J ∧ K' = W.LA.SemilocalIwahoriSubgroup LB.m) ∨ (¬ iw ∧ J' = hyperspecialAtResidueCharLevel l J ∧ K' = hyperspecialSubgroup W.LA LB.m)) →
  (∀ w ∈ UnitaryTraceFormula.ovP L l, J w = AutomorphicRepresentationsGL.Iw w Rank.r) →
  IsHyperspecialOutsideLevel l J' S → GeneralLinearGlobalData 𝒬 J ix → GeneralLinearGlobalData 𝒬b J ixb → Twin W 𝒬b ιb J' K' → 𝔇.I = maximalIdeal (PS E hA) →
  (∀ a, W.η a ∈ maximalIdeal (PS E hA)) → (∀ x, algebraMap O' (PS E hA) (W.D.oe x) = MvPowerSeries.C x) →
  (∀ e (x : L), eb e x = ((W.LA.τ (W.D.em e) ((W.κa _).symm (algebraMap L _ x)) : E) : Ql l)) →
  (∃ e : ℕ, 0 < e ∧ ∃ w : O'ˣ, ((l : ℕ) : O') = ϖ ^ e * w) → (∀ n a, ixb n (ιb n a) = ix n a) →
  (∀ n a, (ix n a).2.2 = true ∧ 0 < (ix n a).2.1 ∧ (ix n a).1 ∈ Cw n ∧ ∃ y, ((Y n).inj y).1.1 = (ix n a).1) →
  (∀ n y, ((Y n).inj y).1.1 ∈ Cw n → ∃ a, ix n a = (((Y n).inj y).1.1, ((Y n).inj y).2.val + 1, true)) →
  (∀ n, Function.Injective (ix n) ∧ Function.Injective (ixb n) ∧ Function.Injective (Q n).φ) →
  (∀ n, (Q n).Ok l n D.F D.L D.T ∧ TwOf (Y n) (Q n) Iw ∧ (Y n).w = Λ.w n ∧ HEq (Y n).ϖ (Λ.π n) ∧ HEq (Y n).u (Λ.u n) ∧
    (∀ a, ixb n (ιx n a) = (((Y n).inj a).1.1, ((Y n).inj a).2.val + 1, true)) ∧
    ∀ i, l ^ n ∣ Ideal.absNorm ((Y n).w i).asIdeal - 1 ∧ IsFrob L ((Q n).P i) ((Q n).φ i) ∧
      δ₀ ≤ ‖(gen R' ((Q n).φ i)).val.charpoly.discr‖) →
  ¬ D.pol → D.L = L → D.F = kp L → (∀ g ∈ Gal L, (D.R' g).toBlocks₁₁.map ((↑) : OE E → Ql l) = (gen R' g).val) →
  (∀ x, IsHeckeEigenvalueOfRep R' x.1.1 (x.2.val + 1) (θ' x)) →
  (∀ A, TrT (box A) ∧ LimitClosureCondition (bothBlocksCondition (box A)) (CA A) False D.F D.L (fun g => D.a g) ∧ FramedDeformation.GlobalLiftingData.Ok { D with J := JA A } ∧
    ∀ y : PolarisedDeformation.Pt D.R₀, y ∈ PolarisedDeformation.V D.R₀ (JA A) ↔ ∀ P : D.T, (l : Zb) ∈ P.1 → CA A D.L P.1 fun g => (D.ρ (Sum.inl P) g).map y) →
  (∀ ε > 0, 0 < ε' ε) → 0 < K₀ → ‖(l : Ql l)‖ ^ K₀ < δ₀ →
  DegreeShiftingAtEveryWeight ι J' θ' D.T box R' ε' Cw Q Y cc EllOk OkE →
  (∀ i n (bad : Finset ℕ), ∃ ℓ : ℕ, ℓ.Prime ∧ ℓ ∉ bad ∧ EllOk ℓ ∧ ∃ w : Fin dL → AdelicSymplecticBasics.Pl L, Function.Injective w ∧
    (∀ v : AdelicSymplecticBasics.Pl L, (ℓ : 𝓞 L) ∈ v.asIdeal ↔ v ∈ Set.range w) ∧ (∀ k, w (cc k) = UnitaryLift.cP (w k)) ∧
    ∀ k, Ideal.absNorm (w k).asIdeal = ℓ ∧ (∃ a, (ix n a).1 = w k) ∧ {γ | FrI (w k) γ ∧ γ ∈ Nr i n k}.Infinite) →
  (∀ μ, hL.IsStd (lam μ) (hlam μ) (Iμ μ) (Vμ μ) ∧ ∀ e a, |lam μ e a| ≤ Aμ μ) →
  IsAnchoredToCones 𝔇 LB.t0c u l 𝒦 → IsAnchoredToPlainComplexes 𝔇 l 𝒦₀ →
  ∃ (𝒜 : AutDat E Rank.r q 1 D U (fun _ => 1) Q (DnW ix Q) (PS E hA) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ Wt Vμ (fun μ => JA (Aμ μ)) Ref x₀)
    (_ : 𝒜.𝔇 = 𝔇) (thn : ∀ n, G → ℕ → 𝒬.WeylInvariantLevelRing (maximalIdeal (PS E hA)) n) (ℓ : Ig → ℕ → ℕ),
    𝒜.t = LB.t0c ∧ 𝒜.u = u ∧ HEq 𝒜.𝒦 𝒦 ∧ HEq 𝒜.𝒦₀ 𝒦₀ ∧ 𝒜.g = 1 ∧ (∀ i b, 𝒜.η i b = W.η i) ∧
    HEq 𝒜.Th (fun (γ : ℕ → G) (e : ℕ) => algebraMap (∀ n, 𝔇.H n) (𝔇.Tr l) fun n => W.φ n (C (thn n (γ n) e))) ∧
    (∀ γ, 𝒜.X γ = -𝒜.Th γ (Rank.r - 1)) ∧
    (∀ n i, (∀ k : Fin Rank.r, 𝒬.IsElementarySymmetricInvariant _ n i (k.val + 1) ((-1) ^ (k.val + 1) * thn n ((Q n).φ i)⁻¹ (Rank.r - (k.val + 1)))) ∧
      thn n ((Q n).φ i)⁻¹ Rank.r = 1 ∧ ∀ e > Rank.r, thn n ((Q n).φ i)⁻¹ e = 0) ∧
    (∀ n, ∀ γ ∈ DnW ix Q n, (∃ i, γ = ((Q n).φ i)⁻¹) ∨ ∃ a, FrI (ix n a).1 γ ∧ HkP ix n (ix n a).1 (thn n γ)) ∧
    (∀ n a, ∃ γ, FrI (ix n a).1 γ ∧ HkP ix n (ix n a).1 (thn n γ)) ∧
    (∀ n g e, g ∉ DnW ix Q n → thn n g e = 0) ∧
    (∀ ε, ε ≤ ‖(l : Ql l)‖ ^ K₀ → 𝒜.rad ε = ε' ε) ∧
    (∀ γ, (∀ n, γ n ∈ Gal L) → ∀ e, Tendsto (fun n => ((gen R' (γ n)).val.charpoly.coeff e : Ql l)) (U : Filter ℕ)
      (nhds (𝒜.th₀ γ e))) ∧
    (∀ μ (val : LB.IwahoriDoubleCoset₃ → Ql l), iw ∨ IsGenericOperatorValues W (lam μ) val → eval₂ (algebraMap (OE E) (Ql l)) val (𝒜.dlP μ) ≠ 0) ∧
    (∀ μ, OkE (Aμ μ) (𝒜.𝓔 μ)) ∧
    (∀ i n, (ℓ i n).Prime ∧ EllOk (ℓ i n)) ∧
    ∃ (eI : Ig ≃ 𝒜.Ig) (hd : 𝒜.dL = dL), (∀ k, (𝒜.cc k).cast hd = cc (k.cast hd)) ∧
      ∀ i, Tendsto (fun n => (ℓ i n : Ql l)) (U : Filter ℕ) (nhds (𝒜.qL (eI i))) ∧
        ∀ n k, 𝒜.γg (eI i) k n ∈ Nr i n (k.cast hd) ∧ ∃ w : AdelicSymplecticBasics.Pl L, FrI w (𝒜.γg (eI i) k n) ∧
          Ideal.absNorm w.asIdeal = ℓ i n
end T
end ChangeOfWeight
end
end
