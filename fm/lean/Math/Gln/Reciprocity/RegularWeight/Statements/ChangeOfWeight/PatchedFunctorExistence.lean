import Gln.Reciprocity.RegularWeight.Families.SiegelStratum.GeneralLinearDatum
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.LocalFamily
import Gln.Reciprocity.RegularWeight.Families.Patching.FiniteSlopeFunctor
section

open ChangeOfWeight Classicality Filter CategoryTheory NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation
open AdelicSymplecticBasics (Fv)
open UnitaryLift (cP)
open ArithmeticGroupCohomology (GLa GLq localComponentGL)
open IwahoriModel (Rank)
open NormFunctor (LvJ IsHyperspecialOutsideLevel)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace ReciprocityAssembly.A
def hyperspecialSubgroup {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E]
    (LA : Classicality.LocalDataAtPrime p O E) (N : ℕ) : Subgroup (LA.G N) :=
  Subgroup.closure {g | ∀ v i j, (g v).val i j ∈ LA.Ov v ∧ (g v)⁻¹.val i j ∈ LA.Ov v}
def hyperspecialAtResidueCharLevel {L : Fld} [NumberField L] {m : ℕ} (l : ℕ) (J : LvJ L m) : LvJ L m :=
  fun w => if w ∈ UnitaryTraceFormula.ovP L l then SymplecticTransfer.IntegralGLSubgroup w (Fin m) else J w

def ConcretePatchedFunctorExists : Prop := ∀ [Rank] (l : ℕ) [Fact l.Prime] (E : Cf l) (L : Fld) [NumberField L] [IsCMField L] (q : ℕ) (U : Ultrafilter ℕ)
  [IsDiscreteValuationRing (OE E)] (Λ : AuxiliaryLocalData L l q U) (𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)) ix (J : LvJ L Rank.r) (S : Finset (AdelicSymplecticBasics.Pl L))
  (𝒬b : GlobalLevelData Λ Rank.r (GLa L Rank.r)) (ιb : ∀ n, 𝒬.I n → 𝒬b.I n) ixb
  (hA : ℕ) [IsLocalRing (PS E hA)] (ϖ : OE E) (LA : Classicality.LocalDataAtPrime l (OE E) E) (pa : LA.V → AdelicSymplecticBasics.Pl L) (κa : ∀ v, LA.K v ≃+* Fv L (pa v))
  (O' : Subring E) [IsLocalRing O'] (LB : LocalDataAtP O') (D : PhiModuleTheory.D.LocalDataDictionary O' LB LA) (η : Fin q → PS E hA),
  FiniteDimensional ℚ_[l] E → CoefficientRingConditions l (OE E) E ϖ → (∀ (σ : L →+* Ql l) x, σ x ∈ E) → 0 < Rank.r → IsHyperspecialOutsideLevel l J S → GeneralLinearGlobalData 𝒬 J ix → GeneralLinearGlobalData 𝒬b J ixb →
  (∀ (A : Type) [CommRing A] [Algebra (OE E) A] (I : Ideal A) (η : Fin q → A), (∀ a, η a ∈ I) → algebraMap _ A ϖ ∈ I → HasPackages Λ (OE E) I η) →
  (∀ w ∈ UnitaryTraceFormula.ovP L l, J w = AutomorphicRepresentationsGL.Iw w Rank.r) → IsLocA LA pa κa → LB.m = Rank.r → (∀ s, 1 ≤ s → LocalHypotheses₂ LB s (D.oe ϖ)) → (∀ a, η a ∈ maximalIdeal (PS E hA)) →
  𝒬b.K = 𝒬.K → HEq 𝒬b.D 𝒬.D → (∀ n, Function.Injective (ιb n)) → (∀ n i, 𝒬b.X n (ιb n i) = 𝒬.X n i) →
  ∃ (𝔇 : PatchedFunctor (PS E hA) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ U) (W : ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇),
    W.LA = LA ∧ HEq W.pa pa ∧ HEq W.κa κa ∧ HEq W.D D ∧ W.η = η ∧ 𝔇.I = maximalIdeal (PS E hA) ∧
    𝔇.TopDegree = Fintype.card (AutomorphicRepresentationsGL.CP L) * Rank.r ^ 2 - 1 ∧
    ∃ (Pkb : CochainPackage 𝒬b (maximalIdeal (PS E hA)) (GLq L Rank.r) (AdelicGLBiSet L Rank.r) W.η (cStd (OE E) q Rank.r))
      (ρR : ∀ n, 𝒬.R (maximalIdeal (PS E hA)) n →+* 𝒬b.R (maximalIdeal (PS E hA)) n)
      (ρ : ∀ n, 𝒬.WeylInvariantLevelRing (maximalIdeal (PS E hA)) n →+* 𝒬b.WeylInvariantLevelRing (maximalIdeal (PS E hA)) n) (τ : _) (τ' : _),
      (∀ n i, ρR n (𝒬.op (maximalIdeal (PS E hA)) n i) = 𝒬b.op (maximalIdeal (PS E hA)) n (ιb n i)) ∧
      (∀ n a, ρR n (𝒬.o (maximalIdeal (PS E hA)) n a) = 𝒬b.o (maximalIdeal (PS E hA)) n a) ∧
      (∀ n z, ρR n ((𝒬.δ (maximalIdeal (PS E hA)) n z : (𝒬.R (maximalIdeal (PS E hA)) n)ˣ) : 𝒬.R (maximalIdeal (PS E hA)) n) =
          ((𝒬b.δ (maximalIdeal (PS E hA)) n z : (𝒬b.R (maximalIdeal (PS E hA)) n)ˣ) : 𝒬b.R (maximalIdeal (PS E hA)) n) ∧
        ρR n ((𝒬.t (maximalIdeal (PS E hA)) n z : (𝒬.R (maximalIdeal (PS E hA)) n)ˣ) : 𝒬.R (maximalIdeal (PS E hA)) n) =
          ((𝒬b.t (maximalIdeal (PS E hA)) n z : (𝒬b.R (maximalIdeal (PS E hA)) n)ˣ) : 𝒬b.R (maximalIdeal (PS E hA)) n)) ∧
      (∀ n r, InvariantRing.val _ _ (ρ n r) = ρR n (InvariantRing.val _ _ r)) ∧
      Classicality.SemilinearNatMap W.Pk.𝒟 Pkb.𝒟 (fun n r r' => r' = ρ n r) τ ∧ Classicality.SemilinearNatMap Pkb.𝒟 W.Pk.𝒟 (fun n r' r => r' = ρ n r) τ' ∧
      (∀ n X v, τ' n X (τ n X v) = v) ∧ (∀ n X v, τ n X (τ' n X v) = v) ∧
      ∀ (J' : LvJ L Rank.r) (K' : Subgroup (W.LA.G LB.m)), (J' = hyperspecialAtResidueCharLevel l J ∧ K' = hyperspecialSubgroup W.LA LB.m) ∨ (J' = J ∧ K' = W.LA.SemilocalIwahoriSubgroup LB.m) → IsHyperspecialOutsideLevel l J' S →
      ∃ (P' : Classicality.HeckeMonoidDatum (GLq L Rank.r) (W.LA.G LB.m) Unit) (𝔇' : PatchedFunctor (PS E hA) P'.Δ Unit U) (φ' : _) (ε' : _)
        (𝔇b : PatchedFunctor (PS E hA) P'.Δ Unit U) (φb : _) (εb : _),
        P'.K = K' ∧ (P'.Δ : Set (W.LA.G LB.m)) = K' ∧ Classicality.GeneralLinearAtP l W.j J' P' ∧
        Classicality.IsPatchedFunctor (Y := GLLines L Rank.r) W.Pk.𝒟 P' IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp (MulEquiv.refl _) 𝔇' φ' ε' ∧ 𝔇'.I = maximalIdeal (PS E hA) ∧
        Classicality.IsPatchedFunctor (Y := GLLines L Rank.r) Pkb.𝒟 P' IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp (MulEquiv.refl _) 𝔇b φb εb ∧ 𝔇b.I = maximalIdeal (PS E hA) ∧
        ∃ Dt : ℕ, ∀ j > Dt, Classicality.KillsAllFiniteCohomology (Y := GLLines L Rank.r) Pkb.ℰ P' IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp j 1
end ReciprocityAssembly.A
end
end
section

open ChangeOfWeight Classicality Filter CategoryTheory NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation
open AdelicSymplecticBasics (Fv)
open UnitaryLift (cP)
open ArithmeticGroupCohomology (GLa GLq localComponentGL)
open IwahoriModel (Rank)
open NormFunctor (LvJ IsHyperspecialOutsideLevel)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace ReciprocityAssembly.A
instance kerPrimeQ {R K : Type} [CommRing R] [Field K] (z : R →+* K) : (RingHom.ker z).IsPrime := RingHom.ker_isPrime z
variable [Rank] {l : ℕ} [Fact l.Prime] {E E' : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {Λ : AuxiliaryLocalData L l q U} {𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)} {J : LvJ L Rank.r} {hA : ℕ} [IsLocalRing (PS E hA)] [IsLocalRing (PS E' 0)]
  {O₁ O₂ : Subring E} {O₂' : Subring E'} {LB : LocalDataAtP O₁} {LB' : LocalDataAtP O₂'} {𝔇 : PatchedFunctor (PS E hA) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ U}
  {𝔇' : PatchedFunctor (PS E' 0) LB'.IwahoriTorusMonoid LB'.IwahoriDoubleCoset₃ U}
def hkT {E₁ : Cf l} {hA₁ : ℕ} [IsLocalRing (PS E₁ hA₁)] {O₃ : Subring E₁} {LB₃ : LocalDataAtP O₃} {𝔇₃ : PatchedFunctor (PS E₁ hA₁) LB₃.IwahoriTorusMonoid LB₃.IwahoriDoubleCoset₃ U}
    (W₃ : ConcretePatchedFunctor l E₁ L Λ 𝒬 J hA₁ LB₃ 𝔇₃) (r : ∀ n, 𝒬.WeylInvariantLevelRing (maximalIdeal (PS E₁ hA₁)) n) : 𝔇₃.Tr l :=
  algebraMap _ (𝔇₃.Tr l) fun n => W₃.φ n (MvPolynomial.C (r n))
def bT {E₁ : Cf l} {hA₁ : ℕ} [IsLocalRing (PS E₁ hA₁)] {O₃ : Subring E₁} {LB₃ : LocalDataAtP O₃} {𝔇₃ : PatchedFunctor (PS E₁ hA₁) LB₃.IwahoriTorusMonoid LB₃.IwahoriDoubleCoset₃ U}
    (W₃ : ConcretePatchedFunctor l E₁ L Λ 𝒬 J hA₁ LB₃ 𝔇₃) (b : ∀ n, MvPolynomial LB₃.IwahoriDoubleCoset₃ (𝒬.WeylInvariantLevelRing (maximalIdeal (PS E₁ hA₁)) n)) : 𝔇₃.Tr l :=
  algebraMap _ (𝔇₃.Tr l) fun n => W₃.φ n (b n)
structure PatchedFunctorComparisonData (W : ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇) (W' : ConcretePatchedFunctor l E' L Λ 𝒬 J 0 LB' 𝔇') : Type where
  eV : W.LA.V ≃ W'.LA.V
  hm : LB'.m = LB.m
  eE : LB.Emb ≃ LB'.Emb
  ρ : ∀ n, 𝒬.WeylInvariantLevelRing (maximalIdeal (PS E hA)) n →+* 𝒬.WeylInvariantLevelRing (maximalIdeal (PS E' 0)) n
  cD : LB.IwahoriDoubleCoset₃ ≃ LB'.IwahoriDoubleCoset₃
  ρT : 𝔇.Tr l →+* 𝔇'.Tr l
set_option maxHeartbeats 400000 in
structure IsCoefficientChangeComparison {W : ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇} {W' : ConcretePatchedFunctor l E' L Λ 𝒬 J 0 LB' 𝔇'} (c : PatchedFunctorComparisonData W W') (f : PS E hA →+* PS E' 0) : Prop where
  pa : ∀ v, W'.pa (c.eV v) = W.pa v
  d : ∀ v, W'.LA.d (c.eV v) = W.LA.d v
  pl : ∀ e, W'.LA.pl (W'.D.em (c.eE e)) = c.eV (W.LA.pl (W.D.em e))
  τ : ∀ e (x : L), ((W'.LA.τ (W'.D.em (c.eE e)) ((W'.κa (W'.LA.pl (W'.D.em (c.eE e)))).symm
      (algebraMap L (Fv L (W'.pa (W'.LA.pl (W'.D.em (c.eE e))))) x)) : E') : Ql l) =
    ((W.LA.τ (W.D.em e) ((W.κa (W.LA.pl (W.D.em e))).symm (algebraMap L (Fv L (W.pa (W.LA.pl (W.D.em e)))) x)) : E) : Ql l)
  τp : ∀ e, (((LB'.τ (c.eE e) LB'.ϖp : O₂') : E') : Ql l) = (((LB.τ e LB.ϖp : O₁) : E) : Ql l)
  ϖ : ∀ v, HEq (W'.κa (c.eV v) (W'.LA.ϖ (c.eV v) : W'.LA.K (c.eV v))) (W.κa v (W.LA.ϖ v : W.LA.K v))
  bc : 𝒬.IsCoeffBaseChange (maximalIdeal (PS E hA)) (maximalIdeal (PS E' 0)) f c.ρ
  tor : ∀ (δ : LB.IwahoriTorusMonoid) (a : W.LA.V → Fin LB.m → ℤ), (W.D.φ δ : W.LA.G LB.m) = W.LA.tor a →
    ∃ (δ' : LB'.IwahoriTorusMonoid) (a' : W'.LA.V → Fin LB'.m → ℤ), LB'.cls δ' = c.cD (LB.cls δ) ∧ (W'.D.φ δ' : W'.LA.G LB'.m) = W'.LA.tor a' ∧
      ∀ v (i : Fin LB.m) (i' : Fin LB'.m), (i : ℕ) = i' → a' (c.eV v) i' = a v i
  η : ∀ a, W'.η a = f (W.η a)
  t0 : LB'.t0c = c.cD LB.t0c
  alg : ∀ a, c.ρT (𝔇.alg l a) = 𝔇'.alg l (f a)
  ut : ∀ t, c.ρT (𝔇.utT l t) = 𝔇'.utT l (c.cD t)
  hk : ∀ r : ∀ n, 𝒬.WeylInvariantLevelRing (maximalIdeal (PS E hA)) n, c.ρT (hkT W r) = hkT W' fun n => c.ρ n (r n)
  all : ∀ b : ∀ n, MvPolynomial LB.IwahoriDoubleCoset₃ (𝒬.WeylInvariantLevelRing (maximalIdeal (PS E hA)) n),
    c.ρT (bT W b) = bT W' fun n => MvPolynomial.rename c.cD (MvPolynomial.map (c.ρ n) (b n))

def ConcretePointBaseChange : Prop := ∀ [Rank] (l : ℕ) [Fact l.Prime] (E E' : Cf l) (L : Fld) [NumberField L] [IsCMField L] (q : ℕ) (U : Ultrafilter ℕ)
  [IsDiscreteValuationRing (OE E)] [IsDiscreteValuationRing (OE E')] (Λ : AuxiliaryLocalData L l q U) (𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r))
  (J : LvJ L Rank.r) ix (S : Finset (AdelicSymplecticBasics.Pl L)) (hA hB : ℕ) [IsLocalRing (PS E hA)] [IsLocalRing (PS E' 0)] (O₁ : Subring E) [IsLocalRing O₁]
  (O₂' : Subring E') [IsLocalRing O₂'] (LB : LocalDataAtP O₁) (LB' : LocalDataAtP O₂') (𝔇 : PatchedFunctor (PS E hA) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ U)
  (𝔇' : PatchedFunctor (PS E' 0) LB'.IwahoriTorusMonoid LB'.IwahoriDoubleCoset₃ U) (W : ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇) (W' : ConcretePatchedFunctor l E' L Λ 𝒬 J 0 LB' 𝔇')
  (f : PS E hA →+* PS E' 0) (c : PatchedFunctorComparisonData W W') (hc : IsCoefficientChangeComparison c f) (s : ℕ) (ϖ : OE E) (ϖ' : OE E') [Algebra O₁ (PS E hA)] [Algebra O₂' (PS E' 0)]
  (hL : LocalHypotheses₂ LB s (W.D.oe ϖ)) (hL' : LocalHypotheses₂ LB' s (W'.D.oe ϖ')) (lam : LB.Emb → Fin LB.m → ℤ) (hlam : ∀ e, Antitone (lam e))
  (lam' : LB'.Emb → Fin LB'.m → ℤ) (hlam' : ∀ e, Antitone (lam' e)) (I : Ideal (PS E hA)) (V : ProfiniteCoefficientModule (PS E hA) LB.IwahoriTorusMonoid)
  (𝒦 : DeltaFunctor (𝔇.Tr l) (ProfiniteCoefficientModule (PS E hA) LB.IwahoriTorusMonoid)) (𝒦' : DeltaFunctor (𝔇'.Tr l) (ProfiniteCoefficientModule (PS E' 0) LB'.IwahoriTorusMonoid)) (z : 𝔇.Tr l →+* Ql l),
  FiniteDimensional ℚ_[l] E' → E ≤ E' → I ≤ RingHom.ker f → (∀ a, W'.η a ∈ maximalIdeal (PS E' 0)) → CoefficientRingConditions l (OE E) E ϖ → CoefficientRingConditions l (OE E') E' ϖ' → 0 < Rank.r →
  IsHyperspecialOutsideLevel l J S → GeneralLinearGlobalData 𝒬 J ix → (∀ w ∈ UnitaryTraceFormula.ovP L l, J w = AutomorphicRepresentationsGL.Iw w Rank.r) →
  (∀ (A : Type) [CommRing A] [Algebra (OE E') A] (I : Ideal A) (η : Fin q → A), (∀ a, η a ∈ I) → algebraMap _ A ϖ' ∈ I →
    HasPackages Λ (OE E') I η) →
  (∀ x, algebraMap O₁ (PS E hA) (W.D.oe x) = MvPowerSeries.C x) → (∀ x, algebraMap O₂' (PS E' 0) (W'.D.oe x) = MvPowerSeries.C x) →
  (∀ o : OE E, z (𝔇.alg l (MvPowerSeries.C o)) = (o : Ql l)) → Nonempty ((PS E hA ⧸ I) ≃ₐ[OE E] PS E hB) →
  (∀ j, IsFiniteAfterInvertingP (𝔇.alg l) l (𝒦.K j V)) →
  (∀ e (i : Fin LB'.m), lam' (c.eE e) i = lam e (Fin.cast c.hm i)) →
  hL.IsStd lam hlam I V → IsAnchoredToPlainComplexes 𝔇 l 𝒦 → IsAnchoredToPlainComplexes 𝔇' l 𝒦' →
  (∀ a, ∃ o : OE E', z (𝔇.alg l a) = (o : Ql l) ∧ f a = MvPowerSeries.C o) →
  (∀ t, ∃ o : OE E', z (𝔇.utT l t) = (o : Ql l)) → ¬ 𝒦.Van (RingHom.ker z) V →
  ∃ (z' : 𝔇'.Tr l →+* Ql l) (V' : ProfiniteCoefficientModule (PS E' 0) LB'.IwahoriTorusMonoid),
    z'.comp c.ρT = z ∧ (∀ t, z' (𝔇'.utT l (c.cD t)) = z (𝔇.utT l t)) ∧ (∀ o : OE E', z' (𝔇'.alg l (MvPowerSeries.C o)) = (o : Ql l)) ∧
    hL'.IsStd lam' hlam' ⊥ V' ∧ ¬ 𝒦'.Van (RingHom.ker z') V'
def CmpEx : Prop := ∀ [Rank] (l : ℕ) [Fact l.Prime] (E E' : Cf l) (L : Fld) [NumberField L] [IsCMField L] (q : ℕ) (U : Ultrafilter ℕ)
  [IsDiscreteValuationRing (OE E)] [IsDiscreteValuationRing (OE E')] (Λ : AuxiliaryLocalData L l q U) (𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)) ix
  (J : LvJ L Rank.r) (S : Finset (AdelicSymplecticBasics.Pl L)) (hA : ℕ) [IsLocalRing (PS E hA)] [IsLocalRing (PS E' 0)] (O₁ : Subring E)
  [IsLocalRing O₁] (LB : LocalDataAtP O₁) (𝔇 : PatchedFunctor (PS E hA) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ U) (W : ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇) (ϖ : OE E) (ϖ' : OE E')
  (f : PS E hA →+* PS E' 0),
  FiniteDimensional ℚ_[l] E' → E ≤ E' → CoefficientRingConditions l (OE E) E ϖ → CoefficientRingConditions l (OE E') E' ϖ' → (∀ (σ : L →+* Ql l) x, σ x ∈ E) → 0 < Rank.r →
  IsHyperspecialOutsideLevel l J S → GeneralLinearGlobalData 𝒬 J ix → (∀ w ∈ UnitaryTraceFormula.ovP L l, J w = AutomorphicRepresentationsGL.Iw w Rank.r) →
  (∀ (A : Type) [CommRing A] [Algebra (OE E') A] (I : Ideal A) (η : Fin q → A), (∀ a, η a ∈ I) → algebraMap _ A ϖ' ∈ I →
    HasPackages Λ (OE E') I η) →
  (∀ x : OE E, ∃ y : OE E', (y : Ql l) = x ∧ f (MvPowerSeries.C x) = MvPowerSeries.C y) → (∀ a, f (W.η a) ∈ maximalIdeal (PS E' 0)) →
  ∃ (O₂' : Subring E') (_ : IsLocalRing O₂') (LB' : LocalDataAtP O₂') (𝔇' : PatchedFunctor (PS E' 0) LB'.IwahoriTorusMonoid LB'.IwahoriDoubleCoset₃ U) (W' : ConcretePatchedFunctor l E' L Λ 𝒬 J 0 LB' 𝔇'),
    (∃ c : PatchedFunctorComparisonData W W', IsCoefficientChangeComparison c f) ∧ ∀ s, 1 ≤ s → LocalHypotheses₂ LB' s (W'.D.oe ϖ')
end ReciprocityAssembly.A
end
end
