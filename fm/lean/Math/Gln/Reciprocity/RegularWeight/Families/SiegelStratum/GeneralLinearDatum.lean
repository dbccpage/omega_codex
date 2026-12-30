import Gln.Reciprocity.RegularWeight.Families.SiegelStratum.TwistedDatum
import Gln.Reciprocity.RegularWeight.Families.Classicality.ClassicalQuotient
import Gln.Reciprocity.RegularWeight.Families.DistributionModules.LocalDataComparison

open ChangeOfWeight Filter CategoryTheory NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation
open AdelicSymplecticBasics (Fv)
open UnitaryLift (cP)
open ArithmeticGroupCohomology (GLa GLq localComponentGL)
open IwahoriModel (Rank)
open NormFunctor (LvJ IsHyperspecialOutsideLevel)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
def cStd (O : Type) [CommRing O] (q m : ℕ) : ℕ → PlaceRankIndex q m → Fin q → LaurentRingAtQ O q m :=
  fun _ z a => if a = z.1 then AddMonoidAlgebra.single (Pi.single z (-1)) 1 else 0
variable [Rank]
structure GLmLevelInput (l : ℕ) [Fact l.Prime] (E : Cf l) (L : Fld) [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ} (Λ : AuxiliaryLocalData L l q U)
    (𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)) : Type 1 where
  ϖ : OE E
  Lc : LocalDataAtPrime l (OE E) E
  pv : Lc.V → AdelicSymplecticBasics.Pl L
  κ : ∀ v, Lc.K v ≃+* Fv L (pv v)
  Gl : Glob Lc pv κ
  v₀ : Lc.V
  PG : HeckeMonoidDatum (GLq L Rank.r) (Lc.dbl.G Rank.r) (IxG Lc.V Rank.r)
  η : Fin q → OE E
  Pk : CochainPackage 𝒬 (Ideal.span {ϖ}) (GLq L Rank.r) (AdelicGLBiSet L Rank.r) η (cStd (OE E) q Rank.r)
  β : Lc.dbl.Emb → Fin Rank.r → ℤ
  ζ : (∀ n, MvPolynomial (IxG Lc.V Rank.r) (𝒬.WeylInvariantLevelRing (Ideal.span {ϖ}) n)) →+* Ql l
  h : ℕ
  u₀ : (OE E)ˣ
section
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U}
  {𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)}
structure GLmLevelInput.Ok [IsDiscreteValuationRing (OE E)] (X : GLmLevelInput l E L Λ 𝒬) (J : LvJ L Rank.r) : Prop where
  fd : FiniteDimensional ℚ_[l] E
  coefficientConditions : CoefficientRingConditions l (OE E) E X.ϖ
  loc : IsLoc X.Lc X.pv X.κ
  generalLinearAtP₂ : GeneralLinearAtP l X.Gl.jG J X.PG
  kg : X.PG.K = X.Lc.dbl.SemilocalIwahoriSubgroup Rank.r ∧ X.PG.Δ = X.Lc.dbl.IwahoriDominantMonoid Rank.r
  tg : ∀ a, (X.PG.t a : X.Lc.dbl.G Rank.r) = X.Lc.dbl.tor (exG a)
  eta : ∀ i, X.ϖ ∣ X.η i
  con : ∀ o, X.ζ (X.Pk.𝒟.al _ o) = o
  occ : ∃ (C : ℕ) (η₀ : X.Lc.dbl.Emb → Fin Rank.r → ℤ)
    (𝔟 : MonoidActionMatrices (PowerSeries (OE E)) X.PG.Δ (X.Lc.dbl.MonomialExponent Rank.r) (PowerSeries.C X.ϖ) LocalDataAtPrime.deg C) (M₀ : ProfiniteCoefficientModule (OE E) X.PG.Δ),
    LocalDataAtPrime.Pts X.β η₀ 𝔟 ∧ IsMono 𝔟 PowerSeries.constantCoeff Set.univ M₀ ∧ ∃ j, ¬ ZeroAt (RingHom.ker X.ζ)
      (((X.Pk.𝒟.cy (Y := GLLines L Rank.r) X.PG IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp M₀).cone (X.Pk.𝒟.th (.inl ()) (X.ϖ ^ X.h * X.u₀))).L U j)
end
structure IsLocA {l : ℕ} [Fact l.Prime] {L : Fld} [NumberField L] [IsCMField L] {O E : Type} [CommRing O] [Field E] [Algebra O E]
    [Algebra ℚ_[l] E] (LA : LocalDataAtPrime l O E) (pa : LA.V → AdelicSymplecticBasics.Pl L) (κa : ∀ v, LA.K v ≃+* Fv L (pa v)) : Prop where
  inj : Function.Injective pa
  mem : ∀ w, w ∈ UnitaryTraceFormula.ovP L l ↔ ∃ v, w = pa v
  spl : ∀ v, cP (pa v) ≠ pa v
  int : ∀ v x, x ∈ LA.Ov v ↔ Valued.v (κa v x) ≤ 1
  cj : ∀ v v' (h : cP (pa v) = pa v'), κa v' (LA.ϖ v' : LA.K v') = UnitaryLift.cL h (κa v (LA.ϖ v : LA.K v))
structure ConcretePatchedFunctor (l : ℕ) [Fact l.Prime] (E : Cf l) (L : Fld) [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ} (Λ : AuxiliaryLocalData L l q U)
    (𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)) (J : LvJ L Rank.r) (hA : ℕ) [IsLocalRing (PS E hA)] {O' : Subring E} (LB : LocalDataAtP O')
    (𝔇 : PatchedFunctor (PS E hA) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ U) : Type 1 where
  LA : LocalDataAtPrime l (OE E) E
  pa : LA.V → AdelicSymplecticBasics.Pl L
  κa : ∀ v, LA.K v ≃+* Fv L (pa v)
  loc : IsLocA LA pa κa
  rk : LB.m = Rank.r
  D : PhiModuleTheory.D.LocalDataDictionary O' LB LA
  j : GLa L Rank.r →* LA.G LB.m
  hj : ∀ g v a b, κa v ((j g v).val a b) = (localComponentGL (pa v) g).val (a.cast rk) (b.cast rk)
  P : HeckeMonoidDatum (GLq L Rank.r) (LA.G LB.m) LB.IwahoriDoubleCoset₃
  generalLinearAtP₂ : GeneralLinearAtP l j J P
  kk : P.K = LA.SemilocalIwahoriSubgroup LB.m
  e : P.Δ ≃* LB.IwahoriTorusMonoid
  he : ∀ δ, (D.φ (e δ) : LA.G LB.m) = δ
  tor : ∀ t, ∃ a : LA.V → Fin LB.m → ℤ, (∀ v, Antitone (a v) ∧ 0 ≤ a v) ∧ (P.t t : LA.G LB.m) = LA.tor a
  tcl : ∀ (δ : LB.IwahoriTorusMonoid) a, (D.φ δ : LA.G LB.m) = LA.tor a → (P.t (LB.cls δ) : LA.G LB.m) = LA.tor a
  η : Fin q → PS E hA
  Pk : CochainPackage 𝒬 (maximalIdeal (PS E hA)) (GLq L Rank.r) (AdelicGLBiSet L Rank.r) η (cStd (OE E) q Rank.r)
  φ : ∀ n, MvPolynomial LB.IwahoriDoubleCoset₃ (𝒬.WeylInvariantLevelRing (maximalIdeal (PS E hA)) n) ≃+* 𝔇.H n
  ε : ∀ n (a : FiniteCoefficientModule (PS E hA) LB.IwahoriTorusMonoid) i, (cyC (Y := GLLines L Rank.r) IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp
    (indRep P (Pk.𝒟.F n) (restrictFiniteModule₂ e.toMonoidHom a))).X i ≃+ (𝔇.D n a).X i
  pat : IsPatchedFunctor (Y := GLLines L Rank.r) Pk.𝒟 P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp e 𝔇 φ ε
  cls : 𝔇.cls = LB.cls
namespace T
omit [Rank] in
def InputDatumOfNonvanishing : Prop := ∀ [Rank] (l : ℕ) [Fact l.Prime] (E : Cf l) (L : Fld) [NumberField L] [IsCMField L] (q : ℕ) (U : Ultrafilter ℕ)
  [IsDiscreteValuationRing (OE E)] (Λ : AuxiliaryLocalData L l q U) (𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)) ix (J : LvJ L Rank.r) (S : Finset (AdelicSymplecticBasics.Pl L))
  (hA hB : ℕ) [IsLocalRing (PS E hA)] (O' : Subring E) [IsLocalRing O'] (LB : LocalDataAtP O') (𝔇 : PatchedFunctor (PS E hA) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ U)
  (W : ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇) (ϖ : OE E) (s : ℕ) [Algebra (PS E hA) (PS E hB)] [IsScalarTower (OE E) (PS E hA) (PS E hB)]
  [Algebra O' (PS E hB)] (lam i : LB.Emb → Fin LB.m → ℤ) (M : ProfiniteCoefficientModule (PS E hA) LB.IwahoriTorusMonoid) (u : PS E hA) (𝒦 : DeltaFunctor (𝔇.Tr l) (ProfiniteCoefficientModule (PS E hA) LB.IwahoriTorusMonoid))
  (z : 𝔇.Tr l →+* Ql l) (f : PS E hA →ₐ[OE E] OE E) (w₀ : AdelicSymplecticBasics.Pl L) [(RingHom.ker z).IsPrime],
  FiniteDimensional ℚ_[l] E → CoefficientRingConditions l (OE E) E ϖ → (∀ (σ : L →+* Ql l) x, σ x ∈ E) → 0 < Rank.r → IsHyperspecialOutsideLevel l J S → GeneralLinearGlobalData 𝒬 J ix →
  (∀ (A : Type) [CommRing A] [Algebra (OE E) A] (I : Ideal A) (η : Fin q → A), (∀ a, η a ∈ I) → algebraMap _ A ϖ ∈ I → HasPackages Λ (OE E) I η) →
  PhiModuleTheory.D.Hyp LB s → (∀ e, W.D.oe ϖ ∣ LB.τ e LB.ϖp) → (∀ a, W.η a ∈ maximalIdeal _) →
  Function.Surjective (algebraMap (PS E hA) (PS E hB)) → (∀ x, algebraMap O' (PS E hB) (W.D.oe x) = MvPowerSeries.C x) →
  (∀ e, Antitone (lam e) ∧ PhiModuleTheory.O.DomLe (i e) (lam e)) →
  PhiModuleTheory.O.IsBad LB s (PS E hA) (MvPowerSeries.C ϖ) (maximalIdeal _) (PS E hB) lam i M →
  (∀ j, Nonempty (𝒦.K j M ≃ₗ[𝔇.Tr l] LocalizedModule (Submonoid.powers ((l : ℕ) : ∀ n, 𝔇.H n)) (Pk.FiniteSlopeCohomologyLimit 𝔇 LB.t0c u M j))) →
  (∃ (h : ℕ) (v : (PS E hA)ˣ), u = (MvPowerSeries.C ϖ : PS E hA) ^ h * (v : PS E hA)) →
  (∀ a, z (𝔇.alg l a) = (f a : Ql l)) → f u ≠ 0 → w₀ ∈ UnitaryTraceFormula.ovP L l → ¬ 𝒦.Van (RingHom.ker z) M →
  ∃ (X : GLmLevelInput l E L Λ 𝒬) (I : LocalDataIso W.LA X.Lc.dbl), X.Ok J ∧ X.ϖ = ϖ ∧ X.pv X.v₀ = w₀ ∧ (∀ a, X.η a = f (W.η a)) ∧
    (∀ v, W.pa (I.pv (v, false)) = X.pv v ∧ W.pa (I.pv (v, true)) = cP (X.pv v)) ∧
    (∀ v (x : L), X.κ v (I.fk (v, false) ((W.κa _).symm (algebraMap L _ x))) = algebraMap L _ x ∧
      X.κ v (I.fk (v, true) ((W.κa _).symm (algebraMap L _ x))) = algebraMap L _ (star x)) ∧
    (∀ e (k : Fin Rank.r), X.β (e, false) k = i (W.D.em.symm (I.em (e, false))) (k.cast W.rk.symm).rev ∧
      X.β (e, true) k = -i (W.D.em.symm (I.em (e, true))) (k.cast W.rk.symm)) ∧
    (∃ ρ, 𝒬.IsCoeffBaseChange (maximalIdeal (PS E hA)) (Ideal.span {X.ϖ}) (f : PS E hA →+* OE E) ρ ∧
      ∀ r : ∀ n, 𝒬.WeylInvariantLevelRing (maximalIdeal (PS E hA)) n, X.ζ (cR _ fun n => ρ n (r n)) = z (algebraMap _ (𝔇.Tr l) fun n => W.φ n (MvPolynomial.C (r n)))) ∧
    ∀ (v : X.Lc.V) (k : Fin (Rank.r + 1)) (δ : LB.IwahoriTorusMonoid),
      (W.D.φ δ : W.LA.G LB.m) = W.LA.tor (fun v' a => if v' = I.pv (v, false) ∧ a.val < k.val then 1 else 0) →
      z (𝔇.utT l (LB.cls δ)) = X.ζ (fun _ => MvPolynomial.X (.inr (.inl ((v, false), k)))) *
        ∏ e ∈ Finset.univ.filter (fun e => W.LA.pl (W.D.em e) = I.pv (v, false)), (((LB.τ e LB.ϖp : O') : E) : Ql l) ^
          (∑ a ∈ Finset.univ.filter (fun a : Fin LB.m => a.val < k.val), (i e a.rev - lam e a.rev)) ∧
    ((∀ t, z (𝔇.utT l t) ≠ 0) → ∀ a, X.ζ (fun _ => MvPolynomial.X a) ≠ 0)
end T
end Classicality
