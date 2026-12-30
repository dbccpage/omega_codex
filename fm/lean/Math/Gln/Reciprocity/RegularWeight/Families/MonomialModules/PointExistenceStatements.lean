import Gln.Reciprocity.RegularWeight.Families.LimitPoints.FrameAndPoint
import Gln.Reciprocity.RegularWeight.Families.Classicality.ChangeOfCoefficients

open ChangeOfWeight Filter CategoryTheory NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation
open ArithmeticGroupCohomology (GLa GLq localComponentGL)
open IwahoriModel (Rank)
open NormFunctor (LvJ IsHyperspecialOutsideLevel)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace PointExistenceSteps
def HeckeConeNonzeroAt {A Γ 𝒢 σ K : Type} [CommRing A] [Group Γ] [Group 𝒢] [Field K] {U : Ultrafilter ℕ} {R : ℕ → Type} [∀ n, CommRing (R n)] (Y : Type)
    [MulAction Γ Y] (𝒳 : PrimeToPFunctor A Γ U R) (P : HeckeMonoidDatum Γ 𝒢 σ) (M : ProfiniteCoefficientModule A P.Δ) (a : σ) (u : A) (ζ : (∀ n, MvPolynomial σ (R n)) →+* K) : Prop :=
  ∃ j, ¬ ZeroAt (RingHom.ker ζ) (((𝒳.cy (Y := Y) P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp M).cone (𝒳.th a u)).L U j)
def TwMono : Prop := ∀ (O Δ Δ' Mo : Type) [CommRing O] [Monoid Δ] [Monoid Δ'] (ϖ : O) (deg : Mo → ℕ) (C : ℕ)
  (𝔞 : MonoidActionMatrices (PowerSeries O) Δ Mo (PowerSeries.C ϖ) deg C) (φ : Δ' →* Δ) (χ : Δ' →* O),
  ∃ 𝔠 : MonoidActionMatrices (PowerSeries O) Δ' Mo (PowerSeries.C ϖ) deg C, (∀ δ j k, 𝔠.a δ j k = PowerSeries.C (χ δ) * 𝔞.a (φ δ) j k) ∧
    ∀ (B : Type) [CommRing B] [IsLocalRing B] (f : PowerSeries O →+* B) (M : ProfiniteCoefficientModule B Δ), IsMono 𝔞 f Set.univ M →
      IsMono 𝔠 f Set.univ (twP (((f.comp PowerSeries.C).toMonoidHom).comp χ) (resP φ M))
def RadPt : Prop := ∀ [Rank] (l : ℕ) [Fact l.Prime] (E : Cf l) (L : Fld) [NumberField L] [IsCMField L] (q : ℕ) (U : Ultrafilter ℕ)
  [IsDiscreteValuationRing (OE E)] (Λ : AuxiliaryLocalData L l q U) (𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)) (ix : ∀ n, 𝒬.I n → AdelicSymplecticBasics.Pl L × ℕ × Bool)
  (J : LvJ L Rank.r) (S : Finset (AdelicSymplecticBasics.Pl L))
  (hA hB : ℕ) [IsLocalRing (PS E hA)] (O' : Subring E) [IsLocalRing O'] (LB : LocalDataAtP O') (𝔇 : PatchedFunctor (PS E hA) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ U)
  (W : ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇) (ϖ : OE E) (s : ℕ) [Algebra (PS E hA) (PS E hB)] [IsScalarTower (OE E) (PS E hA) (PS E hB)]
  [Algebra O' (PS E hB)] (lam i : LB.Emb → Fin LB.m → ℤ) (M : ProfiniteCoefficientModule (PS E hA) LB.IwahoriTorusMonoid) (u : PS E hA) (𝒦 : DeltaFunctor (𝔇.Tr l) (ProfiniteCoefficientModule (PS E hA) LB.IwahoriTorusMonoid))
  (z : 𝔇.Tr l →+* Ql l) (f : PS E hA →ₐ[OE E] OE E) (w₀ : AdelicSymplecticBasics.Pl L) [(RingHom.ker z).IsPrime] [IsLocalRing (PS E hB)],
  FramePointStatements.Hy l E L q U Λ 𝒬 ix J S hA hB O' LB 𝔇 W ϖ s lam i M u 𝒦 z f w₀ →
  let f₀ : PowerSeries (OE E) →+* PS E hB := MvPowerSeries.C.comp PowerSeries.constantCoeff
  let gA := IsScalarTower.toAlgHom (OE E) (PS E hA) (PS E hB)
  ∃ (χ : LB.IwahoriTorusMonoid →* OE E) (C : ℕ) (𝔞 : MonoidActionMatrices (PowerSeries (OE E)) (W.LA.IwahoriDominantMonoid LB.m) (W.LA.MonomialExponent LB.m) (PowerSeries.C ϖ) LocalDataAtPrime.deg C)
    (M₀ : ProfiniteCoefficientModule (PS E hB) (W.LA.IwahoriDominantMonoid LB.m)) (PkB : CochainPackage 𝒬 (maximalIdeal (PS E hB)) (GLq L Rank.r) (AdelicGLBiSet L Rank.r) (gA ∘ W.η) (cStd (OE E) q Rank.r))
    (ρ : _) (g : PS E hB →ₐ[OE E] OE E) (ζ : (∀ n, MvPolynomial LB.IwahoriDoubleCoset₃ (𝒬.WeylInvariantLevelRing (maximalIdeal (PS E hB)) n)) →+* Ql l),
    LocRadD LB W.LA W.D s (PS E hA) (PS E hB) (algebraMap _ _) f₀ lam i M χ C ϖ 𝔞 M₀ ∧
    𝒬.IsCoeffBaseChange (maximalIdeal (PS E hA)) (maximalIdeal (PS E hB)) (gA : PS E hA →+* PS E hB) ρ ∧ g.comp gA = f ∧
    ζ.comp (piMvPolynomialMap LB.IwahoriDoubleCoset₃ ρ) = z.comp ((algebraMap (∀ n, 𝔇.H n) (𝔇.Tr l)).comp (RingEquiv.piCongrRight W.φ).toRingHom) ∧
    (∀ b, ζ (PkB.𝒟.al LB.IwahoriDoubleCoset₃ b) = g b) ∧
    HeckeConeNonzeroAt (GLLines L Rank.r) PkB.𝒟 W.P (twP (((f₀.comp PowerSeries.C).toMonoidHom).comp (χ.comp W.e.toMonoidHom))
      (resP (W.D.φ.comp W.e.toMonoidHom) M₀)) LB.t0c (gA u) ζ
def FibPt : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (L : Fld) [NumberField L] [IsCMField L] (m q : ℕ) (U : Ultrafilter ℕ)
  [IsDiscreteValuationRing (OE E)] (Λ : AuxiliaryLocalData L l q U) (𝒬 : GlobalLevelData Λ m (GLa L m)) (ix : ∀ n, 𝒬.I n → AdelicSymplecticBasics.Pl L × ℕ × Bool) (J : LvJ L m)
  (S : Finset (AdelicSymplecticBasics.Pl L)) (hB : ℕ) [IsLocalRing (PS E hB)] (ϖ : OE E) (𝒢 σ Mo : Type) [Group 𝒢] (P : HeckeMonoidDatum (GLq L m) 𝒢 σ) (jp : GLa L m →* 𝒢)
  (deg : Mo → ℕ) (C : ℕ) (𝔠 : MonoidActionMatrices (PowerSeries (OE E)) P.Δ Mo (PowerSeries.C ϖ) deg C) (a : σ) (η : Fin q → PS E hB)
  (c : ℕ → PlaceRankIndex q m → Fin q → LaurentRingAtQ (OE E) q m) (g : PS E hB →ₐ[OE E] OE E)
  (PkB : CochainPackage 𝒬 (maximalIdeal (PS E hB)) (GLq L m) (AdelicGLBiSet L m) η c) (Pk : CochainPackage 𝒬 (Ideal.span {ϖ}) (GLq L m) (AdelicGLBiSet L m) (g ∘ η) c)
  (N : ProfiniteCoefficientModule (PS E hB) P.Δ) (N₀ : ProfiniteCoefficientModule (OE E) P.Δ) (h : ℕ) (v : (PS E hB)ˣ)
  (ζ : (∀ n, MvPolynomial σ (𝒬.WeylInvariantLevelRing (maximalIdeal (PS E hB)) n)) →+* Ql l),
  FiniteDimensional ℚ_[l] E → CoefficientRingConditions l (OE E) E ϖ → 0 < m → GeneralLinearGlobalData 𝒬 J ix → IsHyperspecialOutsideLevel l J S → GeneralLinearAtP l jp J P → (∀ x, η x ∈ maximalIdeal _) →
  (∀ j k, j ≠ k → 𝔠.a (P.t a) j k = 0) → (∀ j, PowerSeries.C ϖ ^ deg j ∣ 𝔠.a (P.t a) j j) →
  IsMono 𝔠 (MvPowerSeries.C.comp PowerSeries.constantCoeff) Set.univ N → IsMono 𝔠 PowerSeries.constantCoeff Set.univ N₀ →
  (∀ b, ζ (PkB.𝒟.al σ b) = g b) → HeckeConeNonzeroAt (GLLines L m) PkB.𝒟 P N a ((MvPowerSeries.C ϖ : PS E hB) ^ h * (v : PS E hB)) ζ →
  ∃ (ρ : _) (ζ₀ : (∀ n, MvPolynomial σ (𝒬.WeylInvariantLevelRing (Ideal.span {ϖ}) n)) →+* Ql l),
    𝒬.IsCoeffBaseChange (maximalIdeal (PS E hB)) (Ideal.span {ϖ}) (g : PS E hB →+* OE E) ρ ∧ ζ₀.comp (piMvPolynomialMap σ ρ) = ζ ∧
    (∀ o, ζ₀ (Pk.𝒟.al σ o) = o) ∧ HeckeConeNonzeroAt (GLLines L m) Pk.𝒟 P N₀ a (ϖ ^ h * g (v : PS E hB)) ζ₀
def ReTw : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) [IsDiscreteValuationRing (OE E)] (ϖ : OE E) (N : ℕ) (Γ σ Y : Type) [Group Γ] [MulAction Γ Y]
  (U : Ultrafilter ℕ) (R : ℕ → Type) [∀ n, CommRing (R n)] (𝒳 : PrimeToPFunctor (OE E) Γ U R) (LA Lc : LocalDataAtPrime l (OE E) E) (I : LocalDataIso LA Lc.dbl)
  (P : HeckeMonoidDatum Γ (LA.G N) σ) (PG : HeckeMonoidDatum Γ (Lc.dbl.G N) (IxG Lc.V N)) (φ : P.Δ →* LA.IwahoriDominantMonoid N) (χ : P.Δ →* OE E) (C D : ℕ) (β : LA.Emb → Fin N → ℤ)
  (𝔞 : MonoidActionMatrices (PowerSeries (OE E)) (LA.IwahoriDominantMonoid N) (LA.MonomialExponent N) (PowerSeries.C ϖ) LocalDataAtPrime.deg C) (M₀ : ProfiniteCoefficientModule (OE E) (LA.IwahoriDominantMonoid N)) (a : σ) (u : OE E)
  (ζ₀ : (∀ n, MvPolynomial σ (R n)) →+* Ql l),
  FiniteDimensional ℚ_[l] E → CoefficientRingConditions l (OE E) E ϖ → 0 < N → 𝒳.I = Ideal.span {ϖ} → FinAll (Y := Y) 𝒳 PG IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp D →
  P.K = LA.SemilocalIwahoriSubgroup N → (∀ δ, (φ δ : LA.G N) = δ) → (∀ t, ∃ x : LA.V → Fin N → ℤ, (∀ v, Antitone (x v) ∧ 0 ≤ x v) ∧ (P.t t : LA.G N) = LA.tor x) →
  (P.t a : LA.G N) = LA.tor (fun _ k => (N : ℤ) - 1 - k.val) → (∀ δ : P.Δ, (δ : LA.G N) ∈ P.K → χ δ = 1) → (∀ t, χ (P.t t) ≠ 0) →
  PG.K = Lc.dbl.SemilocalIwahoriSubgroup N → PG.Δ = Lc.dbl.IwahoriDominantMonoid N → (∀ b, (PG.t b : Lc.dbl.G N) = Lc.dbl.tor (exG b)) →
  (∀ γ v i j, (PG.ι γ v).val i j = if v.2 = true then I.fk v ((P.ι γ (I.pv v))⁻¹.val j.rev i.rev) else I.fk v ((P.ι γ (I.pv v)).val i j)) →
  LocalDataAtPrime.Pts β (fun _ _ => 0) 𝔞 → IsMono 𝔞 PowerSeries.constantCoeff Set.univ M₀ → (∀ o, ζ₀ (𝒳.al σ o) = o) → u ≠ 0 →
  HeckeConeNonzeroAt Y 𝒳 P (twP χ (resP φ M₀)) a u ζ₀ →
  ∃ (ζ : (∀ n, MvPolynomial (IxG Lc.V N) (R n)) →+* Ql l) (h : ℕ) (u₀ : (OE E)ˣ) (C' : ℕ) (η₀ : Lc.dbl.Emb → Fin N → ℤ)
    (𝔟 : MonoidActionMatrices (PowerSeries (OE E)) PG.Δ (Lc.dbl.MonomialExponent N) (PowerSeries.C ϖ) LocalDataAtPrime.deg C') (M₁ : ProfiniteCoefficientModule (OE E) PG.Δ),
    LocalDataAtPrime.Pts (dualWeightOn {v : Lc.dbl.V | v.2 = true} fun e => β (I.em e)) η₀ 𝔟 ∧ IsMono 𝔟 PowerSeries.constantCoeff Set.univ M₁ ∧
    HeckeConeNonzeroAt Y 𝒳 PG M₁ (.inl ()) (ϖ ^ h * u₀) ζ ∧ (∀ r, ζ (cR _ r) = ζ₀ (cR _ r)) ∧
    (∀ t v k, (P.t t : LA.G N) = LA.tor (fun v' x => if v' = I.pv (v, false) ∧ x.val < k.val then 1 else 0) →
      ζ₀ (fun _ => MvPolynomial.X t) = (χ (P.t t) : Ql l) * ζ fun _ => MvPolynomial.X (.inr (.inl ((v, false), k)))) ∧
    ((∀ t, ζ₀ (fun _ => MvPolynomial.X t) ≠ 0) → (∀ x : LA.V → Fin N → ℤ, (∀ v, Antitone (x v) ∧ 0 ≤ x v) → ∃ t, (P.t t : LA.G N) = LA.tor x) →
      ∀ b, ζ (fun _ => MvPolynomial.X b) ≠ 0)
def PtExOf : Prop := TwMono → RadPt → FibPt → ReTw → T.GlobEx → T.GeneralLinearCohomologyBounds → T.MkP → T.LocalIwahoriFactorisation → T.PtsId → T.MonomialModuleProperties → T.AuxiliaryLevelDataExists → FramePointStatements.T.PtEx
end PointExistenceSteps
end Classicality
