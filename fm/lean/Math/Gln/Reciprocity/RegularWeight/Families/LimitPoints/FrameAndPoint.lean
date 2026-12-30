import Gln.Reciprocity.RegularWeight.Families.SiegelStratum.Statement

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
namespace FramePointStatements
section
variable [Rank]
structure Hy [Rank] (l : ℕ) [Fact l.Prime] (E : Cf l) (L : Fld) [NumberField L] [IsCMField L] (q : ℕ) (U : Ultrafilter ℕ)
  [IsDiscreteValuationRing (OE E)] (Λ : AuxiliaryLocalData L l q U) (𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)) (ix : ∀ n, 𝒬.I n → AdelicSymplecticBasics.Pl L × ℕ × Bool)
  (J : LvJ L Rank.r) (S : Finset (AdelicSymplecticBasics.Pl L))
  (hA hB : ℕ) [IsLocalRing (PS E hA)] (O' : Subring E) [IsLocalRing O'] (LB : LocalDataAtP O') (𝔇 : PatchedFunctor (PS E hA) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ U)
  (W : ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇) (ϖ : OE E) (s : ℕ) [Algebra (PS E hA) (PS E hB)] [IsScalarTower (OE E) (PS E hA) (PS E hB)]
  [Algebra O' (PS E hB)] (lam i : LB.Emb → Fin LB.m → ℤ) (M : ProfiniteCoefficientModule (PS E hA) LB.IwahoriTorusMonoid) (u : PS E hA) (𝒦 : DeltaFunctor (𝔇.Tr l) (ProfiniteCoefficientModule (PS E hA) LB.IwahoriTorusMonoid))
  (z : 𝔇.Tr l →+* Ql l) (f : PS E hA →ₐ[OE E] OE E) (w₀ : AdelicSymplecticBasics.Pl L) [(RingHom.ker z).IsPrime] : Prop where
  fd : FiniteDimensional ℚ_[l] E
  coefficientConditions : CoefficientRingConditions l (OE E) E ϖ
  emb : ∀ (σ : L →+* Ql l) x, σ x ∈ E
  rk : 0 < Rank.r
  gj : IsHyperspecialOutsideLevel l J S
  generalLinearData : GeneralLinearGlobalData 𝒬 J ix
  pk : ∀ (A : Type) [CommRing A] [Algebra (OE E) A] (I : Ideal A) (η : Fin q → A), (∀ a, η a ∈ I) → algebraMap _ A ϖ ∈ I → HasPackages Λ (OE E) I η
  hyp : PhiModuleTheory.D.Hyp LB s
  dv : ∀ e, W.D.oe ϖ ∣ LB.τ e LB.ϖp
  eta_mem_maximalIdeal : ∀ a, W.η a ∈ maximalIdeal (PS E hA)
  sur : Function.Surjective (algebraMap (PS E hA) (PS E hB))
  oe : ∀ x, algebraMap O' (PS E hB) (W.D.oe x) = MvPowerSeries.C x
  dom : ∀ e, Antitone (lam e) ∧ PhiModuleTheory.O.DomLe (i e) (lam e)
  bad : PhiModuleTheory.O.IsBad LB s (PS E hA) (MvPowerSeries.C ϖ) (maximalIdeal _) (PS E hB) lam i M
  kl : ∀ j, Nonempty (𝒦.K j M ≃ₗ[𝔇.Tr l] LocalizedModule (Submonoid.powers ((l : ℕ) : ∀ n, 𝔇.H n)) (Pk.FiniteSlopeCohomologyLimit 𝔇 LB.t0c u M j))
  slopeData : ∃ (h : ℕ) (v : (PS E hA)ˣ), u = (MvPowerSeries.C ϖ : PS E hA) ^ h * (v : PS E hA)
  alg : ∀ a, z (𝔇.alg l a) = (f a : Ql l)
  fu : f u ≠ 0
  w0 : w₀ ∈ UnitaryTraceFormula.ovP L l
  nv : ¬ 𝒦.Van (RingHom.ker z) M
end
structure Frm [Rank] (l : ℕ) [Fact l.Prime] (E : Cf l) (L : Fld) [NumberField L] [IsCMField L] (LA : LocalDataAtPrime l (OE E) E) where
  Lc : LocalDataAtPrime l (OE E) E
  pv : Lc.V → AdelicSymplecticBasics.Pl L
  κ : ∀ v, Lc.K v ≃+* Fv L (pv v)
  Gl : Glob Lc pv κ
  v₀ : Lc.V
  β : Lc.dbl.Emb → Fin Rank.r → ℤ
  I : LocalDataIso LA Lc.dbl
section
variable [Rank]
structure Frm.Ok {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U}
    {𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)} {J : LvJ L Rank.r} {hA : ℕ} [IsLocalRing (PS E hA)] {O' : Subring E} {LB : LocalDataAtP O'}
    {𝔇 : PatchedFunctor (PS E hA) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ U}
    (W : ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇) (i : LB.Emb → Fin LB.m → ℤ) (w₀ : AdelicSymplecticBasics.Pl L) (F : Frm l E L W.LA) : Prop where
  loc : IsLoc F.Lc F.pv F.κ
  v0 : F.pv F.v₀ = w₀
  hpv : ∀ v, W.pa (F.I.pv (v, false)) = F.pv v ∧ W.pa (F.I.pv (v, true)) = cP (F.pv v)
  hκ : ∀ v (x : L), F.κ v (F.I.fk (v, false) ((W.κa _).symm (algebraMap L _ x))) = algebraMap L _ x ∧
      F.κ v (F.I.fk (v, true) ((W.κa _).symm (algebraMap L _ x))) = algebraMap L _ (star x)
  hβ : ∀ e (k : Fin Rank.r), F.β (e, false) k = i (W.D.em.symm (F.I.em (e, false))) (k.cast W.rk.symm).rev ∧
      F.β (e, true) k = -i (W.D.em.symm (F.I.em (e, true))) (k.cast W.rk.symm)
structure Pt [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ} (Λ : AuxiliaryLocalData L l q U)
    (𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)) {LA : LocalDataAtPrime l (OE E) E} (F : Frm l E L LA) (ϖ : OE E) (η : Fin q → OE E) where
  PG : HeckeMonoidDatum (GLq L Rank.r) (F.Lc.dbl.G Rank.r) (IxG F.Lc.V Rank.r)
  PointCochainData : CochainPackage 𝒬 (Ideal.span {ϖ}) (GLq L Rank.r) (AdelicGLBiSet L Rank.r) η (cStd (OE E) q Rank.r)
  ζ : (∀ n, MvPolynomial (IxG F.Lc.V Rank.r) (𝒬.WeylInvariantLevelRing (Ideal.span {ϖ}) n)) →+* Ql l
  h : ℕ
  u₀ : (OE E)ˣ
def Pt.X {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U}
    {𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)} {LA : LocalDataAtPrime l (OE E) E} {F : Frm l E L LA} {ϖ : OE E} {η : Fin q → OE E} (P : Pt Λ 𝒬 F ϖ η) :
    GLmLevelInput l E L Λ 𝒬 :=
  ⟨ϖ, F.Lc, F.pv, F.κ, F.Gl, F.v₀, P.PG, η, P.PointCochainData, F.β, P.ζ, P.h, P.u₀⟩
structure PointDatumProperties {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U}
    {𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)} {J : LvJ L Rank.r} {hA : ℕ} [IsLocalRing (PS E hA)] {O' : Subring E} {LB : LocalDataAtP O'}
    {𝔇 : PatchedFunctor (PS E hA) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ U} [IsDiscreteValuationRing (OE E)] (W : ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇) {F : Frm l E L W.LA}
    {ϖ : OE E} {η : Fin q → OE E} (P : Pt Λ 𝒬 F ϖ η) (f : PS E hA →ₐ[OE E] OE E) (z : 𝔇.Tr l →+* Ql l) (lam i : LB.Emb → Fin LB.m → ℤ) : Prop where
  generalLinearAtP₂ : GeneralLinearAtP l F.Gl.jG J P.PG
  kg : P.PG.K = F.Lc.dbl.SemilocalIwahoriSubgroup Rank.r ∧ P.PG.Δ = F.Lc.dbl.IwahoriDominantMonoid Rank.r
  tg : ∀ a, (P.PG.t a : F.Lc.dbl.G Rank.r) = F.Lc.dbl.tor (exG a)
  eta : ∀ a, ϖ ∣ η a
  con : ∀ o, P.ζ (P.PointCochainData.𝒟.al _ o) = o
  occ : ∃ (C : ℕ) (η₀ : F.Lc.dbl.Emb → Fin Rank.r → ℤ)
    (𝔟 : MonoidActionMatrices (PowerSeries (OE E)) P.PG.Δ (F.Lc.dbl.MonomialExponent Rank.r) (PowerSeries.C ϖ) LocalDataAtPrime.deg C) (M₀ : ProfiniteCoefficientModule (OE E) P.PG.Δ),
    LocalDataAtPrime.Pts F.β η₀ 𝔟 ∧ IsMono 𝔟 PowerSeries.constantCoeff Set.univ M₀ ∧ ∃ j, ¬ ZeroAt (RingHom.ker P.ζ)
      (((P.PointCochainData.𝒟.cy (Y := GLLines L Rank.r) P.PG IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp M₀).cone (P.PointCochainData.𝒟.th (.inl ()) (ϖ ^ P.h * P.u₀))).L U j)
  bc : ∃ ρ, 𝒬.IsCoeffBaseChange (maximalIdeal (PS E hA)) (Ideal.span {ϖ}) (f : PS E hA →+* OE E) ρ ∧
      ∀ r : ∀ n, 𝒬.WeylInvariantLevelRing (maximalIdeal (PS E hA)) n, P.ζ (cR _ fun n => ρ n (r n)) = z (algebraMap _ (𝔇.Tr l) fun n => W.φ n (MvPolynomial.C (r n)))
  ut : ∀ (v : F.Lc.V) (k : Fin (Rank.r + 1)) (δ : LB.IwahoriTorusMonoid),
      (W.D.φ δ : W.LA.G LB.m) = W.LA.tor (fun v' a => if v' = F.I.pv (v, false) ∧ a.val < k.val then 1 else 0) →
      z (𝔇.utT l (LB.cls δ)) = P.ζ (fun _ => MvPolynomial.X (.inr (.inl ((v, false), k)))) *
        ∏ e ∈ Finset.univ.filter (fun e => W.LA.pl (W.D.em e) = F.I.pv (v, false)), (((LB.τ e LB.ϖp : O') : E) : Ql l) ^
          (∑ a ∈ Finset.univ.filter (fun a : Fin LB.m => a.val < k.val), (i e a.rev - lam e a.rev))
  nz : (∀ t, z (𝔇.utT l t) ≠ 0) → ∀ a, P.ζ (fun _ => MvPolynomial.X a) ≠ 0
end
namespace T
def FrEx : Prop := ∀ [Rank] (l : ℕ) [Fact l.Prime] (E : Cf l) (L : Fld) [NumberField L] [IsCMField L] (q : ℕ) (U : Ultrafilter ℕ)
  [IsDiscreteValuationRing (OE E)] (Λ : AuxiliaryLocalData L l q U) (𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)) (ix : ∀ n, 𝒬.I n → AdelicSymplecticBasics.Pl L × ℕ × Bool)
  (J : LvJ L Rank.r) (S : Finset (AdelicSymplecticBasics.Pl L))
  (hA hB : ℕ) [IsLocalRing (PS E hA)] (O' : Subring E) [IsLocalRing O'] (LB : LocalDataAtP O') (𝔇 : PatchedFunctor (PS E hA) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ U)
  (W : ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇) (ϖ : OE E) (s : ℕ) [Algebra (PS E hA) (PS E hB)] [IsScalarTower (OE E) (PS E hA) (PS E hB)]
  [Algebra O' (PS E hB)] (lam i : LB.Emb → Fin LB.m → ℤ) (M : ProfiniteCoefficientModule (PS E hA) LB.IwahoriTorusMonoid) (u : PS E hA) (𝒦 : DeltaFunctor (𝔇.Tr l) (ProfiniteCoefficientModule (PS E hA) LB.IwahoriTorusMonoid))
  (z : 𝔇.Tr l →+* Ql l) (f : PS E hA →ₐ[OE E] OE E) (w₀ : AdelicSymplecticBasics.Pl L) [(RingHom.ker z).IsPrime],
  Hy l E L q U Λ 𝒬 ix J S hA hB O' LB 𝔇 W ϖ s lam i M u 𝒦 z f w₀ → ∃ F : Frm l E L W.LA, F.Ok W i w₀
def PtEx : Prop := ∀ [Rank] (l : ℕ) [Fact l.Prime] (E : Cf l) (L : Fld) [NumberField L] [IsCMField L] (q : ℕ) (U : Ultrafilter ℕ)
  [IsDiscreteValuationRing (OE E)] (Λ : AuxiliaryLocalData L l q U) (𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)) (ix : ∀ n, 𝒬.I n → AdelicSymplecticBasics.Pl L × ℕ × Bool)
  (J : LvJ L Rank.r) (S : Finset (AdelicSymplecticBasics.Pl L))
  (hA hB : ℕ) [IsLocalRing (PS E hA)] (O' : Subring E) [IsLocalRing O'] (LB : LocalDataAtP O') (𝔇 : PatchedFunctor (PS E hA) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ U)
  (W : ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇) (ϖ : OE E) (s : ℕ) [Algebra (PS E hA) (PS E hB)] [IsScalarTower (OE E) (PS E hA) (PS E hB)]
  [Algebra O' (PS E hB)] (lam i : LB.Emb → Fin LB.m → ℤ) (M : ProfiniteCoefficientModule (PS E hA) LB.IwahoriTorusMonoid) (u : PS E hA) (𝒦 : DeltaFunctor (𝔇.Tr l) (ProfiniteCoefficientModule (PS E hA) LB.IwahoriTorusMonoid))
  (z : 𝔇.Tr l →+* Ql l) (f : PS E hA →ₐ[OE E] OE E) (w₀ : AdelicSymplecticBasics.Pl L) [(RingHom.ker z).IsPrime],
  Hy l E L q U Λ 𝒬 ix J S hA hB O' LB 𝔇 W ϖ s lam i M u 𝒦 z f w₀ → ∀ F : Frm l E L W.LA, F.Ok W i w₀ → ∃ P : Pt Λ 𝒬 F ϖ (fun a => f (W.η a)), PointDatumProperties W P f z lam i
end T
end FramePointStatements
end Classicality
