import Gln.Reciprocity.RegularWeight.Families.CoefficientRings.PowerSeriesPresentation
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.UnitRoots
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.RefinedBlockLimits
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.GeneralLinearStatements
section

open ChangeOfWeight Filter NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation
open AdelicSymplecticBasics (Fv)
open UnitaryLift (cP)
open ArithmeticGroupCohomology (GLa GLq)
open IwahoriModel (Rank)
open NormFunctor (LvJ IsHyperspecialOutsideLevel)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
structure GlobalFieldFrame (l : ℕ) [Fact l.Prime] (L : Fld) [NumberField L] (m : ℕ) : Type where
  ι : Ql l ≃+* ℂ
  E₀ : Fld
  cx : G
  c : ℕ
  χ : G → (Ol l)ˣ
  χU : (ℕ → G) → (Ql l)ˣ
  R' : AutomorphyLiftingStatement.Rep m (Ol l)
  g₀ : G
section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U}
  {𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)} {J : LvJ L Rank.r} {hA : ℕ} [IsLocalRing (PS E hA)] {O' : Subring E} {LB : LocalDataAtP O'}
  {𝔇 : PatchedFunctor (PS E hA) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ U}
def ConcretePatchedFunctor.heckeRingValue (W : ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇) (z : 𝔇.Tr l →+* Ql l) (r : ∀ n, 𝒬.WeylInvariantLevelRing (maximalIdeal (PS E hA)) n) : Ql l :=
  z (algebraMap _ (𝔇.Tr l) fun n => W.φ n (MvPolynomial.C (r n)))
structure IsGaloisPoint (W : ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇) (z : 𝔇.Tr l →+* Ql l) (Φ : GlobalFieldFrame l L Rank.r)
    (ρ : (ℕ → G) → GL (Fin Rank.r) (Ql l)) (S : Finset (AdelicSymplecticBasics.Pl L)) (ix : ∀ n, 𝒬.I n → AdelicSymplecticBasics.Pl L × ℕ × Bool) (Θ : ThD l L Rank.r)
    (N₀ : ℕ) : Prop where
  base : UnitarySimilitudeShimura.Base L Φ.E₀ ∧ UnitaryTraceFormula.IsLargeCMField L (2 * Rank.r) ∧ MiddleDegreeVanishing.HasImagQuadraticSplitAtTwo L ∧ AutomorphicRepresentationsGL.IsCx Φ.cx
  spl : (∀ w ∈ S, UnitarySimilitudeShimura.SplitE Φ.E₀ w) ∧ ∀ n i, UnitarySimilitudeShimura.SplitE Φ.E₀ (Λ.w n i)
  chi : AutomorphyLiftingStatement.IsHom (Gal ⊥) Φ.χ ∧ ContinuousOn (fun g => (((Φ.χ g : (Ol l)ˣ) : Ol l) : Ql l)) (Gal ⊥) ∧
    ∀ (w : AdelicSymplecticBasics.Pl L) φ, w ∉ UnitaryTraceFormula.ovP L l → FrAt w φ → ((Φ.χ φ⁻¹ : (Ol l)ˣ) : Ol l) = Ideal.absNorm w.asIdeal
  chU : ∀ γ, IsGaloisSequence L γ → Tendsto (fun n => (((Φ.χ (γ n) : (Ol l)ˣ) : Ol l) : Ql l)) (U : Filter ℕ) (nhds (Φ.χU γ : Ql l))
  big : ∀ e : ℕ, 0 < e → e ≤ (4 * Rank.r) ^ 2 + 2 → ∃ g ∈ Gal L, ‖(l : Ql l)‖ ^ (Φ.c + 1) < ‖(((Φ.χ g ^ (2 * e) : (Ol l)ˣ) : Ol l) : Ql l) - 1‖
  seq : IsInternalSequenceRep L U (fun n => {w | w ∈ S ∨ ∃ i, w = Λ.w n i}) ρ
  irr : Submodule.span (Ql l) ((fun γ => (ρ γ).val) '' {γ | IsGaloisSequence L γ}) = ⊤
  all : ∀ n, ∀ w ∈ WeightedShifting.ComparisonPlaces₃ l Φ.c Φ.E₀ (WeightedShifting.addTaylorWilesPlaces S (Λ.w n)), ∀ k, 0 < k → k ≤ Rank.r → ∃ i, ix n i = (w, k, true)
  hk : ∀ (w : ℕ → AdelicSymplecticBasics.Pl L) (φ : ℕ → G) (k : ℕ) (i : ∀ n, 𝒬.I n),
    (∀ n, w n ∈ WeightedShifting.ComparisonPlaces₃ l Φ.c Φ.E₀ (WeightedShifting.addTaylorWilesPlaces S (Λ.w n)) ∧ FrAt (w n) (φ n) ∧ ix n (i n) = (w n, k, true)) → 0 < k →
    (Φ.χU (fun n => (φ n)⁻¹) : Ql l) ^ (k * (k - 1) / 2) * W.heckeRingValue z (fun n => 𝒬.tW _ n (MvPolynomial.X (i n))) =
      (eig (ρ fun n => (φ n)⁻¹).val).esymm k
  res : AutomorphyLiftingStatement.IsRep (Gal L) Φ.R' ∧ (∀ (w : AdelicSymplecticBasics.Pl L) P, w ∉ S → TameTaylorWilesSystems.Ov w P → AutomorphyLiftingStatement.Unram L P Φ.R') ∧
    ∀ γ, IsGaloisSequence L γ → ∀ᶠ n in (U : Filter ℕ), ∀ a b, ‖(ρ γ).val a b - (AutomorphyLiftingStatement.gen Φ.R' (γ n)).val a b‖ < 1
  det : ∀ i (φ : ℕ → G) (x : ∀ n, 𝒬.WeylInvariantLevelRing _ n), (∀ n, FrAt (Λ.w n i) (φ n) ∧ 𝒬.IsElementarySymmetricInvariant _ n i Rank.r (x n)) →
    ‖W.heckeRingValue z x - (ρ fun n => (φ n)⁻¹).val.det‖ < 1
  eta : ∀ i, ‖z (𝔇.alg l (W.η i))‖ < ‖((Rank.r * l : ℕ) : Ql l)‖
  thetaFrobeniusValues : ∀ i, ∃ z₁ z₂, z₁ * z₂ ≠ 1 ∧ ∀ n φ, FrAt (Λ.w n i) φ → Θ.θ φ = z₁ ∧ Θ.θ (Φ.cx * φ * Φ.cx⁻¹) = z₂
  gen : (∀ σ : G, σ * Φ.g₀ * σ⁻¹ ∈ Gal L) ∧ ‖(l : Ql l)‖ ^ (Φ.c + 1) < ‖(((Φ.χ Φ.g₀ ^ 2 : (Ol l)ˣ) : Ol l) : Ql l) - 1‖ ∧
    (∀ i, 1 ≤ i → i ≤ 2 * Rank.r → Φ.χ Φ.g₀ ^ i ≠ 1) ∧
    ∀ σ : G, ∀ x ∈ eig (ρ fun _ => σ * Φ.g₀ * σ⁻¹).val, ∀ y ∈ eig (ρ fun _ => σ * Φ.g₀ * σ⁻¹).val,
      x ≠ (((Φ.χ Φ.g₀ : (Ol l)ˣ) : Ol l) : Ql l) * y
  fld : ∀ g ∈ Gal L, (∀ x ∈ eig (AutomorphyLiftingStatement.gen Φ.R' g).val, ‖x ^ N₀ - 1‖ < 1) ∧ ‖(((Φ.χ g ^ N₀ : (Ol l)ˣ) : Ol l) : Ql l) - 1‖ < 1
  uu : ∀ t : LB.IwahoriDoubleCoset₃, z (𝔇.utT l t) ≠ 0
structure PlaceAboveData (W : ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇) (v : W.LA.V) (V₀ : UnitarySimilitudeShimura.Over L (W.pa v)) (j : Qb →+* Ql l) (f : ℕ) (em : PadicHodge.Γ l → LB.Emb)
    (T : Finset (PadicHodge.Γ l)) (tU : ℕ → LB.IwahoriDoubleCoset₃) : Prop where
  ind : PadicHodge.Ind j V₀.P
  qw : UnitarySimilitudeShimura.qw (W.pa v) = l ^ f
  pl : ∀ δ, W.LA.pl (W.D.em (em δ)) = v
  val : ∀ δ (x : L), ((W.LA.τ (W.D.em (em δ)) ((W.κa _).symm (algebraMap L _ x)) : E) : Ql l) = δ (j x)
  bij : Set.BijOn em T {e | W.LA.pl (W.D.em e) = v}
  same : ∀ δ δ', SameFixedFieldEmbedding (PadicHodge.localGaloisComap j L V₀.P) δ δ' → em δ = em δ'
  cls : ∀ k ≤ LB.m, ∃ δ : LB.IwahoriTorusMonoid, (W.D.φ δ : W.LA.G LB.m) = W.LA.tor (fun v' a => if v' = v ∧ a.val < k then 1 else 0) ∧ tU k = LB.cls δ
end
namespace T
def LimitPointConclusion : Prop := ∀ (l q : ℕ) [Fact l.Prime], ∃ n₀ : ℕ → ℕ, ∀ [Rank] (E : Cf l) (L : Fld) [NumberField L] [IsCMField L] (U : Ultrafilter ℕ)
  [IsDiscreteValuationRing (OE E)] (Λ : AuxiliaryLocalData L l q U) (𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)) ix (J : LvJ L Rank.r) (S : Finset (AdelicSymplecticBasics.Pl L))
  (hA hB : ℕ) [IsLocalRing (PS E hA)] (O' : Subring E) [IsLocalRing O'] (LB : LocalDataAtP O') (𝔇 : PatchedFunctor (PS E hA) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ U)
  (W : ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇) (ϖ : OE E) (s : ℕ) (B : Type) [CommRing B] [Algebra (PS E hA) B] [Algebra O' B] (eB : B ≃+* PS E hB)
  (lam i : LB.Emb → Fin LB.m → ℤ) (M : ProfiniteCoefficientModule (PS E hA) LB.IwahoriTorusMonoid) (u : PS E hA) (𝒦 : DeltaFunctor (𝔇.Tr l) (ProfiniteCoefficientModule (PS E hA) LB.IwahoriTorusMonoid))
  (z : 𝔇.Tr l →+* Ql l) (f : PS E hA →ₐ[OE E] OE E) [(RingHom.ker z).IsPrime] (Φ : GlobalFieldFrame l L Rank.r) (ρ : (ℕ → G) → GL (Fin Rank.r) (Ql l))
  (Θ : ThD l L Rank.r) (N₀ : ℕ) (Mf : Fld),
  Slow Λ n₀ → FiniteDimensional ℚ_[l] E → CoefficientRingConditions l (OE E) E ϖ → (∀ (σ : L →+* Ql l) x, σ x ∈ E) → 2 ≤ Rank.r → IsHyperspecialOutsideLevel l J S → GeneralLinearGlobalData 𝒬 J ix →
  (∀ w ∈ S, cP w ≠ w ∧ cP w ∈ S) → (∀ n i, Λ.w n i ∉ S ∧ ∀ j, cP (Λ.w n i) ≠ Λ.w n j) → (∀ n i, (ix n i).1 ∉ S ∧ cP (ix n i).1 ≠ (ix n i).1) →
  (U : Filter ℕ) ≤ cofinite → UnitaryLift.Unr L → (∀ v, 0 < W.LA.d v) → (∀ v, 2 * (Rank.r ^ 2 + 4) * W.LA.d v ≤ ∑ v', W.LA.d v') →
  (∀ w ∈ UnitaryTraceFormula.ovP L l, J w = AutomorphicRepresentationsGL.Iw w Rank.r) → (∀ i (w : AdelicSymplecticBasics.Pl L), ∀ᶠ n in (U : Filter ℕ), Λ.w n i ≠ w) →
  (∀ n i (r : ℕ), r.Prime → (r : 𝓞 L) ∈ Θ.q₂.asIdeal → (r : 𝓞 L) ∉ (Λ.w n i).asIdeal) →
  PhiModuleTheory.D.Hyp LB s → (∀ e, W.D.oe ϖ ∣ LB.τ e LB.ϖp) → (∀ a, W.η a ∈ maximalIdeal _) →
  Function.Surjective (algebraMap (PS E hA) B) → (∀ x, eB (algebraMap O' B (W.D.oe x)) = MvPowerSeries.C x ∧
    eB (algebraMap (PS E hA) B (MvPowerSeries.C x)) = MvPowerSeries.C x) →
  (∀ e, Antitone (lam e) ∧ PhiModuleTheory.O.DomLe (i e) (lam e)) → PhiModuleTheory.O.IsBad LB s (PS E hA) (MvPowerSeries.C ϖ) (maximalIdeal _) B lam i M →
  (∀ j, Nonempty (𝒦.K j M ≃ₗ[𝔇.Tr l] LocalizedModule (Submonoid.powers ((l : ℕ) : ∀ n, 𝔇.H n)) (Pk.FiniteSlopeCohomologyLimit 𝔇 LB.t0c u M j))) →
  (∃ (h : ℕ) (v : (PS E hA)ˣ), u = (MvPowerSeries.C ϖ : PS E hA) ^ h * (v : PS E hA)) → (∀ a, z (𝔇.alg l a) = (f a : Ql l)) → f u ≠ 0 →
  ¬ 𝒦.Van (RingHom.ker z) M → ResidualHeckeRootsOfUnity l L J N₀ → Θ.Ok S N₀ Mf Φ.E₀ Φ.cx → IsGaloisPoint W z Φ ρ S ix Θ N₀ →
  ∀ (v : W.LA.V) (V₀ : UnitarySimilitudeShimura.Over L (W.pa v)) (j : Qb →+* Ql l) (fv : ℕ) (em : PadicHodge.Γ l → LB.Emb) (T : Finset (PadicHodge.Γ l)) (tU : ℕ → LB.IwahoriDoubleCoset₃),
    PlaceAboveData W v V₀ j fv em T tU →
    (∃ (E₁ : Cf l) (_ : FiniteDimensional ℚ_[l] E₁) (ρ₁ ρ₂ : PadicHodge.Γ l → GL (Fin Rank.r) (PadicHodge.OE E₁)) (β β' : GL (Fin Rank.r) (PadicHodge.Qp l)),
      PeriodModule.Rp (PadicHodge.localGaloisComap j L V₀.P) (fun h => (ρ₁ h).val) ∧ PeriodModule.Rp (PadicHodge.localGaloisComap j L V₀.P) (fun h => (ρ₂ h).val) ∧
      (∀ δ, ∃ wt wt' : Fin Rank.r → ℤ, PhiModuleTheory.T.DBs (PadicHodge.toL ρ₁) δ wt ∧ PhiModuleTheory.T.DBs (PadicHodge.toL ρ₂) δ wt') ∧
      (∀ h ∈ PadicHodge.localGaloisComap j L V₀.P, (ρ fun _ => PadicHodge.res j h).val * β.val = β.val * (ρ₁ h).val.map (PadicHodge.OE E₁).val) ∧
      ∀ h ∈ PadicHodge.localGaloisComap j L V₀.P, ((ρ fun _ => Φ.cx * PadicHodge.res j h * Φ.cx⁻¹)⁻¹).val.transpose * β'.val = β'.val * (ρ₂ h).val.map (PadicHodge.OE E₁).val) →
    (∀ g ∈ PadicHodge.localGaloisComap j L V₀.P, ((((Φ.χ (PadicHodge.res j g) : (Ol l)ˣ) : Ol l) : Ql l) : PadicHodge.Qp l) = (((PadicHodge.epsL g)⁻¹ : (PadicHodge.Qp l)ˣ) : PadicHodge.Qp l)) →
    LimAt2 (PadicHodge.localGaloisComap j L V₀.P) fv T (fun δ => (((LB.τ (em δ) LB.ϖp : O') : E) : Ql l)) (fun g => (ρ fun _ => PadicHodge.res j g).val)
      (fun g => ((ρ fun _ => Φ.cx * PadicHodge.res j g * Φ.cx⁻¹)⁻¹).val.transpose)
      (fun δ k => i (em δ) (k.cast W.rk.symm).rev + k.val)
      (fun k => ((l : Ql l) ^ fv) ^ (k * (k - 1) / 2) * z (𝔇.utT l (tU k)) *
        ∏ δ ∈ T, (((LB.τ (em δ) LB.ϖp : O') : E) : Ql l) ^ PeriodModule.partialWeightSum (fun a : Fin LB.m => lam (em δ) a.rev) k)
end T
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation
open AdelicSymplecticBasics (Fv)
open UnitaryLift (cP)
open ArithmeticGroupCohomology (GLa GLq)
open IwahoriModel (Rank)
open NormFunctor (LvJ IsHyperspecialOutsideLevel)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U}
  {𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)} {J : LvJ L Rank.r} {hA : ℕ} [IsLocalRing (PS E hA)] {O' : Subring E} {LB : LocalDataAtP O'}
  {𝔇 : PatchedFunctor (PS E hA) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ U}
structure WeightRelationData (W : ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇) (z : 𝔇.Tr l →+* Ql l) (f : PS E hA →ₐ[OE E] OE E) (ϖ : OE E) (lam i : LB.Emb → Fin LB.m → ℤ)
    (w₀ : AdelicSymplecticBasics.Pl L) (X : GLmLevelInput l E L Λ 𝒬) (I : LocalDataIso W.LA X.Lc.dbl) : Prop where
  pi : X.ϖ = ϖ
  pv0 : X.pv X.v₀ = w₀
  eta : ∀ a, X.η a = f (W.η a)
  auxCondition : ∀ v, W.pa (I.pv (v, false)) = X.pv v ∧ W.pa (I.pv (v, true)) = cP (X.pv v)
  kap : ∀ v (x : L), X.κ v (I.fk (v, false) ((W.κa _).symm (algebraMap L _ x))) = algebraMap L _ x ∧
      X.κ v (I.fk (v, true) ((W.κa _).symm (algebraMap L _ x))) = algebraMap L _ (star x)
  beta : ∀ e (k : Fin Rank.r), X.β (e, false) k = i (W.D.em.symm (I.em (e, false))) (k.cast W.rk.symm).rev ∧
      X.β (e, true) k = -i (W.D.em.symm (I.em (e, true))) (k.cast W.rk.symm)
  bc : ∃ ρ, 𝒬.IsCoeffBaseChange (maximalIdeal (PS E hA)) (Ideal.span {X.ϖ}) (f : PS E hA →+* OE E) ρ ∧
      ∀ r : ∀ n, 𝒬.WeylInvariantLevelRing (maximalIdeal (PS E hA)) n, X.ζ (cR _ fun n => ρ n (r n)) = z (algebraMap _ (𝔇.Tr l) fun n => W.φ n (MvPolynomial.C (r n)))
  ut : ∀ (v : X.Lc.V) (k : Fin (Rank.r + 1)) (δ : LB.IwahoriTorusMonoid),
      (W.D.φ δ : W.LA.G LB.m) = W.LA.tor (fun v' a => if v' = I.pv (v, false) ∧ a.val < k.val then 1 else 0) →
      z (𝔇.utT l (LB.cls δ)) = X.ζ (fun _ => MvPolynomial.X (.inr (.inl ((v, false), k)))) *
        ∏ e ∈ Finset.univ.filter (fun e => W.LA.pl (W.D.em e) = I.pv (v, false)), (((LB.τ e LB.ϖp : O') : E) : Ql l) ^
          (∑ a ∈ Finset.univ.filter (fun a : Fin LB.m => a.val < k.val), (i e a.rev - lam e a.rev))
  uu : (∀ t, z (𝔇.utT l t) ≠ 0) → ∀ a, X.ζ (fun _ => MvPolynomial.X a) ≠ 0
namespace T
omit [Rank] in
def GaloisInputOfFamily : Prop := ∀ [Rank] (l : ℕ) [Fact l.Prime] (E : Cf l) (L : Fld) [NumberField L] [IsCMField L] (q : ℕ) (U : Ultrafilter ℕ)
  (Λ : AuxiliaryLocalData L l q U) (𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)) ix (J : LvJ L Rank.r) (S : Finset (AdelicSymplecticBasics.Pl L)) (hA : ℕ) [IsLocalRing (PS E hA)]
  (O' : Subring E) (LB : LocalDataAtP O') (𝔇 : PatchedFunctor (PS E hA) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ U) (W : ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇) (z : 𝔇.Tr l →+* Ql l)
  (f : PS E hA →ₐ[OE E] OE E) (ϖ : OE E) (lam i : LB.Emb → Fin LB.m → ℤ) (w₀ : AdelicSymplecticBasics.Pl L) (X : GLmLevelInput l E L Λ 𝒬) (I : LocalDataIso W.LA X.Lc.dbl)
  (Φ : GlobalFieldFrame l L Rank.r) (ρ : (ℕ → G) → GL (Fin Rank.r) (Ql l)) (Θ : ThD l L Rank.r) (N₀ : ℕ) (V₀ : UnitarySimilitudeShimura.Over L (X.pv X.v₀)) (j : Qb →+* Ql l),
  WeightRelationData W z f ϖ lam i w₀ X I → (∀ a, z (𝔇.alg l a) = (f a : Ql l)) → IsGaloisPoint W z Φ ρ S ix Θ N₀ → PadicHodge.Ind j V₀.P →
  ∃ 𝒢 : GaloisInput X, 𝒢.Ok S ix Θ N₀ ∧ 𝒢.ρ = ρ ∧ 𝒢.χ = Φ.χ ∧ 𝒢.cx = Φ.cx ∧ 𝒢.E₀ = Φ.E₀ ∧ 𝒢.V₀ = V₀ ∧ 𝒢.j = j
omit [Rank] in
def OutLoc : Prop := ∀ [Rank] (l : ℕ) [Fact l.Prime] (E : Cf l) (L : Fld) [NumberField L] [IsCMField L] (q : ℕ) (U : Ultrafilter ℕ)
  (Λ : AuxiliaryLocalData L l q U) (𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)) (J : LvJ L Rank.r) (hA : ℕ) [IsLocalRing (PS E hA)]
  (O' : Subring E) (LB : LocalDataAtP O') (𝔇 : PatchedFunctor (PS E hA) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ U) (W : ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇) (z : 𝔇.Tr l →+* Ql l)
  (f : PS E hA →ₐ[OE E] OE E) (ϖ : OE E) (lam i : LB.Emb → Fin LB.m → ℤ) (X : GLmLevelInput l E L Λ 𝒬) (I : LocalDataIso W.LA X.Lc.dbl) (𝒢 : GaloisInput X)
  (v : W.LA.V) (fv : ℕ) (em : PadicHodge.Γ l → LB.Emb) (T : Finset (PadicHodge.Γ l)) (tU : ℕ → LB.IwahoriDoubleCoset₃) (h : X.pv X.v₀ = W.pa v),
  WeightRelationData W z f ϖ lam i (W.pa v) X I → PlaceAboveData W v (h ▸ 𝒢.V₀) 𝒢.j fv em T tU →
  (∃ (E₁ : Cf l) (_ : FiniteDimensional ℚ_[l] E₁) (ρ₁ ρ₂ : PadicHodge.Γ l → GL (Fin Rank.r) (PadicHodge.OE E₁)) (β β' : GL (Fin Rank.r) (PadicHodge.Qp l)),
      PeriodModule.Rp (PadicHodge.localGaloisComap 𝒢.j L 𝒢.V₀.P) (fun h => (ρ₁ h).val) ∧ PeriodModule.Rp (PadicHodge.localGaloisComap 𝒢.j L 𝒢.V₀.P) (fun h => (ρ₂ h).val) ∧
      (∀ δ, ∃ wt wt' : Fin Rank.r → ℤ, PhiModuleTheory.T.DBs (PadicHodge.toL ρ₁) δ wt ∧ PhiModuleTheory.T.DBs (PadicHodge.toL ρ₂) δ wt') ∧
      (∀ h ∈ PadicHodge.localGaloisComap 𝒢.j L 𝒢.V₀.P, (𝒢.ρ fun _ => PadicHodge.res 𝒢.j h).val * β.val = β.val * (ρ₁ h).val.map (PadicHodge.OE E₁).val) ∧
      ∀ h ∈ PadicHodge.localGaloisComap 𝒢.j L 𝒢.V₀.P, ((𝒢.ρ fun _ => 𝒢.cx * PadicHodge.res 𝒢.j h * 𝒢.cx⁻¹)⁻¹).val.transpose * β'.val = β'.val * (ρ₂ h).val.map (PadicHodge.OE E₁).val) →
  (∀ g ∈ PadicHodge.localGaloisComap 𝒢.j L 𝒢.V₀.P, ((((𝒢.χ (PadicHodge.res 𝒢.j g) : (Ol l)ˣ) : Ol l) : Ql l) : PadicHodge.Qp l) = (((PadicHodge.epsL g)⁻¹ : (PadicHodge.Qp l)ˣ) : PadicHodge.Qp l)) →
  𝒢.Out → LimAt2 (PadicHodge.localGaloisComap 𝒢.j L 𝒢.V₀.P) fv T (fun δ => (((LB.τ (em δ) LB.ϖp : O') : E) : Ql l)) (fun g => (𝒢.ρ fun _ => PadicHodge.res 𝒢.j g).val)
      (fun g => ((𝒢.ρ fun _ => 𝒢.cx * PadicHodge.res 𝒢.j g * 𝒢.cx⁻¹)⁻¹).val.transpose)
      (fun δ k => i (em δ) (k.cast W.rk.symm).rev + k.val)
      (fun k => ((l : Ql l) ^ fv) ^ (k * (k - 1) / 2) * z (𝔇.utT l (tU k)) *
        ∏ δ ∈ T, (((LB.τ (em δ) LB.ϖp : O') : E) : Ql l) ^ PeriodModule.partialWeightSum (fun a : Fin LB.m => lam (em δ) a.rev) k)
omit [Rank] in
def A2EndOf : Prop := CEx → PackageExists → PackageOfSlowGrowth → LinkB → SiegelStratumConclusion → GaloisInputOfFamily → OutLoc → LimitPointConclusion
end T
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace DimensionEqualityStatement
def LocalIsoPreservesDegree : Prop := ∀ (p : ℕ) [Fact p.Prime] (O E : Type) [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E] (L L' : LocalDataAtPrime p O E)
  (I : LocalDataIso L L') (v : L'.V), L'.d v = L.d (I.pv v)
end DimensionEqualityStatement
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace NormDivisibility
theorem dvd_of_norm {l : ℕ} [Fact l.Prime] {E : Cf l} [IsDiscreteValuationRing (OE E)] {ϖ : OE E}
    (hok : Classicality.CoefficientRingConditions l (OE E) E ϖ) (o : OE E) (ho : ‖(o : Ql l)‖ < 1) : ϖ ∣ o := by
  have hnu : ¬ IsUnit o := by
    rintro ⟨u, rfl⟩
    have h1 : ((u : OE E) : Ql l) * ((u⁻¹ : (OE E)ˣ) : OE E) = 1 := by
      rw [← Subring.coe_mul, Units.mul_inv, Subring.coe_one]
    have h2 : ‖(((u⁻¹ : (OE E)ˣ) : OE E) : Ql l)‖ ≤ 1 := AutomorphyLiftingStatement.mem_padicClosureIntegers_iff_norm_le_one₂.1 (((u⁻¹ : (OE E)ˣ) : OE E).2.2)
    have h3 := congrArg norm h1
    rw [norm_mul, norm_one] at h3
    have h4 := mul_le_mul_of_nonneg_left h2 (norm_nonneg ((u : OE E) : Ql l))
    linarith
  have hm : o ∈ maximalIdeal (OE E) := hnu
  rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hok.irr, Ideal.mem_span_singleton] at hm
  exact hm
theorem mem_of_norm {l : ℕ} [Fact l.Prime] {E : Cf l} [IsDiscreteValuationRing (OE E)] {ϖ : OE E}
    (hok : Classicality.CoefficientRingConditions l (OE E) E ϖ) {A : Type} [CommRing A] [Algebra (OE E) A] (I : Ideal A) (hϖ : algebraMap _ A ϖ ∈ I)
    (o : OE E) (ho : ‖(o : Ql l)‖ < 1) : algebraMap _ A o ∈ I := by
  obtain ⟨c, rfl⟩ := dvd_of_norm hok o ho
  rw [map_mul]; exact I.mul_mem_right _ hϖ
theorem cast_over {L : Fld} [NumberField L] {w w' : AdelicSymplecticBasics.Pl L} (h : w = w') (A : UnitarySimilitudeShimura.Over L w) (B : UnitarySimilitudeShimura.Over L w')
    (hP : A.P = B.P) : h ▸ A = B := by
  subst h; cases A; cases B; cases hP; rfl
theorem tor_zero {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E] (L : LocalDataAtPrime p O E)
    {N : ℕ} (w : L.V) (n : ℕ) (hn : n = 0) :
    L.tor (fun v' (a : Fin N) => if v' = w ∧ a.val < n then (1 : ℤ) else 0) = 1 := by
  subst hn
  funext v
  apply Units.ext
  simp [LocalDataAtPrime.tor]
end NormDivisibility
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation
open AdelicSymplecticBasics (Fv)
open UnitaryLift (cP)
open ArithmeticGroupCohomology (GLa GLq)
open IwahoriModel (Rank)
open NormFunctor (LvJ IsHyperspecialOutsideLevel)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace BaseChangeEigensystem
section
variable {F : Type} [Field F] [NumberField F] {l q m : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {ℋ : Type} [Group ℋ]
  {𝒬 : GlobalLevelData Λ m ℋ} {A A' : Type} [CommRing A] [CommRing A'] {J : Ideal A} {J' : Ideal A'} {f : A →+* A'}
  {ρ : ∀ n, 𝒬.WeylInvariantLevelRing J n →+* 𝒬.WeylInvariantLevelRing J' n}
theorem val_inj (𝒬 : GlobalLevelData Λ m ℋ) (J' : Ideal A') (n : ℕ) : Function.Injective (InvariantRing.val (𝒬.R J' n) (NormFunctor.WQ q m)) :=
  fun _ _ h => Subtype.ext h
theorem esymm_eq_zero_of_card_lt₃ {R : Type} [CommRing R] (t : Fin m → R) (k : ℕ) (h : m < k) : NormFunctor.elementarySymmetricValue t k = 0 := by
  unfold NormFunctor.elementarySymmetricValue
  rw [Finset.powersetCard_eq_empty.2 (by simpa using h), Finset.sum_empty]
theorem isE_ex (𝒬 : GlobalLevelData Λ m ℋ) (J : Ideal A) (n : ℕ) (i : Fin q) (k : ℕ) : ∃ y, 𝒬.IsElementarySymmetricInvariant J n i k y := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨1, by unfold GlobalLevelData.IsElementarySymmetricInvariant; rw [map_one]; simp [NormFunctor.elementarySymmetricValue]⟩
  by_cases hm : m < k
  · exact ⟨0, by unfold GlobalLevelData.IsElementarySymmetricInvariant; rw [map_zero, esymm_eq_zero_of_card_lt₃ _ _ hm]⟩
  refine ⟨⟨NormFunctor.elementarySymmetricValue (fun a => (𝒬.t J n (i, a) : 𝒬.R J n)) k, fun w => ?_⟩, rfl⟩
  have h := NormFunctor.DiamondLaurentRing.alpha_fix (T := 𝒬.T J n) (M := l ^ n) q m w (MvPolynomial.X (i, ⟨k - 1, by omega⟩))
  rw [NormFunctor.DiamondLaurentRing.alpha_X] at h
  have e : (k - 1) + 1 = k := by omega
  simp only [e] at h
  exact h
theorem map_X_image_of_isCoeffBaseChange (h : 𝒬.IsCoeffBaseChange J J' f ρ) (n : ℕ) (i : 𝒬.I n) :
    ρ n (𝒬.tW J n (MvPolynomial.X i)) = 𝒬.tW J' n (MvPolynomial.X i) := by
  obtain ⟨ρ', h1, -, h3, -⟩ := h n
  apply val_inj 𝒬 J' n
  rw [h1]
  exact h3 i
theorem map_eq_of_isCoeffBaseChange (h : 𝒬.IsCoeffBaseChange J J' f ρ) (n : ℕ) (i : Fin q) (k : ℕ) (x : 𝒬.WeylInvariantLevelRing J n) (y : 𝒬.WeylInvariantLevelRing J' n)
    (hx : 𝒬.IsElementarySymmetricInvariant J n i k x) (hy : 𝒬.IsElementarySymmetricInvariant J' n i k y) : ρ n x = y := by
  obtain ⟨ρ', h1, -, -, h4⟩ := h n
  apply val_inj 𝒬 J' n
  rw [h1]
  unfold GlobalLevelData.IsElementarySymmetricInvariant at hx hy
  rw [hx, hy]
  unfold NormFunctor.elementarySymmetricValue
  simp only [map_sum, map_prod]
  refine Finset.sum_congr rfl fun s _ => Finset.prod_congr rfl fun a _ => (h4 (i, a)).2
end
end BaseChangeEigensystem
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation
open AdelicSymplecticBasics (Fv)
open UnitaryLift (cP)
open ArithmeticGroupCohomology (GLa GLq)
open IwahoriModel (Rank)
open NormFunctor (LvJ IsHyperspecialOutsideLevel)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace ConjugationLimitDoubleCoset
def PlaceDictionary₂ : Prop := ∀ [Rank] (l : ℕ) [Fact l.Prime] (E : Cf l) (L : Fld) [NumberField L] [IsCMField L] (q : ℕ) (U : Ultrafilter ℕ)
  (Λ : AuxiliaryLocalData L l q U) (𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)) (J : LvJ L Rank.r) (hA : ℕ) [IsLocalRing (PS E hA)]
  (O' : Subring E) (LB : LocalDataAtP O') (𝔇 : PatchedFunctor (PS E hA) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ U) (W : ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇) (z : 𝔇.Tr l →+* Ql l)
  (f : PS E hA →ₐ[OE E] OE E) (ϖ : OE E) (lam i : LB.Emb → Fin LB.m → ℤ) (X : GLmLevelInput l E L Λ 𝒬) (I : LocalDataIso W.LA X.Lc.dbl) (𝒢 : GaloisInput X)
  (v : W.LA.V) (fv : ℕ) (em : PadicHodge.Γ l → LB.Emb) (T : Finset (PadicHodge.Γ l)) (tU : ℕ → LB.IwahoriDoubleCoset₃) (h : X.pv X.v₀ = W.pa v),
  WeightRelationData W z f ϖ lam i (W.pa v) X I → PlaceAboveData W v (h ▸ 𝒢.V₀) 𝒢.j fv em T tU →
  ∃ em' : PadicHodge.Γ l → X.Lc.Emb, UnitarySimilitudeShimura.qw (X.pv X.v₀) = l ^ fv ∧ PlaceEmbeddingRepresentatives X.κ X.v₀ 𝒢.j em' T ∧
    (∀ δ k, X.β (em' δ, false) k = i (em δ) (k.cast W.rk.symm).rev) ∧
    (∀ δ δ', SameFixedFieldEmbedding (PadicHodge.localGaloisComap 𝒢.j L 𝒢.V₀.P) δ δ' → em δ = em δ' ∧ em' δ = em' δ') ∧
    (∀ δ, piE X.Lc (em' δ) = (((LB.τ (em δ) LB.ϖp : O') : E) : Ql l)) ∧
    ∀ k, 1 ≤ k → k ≤ Rank.r → X.al fv k = ((l : Ql l) ^ fv) ^ (k * (k - 1) / 2) * z (𝔇.utT l (tU k)) *
        ∏ δ ∈ T, (((LB.τ (em δ) LB.ϖp : O') : E) : Ql l) ^ PeriodModule.partialWeightSum (fun a : Fin LB.m => lam (em δ) a.rev) k
def DBsInvariantUnderSameK : Prop := ∀ (p : ℕ) [Fact p.Prime] (E : Cf p) (H : Subgroup (PadicHodge.Γ p)) (m : ℕ) (V : PadicHodge.Γ p → GL (Fin m) (PadicHodge.OE E))
  (δ δ' : PadicHodge.Γ p) (w : Fin m → ℤ), PeriodModule.Rp H (fun h => (V h).val) → SameFixedFieldEmbedding H δ δ' → PhiModuleTheory.T.DBs (PadicHodge.toL V) δ w → PhiModuleTheory.T.DBs (PadicHodge.toL V) δ' w
def LimitPointsConjugation : Prop := ∀ (p : ℕ) [Fact p.Prime] (H : Subgroup (PadicHodge.Γ p)) (f : ℕ) (T : Finset (PadicHodge.Γ p)) (π : PadicHodge.Γ p → PadicHodge.Qp p)
  (m M N : ℕ) (ρ : PadicHodge.Γ p → Matrix (Fin N) (Fin N) (PadicHodge.Qp p)) (E' : Cf p) (ρ' : PadicHodge.Γ p → Matrix (Fin N) (Fin N) (PadicHodge.OE E'))
  (P : GL (Fin N) (PadicHodge.Qp p)) (w s : PadicHodge.Γ p → Fin N → ℤ) (A : ℕ → PadicHodge.Qp p),
  (∀ h ∈ H, ρ h * P.val = P.val * (ρ' h).map (PadicHodge.OE E').val) → LimPts H f T π m M ρ w s A →
  LimPts H f T π m M (fun h => (ρ' h).map (PadicHodge.OE E').val) w s A
end ConjugationLimitDoubleCoset
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
theorem gInOf_holds : Classicality.T.GaloisInputOfFamily := by
  intro _ l _ E L _ _ q U Λ 𝒬 ix J S hA _ O' LB 𝔇 W z f ϖ lam i w₀ X I Φ ρ Θ N₀ V₀ j hL hfz hZ hInd
  obtain ⟨ρb, hbc, hb⟩ := hL.bc
  let 𝒢 : GaloisInput X := ⟨Φ.ι, Φ.E₀, Φ.cx, Φ.c, Φ.χ, Φ.χU, ρ, Φ.R', Φ.g₀, V₀, j⟩
  have hok : 𝒢.Ok S ix Θ N₀ := by
    refine ⟨hZ.base, hZ.spl, hZ.chi, hZ.chU, hZ.big, hZ.seq, hZ.irr, hZ.all, ?_, hZ.res, ?_, ?_, hZ.thetaFrobeniusValues, hZ.gen, hZ.fld,
      hL.uu hZ.uu, hInd⟩
    · intro w φ k i' h hk
      rw [← hZ.hk w φ k i' h hk]
      have e := hb (fun n => 𝒬.tW _ n (MvPolynomial.X (i' n)))
      simp only [BaseChangeEigensystem.map_X_image_of_isCoeffBaseChange hbc] at e
      rw [e]
      rfl
    · intro i' φ x h
      choose x' hx' using fun n => BaseChangeEigensystem.isE_ex 𝒬 (maximalIdeal (PS E hA)) n i' Rank.r
      have hd := hZ.det i' φ x' fun n => ⟨(h n).1, hx' n⟩
      have e : (fun n => ρb n (x' n)) = x := funext fun n => BaseChangeEigensystem.map_eq_of_isCoeffBaseChange hbc n i' Rank.r _ _ (hx' n) (h n).2
      rw [← e, hb x']
      exact hd
    · intro a
      rw [hL.eta a, ← hfz]
      exact hZ.eta a
  exact ⟨𝒢, hok, rfl, rfl, rfl, rfl, rfl, rfl⟩
end Classicality

end
end
section

open Matrix

noncomputable section
namespace Classicality
namespace BlockDiagonalTwistScalars
variable {p : ℕ} [Fact p.Prime]

theorem sc_eq (E : PadicHodge.PadicCoeffField p) (u : ℤ_[p]ˣ) (k : ℤ) :
    ((algebraMap ℤ_[p] (PadicHodge.OE E) ((u ^ k : ℤ_[p]ˣ) : ℤ_[p]) : PadicHodge.OE E) : PadicHodge.Qp p) =
      ((Units.map (algebraMap ℤ_[p] (PadicHodge.Qp p)).toMonoidHom u ^ k : (PadicHodge.Qp p)ˣ) : PadicHodge.Qp p) := by
  rw [← map_zpow]; rfl

def bd {K : Type} [Field K] {m : ℕ} (β β' : GL (Fin m) K) : GL (Fin (m + m)) K :=
  Units.map (reindexAlgEquiv K K finSumFinEquiv).toMonoidHom
    ⟨fromBlocks β.val 0 0 β'.val, fromBlocks (β⁻¹).val 0 0 (β'⁻¹).val, by simp [fromBlocks_multiply],
      by simp [fromBlocks_multiply]⟩

theorem bd_val {K : Type} [Field K] {m : ℕ} (β β' : GL (Fin m) K) :
    (bd β β').val = reindex finSumFinEquiv finSumFinEquiv (fromBlocks β.val 0 0 β'.val) := rfl

theorem blk {K : Type} [Field K] {m : ℕ} (A B A₁ B₁ β β' : Matrix (Fin m) (Fin m) K) (c1 c2 d d' : K)
    (h1 : A * β = β * A₁) (h2 : B * β' = β' * B₁) (e1 : c1 = d) (e2 : c2 = d * d') :
    reindex finSumFinEquiv finSumFinEquiv (fromBlocks (c1 • A) 0 0 (c2 • B)) *
        reindex finSumFinEquiv finSumFinEquiv (fromBlocks β 0 0 β') =
      reindex finSumFinEquiv finSumFinEquiv (fromBlocks β 0 0 β') *
        (d • reindex finSumFinEquiv finSumFinEquiv (fromBlocks A₁ 0 0 (d' • B₁))) := by
  subst e1 e2
  simp only [← coe_reindexAlgEquiv K K]
  rw [← map_smul, ← map_mul, ← map_mul]
  congr 1
  simp [fromBlocks_multiply, fromBlocks_smul, h1, h2, mul_smul]

def sc (E : PadicHodge.PadicCoeffField p) (a : ℤ) (g : PadicHodge.Γ p) : PadicHodge.Qp p :=
  ((algebraMap ℤ_[p] (PadicHodge.OE E) ((PeriodModule.chU g ^ a : ℤ_[p]ˣ) : ℤ_[p]) : PadicHodge.OE E) : PadicHodge.Qp p)

theorem sc_eps (E : PadicHodge.PadicCoeffField p) (a : ℤ) (g : PadicHodge.Γ p) : sc E a g = ((PadicHodge.epsL g ^ a : (PadicHodge.Qp p)ˣ) : PadicHodge.Qp p) := by
  rw [sc, sc_eq]; rfl

theorem sc_add (E : PadicHodge.PadicCoeffField p) (a b : ℤ) (g : PadicHodge.Γ p) : sc E a g * sc E b g = sc E (a + b) g := by
  rw [sc_eps, sc_eps, sc_eps, ← Units.val_mul, ← _root_.zpow_add]

theorem e_pow (E : PadicHodge.PadicCoeffField p) (u : (AutomorphyLiftingStatement.Ol p)ˣ) (g : PadicHodge.Γ p)
    (hu : (((u : AutomorphyLiftingStatement.Ol p) : AutomorphyLiftingStatement.Ql p) : PadicHodge.Qp p) = (((PadicHodge.epsL g)⁻¹ : (PadicHodge.Qp p)ˣ) : PadicHodge.Qp p)) (k : ℤ) :
    ((((u ^ k : (AutomorphyLiftingStatement.Ol p)ˣ) : AutomorphyLiftingStatement.Ol p) : AutomorphyLiftingStatement.Ql p) : PadicHodge.Qp p) = sc E (-k) g := by
  have hU : Units.map (AutomorphyLiftingStatement.Ol p).toSubring.subtype.toMonoidHom u = (PadicHodge.epsL g)⁻¹ := Units.ext hu
  have h1 : ((((u ^ k : (AutomorphyLiftingStatement.Ol p)ˣ) : AutomorphyLiftingStatement.Ol p) : AutomorphyLiftingStatement.Ql p) : PadicHodge.Qp p) =
      ((Units.map (AutomorphyLiftingStatement.Ol p).toSubring.subtype.toMonoidHom u ^ k : (PadicHodge.Qp p)ˣ) : PadicHodge.Qp p) := by
    rw [← map_zpow]; rfl
  rw [h1, hU, sc_eps, _root_.inv_zpow']

theorem tw_map (E : PadicHodge.PadicCoeffField p) {m : ℕ} (a b : ℤ) (g : PadicHodge.Γ p) (U V : PadicHodge.Γ p → Matrix (Fin m) (Fin m) (PadicHodge.OE E)) :
    (PeriodModule.cyclotomicTwist₂ a (fun h => reindex finSumFinEquiv finSumFinEquiv (fromBlocks (U h) 0 0 (PeriodModule.cyclotomicTwist₂ b V h))) g).map
        (PadicHodge.OE E).val =
      sc E a g • reindex finSumFinEquiv finSumFinEquiv
        (fromBlocks ((U g).map (PadicHodge.OE E).val) 0 0 (sc E b g • (V g).map (PadicHodge.OE E).val)) := by
  ext x y
  simp only [PeriodModule.cyclotomicTwist₂, sc, Matrix.map_apply, Matrix.smul_apply, reindex_apply, submatrix_apply, smul_eq_mul]
  generalize finSumFinEquiv.symm x = x'
  generalize finSumFinEquiv.symm y = y'
  rcases x' with x' | x' <;> rcases y' with y' | y' <;> simp [Matrix.smul_apply]
end BlockDiagonalTwistScalars
end Classicality
end
end
