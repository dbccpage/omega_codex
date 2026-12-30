import Gln.Reciprocity.RegularWeight.Statements.WeightChange.AutomorphicDatumExistence
import Gln.Reciprocity.RegularWeight.Families.LimitPoints.EndpointStatement
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.FullComponents
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.RefinedBlockLimits
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.PatchedRingPoints
import Gln.Reciprocity.RegularWeight.Statements.ChangeOfWeight.PatchedGaloisPoint
import Gln.Reciprocity.RegularWeight.Families.GaloisDeformations.UnramifiedTaylorWilesBlock
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.WeightChangeAtP.NormalisedFrobeniusValue
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedLifting.Statement
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RefinementsAtP.LocalDataOverP
section

open ChangeOfWeight Filter NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation FramedDeformation.GlobalPatchedRing
open AdelicSymplecticBasics (Fv)
open UnitaryLift (cP)
open ArithmeticGroupCohomology (GLa)
open IwahoriModel (Rank)
open NormFunctor (LvJ IsHyperspecialOutsideLevel)
open scoped Classical

noncomputable section
namespace ChangeOfWeight
section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {Λ : Classicality.AuxiliaryLocalData L l q U} {𝒬 : Classicality.GlobalLevelData Λ Rank.r (GLa L Rank.r)} {J : LvJ L Rank.r} {hA : ℕ} [IsLocalRing (PS E hA)]
  {O' : Subring E} {LB : LocalDataAtP O'} {𝔇 : PatchedFunctor (PS E hA) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ U}
def GalIn (W : Classicality.ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇) (z : 𝔇.Tr l →+* Ql l) (S : Finset (AdelicSymplecticBasics.Pl L))
    (ix : ∀ n, 𝒬.I n → AdelicSymplecticBasics.Pl L × ℕ × Bool) {D : GlobalLiftingData l E LB.m} {cx : G} {Pd : PlacesOverPData l LB.m D.R₀.R LB.Emb LB.IwahoriDoubleCoset₃}
    {C : PlaceComparison W.D Pd} (Gl : PlaceGaloisData W.pa W.κa W.D D cx Pd C) (y : D.R₀.R →+* Ql l) : Prop :=
  ∃ (Φ : Classicality.GlobalFieldFrame l L Rank.r) (ρ : (ℕ → G) → GL (Fin Rank.r) (Ql l)) (Θ : Classicality.ThD l L Rank.r) (N₀ : ℕ) (Mf : Fld),
    Φ.cx = cx ∧ Classicality.ResidualHeckeRootsOfUnity l L J N₀ ∧ Θ.Ok S N₀ Mf Φ.E₀ Φ.cx ∧ Classicality.IsGaloisPoint W z Φ ρ S ix Θ N₀ ∧
    (∀ n i (r : ℕ), r.Prime → (r : 𝓞 L) ∈ Θ.q₂.asIdeal → (r : 𝓞 L) ∉ (Λ.w n i).asIdeal) ∧
    (∀ v, ∀ g ∈ Pd.H v, ((((Φ.χ (PadicHodge.res (Gl.jj v) g) : (Ol l)ˣ) : Ol l) : Ql l) : PadicHodge.Qp l) =
      (((PadicHodge.epsL g)⁻¹ : (PadicHodge.Qp l)ˣ) : PadicHodge.Qp l)) ∧
    ∀ v, ∃ β : GL (Fin LB.m) (Ql l), ∀ γ ∈ Pd.H v,
      (ρ fun _ => PadicHodge.res (Gl.jj v) γ).val.submatrix (Fin.cast W.rk) (Fin.cast W.rk) * β.val =
        β.val * (Pd.ρ v (PadicHodge.res (Pd.j v) γ)).map y
end

def PlacesOverPData.BaseAt {p : ℕ} [Fact p.Prime] {m : ℕ} {R Em Tp : Type} [CommRing R] (Pd : PlacesOverPData p m R Em Tp) (y : R →+* PadicHodge.Qp p)
    (Sv : Finset Em) (lam : Em → Fin m → ℤ) (u : Tp → PadicHodge.Qp p) : Prop :=
  ∀ v, ∃ (E : Cf p) (_ : FiniteDimensional ℚ_[p] E) (g : ℕ) (IsB : PadicHodge.Sg E → Prop) (kB : ℕ → PadicHodge.Sg E → ℕ)
    (IsA : PadicHodge.Γ p → Prop) (lo hi : PadicHodge.Γ p → ℤ) (ρ₀ : PadicHodge.Γ p → GL (Fin m) (PadicHodge.OE E)) (η₀ : ℕ → PadicHodge.Γ p → (PadicHodge.OE E)ˣ)
    (wt : PadicHodge.Γ p → Fin m → ℤ) (ew : ℕ → PadicHodge.Γ p → ℤ) (β : GL (Fin m) (PadicHodge.Qp p)),
    PeriodModule.Big (Pd.H v) E ∧ (∀ δ ∈ Pd.T v, Pd.π v δ ∈ E) ∧ PeriodModule.Rp (Pd.H v) (fun h => (ρ₀ h).val) ∧
    PeriodModule.BasePointHypotheses (Pd.H v) m g IsB kB IsA lo hi ρ₀ η₀ wt ew ∧
    (∀ i, 1 ≤ i → i ≤ m → Classicality.IsCrystallineCharacter (Pd.H v) (Pd.f v) (η₀ i) (Pd.aU lam u v i) (ew i)) ∧
    (∀ (i : ℕ) δ, 1 ≤ i → i ≤ m → IsA δ → ew i δ ≤ g + i * lo δ) ∧
    (∀ h ∈ Pd.H v, (Pd.ρ v (PadicHodge.res (Pd.j v) h)).map y * β.val = β.val * (ρ₀ h).val.map (PadicHodge.OE E).val) ∧
    (∀ δ σ, PeriodModule.Cmp δ σ → (IsB σ ↔ Pd.em v δ ∈ Sv)) ∧ (∀ δ, Pd.em v δ ∈ Sv → Pd.hw lam v δ = wt δ)

end ChangeOfWeight
end
end
section

open ChangeOfWeight Filter NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation FramedDeformation.GlobalPatchedRing
open UnitaryLift (cP)
open ArithmeticGroupCohomology (GLa)
open IwahoriModel (Rank)
open NormFunctor (LvJ IsHyperspecialOutsideLevel)
open scoped Classical Matrix

noncomputable section
namespace ChangeOfWeight
section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {Λ : Classicality.AuxiliaryLocalData L l q U} {𝒬 : Classicality.GlobalLevelData Λ Rank.r (GLa L Rank.r)} {J : LvJ L Rank.r} {hA : ℕ} [IsLocalRing (PS E hA)]
  {O' : Subring E} {LB : LocalDataAtP O'} {𝔇 : PatchedFunctor (PS E hA) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ U}
structure PatchedGaloisInput [IsDiscreteValuationRing (OE E)] [IsLocalRing O'] (W : Classicality.ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇) (ϖ : OE E) (s : ℕ)
    (S : Finset (AdelicSymplecticBasics.Pl L)) (ix : ∀ n, 𝒬.I n → AdelicSymplecticBasics.Pl L × ℕ × Bool) : Prop where
  fd : FiniteDimensional ℚ_[l] E
  coefficientConditions : Classicality.CoefficientRingConditions l (OE E) E ϖ
  emb : ∀ (σ : L →+* Ql l) x, σ x ∈ E
  two : 2 ≤ Rank.r
  gj : IsHyperspecialOutsideLevel l J S
  gl : Classicality.GeneralLinearGlobalData 𝒬 J ix
  hS : ∀ w ∈ S, cP w ≠ w ∧ cP w ∈ S
  hQ : ∀ n i, Λ.w n i ∉ S ∧ ∀ j, cP (Λ.w n i) ≠ Λ.w n j
  hix : ∀ n i, (ix n i).1 ∉ S ∧ cP (ix n i).1 ≠ (ix n i).1
  free : (U : Filter ℕ) ≤ cofinite
  unr : UnitaryLift.Unr L
  deg : ∀ v, 0 < W.LA.d v
  many : ∀ v, 2 * (Rank.r ^ 2 + 4) * W.LA.d v ≤ ∑ v', W.LA.d v'
  iw : ∀ w ∈ UnitaryTraceFormula.ovP L l, J w = AutomorphicRepresentationsGL.Iw w Rank.r
  away : ∀ i (w : AdelicSymplecticBasics.Pl L), ∀ᶠ n in (U : Filter ℕ), Λ.w n i ≠ w
  loc : LocalHypotheses₂ LB s (W.D.oe ϖ)
  eta : ∀ a, W.η a ∈ maximalIdeal _
def EndC (W : Classicality.ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇) (z : 𝔇.Tr l →+* Ql l) (Φ : Classicality.GlobalFieldFrame l L Rank.r)
    (ρ : (ℕ → G) → GL (Fin Rank.r) (Ql l)) (lam i : LB.Emb → Fin LB.m → ℤ) : Prop :=
  ∀ (v : W.LA.V) (V₀ : UnitarySimilitudeShimura.Over L (W.pa v)) (j : Qb →+* Ql l) (fv : ℕ) (em : PadicHodge.Γ l → LB.Emb) (T : Finset (PadicHodge.Γ l)) (tU : ℕ → LB.IwahoriDoubleCoset₃),
    Classicality.PlaceAboveData W v V₀ j fv em T tU →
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
end
def IsDominatedWeight {Em : Type} {m : ℕ} (lam w : Em → Fin m → ℤ) : Prop := ∀ e, PhiModuleTheory.O.DomLe (w e) (lam e) ∧ PhiModuleTheory.O.InBox (w e) (lam e)
def PlacesOverPData.RefinedLimitTwoBlocks {p : ℕ} [Fact p.Prime] {m : ℕ} {R Em Tp : Type} [CommRing R] (Pd : PlacesOverPData p m R Em Tp) (cj : Pd.V → Pd.V)
    (lam w : Em → Fin m → ℤ) (y : R →+* PadicHodge.Qp p) (u : Tp → PadicHodge.Qp p) : Prop :=
  ∀ v, LimAt2 (Pd.H v) (Pd.f v) (Pd.T v) (Pd.π v) (fun γ => (Pd.ρ v (PadicHodge.res (Pd.j v) γ)).map y)
    (fun γ => (((Pd.ρ (cj v) (PadicHodge.res (Pd.j v) γ)).map y)⁻¹)ᵀ) (Pd.hw w v) (Pd.aU lam u v)

namespace T
def ForAllConcreteData (l q : ℕ) [Fact l.Prime] (n₀ : ℕ → ℕ) (Ψ : ∀ [Rank] (E : Cf l) (L : Fld) [NumberField L] [IsCMField L] (U : Ultrafilter ℕ)
    [IsDiscreteValuationRing (OE E)] (Λ : Classicality.AuxiliaryLocalData L l q U) (𝒬 : Classicality.GlobalLevelData Λ Rank.r (GLa L Rank.r))
    (_ : ∀ n, 𝒬.I n → AdelicSymplecticBasics.Pl L × ℕ × Bool) (J : LvJ L Rank.r) (_ : Finset (AdelicSymplecticBasics.Pl L)) (hA : ℕ) [IsLocalRing (PS E hA)]
    (O' : Subring E) [IsLocalRing O'] (LB : LocalDataAtP O') (𝔇 : PatchedFunctor (PS E hA) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ U), Classicality.ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇 →
    OE E → ℕ → Prop) : Prop :=
  ∀ [Rank] (E : Cf l) (L : Fld) [NumberField L] [IsCMField L] (U : Ultrafilter ℕ) [IsDiscreteValuationRing (OE E)]
    (Λ : Classicality.AuxiliaryLocalData L l q U) (𝒬 : Classicality.GlobalLevelData Λ Rank.r (GLa L Rank.r)) ix (J : LvJ L Rank.r) (S : Finset (AdelicSymplecticBasics.Pl L)) (hA : ℕ)
    [IsLocalRing (PS E hA)] (O' : Subring E) [IsLocalRing O'] (LB : LocalDataAtP O') (𝔇 : PatchedFunctor (PS E hA) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ U)
    (W : Classicality.ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇) (ϖ : OE E) (s : ℕ), Classicality.T.Slow Λ n₀ → PatchedGaloisInput W ϖ s S ix →
    Ψ E L U Λ 𝒬 ix J S hA O' LB 𝔇 W ϖ s
def PlainA2 : Prop := ∀ (l q : ℕ) [Fact l.Prime], ∃ n₀ : ℕ → ℕ, ForAllConcreteData l q n₀ fun {_} E L _ _ U _ Λ 𝒬 ix J S hA _ O' _ LB 𝔇 W ϖ s =>
  ∀ [Algebra O' (PS E hA)] (hL : LocalHypotheses₂ LB s (W.D.oe ϖ)) (I : Ideal (PS E hA)) (lam : LB.Emb → Fin LB.m → ℤ)
    (hlam : ∀ e, Antitone (lam e)) (V : ProfiniteCoefficientModule (PS E hA) LB.IwahoriTorusMonoid) (𝒦 : DeltaFunctor (𝔇.Tr l) (ProfiniteCoefficientModule (PS E hA) LB.IwahoriTorusMonoid))
    (z : 𝔇.Tr l →+* Ql l) [(RingHom.ker z).IsPrime] (Φ : Classicality.GlobalFieldFrame l L Rank.r) (ρ : (ℕ → G) → GL (Fin Rank.r) (Ql l))
    (Θ : Classicality.ThD l L Rank.r) (N₀ : ℕ) (Mf : Fld) (hB : ℕ),
    (∀ x, algebraMap O' (PS E hA) (W.D.oe x) = MvPowerSeries.C x) → Nonempty ((PS E hA ⧸ I) ≃ₐ[OE E] PS E hB) →
    hL.IsStd lam hlam I V → IsAnchoredToPlainComplexes 𝔇 l 𝒦 → (∀ j, IsFiniteAfterInvertingP (𝔇.alg l) l (𝒦.K j V)) →
    (∀ o : OE E, z (𝔇.alg l (MvPowerSeries.C o)) = (o : Ql l)) → 𝒦.Sup (RingHom.ker z) V →
    (∀ n i (r : ℕ), r.Prime → (r : 𝓞 L) ∈ Θ.q₂.asIdeal → (r : 𝓞 L) ∉ (Λ.w n i).asIdeal) →
    Classicality.ResidualHeckeRootsOfUnity l L J N₀ → Θ.Ok S N₀ Mf Φ.E₀ Φ.cx → Classicality.IsGaloisPoint W z Φ ρ S ix Θ N₀ → ∃ w, IsDominatedWeight lam w ∧ EndC W z Φ ρ lam w
def TrLim : Prop := ∀ (l q : ℕ) [Fact l.Prime] (n₀ : ℕ → ℕ), ForAllConcreteData l q n₀ fun {_} E L _ _ U _ Λ 𝒬 ix J S hA _ O' _ LB 𝔇 W ϖ s =>
  ∀ [FiniteDimensional ℚ_[l] E] (D : GlobalLiftingData l E LB.m) (cx : G) (Pd : PlacesOverPData l LB.m D.R₀.R LB.Emb LB.IwahoriDoubleCoset₃) (C : PlaceComparison W.D Pd)
    (Gl : PlaceGaloisData W.pa W.κa W.D D cx Pd C) (cj : Pd.V → Pd.V) (z : 𝔇.Tr l →+* Ql l) (y : D.R₀.R →+* Ql l)
    (Φ : Classicality.GlobalFieldFrame l L Rank.r) (ρ : (ℕ → G) → GL (Fin Rank.r) (Ql l)) (lam w : LB.Emb → Fin LB.m → ℤ),
    Pd.Ok E → AutomorphicRepresentationsGL.IsCx cx → Φ.cx = cx → (∀ v, Gl.PT (cj v) = Gl.PT v ∧ Gl.b (cj v) = !Gl.b v) →
    (∀ v, ∀ g ∈ Pd.H v, ((((Φ.χ (PadicHodge.res (Gl.jj v) g) : (Ol l)ˣ) : Ol l) : Ql l) : PadicHodge.Qp l) =
      (((PadicHodge.epsL g)⁻¹ : (PadicHodge.Qp l)ˣ) : PadicHodge.Qp l)) →
    (∀ v, ∃ β : GL (Fin LB.m) (Ql l), ∀ γ ∈ Pd.H v,
      (ρ fun _ => PadicHodge.res (Gl.jj v) γ).val.submatrix (Fin.cast W.rk) (Fin.cast W.rk) * β.val =
        β.val * (Pd.ρ v (PadicHodge.res (Pd.j v) γ)).map y) →
    Pd.DeR y → EndC W z Φ ρ lam w → Pd.RefinedLimitTwoBlocks cj lam w y fun t => z (𝔇.utT l t)
def PlainLim : Prop := ∀ (l q : ℕ) [Fact l.Prime], ∃ n₀ : ℕ → ℕ, ForAllConcreteData l q n₀ fun {_} E L _ _ U _ Λ 𝒬 ix J S hA _ O' _ LB 𝔇 W ϖ s =>
  ∀ [FiniteDimensional ℚ_[l] E] [Algebra O' (PS E hA)] (hL : LocalHypotheses₂ LB s (W.D.oe ϖ)) (I : Ideal (PS E hA))
    (lam : LB.Emb → Fin LB.m → ℤ) (hlam : ∀ e, Antitone (lam e)) (V : ProfiniteCoefficientModule (PS E hA) LB.IwahoriTorusMonoid)
    (𝒦 : DeltaFunctor (𝔇.Tr l) (ProfiniteCoefficientModule (PS E hA) LB.IwahoriTorusMonoid)) (z : 𝔇.Tr l →+* Ql l) [(RingHom.ker z).IsPrime] (hB : ℕ)
    (D : GlobalLiftingData l E LB.m) (cx : G) (Pd : PlacesOverPData l LB.m D.R₀.R LB.Emb LB.IwahoriDoubleCoset₃) (C : PlaceComparison W.D Pd)
    (Gl : PlaceGaloisData W.pa W.κa W.D D cx Pd C) (cj : Pd.V → Pd.V) (y : D.R₀.R →+* Ql l),
    (∀ x, algebraMap O' (PS E hA) (W.D.oe x) = MvPowerSeries.C x) → Nonempty ((PS E hA ⧸ I) ≃ₐ[OE E] PS E hB) →
    hL.IsStd lam hlam I V → IsAnchoredToPlainComplexes 𝔇 l 𝒦 → (∀ j, IsFiniteAfterInvertingP (𝔇.alg l) l (𝒦.K j V)) →
    (∀ o : OE E, z (𝔇.alg l (MvPowerSeries.C o)) = (o : Ql l)) → 𝒦.Sup (RingHom.ker z) V →
    Pd.Ok E → (∀ v, Gl.PT (cj v) = Gl.PT v ∧ Gl.b (cj v) = !Gl.b v) →
    GalIn W z S ix Gl y → Pd.DeR y →
    (∃ w, IsDominatedWeight lam w ∧ Pd.RefinedLimitTwoBlocks cj lam w y fun t => z (𝔇.utT l t)) ∧ Pd.IsLimitOfRefinedPoints (IsDominatedWeight lam) lam y fun t => z (𝔇.utT l t)
def GaloisInputAtBasePoint : Prop := ∀ (l q : ℕ) [Fact l.Prime], ∃ n₀ : ℕ → ℕ, ForAllConcreteData l q n₀ fun {_} E L _ _ U _ Λ 𝒬 ix J S hA _ O' _ LB 𝔇 W ϖ s =>
  ∀ [FiniteDimensional ℚ_[l] E] (B : Type) [CommRing B] [Algebra (PS E hA) B] [Algebra O' B] (hB : ℕ) (eB : B ≃+* PS E hB)
    (D : GlobalLiftingData l E LB.m) (cx : G) (Pd : PlacesOverPData l LB.m D.R₀.R LB.Emb LB.IwahoriDoubleCoset₃) (C : PlaceComparison W.D Pd) (Gl : PlaceGaloisData W.pa W.κa W.D D cx Pd C)
    (Sv : Finset LB.Emb) (lam w : LB.Emb → Fin LB.m → ℤ) (M : ProfiniteCoefficientModule (PS E hA) LB.IwahoriTorusMonoid) (u : PS E hA)
    (𝒦 : DeltaFunctor (𝔇.Tr l) (ProfiniteCoefficientModule (PS E hA) LB.IwahoriTorusMonoid)) (z : 𝔇.Tr l →+* Ql l) (f : PS E hA →ₐ[OE E] OE E) [(RingHom.ker z).IsPrime]
    (y : D.R₀.R →+* Ql l),
    Function.Surjective (algebraMap (PS E hA) B) → (∀ x, eB (algebraMap O' B (W.D.oe x)) = MvPowerSeries.C x ∧
      eB (algebraMap (PS E hA) B (MvPowerSeries.C x)) = MvPowerSeries.C x) →
    (∀ e, Antitone (lam e)) → PhiModuleTheory.O.BadWeights LB Sv lam w →
    PhiModuleTheory.O.IsBad LB s (PS E hA) (MvPowerSeries.C ϖ) (maximalIdeal _) B lam w M → IsAnchoredToCones 𝔇 LB.t0c u l 𝒦 →
    (∃ (h : ℕ) (v : (PS E hA)ˣ), u = (MvPowerSeries.C ϖ : PS E hA) ^ h * (v : PS E hA)) →
    (∀ a, z (𝔇.alg l a) = (f a : Ql l)) → f u ≠ 0 → GalIn W z S ix Gl y → Pd.Ok E →
    Pd.BaseAt (p := l) y Sv lam (fun t => z (𝔇.utT l t)) → 𝒦.Van (RingHom.ker z) M
def GalLoc : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (L : Fld) [NumberField L] (O' : Subring E) (LB : LocalDataAtP O')
  (LA : Classicality.LocalDataAtPrime l (OE E) E) (pa : LA.V → AdelicSymplecticBasics.Pl L) (κa : ∀ v, LA.K v ≃+* AdelicSymplecticBasics.Fv L (pa v)) (Dc : PhiModuleTheory.D.LocalDataDictionary O' LB LA)
  (D : GlobalLiftingData l E LB.m) (cx : G) (Pd : PlacesOverPData l LB.m D.R₀.R LB.Emb LB.IwahoriDoubleCoset₃) (C : PlaceComparison Dc Pd) (Gl : PlaceGaloisData pa κa Dc D cx Pd C)
  (q k : ℕ) (U : Ultrafilter ℕ) (Z : PatchedRingCoordinates D q k) (ψ : Pt Z.R), D.Ok → Z.A U → AutomorphicRepresentationsGL.IsCx cx →
  ∀ v, ∃ β : GL (Fin LB.m) (Ql l), ∀ γ ∈ Pd.H v,
    ((Z.r fun _ => PadicHodge.res (Gl.jj v) γ).toBlocks₁₁).map ψ * β.val =
      β.val * (Pd.ρ v (PadicHodge.res (Pd.j v) γ)).map (ψ.comp Z.f)
variable (p : ℕ) [Fact p.Prime]
def IdentP : Prop := ∀ (n₀ mC c K : ℕ) (R Em Tp : Type) [CommRing R] (Pd : PlacesOverPData p (n₀ * mC) R Em Tp) (cj : Pd.V → Pd.V)
  (Hv : Pd.V → Subgroup (PadicHodge.Γ p)) (Cv : Pd.V → Fin n₀ → PadicHodge.LRep p mC) (St : Pd.V → Fin K → SemistableCompatibility.WeightChangeStepData p n₀ mC) (k₀ : Fin K)
  (lam w : Em → Fin (n₀ * mC) → ℤ) (y : R →+* PadicHodge.Qp p) (u u₀ : Tp → PadicHodge.Qp p),
  k₀.val = 0 → (∀ v, SemistableCompatibility.LocalWeightChangeData (Hv v) (Cv v) c K (St v) ∧ Pd.H v ≤ Hv v ∧ Classicality.EmbeddingRepresentatives (Pd.H v) (Pd.f v) (Pd.T v) (Pd.π v)) →
  (∀ v, ∃ β : GL (Fin (n₀ * mC)) (PadicHodge.Qp p), ∀ γ ∈ Pd.H v,
    (Pd.ρ v (PadicHodge.res (Pd.j v) γ)).map y * β.val = β.val * ((St v k₀).pt (Cv v) 0 γ).val) →
  (∀ v, Pd.P (cj v) = Pd.P v ∧ (Pd.P v).IsMaximal ∧ PadicHodge.Ind (Pd.j v) (Pd.P v)) →
  (∀ v, ∀ δ ∈ Pd.T v, Pd.π v δ ≠ 0) →
  (∀ v v' (i i' : Fin (n₀ * mC + 1)), 0 < i.val → Pd.tU v i = Pd.tU v' i' → v = v' ∧ i = i') →
  (∀ v (i : Fin (n₀ * mC + 1)) v' i', 0 < i.val → Pd.ex (Pd.tU v i) v' i' = if v' = v ∧ i' = i then 1 else 0) →
  (∀ v v' i', Pd.ex (Pd.tU v 0) v' i' = 0) →
  Pd.IsMultiplicativelyDetermined u → (∀ t, u t ≠ 0) → Pd.RefinedLimitTwoBlocks cj lam w y u →
  Pd.Ord lam (fun v a => (St v k₀).twistedFrobeniusEigenvalue 0 a ^ Pd.f v) (fun _ => 1) u₀ → Relation.ReflTransGen (Pd.IsAdjacentSwap lam) u u₀
end T
end ChangeOfWeight
end
end
section

open ChangeOfWeight Filter NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation FramedDeformation.GlobalPatchedRing
open ArithmeticGroupCohomology (GLa)
open IwahoriModel (Rank)
open scoped Classical Matrix

noncomputable section
namespace ChangeOfWeight
namespace T
def GalInOf : Prop := ∀ (l q : ℕ) [Fact l.Prime] (n₀ : ℕ → ℕ), ForAllConcreteData l q n₀ fun {_} E L _ _ U _ Λ 𝒬 ix J₀ S hA _ O' _ LB 𝔇 C ϖ s₀ =>
  ∀ (D : GlobalLiftingData l E LB.m) (k : ℕ) (ex : Fin k → ℕ) (Q : ℕ → TaylorWilesPrimes q) (Z : PatchedRingCoordinates D q k) (ψ : Pt Z.R) (z : 𝔇.Tr l →+* Ql l)
    (thn : ∀ n, G → ℕ → 𝒬.WeylInvariantLevelRing (maximalIdeal (PS E hA)) n)
    (cx : G) (Pd : PlacesOverPData l LB.m D.R₀.R LB.Emb LB.IwahoriDoubleCoset₃) (Cm : PlaceComparison C.D Pd) (Gl : PlaceGaloisData C.pa C.κa C.D D cx Pd Cm)
    (Φ : Classicality.GlobalFieldFrame l L Rank.r) (Θ : Classicality.ThD l L Rank.r) (N₀ : ℕ) (Mf : Fld) (ε₀ : ℝ),
    (∀ n, Function.Injective (ix n)) →
    (∀ n i, (∀ k : Fin Rank.r, 𝒬.IsElementarySymmetricInvariant _ n i (k.val + 1) ((-1) ^ (k.val + 1) * thn n ((Q n).φ i)⁻¹ (Rank.r - (k.val + 1))))) →
    (∀ n a, ∃ γ', FrI (ix n a).1 γ' ∧ HkP ix n (ix n a).1 (thn n γ')) →
    Φ.cx = cx → ReciprocityAssembly.A.IsAdmissibleFrame (Λ := Λ) (𝒬 := 𝒬) (U := U) Φ S ix Θ N₀ → Classicality.ResidualHeckeRootsOfUnity l L J₀ N₀ → Θ.Ok S N₀ Mf Φ.E₀ Φ.cx →
    (∀ n i (r : ℕ), r.Prime → (r : 𝓞 L) ∈ Θ.q₂.asIdeal → (r : 𝓞 L) ∉ (Λ.w n i).asIdeal) →
    (∀ v, ∀ g ∈ Pd.H v, ((((Φ.χ (PadicHodge.res (Gl.jj v) g) : (Ol l)ˣ) : Ol l) : Ql l) : PadicHodge.Qp l) =
      (((PadicHodge.epsL g)⁻¹ : (PadicHodge.Qp l)ˣ) : PadicHodge.Qp l)) →
    D.Ok → Z.A U → Z.C U ex Q → PatchedPointsInternal Z U Q → SecondBlockUnramified Z Q → (∀ n, (Q n).Ok l n D.F D.L D.T) → (∀ n, DnW ix Q n ⊆ Gal D.L) →
    (∀ n (w : AdelicSymplecticBasics.Pl L) (P : Ideal Zb), w ∉ S → (∀ i, w ≠ Λ.w n i ∧ w ≠ UnitaryLift.cP (Λ.w n i)) → TameTaylorWilesSystems.Ov w P →
      P.IsMaximal ∧ GreenbergWilesCohomology.Out D.F D.T P ∧ ∀ i, ¬ Same D.F ((Q n).P i) P) →
    (∀ g ∈ Gal L, (AutomorphyLiftingStatement.gen Φ.R' g).val = Matrix.reindex (finCongr C.rk) (finCongr C.rk)
      (((D.R' g).toBlocks₁₁).map ((↑) : OE E → Ql l))) →
    (∀ n i, TameTaylorWilesSystems.Ov (Λ.w n i) ((Q n).P i)) → 0 ≤ ε₀ → ε₀ < 1 →
    (∃ g : Fin Rank.r × Fin Rank.r → G, (∀ p, g p ∈ Gal L) ∧
      ε₀ < ‖(Matrix.of fun (p p' : Fin Rank.r × Fin Rank.r) => (AutomorphyLiftingStatement.gen Φ.R' (g p)).val p'.1 p'.2).det‖) →
    (∀ γ : ℕ → G, (∀ n, γ n ∈ DnW ix Q n) → ∀ e : Fin LB.m,
      z (algebraMap (∀ n, 𝔇.H n) (𝔇.Tr l) fun n => C.φ n (MvPolynomial.C (thn n (γ n) e))) =
        ψ ((Z.r γ).toBlocks₁₁.charpoly.coeff e)) →
    (∀ γ, IsSequenceInSubgroup (Gal D.F) γ → ∀ i j (s : OE E), IsUltrafilterLimit U (fun n => D.R' (γ n) i j) s → ‖ψ (Z.r γ i j) - s‖ ≤ ε₀) →
    (∀ o : OE E, z (𝔇.alg l (algebraMap (OE E) (PS E hA) o)) = (o : Ql l)) →
    (∀ f : ∀ n, 𝔇.H n, (∀ᶠ n in (U : Filter ℕ), f n = 0) → z (algebraMap _ (𝔇.Tr l) f) = 0) →
    (∀ i, ‖z (𝔇.alg l (C.η i))‖ < ‖((Rank.r * l : ℕ) : Ql l)‖) → (∀ t, z (𝔇.utT l t) ≠ 0) →
    (∀ (σ : G) (a : Fin LB.m → Ql l), ((Z.r fun _ => σ * Φ.g₀ * σ⁻¹).toBlocks₁₁.map ψ).charpoly =
        ∏ j, (Polynomial.X - Polynomial.C (a j)) → ∀ j j', a j ≠ (((Φ.χ Φ.g₀ : (Ol l)ˣ) : Ol l) : Ql l) * a j') →
    GalIn C z S ix Gl ((ψ.comp Z.f : Pt D.R₀) : D.R₀.R →+* Ql l)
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
namespace T
def LowIneq : Prop := ∀ (m : ℕ) (lam w : Fin m → ℤ), PhiModuleTheory.O.DomLe w lam → PhiModuleTheory.O.InBox w lam → Antitone lam →
  (∀ i, PeriodModule.partialWeightSum (fun a : Fin m => lam a.rev + a.val) i ≤ PeriodModule.partialWeightSum (fun a : Fin m => w a.rev + a.val) i) ∧
  ∀ lo hi : ℤ, (∀ a : Fin m, lo + m ≤ lam a.rev + a.val ∧ lam a.rev + a.val + m ≤ hi) →
    ∀ a : Fin m, lo ≤ w a.rev + a.val ∧ w a.rev + a.val ≤ hi
def DeRhamOfBlockCondition : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) [FiniteDimensional ℚ_[l] E] (L : Fld) [NumberField L] (O' : Subring E)
  (LB : LocalDataAtP O') (LA : Classicality.LocalDataAtPrime l (OE E) E) (pa : LA.V → AdelicSymplecticBasics.Pl L) (κa : ∀ v, LA.K v ≃+* AdelicSymplecticBasics.Fv L (pa v))
  (Dc : PhiModuleTheory.D.LocalDataDictionary O' LB LA) (D : FramedDeformation.GlobalLiftingData l E LB.m) (cx : G) (Pd : PlacesOverPData l LB.m D.R₀.R LB.Emb LB.IwahoriDoubleCoset₃) (C : PlaceComparison Dc Pd)
  (Gl : PlaceGaloisData pa κa Dc D cx Pd C) (𝒞 : FramedDeformation.LocalRepCondition l LB.m) (y : Pt D.R₀), D.Ok → Pd.Ok E → (∀ v, (l : Zb) ∈ (Gl.PT v).1) →
  (∀ (k : Fld) (P : Ideal Zb) (σ : Rep LB.m (Ol l)) (j : Qb →+* Ql l), FiniteDimensional ℚ k → PadicHodge.Ind j P → 𝒞 k P σ →
    PadicHodge.DeR (PadicHodge.localGaloisComap j k P) (PadicHodge.localPullbackRep j σ)) →
  (∀ P : D.T, (l : Zb) ∈ P.1 → 𝒞.up2 D.L P.1 fun g => (D.ρ (Sum.inl P) g).map y) → Pd.DeR (y : D.R₀.R →+* Ql l)
def PlaceUniformiserConjugates : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) [FiniteDimensional ℚ_[l] E] (L : Fld) [NumberField L] (O' : Subring E)
  (LB : LocalDataAtP O') (LA : Classicality.LocalDataAtPrime l (OE E) E) (pa : LA.V → AdelicSymplecticBasics.Pl L) (κa : ∀ v, LA.K v ≃+* AdelicSymplecticBasics.Fv L (pa v))
  (Dc : PhiModuleTheory.D.LocalDataDictionary O' LB LA) (D : FramedDeformation.GlobalLiftingData l E LB.m) (cx : G) (Pd : PlacesOverPData l LB.m D.R₀.R LB.Emb LB.IwahoriDoubleCoset₃) (C : PlaceComparison Dc Pd)
  (Gl : PlaceGaloisData pa κa Dc D cx Pd C) [IsCMField L], D.Ok → Classicality.IsLocA LA pa κa → AutomorphicRepresentationsGL.IsCx cx → PlaceLocalFieldProperties LA pa κa D cx → Pd.Ok E →
  ∀ v, ∃ ϖv : Ql l, SemistableCompatibility.UnifOf (Pd.H v) ϖv ∧ ∀ δ ∈ Pd.T v, Pd.π v δ = δ ϖv
end T
end ChangeOfWeight
end
end
section

open NumberField CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation
open scoped Classical Matrix

noncomputable section
namespace ChangeOfWeight
def LocalConditionImpliesDeRham {l : ℕ} [Fact l.Prime] {m : ℕ} (C : LocalRepCondition l m) : Prop := ∀ (k : Fld) (P : Ideal Zb) (σ : Rep m (Ol l))
  (j : Qb →+* Ql l), FiniteDimensional ℚ k → PadicHodge.Ind j P → C k P σ → PadicHodge.DeR (PadicHodge.localGaloisComap j k P) (PadicHodge.localPullbackRep j σ)

namespace T
def BoxConditionDeRham : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (lo hi : ℤ), LocalConditionImpliesDeRham (crystallineBoxCondition l m lo hi)
variable (p : ℕ) [Fact p.Prime]
def BaseOf : Prop := ∀ (n₀ mC c k : ℕ) (R Em Tp : Type) [CommRing R] (Pd : PlacesOverPData p (n₀ * mC) R Em Tp) (E : Cf p)
  [FiniteDimensional ℚ_[p] E] (Hv : Pd.V → Subgroup (PadicHodge.Γ p)) (Cv : Pd.V → Fin n₀ → PadicHodge.LRep p mC)
  (St : Pd.V → SemistableCompatibility.WeightChangeStepData p n₀ mC) (Sv : Finset Em) (lam : Em → Fin (n₀ * mC) → ℤ) (y : R →+* PadicHodge.Qp p)
  (u : Tp → PadicHodge.Qp p), k ≤ 1 → Pd.Ok E → (∀ v, (St v).Ok (Hv v) (Cv v) c ∧ Pd.H v ≤ Hv v) →
  (∀ v, ∀ h ∈ Pd.H v, (∀ a b, ‖(((St v).pt (Cv v) k h).val - 1) a b‖ ≤ ‖(p : PadicHodge.Qp p)‖) ∧ (p : ℤ_[p]) ∣ PadicHodge.chi h - 1) →
  (∀ v, ∃ β : GL (Fin (n₀ * mC)) (PadicHodge.Qp p), ∀ γ ∈ Pd.H v,
    (Pd.ρ v (PadicHodge.res (Pd.j v) γ)).map y * β.val = β.val * ((St v).pt (Cv v) k γ).val) →
  (∀ v i, 1 ≤ i → i ≤ n₀ * mC →
    Pd.aU lam u v i = ∏ l : Fin (n₀ * mC), if l.val < i then (St v).twistedFrobeniusEigenvalue k l ^ Pd.f v else 1) →
  (∀ v δ, ((St v).IsB δ ↔ Pd.em v δ ∈ Sv) ∧ (Pd.em v δ ∈ Sv → Pd.hw lam v δ = (St v).wt k δ)) →
  Pd.BaseAt y Sv lam u
end T
end ChangeOfWeight
end
end
