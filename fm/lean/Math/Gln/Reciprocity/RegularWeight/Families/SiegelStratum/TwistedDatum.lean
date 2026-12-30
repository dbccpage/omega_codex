import Gln.Reciprocity.RegularWeight.Families.PatchedFunctor.Defs
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.GlobalData
import Gln.Reciprocity.RegularWeight.Families.Classicality.StrictMapsAndIsogenies
import Gln.Reciprocity.RegularWeight.ClassFieldTheory.RayClassCharacters.Statements
section

open ChangeOfWeight Filter CategoryTheory NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation
open AdelicSymplecticBasics (Fv)
open UnitaryLift (cP)
open ArithmeticGroupCohomology (GLa GLq)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq siegel)
open NormFunctor (LvJ)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
section
variable {l : ℕ} [Fact l.Prime]
instance algOE (E : Cf l) : Algebra (OE E) E :=
  (((OE E).subtype).codRestrict E.toSubring fun x => x.2.1).toAlgebra
instance algebra_padicInt_integerRing (E : Cf l) : Algebra ℤ_[l] (OE E) :=
  (((algebraMap ℚ_[l] (Ql l)).comp (algebraMap ℤ_[l] ℚ_[l])).codRestrict (OE E) fun x =>
    Subring.mem_inf.2 ⟨E.algebraMap_mem _, by
      show Valued.v (algebraMap ℚ_[l] (Ql l) (x : ℚ_[l])) ≤ 1
      have h : ‖algebraMap ℚ_[l] (Ql l) (x : ℚ_[l])‖ ≤ 1 := by rw [norm_algebraMap']; exact x.2
      exact_mod_cast h⟩).toAlgebra
end
abbrev IxG (V : Type) (m : ℕ) : Type := Unit ⊕ ((V × Bool) × Fin (m + 1)) ⊕ (V × Bool)
def exG {V : Type} {m : ℕ} : IxG V m → V × Bool → Fin m → ℤ
  | .inl _ => fun v i => if v.2 then -(i.val : ℤ) else (m : ℤ) - 1 - i.val
  | .inr (.inl x) => fun v i => if v = x.1 ∧ i.val < x.2.val then 1 else 0
  | .inr (.inr x) => fun v _ => if v = x then -1 else 0
abbrev IxU (m : ℕ) : Type := Unit ⊕ Fin (2 * m + 1)
def exU {V : Type} {m : ℕ} (v₀ : V) : IxU m → V → Fin (2 * m) → ℤ
  | .inl _ => fun _ i => 2 * (m : ℤ) - 1 - i.val
  | .inr k => fun v i => if v = v₀ ∧ i.val < k.val then 1 else 0
def centralExponent {V : Type} [Fintype V] (m : ℕ) (o : V → Bool) : IxG V m →₀ ℕ := ∑ v : V × Bool,
  Finsupp.single (.inr (.inl (v, Fin.last m))) (if o v.1 then (if v.2 then m - 1 else m) else if v.2 then 2 * m - 1 else 0)
def monomialImages {V : Type} [Fintype V] {m : ℕ} (v₀ : V) (o : V → Bool) : IxU m → IxG V m →₀ ℕ
  | .inl _ => Finsupp.single (.inl ()) 1 + centralExponent m o
  | .inr k => Finsupp.single (.inr (.inl ((v₀, false), ⟨min k.val m, by omega⟩))) 1 +
      Finsupp.single (.inr (.inl ((v₀, true), ⟨k.val - m, by omega⟩))) 1
def wtU {V Emb : Type} {m : ℕ} (pl : Emb → V) (o : V → Bool) (β : Emb × Bool → Fin m → ℤ) (sh : ℤ) (e : Emb) (x : Fin (2 * m)) : ℤ :=
  if h : x.val < m then (if o (pl e) then β (e, false) ⟨x.val, h⟩ + sh else β (e, true) ⟨x.val, h⟩)
  else (if o (pl e) then β (e, true) ⟨x.val - m, by omega⟩ - sh else β (e, false) ⟨x.val - m, by omega⟩)

variable [Rank]
structure UnitaryHeckeFrame (l : ℕ) [Fact l.Prime] (E : Cf l) (L : Fld) [NumberField L] [IsCMField L] (q : ℕ) (U : Ultrafilter ℕ) : Type 1 where
  ϖ : OE E
  Lc : LocalDataAtPrime l (OE E) E
  pv : Lc.V → AdelicSymplecticBasics.Pl L
  κ : ∀ v, Lc.K v ≃+* Fv L (pv v)
  Gl : Glob Lc pv κ
  S : Finset (AdelicSymplecticBasics.Pl L)
  J : LvJ L Rank.r
  Jt : AutomorphicCohomology.LocalLevelFamily L
  Λ : AuxiliaryLocalData L l q U
  Λ₂ : AuxiliaryLocalData L l (q + q) U
  𝒬t : GlobalLevelData Λ (2 * Rank.r) (hU l S Jt)
  𝒬₂ : GlobalLevelData Λ₂ Rank.r (GLa L Rank.r)
  twistedPlaceIndex : ∀ n, 𝒬t.I n → AdelicSymplecticBasics.Pl L × ℕ
  ix₂ : ∀ n, 𝒬₂.I n → AdelicSymplecticBasics.Pl L × ℕ × Bool
  v₀ : Lc.V
  PG : HeckeMonoidDatum (GLq L Rank.r) (Lc.dbl.G Rank.r) (IxG Lc.V Rank.r)
  Pt : HeckeMonoidDatum (UUq L) (Lc.G (2 * Rank.r)) (IxU Rank.r)
section
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ} (F : UnitaryHeckeFrame l E L q U)
abbrev UnitaryHeckeFrame.I : Ideal (OE E) := Ideal.span {F.ϖ}
structure UnitaryHeckeFrame.Ok [IsDiscreteValuationRing (OE E)] : Prop where
  fd : FiniteDimensional ℚ_[l] E
  coefficientConditions : CoefficientRingConditions l (OE E) E F.ϖ
  cof : (U : Filter ℕ) ≤ cofinite
  pk : HasPackages F.Λ (OE E) F.I (fun _ : Fin 1 => F.ϖ)
  loc : IsLoc F.Lc F.pv F.κ
  unr : UnitaryLift.Unr L
  two : 2 ≤ Rank.r
  deg : ∀ v, 0 < F.Lc.d v
  many : ∀ v, (Rank.r ^ 2 + 4) * F.Lc.d v ≤ ∑ v', F.Lc.d v'
  lev : CompatibleLevels l F.S F.J F.Jt F.Gl.prA F.Gl.sA
  dbl : IsDbl F.Λ F.Λ₂
  unitaryGlobal : UnitaryGlobalData F.𝒬t F.twistedPlaceIndex
  generalLinearData : GeneralLinearGlobalData F.𝒬₂ F.J F.ix₂
  existsIndex : ∀ n w k, w ∉ F.S → cP w ≠ w → (∀ a, w ≠ F.Λ.w n a ∧ w ≠ cP (F.Λ.w n a)) → k ≤ 2 * Rank.r → ∃ i, F.twistedPlaceIndex n i = (w, k)
  all₂ : ∀ n w k b, w ∉ F.S → cP w ≠ w → (∀ a, w ≠ F.Λ₂.w n a) → k ≤ Rank.r → ∃ i, F.ix₂ n i = (w, k, b)
  generalLinearAtP₂ : GeneralLinearAtP l F.Gl.jG F.J F.PG
  conditionAtPlace : UnitaryDataAtPrime l F.Gl.jU F.Jt F.Pt
  kg : F.PG.K = F.Lc.dbl.SemilocalIwahoriSubgroup Rank.r ∧ F.PG.Δ = F.Lc.dbl.IwahoriDominantMonoid Rank.r
  kt : F.Pt.K = F.Lc.SemilocalIwahoriSubgroup (2 * Rank.r) ∧ F.Pt.Δ = F.Lc.IwahoriDominantMonoid (2 * Rank.r)
  tg : ∀ a, (F.PG.t a : F.Lc.dbl.G Rank.r) = F.Lc.dbl.tor (exG a)
  tt : ∀ a, (F.Pt.t a : F.Lc.G (2 * Rank.r)) = F.Lc.tor (exU F.v₀ a)
structure TwistedFamilyData : Type 1 where
  ct : ℕ → PlaceRankIndex q (2 * Rank.r) → Fin 1 → LaurentRingAtQ (OE E) q (2 * Rank.r)
  c₂ : ℕ → PlaceRankIndex (q + q) Rank.r → Fin 1 → LaurentRingAtQ (OE E) (q + q) Rank.r
  Pkt : CochainPackage F.𝒬t F.I (UUq L) (AdelicUnitaryBiSet (hU l F.S F.Jt)) (fun _ : Fin 1 => F.ϖ) ct
  Pk₂ : CochainPackage F.𝒬₂ F.I (GLq L Rank.r) (AdelicGLBiSet L Rank.r) (fun _ : Fin 1 => F.ϖ) c₂
  ρ : ∀ n, F.𝒬t.R F.I n →+* F.𝒬₂.R F.I n
  ρW : ∀ n, F.𝒬t.WeylInvariantLevelRing F.I n →ₐ[OE E] F.𝒬₂.WeylInvariantLevelRing F.I n
  β : F.Lc.dbl.Emb → Fin Rank.r → ℤ
  η : F.Lc.dbl.Emb → Fin Rank.r → ℤ
  C : ℕ
  𝔟 : MonoidActionMatrices (PowerSeries (OE E)) F.PG.Δ (F.Lc.dbl.MonomialExponent Rank.r) (PowerSeries.C F.ϖ) LocalDataAtPrime.deg C
  ζ : (∀ n, MvPolynomial (IxG F.Lc.V Rank.r) (F.𝒬₂.WeylInvariantLevelRing F.I n)) →+* Ql l
  h : ℕ
  u₀ : (OE E)ˣ
variable {F} (Z : TwistedFamilyData F)
structure TwistedFamilyData.Ok [IsDiscreteValuationRing (OE E)] : Prop where
  rho : IsRho F.𝒬t F.𝒬₂ F.twistedPlaceIndex F.ix₂ F.I Z.ρ
  rhoP : IsImageFamily F.𝒬t F.𝒬₂ F.I Z.ρ (F.𝒬t.P F.I (fun _ : Fin 1 => F.ϖ) Z.ct) (F.𝒬₂.P F.I (fun _ : Fin 1 => F.ϖ) Z.c₂)
  rhoW : IsRhoW F.𝒬t F.𝒬₂ F.I Z.ρ Z.ρW
  eqv : Eqv Z.ct ∧ Eqv Z.c₂
  pts : LocalDataAtPrime.Pts Z.β Z.η Z.𝔟
  off : ∀ e, F.Lc.pl e.1 ≠ F.v₀ → Z.η e = 0
  gap : ∀ e i j, Z.β (e, false) i + (Z.h + 1) + Rank.r ^ 2 + 2 * Rank.r < Z.β (e, true) j
  con : ∀ o, Z.ζ (Z.Pk₂.𝒟.al _ o) = o
  val : ∀ b, Z.ζ b ∈ OE E
  occ : ∀ M₀, IsMono Z.𝔟 PowerSeries.constantCoeff Set.univ M₀ → ∃ j, ¬ ZeroAt (RingHom.ker Z.ζ)
    (((Z.Pk₂.𝒟.cy (Y := GLLines L Rank.r) F.PG IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp M₀).cone (Z.Pk₂.𝒟.th (.inl ()) (F.ϖ ^ Z.h * Z.u₀))).L U j)
structure PowerSeriesCellFamily (o : F.Lc.V → Bool) [IsLocalRing (PS E 2)] : Type 1 where
  𝒳t : PrimeToPFunctor (PS E 2) (UUq L) U fun n => TensorExtensionRing (OE E) (PS E 2) (F.𝒬t.WeylInvariantLevelRing F.I n)
  et : ∀ n M, ((𝒳t.F n).obj M).V →+ ((underlyingModuleFunctor (OE E) ⋙ Z.Pkt.𝒟.F n).obj M).V
  𝒳₂ : PrimeToPFunctor (PS E 2) (GLq L Rank.r) U fun n => TensorExtensionRing (OE E) (PS E 2) (F.𝒬₂.WeylInvariantLevelRing F.I n)
  e₂ : ∀ n M, ((𝒳₂.F n).obj M).V →+ ((underlyingModuleFunctor (OE E) ⋙ Z.Pk₂.𝒟.F n).obj M).V
  f : PowerSeries (OE E) →ₐ[ℤ_[l]] PS E 2
  aug : PS E 2 →ₐ[OE E] OE E
  𝔞 : MonoidActionMatrices (PowerSeries (OE E)) F.Pt.Δ (F.Lc.MonomialExponent (2 * Rank.r)) (PowerSeries.C F.ϖ) LocalDataAtPrime.deg Z.C
  Mt : ProfiniteCoefficientModule (PS E 2) F.Pt.Δ
  M : ProfiniteCoefficientModule (PS E 2) F.PG.Δ
  ε : IxU Rank.r → ℤ_[l]ˣ
  c₀ : (OE E)ˣ
section
variable {Z} {o : F.Lc.V → Bool} [IsLocalRing (PS E 2)] (Φ : PowerSeriesCellFamily Z o)
abbrev PowerSeriesCellFamily.ρw := monomialSubstitution₂ Φ.𝒳₂ (fun a => algebraMap ℤ_[l] (PS E 2) (Φ.ε a)) (monomialImages F.v₀ o)
def PowerSeriesCellFamily.ρ₀ (_Φ : PowerSeriesCellFamily Z o) : (∀ n, MvPolynomial (IxU Rank.r) (TensorExtensionRing (OE E) (PS E 2) (F.𝒬t.WeylInvariantLevelRing F.I n))) →+*
    ∀ n, MvPolynomial (IxU Rank.r) (TensorExtensionRing (OE E) (PS E 2) (F.𝒬₂.WeylInvariantLevelRing F.I n)) :=
  piMvPolynomialMap _ fun n => (Algebra.TensorProduct.map (Z.ρW n) (AlgHom.id (OE E) (PS E 2))).toRingHom
def PowerSeriesCellFamily.pointOnFirstRing := Z.ζ.comp (piPolynomialAugmentation (fun n => F.𝒬₂.WeylInvariantLevelRing F.I n) (IxG F.Lc.V Rank.r) Φ.aug)
def PowerSeriesCellFamily.pointOnSecondRing := Φ.pointOnFirstRing.comp (RingHom.pi fun n => (Φ.ρw n).comp (Pi.evalRingHom _ n))
def PowerSeriesCellFamily.pointOnThirdRing := Φ.pointOnSecondRing.comp Φ.ρ₀
def PowerSeriesCellFamily.ut : OE E := F.ϖ ^ Z.h * (algebraMap ℤ_[l] (OE E) (Φ.ε (.inl ())) * (Z.u₀ * Φ.c₀ : (OE E)ˣ))
def PowerSeriesCellFamily.uB : PS E 2 := MvPowerSeries.C Φ.ut * (1 + MvPowerSeries.X 1)
abbrev PowerSeriesCellFamily.SiegelParabolicTower := (Φ.𝒳₂.inf F.Gl.π).tw (F.Pt.comapGlobalGroup (siegel L).subtype) Φ.Mt
structure PowerSeriesCellFamily.Ok : Prop where
  cl : o F.v₀ = true
  ext : IsExt Z.Pkt.𝒟 Φ.𝒳t Φ.et ∧ (∀ n X, Function.Bijective (Φ.et n X)) ∧ Φ.𝒳t.I = maximalIdeal _
  ex₂ : IsExt Z.Pk₂.𝒟 Φ.𝒳₂ Φ.e₂ ∧ (∀ n X, Function.Bijective (Φ.e₂ n X)) ∧ Φ.𝒳₂.I = maximalIdeal _
  x0 : IsFirstVariableInclusion (Φ.f : PowerSeries (OE E) →+* PS E 2)
  aug : ∀ x, Φ.aug x = MvPowerSeries.constantCoeff x
  pts : LocalDataAtPrime.Pts (wtU F.Lc.pl o Z.β Rank.r) (wtU F.Lc.pl o Z.η 0) Φ.𝔞
  mt : IsMono Φ.𝔞 (Φ.f : PowerSeries (OE E) →+* PS E 2) Set.univ Φ.Mt
  mg : IsMono Z.𝔟 (Φ.f : PowerSeries (OE E) →+* PS E 2) Set.univ Φ.M
  eps : ∀ a, ∃ r : ℕ, ((Φ.ε a : ℤ_[l]) : ℚ_[l]) * ∏ v ∈ Finset.univ.filter (fun v => o v),
    Algebra.norm ℚ_[l] (F.Lc.ϖ v : F.Lc.K v) ^ ((Rank.r : ℤ) * ∑ i, (exU F.v₀ a v (posB Rank.r false i) - exU F.v₀ a v (posB Rank.r true i))) =
      (l : ℚ_[l]) ^ r
  cen : Z.ζ (fun _ => MvPolynomial.monomial (centralExponent Rank.r o) 1) = (Φ.c₀ : OE E)
end
end
end Classicality
end
end
section

open ChangeOfWeight Filter CategoryTheory NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation
open ArithmeticGroupCohomology (GLa GLq)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq siegel)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ} {F : UnitaryHeckeFrame l E L q U}
  (Z : TwistedFamilyData F)
structure ZigzagFinitenessBounds : Prop where
  g0 : FinAll (Y := GLLines L Rank.r) Z.Pk₂.𝒟 F.PG IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp (AutomorphicCohomology.middleDegree L - 1)
  gc : ∃ D, FinAll Z.Pk₂.𝒟 F.PG IntegralDuality.InvariantDownwardFamily.all (bdG L Rank.r) D ∧ FinAll Z.Pk₂.𝒟 F.PG (bdG L Rank.r) IntegralDuality.InvariantDownwardFamily.emp D
  un : ∃ ν : GLq L Rank.r →* Multiplicative (Fin (Fintype.card (AutomorphicRepresentationsGL.CP L) - 1) → ℤ), Function.Surjective ν ∧
    FinAll (Y := GLLines L Rank.r) (Z.Pk₂.𝒟.sub ν.ker) (F.PG.sub ν.ker) IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp (AutomorphicCohomology.middleDegree L - 1)
  uu : ∃ D, FinAll (Y := UnitaryLines L) Z.Pkt.𝒟 F.Pt IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp D ∧ FinAll Z.Pkt.𝒟 F.Pt IntegralDuality.InvariantDownwardFamily.all (bdU L) D
  zig : SiegelZigzag₂ (siegel L).subtype Z.Pkt.𝒟 (Z.Pk₂.𝒟.inf F.Gl.π) (fun n => (Z.ρW n : F.𝒬t.WeylInvariantLevelRing F.I n →+* F.𝒬₂.WeylInvariantLevelRing F.I n)) F.Pt (bdP F.Gl.π)
  cellCondition : ∀ o, o F.v₀ = true → CeS F.Lc Rank.r (AutomorphicCohomology.middleDegree L) F.Gl.π F.Gl.s F.Gl.ιP (F.Pt.comapGlobalGroup (siegel L).subtype) F.PG (exU F.v₀) (.inl ()) o
    (monomialImages F.v₀ o)
  dim : Fintype.card (AutomorphicRepresentationsGL.CP L) = ∑ v, F.Lc.d v
def KillsOutsideMiddleDegree (g : ∀ n, F.𝒬t.WeylInvariantLevelRing F.I n) : Prop := (∀ j < AutomorphicCohomology.middleDegree L, KillsAllFiniteCohomology (Y := UnitaryLines L) Z.Pkt.𝒟 F.Pt IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp j g) ∧
  (∀ j > AutomorphicCohomology.middleDegree L, KillsAllFiniteCohomology Z.Pkt.𝒟 F.Pt IntegralDuality.InvariantDownwardFamily.all (bdU L) j g) ∧ Z.ζ (cR _ fun n => Z.ρW n (g n)) ≠ 0
variable [IsLocalRing (PS E 2)]
def CentralElementsPrescribedLimits : Prop := ∀ o (Φ : PowerSeriesCellFamily Z o) (ζ : F.Lc.V → ℤ_[l]ˣ), Φ.Ok → ∃ (γ : ℕ → GLq L Rank.r) (c : _) (z : ∀ v : F.Lc.dbl.V, (F.Lc.dbl.K v)ˣ),
  (∀ v, (z (v, false)).val = algebraMap ℚ_[l] (F.Lc.K v) (ζ v : ℤ_[l]) ∧ z (v, true) = 1) ∧ ScLim U (fun n => F.PG.ι (γ n)) z ∧
    CentralAdjointLimitData l (GLLines L Rank.r) Φ.𝒳₂ F.PG γ c
variable {Z} in
abbrev PowerSeriesCellFamily.θU {o : F.Lc.V → Bool} (Φ : PowerSeriesCellFamily Z o) := Φ.𝒳t.th (Sum.inl () : IxU Rank.r) Φ.uB
variable {Z} in
abbrev PowerSeriesCellFamily.θP {o : F.Lc.V → Bool} (Φ : PowerSeriesCellFamily Z o) := Φ.𝒳₂.th (Sum.inl () : IxU Rank.r) Φ.uB
def SiegelStratumTorsion₂ : Prop := ∀ o (Φ : PowerSeriesCellFamily Z o), Φ.Ok → ∀ j (x : ((Φ.SiegelParabolicTower.cy IntegralDuality.InvariantDownwardFamily.all (bdP F.Gl.π)).cone Φ.θP).L U j),
  ∃ b, Φ.pointOnThirdRing b ≠ 0 ∧ ∃ i : ℕ, Φ.ρ₀ (b * Φ.𝒳t.al (IxU Rank.r) (MvPowerSeries.X 0) ^ i) • x = 0
def HBd : Prop := ∃ (c : ∀ n, F.𝒬₂.WeylInvariantLevelRing F.I n), Z.ζ (cR _ c) ≠ 0 ∧ ∀ j, KillsAllFiniteCohomology Z.Pk₂.𝒟 F.PG (bdG L Rank.r) IntegralDuality.InvariantDownwardFamily.emp j c
variable {Z} in
def PowerSeriesCellFamily.Out {o : F.Lc.V → Bool} (Φ : PowerSeriesCellFamily Z o) : Prop :=
  let s : PS E 2 := MvPowerSeries.X 0
  (∀ k : ℕ, 0 < k → IsFiniteUpToPower (Φ.𝒳t.al (IxU Rank.r)) l (((Φ.𝒳t.cy (Y := UnitaryLines L) F.Pt IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp (filteredQuotientSMul Φ.Mt (s - (l : PS E 2) ^ k))).cone Φ.θU).L U
    (AutomorphicCohomology.middleDegree L + 1))) ∧
  ∃ 𝔮 : Ideal (∀ n, MvPolynomial (IxU Rank.r) (TensorExtensionRing (OE E) (PS E 2) (F.𝒬t.WeylInvariantLevelRing F.I n))), 𝔮.IsPrime ∧ 𝔮 ≤ RingHom.ker Φ.pointOnThirdRing ∧
    Φ.𝒳t.al (IxU Rank.r) s ∉ 𝔮 ∧ ((Ideal.Quotient.mk 𝔮).comp (Φ.𝒳t.al (IxU Rank.r))).Finite ∧
    ∀ᶠ k in atTop, ∀ y : Ideal (∀ n, MvPolynomial (IxU Rank.r) (TensorExtensionRing (OE E) (PS E 2) (F.𝒬t.WeylInvariantLevelRing F.I n))), y.IsPrime → 𝔮 ≤ y →
      (l : ∀ n, MvPolynomial (IxU Rank.r) (TensorExtensionRing (OE E) (PS E 2) (F.𝒬t.WeylInvariantLevelRing F.I n))) ∉ y → Φ.𝒳t.al (IxU Rank.r) (s - (l : PS E 2) ^ k) ∈ y →
      ¬ ZeroAt y (LinearMap.range (((Φ.𝒳t.int F.Pt (bdU L) (filteredQuotientSMul Φ.Mt (s - (l : PS E 2) ^ k))).cone Φ.θU).lm U (AutomorphicCohomology.middleDegree L + 1)))
def HMod : Prop := ∀ o : F.Lc.V → Bool, ∃ 𝔞 : MonoidActionMatrices (PowerSeries (OE E)) (F.Lc.IwahoriDominantMonoid (2 * Rank.r)) (F.Lc.MonomialExponent (2 * Rank.r)) (PowerSeries.C F.ϖ) LocalDataAtPrime.deg Z.C,
  LocalDataAtPrime.Pts (wtU F.Lc.pl o Z.β Rank.r) (wtU F.Lc.pl o Z.η 0) 𝔞
namespace T
omit [Rank] in
def AllF (Φ : ∀ [Rank] (l : ℕ) [Fact l.Prime] (E : Cf l) (L : Fld) [NumberField L] [IsCMField L] (q : ℕ) (U : Ultrafilter ℕ)
    [IsDiscreteValuationRing (OE E)] [IsLocalRing (PS E 2)] (F : UnitaryHeckeFrame l E L q U), TwistedFamilyData F → Prop) : Prop :=
  ∀ [Rank] (l : ℕ) [Fact l.Prime] (E : Cf l) (L : Fld) [NumberField L] [IsCMField L] (q : ℕ) (U : Ultrafilter ℕ)
    [IsDiscreteValuationRing (OE E)] [IsLocalRing (PS E 2)] (F : UnitaryHeckeFrame l E L q U) (Z : TwistedFamilyData F), F.Ok → Z.Ok → Φ l E L q U F Z
omit [Rank] in
def AutomorphicCellExistence : Prop := AllF fun l _ E L _ _ q U _ _ F Z => ZigzagFinitenessBounds Z → (∃ g, KillsOutsideMiddleDegree Z g) → CentralElementsPrescribedLimits Z → SiegelStratumTorsion₂ Z → HBd Z → HMod Z →
  ∃ (o : F.Lc.V → Bool) (Φ : PowerSeriesCellFamily Z o), Φ.Ok ∧ Φ.Out
omit [Rank] in
def ZMidOf : Prop := GeneralLinearDegreeWindow → UnitaryGroupPart → SiegelStratumAtPrime → ConcreteClassicalityStatement → SiegelDataOfZigzag → ZigzagExtendsBase → SiegelStratumInflation → ExtEx → ExtExB → TowerBaseRingChange → BrF → MonomialModuleProperties → LocalIwahoriFactorisation → PtsId → Coef →
  TwMaps → TwOf → TowerLongExactSequence → TwLaw → AutomorphicCellExistence
omit [Rank] in
def UpB : Prop := AllF fun l _ E L _ _ q U _ _ F Z => ZigzagFinitenessBounds Z
omit [Rank] in
def CenEx : Prop := AllF fun l _ E L _ _ q U _ _ F Z => ∀ E₀ : Fld, UnitarySimilitudeShimura.Base L E₀ → CentralElementsPrescribedLimits Z
end T
end Classicality
end
end
