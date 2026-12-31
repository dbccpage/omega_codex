import Gln.Reciprocity.RegularWeight.Families.SiegelStratum.TwistedDatum
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.AdditiveEquivalences
import Gln.Reciprocity.RegularWeight.Families.SiegelStratum.CentralTorusElements
import Gln.Reciprocity.RegularWeight.Families.CoefficientRings.MatrixDivisibility
section

open ChangeOfWeight Filter CategoryTheory NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation
open ArithmeticGroupCohomology (GLa GLq)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq siegel)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace InflationLemmas

theorem sees_of {A Γ Δ : Type} [CommRing A] [Group Γ] [Monoid Δ] {U : Ultrafilter ℕ} {R : ℕ → Type} [∀ n, CommRing (R n)]
    (𝒳 : PrimeToPFunctor A Γ U R) (M : ProfiniteCoefficientModule A Δ) (h : IsTopologicallyNilpotentOn 𝒳.I M) : 𝒳.Sees M := fun i => by
  obtain ⟨k, hk⟩ := h i
  exact ⟨k, fun x hx v => hk (Submodule.smul_mem_smul hx Submodule.mem_top)⟩

theorem core (ps : T.SiegelStratumAtPrime) (cf : T.Coef) (tm : T.TwMaps) (tl : T.TowerLongExactSequence) (tlaw : T.TwLaw)
    {B Γ Γ' 𝒢t 𝒢 σt σ Y Y' K : Type} [CommRing B] [Group Γ] [Group Γ'] [Group 𝒢t] [Group 𝒢] [MulAction Γ Y'] [MulAction Γ' Y]
    [Field K] {U : Ultrafilter ℕ} {R : ℕ → Type} [∀ n, CommRing (R n)] (𝒳 : PrimeToPFunctor B Γ' U R) (𝒴 : PrimeToPFunctor B Γ U R) (Pt : HeckeMonoidDatum Γ 𝒢t σt)
    (PG : HeckeMonoidDatum Γ' 𝒢 σ) (Mt : ProfiniteCoefficientModule B Pt.Δ) (M : ProfiniteCoefficientModule B PG.Δ) (ℬ' : IntegralDuality.InvariantDownwardFamily Γ Y') (ℬ : IntegralDuality.InvariantDownwardFamily Γ' Y) (θ : ∀ n, MvPolynomial σt (R n))
    (ρ : ∀ n, MvPolynomial σt (R n) →+* MvPolynomial σ (R n)) (hρ : ∀ n r, ρ n (MvPolynomial.C r) = MvPolynomial.C r)
    (b c : ∀ n, R n) (ζ : (∀ n, MvPolynomial σ (R n)) →+* K) (k q : ℕ) (hMt : 𝒴.Sees Mt) (hM : 𝒳.Sees M)
    (f₁ : ∃ D, FinAll 𝒴 Pt IntegralDuality.InvariantDownwardFamily.all ℬ' D) (f₂ : ∃ D, FinAll (Y := Y') 𝒴 Pt IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp D)
    (f₃ : ∃ D, FinAll 𝒴 Pt ℬ' IntegralDuality.InvariantDownwardFamily.emp D)
    (r₁ : ConeIsogenousShift U θ (cR σt b) ((𝒴.tw Pt Mt).cy (Y := Y') IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp) (((𝒳.tw PG M).cy (Y := Y) IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp).res ρ) k)
    (r₂ : ConeIsogenousShift U θ (cR σt b) ((𝒴.tw Pt Mt).cy ℬ' IntegralDuality.InvariantDownwardFamily.emp) (((𝒳.tw PG M).cy ℬ IntegralDuality.InvariantDownwardFamily.emp).res ρ) k)
    (nz : ¬ ZeroAt (RingHom.ker ζ) ((((𝒳.tw PG M).cy (Y := Y) IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp).cone fun n => ρ n (θ n)).L U q))
    (hb : cR σ b ∉ RingHom.ker ζ) (hc : ζ (cR σ c) ≠ 0) (hk : ∀ j, KillsAllFiniteCohomology 𝒳 PG ℬ IntegralDuality.InvariantDownwardFamily.emp j c) (N : ℕ) (hN : q + k = N)
    (ζ' : (∀ n, MvPolynomial σt (R n)) →+* K) (hζ : ζ' = ζ.comp (RingHom.pi fun n => (ρ n).comp (Pi.evalRingHom _ n))) :
    ¬ ZeroAt (RingHom.ker ζ')
      ((((𝒴.tw Pt Mt).cy (Y := Y') IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp).cone θ).L U N) ∧
    ZeroAt (RingHom.ker ζ')
      ((((𝒴.tw Pt Mt).cy (Y := Y') IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp).cone θ).L U N ⧸ LinearMap.range ((((𝒴.tw Pt Mt).rel (𝒜 := IntegralDuality.InvariantDownwardFamily.all) (ℬ := ℬ')
      (𝒜' := IntegralDuality.InvariantDownwardFamily.all) (ℬ' := IntegralDuality.InvariantDownwardFamily.emp) (fun _ x => x) fun _ _ x => False.elim x).cone θ).lm U N)) := by
  subst hN hζ
  have : (RingHom.ker ζ).IsPrime := RingHom.ker_isPrime ζ
  have hcr : ∀ x : ∀ n, R n, (fun n => ρ n (cR σt x n) : ∀ n, MvPolynomial σ (R n)) = cR σ x := fun x => funext fun n => hρ n _
  obtain ⟨D₁, f₁⟩ := f₁
  obtain ⟨D₂, f₂⟩ := f₂
  obtain ⟨D₃, f₃⟩ := f₃
  rw [← RingHom.comap_ker]
  refine ps tm tl tlaw _ U _ ρ Γ Y' (𝒴.tw Pt Mt) ℬ' _ _ θ (cR σt b) k q (RingHom.ker ζ) (by rw [hcr]; exact hb)
    ((tm _ _ _ _ Y' U R 𝒴 Pt IntegralDuality.InvariantDownwardFamily.all ℬ').1 Mt hMt).2.2.1
    ((cf _ _ _ _ Y' U R 𝒴 Pt _ _).2.2.2 _ f₁ Mt hMt).1 ((cf _ _ _ _ Y' U R 𝒴 Pt _ _).2.2.2 _ f₂ Mt hMt).1
    ((cf _ _ _ _ Y' U R 𝒴 Pt _ _).2.2.2 _ f₃ Mt hMt).1 r₁ r₂ nz fun j => ?_
  obtain ⟨-, -, -, hL, hC, -⟩ := tlaw (fun n => MvPolynomial σ (R n)) U
  obtain ⟨-, -, -, -, -, h0, h1, -⟩ := hC ((𝒳.tw PG M).cy ℬ IntegralDuality.InvariantDownwardFamily.emp) fun n => ρ n (θ n)
  cases j with
  | zero => exact ⟨cR σt c, by rw [hcr]; exact hc, by rw [hcr]; exact hL _ _ _ (h0 _ (hk 0 M hM))⟩
  | succ j =>
    have e : cR σ (c * c) = cR σ c * cR σ c := funext fun n => map_mul _ _ _
    refine ⟨cR σt (c * c), ?_, ?_⟩
    · rw [hcr, e, RingHom.mem_ker, map_mul]; exact mul_ne_zero hc hc
    · rw [hcr, e]; exact hL _ _ _ (h1 j _ _ (hk j M hM) (hk (j + 1) M hM))

theorem eps_uniq {p : ℕ} [Fact p.Prime] (x y : ℤ_[p]ˣ) (N : ℚ_[p]) (r s : ℕ) (hx : ((x : ℤ_[p]) : ℚ_[p]) * N = (p : ℚ_[p]) ^ r)
    (hy : ((y : ℤ_[p]) : ℚ_[p]) * N = (p : ℚ_[p]) ^ s) : x = y := by
  have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have nx : ‖((x : ℤ_[p]) : ℚ_[p])‖ = 1 := PadicInt.isUnit_iff.1 x.isUnit
  have ny : ‖((y : ℤ_[p]) : ℚ_[p])‖ = 1 := PadicInt.isUnit_iff.1 y.isUnit
  have h1 := congrArg norm hx
  have h2 := congrArg norm hy
  rw [norm_mul, norm_pow] at h1 h2
  rw [nx] at h1
  rw [ny, h1] at h2
  have hrs : r = s := pow_right_injective₀ (norm_pos_iff.2 hp) (ne_of_lt Padic.norm_p_lt_one) h2
  subst hrs
  have hN : N ≠ 0 := fun h => by rw [h, mul_zero] at hx; exact pow_ne_zero r hp hx.symm
  exact Units.ext (Subtype.ext (mul_right_cancel₀ hN (hx.trans hy.symm)))

section
variable {V Emb : Type} {m : ℕ} (pl : Emb → V) (o : V → Bool) (β : Emb × Bool → Fin m → ℤ) (sh : ℤ) (e : Emb)
theorem unitaryWeight_position (b : Bool) (i : Fin m) : wtU pl o β sh e (cellBlockPosition m (o (pl e)) b i) =
    β (e, b) i + if o (pl e) then (if b then -sh else sh) else 0 := by
  have hi := i.2
  cases h : o (pl e) <;> cases b <;> simp [wtU, cellBlockPosition, posB, h, sub_eq_add_neg]
end
theorem generalLinearWeight_unitaryWeight {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E] (L : LocalDataAtPrime p O E) {m : ℕ}
    (o : L.V → Bool) (β : L.dbl.Emb → Fin m → ℤ) (sh : ℤ) : wtG o (wtU L.pl o β sh) sh = β := by
  funext e i
  obtain ⟨e, b⟩ := e
  show wtU L.pl o β sh e (cellBlockPosition m (o (L.pl e)) b i) + (if o (L.pl e) then (if b then sh else -sh) else 0) = _
  rw [unitaryWeight_position]
  cases o (L.pl e) <;> cases b <;> simp

section
variable {O : Type} [CommRing O] {h : ℕ} {f : PowerSeries O →+* MvPowerSeries (Fin (h + 1)) O} (hf : IsFirstVariableInclusion f)
include hf
theorem x0_C (a : O) : f (PowerSeries.C a) = MvPowerSeries.C a := by
  ext d
  rw [hf, MvPowerSeries.coeff_C, PowerSeries.coeff_C]
  by_cases hd : d = 0
  · subst hd; simp
  · rw [if_neg hd]
    split_ifs with h1 h2
    · exact absurd (by rw [h1, h2]; simp) hd
    · rfl
    · rfl
theorem x0_X : MvPowerSeries.constantCoeff (f PowerSeries.X) = 0 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hf]; simp
end

section
variable [Rank] {L : Fld} [NumberField L] [IsCMField L] (π : siegel L →* GLq L Rank.r) (s : GLq L Rank.r →* siegel L)
  (hs : ∀ g, π (s g) = g)
include hs
theorem infl₁ : Infl π s IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp (IntegralDuality.InvariantDownwardFamily.all (Y := GLLines L Rank.r)) IntegralDuality.InvariantDownwardFamily.emp (Y' := SiegelLinesAndSubspaces π) :=
  ⟨hs, Equiv.refl _, fun _ _ => rfl, fun _ => Iff.rfl, fun _ => Iff.rfl⟩
theorem bd_iff (A : Set (SiegelLinesAndSubspaces π)) : (bdP π).mem A ↔ (bdG L Rank.r).mem ((show SiegelLinesAndSubspaces π ≃ GLLines L Rank.r from Equiv.refl _) '' A) := by
  have : ((show SiegelLinesAndSubspaces π ≃ GLLines L Rank.r from Equiv.refl _) '' A : Set (GLLines L Rank.r)) = A := Set.image_id A
  rw [this]; exact Iff.rfl
theorem infl₂ : Infl π s IntegralDuality.InvariantDownwardFamily.all (bdP π) IntegralDuality.InvariantDownwardFamily.all (bdG L Rank.r) :=
  ⟨hs, Equiv.refl _, fun _ _ => rfl, fun _ => Iff.rfl, bd_iff π s hs⟩
theorem infl₃ : Infl π s (bdP π) IntegralDuality.InvariantDownwardFamily.emp (bdG L Rank.r) IntegralDuality.InvariantDownwardFamily.emp :=
  ⟨hs, Equiv.refl _, fun _ _ => rfl, bd_iff π s hs, fun _ => Iff.rfl⟩
end
end InflationLemmas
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
namespace FamilyNonvanishingStatements
open T
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ} {F : UnitaryHeckeFrame l E L q U}
  {Z : TwistedFamilyData F} [IsLocalRing (PS E 2)]
def SiegelStratumNonvanishing {o : F.Lc.V → Bool} (Φ : PowerSeriesCellFamily Z o) : Prop :=
  ¬ ZeroAt (RingHom.ker Φ.pointOnSecondRing) (((Φ.SiegelParabolicTower.cy IntegralDuality.InvariantDownwardFamily.all (IntegralDuality.InvariantDownwardFamily.emp : IntegralDuality.InvariantDownwardFamily _ (SiegelLinesAndSubspaces F.Gl.π))).cone Φ.θP).L U (AutomorphicCohomology.middleDegree L + 1)) ∧
  ZeroAt (RingHom.ker Φ.pointOnSecondRing) (((Φ.SiegelParabolicTower.cy IntegralDuality.InvariantDownwardFamily.all (IntegralDuality.InvariantDownwardFamily.emp : IntegralDuality.InvariantDownwardFamily _ (SiegelLinesAndSubspaces F.Gl.π))).cone Φ.θP).L U (AutomorphicCohomology.middleDegree L + 1) ⧸
    LinearMap.range (((Φ.SiegelParabolicTower.rel (𝒜 := IntegralDuality.InvariantDownwardFamily.all) (ℬ := bdP F.Gl.π) (𝒜' := IntegralDuality.InvariantDownwardFamily.all) (ℬ' := IntegralDuality.InvariantDownwardFamily.emp) (fun _ x => x)
      fun _ _ x => False.elim x).cone Φ.θP).lm U (AutomorphicCohomology.middleDegree L + 1)))
omit [Rank] in
def FamilySiegelNonvanishing : Prop := GeneralLinearDegreeWindow → SiegelStratumAtPrime → ConcreteClassicalityStatement → ExtExB → TowerBaseRingChange → BrF → MonomialModuleProperties → LocalIwahoriFactorisation → PtsId → Coef → TwMaps → TwOf → TowerLongExactSequence → TwLaw →
  AllF fun l _ E L _ _ q U _ _ F Z => ZigzagFinitenessBounds Z → CentralElementsPrescribedLimits Z → HBd Z → HMod Z → ∃ (o : F.Lc.V → Bool) (Φ : PowerSeriesCellFamily Z o), Φ.Ok ∧ SiegelStratumNonvanishing Φ
omit [Rank] in
def SiegelToInteriorPrime : Prop := UnitaryGroupPart → ConcreteClassicalityStatement → Coef → SiegelDataOfZigzag → ZigzagExtendsBase → SiegelStratumInflation → ExtEx → ExtExB → TowerBaseRingChange → BrF → TwMaps → TwOf → TowerLongExactSequence → TwLaw →
  AllF fun l _ E L _ _ q U _ _ F Z => ZigzagFinitenessBounds Z → (∃ g, KillsOutsideMiddleDegree Z g) → SiegelStratumTorsion₂ Z → ∀ (o : F.Lc.V → Bool) (Φ : PowerSeriesCellFamily Z o), Φ.Ok → SiegelStratumNonvanishing Φ → Φ.Out
omit [Rank] in
theorem middleDegree_of_family_of_interiorPrime (hF : FamilySiegelNonvanishing) (hO : SiegelToInteriorPrime) : ZMidOf := by
  intro gs us ps ceb sa ze st ee eeb bce brf ma liw pid cf tm tof tl tlaw Rk l _ E L _ _ q U _ _ F Z hF' hZ hB hV hC hT hBd hM
  obtain ⟨o, Φ, hΦ, hP⟩ := hF gs ps ceb eeb bce brf ma liw pid cf tm tof tl tlaw l E L q U F Z hF' hZ hB hC hBd hM
  exact ⟨o, Φ, hΦ, hO us ceb cf sa ze st ee eeb bce brf tm tof tl tlaw l E L q U F Z hF' hZ hB hV hT o Φ hΦ hP⟩
def GeneralLinearConeNonvanishing {o : F.Lc.V → Bool} (Φ : PowerSeriesCellFamily Z o) (j : ℕ) : Prop :=
  ¬ ZeroAt (RingHom.ker Φ.pointOnFirstRing) (((Φ.𝒳₂.cy (Y := GLLines L Rank.r) F.PG IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp Φ.M).cone (fun n => Φ.ρw n (Φ.θP n))).L U j)
def shK (o : F.Lc.V → Bool) : ℕ := Rank.r ^ 2 * ∑ v ∈ Finset.univ.filter (fun v => o v), F.Lc.d v
omit [Rank] in
def CellFamilyNonvanishing : Prop := GeneralLinearDegreeWindow → ConcreteClassicalityStatement → ExtExB → TowerBaseRingChange → MonomialModuleProperties → LocalIwahoriFactorisation → PtsId → Coef → TwLaw →
  AllF fun l _ E L _ _ q U _ _ F Z => ZigzagFinitenessBounds Z → CentralElementsPrescribedLimits Z → HMod Z →
    ∃ (o : F.Lc.V → Bool) (Φ : PowerSeriesCellFamily Z o) (j : ℕ), Φ.Ok ∧ 0 < shK (F := F) o ∧ j + shK (F := F) o = AutomorphicCohomology.middleDegree L + 1 ∧ GeneralLinearConeNonvanishing Φ j
omit [Rank] in
def TransportToSiegelStratum : Prop := SiegelStratumAtPrime → ConcreteClassicalityStatement → MonomialModuleProperties → LocalIwahoriFactorisation → ExtExB → TowerBaseRingChange → BrF → Coef → TwMaps → TwOf → TowerLongExactSequence → TwLaw →
  AllF fun l _ E L _ _ q U _ _ F Z => ZigzagFinitenessBounds Z → CentralElementsPrescribedLimits Z → HBd Z → ∀ (o : F.Lc.V → Bool) (Φ : PowerSeriesCellFamily Z o) (j : ℕ), Φ.Ok →
    j + shK (F := F) o = AutomorphicCohomology.middleDegree L + 1 → GeneralLinearConeNonvanishing Φ j → SiegelStratumNonvanishing Φ
omit [Rank] in
theorem familySiegelNonvanishing_of_cell_of_transport (hG : CellFamilyNonvanishing) (hP : TransportToSiegelStratum) : FamilySiegelNonvanishing := by
  intro gs ps ceb eeb bce brf ma liw pid cf tm tof tl tlaw Rk l _ E L _ _ q U _ _ F Z hF' hZ hB hC hBd hM
  obtain ⟨o, Φ, j, hΦ, -, hj, hg⟩ := hG gs ceb eeb bce ma liw pid cf tlaw l E L q U F Z hF' hZ hB hC hM
  exact ⟨o, Φ, hΦ, hP ps ceb ma liw eeb bce brf cf tm tof tl tlaw l E L q U F Z hF' hZ hB hC hBd o Φ j hΦ hj hg⟩
omit [Rank] in
theorem middleDegree_of_cell_of_transport_of_interiorPrime (hG : CellFamilyNonvanishing) (hP : TransportToSiegelStratum) (hO : SiegelToInteriorPrime) : ZMidOf := middleDegree_of_family_of_interiorPrime (familySiegelNonvanishing_of_cell_of_transport hG hP) hO
end FamilyNonvanishingStatements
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
namespace DegreeGapShift
open InflationLemmas
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ} {F : UnitaryHeckeFrame l E L q U}
  {Z : TwistedFamilyData F} [IsLocalRing (PS E 2)] [IsDiscreteValuationRing (OE E)] {o : F.Lc.V → Bool} {Φ : PowerSeriesCellFamily Z o}

theorem gap (hZ : Z.Ok) (e : F.Lc.Emb) (i j : Fin Rank.r) :
    wtU F.Lc.pl o Z.β Rank.r e (cellBlockPosition Rank.r (o (F.Lc.pl e)) false i) + (Z.h + 1 : ℕ) + Rank.r ^ 2 <
      wtU F.Lc.pl o Z.β Rank.r e (cellBlockPosition Rank.r (o (F.Lc.pl e)) true j) := by
  rw [unitaryWeight_position, unitaryWeight_position]
  have := hZ.gap e i j
  have h0 : (0 : ℤ) ≤ Rank.r := Nat.cast_nonneg _
  cases o (F.Lc.pl e) <;> simp <;> linarith

theorem sh_eq (hF : F.Ok) : Rank.r ^ 2 * ∑ v ∈ Finset.univ.filter (fun v => o v), F.Lc.d v = FamilyNonvanishingStatements.shK (F := F) o := rfl

theorem exists_familyScalar_eq_pow_mul_unit (hΦ : Φ.Ok) (hu : IsUnit (1 + MvPowerSeries.X 1 : PS E 2)) :
    ∃ u : (PS E 2)ˣ, Φ.uB = Φ.f (PowerSeries.C F.ϖ) ^ Z.h * u := by
  have h1 : IsUnit (algebraMap ℤ_[l] (OE E) (Φ.ε (.inl ())) * (Z.u₀ * Φ.c₀ : (OE E)ˣ)) :=
    ((Φ.ε _).isUnit.map _).mul (Units.isUnit _)
  obtain ⟨u, hu'⟩ := (h1.map (MvPowerSeries.C (σ := Fin 2) (R := OE E))).mul hu
  refine ⟨u, ?_⟩
  have : Φ.f (PowerSeries.C F.ϖ) = MvPowerSeries.C F.ϖ := x0_C hΦ.x0 _
  rw [this, hu', PowerSeriesCellFamily.uB, PowerSeriesCellFamily.ut, map_mul, map_pow, mul_assoc]

theorem cA_f_X_mem_ker_zG (hZ : Z.Ok) (hΦ : Φ.Ok) : Φ.𝒳₂.cA _ (Φ.f PowerSeries.X) ∈ RingHom.ker Φ.pointOnFirstRing := by
  show Z.ζ (piPolynomialAugmentation _ _ Φ.aug (Φ.𝒳₂.al _ (Φ.f PowerSeries.X))) = 0
  rw [AugmentationExtension.polyAugmentation_scalar hΦ.ex₂.1, hZ.con, hΦ.aug]
  have : MvPowerSeries.constantCoeff (Φ.f PowerSeries.X) = 0 := x0_X hΦ.x0
  rw [this]; rfl

theorem zG_cR_inl_eq_zeta (c : ∀ n, F.𝒬₂.WeylInvariantLevelRing F.I n) :
    Φ.pointOnFirstRing (cR _ fun n => TensorExtensionRing.inl (OE E) (PS E 2) (F.𝒬₂.WeylInvariantLevelRing F.I n) (c n)) = Z.ζ (cR _ c) := by
  refine congrArg Z.ζ (funext fun n => ?_)
  show MvPolynomial.map (TensorExtensionRing.aug _ Φ.aug) (MvPolynomial.C _) = MvPolynomial.C _
  rw [MvPolynomial.map_C, AugmentationExtension.aug_inl]
theorem fin (ps : T.SiegelStratumAtPrime) (cf : T.Coef) (tm : T.TwMaps) (tl : T.TowerLongExactSequence) (tlaw : T.TwLaw) (b c : ∀ n, TensorExtensionRing (OE E) (PS E 2) (F.𝒬₂.WeylInvariantLevelRing F.I n))
    (k j : ℕ) (hj : j + k = AutomorphicCohomology.middleDegree L + 1) (nMt : IsTopologicallyNilpotentOn Φ.𝒳₂.I Φ.Mt) (nM : IsTopologicallyNilpotentOn Φ.𝒳₂.I Φ.M)
    (f₁ : ∃ D, FinAll (Φ.𝒳₂.inf F.Gl.π) (F.Pt.comapGlobalGroup (siegel L).subtype) IntegralDuality.InvariantDownwardFamily.all (bdP F.Gl.π) D)
    (f₂ : ∃ D, FinAll (Y := SiegelLinesAndSubspaces F.Gl.π) (Φ.𝒳₂.inf F.Gl.π) (F.Pt.comapGlobalGroup (siegel L).subtype) IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp D)
    (f₃ : ∃ D, FinAll (Φ.𝒳₂.inf F.Gl.π) (F.Pt.comapGlobalGroup (siegel L).subtype) (bdP F.Gl.π) IntegralDuality.InvariantDownwardFamily.emp D)
    (r₁ : ConeIsogenousShift U Φ.θP (cR _ b) (Φ.SiegelParabolicTower.cy (Y := SiegelLinesAndSubspaces F.Gl.π) IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp)
      ((Φ.𝒳₂.cy (Y := GLLines L Rank.r) F.PG IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp Φ.M).res Φ.ρw) k)
    (r₂ : ConeIsogenousShift U Φ.θP (cR _ b) (Φ.SiegelParabolicTower.cy (bdP F.Gl.π) IntegralDuality.InvariantDownwardFamily.emp) ((Φ.𝒳₂.cy F.PG (bdG L Rank.r) IntegralDuality.InvariantDownwardFamily.emp Φ.M).res Φ.ρw) k)
    (hg : FamilyNonvanishingStatements.GeneralLinearConeNonvanishing Φ j) (hb : cR _ b ∉ RingHom.ker Φ.pointOnFirstRing) (hc : Φ.pointOnFirstRing (cR _ c) ≠ 0)
    (hk : ∀ j, KillsAllFiniteCohomology Φ.𝒳₂ F.PG (bdG L Rank.r) IntegralDuality.InvariantDownwardFamily.emp j c) : FamilyNonvanishingStatements.SiegelStratumNonvanishing Φ := by
  have := core ps cf tm tl tlaw Φ.𝒳₂ (Φ.𝒳₂.inf F.Gl.π) (F.Pt.comapGlobalGroup (siegel L).subtype) F.PG Φ.Mt Φ.M (bdP F.Gl.π) (bdG L Rank.r) Φ.θP
    Φ.ρw (fun n r => MvPolynomial.eval₂Hom_C _ _ r) b c Φ.pointOnFirstRing k j (sees_of _ _ nMt) (sees_of _ _ nM) f₁ f₂ f₃ r₁ r₂ hg hb hc hk
    _ hj _ rfl
  refine ⟨this.1, ?_⟩
  convert this.2 using 2
  exact RingHom.ext fun _ => rfl
end DegreeGapShift

open InflationLemmas DegreeGapShift in
theorem pStep_holds (hUF : TwoVariableRingFacts.UFacts) : FamilyNonvanishingStatements.TransportToSiegelStratum := by
  intro ps ceb ma liw eeb bce brf cf tm tof tl tlaw Rk l _ E L _ _ q U _ _ F Z hF hZ hB hC hBd o Φ j hΦ hj hg
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hu, -, hG, -⟩ := hUF l E F.ϖ hF.fd hF.coefficientConditions.irr
  have hf : Φ.f (PowerSeries.C F.ϖ) = MvPowerSeries.C F.ϖ := x0_C hΦ.x0 _
  rw [← hf] at hG
  obtain ⟨u, hu⟩ := exists_familyScalar_eq_pow_mul_unit hΦ hu
  have cellCondition := hB.cellCondition o hΦ.cl
  obtain ⟨ε, ζ, hε, -, -, H⟩ := ceb l (OE E) E F.ϖ F.Lc hF.coefficientConditions Rank.r (AutomorphicCohomology.middleDegree L) _ _ _ _ F.Gl.π F.Gl.s F.Gl.ιP
    (F.Pt.comapGlobalGroup (siegel L).subtype) F.PG (exU F.v₀) (.inl ()) o (monomialImages F.v₀ o) Z.C (wtU F.Lc.pl o Z.β Rank.r) (wtU F.Lc.pl o Z.η 0)
    Φ.𝔞 Z.𝔟 (Z.h + 1) Z.h cellCondition hΦ.pts (by rw [generalLinearWeight_unitaryWeight, generalLinearWeight_unitaryWeight]; exact hZ.pts) (Nat.lt_succ_self _) (gap hZ)
  have eε : ε = Φ.ε := funext fun a => by
    obtain ⟨r, hr⟩ := hε a
    obtain ⟨s, hs⟩ := hΦ.eps a
    exact eps_uniq _ _ _ r s hr hs
  subst eε
  obtain ⟨H1, H2⟩ := H (PS E 2) Φ.f U _ Φ.𝒳₂ u Φ.Mt Φ.M hG hΦ.ex₂.2.2 hΦ.mt hΦ.mg
  obtain ⟨γ, c₁, z, hz, hl, hcz⟩ := hC o Φ ζ hΦ
  obtain ⟨b, H3, H4⟩ := H2 γ c₁ z hz hl
  rw [← hu, sh_eq hF] at H3
  have nM : IsTopologicallyNilpotentOn Φ.𝒳₂.I Φ.M := by
    rw [hΦ.ex₂.2.2]; exact ((ma _ _ _ _ _ _ _ Z.𝔟 _ hG).2.2.1 _ _ hΦ.mg).1
  have nMt : IsTopologicallyNilpotentOn Φ.𝒳₂.I Φ.Mt := by
    rw [hΦ.ex₂.2.2]; exact ((ma _ _ _ _ _ _ _ Φ.𝔞 _ hG).2.2.1 _ _ hΦ.mt).1
  have bc := fun 𝒜 ℬ => bce tlaw (OE E) _ _ _ (GLLines L Rank.r) U _ Z.Pk₂.𝒟 F.PG 𝒜 ℬ (PS E 2) Φ.𝒳₂ Φ.e₂ Φ.M hΦ.ex₂.1 hΦ.ex₂.2.1 nM
  obtain ⟨D, g₂, g₃⟩ := hB.gc
  have g₁' := (bc _ _).1 _ hB.g0
  have g₂' := (bc _ _).1 _ g₂
  have g₃' := (bc _ _).1 _ g₃
  obtain ⟨c, hc, hk⟩ := hBd
  have hp : ((l : ℕ) : ∀ n, MvPolynomial (IxG F.Lc.V Rank.r) (TensorExtensionRing (OE E) (PS E 2) (F.𝒬₂.WeylInvariantLevelRing F.I n))) ∉ RingHom.ker Φ.pointOnFirstRing := by
    rw [RingHom.mem_ker, map_natCast]; exact Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
  have hb := H4 (GLLines L Rank.r) IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp _ _ j hcz (RingHom.ker_isPrime Φ.pointOnFirstRing) (cA_f_X_mem_ker_zG hZ hΦ) hp hg
  exact fin ps cf tm tl tlaw b _ _ j hj nMt nM
    ⟨_, H1 _ _ _ _ _ _ _ (infl₂ _ _ cellCondition.sec) g₂'⟩ ⟨_, H1 _ _ _ _ _ _ _ (infl₁ _ _ cellCondition.sec) g₁'⟩
    ⟨_, H1 _ _ _ _ _ _ _ (infl₃ _ _ cellCondition.sec) g₃'⟩ (H3 _ _ _ _ _ _ _ (infl₁ _ _ cellCondition.sec) g₁' hcz)
    (H3 _ _ _ _ _ _ _ (infl₃ _ _ cellCondition.sec) g₃' hcz) hg hb (by rw [zG_cR_inl_eq_zeta]; exact hc) fun j => (bc _ _).2.1 j c (hk j)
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
namespace FamilyDegreeWindow
open T FamilyNonvanishingStatements
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ} {F : UnitaryHeckeFrame l E L q U}
structure Base (Z : TwistedFamilyData F) [IsLocalRing (PS E 2)] : Type 1 where
  𝒳₂ : PrimeToPFunctor (PS E 2) (GLq L Rank.r) U fun n => TensorExtensionRing (OE E) (PS E 2) (F.𝒬₂.WeylInvariantLevelRing F.I n)
  e₂ : ∀ n M, ((𝒳₂.F n).obj M).V →+ ((underlyingModuleFunctor (OE E) ⋙ Z.Pk₂.𝒟.F n).obj M).V
  f : PowerSeries (OE E) →ₐ[ℤ_[l]] PS E 2
  aug : PS E 2 →ₐ[OE E] OE E
  M : ProfiniteCoefficientModule (PS E 2) F.PG.Δ
variable {Z : TwistedFamilyData F} [IsLocalRing (PS E 2)]
structure Base.Ok (B : Base Z) : Prop where
  ex₂ : IsExt Z.Pk₂.𝒟 B.𝒳₂ B.e₂ ∧ (∀ n X, Function.Bijective (B.e₂ n X)) ∧ B.𝒳₂.I = maximalIdeal _
  x0 : IsFirstVariableInclusion (B.f : PowerSeries (OE E) →+* PS E 2)
  aug : ∀ x, B.aug x = MvPowerSeries.constantCoeff x
  mg : IsMono Z.𝔟 (B.f : PowerSeries (OE E) →+* PS E 2) Set.univ B.M
def FamilyHasBase {o : F.Lc.V → Bool} (Φ : PowerSeriesCellFamily Z o) (B : Base Z) : Prop :=
  Φ.𝒳₂ = B.𝒳₂ ∧ Φ.f = B.f ∧ Φ.aug = B.aug ∧ Φ.M = B.M
omit [Rank] in
def BaseEx : Prop := ExtExB → MonomialModuleProperties → LocalIwahoriFactorisation → PtsId → Coef → TwLaw →
  AllF fun l _ E L _ _ q U _ _ F Z => ∃ B : Base Z, B.Ok
omit [Rank] in
def MidEq : Prop := ConcreteClassicalityStatement →
  AllF fun l _ E L _ _ q U _ _ F Z => ZigzagFinitenessBounds Z → AutomorphicCohomology.middleDegree L = Rank.r ^ 2 * ∑ v, F.Lc.d v
omit [Rank] in
def DegreeWindowOverBase : Prop := GeneralLinearDegreeWindow → MonomialModuleProperties → LocalIwahoriFactorisation → PtsId → Coef →
  AllF fun l _ E L _ _ q U _ _ F Z => ZigzagFinitenessBounds Z → ∀ B : Base Z, B.Ok → ∃ c, c + (Fintype.card (AutomorphicRepresentationsGL.CP L) - 1) ≤ AutomorphicCohomology.middleDegree L - 1 + 4 ∧
    ∀ j, c ≤ j → j + 3 ≤ c + (Fintype.card (AutomorphicRepresentationsGL.CP L) - 1) → ∀ (o : F.Lc.V → Bool) (Φ : PowerSeriesCellFamily Z o), Φ.Ok → FamilyHasBase Φ B → GeneralLinearConeNonvanishing Φ j
omit [Rank] in
def WindowDegreeWithCell : Prop :=
  AllF fun l _ E L _ _ q U _ _ F Z => ZigzagFinitenessBounds Z → AutomorphicCohomology.middleDegree L = Rank.r ^ 2 * ∑ v, F.Lc.d v → ∀ c, c + (Fintype.card (AutomorphicRepresentationsGL.CP L) - 1) ≤ AutomorphicCohomology.middleDegree L - 1 + 4 →
    ∃ (o : F.Lc.V → Bool) (j : ℕ), o F.v₀ = true ∧ c ≤ j ∧ j + 3 ≤ c + (Fintype.card (AutomorphicRepresentationsGL.CP L) - 1) ∧ 0 < shK (F := F) o ∧
      j + shK (F := F) o = AutomorphicCohomology.middleDegree L + 1
omit [Rank] in
def FamEx : Prop := ConcreteClassicalityStatement → ExtExB → TowerBaseRingChange → MonomialModuleProperties → LocalIwahoriFactorisation → PtsId → Coef → TwLaw →
  AllF fun l _ E L _ _ q U _ _ F Z => ZigzagFinitenessBounds Z → HMod Z → ∀ B : Base Z, B.Ok → ∀ o : F.Lc.V → Bool, o F.v₀ = true →
    ∃ Φ : PowerSeriesCellFamily Z o, Φ.Ok ∧ FamilyHasBase Φ B
omit [Rank] in
theorem cellFamilyNonvanishing_of_window (hBE : BaseEx) (hME : MidEq) (hW : DegreeWindowOverBase) (hCh : WindowDegreeWithCell) (hFE : FamEx) : CellFamilyNonvanishing := by
  intro gs ceb eeb bce ma liw pid cf tlaw Rk l _ E L _ _ q U _ _ F Z hF' hZ hB hC hM
  obtain ⟨B, hBo⟩ := hBE eeb ma liw pid cf tlaw l E L q U F Z hF' hZ
  have hmid := hME ceb l E L q U F Z hF' hZ hB
  obtain ⟨c, hc, hw⟩ := hW gs ma liw pid cf l E L q U F Z hF' hZ hB B hBo
  obtain ⟨o, j, ho, hcj, hjc, hsh, hj⟩ := hCh l E L q U F Z hF' hZ hB hmid c hc
  obtain ⟨Φ, hΦ, hΦB⟩ := hFE ceb eeb bce ma liw pid cf tlaw l E L q U F Z hF' hZ hB hM B hBo o ho
  exact ⟨o, Φ, j, hΦ, hsh, hj, hw j hcj hjc o Φ hΦ hΦB⟩
end FamilyDegreeWindow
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
namespace FamilyExistenceStatements
open T FamilyNonvanishingStatements FamilyDegreeWindow
def FamExR : Prop := ConcreteClassicalityStatement → ExtExB → TowerBaseRingChange → MonomialModuleProperties → LocalIwahoriFactorisation → PtsId → Coef → TwLaw →
  AllF fun l _ E L _ _ q U _ _ F Z => ZigzagFinitenessBounds Z → HMod Z → ∀ B : Base Z, B.Ok → ∀ o : F.Lc.V → Bool, o F.v₀ = true →
    (∃ c₀ : (OE E)ˣ, Z.ζ (fun _ => MvPolynomial.monomial (centralExponent Rank.r o) 1) = (c₀ : OE E)) → ∃ Φ : PowerSeriesCellFamily Z o, Φ.Ok ∧ FamilyHasBase Φ B
def CentralMonomialValueUnit₂ : Prop := MonomialModuleProperties →
  AllF fun l _ E L _ _ q U _ _ F Z => ∀ o : F.Lc.V → Bool, o F.v₀ = true →
    ∃ c₀ : (OE E)ˣ, Z.ζ (fun _ => MvPolynomial.monomial (centralExponent Rank.r o) 1) = (c₀ : OE E)
theorem famEx_of (hR : FamExR) (hC : CentralMonomialValueUnit₂) : FamEx := by
  intro ceb eeb bce ma liw pid cf tlaw Rk l _ E L _ _ q U _ _ F Z hF hZ hB hM B hBo o ho
  exact hR ceb eeb bce ma liw pid cf tlaw l E L q U F Z hF hZ hB hM B hBo o ho (hC ma l E L q U F Z hF hZ o ho)
end FamilyExistenceStatements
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
namespace CentralMonomialValueUnit
open T FamilyNonvanishingStatements FamilyDegreeWindow FamilyExistenceStatements
section gen
variable {S : Type} [CommRing S]

theorem coch_fix {Γ Y : Type} [Group Γ] [MulAction Γ Y] (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) (N : _root_.Rep.{0} S Γ) (b : S)
    (h : ∀ v : N, b • v = v) (j : ℕ) (v : (cyC 𝒜 ℬ N).X j) : b • v = v :=
  Subtype.ext (funext fun y => h (v.1 y))

theorem cone_fix (C : NonnegCochainComplex S) (φ : NonnegCochainMap C C) (b : S) (h : ∀ j (v : C.X j), b • v = v) (j : ℕ)
    (v : (C.cone φ).X j) : b • v = v := by
  obtain ⟨a, c⟩ := v
  refine Prod.ext (h j a) ?_
  cases j with
  | zero => rfl
  | succ k => exact h k c

theorem hc_fix (C : NonnegCochainComplex S) (j : ℕ) (b : S) (h : ∀ v : C.X j, b • v = v) (x : ComplexCohomology C j) : b • x = x := by
  induction x using Submodule.Quotient.induction_on with
  | H v =>
    change (b • (Submodule.Quotient.mk v : ↥(C.d j).ker ⧸ (C.B j).submoduleOf (C.d j).ker)) = Submodule.Quotient.mk v
    rw [← Submodule.Quotient.mk_smul]
    congr 1
    exact Subtype.ext (h v.1)

theorem tw_fix {R : ℕ → Type} [∀ n, CommRing (R n)] (U : Ultrafilter ℕ) (T : ComplexTower₂ R) (b : ∀ n, R n)
    (h : ∀ n i j (v : (T.X n i).X j), b n • v = v) (j : ℕ) (y : T.L U j) : b • y = y := by
  apply Subtype.ext
  funext i
  show b • (y.1 i) = y.1 i
  generalize y.1 i = x
  induction x using Submodule.Quotient.induction_on with
  | H x =>
    change (b • (Submodule.Quotient.mk x : ((n : ℕ) → ComplexCohomology (T.X n i) j) ⧸ UPz U R fun n => ComplexCohomology (T.X n i) j)) = Submodule.Quotient.mk x
    rw [← Submodule.Quotient.mk_smul]
    congr 1
    funext n
    exact hc_fix _ _ _ (h n i j) (x n)
end gen

theorem goodBase_integers_of_coefficientRingConditions {l : ℕ} [Fact l.Prime] {E : Cf l} [IsDiscreteValuationRing (OE E)] {E' : Type} [Field E'] [Algebra (OE E) E']
    [Algebra ℚ_[l] E'] [Algebra ℤ_[l] (OE E)] {ϖ : OE E} (hO : CoefficientRingConditions l (OE E) E' ϖ) : CompleteLocalCoefficient (OE E) ϖ :=
  ⟨inferInstance, hO.cpl, hO.fin, hO.irr.not_isUnit, mem_nonZeroDivisors_of_ne_zero hO.irr.ne_zero⟩
theorem centralMonomialValueUnit_holds : FamilyExistenceStatements.CentralMonomialValueUnit₂ := by
  intro ma Rk l _ E L _ _ q U _ _ F Z hF hZ o ho
  have hg : CompleteLocalCoefficient (OE E) ((PowerSeries.constantCoeff : PowerSeries (OE E) →+* OE E) (PowerSeries.C F.ϖ)) := by
    rw [PowerSeries.constantCoeff_C]; exact goodBase_integers_of_coefficientRingConditions hF.coefficientConditions
  obtain ⟨M₀, hM₀⟩ := (ma _ (OE E) _ _ _ _ _ Z.𝔟 PowerSeries.constantCoeff hg).1
  obtain ⟨j, hj⟩ := hZ.occ M₀ hM₀
  obtain ⟨Zc, hZc⟩ : ∃ Zc : ∀ n, MvPolynomial (IxG F.Lc.V Rank.r) (F.𝒬₂.WeylInvariantLevelRing F.I n),
    Zc = fun _ => MvPolynomial.monomial (centralExponent Rank.r o) 1 := ⟨_, rfl⟩
  obtain ⟨Zi, hZi⟩ : ∃ Zi : ∀ n, MvPolynomial (IxG F.Lc.V Rank.r) (F.𝒬₂.WeylInvariantLevelRing F.I n),
    Zi = fun _ => MvPolynomial.monomial (TorusCentralAction.inverseCentralMonomial Rank.r o) 1 := ⟨_, rfl⟩
  have hb : Zc * Zi - 1 ∈ RingHom.ker Z.ζ := by
    by_contra hn
    apply hj
    intro y
    refine ⟨Zc * Zi - 1, hn, ?_⟩
    rw [sub_smul, one_smul, sub_eq_zero]
    refine tw_fix U _ (Zc * Zi) (fun n i k v => cone_fix _ _ _ (fun k' w =>
      coch_fix _ _ _ _ (fun x => ?_) k' w) k v) j y
    rw [hZc, hZi]
    exact TorusCentralAction.centralMonomial_mul_inverse_smul F.Lc F.PG hF.tg (Z.Pk₂.𝒟.F n) (M₀.q i) o x
  have h1 : Z.ζ Zc * Z.ζ Zi = 1 := by
    have := RingHom.mem_ker.1 hb
    rwa [map_sub, map_one, sub_eq_zero, map_mul] at this
  have hxy : (⟨_, hZ.val Zc⟩ : OE E) * ⟨_, hZ.val Zi⟩ = 1 := Subtype.ext h1
  refine ⟨⟨⟨_, hZ.val Zc⟩, ⟨_, hZ.val Zi⟩, hxy, by rw [mul_comm]; exact hxy⟩, ?_⟩
  rw [← hZc]
end CentralMonomialValueUnit
end Classicality
end
end
section

open ChangeOfWeight Filter CategoryTheory IsLocalRing
open scoped Classical TensorProduct

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace InflationFiniteness
section ext
variable {O A Γ Γ' 𝒢 σ Y : Type} [CommRing O] [CommRing A] [Algebra O A] [Group Γ] [Group Γ'] [Group 𝒢] {U : Ultrafilter ℕ}
  {R₀ : ℕ → Type} [∀ n, CommRing (R₀ n)] [∀ n, Algebra O (R₀ n)]

theorem isExt_inf {𝒳₀ : PrimeToPFunctor O Γ' U R₀} {𝒳 : PrimeToPFunctor A Γ' U fun n => TensorExtensionRing O A (R₀ n)} {e} (h : IsExt 𝒳₀ 𝒳 e) (π : Γ →* Γ') :
    IsExt (𝒳₀.inf π) (𝒳.inf π) (fun n M => e n M) :=
  ⟨h.s₀, h.s₁, h.kap, h.le, h.bij, fun n M γ v => h.act n M (π γ) v, h.lin, fun n _ _ f v => h.nat n f v⟩

theorem bdd_of [MulAction Γ Y] (bce : T.TowerBaseRingChange) (cf : T.Coef) (tl : T.TwLaw) {𝒳₀ : PrimeToPFunctor O Γ U R₀}
    {𝒳 : PrimeToPFunctor A Γ U fun n => TensorExtensionRing O A (R₀ n)} {e} (h : IsExt 𝒳₀ 𝒳 e) (hb : ∀ n X, Function.Bijective (e n X)) (P : HeckeMonoidDatum Γ 𝒢 σ)
    (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) (M : ProfiniteCoefficientModule A P.Δ) (hM : IsTopologicallyNilpotentOn 𝒳.I M) {D : ℕ} (hD : FinAll 𝒳₀ P 𝒜 ℬ D) : (𝒳.cy P 𝒜 ℬ M).Bdd U := by
  have h1 := (bce tl O Γ 𝒢 σ Y U R₀ 𝒳₀ P 𝒜 ℬ A 𝒳 e M h hb hM).1 D hD
  refine ((cf A Γ 𝒢 σ Y U _ 𝒳 P 𝒜 ℬ).2.2.2 D h1 M fun i => ?_).1
  obtain ⟨k, hk⟩ := hM i
  exact ⟨k, fun x hx v => hk (Submodule.smul_mem_smul hx trivial)⟩
end ext

theorem nilpotent_action_maximalIdeal_of_monomial {B₀ B Δ Mo : Type} [CommRing B₀] [CommRing B] [IsLocalRing B] [Monoid Δ] {ϖ : B₀} {deg : Mo → ℕ} {C : ℕ}
    {𝔞 : MonoidActionMatrices B₀ Δ Mo ϖ deg C} {f : B₀ →+* B} {S : Set Mo} {M : ProfiniteCoefficientModule B Δ} (h : IsMono 𝔞 f S M) : IsTopologicallyNilpotentOn (maximalIdeal B) M := by
  obtain ⟨e, he, -⟩ := h
  intro i
  refine ⟨i, Submodule.smul_le.2 fun r hr v _ => (he i _).2 fun j => ?_⟩
  rw [map_smul, Pi.smul_apply, smul_eq_mul]
  exact Ideal.pow_le_pow_right ((Nat.div_le_self _ _).trans (Nat.sub_le _ _)) (Ideal.mul_mem_right _ _ hr)

section ring
variable {O A : Type} [CommRing O] [CommRing A] [Algebra O A] {R R' : Type} [CommRing R] [Algebra O R] [CommRing R'] [Algebra O R']

theorem aug_tmul (ε : A →ₐ[O] O) (x : R) (a : A) : TensorExtensionRing.aug R ε (x ⊗ₜ[O] a : R ⊗[O] A) = x * algebraMap O R (ε a) :=
  Algebra.TensorProduct.lift_tmul _ _ _ x a

theorem tensorMapLeft_tmul₂ (ρ : R →ₐ[O] R') (x : R) (a : A) : TensorExtensionRing.tensorRightMap A ρ (x ⊗ₜ[O] a : R ⊗[O] A) = (ρ x ⊗ₜ[O] a : R' ⊗[O] A) :=
  Algebra.TensorProduct.map_tmul _ _ x a

theorem aug_tensorMapLeft_inl (ε : A →ₐ[O] O) (ρ : R →ₐ[O] R') (x : R) : TensorExtensionRing.aug R' ε (TensorExtensionRing.tensorRightMap A ρ (TensorExtensionRing.inl O A R x)) = ρ x := by
  have : TensorExtensionRing.inl O A R x = (x ⊗ₜ[O] (1 : A) : R ⊗[O] A) := rfl
  rw [this, tensorMapLeft_tmul₂, aug_tmul, map_one, map_one, mul_one]

theorem aug_tensorMapLeft (ε : A →ₐ[O] O) (ρ : R →ₐ[O] R') (r : TensorExtensionRing O A R) : TensorExtensionRing.aug R' ε (TensorExtensionRing.tensorRightMap A ρ r) = ρ (TensorExtensionRing.aug R ε r) := by
  refine TensorProduct.induction_on (motive := fun r : R ⊗[O] A => TensorExtensionRing.aug R' ε (TensorExtensionRing.tensorRightMap A ρ r) = ρ (TensorExtensionRing.aug R ε r)) r ?_ ?_ ?_
  · show TensorExtensionRing.aug R' ε (TensorExtensionRing.tensorRightMap A ρ (0 : TensorExtensionRing O A R)) = ρ (TensorExtensionRing.aug R ε (0 : TensorExtensionRing O A R))
    simp only [map_zero]
  · intro x a
    show TensorExtensionRing.aug R' ε (TensorExtensionRing.tensorRightMap A ρ (x ⊗ₜ[O] a : R ⊗[O] A)) = ρ (TensorExtensionRing.aug R ε (x ⊗ₜ[O] a : R ⊗[O] A))
    rw [tensorMapLeft_tmul₂, aug_tmul, aug_tmul, map_mul, AlgHom.commutes]
  · intro x y hx hy
    have h1 := map_add ((TensorExtensionRing.aug R' ε).comp (TensorExtensionRing.tensorRightMap A ρ)) (show TensorExtensionRing O A R from x) (show TensorExtensionRing O A R from y)
    have h2 := map_add ((ρ : R →+* R').comp (TensorExtensionRing.aug R ε)) (show TensorExtensionRing O A R from x) (show TensorExtensionRing O A R from y)
    exact h1.trans ((congrArg₂ (· + ·) hx hy).trans h2.symm)

theorem tensorMapLeft_inr (ρ : R →ₐ[O] R') (a : A) : TensorExtensionRing.tensorRightMap A ρ (TensorExtensionRing.inr O A R a) = TensorExtensionRing.inr O A R' a := by
  have : ∀ (S : Type) [CommRing S] [Algebra O S], TensorExtensionRing.inr O A S a = ((1 : S) ⊗ₜ[O] a : S ⊗[O] A) := fun _ _ _ => rfl
  rw [this, this, tensorMapLeft_tmul₂, map_one]

open MvPolynomial in
theorem lev_C {σ σ' : Type} (ε : A →ₐ[O] O) (ρ : R →ₐ[O] R') (c : σ → MvPolynomial σ' (TensorExtensionRing O A R')) (r : TensorExtensionRing O A R) :
    MvPolynomial.map (TensorExtensionRing.aug R' ε) (eval₂Hom C c (MvPolynomial.map (TensorExtensionRing.tensorRightMap A ρ) (C r : MvPolynomial σ _))) = C (ρ (TensorExtensionRing.aug R ε r)) := by
  rw [map_C, eval₂Hom_C, map_C, aug_tensorMapLeft]

theorem aug_inl (ε : A →ₐ[O] O) (x : R) : TensorExtensionRing.aug R ε (TensorExtensionRing.inl O A R x) = x := by
  have : TensorExtensionRing.inl O A R x = (x ⊗ₜ[O] (1 : A) : R ⊗[O] A) := rfl
  rw [this, aug_tmul, map_one, map_one, mul_one]

open MvPolynomial in
theorem lev_aug {σ σ' : Type} (ε : A →ₐ[O] O) (ρ : R →ₐ[O] R') (c : σ → MvPolynomial σ' (TensorExtensionRing O A R')) (b : MvPolynomial σ (TensorExtensionRing O A R)) :
    MvPolynomial.map (TensorExtensionRing.aug R' ε) (eval₂Hom C c (MvPolynomial.map (TensorExtensionRing.tensorRightMap A ρ) (MvPolynomial.map (TensorExtensionRing.inl O A R)
      (MvPolynomial.map (TensorExtensionRing.aug R ε) b)))) = MvPolynomial.map (TensorExtensionRing.aug R' ε) (eval₂Hom C c (MvPolynomial.map (TensorExtensionRing.tensorRightMap A ρ) b)) := by
  have : ((MvPolynomial.map (TensorExtensionRing.aug R' ε)).comp ((eval₂Hom C c).comp (MvPolynomial.map (σ := σ) (TensorExtensionRing.tensorRightMap A ρ)))).comp
      ((MvPolynomial.map (TensorExtensionRing.inl O A R)).comp (MvPolynomial.map (TensorExtensionRing.aug R ε))) =
      (MvPolynomial.map (TensorExtensionRing.aug R' ε)).comp ((eval₂Hom C c).comp (MvPolynomial.map (TensorExtensionRing.tensorRightMap A ρ))) := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) fun i => ?_
    · simp only [RingHom.comp_apply]
      rw [map_C (TensorExtensionRing.aug R ε), map_C (TensorExtensionRing.inl O A R), lev_C, lev_C, aug_inl]
    · simp only [RingHom.comp_apply, map_X]
  exact congrArg (fun φ : _ →+* _ => φ b) this
end ring

section fam
variable {O A K : Type} [CommRing O] [CommRing A] [Algebra O A] [CommRing K] {R R' : ℕ → Type} [∀ n, CommRing (R n)] [∀ n, Algebra O (R n)]
  [∀ n, CommRing (R' n)] [∀ n, Algebra O (R' n)] {σ σ' : Type}
def ptU (ζ : (∀ n, MvPolynomial σ' (R' n)) →+* K) (ε : A →ₐ[O] O) (ρ : ∀ n, R n →ₐ[O] R' n)
    (c : ∀ n, σ → MvPolynomial σ' (TensorExtensionRing O A (R' n))) : (∀ n, MvPolynomial σ (TensorExtensionRing O A (R n))) →+* K :=
  (ζ.comp (piPolynomialAugmentation R' σ' ε)).comp ((RingHom.pi fun n => (MvPolynomial.eval₂Hom MvPolynomial.C (c n)).comp (Pi.evalRingHom _ n)).comp
    (piMvPolynomialMap σ fun n => TensorExtensionRing.tensorRightMap A (ρ n)))

theorem pointHom_polyInl_polyAugmentation (ζ : (∀ n, MvPolynomial σ' (R' n)) →+* K) (ε : A →ₐ[O] O) (ρ : ∀ n, R n →ₐ[O] R' n)
    (c : ∀ n, σ → MvPolynomial σ' (TensorExtensionRing O A (R' n))) (b : ∀ n, MvPolynomial σ (TensorExtensionRing O A (R n))) :
    ptU ζ ε ρ c (piPolynomialInclusion R σ A (piPolynomialAugmentation R σ ε b)) = ptU ζ ε ρ c b := by
  unfold ptU
  simp only [RingHom.comp_apply]
  congr 1
  funext n
  exact lev_aug ε (ρ n) (c n) (b n)

theorem pointHom_comp_polyInl_comp_polyAugmentation (ζ : (∀ n, MvPolynomial σ' (R' n)) →+* K) (ε : A →ₐ[O] O) (ρ : ∀ n, R n →ₐ[O] R' n)
    (c : ∀ n, σ → MvPolynomial σ' (TensorExtensionRing O A (R' n))) :
    ((ptU ζ ε ρ c).comp (piPolynomialInclusion R σ A)).comp (piPolynomialAugmentation R σ ε) = ptU ζ ε ρ c :=
  RingHom.ext fun b => pointHom_polyInl_polyAugmentation ζ ε ρ c b

theorem pointHom_polyInl_const (ζ : (∀ n, MvPolynomial σ' (R' n)) →+* K) (ε : A →ₐ[O] O) (ρ : ∀ n, R n →ₐ[O] R' n)
    (c : ∀ n, σ → MvPolynomial σ' (TensorExtensionRing O A (R' n))) (g : ∀ n, R n) :
    ptU ζ ε ρ c (piPolynomialInclusion R σ A (cR σ g)) = ζ (cR σ' fun n => ρ n (g n)) := by
  unfold ptU
  simp only [RingHom.comp_apply]
  congr 1
  funext n
  show MvPolynomial.map (TensorExtensionRing.aug (R' n) ε) (MvPolynomial.eval₂Hom MvPolynomial.C (c n) (MvPolynomial.map (TensorExtensionRing.tensorRightMap A (ρ n))
    (MvPolynomial.map (TensorExtensionRing.inl O A (R n)) (MvPolynomial.C (g n))))) = MvPolynomial.C (ρ n (g n))
  rw [MvPolynomial.map_C, lev_C, aug_inl]
end fam

section th
variable {O A Γ Γ' σ : Type} [CommRing O] [CommRing A] [Algebra O A] [Group Γ] [Group Γ'] {U : Ultrafilter ℕ}
  {R R' : ℕ → Type} [∀ n, CommRing (R n)] [∀ n, Algebra O (R n)] [∀ n, CommRing (R' n)] [∀ n, Algebra O (R' n)]
theorem polyMap_tensorMapLeft_theta (𝒳 : PrimeToPFunctor A Γ U fun n => TensorExtensionRing O A (R n)) (𝒴 : PrimeToPFunctor A Γ' U fun n => TensorExtensionRing O A (R' n)) (ρ : ∀ n, R n →ₐ[O] R' n)
    (h : ∀ n, 𝒳.s n = TensorExtensionRing.inr O A (R n)) (h' : ∀ n, 𝒴.s n = TensorExtensionRing.inr O A (R' n)) (a : σ) (u : A) :
    piMvPolynomialMap σ (fun n => TensorExtensionRing.tensorRightMap A (ρ n)) (𝒳.th a u) = 𝒴.th a u := by
  funext n
  show MvPolynomial.map (TensorExtensionRing.tensorRightMap A (ρ n)) (MvPolynomial.X a - MvPolynomial.C (𝒳.s n u)) = MvPolynomial.X a - MvPolynomial.C (𝒴.s n u)
  rw [map_sub, MvPolynomial.map_X, MvPolynomial.map_C, h, h', tensorMapLeft_inr]
end th

theorem siegA' (sa : T.SiegelDataOfZigzag) (tles : T.TowerLongExactSequence) (tl : T.TwLaw) (tm : T.TwMaps) {A Γ Γ' 𝒢 σ Y Y' : Type} [CommRing A] [Group Γ] [Group Γ']
    [Group 𝒢] [MulAction Γ Y] [MulAction Γ' Y'] [Nonempty Y'] {U : Ultrafilter ℕ} {R R' : ℕ → Type} [∀ n, CommRing (R n)]
    [∀ n, CommRing (R' n)] {𝒮 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y} {ℬ' : IntegralDuality.InvariantDownwardFamily Γ' Y'} (m : IntegralDuality.Mor IntegralDuality.InvariantDownwardFamily.all ℬ' 𝒮 ℬ) (φ : Γ' →* Γ) (hφ : m.φ = φ)
    (𝒳 : PrimeToPFunctor A Γ U R) (𝒴 : PrimeToPFunctor A Γ' U R') (ρ : ∀ n, R n →+* R' n) (P : HeckeMonoidDatum Γ 𝒢 σ) (M : ProfiniteCoefficientModule A P.Δ) (θ : ∀ n, MvPolynomial σ (R n))
    (θ' : ∀ n, MvPolynomial σ (R' n)) (hθ : piMvPolynomialMap σ ρ θ = θ') (q : ℕ) (h1 : m.Strat) (h2 : ℬ.FamilyLe 𝒮)
    (h3 : ∀ B : Set Y, B.Finite → B.Nonempty → 𝒮.mem B → ¬ ℬ.mem B → ∃ γ : Γ, (γ • ·) '' B ⊆ Set.range m.ψ)
    (hz : SiegelZigzag₂ φ 𝒳 𝒴 ρ P ℬ') (hM : IsTopologicallyNilpotentOn 𝒳.I M) (b1 : (𝒳.cy P IntegralDuality.InvariantDownwardFamily.all 𝒮 M).Bdd U)
    (b2 : (𝒳.cy (Y := Y) P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp M).Bdd U) (b3 : (𝒴.cy (P.comapGlobalGroup φ) IntegralDuality.InvariantDownwardFamily.all ℬ' M).Bdd U)
    (b4 : (𝒴.cy (Y := Y') (P.comapGlobalGroup φ) IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp M).Bdd U) :
    T.SiegelStratumModuleData (Nc' := ((𝒳.cy P IntegralDuality.InvariantDownwardFamily.all 𝒮 M).cone θ).L U (q + 1)) (piMvPolynomialMap σ ρ)
      ((((𝒳.tw P M).rel (𝒜 := IntegralDuality.InvariantDownwardFamily.all) (ℬ := 𝒮) (𝒜' := IntegralDuality.InvariantDownwardFamily.all) (ℬ' := IntegralDuality.InvariantDownwardFamily.emp) (fun _ x => x)
        fun _ _ x => False.elim x).cone θ).lm U q)
      ((((𝒴.tw (P.comapGlobalGroup φ) M).rel (𝒜 := IntegralDuality.InvariantDownwardFamily.all) (ℬ := ℬ') (𝒜' := IntegralDuality.InvariantDownwardFamily.all) (ℬ' := IntegralDuality.InvariantDownwardFamily.emp) (fun _ x => x)
        fun _ _ x => False.elim x).cone θ').lm U q) := by
  subst hφ hθ
  exact sa tles tl tm A Γ Γ' 𝒢 σ Y Y' U R R' 𝒮 ℬ ℬ' m 𝒳 𝒴 ρ P M θ q h1 h2 h3 hz hM b1 b2 b3 b4

section loc
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field E] [Algebra O E]
  [Algebra ℚ_[p] E] [Algebra ℤ_[p] O] {ϖ : O} {L : LocalDataAtPrime p O E}

theorem diag_of (liw : T.LocalIwahoriFactorisation) (pid : T.PtsId) (hO : CoefficientRingConditions p O E ϖ) {N C : ℕ} (Δ : Submonoid (L.G N)) (hΔ : Δ = L.IwahoriDominantMonoid N) {β η}
    (𝔞 : MonoidActionMatrices (PowerSeries O) Δ (L.MonomialExponent N) (PowerSeries.C ϖ) LocalDataAtPrime.deg C) (hP : LocalDataAtPrime.Pts β η 𝔞) (t : Δ) (a : L.V → Fin N → ℤ)
    (ht : (t : L.G N) = L.tor a) (ha : ∀ v, StrictAnti (a v)) :
    (∀ j l, j ≠ l → 𝔞.a t j l = 0) ∧ ∀ j, PowerSeries.C ϖ ^ LocalDataAtPrime.deg j ∣ 𝔞.a t j j := by
  subst hΔ
  obtain ⟨t, h⟩ := t
  obtain rfl : t = L.tor a := ht
  exact (liw p O E ϖ L hO N).2.2.2.2 C β η 𝔞 hP pid a h ha

theorem goodBase_of_coefficientRingConditions (hO : CoefficientRingConditions p O E ϖ) : CompleteLocalCoefficient O ϖ :=
  ⟨inferInstance, hO.cpl, hO.fin, hO.irr.not_isUnit, mem_nonZeroDivisors_of_ne_zero hO.irr.ne_zero⟩

omit [IsDomain O] [IsDiscreteValuationRing O] [Algebra ℤ_[p] O] in
theorem unitaryWeight_position_eq {m : ℕ} (o : L.V → Bool) (β : L.dbl.Emb → Fin m → ℤ) (sh : ℤ) (e : L.Emb) (b : Bool) (i : Fin m) :
    wtU L.pl o β sh e (cellBlockPosition m (o (L.pl e)) b i) = β (e, b) i + if o (L.pl e) then (if b then -sh else sh) else 0 := by
  have hi := i.2
  cases ho : o (L.pl e) <;> cases b <;> simp [wtU, cellBlockPosition, posB, ho, hi, sub_eq_add_neg]

omit [IsDomain O] [IsDiscreteValuationRing O] [Algebra ℤ_[p] O] in
theorem generalLinearWeight_unitaryWeight_eq {m : ℕ} (o : L.V → Bool) (β : L.dbl.Emb → Fin m → ℤ) (sh : ℤ) : wtG o (wtU L.pl o β sh) sh = β := by
  funext ⟨e, b⟩ i
  simp only [wtG, unitaryWeight_position_eq]
  cases o (L.pl e) <;> cases b <;> simp

def ccA (p : ℕ) [Fact p.Prime] (O : Type) [CommRing O] [Algebra ℤ_[p] O] : PowerSeries O →ₐ[ℤ_[p]] O :=
  { (PowerSeries.constantCoeff : PowerSeries O →+* O) with commutes' := fun r => by simp [PowerSeries.algebraMap_apply] }

theorem fin_inf (ceb : T.ConcreteClassicalityStatement) (ma : T.MonomialModuleProperties) (hO : CoefficientRingConditions p O E ϖ) {m ρ : ℕ} {Γ Γ' σt σ : Type} [Group Γ] [Group Γ'] {π : Γ →* Γ'}
    {s : Γ' →* Γ} {ιP : Γ →* L.Par m} {Pt : HeckeMonoidDatum Γ (L.G (2 * m)) σt} {PG : HeckeMonoidDatum Γ' (L.dbl.G m) σ} {ex a₀ o mm}
    (hc : CeS L m ρ π s ιP Pt PG ex a₀ o mm) {C : ℕ} {β η : L.dbl.Emb → Fin m → ℤ}
    (𝔞 : MonoidActionMatrices (PowerSeries O) Pt.Δ (L.MonomialExponent (2 * m)) (PowerSeries.C ϖ) LocalDataAtPrime.deg C)
    (𝔟 : MonoidActionMatrices (PowerSeries O) PG.Δ (L.dbl.MonomialExponent m) (PowerSeries.C ϖ) LocalDataAtPrime.deg C)
    (ha : LocalDataAtPrime.Pts (wtU L.pl o β m) (wtU L.pl o η 0) 𝔞) (hb : LocalDataAtPrime.Pts β η 𝔟) {h : ℕ}
    (gap : ∀ e i j, β (e, false) i + (h + 1) + m ^ 2 + 2 * m < β (e, true) j) {U : Ultrafilter ℕ} {R : ℕ → Type} [∀ n, CommRing (R n)]
    (𝒳 : PrimeToPFunctor O Γ' U R) (hI : 𝒳.I = Ideal.span {ϖ}) {Y Y' : Type} [MulAction Γ Y'] [MulAction Γ' Y] {𝒜' ℬ' : IntegralDuality.InvariantDownwardFamily Γ Y'}
    {𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ' Y} {D : ℕ} (hi : Infl π s 𝒜' ℬ' 𝒜 ℬ) (hD : FinAll 𝒳 PG 𝒜 ℬ D) : FinAll (𝒳.inf π) Pt 𝒜' ℬ' (D + ρ) := by
  obtain ⟨ε, ζ, -, -, -, H⟩ := ceb p O E ϖ L hO m ρ Γ Γ' σt σ π s ιP Pt PG ex a₀ o mm C _ _ 𝔞 𝔟 (h + 1) h hc ha
    (by rw [generalLinearWeight_unitaryWeight_eq, generalLinearWeight_unitaryWeight_eq]; exact hb) (Nat.lt_succ_self h) (fun e i j => by
      have := gap e i j
      have hm : (0 : ℤ) ≤ m := Int.natCast_nonneg m
      rw [unitaryWeight_position_eq, unitaryWeight_position_eq]
      cases o (L.pl e) <;> simp <;> omega)
  have hg : CompleteLocalCoefficient O ((ccA p O : PowerSeries O →+* O) (PowerSeries.C ϖ)) := by
    have : (ccA p O : PowerSeries O →+* O) (PowerSeries.C ϖ) = ϖ := PowerSeries.constantCoeff_C ϖ
    rw [this]; exact goodBase_of_coefficientRingConditions hO
  obtain ⟨Mt, hMt⟩ := (ma _ O _ _ _ _ _ 𝔞 (ccA p O : PowerSeries O →+* O) hg).1
  obtain ⟨M, hM⟩ := (ma _ O _ _ _ _ _ 𝔟 (ccA p O : PowerSeries O →+* O) hg).1
  exact (H O (ccA p O) U R 𝒳 1 Mt M hg (hI.trans hO.irr.maximalIdeal_eq.symm) hMt hM).1 Y Y' 𝒜' ℬ' 𝒜 ℬ D hi hD
end loc
end InflationFiniteness
end Classicality
end
end
section

open ChangeOfWeight Filter CategoryTheory NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace PowerSeriesVariableMap
section ring
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

def embZero : Unit ↪ Fin 2 := ⟨fun _ => 0, fun _ _ _ => rfl⟩

def mapX (E : Cf l) : PowerSeries (OE E) →ₐ[ℤ_[l]] PS E 2 :=
  (MvPowerSeries.rename (embZero : Unit → Fin 2) : MvPowerSeries Unit (OE E) →ₐ[OE E] MvPowerSeries (Fin 2) (OE E)).restrictScalars ℤ_[l]

theorem mapX_x0 : IsFirstVariableInclusion (h := 1) ((mapX E : PowerSeries (OE E) →ₐ[ℤ_[l]] PS E 2) : PowerSeries (OE E) →+* PS E 2) := by
  intro φ d
  show MvPowerSeries.coeff d (MvPowerSeries.rename (embZero : Unit → Fin 2) φ) = _
  split_ifs with h
  · obtain ⟨n, rfl⟩ : ∃ n, d = Finsupp.single 0 n := ⟨_, h⟩
    have e1 : (Finsupp.single (0 : Fin 2) n) = Finsupp.embDomain embZero (Finsupp.single () n) := by
      rw [Finsupp.embDomain_single]; rfl
    rw [e1, MvPowerSeries.coeff_embDomain_rename, ← e1, Finsupp.single_eq_same]
    rfl
  · apply MvPowerSeries.coeff_rename_eq_zero
    rintro ⟨x, rfl⟩
    apply h
    rw [Finsupp.unique_single x, Finsupp.mapDomain_single]
    show Finsupp.single (0 : Fin 2) (x default) = Finsupp.single 0 ((Finsupp.single (0 : Fin 2) (x default)) 0)
    rw [Finsupp.single_eq_same]

def constantCoeffAlgHomTwoVar (E : Cf l) : PS E 2 →ₐ[OE E] OE E :=
  { (MvPowerSeries.constantCoeff : MvPowerSeries (Fin 2) (OE E) →+* OE E) with
    commutes' := fun r => by
      show MvPowerSeries.constantCoeff (MvPowerSeries.C r : MvPowerSeries (Fin 2) (OE E)) = r
      simp }

theorem constantCoeffAlgHomTwoVar_apply (x : PS E 2) : constantCoeffAlgHomTwoVar E x = MvPowerSeries.constantCoeff x := rfl

theorem goodBase_twoVar_powerSeries [IsDiscreteValuationRing (OE E)] [IsLocalRing (PS E 2)] {ϖ : OE E} (fd : FiniteDimensional ℚ_[l] E)
    (hϖ : Irreducible ϖ) : CompleteLocalCoefficient (PS E 2) (MvPowerSeries.C ϖ) where
  noe := inferInstanceAs (IsNoetherianRing (MvPowerSeries (Fin 2) (OE E)))
  cpl := IntegerRingPowerSeriesRegularity.isAdicComplete_powerSeries fd 2
  fin := IntegerRingPowerSeriesRegularity.finRes fd 2
  mem := IntegerRingPowerSeriesRegularity.C_mem_maximalIdeal_iff.2 (IntegerRingPowerSeriesRegularity.irreducible_mem_maximalIdeal hϖ)
  nzd := by
    apply mem_nonZeroDivisors_of_ne_zero
    intro h
    apply hϖ.ne_zero
    have := congrArg (MvPowerSeries.coeff (0 : Fin 2 →₀ ℕ)) h
    simpa using this

theorem mapX_C [IsDiscreteValuationRing (OE E)] [IsLocalRing (PS E 2)] {ϖ : OE E} (fd : FiniteDimensional ℚ_[l] E)
    (hϖ : Irreducible ϖ) : CompleteLocalCoefficient (PS E 2) (((mapX E : PowerSeries (OE E) →ₐ[ℤ_[l]] PS E 2) : PowerSeries (OE E) →+* PS E 2)
      (PowerSeries.C ϖ)) := by
  rw [TwoVariableRenaming.fC _ mapX_x0]
  exact goodBase_twoVar_powerSeries fd hϖ

theorem map_le [IsLocalRing (PS E 2)] {ϖ : OE E} (hϖ : Irreducible ϖ) (I : Ideal (OE E)) (hI : I = Ideal.span {ϖ}) :
    I.map (algebraMap (OE E) (PS E 2)) ≤ maximalIdeal (PS E 2) := by
  rw [hI, Ideal.map_span, Set.image_singleton, Ideal.span_le, Set.singleton_subset_iff]
  exact IntegerRingPowerSeriesRegularity.C_mem_maximalIdeal_iff.2 (IntegerRingPowerSeriesRegularity.irreducible_mem_maximalIdeal hϖ)
end ring
end PowerSeriesVariableMap
end Classicality
end
end
