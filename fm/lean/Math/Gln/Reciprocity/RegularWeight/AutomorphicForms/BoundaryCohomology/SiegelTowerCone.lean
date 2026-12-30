import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TorsionLimits.CentralCharacter
import Gln.Reciprocity.RegularWeight.Families.CoefficientRings.MatrixDivisibility
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.AdditiveMaps
import Gln.Reciprocity.RegularWeight.Families.PatchedFunctor.RegularSequences
import Gln.Reciprocity.RegularWeight.Families.SiegelStratum.TransportToStratum
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.ResidueFields.NullIdeal
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SatakeValues.GeneratorSmallness
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TorsionLimits.LimitRepresentation
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.Defs
import Gln.Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.Places
import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.Topology
section

open ChangeOfWeight Filter NumberField CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld G Gal Qb)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace CentralCharacterCone
open T UnitTorsionStatements SatakeSubmultiset
section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {F : UnitaryHeckeFrame l E L q U} {Z : TwistedFamilyData F} [IsLocalRing (PS E 2)] {o : F.Lc.V → Bool}
abbrev TPc (Φ : PowerSeriesCellFamily Z o) := Φ.SiegelParabolicTower.cy IntegralDuality.InvariantDownwardFamily.all (bdP F.Gl.π)
abbrev TGr (Φ : PowerSeriesCellFamily Z o) (ε : IxU Rank.r → PS E 2) :=
  ((Φ.𝒳₂.tw F.PG Φ.M).cy IntegralDuality.InvariantDownwardFamily.all (bdG L Rank.r)).res (monomialSubstitution₂ Φ.𝒳₂ ε (monomialImages F.v₀ o))
def bOne (Φ : PowerSeriesCellFamily Z o) (c : ∀ n, TensorExtensionRing (OE E) (PS E 2) (F.𝒬₂.WeylInvariantLevelRing F.I n)) (N : ℕ) : ConePolynomialRing F :=
  Φ.𝒳₂.cA (IxU Rank.r) (Φ.f (PowerSeries.C F.ϖ)) * (cR (IxU Rank.r) c - 1) ^ N
end
def RelOne : Prop := ForallBoundedGaloisData fun l _ E L _ _ q U _ _ F Z 𝒢 => ∀ o (Φ : PowerSeriesCellFamily Z o), Φ.Ok →
  ∀ (γ : ℕ → ArithmeticGroupCohomology.GLq L Rank.r) (c : ∀ n, TensorExtensionRing (OE E) (PS E 2) (F.𝒬₂.WeylInvariantLevelRing F.I n)), CentralAdjointLimitData l (GLLines L Rank.r) Φ.𝒳₂ F.PG γ c →
    ScLim U (fun n => F.PG.ι (γ n)) 1 → ∃ (k N : ℕ) (ε : IxU Rank.r → PS E 2), ConeIsogenousShift U Φ.θP (bOne Φ c N) (TPc Φ) (TGr Φ ε) k
def CenKill : Prop := ForallBoundedGaloisData fun l _ E L _ _ q U _ _ F Z 𝒢 => ∀ o (Φ : PowerSeriesCellFamily Z o), Φ.Ok →
  ∀ (γ : ℕ → ArithmeticGroupCohomology.GLq L Rank.r) (c : ∀ n, TensorExtensionRing (OE E) (PS E 2) (F.𝒬₂.WeylInvariantLevelRing F.I n)), CentralAdjointLimitData l (GLLines L Rank.r) Φ.𝒳₂ F.PG γ c →
    ScLim U (fun n => F.PG.ι (γ n)) 1 → ∀ ε : IxU Rank.r → PS E 2, ∃ N : ℕ, ∀ j (x : ((TGr Φ ε).cone Φ.θP).L U j), (cR (IxU Rank.r) c - 1) ^ N • x = 0
def RelOneOf : Prop := AbstractClassicality → ConcreteClassicalityData → PtsId → SiegelStratumInflation → TowerBaseRingChange → TwLaw → RelOne
def CenKillOf : Prop := CentralActsByCoefficients → MonomialModuleContinuity → CenKill
end CentralCharacterCone
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField CategoryTheory
open CharactersWithLocalConditions (Fld G Gal Qb)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace CentralCharacterTrivial
open T UnitTorsionStatements SatakeSubmultiset CentralCharacterCone
theorem kill_of {T M M' : Type} [CommRing T] [AddCommGroup M] [Module T M] [AddCommGroup M'] [Module T M'] (b u : T) (N : ℕ)
    (h : Isog b M M') (hk : ∀ y : M', u ^ N • y = 0) : ∃ e : ℕ, ∀ x : M, (b ^ e * u ^ N) • x = 0 := by
  obtain ⟨e, φ, ψ, h1, -⟩ := h
  refine ⟨e, fun x => ?_⟩
  rw [mul_comm, mul_smul, ← h1, ← map_smul, hk, map_zero]
set_option maxHeartbeats 1000000 in
theorem cenOne_of (h1 : RelOne) (h2 : CenKill) : CenOne := by
  intro Rk l _ E L _ _ q U _ _ F Z hF hZ hB 𝒢 h𝒢 o Φ hΦ j z' hz γ c hcz hsc
  obtain ⟨k, N, ε, hrel⟩ := h1 l E L q U F Z hF hZ hB 𝒢 h𝒢 o Φ hΦ γ c hcz hsc
  obtain ⟨N', hk⟩ := h2 l E L q U F Z hF hZ hB 𝒢 h𝒢 o Φ hΦ γ c hcz hsc ε
  obtain ⟨hr1, hr2⟩ := hrel
  have hkill : ∃ e : ℕ, ∀ x : ModP Φ j, (bOne Φ c N ^ e * (cR (IxU Rank.r) c - 1) ^ N') • x = 0 := by
    rcases lt_or_ge j k with hj | hj
    · obtain ⟨e, he⟩ := hr2 j hj
      exact ⟨e, fun x => by rw [mul_comm, mul_smul, he, smul_zero]⟩
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + k := ⟨j - k, (Nat.sub_add_cancel hj).symm⟩
      obtain ⟨e, φ, ψ, h3, -⟩ := hr1 i
      refine ⟨e, fun x => ?_⟩
      have h4 := hk i (φ x)
      rw [mul_comm, mul_smul, ← h3 x, ← map_smul, h4, map_zero]
  obtain ⟨e, he⟩ := hkill
  have h0 := hz.2 _ he
  obtain ⟨y, hy⟩ := IntegerRingPowerSeriesRegularity.irreducible_dvd_prime hF.fd hF.coefficientConditions.irr
  have hlp : ((l : ℕ) : PowerSeries (OE E)) = PowerSeries.C F.ϖ * PowerSeries.C y := by
    rw [← map_mul, ← hy, map_natCast]
  have hl : ((l : ℕ) : ConePolynomialRing F) = Φ.𝒳₂.cA (IxU Rank.r) (Φ.f (PowerSeries.C F.ϖ)) * Φ.𝒳₂.cA (IxU Rank.r) (Φ.f (PowerSeries.C y)) := by
    funext n
    simp only [PrimeToPFunctor.cA, Pi.mul_apply, Pi.natCast_apply, ← map_mul, ← hlp, map_natCast]
  have hne : z' (Φ.𝒳₂.cA (IxU Rank.r) (Φ.f (PowerSeries.C F.ϖ))) ≠ 0 := by
    intro h
    have := congrArg z' hl
    rw [map_mul, h, zero_mul, map_natCast] at this
    exact (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero) this
  simp only [bOne, map_mul, map_pow, mul_eq_zero, pow_eq_zero_iff', hne, false_or] at h0
  have hu : z' (cR (IxU Rank.r) c - 1) = 0 := by rcases h0 with ⟨⟨h, -⟩, -⟩ | ⟨h, -⟩ <;> exact h
  rw [map_sub, map_one, sub_eq_zero] at hu
  exact hu
theorem cenOneOf_of (h1 : RelOneOf) (h2 : CenKillOf) : CenOneOf :=
  fun a b c d e f g h => cenOne_of (h1 a b e f g h) (h2 c d)
end CentralCharacterTrivial
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField CategoryTheory IsLocalRing
open CharactersWithLocalConditions (Fld G Gal Qb)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq siegel)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace CentralConeAnnihilation
open T UnitTorsionStatements SatakeSubmultiset CentralCharacterCone
theorem kill_res {R R' : ℕ → Type} [∀ n, CommRing (R n)] [∀ n, CommRing (R' n)] {U : Ultrafilter ℕ}
    (ρ : ∀ n, R' n →+* R n) (T : ComplexTower₂ R) (θ b : ∀ n, R' n)
    (h : ∀ j (y : (T.cone fun n => ρ n (θ n)).L U j), (fun n => ρ n (b n) : ∀ n, R n) • y = 0) (j : ℕ)
    (x : ((T.res ρ).cone θ).L U j) : b • x = 0 := by
  apply (AdditiveTowerMapLimit.lE U (TowerRestrictScalarsCone.coneRestrictTowerEquiv ρ T θ) j).injective
  rw [AdditiveTowerMapLimit.lE_smul, h, map_zero]
theorem kill_cone {R : ℕ → Type} [∀ n, CommRing (R n)] {U : Ultrafilter ℕ} (T : ComplexTower₂ R) (θ u : ∀ n, R n)
    (h : ∀ j, T.KillsCohomology₂ U j u) (j : ℕ) (y : (T.cone θ).L U j) : (u ^ 2) • y = 0 := by
  apply TowerWangSequence.smul_limit_eq_zero_of_annihilates U _ j
  cases j with
  | zero =>
    apply MulConeCohomologyBounds.cone_annihilated_zero T θ
    intro i
    filter_upwards [h 0 i] with n hn x
    rw [Pi.pow_apply, pow_two, mul_smul, hn]
  | succ j =>
    rw [pow_two]
    exact MulConeCohomologyBounds.cone_annihilated_succ T θ j u u (h j) (h (j + 1))
theorem deep_of {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E] (L : LocalDataAtPrime p O E)
    {N : ℕ} (g : L.G N) (x : ∀ v, L.K v) (k : ℕ) (hx : ∀ v, (g v).val = Matrix.scalar _ (x v))
    (hn : ∀ v, (x v - 1) * (((L.ϖ v)⁻¹ ^ k : (L.K v)ˣ) : L.K v) ∈ L.Ov v) : L.Deep Set.univ k g := by
  intro v _ a b
  rw [hx v]
  by_cases hab : a = b
  · subst hab
    simpa using hn v
  · simp [hab]
theorem lvl_kill {A Γ 𝒢 σ Y : Type} [CommRing A] [Group Γ] [Group 𝒢] [MulAction Γ Y] {U : Ultrafilter ℕ} {R : ℕ → Type}
    [∀ n, CommRing (R n)] {p : ℕ} [Fact p.Prime] (hK : CentralActsByCoefficients) (𝒳 : PrimeToPFunctor A Γ U R) (P : HeckeMonoidDatum Γ 𝒢 σ) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y)
    (M : ProfiniteCoefficientModule A P.Δ) (γ : ℕ → Γ) (c : ∀ n, R n) (hcz : CentralAdjointLimitData p Y 𝒳 P γ c) (n i : ℕ)
    (hact : ∀ x, M.act ⟨P.ι (γ n), P.le _ (hcz.mem n)⟩ x - x ∈ M.F i) (j : ℕ) (xx : ComplexCohomology (((𝒳.tw P M).cy 𝒜 ℬ).X n i) j) :
    (cR σ c - 1) n • xx = 0 := by
  have polarization_condition : Polynomial.aeval ((M.q i).act ⟨P.ι (γ n), P.le _ (hcz.mem n)⟩) (Polynomial.X - 1 : Polynomial A) = 0 := by
    rw [map_sub, Polynomial.aeval_X, map_one, sub_eq_zero]
    refine LinearMap.ext fun v => ?_
    obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective (M.F i) v
    exact (Submodule.Quotient.eq (M.F i)).2 (hact v)
  have := hK A Γ 𝒢 σ Y U R 𝒳 P 𝒜 ℬ n (γ n) (c n) (M.q i) (hcz.mem n) (Polynomial.X - 1)
    (hcz.cen n) (hcz.commute_inclusion n) (hcz.fix n) (fun v => hcz.op n _ v) polarization_condition j xx
  have e : (cR σ c - 1) n = MvPolynomial.C (Polynomial.eval₂ (𝒳.s n) (c n) (Polynomial.X - 1)) := by
    simp [cR]
  rw [e]
  exact this
set_option maxHeartbeats 1000000 in
theorem cenKill_of (hK : CentralActsByCoefficients) (hM : MonomialModuleContinuity) : CenKill := by
  intro Rk l _ E L _ _ q U _ _ F Z hF hZ hB 𝒢 h𝒢 o Φ hΦ γ c hcz hsc ε
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hG, -⟩ := uFacts_holds l E F.ϖ hF.fd hF.coefficientConditions.irr
  have hf : Φ.f (PowerSeries.C F.ϖ) = MvPowerSeries.C F.ϖ := InflationLemmas.x0_C hΦ.x0 _
  rw [← hf] at hG
  obtain ⟨xs, hxs, hlim⟩ := hsc
  have hKil : ∀ j, ((Φ.𝒳₂.tw F.PG Φ.M).cy IntegralDuality.InvariantDownwardFamily.all (bdG L Rank.r)).KillsCohomology₂ U j (cR (IxG F.Lc.V Rank.r) c - 1) := by
    intro j i
    obtain ⟨k, hk⟩ := hM l (OE E) E F.ϖ F.Lc.dbl hF.coefficientConditions Rank.r Z.C F.PG.Δ Z.β Z.η Z.𝔟 (PS E 2)
      (Φ.f : PowerSeries (OE E) →+* PS E 2) Φ.M hZ.pts hG hΦ.mg i
    filter_upwards [hlim k] with n hn xx
    exact lvl_kill hK Φ.𝒳₂ F.PG IntegralDuality.InvariantDownwardFamily.all (bdG L Rank.r) Φ.M γ c hcz n i
      (hk ⟨F.PG.ι (γ n), F.PG.le _ (hcz.mem n)⟩ (deep_of F.Lc.dbl _ (xs n) k (hxs n) (fun v => by simpa using hn v))) j xx
  refine ⟨2, fun j x => ?_⟩
  refine kill_res (monomialSubstitution₂ Φ.𝒳₂ ε (monomialImages F.v₀ o)) _ Φ.θP _ (fun j' y => ?_) j x
  have hρ : (fun n => monomialSubstitution₂ Φ.𝒳₂ ε (monomialImages F.v₀ o) n (((cR (IxU Rank.r) c - 1) ^ 2 : ConePolynomialRing F) n)) =
      (cR (IxG F.Lc.V Rank.r) c - 1) ^ 2 := by
    have hC : ∀ n (r : TensorExtensionRing (OE E) (PS E 2) (F.𝒬₂.WeylInvariantLevelRing F.I n)),
        monomialSubstitution₂ Φ.𝒳₂ ε (monomialImages F.v₀ o) n (MvPolynomial.C r) = MvPolynomial.C r := fun n r => MvPolynomial.eval₂Hom_C _ _ _
    funext n
    simp only [Pi.pow_apply, Pi.sub_apply, Pi.one_apply, cR, map_pow, map_sub, map_one, hC]
  rw [hρ]
  exact kill_cone _ _ _ hKil j' y
end CentralConeAnnihilation
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField CategoryTheory IsLocalRing
open CharactersWithLocalConditions (Fld G Gal Qb)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open IwahoriModel (Rank)
open ArithmeticGroupCohomology (GLa GLq)
open IwahoriModel.VH (UUa UUq siegel)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace InterpolationAtOne
open T UnitTorsionStatements SatakeSubmultiset CentralCharacterCone InflationLemmas

theorem eq_one_of_interpolatesPowers_one (hPts : PtsId) {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Field E] [Algebra O E] [Algebra ℚ_[p] E] [Algebra ℤ_[p] O] (ϖ : O) (L : LocalDataAtPrime p O E) (hO : CoefficientRingConditions p O E ϖ)
    (κ : PowerSeries O) (h : InterpolatesPowers p κ 1 1) : κ = 1 := by
  have key := hPts p O E ϖ L hO Empty (fun _ => κ - 1) (fun R => Set.toFinite _) ?_ 0
  · exact sub_eq_zero.1 key
  intro y ev r hr R
  refine ⟨Finset.univ, fun S hS => ?_⟩
  have hS' : S = Finset.univ := Finset.eq_univ_of_forall fun x => hS (Finset.mem_univ x)
  subst hS'
  simp [map_sub, h ev r hr]

end InterpolationAtOne
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField CategoryTheory IsLocalRing
open CharactersWithLocalConditions (Fld G Gal Qb)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open IwahoriModel (Rank)
open ArithmeticGroupCohomology (GLa GLq)
open IwahoriModel.VH (UUa UUq siegel)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace ConeRelationAtOne
open T UnitTorsionStatements SatakeSubmultiset CentralCharacterCone InflationLemmas

set_option maxHeartbeats 4000000 in
theorem relOneOf_holds : CentralCharacterCone.RelOneOf := by
  intro hCEA hConcreteClassicalityData hPts hSieg hBC hTw Rk l _ E L _ _ q U _ _ F Z hF hZ hB 𝒢 h𝒢 o Φ hΦ γ c hcz hsc
  have cellCondition := hB.cellCondition o hΦ.cl
  obtain ⟨r, d, I, pc, hdm, -, -, -, -, -, -, -, hlim⟩ :=
    hConcreteClassicalityData l (OE E) E F.ϖ F.Lc hF.coefficientConditions Rank.r (AutomorphicCohomology.middleDegree L) _ _ _ _ F.Gl.π F.Gl.s F.Gl.ιP
    (F.Pt.comapGlobalGroup (siegel L).subtype) F.PG (exU F.v₀) (.inl ()) o (monomialImages F.v₀ o) Z.C (wtU F.Lc.pl o Z.β Rank.r) (wtU F.Lc.pl o Z.η 0)
    Φ.𝔞 Z.𝔟 cellCondition hΦ.pts (by rw [generalLinearWeight_unitaryWeight, generalLinearWeight_unitaryWeight]; exact hZ.pts)
  obtain ⟨gg, ε, hg, hWt, hItp, -, hZeta⟩ := hlim U γ 1 1 hcz.mem hsc (fun e => by simp)
  have hε : ε = fun _ _ => 1 := by
    funext i e
    exact InterpolationAtOne.eq_one_of_interpolatesPowers_one hPts F.ϖ F.Lc hF.coefficientConditions _ (by simpa using hItp i e)
  subst hε
  obtain ⟨-, -, -, -, -, ⟨ee, w, hlw, hee⟩, halg, hϖm, -, -, -, hu1, -, hG, -⟩ := uFacts_holds l E F.ϖ hF.fd hF.coefficientConditions.irr
  have hf : Φ.f (PowerSeries.C F.ϖ) = MvPowerSeries.C F.ϖ := x0_C hΦ.x0 _
  rw [← hf] at hG
  obtain ⟨uu, huu⟩ := DegreeGapShift.exists_familyScalar_eq_pow_mul_unit hΦ hu1
  have hpB : ((l : ℕ) : PS E 2) ∈ Φ.𝒳₂.I := by
    rw [hΦ.ex₂.2.2, ← map_natCast (MvPowerSeries.C (σ := Fin 2) (R := OE E)) l, hlw, map_mul, map_pow]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ hϖm _ hee)
  have nM : IsTopologicallyNilpotentOn Φ.𝒳₂.I Φ.M := by rw [hΦ.ex₂.2.2]; exact MonomialModuleNilpotent.nilpotent_maximalIdeal_of_isMono hΦ.mg
  obtain ⟨D, g₂, -⟩ := hB.gc
  have hFA := (hBC hTw (OE E) _ _ _ (GLLines L Rank.r) U _ Z.Pk₂.𝒟 F.PG _ _ (PS E 2) Φ.𝒳₂ Φ.e₂ Φ.M hΦ.ex₂.1 hΦ.ex₂.2.1 nM).1 _ g₂
  obtain ⟨-, -, hmain⟩ := hCEA l _ (PS E 2) (siegel L) (GLq L Rank.r) _ _ _ (IxU Rank.r) (IxG F.Lc.V Rank.r) _ _ F.Lc.Emb
    (GLLines L Rank.r) (SiegelLinesAndSubspaces F.Gl.π) F.Gl.π F.Gl.s (F.Pt.comapGlobalGroup (siegel L).subtype) F.PG _ _ _ Z.C Φ.𝔞 Z.𝔟 (.inl ()) r (AutomorphicCohomology.middleDegree L) d Φ.f U _
    Φ.𝒳₂ IntegralDuality.InvariantDownwardFamily.all (bdP F.Gl.π) IntegralDuality.InvariantDownwardFamily.all (bdG L Rank.r) D (Z.h + 1) Z.h uu Φ.Mt Φ.M hG hΦ.ex₂.2.2 hpB (infl₂ _ _ cellCondition.sec) hFA
    (Nat.lt_succ_self _) hΦ.mt hΦ.mg
  have hrel := (hmain γ c gg (fun _ _ => 1) hcz hg hWt).2 (fun _ => 1) (hZeta (fun _ => 1) (fun v => by simp))
  rw [← huu, hdm] at hrel
  have hθ : (uX (fun n => TensorExtensionRing (OE E) (PS E 2) (F.𝒬₂.WeylInvariantLevelRing F.I n)) (Sum.inl () : IxU Rank.r) -
      Φ.𝒳₂.cA (IxU Rank.r) Φ.uB) = Φ.θP := funext fun n => rfl
  rw [hθ] at hrel
  have hphi : ∀ S, centralAnnihilatorProduct Φ.𝒳₂ (IxU Rank.r) c (fun _ : Fin (AutomorphicCohomology.middleDegree L) => (1 : ℤ_[l]ˣ)) (Φ.f 1) S =
      (cR (IxU Rank.r) c - 1) ^ S.card := by
    intro S
    have h1 : Φ.𝒳₂.cA (IxU Rank.r) (1 : PS E 2) = 1 := funext fun n => by simp [PrimeToPFunctor.cA]
    simp [centralAnnihilatorProduct, h1]
  simp only [hphi, Finset.prod_const, ← pow_mul, mul_assoc, ← pow_add] at hrel
  exact ⟨d.I₀.card, _, _, hrel⟩

end ConeRelationAtOne
end Classicality

end
end
section

namespace Classicality
namespace CentralCharacterTrivialProof
theorem cenOneOf_of_split (h1 : CentralCharacterCone.RelOneOf) (h2 : CentralCharacterCone.CenKillOf) : SatakeSubmultiset.CenOneOf :=
  CentralCharacterTrivial.cenOneOf_of h1 h2
theorem cenKillOf_holds : CentralCharacterCone.CenKillOf := fun hK hM => CentralConeAnnihilation.cenKill_of hK hM
theorem cenOneOf_holds : SatakeSubmultiset.CenOneOf := cenOneOf_of_split ConeRelationAtOne.relOneOf_holds cenKillOf_holds
end CentralCharacterTrivialProof
end Classicality
end
section

open ChangeOfWeight Filter NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld G Gal Qb)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace PointTraceAssembly
open T PointCharacterEigenvalues
theorem limitRepFrobeniusTraces_of (hU : BoundaryPointStatements.PointFactorsThroughUltrafilter) (hC : ZCh) (hP : PlF) (hF : FrC) (hE : EigenvalueSumsEqTrace) : PointReducibility.LimitRepFrobeniusTraces := by
  intro Rk l _ E L _ _ q U _ _ F Z hFo hZ hB 𝒢 h𝒢 o Φ hΦ hOut w φ hw
  have hU' := hU l E L q U F Z hFo hZ hB 𝒢 h𝒢
  have hpl := fun n => hP l E L q U F Z hFo hZ hB 𝒢 h𝒢 n (w n).1.1 (w n).1.2.1 (w n).1.2.2 (hw n).2.1
  have h1 : ∀ n, ∃ j, F.twistedPlaceIndex n j = ((LimitRepresentationStatements.indexCastTwoMul (L := L) (w n)).1.1, (LimitRepresentationStatements.indexCastTwoMul (L := L) (w n)).2.val) := fun n => by
    simpa [LimitRepresentationStatements.indexCastTwoMul, (hw n).1] using
      hFo.existsIndex n _ 1 (hpl n).2.2.2.2.2.1 (w n).1.2.2 (hpl n).2.2.2.2.2.2.2.2.2.2.2 (by have := hFo.two; omega)
  have hi : ∀ n, F.twistedPlaceIndex n (h1 n).choose = ((w n).1.1, 1) := fun n => by
    rw [(h1 n).choose_spec]; simp [LimitRepresentationStatements.indexCastTwoMul, (hw n).1]
  have hiU : ∀ n, F.iU n (LimitRepresentationStatements.indexCastTwoMul (L := L) (w n)) = MvPolynomial.X (h1 n).choose := fun n => by
    rw [UnitaryHeckeFrame.iU, dif_pos (h1 n)]
  obtain ⟨i, hI⟩ : ∃ i : ∀ n, F.𝒬t.I n, ∀ n, i n = (h1 n).choose := ⟨_, fun _ => rfl⟩
  have hi' : ∀ n, F.twistedPlaceIndex n (i n) = ((w n).1.1, 1) := fun n => by rw [hI n]; exact hi n
  have hiU' : ∀ n, F.iU n (LimitRepresentationStatements.indexCastTwoMul (L := L) (w n)) = MvPolynomial.X (i n) := fun n => by rw [hI n]; exact hiU n
  unfold UnitaryHeckeFrame.yT
  rw [hC l E L q U F Z hFo hZ hB 𝒢 h𝒢 o Φ hΦ]
  simp only [hiU']
  have hr2 := hFo.two
  have cvt : ∀ n (w' : Pl L) (a : ℕ) (b : Bool) (x' : F.𝒬₂.R F.I n), IsHeckeOperatorElement F.𝒬₂ F.ix₂ F.I n w' a b x' →
      ∃ u : F.𝒬₂.WeylInvariantLevelRing F.I n, InvariantRing.val _ _ u = x' ∧
        ((a = 0 ∧ u = 1) ∨ ∃ j, F.ix₂ n j = (w', a, b) ∧ u = F.𝒬₂.tW F.I n (MvPolynomial.X j)) := by
    rintro n w' a b x' (⟨ha, rfl⟩ | ⟨j, hj, rfl⟩)
    · exact ⟨1, map_one _, Or.inl ⟨ha, rfl⟩⟩
    · exact ⟨_, rfl, Or.inr ⟨j, hj, rfl⟩⟩
  have hop : ∀ n, ∃ u0 u1 v0 v1 : F.𝒬₂.WeylInvariantLevelRing F.I n,
      ((0 = 0 ∧ u0 = 1) ∨ ∃ j, F.ix₂ n j = ((w n).1.1, 0, true) ∧ u0 = F.𝒬₂.tW F.I n (MvPolynomial.X j)) ∧
      ((1 = 0 ∧ u1 = 1) ∨ ∃ j, F.ix₂ n j = ((w n).1.1, 1, true) ∧ u1 = F.𝒬₂.tW F.I n (MvPolynomial.X j)) ∧
      ((0 = 0 ∧ v0 = 1) ∨ ∃ j, F.ix₂ n j = (cP (w n).1.1, 0, false) ∧ v0 = F.𝒬₂.tW F.I n (MvPolynomial.X j)) ∧
      ((1 = 0 ∧ v1 = 1) ∨ ∃ j, F.ix₂ n j = (cP (w n).1.1, 1, false) ∧ v1 = F.𝒬₂.tW F.I n (MvPolynomial.X j)) ∧
      Z.ρW n (F.𝒬t.tW F.I n (MvPolynomial.X (i n))) =
        u0 * v1 + ((Ideal.absNorm (w n).1.1.asIdeal : ℕ) : F.𝒬₂.WeylInvariantLevelRing F.I n) ^ Rank.r * u1 * v0 := by
    intro n
    obtain ⟨x, y, hxy, hρ⟩ := hZ.rho.op n (i n)
    rw [hi' n] at hxy hρ
    obtain ⟨u0, e0, h0⟩ := cvt n _ 0 true _ (hxy 0 (Nat.zero_le _)).1
    obtain ⟨u1, e1, h1'⟩ := cvt n _ 1 true _ (hxy 1 (by omega)).1
    obtain ⟨v0, f0, g0⟩ := cvt n _ 0 false _ (hxy 0 (Nat.zero_le _)).2
    obtain ⟨v1, f1, g1⟩ := cvt n _ 1 false _ (hxy 1 (by omega)).2
    refine ⟨u0, u1, v0, v1, h0, h1', g0, g1, ?_⟩
    have hv : Function.Injective (InvariantRing.val _ _ : F.𝒬₂.WeylInvariantLevelRing F.I n →+* F.𝒬₂.R F.I n) := Subtype.val_injective
    apply hv
    have e : InvariantRing.val _ _ (F.𝒬t.tW F.I n (MvPolynomial.X (i n))) = F.𝒬t.op F.I n (i n) := rfl
    rw [hZ.rhoW n, e, hρ, BlockTraceEigenvalues.sum_one _ (by omega), map_add, map_mul, map_mul, map_mul, map_pow, map_natCast, e0, e1, f0, f1]
    simp
  choose u0 u1 v0 v1 hu0 hu1 hv0 hv1 hρ using hop
  simp only [hρ]
  have hsplit : (fun n => (MvPolynomial.C (u0 n * v1 n + ((Ideal.absNorm (w n).1.1.asIdeal : ℕ) : F.𝒬₂.WeylInvariantLevelRing F.I n) ^ Rank.r *
      u1 n * v0 n) : MvPolynomial (IxG F.Lc.V Rank.r) (F.𝒬₂.WeylInvariantLevelRing F.I n))) =
      (fun n => MvPolynomial.C (u0 n)) * (fun n => MvPolynomial.C (v1 n)) +
      (fun n => ((Ideal.absNorm (w n).1.1.asIdeal : ℕ) : MvPolynomial (IxG F.Lc.V Rank.r) (F.𝒬₂.WeylInvariantLevelRing F.I n))) ^ Rank.r *
        (fun n => MvPolynomial.C (u1 n)) * (fun n => MvPolynomial.C (v0 n)) := by
    funext n; simp [map_add, map_mul, map_pow, map_natCast]
  rw [hsplit, map_add, map_mul, map_mul, map_mul, map_pow]
  have zeq : ∀ b b' : ∀ n, MvPolynomial (IxG F.Lc.V Rank.r) (F.𝒬₂.WeylInvariantLevelRing F.I n), (∀ᶠ n in (U : Filter ℕ), b n = b' n) →
      Z.ζ b = Z.ζ b' := fun b b' h => sub_eq_zero.1 (by rw [← map_sub]; exact hU' _ (h.mono fun n hn => by simp [hn]))
  have hFr' : ∀ n, FrAt (cP (w n).1.1) (𝒢.cx * φ n * 𝒢.cx⁻¹) := fun n => hF l E L q U F Z hFo hZ hB 𝒢 h𝒢 _ _ (hw n).2.2
  have hinv : (fun n => (𝒢.cx * φ n * 𝒢.cx⁻¹)⁻¹) = fun n => 𝒢.cx * (φ n)⁻¹ * 𝒢.cx⁻¹ := funext fun n => by group
  have hIG : IsGaloisSequence L fun n => (φ n)⁻¹ := LimitRepresentationAssembly.isGaloisSequence_frobenius_inv fun n => (hw n).2.2
  have hIG' : IsGaloisSequence L fun n => 𝒢.cx * (φ n)⁻¹ * 𝒢.cx⁻¹ := hinv ▸ LimitRepresentationAssembly.isGaloisSequence_frobenius_inv hFr'
  have hseq : ∀ n, (((𝒢.χ (𝒢.cx * (φ n)⁻¹ * 𝒢.cx⁻¹) : (Ol l)ˣ) : Ol l) : Ql l) = (((𝒢.χ (φ n)⁻¹ : (Ol l)ˣ) : Ol l) : Ql l) := fun n => by
    have e1 := h𝒢.chi.2.2 _ _ (hpl n).2.2.2.2.1 (hFr' n)
    have e2 := h𝒢.chi.2.2 _ _ (hpl n).2.2.2.1 (hw n).2.2
    rw [show 𝒢.cx * (φ n)⁻¹ * 𝒢.cx⁻¹ = (𝒢.cx * φ n * 𝒢.cx⁻¹)⁻¹ by group, e1, e2, (hpl n).2.2.1]
  have hχ : 𝒢.χU (fun n => 𝒢.cx * (φ n)⁻¹ * 𝒢.cx⁻¹) = 𝒢.χU (fun n => (φ n)⁻¹) :=
    Units.ext (tendsto_nhds_unique ((h𝒢.chU _ hIG').congr hseq) (h𝒢.chU _ hIG))
  have vN : Z.ζ (fun n => ((Ideal.absNorm (w n).1.1.asIdeal : ℕ) : MvPolynomial (IxG F.Lc.V Rank.r) (F.𝒬₂.WeylInvariantLevelRing F.I n))) =
      ((𝒢.χU fun n => (φ n)⁻¹ : (Ql l)ˣ) : Ql l) := by
    refine PointValueLimit.zetaLim_of hZ hU' _ _ fun K => ?_
    have hl0 : (0 : ℝ) < ‖(l : Ql l)‖ ^ K :=
      pow_pos (norm_pos_iff.2 (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)) K
    filter_upwards [Metric.tendsto_nhds.1 (h𝒢.chU _ hIG) _ hl0] with n hn
    have e2 := h𝒢.chi.2.2 _ _ (hpl n).2.2.2.1 (hw n).2.2
    rw [dist_eq_norm, e2] at hn
    exact le_of_lt (by simpa using hn)
  have vu1 : Z.ζ (fun n => MvPolynomial.C (u1 n)) = (𝒢.ρ fun n => (φ n)⁻¹).val.trace := by
    have h := fun n => (hu1 n).resolve_left (by simp)
    choose j hj hue using h
    have hk := h𝒢.hk (fun n => (w n).1.1) φ 1 true j fun n => ⟨(hpl n).1, (hw n).2.2, hj n⟩
    have e : (fun n => MvPolynomial.C (u1 n)) = fun n => F.tG n (MvPolynomial.X (j n)) := funext fun n => by rw [hue n]; rfl
    rw [e, ← (hE l _ (𝒢.ρ fun n => (φ n)⁻¹) 1).1]
    simpa using hk
  have vv1 : Z.ζ (fun n => MvPolynomial.C (v1 n)) = ((𝒢.χU fun n => (φ n)⁻¹ : (Ql l)ˣ) : Ql l) ^ (Rank.r - 1) *
      ((𝒢.ρ fun n => 𝒢.cx * (φ n)⁻¹ * 𝒢.cx⁻¹)⁻¹).val.trace := by
    have h := fun n => (hv1 n).resolve_left (by simp)
    choose j hj hue using h
    have hk := h𝒢.hk (fun n => cP (w n).1.1) (fun n => 𝒢.cx * φ n * 𝒢.cx⁻¹) 1 false j fun n => ⟨(hpl n).2.1, hFr' n, hj n⟩
    have e : (fun n => MvPolynomial.C (v1 n)) = fun n => F.tG n (MvPolynomial.X (j n)) := funext fun n => by rw [hue n]; rfl
    rw [e, ← (hE l _ (𝒢.ρ fun n => 𝒢.cx * (φ n)⁻¹ * 𝒢.cx⁻¹) _).2, ← hχ]
    simp only [hinv] at hk
    simpa using hk
  have zval : ∀ (w' : ℕ → Pl L) (φ'' : ℕ → G) (b : Bool) (u : ∀ n, F.𝒬₂.WeylInvariantLevelRing F.I n),
      (∀ n, w' n ∈ 𝒢.W n ∧ FrAt (w' n) (φ'' n) ∧ w' n ∉ F.S ∧ cP (w' n) ≠ w' n ∧ ∀ a, w' n ≠ F.Λ₂.w n a) →
      (∀ n, (0 = 0 ∧ u n = 1) ∨ ∃ j, F.ix₂ n j = (w' n, 0, b) ∧ u n = F.𝒬₂.tW F.I n (MvPolynomial.X j)) →
      Z.ζ (fun n => MvPolynomial.C (u n)) = 1 := by
    intro w' φ'' b u hw' hu
    by_cases hA : ∀ᶠ n in (U : Filter ℕ), u n = 1
    · rw [← map_one Z.ζ]
      exact zeq _ _ (hA.mono fun n hn => by simp [hn])
    · have hB' : ∀ᶠ n in (U : Filter ℕ), ¬ u n = 1 := Ultrafilter.eventually_not.2 hA
      have hex : ∀ n, ∃ j, F.ix₂ n j = (w' n, 0, b) ∧ (¬ u n = 1 → u n = F.𝒬₂.tW F.I n (MvPolynomial.X j)) := fun n => by
        rcases hu n with ⟨-, h⟩ | ⟨j, hj, h⟩
        · obtain ⟨j, hj⟩ := hFo.all₂ n (w' n) 0 b (hw' n).2.2.1 (hw' n).2.2.2.1 (hw' n).2.2.2.2 (Nat.zero_le _)
          exact ⟨j, hj, fun h' => absurd h h'⟩
        · exact ⟨j, hj, fun _ => h⟩
      choose j hj hue using hex
      have hk := h𝒢.hk w' φ'' 0 b j fun n => ⟨(hw' n).1, (hw' n).2.1, hj n⟩
      simp [Multiset.esymm] at hk
      rw [← hk]
      exact zeq _ _ (hB'.mono fun n hn => by rw [hue n hn]; rfl)
  have vu0 : Z.ζ (fun n => MvPolynomial.C (u0 n)) = 1 :=
    zval (fun n => (w n).1.1) φ true u0 (fun n => ⟨(hpl n).1, (hw n).2.2, (hpl n).2.2.2.2.2.1, (w n).1.2.2,
      (hpl n).2.2.2.2.2.2.2.2.2.1⟩) hu0
  have vv0 : Z.ζ (fun n => MvPolynomial.C (v0 n)) = 1 :=
    zval (fun n => cP (w n).1.1) (fun n => 𝒢.cx * φ n * 𝒢.cx⁻¹) false v0 (fun n => ⟨(hpl n).2.1, hFr' n,
      (hpl n).2.2.2.2.2.2.1, by rw [(hpl n).2.2.2.2.2.2.2.1]; exact (hpl n).2.2.2.2.2.2.2.2.1.symm,
      (hpl n).2.2.2.2.2.2.2.2.2.2.1⟩) hv0
  rw [vN, vu1, vv1, vu0, vv0]
  unfold PointGaloisData.r₀
  rw [BlockTraceEigenvalues.tr_blk, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_transpose]
  simp only [Units.val_pow_eq_pow_val, smul_eq_mul]
  ring
end PointTraceAssembly
end Classicality
end
end
section

open NumberField
open AdelicSymplecticBasics (Pl)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace ComparisonPlaceInclusion
open T PointCharacterEigenvalues
theorem plF_holds : PlF := by
  intro Rk l _ E L _ _ q U _ _ F Z hFo hZ hB 𝒢 h𝒢 n w hwS hcw hA
  obtain ⟨S₀, hS₀, hsh⟩ := hFo.lev.shp
  have hSn : ∀ x, x ∉ F.PlacesWithAuxiliary n → x ∉ F.S ∧ ∀ a, x ≠ F.Λ.w n a ∧ x ≠ cP (F.Λ.w n a) := fun x hx => by
    simp only [UnitaryHeckeFrame.PlacesWithAuxiliary, WeightedShifting.addTaylorWilesPlaces, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, not_or, not_exists] at hx
    exact ⟨hx.1.1, fun a => ⟨fun h => hx.1.2 a h.symm, fun h => hx.2 a h.symm⟩⟩
  have hcc : cP (cP w) = w := UnitaryLift.conjPlace_conjPlace₆ w
  have hcS : cP w ∉ F.PlacesWithAuxiliary n := fun h => by
    have h' : cP w ∈ F.PlacesWithAuxiliary n := h
    simp only [UnitaryHeckeFrame.PlacesWithAuxiliary, WeightedShifting.addTaylorWilesPlaces, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at h'
    apply hwS
    simp only [UnitaryHeckeFrame.PlacesWithAuxiliary, WeightedShifting.addTaylorWilesPlaces, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    rcases h' with (h' | ⟨a, ha⟩) | ⟨a, ha⟩
    · exact Or.inl (Or.inl (hcc ▸ (hsh.split _ h').2))
    · exact Or.inr ⟨a, by rw [ha, hcc]⟩
    · exact Or.inl (Or.inr ⟨a, by rw [← UnitaryLift.conjPlace_conjPlace₆ (F.Λ.w n a), ha, hcc]⟩)
  have hov : ∀ x, x ∉ F.PlacesWithAuxiliary n → x ∉ UnitaryTraceFormula.ovP L l := fun x hx h =>
    (hSn x hx).1 (hsh.sub (by rw [← Finset.mem_coe, hS₀]; exact h))
  have hL2 : ∀ x, x ∉ F.PlacesWithAuxiliary n → ∀ a, x ≠ F.Λ₂.w n a := fun x hx a => by
    induction a using Fin.addCases with
    | left i => obtain ⟨h, -⟩ := hFo.dbl.fst n i; rw [← h]; exact ((hSn x hx).2 i).1
    | right i => obtain ⟨h, -⟩ := hFo.dbl.snd n i; rw [← h]; exact ((hSn x hx).2 i).2
  refine ⟨⟨hwS, hcw, hA.1, hA.2⟩, ⟨hcS, by rw [hcc]; exact Ne.symm hcw, UnitarySimilitudeShimura.E.splitE_c h𝒢.base.1.iq hA.1, ?_⟩,
    ArithmeticGroupCohomology.LatticeHeightProductFormula.absNorm_cPl w, hov w hwS, hov _ hcS, (hSn w hwS).1, (hSn _ hcS).1, hcc, hcw, hL2 w hwS, hL2 _ hcS, (hSn w hwS).2⟩
  rw [show cP w = AutomorphyLiftingStatement.conjPlace L w from rfl, ArithmeticGroupCohomology.LatticeHeightProductFormula.absNorm_cPl]; exact hA.2
end ComparisonPlaceInclusion
end Classicality
end
end
