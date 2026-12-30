import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.WeylOperatorsOnQuotients
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.MatricesUnderExtension
import Gln.Reciprocity.RegularWeight.PadicGroups.Iwahori.LocalDatum
import Gln.Reciprocity.RegularWeight.Families.LimitPoints.EndpointStatement
import Gln.Reciprocity.RegularWeight.AutomorphicForms.CohomologyVanishing.IntegersDiscreteValuation
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.ResidueFields.RootResidues
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.KernelMapStatements
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.CochainTowers.CoefficientBaseChange
import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.Defs
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.LevelIdeal
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.CosetSums.RightCosetRepresentatives
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.Topology
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.CochainTowers.QuasiIsomorphismBaseChange
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.CochainTowers.ScalarComposite
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.NormFunctor.ExactnessAtOneLevel
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.UnitRoots
import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryCuspForms.KernelIntertwining
import Gln.Reciprocity.RegularWeight.ClassFieldTheory.RayClassCharacters.UnitRankSurjection
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.EquivariantCochainMaps
import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryCuspForms.CentralOperators
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.LeviOccurrence
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Annihilators.LevelAnnihilation
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SiegelParabolic.ConjugatePlaces
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SiegelParabolic.BlockCalculus
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SiegelParabolic.PickExistence
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SiegelParabolic.OccurrenceIdealTransfer
import Gln.Reciprocity.RegularWeight.PadicGroups.Iwahori.IdentityTheorem
import Gln.Reciprocity.RegularWeight.Analysis.PowerSeries.DecayInterpolation
import Gln.Reciprocity.RegularWeight.Families.Classicality.ConeAnnihilation
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.CoefficientMaps
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.AdditiveMaps
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.SmallSlope
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.KonigLemma
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.MultiplicationCone
import Gln.Reciprocity.RegularWeight.Families.CoefficientRings.MatrixDivisibility
section

open CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
open KernelInducedMap LaurentIntertwiner InducedMapEquivariance InducedMapNaturality in
theorem kerMap_holds : T.KerMap := by
  intro hDesc O A Γ F ℋ Z _ _ _ _ _ _ _ _ _ l q m h U Λ 𝒬 J η c Pk ℋ' Z' _ _ _ 𝒬' Pk' k hm hk
  have hP : ∀ n z, IsIntertwined (tC Pk.hC Pk'.hC hk) n (𝒬.P J η c n z) (𝒬'.P J η c n z) := fun n z => itw_tC_P Pk.hC Pk'.hC hk η c n z
  refine ⟨tC Pk.hC Pk'.hC hk, tD Pk Pk' hk hP, { val := fun n X x => kernelMap_eq_kernelSum Pk.hC Pk'.hC hk n X x, natC := natC Pk Pk' hk, nat := normKernelMap_natural Pk Pk' hk hP, cls := fun n X v x hv => i_tD_eq_clsE_tC Pk Pk' hk hP n X v x hv, gen := fun n => ⟨fun a => itw_tC_o Pk.hC Pk'.hC hk n a, fun z => ⟨itw_tC_delta Pk.hC Pk'.hC hk n z, itw_tC_t Pk.hC Pk'.hC hk n z, itw_tC_t_inv Pk.hC Pk'.hC hk n z⟩, fun i i' hop => itw_tC_op_of_kerOp Pk.hC Pk'.hC hk n i i' hop⟩, inv := fun n r r' hr => isIntertwined_normKernelMap Pk Pk' hk hP n r r' hr, lev := fun n X hX hη v => g_tD_eq_kerZ_g Pk Pk' hk hP n X hX hη hη v }⟩
theorem packageRestriction_holds : T.PackageRestriction := by
  intro O A Γ F ℋ Z _ _ _ _ _ _ _ _ _ l q m h U Λ 𝒬 J η c Pk Γ' _ _ φ hφ
  have hC := Pk.hC
  have hE := Pk.hE
  have hD := Pk.hD
  refine ⟨{ 𝒞 := Pk.𝒞.inf φ, e := Pk.e, hC := ?_, ℰ := Pk.ℰ.inf φ, hE := ?_, 𝒟 := Pk.𝒟.inf φ, s := Pk.s, i := Pk.i,
              hD := ?_, weylOperator₃ := Pk.weylOperator₃, g := Pk.g, g_inj := Pk.g_inj, g_val := Pk.g_val }, rfl, rfl⟩
  · refine { I := hC.I, κ := hC.κ, s := hC.s, inj := hC.inj, rng := hC.rng, nat := fun n X Y f x z => hC.nat n f x z, act := ?_, operatorDatum := hC.operatorDatum, dia := hC.dia, upOperator := hC.upOperator }
    intro n X γ x z
    exact (hC.act n X (φ γ) x z).trans (by rw [hφ γ⁻¹ z, map_inv]; rfl)
  · refine { s := hE.s, I := hE.I, κ := hE.κ, F := fun n => ?_, ct := hE.ct }
    show Pk.ℰ.F n ⋙ Rep.resFunctor φ = (Pk.𝒞.F n ⋙ Rep.resFunctor φ) ⋙ idealQuotientRepFunctor _
    rw [hE.F n]; rfl
  · refine { hs := hD.hs, I := hD.I, κ := hD.κ, s_nat := ?_, s_rho := ?_, s_smul := hD.s_smul, s_one := hD.s_one, s_mul := hD.s_mul, inj := hD.inj, rng := hD.rng, nat := ?_, rho := ?_, lin := hD.lin }
    · exact fun n w X Y f v => hD.s_nat n w f v
    · exact fun n w X γ v => hD.s_rho n w X (φ γ) v
    · exact fun n X Y f v => hD.nat n f v
    · exact fun n X γ v => hD.rho n X (φ γ) v
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField MvPolynomial IsLocalRing
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ql)
open LocalLiftingRing (Cf OE)
open ArithmeticGroupCohomology (GLa GLq)
open IwahoriModel (Rank)
open NormFunctor (LvJ IsHyperspecialOutsideLevel)
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace GLExtensionIndexMap
open ScalarExtensionStatements CoefficientFieldExtension CoefficientChangeMatrices CoefficientChangeSpanning PolynomialMapComposition
theorem modAt (hMod : T.ModEx) (hMono : T.MonomialModuleProperties) {l : ℕ} [Fact l.Prime] {E : Cf l} [IsDiscreteValuationRing (OE E)] {ϖ : OE E}
    (hO : CoefficientRingConditions l (OE E) E ϖ) (L : LocalDataAtPrime l (OE E) E) (N : ℕ) (Δ : Submonoid (L.G N)) (hΔ : Δ = L.IwahoriDominantMonoid N) (β : L.Emb → Fin N → ℤ) :
    ∃ (c : ℕ) (𝔟 : MonoidActionMatrices (PowerSeries (OE E)) Δ (L.MonomialExponent N) (PowerSeries.C ϖ) LocalDataAtPrime.deg c) (M : ProfiniteCoefficientModule (OE E) Δ), LocalDataAtPrime.Pts β 0 𝔟 ∧
      IsMono 𝔟 PowerSeries.constantCoeff Set.univ M ∧ IsTopologicallyNilpotentOn (Ideal.span {ϖ}) M := by
  subst hΔ
  obtain ⟨C₀, M₀, -, H⟩ := hMod l (OE E) E ϖ L hO N
  obtain ⟨𝔟, h𝔟⟩ := H C₀ le_rfl β 0 fun _ _ => dvd_zero _
  have hG : CompleteLocalCoefficient (OE E) (PowerSeries.constantCoeff (PowerSeries.C ϖ)) := by
    rw [PowerSeries.constantCoeff_C]
    exact ⟨inferInstance, hO.cpl, hO.fin, hO.irr.not_isUnit, mem_nonZeroDivisors_of_ne_zero hO.irr.ne_zero⟩
  obtain ⟨⟨M, hM⟩, -, h3, -⟩ := hMono _ (OE E) _ _ _ _ _ 𝔟 PowerSeries.constantCoeff hG
  exact ⟨C₀, 𝔟, M, h𝔟, hM, hO.irr.maximalIdeal_eq ▸ (h3 _ M hM).1⟩
variable [Rank] {l : ℕ} [Fact l.Prime] {E E' : Cf l} (hle : E ≤ E') {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {Λ : AuxiliaryLocalData L l q U} {𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)}
def glExt (X : GLmLevelInput l E L Λ 𝒬) (hϖ) : Glob (lcExt hle X.Lc hϖ) X.pv X.κ :=
  ⟨X.Gl.jU, X.Gl.hjU, X.Gl.prA, X.Gl.isSiegelProjectionA, X.Gl.π, X.Gl.hπ, X.Gl.sA, X.Gl.hsA, X.Gl.s, X.Gl.hs, X.Gl.jG, X.Gl.hjG, X.Gl.ιP, X.Gl.hιP⟩
def zExt (X : GLmLevelInput l E L Λ 𝒬) (hϖ : ∀ e (y : OE E'), algebraMap (OE E') E' y =
      IntermediateField.inclusion hle (X.Lc.τ e (X.Lc.ϖ (X.Lc.pl e))) → ¬ IsUnit y) (ϖ' : OE E')
    (Pk' : CochainPackage 𝒬 (Ideal.span {ϖ'}) (GLq L Rank.r) (AdelicGLBiSet L Rank.r) (fun i => coeffIntegersInclusion hle (X.η i)) (cStd (OE E') q Rank.r))
    (ζ' : (∀ n, MvPolynomial (IxG X.Lc.V Rank.r) (𝒬.WeylInvariantLevelRing (Ideal.span {ϖ'}) n)) →+* Ql l) (h' : ℕ) (u' : (OE E')ˣ) : GLmLevelInput l E' L Λ 𝒬 :=
  ⟨ϖ', lcExt hle X.Lc hϖ, X.pv, X.κ, glExt hle X hϖ, X.v₀, X.PG, fun i => coeffIntegersInclusion hle (X.η i), Pk', X.β, ζ', h', u'⟩
theorem indexMapOfEquiv_refl {V : Type} {m : ℕ} (a : IxG V m) : indexMapOfEquiv (Equiv.refl V) a = a := by
  rcases a with a | a | a <;> rfl
theorem related_scalarExtension (X : GLmLevelInput l E L Λ 𝒬) (hϖ) (ϖ' : OE E') (Pk') (ζ') (h' : ℕ) (u' : (OE E')ˣ) (ix : ∀ n, 𝒬.I n → Pl L × ℕ × Bool)
    (J : LvJ L Rank.r) {ρ} (hρ : 𝒬.IsCoeffBaseChange X.I (Ideal.span {ϖ'}) (coeffIntegersInclusion hle) ρ) (hζ : ∀ b, ζ' (piMvPolynomialMap _ ρ b) = X.ζ b)
    (hT : ∀ i i', (∀ n, ix n (i n) = ix n (i' n)) → X.vT i' = X.vT i) (hu : coeffIntegersInclusion hle (X.ϖ ^ X.h * X.u₀) = ϖ' ^ h' * u') :
    IsLevelInputExtension X (zExt hle X hϖ ϖ' Pk' ζ' h' u') ix ix (Equiv.refl _) (Equiv.refl _) where
  le := hle
  pv v := ⟨rfl, rfl⟩
  d v := rfl
  v0 := rfl
  pl e := rfl
  emb e x := rfl
  pi e := rfl
  β e b := rfl
  η i := rfl
  u := congrArg (fun x : OE E' => (x : Ql l)) hu.symm
  vU a := by
    refine Eq.trans ?_ ((hζ fun _ => MvPolynomial.X a).trans 
      (congrArg (fun b : IxG X.Lc.V Rank.r => X.ζ fun _ => MvPolynomial.X b) (indexMapOfEquiv_refl (V := X.Lc.V) a).symm))
    exact congrArg ζ' (funext fun n => (map_X _ a).symm)
  vT i i' h := by
    refine Eq.trans ?_ ((hζ _).trans (hT i i' h))
    refine congrArg ζ' (funext fun n => ?_)
    exact (congrArg C (BaseChangeEigensystem.map_X_image_of_isCoeffBaseChange hρ n (i' n)).symm).trans (map_C _ _).symm
  vE i k a h y hy := by
    choose x hx using fun n => BaseChangeEigensystem.isE_ex 𝒬 X.I n i k
    refine Eq.trans ?_ ((hζ _).trans (h x hx))
    refine congrArg ζ' (funext fun n => ?_)
    exact (congrArg C (BaseChangeEigensystem.map_eq_of_isCoeffBaseChange hρ n i k (x n) (y n) (hx n) (hy n)).symm).trans (map_C _ _).symm
end GLExtensionIndexMap
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField MvPolynomial IsLocalRing
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ql)
open LocalLiftingRing (Cf OE)
open ArithmeticGroupCohomology (GLa GLq)
open IwahoriModel (Rank)
open NormFunctor (LvJ IsHyperspecialOutsideLevel)
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace ScalarExtensionOfLevelInput
open ScalarExtensionStatements CoefficientFieldExtension CoefficientChangeMatrices CoefficientChangeSpanning PolynomialMapComposition GLExtensionIndexMap
theorem mem_of_kills_of_not_zeroAt (hLaw : T.TwLaw) {R : ℕ → Type} [∀ n, CommRing (R n)] {U : Ultrafilter ℕ} {T : ComplexTower₂ R} {j : ℕ} {b : ∀ n, R n}
    {z : Ideal (∀ n, R n)} (hz : ¬ ZeroAt z (T.L U j)) (hk : T.KillsCohomology₂ U j b) : b ∈ z := by
  by_contra hn
  exact hz fun x => ⟨b, hn, (hLaw R U).2.2.2.1 T j b hk x⟩
variable [Rank] {l : ℕ} [Fact l.Prime] {E E' : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {Λ : AuxiliaryLocalData L l q U} {𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)} [IsDiscreteValuationRing (OE E)]
theorem vT_eq_of_index_eq (hLev : T.LevelChange) (hKer : T.KerMap) (hLaw : T.TwLaw) (X : GLmLevelInput l E L Λ 𝒬) (J : LvJ L Rank.r) (S : Finset (Pl L))
    (ix : ∀ n, 𝒬.I n → Pl L × ℕ × Bool) (hr : 0 < Rank.r) (hok : X.Ok J) (hgl : GeneralLinearGlobalData 𝒬 J ix) (hgood : IsHyperspecialOutsideLevel l J S)
    (i i' : ∀ n, 𝒬.I n) (h : ∀ n, ix n (i n) = ix n (i' n)) : X.vT i' = X.vT i := by
  obtain ⟨c, η₀, 𝔟, M₀, -, -, j, hz⟩ := hok.occ
  have hl : (l : OE E) ∈ Ideal.span {X.ϖ} := hok.coefficientConditions.irr.maximalIdeal_eq ▸ hok.coefficientConditions.pm
  obtain ⟨ρ, h1, -, h3⟩ := (hLev hKer L Rank.r l q q U Λ 𝒬 J S ix (OE E) (OE E) _ _ (Ideal.span {X.ϖ}) X.η _ X.Pk X.PG X.Gl.jG hr hgl hgood
    hok.generalLinearAtP₂ (fun a => Ideal.mem_span_singleton.2 (hok.eta a)) hl 𝒬 J ix X.Pk hgl).2 rfl (fun n x => if x = i n then i' n else x)
    fun n x => by
      split_ifs with e
      · rw [e, h]
      · rfl
  let b : ∀ n, MvPolynomial (IxG X.Lc.V Rank.r) (𝒬.WeylInvariantLevelRing X.I n) :=
    (fun n => C (𝒬.tW X.I n (MvPolynomial.X (i' n)))) - fun n => C (𝒬.tW X.I n (MvPolynomial.X (i n)))
  have hb : piMvPolynomialMap _ ρ b = 0 := funext fun n => by
    show MvPolynomial.map (ρ n) (C (𝒬.tW X.I n (MvPolynomial.X (i' n))) - C (𝒬.tW X.I n (MvPolynomial.X (i n)))) = 0
    rw [map_sub, map_C, map_C, h1, h1, rename_X, rename_X, if_pos rfl, ite_self, sub_self]
  have hk := (h3 (GLLines L Rank.r) IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp M₀ (X.Pk.𝒟.th (.inl ()) (X.ϖ ^ X.h * X.u₀)) j b).2 (by
    rw [hb]
    exact fun _ => Eventually.of_forall fun n x => zero_smul _ x)
  have : X.ζ b = 0 := mem_of_kills_of_not_zeroAt hLaw hz hk
  rw [map_sub, sub_eq_zero] at this
  exact this
theorem scal (hBC : T.BaseCh) (hLaw : T.TwLaw) (hMaps : T.TwMaps) (hMod : T.ModEx) (hMono : T.MonomialModuleProperties) (hP : T.PtsId) (hG : CoeffIntegersEmbeddings)
    [IsDiscreteValuationRing (OE E')] (hle : E ≤ E') (fd : FiniteDimensional ℚ_[l] E') (hn : Normal ℚ_[l] E') (X : GLmLevelInput l E L Λ 𝒬)
    (J : LvJ L Rank.r) (ix : ∀ n, 𝒬.I n → Pl L × ℕ × Bool) (hok : X.Ok J) (hv : ∀ b, X.ζ b ∈ OE E')
    (hT : ∀ i i', (∀ n, ix n (i n) = ix n (i' n)) → X.vT i' = X.vT i)
    (hPk : ∀ (ϖ' : OE E') (η' : Fin q → OE E'), Irreducible ϖ' → (∀ i, ϖ' ∣ η' i) →
      Nonempty (CochainPackage 𝒬 (Ideal.span {ϖ'}) (GLq L Rank.r) (AdelicGLBiSet L Rank.r) η' (cStd (OE E') q Rank.r))) :
    ∃ (X' : GLmLevelInput l E' L Λ 𝒬) (eV : _) (eE : _), X'.Ok J ∧ (∀ b, X'.ζ b ∈ OE E') ∧ IsLevelInputExtension X X' ix ix eV eE := by
  obtain ⟨ϖ', hi⟩ := IsDiscreteValuationRing.exists_irreducible (OE E')
  have hO' : CoefficientRingConditions l (OE E') E' ϖ' := PhiModuleTheory.CoefficientIntegersDVR.coeffIntegers_admissible_of_irreducible E' (fun _ => rfl) (fun _ => rfl) fd ϖ' hi
  have hϖ := hϖ_of IntegralDuality.nUnit hle X.Lc
  have hϖd := hϖ_of IntegralDuality.nUnit hle X.Lc.dbl
  have hη : ∀ i, ϖ' ∣ coeffIntegersInclusion hle (X.η i) := fun i => (dvd_inc hle IntegralDuality.nUnit hok.coefficientConditions.irr hi).trans (map_dvd _ (hok.eta i))
  obtain ⟨Pk'⟩ := hPk ϖ' _ hi hη
  obtain ⟨d, e, p, r, hp, he, hr, hr1⟩ := IntegralDuality.scalB l E E' hle fd
  have h0 : coeffIntegersInclusion hle (X.ϖ ^ X.h * X.u₀) ≠ 0 := fun k =>
    mul_ne_zero (pow_ne_zero _ hok.coefficientConditions.irr.ne_zero) X.u₀.ne_zero (inc_inj hle (k.trans (map_zero _).symm))
  obtain ⟨h', u', hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible h0 hi
  rw [mul_comm (u' : OE E')] at hu
  obtain ⟨c, η₀, 𝔟, M₀, hpts, hM, j, hz⟩ := hok.occ
  obtain ⟨c', 𝔟', M', hpts', hM', hN⟩ := modAt hMod hMono hO' (lcExt hle X.Lc.dbl hϖd) Rank.r X.PG.Δ hok.kg.2 X.β
  have hm := matEq hle X.Lc.dbl hϖd hP IntegralDuality.nUnit hok.coefficientConditions hO' e p hp he 𝔟 𝔟' hpts hpts'
  obtain ⟨ρ, ζ', hρ, b1, b2, b3, b4⟩ := core (Y := GLLines L Rank.r) hBC hLaw hMaps hok.coefficientConditions.irr hi X.Pk Pk' (coeffIntegersInclusion hle) (fun _ => rfl) (e := e)
    (fun y => ⟨fun k => p k y, (he y).trans (Finset.sum_congr rfl fun k _ => mul_comm _ _)⟩) r hr hr1
    (fun k x => dvd_up hle IntegralDuality.nUnit hok.coefficientConditions.irr hi) (fun k => (dvd_down hle hok.coefficientConditions.irr hi k).imp fun k' hk => hk r hr)
    (OE E').subtype (hG l E E' hle fd hn) X.PG IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp hM hM' hN hm X.ζ hok.con (.inl ()) _ _ hu j hz
  refine ⟨zExt hle X hϖ ϖ' Pk' ζ' h' u', _, _, ⟨fd, hO', ⟨hok.loc.inj, hok.loc.mem, hok.loc.sep, hok.loc.int, hok.loc.bas⟩, hok.generalLinearAtP₂,
    hok.kg, hok.tg, hη, b2, c', 0, 𝔟', M', hpts', hM', j, b4⟩, fun b => ?_, related_scalarExtension hle X hϖ ϖ' Pk' ζ' h' u' ix J hρ b1 hT hu⟩
  obtain ⟨x, hx⟩ := b3 b
  show ζ' b ∈ _
  rw [hx]
  exact sum_mem fun k _ => mul_mem (e k).2 (hv _)
end ScalarExtensionOfLevelInput
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField IsLocalRing
open AutomorphyLiftingStatement (Ql)
open LocalLiftingRing (Cf OE)
open ArithmeticGroupCohomology (GLa GLq)
open IwahoriModel (Rank)

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
theorem zScal_of (hH : T.PackageOfSlowGrowth) (hC : T.CEx) (hPk : T.PackageExists) (hQ : T.AuxiliaryLevelDataExists) (hLev : T.LevelChange) (hKer : T.KerMap) (hBC : T.BaseCh)
    (hMod : T.ModEx) (hMono : T.MonomialModuleProperties) (hP : T.PtsId) (hLaw : T.TwLaw) (hMaps : T.TwMaps) : UnitPolynomialStatements.ExtendScalarsOfLevelInput := by
  intro l q _
  obtain ⟨n₀, h⟩ := hH hC hPk l q
  refine ⟨n₀, ?_⟩
  intro _ E L _ _ U _ Λ 𝒬 X J S ix hsl hr hok hgl hgood hS1 hS2 hS3 E0 E₁ hE0 hE₁ hint
  have := hok.fd
  let E₂ : Cf l := E₁ ⊔ E0 ⊔ E
  let E' : Cf l := IntermediateField.normalClosure ℚ_[l] E₂ (Ql l)
  have fd : FiniteDimensional ℚ_[l] E' := normalClosure.is_finiteDimensional ℚ_[l] E₂ (Ql l)
  have hn : Normal ℚ_[l] E' := normalClosure.normal ℚ_[l] E₂ (Ql l)
  have hle : E₂ ≤ E' := IntermediateField.le_normalClosure E₂
  have hd := PhiModuleTheory.CoefficientIntegersDVR.isDiscreteValuationRing_coeffIntegers₂ E' fd
  have h0 : E0 ≤ E' := le_trans (le_trans le_sup_right le_sup_left) hle
  obtain ⟨-, ht, hc, -⟩ := hQ.1 L Rank.r l q U Λ J S hgood fun n => ⟨hgl.inj n, fun i => (hS2 n i).1⟩
  obtain ⟨X', eV, eE, h1, h2, h3⟩ := ScalarExtensionOfLevelInput.scal hBC hLaw hMaps hMod hMono hP IntegralDuality.scalG (le_trans le_sup_right hle) fd hn X J ix hok
    (fun b => CoefficientFieldExtension.coeffIntegers_mono₂ h0 (hint b)) (ScalarExtensionOfLevelInput.vT_eq_of_index_eq hLev hKer hLaw X J S ix hr hok hgl hgood) fun ϖ' η' hi hη =>
      (h E' fd (OE E') (Ideal.span {ϖ'}) η' L q U Λ (fun a => Ideal.mem_span_singleton.2 (hη a))
        (fun o ho => hi.maximalIdeal_eq ▸ LocalLiftingRing.mem_lam.2 ho) hsl).2 Rank.r (GLa L Rank.r) (GLq L Rank.r) (AdelicGLBiSet L Rank.r) 𝒬 _ hr
        (ht 𝒬 ix hgl) (CoefficientChangeSpanning.eqv_std _ q Rank.r)
  exact ⟨E', hd, X', eV, eE, le_trans (le_trans le_sup_left le_sup_left) hle, h0, h1, h2, h3⟩
end Classicality

end
end
section

open ChangeOfWeight Filter IsLocalRing
open LocalLiftingRing (Cf OE)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace UniformizerPowerCancellation

theorem char_eq {l : ℕ} [Fact l.Prime] {O E : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field E] [Algebra O E]
    [Algebra ℚ_[l] E] [Algebra ℤ_[l] O] {ϖ : O} (hO : CoefficientRingConditions l O E ϖ) : ∃ (e : ℕ) (w : Oˣ), ((l : ℕ) : O) = ϖ ^ e * w ∧ 0 < e := by
  have hl0 : ((l : ℕ) : O) ≠ 0 := by
    intro h0
    have h1 : algebraMap ℚ_[l] E ((l : ℤ_[l]) : ℚ_[l]) = 0 := by
      rw [← hO.cmp, map_natCast, h0, map_zero]
    rw [PadicInt.coe_natCast] at h1
    exact (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero : ((l : ℕ) : ℚ_[l]) ≠ 0)
      ((algebraMap ℚ_[l] E).injective (h1.trans (map_zero _).symm))
  obtain ⟨n, w, hw⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hl0 hO.irr
  refine ⟨n, w, by rw [hw, mul_comm], ?_⟩
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · exfalso
    rw [h0, pow_zero, mul_one] at hw
    exact (mem_maximalIdeal _).1 hO.pm (hw ▸ w.isUnit)
  · exact h0

end UniformizerPowerCancellation

open UniformizerPowerCancellation in
theorem fibreTowerFiniteOfParts_holds (hLev : T.Lev) (hFinM : T.FinitenessAndCompactness) (hBr : T.BrF) (hOf : T.TwOf) (hLaw : T.TwLaw) (hLes : T.TowerLongExactSequence)
    (hMaps : T.TwMaps) (hCoef : T.Coef) (hFin : T.TwFin) (hNak : T.TowerNakayama) (hDep : T.TwDep) : T.FibreTowerFinite := by
  intro l _ E _ ϖ Γ 𝒢 σ Y Mo _ _ _ U R _ 𝒳 P 𝒜 ℬ D deg c 𝔟 M₀ a h u₀ hO hI hFA hM hdiag hdiv
  obtain ⟨e, hF, hact⟩ := hM
  have hϖ := hO.irr
  have := hO.cpl
  have hc := 𝔟.pos
  have hmax : maximalIdeal (OE E) = Ideal.span {ϖ} := (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ
  have hIm : 𝒳.I = maximalIdeal (OE E) := hI.trans hmax.symm
  have hϖm : ϖ ∈ maximalIdeal (OE E) := (mem_maximalIdeal _).2 hϖ.not_isUnit
  have hF' : ∀ i μ, μ ∈ M₀.F i ↔ ∀ j : (Set.univ : Set Mo), e μ j ∈ maximalIdeal (OE E) ^ ((i - deg j) / c) := hF
  have hact' : ∀ δ μ (j : (Set.univ : Set Mo)) (r : ℕ) (T : Finset (Set.univ : Set Mo)),
      (∀ l : (Set.univ : Set Mo), deg l ≤ deg j + c * r → l ∈ T) →
      ϖ ^ r ∣ e (M₀.act δ μ) j - ∑ l ∈ T, PowerSeries.constantCoeff (𝔟.a δ j l) * e μ l := fun δ μ j r T hT => by
    have := hact δ μ j r T hT
    rwa [PowerSeries.constantCoeff_C] at this
  have hdiag' : ∀ j l : Mo, j ≠ l → PowerSeries.constantCoeff (𝔟.a (P.t a) j l) = 0 := fun j l hjl => by
    rw [hdiag j l hjl, map_zero]
  have hdiv' : ∀ j : Mo, ϖ ^ deg j ∣ PowerSeries.constantCoeff (𝔟.a (P.t a) j j) := fun j => by
    have := map_dvd PowerSeries.constantCoeff (hdiv j)
    rwa [map_pow, PowerSeries.constantCoeff_C] at this
  have hdivF : ∀ i μ, μ ∈ M₀.F i → ∃ w, M₀.act (P.t a) μ = ϖ ^ (i / c) • w :=
    act_div hF' hϖ hc (fun δ j l => PowerSeries.constantCoeff (𝔟.a δ j l)) hact' 𝔟.fin (P.t a) hdiag' hdiv'
  have hinj : ∀ v : M₀.X, ϖ • v = 0 → v = 0 := smul_inj e hϖ.ne_zero
  have hNm : IsTopologicallyNilpotentOn (maximalIdeal (OE E)) M₀ := fun i =>
    ⟨i / c, Submodule.smul_le.2 fun r hr n _ => smul_mem_filtration_of_mem_pow hF' le_rfl hr n⟩
  have hNI : IsTopologicallyNilpotentOn 𝒳.I M₀ := by rw [hIm]; exact hNm
  have hSees : 𝒳.Sees M₀ := fun i => ⟨i / c, fun x hx v => smul_mem_filtration_of_mem_pow hF' le_rfl (hIm ▸ hx) v⟩
  have hSh : FibSh P a ϖ M₀ := ⟨hinj, fun i => ⟨i / c, fun v => smul_mem_filtration_of_mem_pow hF' le_rfl (Ideal.pow_mem_pow hϖm _) v,
    hdivF i, fun i' => ⟨i' + c * (i / c), fun v hv => cancel_pow hF' hϖ hc v hv⟩⟩⟩
  have hFil : CompactnessFiltrationData P a ϖ (h + 1) [] M₀ := by
    refine ⟨hinj, fun i => ⟨i + c * 1, fun v hv => cancel_pow hF' hϖ hc (k := 1) v (by rwa [pow_one])⟩,
      M₀.F (c * (h + 1)), M₀.stab _, fun v hv => ?_, ⟨c * (h + 1), Submodule.mkQ_map_self _⟩⟩
    have := hdivF _ v hv
    rwa [Nat.mul_div_cancel_left _ hc] at this
  have hBnd := (hBr _ _ _ _ _ _ _ 𝒳 P 𝒜 ℬ).1 D hFA
  obtain ⟨ee, w, hlw, he⟩ := char_eq hO
  have hTop := ((hOf _ _ _ _ _ _ _ 𝒳 P 𝒜 ℬ D hBnd).1 M₀ hNI).2.1
  refine ⟨?_, ?_, ?_⟩
  · exact ((hLaw (fun n => MvPolynomial σ (R n)) U).2.2.2.2.1 (𝒳.cy P 𝒜 ℬ M₀) (𝒳.th a (ϖ ^ h * u₀))).2.2.1 D hTop
  · exact (hFinM hOf hLes hLaw hFin hNak hDep _ _ _ _ _ _ _ 𝒳 P 𝒜 ℬ D hBnd M₀ a ϖ u₀ w (h + 1) h ee l []
      (Nat.lt_succ_self h) hlw he hϖm (by simp) hIm.le hNm hFil).1
  · intro b hb j
    have hth : 𝒳.th a (ϖ ^ h * ↑u₀) = uX R a - 𝒳.cA σ (ϖ ^ h * ↑u₀) := by
      funext n
      simp [PrimeToPFunctor.th, uX, PrimeToPFunctor.cA, PrimeToPFunctor.al]
    have hal : 𝒳.al σ ((ϖ ^ h * ↑u₀) ^ 2) = 𝒳.cA σ (ϖ ^ h * ↑u₀) ^ 2 := by
      rw [map_pow]
      congr 1
    rw [hth] at hb ⊢
    rw [hal]
    have key := hLev hLes hLaw hMaps hCoef _ _ _ _ _ _ _ 𝒳 P 𝒜 ℬ M₀ a ϖ (ϖ ^ h * u₀) D [] hSees hFA hSh b hb j
    simpa only [ComplexTower₂.kos, List.length_nil, zero_add, pow_one] using key

end Classicality
end
end
section

open ChangeOfWeight CategoryTheory MvPolynomial
open Classicality
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
namespace IntertwinedOperatorRenaming
section
variable {A Γ : Type} [CommRing A] [Group Γ] {U : Ultrafilter ℕ} {R R' : ℕ → Type} [∀ n, CommRing (R n)] [∀ n, CommRing (R' n)]
  {𝒳 : PrimeToPFunctor A Γ U R} {𝒴 : PrimeToPFunctor A Γ U R'} (τ : ∀ n X, ((𝒳.F n).obj X).V →+ ((𝒴.F n).obj X).V) (n : ℕ)

theorem intertwines_add {r s : R n} {r' s' : R' n} (h : IsIntertwined τ n r r') (h' : IsIntertwined τ n s s') : IsIntertwined τ n (r + s) (r' + s') := fun X v => by
  rw [add_smul, map_add, h X v, h' X v, add_smul]
theorem intertwines_mul {r s : R n} {r' s' : R' n} (h : IsIntertwined τ n r r') (h' : IsIntertwined τ n s s') : IsIntertwined τ n (r * s) (r' * s') := fun X v => by
  rw [mul_smul, h X, h' X v, mul_smul]
theorem intertwines_one : IsIntertwined τ n 1 1 := fun X v => by rw [one_smul, one_smul]
theorem intertwines_neg {r : R n} {r' : R' n} (h : IsIntertwined τ n r r') : IsIntertwined τ n (-r) (-r') := fun X v => by
  rw [neg_smul, map_neg, h X v, neg_smul]

def intertwinedSubring {S : Type} [CommRing S] (φ : S →+* R n) (ψ : S →+* R' n) : Subring S where
  carrier := {s | IsIntertwined τ n (φ s) (ψ s)}
  mul_mem' h h' := by simp only [Set.mem_ofPred_eq, map_mul]; exact intertwines_mul τ n h h'
  one_mem' := by simp only [Set.mem_ofPred_eq, map_one]; exact intertwines_one τ n
  add_mem' h h' := by simp only [Set.mem_ofPred_eq, map_add]; exact intertwines_add τ n h h'
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, map_zero]
    exact fun X v => by rw [zero_smul, map_zero, zero_smul]
  neg_mem' h := by simp only [Set.mem_ofPred_eq, map_neg]; exact intertwines_neg τ n h

theorem mem_intertwinedSubring₂ {S : Type} [CommRing S] (φ : S →+* R n) (ψ : S →+* R' n) (s : S) : s ∈ intertwinedSubring τ n φ ψ ↔ IsIntertwined τ n (φ s) (ψ s) :=
  Iff.rfl
end

section
variable {F O A Γ ℋ Z : Type} [Field F] [NumberField F] [CommRing A] [Group Γ] [Group ℋ]
  [MulAction ℋ Z] [MulAction Γ Z] {l q m : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {𝒬 : GlobalLevelData Λ m ℋ} {J : Ideal A}
  {𝒞 ℰ : PrimeToPFunctor A Γ U (𝒬.R J)} {M : ℕ → ℕ} {P : ∀ n, PlaceRankIndex q m → 𝒬.R J n}

theorem eliminationClass_add₂ (h : IsElim 𝒞 ℰ M (𝒬.δ J) P) (n : ℕ) (X : ModuleCat.{0} A) (x y : ((𝒞.F n).obj X).V) :
    eliminationClass h n X (x + y) = eliminationClass h n X x + eliminationClass h n X y := by
  have key : ∀ (G : ModuleCat.{0} A ⥤ Rep.{0} (𝒬.R J n) Γ) (hG : G = 𝒞.F n ⋙ idealQuotientRepFunctor (NormFunctor.diamondEliminationIdeal (𝒬.δ J n) (P n)))
      (hT : (((𝒞.F n).obj X).V ⧸ (NormFunctor.diamondEliminationIdeal (𝒬.δ J n) (P n) • ⊤ : Submodule (𝒬.R J n) ((𝒞.F n).obj X).V)) = (G.obj X).V),
      cast hT (Submodule.Quotient.mk (x + y)) = cast hT (Submodule.Quotient.mk x) + cast hT (Submodule.Quotient.mk y) := by
    rintro G rfl hT; rfl
  exact key _ (h.F n) _

theorem eliminationClass_surjective₃ (h : IsElim 𝒞 ℰ M (𝒬.δ J) P) (n : ℕ) (X : ModuleCat.{0} A) (y : ((ℰ.F n).obj X).V) :
    ∃ x, eliminationClass h n X x = y := by
  have key : ∀ (G : ModuleCat.{0} A ⥤ Rep.{0} (𝒬.R J n) Γ) (hG : G = 𝒞.F n ⋙ idealQuotientRepFunctor (NormFunctor.diamondEliminationIdeal (𝒬.δ J n) (P n)))
      (hT : (((𝒞.F n).obj X).V ⧸ (NormFunctor.diamondEliminationIdeal (𝒬.δ J n) (P n) • ⊤ : Submodule (𝒬.R J n) ((𝒞.F n).obj X).V)) = (G.obj X).V)
      (y : (G.obj X).V), ∃ x, cast hT (Submodule.Quotient.mk x) = y := by
    rintro G rfl hT y
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (show (((𝒞.F n).obj X).V ⧸
      (NormFunctor.diamondEliminationIdeal (𝒬.δ J n) (P n) • ⊤ : Submodule (𝒬.R J n) ((𝒞.F n).obj X).V)) from y)
    exact ⟨x, hx⟩
  exact key _ (h.F n) _ y

def eliminationClassHom₂ (h : IsElim 𝒞 ℰ M (𝒬.δ J) P) (n : ℕ) (X : ModuleCat.{0} A) : ((𝒞.F n).obj X).V →+ ((ℰ.F n).obj X).V :=
  AddMonoidHom.mk' (eliminationClass h n X) (eliminationClass_add₂ h n X)

theorem eliminationClass_nsmul (h : IsElim 𝒞 ℰ M (𝒬.δ J) P) (n : ℕ) (X : ModuleCat.{0} A) (c : ℕ) (x : ((𝒞.F n).obj X).V) :
    eliminationClass h n X (c • x) = c • eliminationClass h n X x :=
  map_nsmul (eliminationClassHom₂ h n X) c x
end

section comp
variable {F O A Γ ℋ ℋ' Z Z' : Type} [Field F] [NumberField F] [CommRing O] [CommRing A] [Algebra O A] [Group Γ] [Group ℋ]
  [Group ℋ'] [MulAction ℋ Z] [MulAction Γ Z] [MulAction ℋ' Z'] [MulAction Γ Z'] {l q m h : ℕ} {U : Ultrafilter ℕ}
  {Λ : AuxiliaryLocalData F l q U} {𝒬 : GlobalLevelData Λ m ℋ} {𝒬' : GlobalLevelData Λ m ℋ'} {J : Ideal A} {η : Fin h → A} {c : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m}
  {Pk : CochainPackage 𝒬 J Γ Z η c} {Pk' : CochainPackage 𝒬' J Γ Z' η c} {k : Z' → Multiset Z} {k' : Z → Multiset Z'}
  {τC : ∀ n X, ((Pk.𝒞.F n).obj X).V →+ ((Pk'.𝒞.F n).obj X).V} {τ : ∀ n X, ((Pk.𝒟.F n).obj X).V →+ ((Pk'.𝒟.F n).obj X).V}
  {τC' : ∀ n X, ((Pk'.𝒞.F n).obj X).V →+ ((Pk.𝒞.F n).obj X).V} {τ' : ∀ n X, ((Pk'.𝒟.F n).obj X).V →+ ((Pk.𝒟.F n).obj X).V}

theorem comp_C (hk : IsKernelInducedMap Pk Pk' k τC τ) (hk' : IsKernelInducedMap Pk' Pk k' τC' τ') (c₀ : ℕ)
    (hc : ∀ n X x, kernelSum k' (kernelSum k (Pk.e n X x)) = c₀ • Pk.e n X x) (n : ℕ) (X : ModuleCat.{0} A) (x) :
    τC' n X (τC n X x) = c₀ • x :=
  Pk.hC.inj n X (by rw [hk'.val, hk.val, hc, map_nsmul])

theorem comp_D (hk : IsKernelInducedMap Pk Pk' k τC τ) (hk' : IsKernelInducedMap Pk' Pk k' τC' τ') (c₀ : ℕ)
    (hc : ∀ n X x, τC' n X (τC n X x) = c₀ • x) (n : ℕ) (X : ModuleCat.{0} A) (v) : τ' n X (τ n X v) = c₀ • v := by
  obtain ⟨x, hx⟩ := eliminationClass_surjective₃ Pk.hE n X (Pk.i n X v)
  apply Pk.hD.inj n X
  rw [hk'.cls n X _ _ (hk.cls n X v x hx.symm), hc, eliminationClass_nsmul, hx, map_nsmul]
end comp

theorem kernelMap_singleton {Z V : Type} [AddCommGroup V] (f : Z → V) : kernelSum (fun z => ({z} : Multiset Z)) f = f := by
  funext z; simp [kernelSum]
open Classicality.OrbitSumCoeffChange
section
variable {F : Type} [Field F] [NumberField F] {l q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {m : ℕ} {ℋ ℋ' : Type} [Group ℋ]
  [Group ℋ'] {𝒬 : GlobalLevelData Λ m ℋ} {𝒬' : GlobalLevelData Λ m ℋ'} {A : Type} [CommRing A] (J : Ideal A) (n : ℕ)

def renameOperators₂ (g : 𝒬.I n → 𝒬'.I n) : 𝒬.R J n →+* 𝒬'.R J n := mapCoeffLaurent (rename g : 𝒬.T J n →ₐ[A ⧸ J ^ Λ.κ n] 𝒬'.T J n).toRingHom
def renameInvariantsHom (g : 𝒬.I n → 𝒬'.I n) : 𝒬.WeylInvariantLevelRing J n →+* 𝒬'.WeylInvariantLevelRing J n := mapCoeffInvariants (rename g : 𝒬.T J n →ₐ[A ⧸ J ^ Λ.κ n] 𝒬'.T J n).toRingHom

theorem renameInvariantsHom_val (g : 𝒬.I n → 𝒬'.I n) (x : 𝒬.WeylInvariantLevelRing J n) : InvariantRing.val _ _ (renameInvariantsHom J n g x) = renameOperators₂ J n g (InvariantRing.val _ _ x) := rfl

theorem renR_apply_o (g : 𝒬.I n → 𝒬'.I n) (a : A) : renameOperators₂ J n g (𝒬.o J n a) = 𝒬'.o J n a := by
  simp only [GlobalLevelData.o, RingHom.comp_apply, renameOperators₂]
  rw [mapCoeffLaurent_alg]; simp

theorem renR_apply_op (g : 𝒬.I n → 𝒬'.I n) (i : 𝒬.I n) : renameOperators₂ J n g (𝒬.op J n i) = 𝒬'.op J n (g i) := by
  simp only [GlobalLevelData.op, renameOperators₂]
  rw [mapCoeffLaurent_alg]; simp

theorem renR_algebraMap (g : 𝒬.I n → 𝒬'.I n) (t : 𝒬.T J n) :
    renameOperators₂ J n g (algebraMap (𝒬.T J n) (𝒬.R J n) t) = algebraMap (𝒬'.T J n) (𝒬'.R J n) (rename g t) := by
  simp only [renameOperators₂]; rw [mapCoeffLaurent_alg]; rfl

theorem renR_apply_delta (g : 𝒬.I n → 𝒬'.I n) (z : PlaceRankIndex q m) : renameOperators₂ J n g (𝒬.δ J n z) = 𝒬'.δ J n z := mapCoeffLaurent_unit _ _
theorem renR_apply_t (g : 𝒬.I n → 𝒬'.I n) (z : PlaceRankIndex q m) : renameOperators₂ J n g (𝒬.t J n z) = 𝒬'.t J n z := mapCoeffLaurent_unit _ _
theorem renR_apply_t_inv (g : 𝒬.I n → 𝒬'.I n) (z : PlaceRankIndex q m) : renameOperators₂ J n g ((𝒬.t J n z)⁻¹ : (𝒬.R J n)ˣ).val = ((𝒬'.t J n z)⁻¹ : (𝒬'.R J n)ˣ).val :=
  mapCoeffLaurent_unit _ _

theorem laurent_single_eq_mul_prod_zpow {O ℋ₀ : Type} [CommRing O] [Algebra O A] [Group ℋ₀] (𝒬₀ : GlobalLevelData Λ m ℋ₀) (e : PlaceRankIndex q m → ℤ) (o : O) :
    𝒬₀.laurentToHecke J n (AddMonoidAlgebra.single e o) = 𝒬₀.o J n (algebraMap O A o) * ((∏ z, 𝒬₀.t J n z ^ e z : (𝒬₀.R J n)ˣ) : 𝒬₀.R J n) :=
  AddMonoidAlgebra.liftNC_single _ _ _ _

theorem renR_apply_laurent {O : Type} [CommRing O] [Algebra O A] (g : 𝒬.I n → 𝒬'.I n) (x : LaurentRingAtQ O q m) : renameOperators₂ J n g (𝒬.laurentToHecke J n x) = 𝒬'.laurentToHecke J n x := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
  | single e o =>
    rw [laurent_single_eq_mul_prod_zpow, laurent_single_eq_mul_prod_zpow, map_mul, renR_apply_o]
    congr 1
    rw [Units.coe_prod, Units.coe_prod, map_prod]
    refine Finset.prod_congr rfl fun z _ => ?_
    have hu : Units.map (renameOperators₂ J n g : 𝒬.R J n →* 𝒬'.R J n) (𝒬.t J n z ^ e z) = 𝒬'.t J n z ^ e z := by
      rw [map_zpow]; congr 1; exact Units.ext (renR_apply_t J n g z)
    exact congrArg Units.val hu
end

section
variable {F : Type} [Field F] [NumberField F] {l q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {m : ℕ} {ℋ : Type} [Group ℋ]
  {𝒬 : GlobalLevelData Λ m ℋ} {A Γ : Type} [CommRing A] [Group Γ] {J : Ideal A} {R₁ R₂ : ℕ → Type} [∀ n, CommRing (R₁ n)] [∀ n, CommRing (R₂ n)]
  {𝒳 : PrimeToPFunctor A Γ U R₁} {𝒴 : PrimeToPFunctor A Γ U R₂} (τ : ∀ n X, ((𝒳.F n).obj X).V →+ ((𝒴.F n).obj X).V) (n : ℕ)

theorem intertwines_of_generators [NeZero (l ^ n)] (φ : 𝒬.R J n →+* R₁ n) (ψ : 𝒬.R J n →+* R₂ n)
    (ho : ∀ a, IsIntertwined τ n (φ (𝒬.o J n a)) (ψ (𝒬.o J n a))) (hop : ∀ i, IsIntertwined τ n (φ (𝒬.op J n i)) (ψ (𝒬.op J n i)))
    (hd : ∀ z, IsIntertwined τ n (φ (𝒬.δ J n z)) (ψ (𝒬.δ J n z))) (ht : ∀ z, IsIntertwined τ n (φ (𝒬.t J n z)) (ψ (𝒬.t J n z)))
    (hi : ∀ z, IsIntertwined τ n (φ ((𝒬.t J n z)⁻¹ : (𝒬.R J n)ˣ).val) (ψ ((𝒬.t J n z)⁻¹ : (𝒬.R J n)ˣ).val)) (x : 𝒬.R J n) :
    IsIntertwined τ n (φ x) (ψ x) := by
  have hT : ∀ c : 𝒬.T J n, algebraMap (𝒬.T J n) (𝒬.R J n) c ∈ intertwinedSubring τ n φ ψ := by
    intro c
    induction c using MvPolynomial.induction_on with
    | C a =>
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
      exact ho a
    | add p r hp hr => rw [map_add]; exact add_mem hp hr
    | mul_X p i hp => rw [map_mul]; exact mul_mem hp (hop i)
  let S : Subalgebra (𝒬.T J n) (NormFunctor.DiamondLaurentRing.DiamondLaurentAlgebra (𝒬.T J n) (PlaceRankIndex q m) (l ^ n)) :=
    { intertwinedSubring τ n φ ψ with algebraMap_mem' := hT }
  have hS := NormFunctor.DiamondLaurentRing.sub_top S hd ht hi
  have hx : x ∈ S := by rw [hS]; trivial
  exact hx
end
end IntertwinedOperatorRenaming
end IntegralDuality
end
end
section

open ChangeOfWeight CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL dbl IsLev)
open NormFunctor (LvJ levelAwayFromPrime opS)
open Classicality
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
namespace IdentityKernelOperator
section
variable {𝒢 Z V : Type} [Group 𝒢] [MulAction 𝒢 Z] [AddCommGroup V]

def groupRingEvalHom₂ (f : Z → V) (z : Z) : MonoidAlgebra ℤ 𝒢 →+ V where
  toFun t := t.coeff.sum fun x c => c • f (x⁻¹ • z)
  map_zero' := by rw [MonoidAlgebra.coeff_zero]; exact Finsupp.sum_zero_index
  map_add' a b := by
    show (a + b).coeff.sum (fun x c => c • f (x⁻¹ • z)) = a.coeff.sum (fun x c => c • f (x⁻¹ • z)) + b.coeff.sum (fun x c => c • f (x⁻¹ • z))
    rw [MonoidAlgebra.coeff_add a b]
    exact Finsupp.sum_add_index' (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)

theorem phi_single (f : Z → V) (z : Z) (x : 𝒢) (c : ℤ) : groupRingEvalHom₂ f z (MonoidAlgebra.single x c) = c • f (x⁻¹ • z) := by
  show (MonoidAlgebra.single x c).coeff.sum (fun y d => d • f (y⁻¹ • z)) = _
  rw [MonoidAlgebra.coeff_single]; exact Finsupp.sum_single_index (zero_smul _ _)

theorem phi_mul (f : Z → V) (z : Z) (a : 𝒢) (c : ℤ) (t : MonoidAlgebra ℤ 𝒢) :
    groupRingEvalHom₂ f z (MonoidAlgebra.single a c * t) = c • groupRingEvalHom₂ f (a⁻¹ • z) t := by
  induction t using MonoidAlgebra.induction_linear with
  | zero => rw [mul_zero, map_zero, map_zero, smul_zero]
  | add x y hx hy => rw [mul_add, map_add, hx, hy, map_add, smul_add]
  | single b d =>
    rw [MonoidAlgebra.single_mul_single, phi_single, phi_single, mul_inv_rev, mul_smul, mul_smul]

theorem phi_ideal (K : Subgroup 𝒢) (f : Z → V) (hf : ∀ k ∈ K, ∀ y, f (k • y) = f y) :
    ∀ t ∈ (Level.triv ℤ K).ideal, ∀ z, groupRingEvalHom₂ f z t = 0 := by
  intro t ht
  induction ht using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    intro z
    show groupRingEvalHom₂ f z (MonoidAlgebra.single k.1 1 - MonoidAlgebra.single 1 1) = 0
    rw [map_sub, phi_single, phi_single, one_smul, one_smul, inv_one, one_smul,
      hf _ (K.inv_mem (show k.1 ∈ K from k.2)), sub_self]
  | zero => intro z; exact map_zero _
  | add x y _ _ hx hy => intro z; rw [map_add, hx, hy, add_zero]
  | smul a x _ hx =>
    intro z
    show groupRingEvalHom₂ f z (a * x) = 0
    induction a using MonoidAlgebra.induction_linear with
    | zero => rw [zero_mul, map_zero]
    | add a b ha hb => rw [add_mul, map_add, ha, hb, add_zero]
    | single b d => rw [phi_mul, hx, smul_zero]

theorem groupRingEvalHom_opS (f : Z → V) (z : Z) (X : Multiset 𝒢) : groupRingEvalHom₂ f z (opS ℤ X) = (X.map fun x => f (x⁻¹ • z)).sum := by
  unfold opS
  rw [map_multiset_sum, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun x _ => ?_
  rw [Function.comp_apply, phi_single, one_smul]

theorem sum_eq {K₁ K₂ : Subgroup 𝒢} (hK : K₂ ≤ K₁) (f : Z → V) (hf : ∀ k ∈ K₁, ∀ y, f (k • y) = f y) (X₁ X₂ : Multiset 𝒢)
    (d : MonoidAlgebra ℤ 𝒢) (h₁ : opS ℤ X₁ - d ∈ (Level.triv ℤ K₁).ideal) (h₂ : opS ℤ X₂ - d ∈ (Level.triv ℤ K₂).ideal) (z : Z) :
    (X₁.map fun x => f (x⁻¹ • z)).sum = (X₂.map fun x => f (x⁻¹ • z)).sum := by
  rw [← groupRingEvalHom_opS, ← groupRingEvalHom_opS]
  have e₁ := phi_ideal K₁ f hf _ h₁ z
  have e₂ := phi_ideal K₂ f (fun k hk => hf k (hK hk)) _ h₂ z
  rw [map_sub, sub_eq_zero] at e₁ e₂
  rw [e₁, e₂]
end
section
variable {L : CharactersWithLocalConditions.Fld} [NumberField L] {m l q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U} {𝒬 𝒬' : GlobalLevelData Λ m (GLa L m)}
  {Jl Jl' : LvJ L m} {ix : ∀ n, 𝒬.I n → Pl L × ℕ × Bool} {ix' : ∀ n, 𝒬'.I n → Pl L × ℕ × Bool}

theorem p_eq (h : GeneralLinearGlobalData 𝒬 Jl ix) (h' : GeneralLinearGlobalData 𝒬' Jl' ix') (n : ℕ) : (𝒬.D n).p = (𝒬'.D n).p :=
  MonoidHom.ext fun g => funext fun i => (h.proj n g i).trans (h'.proj n g i).symm

theorem j_eq (h : GeneralLinearGlobalData 𝒬 Jl ix) (h' : GeneralLinearGlobalData 𝒬' Jl' ix') (n : ℕ) : (𝒬.D n).j = (𝒬'.D n).j := by
  refine MonoidHom.ext fun g => NormFunctor.LocalComponentCommutation.gl_ext fun w => ?_
  by_cases hw : ∃ i, w = Λ.w n i
  · obtain ⟨i, rfl⟩ := hw
    rw [← h.proj, ← h'.proj, (𝒬.D n).pj, (𝒬'.D n).pj]
  · push_neg at hw
    rw [h.emb n g w hw, h'.emb n g w hw]

theorem mem_lev {ℋ : Type} [Group ℋ] {𝒬₀ : GlobalLevelData Λ m ℋ} (n : ℕ) (x : ℋ) : x ∈ (𝒬₀.D n).lev ⊥ ↔ x ∈ 𝒬₀.K ∧ (𝒬₀.D n).p x = 1 := by
  show x ∈ 𝒬₀.K ⊓ (⊥ : Subgroup _).comap (𝒬₀.D n).p ↔ _
  rw [Subgroup.mem_inf, Subgroup.mem_comap, Subgroup.mem_bot]

theorem lev_le (h : GeneralLinearGlobalData 𝒬 Jl ix) (h' : GeneralLinearGlobalData 𝒬' Jl' ix') (hK : 𝒬'.K ≤ 𝒬.K) (n : ℕ) : (𝒬'.D n).lev ⊥ ≤ (𝒬.D n).lev ⊥ := by
  intro x hx
  rw [mem_lev] at hx ⊢
  exact ⟨hK hx.1, by rw [p_eq h h']; exact hx.2⟩

theorem levelAwayFromPrime_mono (hJ : ∀ w, Jl' w ≤ Jl w) : levelAwayFromPrime l Jl' ≤ levelAwayFromPrime l Jl := by
  unfold levelAwayFromPrime prodGL
  refine iInf_mono fun w => Subgroup.comap_mono ?_
  dsimp only
  split_ifs
  · exact le_rfl
  · exact hJ w

def kerId (Z : Type) : Z → Multiset Z := fun z => {z}

theorem kernelMap_kerId {Z V : Type} [AddCommGroup V] (f : Z → V) : kernelSum (kerId Z) f = f := IntertwinedOperatorRenaming.kernelMap_singleton f

theorem isEquivariantKernel_id (h : GeneralLinearGlobalData 𝒬 Jl ix) (h' : GeneralLinearGlobalData 𝒬' Jl' ix') (hK : 𝒬'.K ≤ 𝒬.K) :
    IsEquivariantKernel 𝒬 𝒬' (GLq L m) (kerId (AdelicGLBiSet L m)) := by
  intro n V _ f hf
  simp only [kernelMap_kerId]
  exact ⟨fun x hx z => hf x (lev_le h h' hK n hx) z, fun g z => by rw [j_eq h h'], fun _ _ => trivial⟩

theorem kerOp_id (h : GeneralLinearGlobalData 𝒬 Jl ix) (h' : GeneralLinearGlobalData 𝒬' Jl' ix') (hK : 𝒬'.K ≤ 𝒬.K) (n : ℕ) (i : 𝒬.I n) (j : 𝒬'.I n)
    (hij : ix n i = ix' n j) : KerOp 𝒬 𝒬' (kerId (AdelicGLBiSet L m)) n i j := by
  intro V _ f hf z
  simp only [kernelMap_kerId]
  have h₂ := (h'.ops n j).2.2.2.2
  rw [← hij] at h₂
  exact sum_eq (lev_le h h' hK n) f hf _ _ _ (h.ops n i).2.2.2.2 h₂ z
end
end IdentityKernelOperator
end IntegralDuality
end
end
section

open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL dbl IsLev)
open NormFunctor (LvJ levelAwayFromPrime opS)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
open Classicality
namespace ParabolicLevelFiniteness
open NormFunctor.LocalComponentCommutation
section
variable {L : CharactersWithLocalConditions.Fld} [NumberField L] {m : ℕ}

theorem levelAwayFromPrime_le {l : ℕ} {Jl Jl' : LvJ L m} (hJ : ∀ w, Jl' w ≤ Jl w) : levelAwayFromPrime l Jl' ≤ levelAwayFromPrime l Jl := IdentityKernelOperator.levelAwayFromPrime_mono hJ

theorem loc_fin {H H' : Subgroup (GL (Fin m) (Fv L w))} (hH : IsOpen (H : Set (GL (Fin m) (Fv L w))))
    (hH' : IsOpen (H' : Set (GL (Fin m) (Fv L w)))) (hK : H ≤ SymplecticTransfer.IntegralGLSubgroup w (Fin m)) : Finite (H ⧸ H'.subgroupOf H) := by
  have hc : IsCompact (H : Set (GL (Fin m) (Fv L w))) :=
    SymplecticTransfer.integralGLSubgroup_compact.of_isClosed_subset (H.isClosed_of_isOpen hH) hK
  have : CompactSpace H := isCompact_iff_compactSpace.mp hc
  exact Subgroup.quotient_finite_of_isOpen _ (hH'.preimage continuous_subtype_val)

theorem mem_levelAwayFromPrime {l : ℕ} {J : LvJ L m} {g : GLa L m} : g ∈ levelAwayFromPrime l J ↔ ∀ w, w ∉ UnitaryTraceFormula.ovP L l → localComponentGL w g ∈ J w := by
  unfold levelAwayFromPrime
  rw [mem_prod]
  refine ⟨fun h w hw => ?_, fun h w => ?_⟩
  · have := h w; rwa [if_neg hw] at this
  · by_cases hw : w ∈ UnitaryTraceFormula.ovP L l
    · rw [if_pos hw]; exact Subgroup.mem_top _
    · rw [if_neg hw]; exact h w hw

theorem t_fin {Jl Jl' : LvJ L m} (hL : IsLev Jl) (hL' : IsLev Jl') (hJ : ∀ w, Jl' w ≤ Jl w) : Set.Finite {w | Jl' w ≠ Jl w} :=
  hL'.2.subset fun w hw h => hw (le_antisymm (hJ w) ((hL.1 w).2.trans h.symm.le))

theorem cmp_prod (x : ∀ w : Pl L, GL (Fin m) (Fv L w)) (u : Pl L) :
    ∀ ws : List (Pl L), ws.Nodup → localComponentGL u ((ws.map fun w => localToAdelicGL w (x w)).prod) = if u ∈ ws then x u else 1
  | [], _ => by simp
  | w :: ws, hn => by
    rw [List.map_cons, List.prod_cons, map_mul, cmp_prod x u ws (List.nodup_cons.1 hn).2]
    by_cases e : u = w
    · subst e
      rw [cmp_loc, if_neg (List.nodup_cons.1 hn).1, if_pos List.mem_cons_self, mul_one]
    · rw [cmp_loc_ne e, one_mul]
      by_cases hu : u ∈ ws
      · rw [if_pos hu, if_pos (List.mem_cons_of_mem _ hu)]
      · rw [if_neg hu, if_neg (by simp [e, hu])]

variable {l : ℕ} {Jl Jl' : LvJ L m}

theorem glob_fin (hL : IsLev Jl) (hL' : IsLev Jl') (hJ : ∀ w, Jl' w ≤ Jl w) (hl : ∀ w ∈ UnitaryTraceFormula.ovP L l, Jl' w = Jl w) :
    Finite (levelAwayFromPrime l Jl ⧸ (levelAwayFromPrime l Jl').subgroupOf (levelAwayFromPrime l Jl)) := by
  set T := (t_fin hL hL' hJ).toFinset with hT
  have hTo : ∀ w ∈ T, w ∉ UnitaryTraceFormula.ovP L l := fun w hw ho => by
    rw [Set.Finite.mem_toFinset] at hw; exact hw (hl w ho)
  have memK : ∀ (g : levelAwayFromPrime l Jl) (w : T), localComponentGL w.1 g.1 ∈ Jl w.1 := fun g w => mem_levelAwayFromPrime.1 g.2 w.1 (hTo w.1 w.2)
  have fin : ∀ w : T, Finite (Jl w.1 ⧸ (Jl' w.1).subgroupOf (Jl w.1)) := fun w =>
    loc_fin (hL.1 w.1).1 (hL'.1 w.1).1 (hL.1 w.1).2
  let Ψ : levelAwayFromPrime l Jl ⧸ (levelAwayFromPrime l Jl').subgroupOf (levelAwayFromPrime l Jl) → ∀ w : T, Jl w.1 ⧸ (Jl' w.1).subgroupOf (Jl w.1) :=
    Quotient.lift (s := QuotientGroup.leftRel ((levelAwayFromPrime l Jl').subgroupOf (levelAwayFromPrime l Jl)))
      (fun g w => (QuotientGroup.mk (⟨localComponentGL w.1 g.1, memK g w⟩ : Jl w.1) : Jl w.1 ⧸ (Jl' w.1).subgroupOf (Jl w.1)))
      (fun a b hab => by
        funext w
        replace hab := QuotientGroup.leftRel_apply.1 hab
        refine QuotientGroup.eq.2 ?_
        show (localComponentGL w.1 a.1)⁻¹ * localComponentGL w.1 b.1 ∈ Jl' w.1
        rw [← map_inv, ← map_mul]
        exact mem_levelAwayFromPrime.1 hab w.1 (hTo w.1 w.2))
  have hinj : Function.Injective Ψ := by
    intro x y hxy
    induction x using QuotientGroup.induction_on with | H a => ?_
    induction y using QuotientGroup.induction_on with | H b => ?_
    refine QuotientGroup.eq.2 ?_
    show a.1⁻¹ * b.1 ∈ levelAwayFromPrime l Jl'
    refine mem_levelAwayFromPrime.2 fun w hw => ?_
    by_cases hwT : w ∈ T
    · have := congrFun hxy ⟨w, hwT⟩
      have h2 := QuotientGroup.eq.1 this
      rw [map_mul, map_inv]; exact h2
    · rw [hT, Set.Finite.mem_toFinset, Set.mem_setOf_eq, not_not] at hwT
      rw [hwT]
      exact mem_levelAwayFromPrime.1 ((levelAwayFromPrime l Jl).mul_mem ((levelAwayFromPrime l Jl).inv_mem a.2) b.2) w hw
  exact Finite.of_injective Ψ hinj

theorem reps (hL : IsLev Jl) (hL' : IsLev Jl') (hJ : ∀ w, Jl' w ≤ Jl w) (hl : ∀ w ∈ UnitaryTraceFormula.ovP L l, Jl' w = Jl w) :
    ∃ S : Finset (GLa L m), RightCosetRepresentatives.IsRep (levelAwayFromPrime l Jl) (levelAwayFromPrime l Jl') S ∧ ∀ s ∈ S, ∀ u, Jl' u = Jl u → localComponentGL u s = 1 := by
  have := glob_fin hL hL' hJ hl
  obtain ⟨S, hS⟩ := RightCosetRepresentatives.isRep_ex (levelAwayFromPrime l Jl) (levelAwayFromPrime l Jl') (levelAwayFromPrime_le hJ)
  set T := (t_fin hL hL' hJ).toFinset with hT
  have hTo : ∀ w ∈ T, w ∉ UnitaryTraceFormula.ovP L l := fun w hw ho => by
    rw [Set.Finite.mem_toFinset] at hw; exact hw (hl w ho)
  let φ : GLa L m → GLa L m := fun g => (T.toList.map fun w => localToAdelicGL w (localComponentGL w g)).prod
  have hφ : ∀ g u, localComponentGL u (φ g) = if u ∈ T then localComponentGL u g else 1 := fun g u => by
    rw [cmp_prod (fun w => localComponentGL w g) u _ T.nodup_toList]; exact if_congr Finset.mem_toList rfl rfl
  refine ⟨S.image φ, RightCosetRepresentatives.isRep_image hS φ fun s hs => ⟨mem_levelAwayFromPrime.2 fun w hw => ?_, mem_levelAwayFromPrime.2 fun w hw => ?_⟩, ?_⟩
  · rw [hφ]; split_ifs
    · exact mem_levelAwayFromPrime.1 (hS.1 s hs) w hw
    · exact one_mem _
  · rw [map_mul, map_inv, hφ]; split_ifs with hwT
    · rw [mul_inv_cancel]; exact one_mem _
    · rw [hT, Set.Finite.mem_toFinset, Set.mem_setOf_eq, not_not] at hwT
      rw [one_mul, hwT]; exact (Jl w).inv_mem (mem_levelAwayFromPrime.1 (hS.1 s hs) w hw)
  · intro t ht u hu
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 ht
    rw [hφ, if_neg]
    rw [hT, Set.Finite.mem_toFinset, Set.mem_setOf_eq, not_not]; exact hu
end
end ParabolicLevelFiniteness
end IntegralDuality
end
end
section

open ChangeOfWeight CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL dbl IsLev)
open NormFunctor (LvJ levelAwayFromPrime opS IwahoriPowerSubgroupPi)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
open Classicality
namespace KernelSumOperator
open NormFunctor.LocalComponentCommutation IdentityKernelOperator
section
variable {L : CharactersWithLocalConditions.Fld} [NumberField L] {m l q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U} {𝒬 𝒬' : GlobalLevelData Λ m (GLa L m)}
  {Jl Jl' : LvJ L m} {ix : ∀ n, 𝒬.I n → Pl L × ℕ × Bool} {ix' : ∀ n, 𝒬'.I n → Pl L × ℕ × Bool}

def kerS (S : Finset (GLa L m)) : AdelicGLBiSet L m → Multiset (AdelicGLBiSet L m) := fun z => S.val.map fun s => s • z

theorem kernelMap_kerS_apply {V : Type} [AddCommGroup V] (S : Finset (GLa L m)) (f : AdelicGLBiSet L m → V) (z : AdelicGLBiSet L m) :
    kernelSum (kerS S) f z = ∑ s ∈ S, f (s • z) := by
  simp only [kernelSum, kerS, Multiset.map_map, Function.comp_def]
  rfl

variable (h : GeneralLinearGlobalData 𝒬 Jl ix) (h' : GeneralLinearGlobalData 𝒬' Jl' ix') {S : Finset (GLa L m)} (hS : RightCosetRepresentatives.IsRep (levelAwayFromPrime l Jl) (levelAwayFromPrime l Jl') S)
  (hsu : ∀ s ∈ S, ∀ u, Jl' u = Jl u → localComponentGL u s = 1)
include h h' hS hsu

theorem p_one (n : ℕ) {s : GLa L m} (hs : s ∈ S) : (𝒬.D n).p s = 1 := by
  funext i
  rw [h.proj]
  exact hsu s hs _ ((h'.off n i).2.trans (h.off n i).2.symm)

theorem isRep0 (n : ℕ) : RightCosetRepresentatives.IsRep ((𝒬.D n).lev ⊥) ((𝒬'.D n).lev ⊥) S := by
  refine ⟨fun s hs => (mem_lev n s).2 ⟨by rw [h.K]; exact hS.1 s hs, p_one h h' hS hsu n hs⟩, fun g hg => ?_⟩
  rw [mem_lev] at hg
  obtain ⟨s, ⟨hs, hgs⟩, hu⟩ := hS.2 g (by rw [← h.K]; exact hg.1)
  refine ⟨s, ⟨hs, (mem_lev n _).2 ⟨by rw [h'.K]; exact hgs, ?_⟩⟩, fun t ⟨ht, hgt⟩ => hu t ⟨ht, ?_⟩⟩
  · rw [← p_eq h h', map_mul, map_inv, hg.2, p_one h h' hS hsu n hs, inv_one, one_mul]
  · rw [← h'.K]; exact ((mem_lev n _).1 hgt).1

theorem isEquivariantKernel_S : IsEquivariantKernel 𝒬' 𝒬 (GLq L m) (kerS S) := by
  intro n V _ f hf
  simp only [kernelMap_kerS_apply]
  refine ⟨fun x hx z => RightCosetRepresentatives.sum_inv (isRep0 h h' hS hsu n) f hf hx z, fun g z => ?_, fun γ z => ?_⟩
  · refine Finset.sum_congr rfl fun s hs => ?_
    rw [← j_eq h h', smul_smul, smul_smul, ((𝒬.D n).cm s g (p_one h h' hS hsu n hs)).eq]
  · refine Finset.sum_congr rfl fun s hs => ?_
    congr 1
    show (rationalToAdelicGL₅ L m γ * ((show GLa L m from z) * s⁻¹) : GLa L m) = rationalToAdelicGL₅ L m γ * (show GLa L m from z) * s⁻¹
    rw [mul_assoc]

theorem phi_dbl {V : Type} [AddCommGroup V] (f : AdelicGLBiSet L m → V) (z : AdelicGLBiSet L m) (w : Pl L) (hw : Jl' w = Jl w)
    (δ : GL (Fin m) (Fv L w)) :
    IdentityKernelOperator.groupRingEvalHom₂ (fun y => ∑ s ∈ S, f (s • y)) z (dbl ℤ (localToAdelicGL w) (SymplecticTransfer.IntegralGLSubgroup w (Fin m)) δ) =
      ∑ s ∈ S, IdentityKernelOperator.groupRingEvalHom₂ f (s • z) (dbl ℤ (localToAdelicGL w) (SymplecticTransfer.IntegralGLSubgroup w (Fin m)) δ) := by
  unfold dbl
  refine finsum_mem_induction (fun t => IdentityKernelOperator.groupRingEvalHom₂ (fun y => ∑ s ∈ S, f (s • y)) z t = ∑ s ∈ S, IdentityKernelOperator.groupRingEvalHom₂ f (s • z) t)
    (by simp only [map_zero, Finset.sum_const_zero]) (fun a b ha hb => by simp only [map_add, ha, hb, Finset.sum_add_distrib])
    fun y _ => ?_
  simp only [IdentityKernelOperator.phi_single, one_smul]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [smul_smul, smul_smul, ((comm_of (hsu s hs w hw) (Quotient.out y)).inv_right).eq]

theorem kerOp_S (n : ℕ) (j : 𝒬'.I n) (i : 𝒬.I n) (hij : ix' n j = ix n i) : KerOp 𝒬' 𝒬 (kerS S) n j i := by
  intro V _ f hf z
  simp only [kernelMap_kerS_apply]
  have o₁ := (h.ops n i).2.2.2.2
  have o₂ := (h'.ops n j).2.2.2.2
  rw [hij] at o₂
  have hw : Jl' (ix n i).1 = Jl (ix n i).1 := by
    have := (h'.ops n j).2.1
    rw [hij] at this
    exact this.trans (h.ops n i).2.1.symm
  set d := dbl ℤ (localToAdelicGL (ix n i).1) (SymplecticTransfer.IntegralGLSubgroup (ix n i).1 (Fin m))
    (if (ix n i).2.2 then UnitaryTraceFormula.tk (ix n i).1 m (ix n i).2.1 else (UnitaryTraceFormula.tk (ix n i).1 m (ix n i).2.1)⁻¹)
  have hg : ∀ k ∈ (𝒬.D n).lev ⊥, ∀ y, (fun y => ∑ s ∈ S, f (s • y)) (k • y) = (fun y => ∑ s ∈ S, f (s • y)) y :=
    fun k hk y => RightCosetRepresentatives.sum_inv (isRep0 h h' hS hsu n) f hf hk y
  have e₁ := IdentityKernelOperator.phi_ideal _ (fun y => ∑ s ∈ S, f (s • y)) hg _ o₁ z
  rw [map_sub, sub_eq_zero, IdentityKernelOperator.groupRingEvalHom_opS] at e₁
  rw [e₁, phi_dbl h h' hS hsu f z _ hw]
  refine Finset.sum_congr rfl fun s _ => ?_
  have e₂ := IdentityKernelOperator.phi_ideal _ _ hf _ o₂ (s • z)
  rw [map_sub, sub_eq_zero, IdentityKernelOperator.groupRingEvalHom_opS] at e₂
  exact e₂

theorem kerS_kerId {V : Type} [AddCommGroup V] (n : ℕ) (f : AdelicGLBiSet L m → V)
    (hf : ∀ k ∈ (𝒬.D n).lev (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)), ∀ z, f (k • z) = f z) :
    kernelSum (kerS S) (kernelSum (kerId (AdelicGLBiSet L m)) f) = S.card • f := by
  funext z
  rw [kernelMap_kerId, kernelMap_kerS_apply, Pi.smul_apply, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun s hs => hf s ⟨by rw [h.K]; exact hS.1 s hs, ?_⟩ z
  show (𝒬.D n).p s ∈ IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)
  rw [p_one h h' hS hsu n hs]; exact one_mem _
end
end KernelSumOperator
end IntegralDuality
end
end
section

open ChangeOfWeight CategoryTheory MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL dbl IsLev)
open NormFunctor (LvJ levelAwayFromPrime opS IwahoriPowerSubgroupPi)
open Classicality
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
namespace KernelMaps
open IdentityKernelOperator KernelSumOperator IntertwinedOperatorRenaming
section
variable {L : CharactersWithLocalConditions.Fld} [NumberField L] {m l q h : ℕ} [Fact l.Prime] {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U}
  {𝒬 𝒬' : GlobalLevelData Λ m (GLa L m)} {Jl Jl' : LvJ L m} {ix : ∀ n, 𝒬.I n → Pl L × ℕ × Bool} {ix' : ∀ n, 𝒬'.I n → Pl L × ℕ × Bool}
  {O A : Type} [CommRing O] [CommRing A] [Algebra O A] {J : Ideal A} {η : Fin h → A} {c : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m}

theorem part1 (hKM : Classicality.T.KerMap) (Pk : CochainPackage 𝒬 J (GLq L m) (AdelicGLBiSet L m) η c) (Pk' : CochainPackage 𝒬' J (GLq L m) (AdelicGLBiSet L m) η c) (hm : 0 < m)
    (hd : GeneralLinearGlobalData 𝒬 Jl ix) (hd' : GeneralLinearGlobalData 𝒬' Jl' ix') (hL : IsLev Jl) (hL' : IsLev Jl') (hJ : ∀ w, Jl' w ≤ Jl w)
    (hl : ∀ w ∈ UnitaryTraceFormula.ovP L l, Jl' w = Jl w) (hix : ∀ n j, ∃ i, ix n i = ix' n j) :
    ∃ τ τ' c₀, 0 < c₀ ∧ OccurrenceTransferHyp Pk.𝒟 Pk'.𝒟 τ τ' c₀ ∧ (∀ n i j, ix n i = ix' n j → Cor τ τ' n (𝒬.tW J n (X i)) (𝒬'.tW J n (X j))) ∧
      ∀ n (x : LaurentRingAtQ O q m) r r', InvariantRing.val _ _ r = 𝒬.laurentToHecke J n x → InvariantRing.val _ _ r' = 𝒬'.laurentToHecke J n x → Cor τ τ' n r r' := by
  obtain ⟨S, hS, hsu⟩ := ParabolicLevelFiniteness.reps hL hL' hJ hl
  have hK' : 𝒬'.K ≤ 𝒬.K := by rw [hd.K, hd'.K]; exact levelAwayFromPrime_mono hJ
  obtain ⟨τC, τ, hk⟩ := hKM desc_holds O A (GLq L m) L (GLa L m) (AdelicGLBiSet L m) l q m h U Λ 𝒬 J η c Pk (GLa L m) (AdelicGLBiSet L m) 𝒬' Pk'
    (kerId _) hm (isEquivariantKernel_id hd hd' hK')
  obtain ⟨τC', τ', hk'⟩ := hKM desc_holds O A (GLq L m) L (GLa L m) (AdelicGLBiSet L m) l q m h U Λ 𝒬' J η c Pk' (GLa L m) (AdelicGLBiSet L m) 𝒬 Pk
    (kerS S) hm (isEquivariantKernel_S hd hd' hS hsu)
  have hcC : ∀ n X x, τC' n X (τC n X x) = S.card • x :=
    IntertwinedOperatorRenaming.comp_C hk hk' _ fun n X x => kerS_kerId hd hd' hS hsu n _ ((Pk.hC.rng n X _).1 ⟨x, rfl⟩)
  have hc : ∀ n X v, τ' n X (τ n X v) = S.card • v := IntertwinedOperatorRenaming.comp_D hk hk' _ hcC
  have hNZ : ∀ n, NeZero (l ^ n) := fun n => ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
  let g : ∀ n, 𝒬'.I n → 𝒬.I n := fun n j => (hix n j).choose
  have hg : ∀ n j, ix n (g n j) = ix' n j := fun n j => (hix n j).choose_spec
  have c₁ : ∀ n (x : 𝒬'.R J n), IsIntertwined τC n (renameOperators₂ J n (g n) x) x := fun n x =>
    intertwines_of_generators (𝒬 := 𝒬') τC n (renameOperators₂ J n (g n)) (RingHom.id _)
      (fun a => by rw [renR_apply_o]; exact (hk.gen n).1 a)
      (fun j => by rw [renR_apply_op]; exact (hk.gen n).2.2 _ _ (kerOp_id hd hd' hK' n _ j (hg n j)))
      (fun z => by rw [renR_apply_delta]; exact ((hk.gen n).2.1 z).1)
      (fun z => by rw [renR_apply_t]; exact ((hk.gen n).2.1 z).2.1)
      (fun z => by rw [renR_apply_t_inv]; exact ((hk.gen n).2.1 z).2.2) x
  have c₂ : ∀ n (x : 𝒬'.R J n), IsIntertwined τC' n x (renameOperators₂ J n (g n) x) := fun n x =>
    intertwines_of_generators (𝒬 := 𝒬') τC' n (RingHom.id _) (renameOperators₂ J n (g n))
      (fun a => by rw [renR_apply_o]; exact (hk'.gen n).1 a)
      (fun j => by rw [renR_apply_op]; exact (hk'.gen n).2.2 _ _ (kerOp_S hd hd' hS hsu n j _ (hg n j).symm))
      (fun z => by rw [renR_apply_delta]; exact ((hk'.gen n).2.1 z).1)
      (fun z => by rw [renR_apply_t]; exact ((hk'.gen n).2.1 z).2.1)
      (fun z => by rw [renR_apply_t_inv]; exact ((hk'.gen n).2.1 z).2.2) x
  refine ⟨τ, τ', S.card, RightCosetRepresentatives.card_pos hS, ⟨hk.nat, hk'.nat, fun n X v => ?_, fun n r' => ?_, fun n x => ?_⟩, ?_, ?_⟩
  · rw [hc, Nat.cast_smul_eq_nsmul]
  · refine ⟨renameInvariantsHom J n (g n) r', hk.inv n _ _ ?_, hk'.inv n _ _ ?_⟩
    · rw [renameInvariantsHom_val]; exact c₁ n _
    · rw [renameInvariantsHom_val]; exact c₂ n _
  · refine ⟨hk.inv n _ _ ?_, hk'.inv n _ _ ?_⟩
    · rw [Pk.hD.hs, Pk'.hD.hs, Pk.hE.s, Pk'.hE.s, Pk.hC.s, Pk'.hC.s]; exact (hk.gen n).1 x
    · rw [Pk.hD.hs, Pk'.hD.hs, Pk.hE.s, Pk'.hE.s, Pk.hC.s, Pk'.hC.s]; exact (hk'.gen n).1 x
  · intro n i j hij
    exact ⟨hk.inv n _ _ ((hk.gen n).2.2 i j (kerOp_id hd hd' hK' n i j hij)),
      hk'.inv n _ _ ((hk'.gen n).2.2 j i (kerOp_S hd hd' hS hsu n j i hij.symm))⟩
  · intro n x r r' hr hr'
    have e₁ := c₁ n (𝒬'.laurentToHecke J n x)
    have e₂ := c₂ n (𝒬'.laurentToHecke J n x)
    rw [renR_apply_laurent] at e₁ e₂
    exact ⟨hk.inv n _ _ (by rw [hr, hr']; exact e₁), hk'.inv n _ _ (by rw [hr, hr']; exact e₂)⟩
end
section
variable {L : CharactersWithLocalConditions.Fld} [NumberField L] {m l q h : ℕ} [Fact l.Prime] {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U}
  {𝒬 𝒬' : GlobalLevelData Λ m (GLa L m)} {Jl Jl' : LvJ L m} {ix : ∀ n, 𝒬.I n → Pl L × ℕ × Bool} {ix' : ∀ n, 𝒬'.I n → Pl L × ℕ × Bool}
  {O A : Type} [CommRing O] [CommRing A] [Algebra O A] {J : Ideal A} {η : Fin h → A} {c : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m}

theorem part2 (hKM : Classicality.T.KerMap) (Pk : CochainPackage 𝒬 J (GLq L m) (AdelicGLBiSet L m) η c) (Pk' : CochainPackage 𝒬' J (GLq L m) (AdelicGLBiSet L m) η c) (hm : 0 < m)
    (hd : GeneralLinearGlobalData 𝒬 Jl ix) (hd' : GeneralLinearGlobalData 𝒬' Jl' ix') (hJ : Jl' = Jl) (f : ∀ n, 𝒬.I n → 𝒬'.I n) (hf : ∀ n i, ix' n (f n i) = ix n i)
    {𝒢 σ : Type} [Group 𝒢] (P : HeckeMonoidDatum (GLq L m) 𝒢 σ) : ∃ ρ : ∀ n, 𝒬.WeylInvariantLevelRing J n →+* 𝒬'.WeylInvariantLevelRing J n,
    (∀ n t, ρ n (𝒬.tW J n t) = 𝒬'.tW J n (rename (f n) t)) ∧
    (∀ n (x : LaurentRingAtQ O q m) r, InvariantRing.val _ _ r = 𝒬.laurentToHecke J n x → InvariantRing.val _ _ (ρ n r) = 𝒬'.laurentToHecke J n x) ∧
    ∀ (Y : Type) [MulAction (GLq L m) Y] (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily (GLq L m) Y) (M : ProfiniteCoefficientModule A P.Δ) θ j b,
      ((Pk.𝒟.cy P 𝒜 ℬ M).cone θ).KillsCohomology₂ U j b ↔ ((Pk'.𝒟.cy P 𝒜 ℬ M).cone (piMvPolynomialMap σ ρ θ)).KillsCohomology₂ U j (piMvPolynomialMap σ ρ b) := by
  have hK : 𝒬.K = 𝒬'.K := by rw [hd.K, hd'.K, hJ]
  obtain ⟨τC, τ, hk⟩ := hKM desc_holds O A (GLq L m) L (GLa L m) (AdelicGLBiSet L m) l q m h U Λ 𝒬 J η c Pk (GLa L m) (AdelicGLBiSet L m) 𝒬' Pk'
    (kerId _) hm (isEquivariantKernel_id hd hd' hK.ge)
  obtain ⟨τC', τ', hk'⟩ := hKM desc_holds O A (GLq L m) L (GLa L m) (AdelicGLBiSet L m) l q m h U Λ 𝒬' J η c Pk' (GLa L m) (AdelicGLBiSet L m) 𝒬 Pk
    (kerId _) hm (isEquivariantKernel_id hd' hd hK.le)
  have hk1 : ∀ {Z V : Type} [AddCommGroup V] (f : Z → V), kernelSum (kerId Z) (kernelSum (kerId Z) f) = (1 : ℕ) • f := fun f => by
    rw [kernelMap_kerId, kernelMap_kerId, one_smul]
  have hc : ∀ n X v, τ' n X (τ n X v) = v := fun n X v => by
    rw [IntertwinedOperatorRenaming.comp_D hk hk' 1 (IntertwinedOperatorRenaming.comp_C hk hk' 1 fun n X x => hk1 _), one_smul]
  have hc' : ∀ n X v, τ n X (τ' n X v) = v := fun n X v => by
    rw [IntertwinedOperatorRenaming.comp_D hk' hk 1 (IntertwinedOperatorRenaming.comp_C hk' hk 1 fun n X x => hk1 _), one_smul]
  have hNZ : ∀ n, NeZero (l ^ n) := fun n => ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
  set ρ : ∀ n, 𝒬.WeylInvariantLevelRing J n →+* 𝒬'.WeylInvariantLevelRing J n := fun n => renameInvariantsHom J n (f n) with hρ
  have c₁ : ∀ n (x : 𝒬.R J n), IsIntertwined τC n x (renameOperators₂ J n (f n) x) := fun n x =>
    intertwines_of_generators τC n (RingHom.id _) (renameOperators₂ J n (f n))
      (fun a => by rw [renR_apply_o]; exact (hk.gen n).1 a)
      (fun i => by rw [renR_apply_op]; exact (hk.gen n).2.2 _ _ (kerOp_id hd hd' hK.ge n i _ (hf n i).symm))
      (fun z => by rw [renR_apply_delta]; exact ((hk.gen n).2.1 z).1)
      (fun z => by rw [renR_apply_t]; exact ((hk.gen n).2.1 z).2.1)
      (fun z => by rw [renR_apply_t_inv]; exact ((hk.gen n).2.1 z).2.2) x
  have c₂ : ∀ n (x : 𝒬.R J n), IsIntertwined τC' n (renameOperators₂ J n (f n) x) x := fun n x =>
    intertwines_of_generators τC' n (renameOperators₂ J n (f n)) (RingHom.id _)
      (fun a => by rw [renR_apply_o]; exact (hk'.gen n).1 a)
      (fun i => by rw [renR_apply_op]; exact (hk'.gen n).2.2 _ _ (kerOp_id hd' hd hK.le n _ i (hf n i)))
      (fun z => by rw [renR_apply_delta]; exact ((hk'.gen n).2.1 z).1)
      (fun z => by rw [renR_apply_t]; exact ((hk'.gen n).2.1 z).2.1)
      (fun z => by rw [renR_apply_t_inv]; exact ((hk'.gen n).2.1 z).2.2) x
  have i₁ : ∀ n r, IsIntertwined τ n r (ρ n r) := fun n r => hk.inv n _ _ (by rw [hρ, renameInvariantsHom_val]; exact c₁ n _)
  have i₂ : ∀ n r, IsIntertwined τ' n (ρ n r) r := fun n r => hk'.inv n _ _ (by rw [hρ, renameInvariantsHom_val]; exact c₂ n _)
  refine ⟨ρ, fun n t => Subtype.ext (renR_algebraMap J n (f n) t), fun n x r hr => by rw [hρ, renameInvariantsHom_val, hr, renR_apply_laurent], ?_⟩
  intro Y _ 𝒜 ℬ M θ j b
  have e1 : ∀ {R₀ : ℕ → Type} [∀ n, CommRing (R₀ n)] (b₀ : ∀ n, MvPolynomial σ (R₀ n)), cR σ (1 : ∀ n, R₀ n) * b₀ = b₀ :=
    fun b₀ => funext fun n => by show C 1 * b₀ n = b₀ n; rw [map_one, one_mul]
  have rel : ∀ x : ∀ n, MvPolynomial σ (𝒬.WeylInvariantLevelRing J n), CoeffwiseRelated σ (fun n r r' => r' = ρ n r) x (piMvPolynomialMap σ ρ x) := fun x n d =>
    (MvPolynomial.coeff_map (ρ n) (x n) d)
  have rel' : ∀ x : ∀ n, MvPolynomial σ (𝒬.WeylInvariantLevelRing J n), CoeffwiseRelated σ (fun n r' r => r' = ρ n r) (piMvPolynomialMap σ ρ x) x := fun x n d =>
    (MvPolynomial.coeff_map (ρ n) (x n) d)
  constructor
  · intro hb
    have := sNatK_holds A (GLq L m) 𝒢 σ Y U (𝒬'.WeylInvariantLevelRing J) Pk'.𝒟 P 𝒜 ℬ (𝒬.WeylInvariantLevelRing J) Pk.𝒟 (fun n r' r => r' = ρ n r) τ' τ 1 M
      [(piMvPolynomialMap σ ρ θ, θ)] (piMvPolynomialMap σ ρ b) b j
      ⟨hk'.nat.nat, hk'.nat.rho, fun n X r' r v hr => by subst hr; exact i₂ n r X v⟩
      ⟨hk.nat.nat, hk.nat.rho, fun n X r r' v hr => by subst hr; exact i₁ n r X v⟩
      (fun n X v => by rw [Pi.one_apply, one_smul, hc']) (fun x hx => by
        rw [List.mem_singleton] at hx; subst hx; exact rel' θ) (rel' b) hb
    rw [e1] at this
    exact this
  · intro hb
    have := sNatK_holds A (GLq L m) 𝒢 σ Y U (𝒬.WeylInvariantLevelRing J) Pk.𝒟 P 𝒜 ℬ (𝒬'.WeylInvariantLevelRing J) Pk'.𝒟 (fun n r r' => r' = ρ n r) τ τ' 1 M
      [(θ, piMvPolynomialMap σ ρ θ)] b (piMvPolynomialMap σ ρ b) j
      ⟨hk.nat.nat, hk.nat.rho, fun n X r r' v hr => by subst hr; exact i₁ n r X v⟩
      ⟨hk'.nat.nat, hk'.nat.rho, fun n X r' r v hr => by subst hr; exact i₂ n r X v⟩
      (fun n X v => by rw [Pi.one_apply, one_smul, hc]) (fun x hx => by
        rw [List.mem_singleton] at hx; subst hx; exact rel θ) (rel b) hb
    rw [e1] at this
    exact this
end
end KernelMaps

theorem levelChange_holds : Classicality.T.LevelChange := by
  intro hKM L _ _ m l q h _ U Λ 𝒬 Jl S ix O A 𝒢 σ _ _ _ _ J η c Pk P jp hm hd hG hA hη hlJ 𝒬' Jl' ix' Pk' hd'
  exact ⟨fun hL' hJ hl hix => KernelMaps.part1 hKM Pk Pk' hm hd hd' hG.lev hL' hJ hl hix,
    fun hJ f hf => KernelMaps.part2 hKM Pk Pk' hm hd hd' hJ f hf P⟩
end IntegralDuality

end
end
section

namespace Classicality
namespace SiegelCochainTowers
theorem packageExists_holds : T.PackageExists := NormFunctor.C.packageExists_of_quotient eEx
theorem fibreTowerFinite_holds : T.FibreTowerFinite := fibreTowerFiniteOfParts_holds lev_holds finM_holds brF_holds (twOf_holds towerLongExactSequence_holds twLaw_holds) twLaw_holds towerLongExactSequence_holds
  twMaps_holds coef_holds (twFin_holds towerLongExactSequence_holds twLaw_holds twDep_holds) towerNakayama_holds twDep_holds
theorem zInBig : T.ZInBig := CoefficientFieldEnlargement.zInBig
  (zMore_holds (zMoreX_holds UnitaryCusps.qglEx (zPt_of T.packageOfSlowGrowth_holds cEx packageExists_holds IntegralDuality.levelChange_holds kerMap_holds IntegralDuality.generalLinearCohomologyBounds_holds fibreTowerFinite_holds extPt_holds ptOf_holds
    locIw_holds ptsId_holds)))
  (zScal_of T.packageOfSlowGrowth_holds cEx packageExists_holds UnitaryCusps.qglEx IntegralDuality.levelChange_holds kerMap_holds baseCh modEx_holds monoA_holds ptsId_holds twLaw_holds twMaps_holds)
  zRoots_holds IndexMapTransitivity.zRelTr
end SiegelCochainTowers
end Classicality
end
