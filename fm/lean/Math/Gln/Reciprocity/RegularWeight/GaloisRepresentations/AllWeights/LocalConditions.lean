import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineBox.Statements
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableDeformations.SteinbergForms
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineFrobenius.WeightRangeTwist
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.AllWeights.RingComparison
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.WeightedPoints.Statement
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.DegreeShifting
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.WeightChangeAtP.DegreeShiftingStatement
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.ReciprocityStatements
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.ArithmeticFrobenius
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.SmallIwahoriLevels
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.PolarizationCharacters
import Gln.Reciprocity.RegularWeight.Statements.LocalGlobalCompatibility.ParametricShiftingStatements
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.AllWeights.PairSeparation
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace FamilyLocalConditions
variable {L : Fld} [NumberField L] [IsCMField L] {l : ℕ} [Fact l.Prime]

def ovr {a : Pl L} {P : Ideal Zb} (h : TameTaylorWilesSystems.Ov a P) : UnitarySimilitudeShimura.Over L a := ⟨P, h.1, h.2.symm⟩

theorem frob_ev {ι : Ql l ≃+* ℂ} {N : ℕ} {S : Finset (Pl L)} {Q : AutomorphicRepresentationsGL.Cusp L (Fin N)} {r : Rep N (Ol l)}
    (h : ∀ w ∉ S, ∀ v : UnitarySimilitudeShimura.Over L w, UnitarySimilitudeShimura.HasFrobeniusCharpoly ι L v.P r (UnitaryTraceFormula.NormalizedHeckePolynomial N w (AutomorphicTensorProduct.sat (Q.loc w)))) :
    ∀ᶠ w in Filter.cofinite, ∀ v : UnitarySimilitudeShimura.Over L w, UnitarySimilitudeShimura.HasFrobeniusCharpoly ι L v.P r (UnitaryTraceFormula.NormalizedHeckePolynomial N w (AutomorphicTensorProduct.sat (Q.loc w))) :=
  Filter.eventually_cofinite.2 (S.finite_toSet.subset fun w hw => by_contra fun hS => hw (h w hS))

theorem l_mem {a : Pl L} {P : Ideal Zb} (ha : a ∈ UnitaryTraceFormula.ovP L l) (hP : TameTaylorWilesSystems.Ov a P) : (l : Zb) ∈ P := by
  have h : ((l : 𝓞 L)) ∈ a.asIdeal := ha
  rw [← hP.2] at h
  simpa using Ideal.mem_comap.1 h

theorem cris (hCr : FramedDeformation.CrystallineBox.CrystallineAnyWeight) {ι : Ql l ≃+* ℂ} {E₀ : Fld} {B : ℕ} {a : Pl L} {N : ℕ} {S : Finset (Pl L)}
    (x : GPt l ι E₀ N S) {P : Ideal Zb} (hN : 1 < N) (hx : IsRegAlgConjSelfDualCuspidalPoint ι False B a x) (ha : a ∈ UnitaryTraceFormula.ovP L l)
    (hP : TameTaylorWilesSystems.Ov a P) : AutomorphyLifting.X.IsCrystallineWeightsIn N (-(B : ℤ)) ((B : ℤ) + N) L P x.r := by
  cases N with
  | zero => omega
  | succ n =>
    obtain ⟨Q, wt, hQ, hC, hS, hA, -, hB, hF⟩ := hx
    have hA' : AutomorphicRepresentationsGL.Fixes (Q.loc a) (SymplecticTransfer.IntegralGLSubgroup a (Fin (n + 1))) := by simpa [HasIwahoriOrHyperspecialFixedVector, iwahoriOrHyperspecialLevel₂] using hA
    have hsph : (Q.loc a).Sph := hA'
    obtain ⟨h1, M, h2, h3⟩ := hCr L l ι n Q wt x.r (by omega) hQ hC.2.2 x.at'.1 x.at'.2.1 (frob_ev hF) a
      (ovr hP) ha hsph
    refine ⟨h1, M, h2, fun j hj h hh => ?_⟩
    obtain ⟨u, v⟩ := h3 j hj h hh
    have b1 := (abs_le.1 (hB (ι.toRingHom.comp (j.comp (algebraMap L Qb))) (Fin.last n))).1
    have b2 := (abs_le.1 (hB (ι.toRingHom.comp (j.comp (algebraMap L Qb))) 0)).2
    constructor <;> push_cast <;> omega

theorem semi (hAB : SemistableCompatibility.T.IwahoriCuspFormGaloisRep) {ι : Ql l ≃+* ℂ} {E₀ : Fld} {B : ℕ} {a : Pl L} {N : ℕ} {S : Finset (Pl L)}
    (x : GPt l ι E₀ N S) {P : Ideal Zb} (hN : 1 < N) (hG : NonPolarizableAndCovers.IsGoodField L l ι N)
    (hdeg : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → N ≤ PerfectRingCohomology.deg l L P) (hx : IsRegAlgConjSelfDualCuspidalPoint ι True B a x)
    (ha : a ∈ UnitaryTraceFormula.ovP L l) (hP : TameTaylorWilesSystems.Ov a P) : SemistableCompatibility.IsSemistableWeightsInRange N (-(B : ℤ)) ((B : ℤ) + N) L P x.r := by
  cases N with
  | zero => omega
  | succ n =>
    obtain ⟨Q, wt, hQ, hC, hS, hA, -, hB, hF⟩ := hx
    have hiw : AutomorphicRepresentationsGL.Fixes (Q.loc a) (AutomorphicRepresentationsGL.Iw a (n + 1)) := by simpa [HasIwahoriOrHyperspecialFixedVector, iwahoriOrHyperspecialLevel₂] using hA
    refine hAB L l ι n Q wt x.r a (ovr hP) (-(B : ℤ)) ((B : ℤ) + ((n + 1 : ℕ) : ℤ)) (by omega) hG hC hS
      ⟨x.at'.1, x.at'.2.1, frob_ev hF⟩ ha (hdeg P hP.1 (l_mem ha hP)) hiw fun τ i => ?_
    have b := abs_le.1 (hB τ i)
    constructor <;> push_cast <;> omega

theorem cyclotomicTwistLocalCondition_crystalline (hCr : FramedDeformation.CrystallineBox.CrystallineAnyWeight) {m : ℕ} (hm : 1 < m) (ι : Ql l ≃+* ℂ) (E₀ : Fld) (B : ℕ) :
    CyclotomicTwistLocalCondition (L := L) ι E₀ False m B
      (fun n k P σ => AutomorphyLifting.X.IsCrystallineWeightsIn n (-(2 * (B : ℤ) + m)) (2 * (B : ℤ) + 3 * m) k P σ) := by
  intro a ha S x P e σ hx hP he hσ htw
  have h0 := cris hCr x (by omega : 1 < 2 * m) hx ha hP
  have h1 := EichlerShimuraIwahori.crystallineBox_cyclotomicTwist e hσ htw h0
  have he' := abs_le.1 he
  refine EichlerShimuraIwahori.crystallineBox_mono ?_ ?_ h1 <;> push_cast at he' ⊢ <;> omega

theorem cyclotomicTwistLocalCondition_semistable (hAB : SemistableCompatibility.T.IwahoriCuspFormGaloisRep) {m : ℕ} (hm : 1 < m) (ι : Ql l ≃+* ℂ) (E₀ : Fld) (B : ℕ)
    (hG : NonPolarizableAndCovers.IsGoodField L l ι (2 * m)) (hdeg : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → 2 * m ≤ PerfectRingCohomology.deg l L P) :
    CyclotomicTwistLocalCondition (L := L) ι E₀ True m B
      (fun n k P σ => SemistableCompatibility.IsSemistableWeightsInRange n (-(2 * (B : ℤ) + m)) (2 * (B : ℤ) + 3 * m) k P σ) := by
  intro a ha S x P e σ hx hP he hσ htw
  have h0 := semi hAB x (by omega : 1 < 2 * m) hG hdeg hx ha hP
  have h1 := EichlerShimuraIwahori.semistableBox_cyclotomicTwist e hσ htw h0
  have he' := abs_le.1 he
  refine EichlerShimuraIwahori.semistableBox_mono ?_ ?_ h1 <;> push_cast at he' ⊢ <;> omega

end FamilyLocalConditions
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open FramedDeformation (Trc)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
def GamEx : Prop := ∀ (m A B' dL : ℕ) (l : ℕ) [Fact l.Prime] (cc : Fin dL → Fin dL), 1 < m →
  ∃ (𝓔 : Finset ℤ) (Γ : MvPolynomial (Option (Fin dL × Fin m)) ℤ), ChangeOfWeight.NonvanishingAtGenericRoots l cc 𝓔 Γ ∧
    (∀ e ∈ 𝓔, e ≤ -2 * (A : ℤ) ∨ 2 * ((m : ℤ) + A) - 2 ≤ e) ∧
  ∀ (L : Fld) [NumberField L] [IsCMField L] (E : Cf l) (J : NormFunctor.LvJ L m) (S S' : Finset (Pl L)) (E₀ : Fld) (q n ℓ : ℕ)
    (Q : FramedDeformation.TaylorWilesPrimes q) (Y : TaylorWilesLevelData₂ (l := l) E J S q n) (cv : Pl L → (Ol l)ˣ) (w : Fin dL → Pl L) (ix : Fin dL × Fin m → Y.I),
    ℓ.Prime → ℓ ≠ l → MiddleDegreeVanishing.SplitsCompletelyIn L ℓ → NormFunctor.TwOf Y Q (NormFunctor.placesOverSplitPrimes E₀ L) → Function.Injective w →
    (∀ v : Pl L, (ℓ : 𝓞 L) ∈ v.asIdeal ↔ v ∈ Set.range w) → (∀ k, w (cc k) = cP (w k)) →
    (∀ z, (Y.inj (ix z)).1.1 = w z.1 ∧ (Y.inj (ix z)).2 = z.2) → (∀ k, cv (w k) = 1) →
    (∀ v ∈ S', (ℓ : 𝓞 L) ∉ v.asIdeal) → (∀ i, Y.w i ∈ S') →
    IsClearedGenericElement Y E₀ A B' S' cv ℓ (aeval (fun o : Option (Fin dL × Fin m) => o.elim (ℓ : MvPolynomial Y.I (OE E)) fun z => X (ix z)) Γ)
def LiftingTheExponentPlaces : Prop := ∀ (L : Fld) [NumberField L] [IsCMField L] (l m c : ℕ) [Fact l.Prime] (E₀ : Fld),
  (∀ z : Qb, z ^ l = 1 → z ∈ L) → NormFunctor.heckeComparisonPlaces₂ l c E₀ L ⊆ heckeComparisonPlaces l (c + m) m E₀ L
def ParametricDegreeShiftLocalGlobal : Prop := ∀ m : ℕ, 1 < m → ∃ B' : ℕ → ℕ, ∀ (iw : Prop) (l : ℕ) [Fact l.Prime]
  (Bx : ℕ → ∀ n, Fld → Ideal Zb → Rep n (Ol l) → Prop), ∃ rad : ℕ → ℝ → ℝ → ℝ, (∀ a δ₀ ε, 0 < δ₀ → 0 < ε → 0 < rad a δ₀ ε) ∧
  ∀ (L : Fld) [NumberField L] [IsCMField L] (ι : Ql l ≃+* ℂ) (J : NormFunctor.LvJ L m) (S : Finset (Pl L)) (E₀ : Fld)
    (R' : Rep m (Ol l)) (a : ℕ) (δ₀ : ℝ), NormFunctor.AdmissibleFieldData l m L E₀ S → (∀ z : Qb, z ^ l = 1 → z ∈ L) → NormFunctor.IsHyperspecialOutsideLevel l J S →
    (∀ w ∈ UnitaryTraceFormula.ovP L l, J w = iwahoriOrHyperspecialLevel₂ iw m w) → NormFunctor.IsPrincipalCongruenceLevel l J → IsRep (Gal L) R' →
    (∀ w ∉ S, ∀ P, TameTaylorWilesSystems.Ov w P → Unram L P R') → ChangeOfWeight.CyclotomicGramBound L a R' → 0 < δ₀ →
    (∀ A, CyclotomicTwistLocalCondition (L := L) ι E₀ iw m (B' A) (Bx A)) →
    ChangeOfWeight.DegreeShiftingAllWeights ι J S E₀ (fun A => torsionBoxOf m (Bx A)) R' δ₀ (rad a δ₀)
def ParametricDegreeShiftOfInputs : Prop := IdealPowersAnnihilateCohomology → WeightedPointsKillIdeal → HeckePullbackFormalProperties → CentralOperatorValueIsUnit → GamEx → SepTh → ThetaH → TaylorWilesDataComparison → LiftingTheExponentPlaces → GoodOf → ParametricDegreeShiftLocalGlobal
def CrystallineShiftOfParametric : Prop := ParametricDegreeShiftLocalGlobal → FramedDeformation.CrystallineBox.CrystallineAnyWeight → ChangeOfWeight.T.DegreeShiftingLocalGlobalWeight
def SemistableShiftOfParametric : Prop := ParametricDegreeShiftLocalGlobal → SemistableCompatibility.T.IwahoriCuspFormGaloisRep → GoodOf → SemistableCompatibility.T.IwahoriDegreeShifting
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open NormFunctor (LvJ levelArithmeticSubgroup arithmeticSubgroupEmbedding AnnihilatesLatticeCohomology IntegersModPrimePow)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace ComparisonCharacterSection

theorem twistValue_eq_one_of_mem_asIdeal {L : Fld} [NumberField L] {l : ℕ} [Fact l.Prime] {θ : G → (Ol l)ˣ} {cv : Pl L → (Ol l)ˣ} {q₂ : Pl L}
    {K0 : Fld} {ℓ : ℕ} {v : Pl L}
    (hcvF : ∀ w P φ, w ≠ q₂ → TameTaylorWilesSystems.Ov w P → IsFrob L P φ → cv w = θ φ⁻¹)
    (hθ : ∀ g ∈ Gal L ⊓ Gal K0, θ g = 1)
    (hK0 : ∀ P : Ideal Zb, P.IsMaximal → (ℓ : Zb) ∈ P → Dec P ≤ Gal K0)
    (hv : (ℓ : 𝓞 L) ∈ v.asIdeal) (hq : v ≠ q₂) : cv v = 1 := by
  obtain ⟨P, hP⟩ := TameTaylorWilesSystems.A2.exists_prime_over_place₂ v
  have := hP.1
  obtain ⟨φ, hφ⟩ := WeilDeligneTheory.ex_frob L P
  rw [hcvF v P φ hq hP hφ]
  have hℓP : (ℓ : Zb) ∈ P := by
    have h1 : (ℓ : 𝓞 L) ∈ P.under (𝓞 L) := by rw [hP.2]; exact hv
    rw [Ideal.under, Ideal.mem_comap, map_natCast] at h1
    exact h1
  have hD := hK0 P hP.1 hℓP (EtaleCohomologyTheory.Frob.frob_mem_dec hφ)
  exact hθ φ⁻¹ (Subgroup.mem_inf.2 ⟨(Gal L).inv_mem hφ.1, (Gal K0).inv_mem hD⟩)

theorem hinfSubgroup_le_gal {l : ℕ} [Fact l.Prime] (L : Fld) : FramedDeformation.CyclotomicTowerGroup l L ≤ Gal L := by unfold FramedDeformation.CyclotomicTowerGroup; exact inf_le_left

theorem exists_isComplexConj : ∃ c : G, AutomorphicRepresentationsGL.IsCx c := AutomorphicRepresentationsGL.La.exists_complexConjugation₂

theorem mem_of_mem_span_mul_prod_pow_one {R : Type} [CommRing R] (x : R) (𝔍 : Fin 1 → Ideal R) (f : R)
    (hf : f ∈ (Ideal.span {x} * ∏ i, 𝔍 i) ^ 1) : f ∈ 𝔍 0 := by
  rw [pow_one, Fin.prod_univ_one] at hf
  exact Submodule.mul_le.2 (fun a _ b hb => (𝔍 0).mul_mem_left a hb) hf

theorem sec1 {L : Fld} [NumberField L] [IsCMField L] {m l : ℕ} [Fact l.Prime] {E : Cf l} {J : LvJ L m}
    {S : Finset (Pl L)} {q n d : ℕ} (Y : TaylorWilesLevelData₂ (l := l) E J S q n) (W : levelArithmeticSubgroup l J →* Matrix (Fin d) (Fin d) (OE E)) (b : ℕ)
    (g : MvPolynomial Y.I (OE E)) :
    ∀ f ∈ (Ideal.span {rename Sum.inl g} * ∏ i : Fin 1, (fun _ => AnnihilatorTaylorWilesEnlarge.cohomologyAnnihilator₂ Y W b) i) ^ 1, ∀ j,
      AnnihilatesLatticeCohomology Y.a₁ (arithmeticSubgroupEmbedding l J) W (IntegersModPrimePow E b) j f :=
  fun f hf => (AnnihilatorTaylorWilesEnlarge.mem_cohomologyAnnihilator Y W b f).1 (mem_of_mem_span_mul_prod_pow_one _ (fun _ => AnnihilatorTaylorWilesEnlarge.cohomologyAnnihilator₂ Y W b) f hf)

theorem mem_integers_of_pow_eq_one {l l₂ : ℕ} [Fact l.Prime] {E : Cf l} (hE : ∀ z : Ql l, z ^ l₂ = 1 → z ∈ OE E) (u : (Ol l)ˣ)
    (hu : u ^ l₂ = 1) : ((u : Ol l) : Ql l) ∈ OE E ∧ (((u⁻¹ : (Ol l)ˣ) : Ol l)).1 ∈ OE E := by
  constructor
  · apply hE
    have := congrArg (fun v : (Ol l)ˣ => ((v : Ol l) : Ql l)) hu
    simpa using this
  · apply hE
    have hu' : u⁻¹ ^ l₂ = 1 := by rw [inv_pow, hu, inv_one]
    have := congrArg (fun v : (Ol l)ˣ => ((v : Ol l) : Ql l)) hu'
    simpa using this

end ComparisonCharacterSection
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅)
open FramedDeformation (Trc HasRepresentativeNear TaylorWilesPrimes CyclotomicTowerGroup)
open NormFunctor (TaylorWilesLevelData LvJ levelAwayFromPrime levelArithmeticSubgroup arithmeticSubgroupEmbedding sphericalHeckeMultiset IxS TwOf placesOverSplitPrimes heckeComparisonPlaces₂ AnnihilatesLatticeCohomology IntegersModPrimePow LatOf IsHyperspecialOutsideLevel AdmissibleFieldData IsPrincipalCongruenceLevel IsHeckeEigenvalueOfRep TorsionRepOfLevel TorsionLocalCondition mkT incO elementarySymmetricValue Cmn)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
open ApproximationGaloisAntitone AnnihilatorTaylorWilesEnlarge ComparisonCharacterSection

theorem parametricDegreeShiftOfInputs_holds : ParametricDegreeShiftOfInputs := by
  intro hK hP hPL hCU hGam hS hT hW hLTE hGd m hm
  choose B' hB' using hK m
  refine ⟨B', ?_⟩
  intro iw l _ Bx
  obtain ⟨rad, hrad, hPt⟩ := hP m l hm
  refine ⟨rad, hrad, ?_⟩
  intro L _ _ ι J S E₀ R' a δ₀ hFld hmu hGood hatl hPrin hRep hunr hGram hδ₀ hAx
  intro M u h hM hGO hLM hRM hh
  have hm0 : 0 < m := by omega
  obtain ⟨cx, hcx⟩ := exists_isComplexConj
  obtain ⟨l₂, q₂, Q₂, θ, cv, hl₂p, hl₂m, hl₂l, hq₂S, hcq₂S, hcq₂, hQ₂, hθm, hθl₂, hK', hine, hz, hcv, hcvF, hTwC⟩ :=
    hT L l M S (m ^ 2) cx hM hcx
  obtain ⟨K0, hK0f, hK0θ⟩ := id hK'
  have hsep := fun (h0 : G) (h0m : h0 ∈ CyclotomicTowerGroup l L) =>
    hS L l m l₂ R' M cx h0 θ hcx hM hGO hLM hRep hRM h0m hl₂p hl₂m hl₂l hθm hθl₂ hK' hz
  obtain ⟨⟨Kk, hKfin, hKcomm, hKθ⟩, -⟩ := hsep 1 (Subgroup.one_mem _)
  choose h' hh'H hh'M hh'S using fun i => (hsep (h i) (hh i)).2
  obtain ⟨E₂, hE₂f, hE₂⟩ := e2_ex (l := l) l₂ hl₂p.pos
  obtain ⟨k₀, hk₀c, hk₀J⟩ := hPrin
  set S₂ := insert q₂ (insert (cP q₂) S) with hS₂
  let m₀ : Pl L → ℕ := fun v => if v ∈ S then k₀ v else 1
  have hm₀c : ∀ v, m₀ (cP v) = m₀ v := by
    intro v
    by_cases hv : v ∈ S
    · have hc : cP v ∈ S := (hFld.split v hv).2
      simp only [m₀, hv, hc, if_true, hk₀c]
    · have hc : cP v ∉ S := fun hc => hv (by simpa [UnitaryLift.conjPlace_conjPlace₆] using (hFld.split _ hc).2)
      simp only [m₀, hv, hc, if_false]
  have hm₀J : ∀ v ∈ S, v ∉ UnitaryTraceFormula.ovP L l → J v = UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ v m (m₀ v) := by
    intro v hv hov; simp only [m₀, hv, if_true]; exact hk₀J v hov
  have hm₀S : ∀ v ∉ S, m₀ v = 1 := by intro v hv; simp only [m₀, hv, if_false]
  obtain ⟨c₁, hc₁⟩ := hPt L ι J S S₂ E₀ R' a δ₀ cv θ q₂ Q₂ l₂ cx m₀ hmu hFld hGood hRep hunr hGram hcx hδ₀
    hl₂p.pos hq₂S hcq₂ hQ₂ hS₂ hm₀c hcv hcvF hθm hθl₂ hK' hine
  obtain ⟨n₁, hn₁⟩ := n0_ex (l := l) q₂
  obtain ⟨n₂, hn₂⟩ := n0_ex (l := l) (cP q₂)
  refine ⟨E₂, h', fun _ => Kk, K0, c₁, hE₂f, hK0f, fun i => ⟨hh'H i, hh'M i⟩, fun _ => hKfin, fun _ => hKcomm, ?_⟩
  intro c hc E hE₂E hEf hRE θ' T q ιq dL cc hθ' hTo A wt V _ _ ρC d W hwtb hanti hwt hlat
  have hroots : ∀ z : Ql l, z ^ l₂ = 1 → z ∈ OE E := hE₂ E hE₂E
  obtain ⟨N₁, hN₁⟩ := hB' A iw L l ι wt J S S₂ E₀ E cv q₂ m₀ V ρC d q W hm hwtb hFld hGood hatl hEf hwt
    hlat hq₂S hcq₂ hS₂ hm₀c hm₀J hm₀S (fun v => (mem_integers_of_pow_eq_one hroots (cv v) (hcv v)).1)
    (fun v => (mem_integers_of_pow_eq_one hroots (cv v) (hcv v)).2) (fun k mm h1 => hTwC m k S₂ mm (by simp [hS₂]) h1)
  obtain ⟨Kf, hKf⟩ := hc₁ c hc E θ' T q A (B' A) N₁ iw (Bx A) hEf hRE hroots hθ' hTo (hAx A)
  obtain ⟨𝓔, Γ, hΓok, h𝓔, hΓ⟩ := hGam m A (B' A) dL l cc hm
  refine ⟨0, 1, fun a₂ ε K' => max (Kf a₂ ε K') (max n₁ n₂), 𝓔, Γ, hΓok, h𝓔, ?_⟩
  intro n b Q Y hbn hQ hi hTw
  by_cases hn : n < max n₁ n₂
  · refine ⟨∅, fun ℓ _ _ _ _ _ w ix _ _ _ _ => ⟨fun _ => cohomologyAnnihilator₂ Y W b, sec1 Y W b _, ?_⟩⟩
    intro i a₂ ε K K' E' hE x t δ hε hKf' hKb
    exfalso
    have h2 := le_trans (le_max_right _ _) hKf'
    omega
  rw [not_lt] at hn
  obtain ⟨htw, htw2⟩ := hW L m l E J S E₀ q n Q Y hm0 hEf hGood hFld hTw T hQ hTo (fun i => (hi i).1)
  have hne1 : ∀ i, Y.w i ≠ q₂ := by
    intro i he; apply hn₁ n (le_of_max_le_left hn); rw [← he]; exact (htw2 i).2.2.1
  have hne2 : ∀ i, Y.w i ≠ cP q₂ := by
    intro i he; apply hn₂ n (le_of_max_le_right hn); rw [← he]; exact (htw2 i).2.2.1
  have hTW2 := taylorWilesData_insert_conj_pair htw q₂ hne1 hne2
  have hsepi : ∀ i, SepAt R' θ cx (Q.φ i) := by
    intro i
    have hA := Subgroup.mem_inf.1 (hi i).2.1
    have hML : (h' (ιq i))⁻¹ * Q.φ i ∈ Gal L := gal_anti hLM hA.1
    have hφ : Q.φ i ∈ Gal L := by
      have := (Gal L).mul_mem (ComparisonCharacterSection.hinfSubgroup_le_gal L (hh'H (ιq i))) hML
      simpa using this
    obtain ⟨h1, h2⟩ := hKθ _ (Subgroup.mem_inf.2 ⟨hML, hA.2⟩)
    exact hh'S (ιq i) (Q.φ i) hφ hA.1 h1 h2
  obtain ⟨bad₂, hbad₂⟩ := hKf n b Q Y hbn hQ hTw hTW2 (fun i => ⟨(hi i).1, hsepi i, (hi i).2.2⟩)
  obtain ⟨bad₁, hbad₁⟩ := hN₁ n b Q Y hTw hTW2 (fun i => (htw2 i).2.1)
  obtain ⟨bad₃, hbad₃⟩ := bad_ex (addTaylorWilesPlaces S₂ Y.w)
  refine ⟨bad₁ ∪ bad₂ ∪ bad₃ ∪ {l}, ?_⟩
  intro ℓ hℓp hℓbad hℓs hℓdiv hK0 w ix hwinj hwr hcc hix
  have hℓ1 : ℓ ∉ bad₁ := fun hb => hℓbad (by simp [hb])
  have hℓ2 : ℓ ∉ bad₂ := fun hb => hℓbad (by simp [hb])
  have hℓ3 : ℓ ∉ bad₃ := fun hb => hℓbad (by simp [hb])
  have hℓl : ℓ ≠ l := fun he => hℓbad (by simp [he])
  obtain ⟨R, hR⟩ := hbad₁ ℓ hℓp hℓ1 hℓs
  have hwS : ∀ i, Y.w i ∈ addTaylorWilesPlaces S₂ Y.w := fun i => by simp [addTaylorWilesPlaces]
  have hℓS : ∀ v ∈ addTaylorWilesPlaces S₂ Y.w, (ℓ : 𝓞 L) ∉ v.asIdeal := hbad₃ ℓ hℓp hℓ3
  have hq₂A : q₂ ∈ addTaylorWilesPlaces S₂ Y.w := by simp [addTaylorWilesPlaces, hS₂]
  have hcvw : ∀ k, cv (w k) = 1 := by
    intro k
    have hmem : (ℓ : 𝓞 L) ∈ (w k).asIdeal := (hwr (w k)).2 ⟨k, rfl⟩
    have hnq : w k ≠ q₂ := fun he => hℓS q₂ hq₂A (he ▸ hmem)
    exact twistValue_eq_one_of_mem_asIdeal hcvF hK0θ hK0 hmem hnq
  have hg := hΓ L E J S (addTaylorWilesPlaces S₂ Y.w) E₀ q n ℓ Q Y cv w ix hℓp hℓl hℓs hTw hwinj hwr hcc hix hcvw hℓS hwS
  have hℓc : ¬ l ^ (c + 1) ∣ ℓ ^ 2 - 1 := by
    have := hℓdiv 1 one_pos (by omega)
    rwa [mul_one] at this
  have hLg := hbad₂ ℓ hℓp hℓ2 hℓs hℓc R _ hg
  refine ⟨fun _ => cohomologyAnnihilator₂ Y W b, sec1 Y W b _, ?_⟩
  intro i a₂ ε K K' E' hE x t δ hε hKf' hKb hfin hker hxC ht hval hδ hxU hApx hδε hesy
  have hAnn : ∀ f, AnnihilatesCohomology Y W b f → x f = 0 := fun f hf => hker ((mem_cohomologyAnnihilator Y W b f).2 hf)
  have hunits := hCU L m l E J S E₀ q n Q Y hm0 hEf hGood hFld hTw d b W _ x hAnn
  have hHx : R.All cv (m ^ 2 * Fintype.card (AutomorphicRepresentationsGL.CP L)) ℓ N₁ fun S' I => KillsSplitPolynomials E₀ (extendHeckePoint Y S' x) I :=
    all_mono R cv _ ℓ N₁ (fun S'' I hI => (hPL L m l E J S E₀ q n Q Y hm0 hEf hGood hFld hTw S'').1 I _ x hunits
      (fun f hf => (RingHom.mem_ker).2 (hAnn f (hI f hf)))) hR
  obtain ⟨ρ, h1, -, h3⟩ := hLg a₂ ε K K' E' hE x t δ hε (le_trans (le_max_left _ _) hKf') hKb hfin hHx hxC ht hunits
    hval hδ hxU hApx hδε hesy
  exact ⟨ρ, h1, h3⟩

end WeightedShifting
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
noncomputable section
namespace WeightedShifting

theorem crystallineShiftOfParametric_holds : CrystallineShiftOfParametric := by
  intro hP hCr m hm
  obtain ⟨B', hB⟩ := hP m hm
  refine ⟨fun A => -(2 * (B' A : ℤ) + m), fun A => 2 * (B' A : ℤ) + 3 * m, fun A => by dsimp only; omega, ?_⟩
  intro l _
  obtain ⟨rad, hr, h⟩ := hB False l
    (fun A n k P σ => AutomorphyLifting.X.IsCrystallineWeightsIn n (-(2 * (B' A : ℤ) + m)) (2 * (B' A : ℤ) + 3 * m) k P σ)
  refine ⟨rad, hr, ?_⟩
  intro L _ _ ι J S E₀ R' a δ₀ h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact h L ι J S E₀ R' a δ₀ h1 h2 h3 (fun w hw => by rw [h4 w hw]; simp [iwahoriOrHyperspecialLevel₂]) h5 h6 h7 h8 h9
    (fun A => FamilyLocalConditions.cyclotomicTwistLocalCondition_crystalline hCr hm ι E₀ (B' A))

theorem semistableShiftOfParametric_holds : SemistableShiftOfParametric := by
  intro hP hAB hGood m hm
  obtain ⟨B', hB⟩ := hP m hm
  refine ⟨fun A => -(2 * (B' A : ℤ) + m), fun A => 2 * (B' A : ℤ) + 3 * m, fun A => by dsimp only; omega, ?_⟩
  intro l _
  obtain ⟨rad, hr, h⟩ := hB True l
    (fun A n k P σ => SemistableCompatibility.IsSemistableWeightsInRange n (-(2 * (B' A : ℤ) + m)) (2 * (B' A : ℤ) + 3 * m) k P σ)
  refine ⟨rad, hr, ?_⟩
  intro L _ _ ι J S E₀ R' a δ₀ h1 h2 h3 hd h4 h5 h6 h7 h8 h9
  exact h L ι J S E₀ R' a δ₀ h1 h2 h3 (fun w hw => by rw [h4 w hw]; simp [iwahoriOrHyperspecialLevel₂]) h5 h6 h7 h8 h9
    (fun A => FamilyLocalConditions.cyclotomicTwistLocalCondition_semistable hAB hm ι E₀ (B' A) ((hGood L m l ι E₀ S hm h1).2 hd) hd)

end WeightedShifting

end
end
section
open NumberField Polynomial
open CharactersWithLocalConditions
namespace WeightedShifting
namespace NormCongruentOne

theorem dvd_norm_sub_one (L : Fld) [NumberField L] (l : ℕ) [hl : Fact l.Prime]
    (hμ : ∀ z : Qb, z ^ l = 1 → z ∈ L) (w : IsDedekindDomain.HeightOneSpectrum (𝓞 L))
    (h : ¬ l ∣ Ideal.absNorm w.asIdeal) : l ∣ Ideal.absNorm w.asIdeal - 1 := by
  have : NeZero (l : ℚ) := ⟨by exact_mod_cast hl.out.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb l
  have hmem : ζ ∈ L := hμ ζ hζ.pow_eq_one
  set ζL : L := ⟨ζ, hmem⟩ with hζLdef
  have hζL : IsPrimitiveRoot ζL l :=
    IsPrimitiveRoot.of_map_of_injective (f := algebraMap L Qb) hζ (algebraMap L Qb).injective
  set ζO : 𝓞 L := ⟨ζL, hζL.isIntegral hl.out.pos⟩ with hζOdef
  have hζO : IsPrimitiveRoot ζO l :=
    IsPrimitiveRoot.of_map_of_injective (f := algebraMap (𝓞 L) L) hζL RingOfIntegers.coe_injective
  have : w.asIdeal.IsMaximal := w.isMaximal
  let F := 𝓞 L ⧸ w.asIdeal
  let _ : Field F := Ideal.Quotient.field w.asIdeal
  have hcard : Ideal.absNorm w.asIdeal = Nat.card F := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  have hlF : (l : F) ≠ 0 := by
    intro h0
    apply h
    have hch : ringChar F ∣ l := ringChar.dvd h0
    have hch1 : ringChar F = l := ((Nat.dvd_prime hl.out).mp hch).resolve_left CharP.ringChar_ne_one
    have : CharP F l := hch1 ▸ ringChar.charP F
    rw [hcard, ← CharP.eq F (CharP.addOrderOf_one F) this]
    exact addOrderOf_dvd_natCard _
  have : NeZero (l : F) := ⟨hlF⟩
  let π := Ideal.Quotient.mk w.asIdeal
  have hroot : IsRoot (cyclotomic l F) (π ζO) := by
    have := (hζO.isRoot_cyclotomic hl.out.pos).map (f := π)
    rwa [map_cyclotomic] at this
  have hprim : IsPrimitiveRoot (π ζO) l := (isRoot_cyclotomic_iff).mp hroot
  have hne : π ζO ≠ 0 := hprim.ne_zero hl.out.ne_zero
  have hord : orderOf (Units.mk0 (π ζO) hne) = l := by
    rw [← orderOf_units, Units.val_mk0, ← hprim.eq_orderOf]
  rw [hcard, ← Nat.card_units, ← hord]
  exact orderOf_dvd_natCard _

end NormCongruentOne
end WeightedShifting
end
section
namespace WeightedShifting

theorem liftingTheExponentPlaces_holds : LiftingTheExponentPlaces := by
  intro L _ _ l m c _ E₀ hμ w hw
  obtain ⟨hs, hc⟩ := hw
  refine ⟨hs, fun k hk hkm => ?_⟩
  exact PadicValuationBound.not_dvd l _ c m k (NormCongruentOne.dvd_norm_sub_one L l hμ w) hc hk hkm

end WeightedShifting

end
section
open NumberField MvPolynomial
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace GammaExistence
open IntegralResultantLift
theorem gamEx_of (hN : GenericElementStatements.GenericElementNonvanishing₃) (hS : GenericElementStatements.Str) : GamEx := by
  intro m A B' dL l _ cc hm1
  have hm : 0 < m := by omega
  obtain ⟨⟨Γ, d⟩, hd⟩ := IsLocalization.surj (TopVariableSubmonoid (dL := dL) hm) (Φu hm cc (GenericElementStatements.GenericElementTwists m A B') l)
  refine ⟨GammaExponentBound.TwistExponents m A B', Γ, GammaExponentBound.genericElement_spec_of_nz hN m A B' dL l cc hm Γ d hd, GammaExponentBound.ex_bd m A B', ?_⟩
  intro L _ _ E J S S' E₀ q n ℓ Q Y cv w ix hℓ hℓl hsp htw hwinj hw hcc hix hcv hS' hYw
  exact GenericElementProperty.isG hS cc hm Γ d hd L E J S S' E₀ q n ℓ Q Y cv w ix hℓ hℓl hsp htw hwinj hw hcc hix hcv hS'
end GammaExistence
end WeightedShifting
end
end
section
namespace WeightedShifting
theorem gamEx_of_nz (hN : GenericElementStatements.GenericElementNonvanishing₃) : GamEx := GammaExistence.gamEx_of hN GenericElementStructure.str
end WeightedShifting
end
