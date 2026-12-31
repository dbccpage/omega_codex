import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryCuspForms.Statements
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.AuxiliaryPrimeChoice
section

open ChangeOfWeight Filter NumberField CategoryTheory
open CharactersWithLocalConditions (Fld G Gal Qb)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace UnitTorsionStatements
section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {F : UnitaryHeckeFrame l E L q U} {Z : TwistedFamilyData F} [IsLocalRing (PS E 2)] {o : F.Lc.V → Bool}
abbrev ConePolynomialRing (F : UnitaryHeckeFrame l E L q U) : Type := ∀ n, MvPolynomial (IxU Rank.r) (TensorExtensionRing (OE E) (PS E 2) (F.𝒬₂.WeylInvariantLevelRing F.I n))
abbrev ModP (Φ : PowerSeriesCellFamily Z o) (j : ℕ) : Type := ((Φ.SiegelParabolicTower.cy IntegralDuality.InvariantDownwardFamily.all (bdP F.Gl.π)).cone Φ.θP).L U j
abbrev weightSpaceMap (Φ : PowerSeriesCellFamily Z o) : PS E 2 →+* ConePolynomialRing F := Φ.ρ₀.comp (Φ.𝒳t.al (IxU Rank.r))
def Gen (Φ : PowerSeriesCellFamily Z o) (𝒢 : PointGaloisData Z) : Set (ConePolynomialRing F) :=
  {y | y = weightSpaceMap Φ (MvPowerSeries.C F.ϖ)} ∪
  {y | ∃ x, ∃ w : ∀ n, F.𝒬₂.WeylInvariantLevelRing F.I n, (∀ n, InvariantRing.val _ _ (w n) = Z.ρ n (F.𝒬t.laurentToHecke F.I n (blockEsymmSub (firstBlock Rank.r) 𝒢.τ x))) ∧
    y = fun n => MvPolynomial.C (TensorExtensionRing.inl _ _ _ (w n))}
end
end UnitTorsionStatements
namespace UnitTorsionStatements
open T
def ConeLimitFiniteOverWeightSpace : Prop := ForallBoundedGaloisData fun l _ E L _ _ q U _ _ F Z 𝒢 => ∀ M s, (∀ o, o F.v₀ = true → IsSidonDirection (Z := Z) (o := o) M s) →
  ∀ o (Φ : PowerSeriesCellFamily Z o), Φ.Ok → ∀ j, IsFiniteUpToPower (weightSpaceMap Φ) l (ModP Φ j)
def IntegralPointOverWeightSpace : Prop := ForallBoundedGaloisData fun l _ E L _ _ q U _ _ F Z 𝒢 => ∀ M s, (∀ o, o F.v₀ = true → IsSidonDirection (Z := Z) (o := o) M s) →
  ∀ o (Φ : PowerSeriesCellFamily Z o), Φ.Ok → IsIntegralPoint₂ ((Φ.𝒳t.al (IxU Rank.r)).comp MvPowerSeries.C) Φ.pointOnThirdRing
def KillingUnitExists : Prop := ForallBoundedGaloisData fun l _ E L _ _ q U _ _ F Z 𝒢 => ∀ M s, (∀ o, o F.v₀ = true → IsSidonDirection (Z := Z) (o := o) M s) →
  ∀ o (Φ : PowerSeriesCellFamily Z o), Φ.Ok → ∀ j, ∃ (r k : ℕ) (f : ConePolynomialRing F) (g : Fin r → ConePolynomialRing F) (t : PS E 2), (∀ i, g i ∈ Gen Φ 𝒢) ∧
    Φ.pointOnThirdRing (Φ.𝒳t.al (IxU Rank.r) t) ≠ 0 ∧ (∀ x : ModP Φ j, f • x = 0) ∧
    ∀ i, ∃ y ∈ Ideal.span (Set.range g) ^ i, ∀ x : ModP Φ j, (f - weightSpaceMap Φ (MvPowerSeries.X 0 ^ k * t) - y) • x = 0
def GeneratorsSmallOnSupport : Prop := ForallBoundedGaloisData fun l _ E L _ _ q U _ _ F Z 𝒢 => ∀ M s, (∀ o, o F.v₀ = true → IsSidonDirection (Z := Z) (o := o) M s) →
  ∀ o (Φ : PowerSeriesCellFamily Z o), Φ.Ok → ∀ j, ∀ z' : ConePolynomialRing F →+* Ql l, (∀ b, z' (Φ.ρ₀ b) = Φ.pointOnThirdRing b) →
    (∀ b, (∀ x : ModP Φ j, b • x = 0) → z' b = 0) → ∀ y ∈ Gen Φ 𝒢, ‖z' y‖ < 1
def ConeLimitFiniteOfInputs : Prop := FinitenessAndCompactness → MonomialModuleCompactness → IwahoriLevelBounds → SiegelStratumInflation → ConeLimitFiniteOverWeightSpace
def KillingUnitOfInputs : Prop := AbstractClassicality → ConcreteClassicalityData → CentralElementsAction → UnitEx → PrincipalSplitPrimeExists → RayClassFieldExists → KillingUnitExists
def GeneratorsSmallOfInputs : Prop := IntPt → ResidualCentralCharacter → ResSep → CentralElementsAction → PrincipalSplitPrimeExists → RayClassFieldExists → GeneratorsSmallOnSupport
end UnitTorsionStatements
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField
open AdelicSymplecticBasics (Pl)
open CharactersWithLocalConditions (Fld)
open LocalLiftingRing (Cf OE)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace BoundaryPointStatements
def PrimeMemFrameIdeal : Prop := T.AllF fun l _ E L _ _ q U _ _ F Z => ((l : ℕ) : OE E) ∈ F.I
def PointFactorsThroughUltrafilter : Prop := T.ForallBoundedGaloisData fun l _ E L _ _ q U _ _ F Z 𝒢 =>
  ∀ b : ∀ n, MvPolynomial (IxG F.Lc.V Rank.r) (F.𝒬₂.WeylInvariantLevelRing F.I n), (∀ᶠ n in (U : Filter ℕ), b n = 0) → Z.ζ b = 0
def GenNz : Prop := T.ForallBoundedGaloisData fun l _ E L _ _ q U _ _ F Z 𝒢 => ∀ (bad : ℕ → Finset ℕ) (N : ℕ), ∃ (ℓ : ℕ → ℕ) (g : ∀ n, F.𝒬t.T F.I n),
  (∀ n, (ℓ n).Prime ∧ ℓ n ∉ bad n ∧ MiddleDegreeVanishing.SplitsCompletelyIn L (ℓ n) ∧ IsGenU F.𝒬t F.twistedPlaceIndex F.I n (ℓ n) (g n)) ∧
  Z.ζ (cR _ fun n => Z.ρW n ((Fintype.card (NormFunctor.WQ q (2 * Rank.r)) : F.𝒬t.WeylInvariantLevelRing F.I n) * F.𝒬t.tW F.I n (g n ^ N))) ≠ 0
theorem genVOf_of_primeMemFrameIdeal (hl : PrimeMemFrameIdeal) (hN : GenNz) : T.GenVOf := by
  intro hV Rk l _ E L _ _ q U _ _ F Z hF hZ hB 𝒢 h𝒢
  obtain ⟨S₀, hS₀, hSh⟩ := hF.lev.shp
  obtain ⟨N₁, N, hv⟩ := hV Rank.r (Fintype.card (AutomorphicRepresentationsGL.CP L)) q
  obtain ⟨bad, hbad⟩ := hv L l q 1 U F.Λ F.S S₀ F.Jt F.𝒬t F.twistedPlaceIndex (OE E) (OE E) _ _ F.I (fun _ => F.ϖ) Z.ct Z.Pkt F.Pt F.Gl.jU
    (by have := hF.two; omega) hF.unr hF.unitaryGlobal hS₀ hSh hF.conditionAtPlace (fun _ => Ideal.subset_span rfl) (hl l E L q U F Z hF hZ)
    rfl rfl rfl h𝒢.base.2.2.1 h𝒢.base.2.1
  obtain ⟨ℓ, g, hg, hz⟩ := hN l E L q U F Z hF hZ hB 𝒢 h𝒢 bad N
  exact ⟨_, (hbad ℓ g hg).2.1, (hbad ℓ g hg).2.2, hz⟩
end BoundaryPointStatements
namespace BoundaryPointStatements
def AnnAt {L : Fld} [NumberField L] [IsCMField L] (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (S : Finset (Pl L)) (D k : ℕ)
    (mm : Pl L → ℕ) (t : MvPolynomial (WeightedShifting.IxG m S) (OE E)) : Prop :=
  ∃ Ac : (WeightedShifting.hyperspecialAwayLevel l m S).Act (WeightedShifting.HeckeRingGLAwayS l m S), WeightedShifting.IsSphG l Ac ∧ ∀ s : Finset ℕ, s.Nonempty → (∀ j ∈ s, 0 < j ∧ j < m) → ∀ j ≤ D,
    t.map (WeightedShifting.integersInclusion E) ∈ Module.annihilator (WeightedShifting.HeckeRingGLAwayS l m S) (WeightedShifting.HeckeCohomologyGL l Ac (WeightedShifting.cong m S mm ⊓ AutomorphicCohomology.standardParabolic L m s) k j)
section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ} (F : UnitaryHeckeFrame l E L q U)
abbrev dB : ℕ := Fintype.card (AutomorphicRepresentationsGL.CP L) * Rank.r ^ 2 - 1
def IsIndexCompatible (e : ∀ n, WeightedShifting.IxG Rank.r (F.PlacesWithAuxiliary n) → F.𝒬₂.I n) : Prop := ∀ n x, F.ix₂ n (e n x) = (x.1.1, x.2.1.val, x.2.2)
def DeepAnn (t : ∀ n, MvPolynomial (WeightedShifting.IxG Rank.r (F.PlacesWithAuxiliary n)) (OE E)) : Prop := ∀ (k₀ : ℕ) (mm₀ : Pl L → ℕ), ∀ᶠ n in (U : Filter ℕ),
  ∃ k ≥ k₀, ∃ mm : Pl L → ℕ, (∀ w ∈ F.S, mm₀ w ≤ mm w) ∧ (∀ i, 1 ≤ mm (F.Λ₂.w n i)) ∧ AnnAt l E Rank.r (F.PlacesWithAuxiliary n) (dB (L := L)) k mm (t n)
def cB (N : ℕ) (e : ∀ n, WeightedShifting.IxG Rank.r (F.PlacesWithAuxiliary n) → F.𝒬₂.I n) (t : ∀ n, MvPolynomial (WeightedShifting.IxG Rank.r (F.PlacesWithAuxiliary n)) (OE E)) (n : ℕ) :
    F.𝒬₂.WeylInvariantLevelRing F.I n :=
  (Fintype.card (NormFunctor.WQ (q + q) Rank.r) : F.𝒬₂.WeylInvariantLevelRing F.I n) * F.𝒬₂.tW F.I n (MvPolynomial.eval₂
    (MvPolynomial.C.comp ((Ideal.Quotient.mk _).comp (algebraMap (OE E) (OE E)))) (fun x => MvPolynomial.X (e n x)) (t n)) ^ N
end
def BdKill : Prop := T.ForallBoundedGaloisData fun l _ E L _ _ q U _ _ F Z 𝒢 => ∃ (N : ℕ) (e : ∀ n, WeightedShifting.IxG Rank.r (F.PlacesWithAuxiliary n) → F.𝒬₂.I n), IsIndexCompatible F e ∧
  ∀ t, DeepAnn F t → ∀ j, KillsAllFiniteCohomology Z.Pk₂.𝒟 F.PG (bdG L Rank.r) IntegralDuality.InvariantDownwardFamily.emp j (cB F N e t)
def BdPt : Prop := T.ForallBoundedGaloisData fun l _ E L _ _ q U _ _ F Z 𝒢 => ∀ (N : ℕ) (e : ∀ n, WeightedShifting.IxG Rank.r (F.PlacesWithAuxiliary n) → F.𝒬₂.I n), IsIndexCompatible F e →
  ∃ t, DeepAnn F t ∧ Z.ζ (cR _ (cB F N e t)) ≠ 0
theorem bdZ_of (hK : T.BdAnn → BdKill) (hP : WeightedShifting.ProperFaceAnnihilatorPoints → T.IntPt → T.FinitenessAndCompactness → T.MonomialModuleCompactness → T.MonomialModuleProperties → BdPt) : T.BdZOf := by
  intro hA hH hI hF hM hMA Rk l _ E L _ _ q U _ _ F Z hFo hZ hB 𝒢 h𝒢
  obtain ⟨N, e, he, hk⟩ := hK hA l E L q U F Z hFo hZ hB 𝒢 h𝒢
  obtain ⟨t, ht, hz⟩ := hP hH hI hF hM hMA l E L q U F Z hFo hZ hB 𝒢 h𝒢 N e he
  exact ⟨_, hz, hk t ht⟩
end BoundaryPointStatements
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField
open CharactersWithLocalConditions (Fld)
open LocalLiftingRing (Cf OE)
open IwahoriModel (Rank)

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace CentralScalarLimit
def MonoEx : Prop := T.AllF fun l _ E L _ _ q U _ _ F Z => ∃ M₀, IsMono Z.𝔟 PowerSeries.constantCoeff Set.univ M₀
section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  [IsDiscreteValuationRing (OE E)] {F : UnitaryHeckeFrame l E L q U} {Z : TwistedFamilyData F}
theorem zeta_eq_zero_of_eventually_eq_zero (hZ : Z.Ok) (hL : T.TwLaw) (hM : ∃ M₀, IsMono Z.𝔟 PowerSeries.constantCoeff Set.univ M₀)
    (b : ∀ n, MvPolynomial (IxG F.Lc.V Rank.r) (F.𝒬₂.WeylInvariantLevelRing F.I n)) (hb : ∀ᶠ n in (U : Filter ℕ), b n = 0) : Z.ζ b = 0 := by
  by_contra hne
  obtain ⟨M₀, hM₀⟩ := hM
  obtain ⟨j, hj⟩ := hZ.occ M₀ hM₀
  refine hj fun x => ⟨b, fun h => hne (RingHom.mem_ker.1 h), ?_⟩
  exact (hL _ U).2.2.2.1 _ j b (fun i => hb.mono fun n hn y => by rw [hn, zero_smul]) x
end
theorem pointFactorsThroughUltrafilter_of (hL : T.TwLaw) (hM : MonoEx) : BoundaryPointStatements.PointFactorsThroughUltrafilter := by
  intro Rk l _ E L _ _ q U _ _ F Z hF hZ hB 𝒢 h𝒢 b hb
  exact zeta_eq_zero_of_eventually_eq_zero hZ hL (hM l E L q U F Z hF hZ) b hb
def ZetaLim : Prop := T.ForallBoundedGaloisData fun l _ E L _ _ q U _ _ F Z 𝒢 => ∀ (a : ℕ → ℕ) (u : AutomorphyLiftingStatement.Ql l),
  (∀ K : ℕ, ∀ᶠ n in (U : Filter ℕ), ‖((a n : ℕ) : AutomorphyLiftingStatement.Ql l) - u‖ ≤ ‖(l : AutomorphyLiftingStatement.Ql l)‖ ^ K) →
  Z.ζ (fun n => ((a n : ℕ) : MvPolynomial (IxG F.Lc.V Rank.r) (F.𝒬₂.WeylInvariantLevelRing F.I n))) = u
section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  [IsDiscreteValuationRing (OE E)] {F : UnitaryHeckeFrame l E L q U} {Z : TwistedFamilyData F}
theorem zetaLim_of (hZ : Z.Ok) (hU : ∀ b : ∀ n, MvPolynomial (IxG F.Lc.V Rank.r) (F.𝒬₂.WeylInvariantLevelRing F.I n),
    (∀ᶠ n in (U : Filter ℕ), b n = 0) → Z.ζ b = 0) (a : ℕ → ℕ) (u : AutomorphyLiftingStatement.Ql l)
    (ha : ∀ K : ℕ, ∀ᶠ n in (U : Filter ℕ), ‖((a n : ℕ) : AutomorphyLiftingStatement.Ql l) - u‖ ≤ ‖(l : AutomorphyLiftingStatement.Ql l)‖ ^ K) :
    Z.ζ (fun n => ((a n : ℕ) : MvPolynomial (IxG F.Lc.V Rank.r) (F.𝒬₂.WeylInvariantLevelRing F.I n))) = u := by
  have hl1 : ‖(l : AutomorphyLiftingStatement.Ql l)‖ < 1 := by
    have : (l : AutomorphyLiftingStatement.Ql l) = algebraMap ℚ_[l] (AutomorphyLiftingStatement.Ql l) (l : ℚ_[l]) := (map_natCast _ _).symm
    rw [this]
    exact (PadicAlgCl.norm_extends l _).trans_lt Padic.norm_p_lt_one
  have hnat : ∀ m : ℕ, ‖(m : AutomorphyLiftingStatement.Ql l)‖ ≤ 1 := fun m => AutomorphyLiftingStatement.mem_padicClosureIntegers_iff_norm_le_one₂.1 (natCast_mem (AutomorphyLiftingStatement.Ol l).toSubring m)
  have hv1 : ∀ b, ‖Z.ζ b‖ ≤ 1 := fun b => AutomorphyLiftingStatement.mem_padicClosureIntegers_iff_norm_le_one₂.1 (Subring.mem_inf.1 (hZ.val b)).2
  have key : ∀ K : ℕ, ‖Z.ζ (fun n => ((a n : ℕ) : MvPolynomial (IxG F.Lc.V Rank.r) (F.𝒬₂.WeylInvariantLevelRing F.I n))) - u‖ ≤
      3 * ‖(l : AutomorphyLiftingStatement.Ql l)‖ ^ K := by
    intro K
    obtain ⟨v, hv⟩ : ∃ v : ℕ, ∀ᶠ n in (U : Filter ℕ), a n % l ^ K = v := by
      by_contra h
      simp only [not_exists] at h
      have h' : ∀ᶠ n in (U : Filter ℕ), ∀ v ∈ Finset.range (l ^ K), a n % l ^ K ≠ v :=
        (Filter.eventually_all_finset _).2 fun v _ => Ultrafilter.eventually_not.2 (h v)
      obtain ⟨n, hn⟩ := h'.exists
      exact hn _ (Finset.mem_range.2 (Nat.mod_lt _ (pow_pos (Fact.out : l.Prime).pos K))) rfl
    have hz := hU
      ((fun n => ((a n : ℕ) : MvPolynomial (IxG F.Lc.V Rank.r) (F.𝒬₂.WeylInvariantLevelRing F.I n))) -
        (l : ∀ n, MvPolynomial (IxG F.Lc.V Rank.r) (F.𝒬₂.WeylInvariantLevelRing F.I n)) ^ K *
          (fun n => ((a n / l ^ K : ℕ) : MvPolynomial (IxG F.Lc.V Rank.r) (F.𝒬₂.WeylInvariantLevelRing F.I n))) -
        (v : ∀ n, MvPolynomial (IxG F.Lc.V Rank.r) (F.𝒬₂.WeylInvariantLevelRing F.I n))) (hv.mono fun n hn => by
          simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, Pi.natCast_apply]
          rw [← hn, sub_sub, sub_eq_zero, ← Nat.cast_pow, ← Nat.cast_mul, ← Nat.cast_add, Nat.div_add_mod])
    rw [map_sub, map_sub, map_mul, map_pow, map_natCast, map_natCast, sub_eq_zero, sub_eq_iff_eq_add] at hz
    obtain ⟨n, hn1, hn2⟩ := (hv.and (ha K)).exists
    have e0 := congrArg (fun x : ℕ => (x : AutomorphyLiftingStatement.Ql l)) (Nat.div_add_mod (a n) (l ^ K))
    push_cast at e0
    rw [hn1] at e0
    have e2 : Z.ζ (fun n => ((a n : ℕ) : MvPolynomial (IxG F.Lc.V Rank.r) (F.𝒬₂.WeylInvariantLevelRing F.I n))) - u =
        (l : AutomorphyLiftingStatement.Ql l) ^ K * Z.ζ (fun n => ((a n / l ^ K : ℕ) : MvPolynomial (IxG F.Lc.V Rank.r) (F.𝒬₂.WeylInvariantLevelRing F.I n))) +
          (((a n : ℕ) : AutomorphyLiftingStatement.Ql l) - u) - (l : AutomorphyLiftingStatement.Ql l) ^ K * ((a n / l ^ K : ℕ) : AutomorphyLiftingStatement.Ql l) := by
      rw [hz]; linear_combination e0
    rw [e2]
    have b1 : ‖(l : AutomorphyLiftingStatement.Ql l) ^ K * Z.ζ (fun n => ((a n / l ^ K : ℕ) : MvPolynomial (IxG F.Lc.V Rank.r) (F.𝒬₂.WeylInvariantLevelRing F.I n)))‖ ≤
        ‖(l : AutomorphyLiftingStatement.Ql l)‖ ^ K := by
      rw [norm_mul, norm_pow]; exact mul_le_of_le_one_right (by positivity) (hv1 _)
    have b3 : ‖(l : AutomorphyLiftingStatement.Ql l) ^ K * ((a n / l ^ K : ℕ) : AutomorphyLiftingStatement.Ql l)‖ ≤ ‖(l : AutomorphyLiftingStatement.Ql l)‖ ^ K := by
      rw [norm_mul, norm_pow]; exact mul_le_of_le_one_right (by positivity) (hnat _)
    have H : ∀ x y z : AutomorphyLiftingStatement.Ql l, ‖x + y - z‖ ≤ ‖x‖ + ‖y‖ + ‖z‖ := fun x y z =>
      by linarith [norm_sub_le (x + y) z, norm_add_le x y]
    exact (H _ _ _).trans (by linarith [b1, b3, hn2])
  by_contra hne
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (div_pos (norm_pos_iff.2 (sub_ne_zero.2 hne)) three_pos) hl1
  have := key K
  linarith [mul_lt_mul_of_pos_left hK (three_pos : (0 : ℝ) < 3), mul_div_cancel₀ ‖Z.ζ (fun n => ((a n : ℕ) : MvPolynomial (IxG F.Lc.V Rank.r) (F.𝒬₂.WeylInvariantLevelRing F.I n))) - u‖ (three_ne_zero : (3 : ℝ) ≠ 0)]
end
theorem zetaLim (hU : BoundaryPointStatements.PointFactorsThroughUltrafilter) : ZetaLim := by
  intro Rk l _ E L _ _ q U _ _ F Z hF hZ hB 𝒢 h𝒢 a u ha
  exact zetaLim_of hZ (hU l E L q U F Z hF hZ hB 𝒢 h𝒢) a u ha
end CentralScalarLimit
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
namespace UnitTorsionStatements
open T
def RealUnitCentralScalar : Prop := ForallBoundedGaloisData fun l _ E L _ _ q U _ _ F Z 𝒢 => ∀ o (Φ : PowerSeriesCellFamily Z o), Φ.Ok →
  ∃ (γ : ArithmeticGroupCohomology.GLq L Rank.r) (c : ∀ n, TensorExtensionRing (OE E) (PS E 2) (F.𝒬₂.WeylInvariantLevelRing F.I n)) (ζ : (OE E)ˣ) (z : ∀ v : F.Lc.dbl.V, (F.Lc.dbl.K v)ˣ)
    (u : F.Lc.dbl.Emb → (OE E)ˣ) (r : ℕ) (g : Fin r → ConePolynomialRing F), (∀ i, g i ∈ Gen Φ 𝒢) ∧ weightSpaceMap Φ (MvPowerSeries.C F.ϖ) ∈ Set.range g ∧
    CentralAdjointLimitData l (GLLines L Rank.r) Φ.𝒳₂ F.PG (fun _ => γ) c ∧ ScLim U (fun _ => F.PG.ι γ) z ∧
    (∀ e, algebraMap (OE E) E (u e) = F.Lc.dbl.τ e (z (F.Lc.dbl.pl e) : F.Lc.dbl.K (F.Lc.dbl.pl e))) ∧
    (∀ e, u (e, true) = (u (e, false))⁻¹) ∧ (∀ k > 0, (∏ e ∈ Finset.univ.filter (F.Lc.pl · = F.v₀), u (e, false)) ^ k ≠ 1) ∧
    ∀ i, ∃ y ∈ Ideal.span (Set.range g) ^ i, ∀ᶠ n in (U : Filter ℕ),
      (MvPolynomial.C (c n) : MvPolynomial (IxU Rank.r) _) - weightSpaceMap Φ (MvPowerSeries.C (ζ : OE E)) n - y n = 0
def RealUnitCentralScalarOfInputs : Prop := CentralElementsAction → UnitEx → RealUnitCentralScalar
def KillingUnitOfCentralScalar : Prop := AbstractClassicality → ConcreteClassicalityData → SiegelStratumInflation → TowerBaseRingChange → TwLaw → PtsId → RealUnitCentralScalar → KillingUnitExists
end UnitTorsionStatements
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
namespace BlockScalarStatements
open T UnitTorsionStatements
def fac {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [Algebra ℤ_[l] O] (Ψ : Polynomial ℤ_[l]) (ζ : O) (κ : PowerSeries O) :
    PowerSeries O :=
  ((Ψ.map (algebraMap ℤ_[l] (PowerSeries O))).scaleRoots κ).eval (PowerSeries.C ζ)
def InterpolatedFactorNonvanishing : Prop := ∀ (p : ℕ) [Fact p.Prime] (O E : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field E]
  [Algebra O E] [Algebra ℚ_[p] E] [Algebra ℤ_[p] O] (ϖ : O), CoefficientRingConditions p O E ϖ → ∀ (Ψ : Polynomial ℤ_[p]) (ζ x z : Oˣ)
  (κ : PowerSeries O), Ψ.Monic → (∀ n : ℕ, 0 < n → z ^ n ≠ 1) → InterpolatesPowers p κ (x : O) (z : O) → fac Ψ (ζ : O) κ ≠ 0
def PointNonzeroOnConstants : Prop := ForallBoundedGaloisData fun l _ E L _ _ q U _ _ F Z 𝒢 => ∀ o (Φ : PowerSeriesCellFamily Z o), Φ.Ok → ∀ t : PowerSeries (OE E),
  PowerSeries.constantCoeff t ≠ 0 → Φ.pointOnThirdRing (Φ.𝒳t.al (IxU Rank.r) (Φ.f t)) ≠ 0
def BlockScalarFormula : Prop := AbstractClassicality → ConcreteClassicalityData → SiegelStratumInflation → TowerBaseRingChange → TwLaw → PtsId → RealUnitCentralScalar →
  ForallBoundedGaloisData fun l _ E L _ _ q U _ _ F Z 𝒢 => ∀ M s, (∀ o, o F.v₀ = true → IsSidonDirection (Z := Z) (o := o) M s) →
  ∀ o (Φ : PowerSeriesCellFamily Z o), Φ.Ok → ∀ j, ∃ (r r' e k : ℕ) (g : Fin r → ConePolynomialRing F) (b : ConePolynomialRing F) (Ψ : Polynomial ℤ_[l]) (ζ : (OE E)ˣ)
    (ε : Fin r' → (F.Lc.Emb → ℤ) → PowerSeries (OE E)) (x : Fin r' → (F.Lc.Emb → ℤ) → (OE E)ˣ) (z : Fin r' → (OE E)ˣ),
    (∀ i, g i ∈ Gen Φ 𝒢) ∧ Ψ.Monic ∧ (∀ i, ∀ n : ℕ, 0 < n → z i ^ n ≠ 1) ∧
    (∀ i c, InterpolatesPowers l (ε i c) (x i c : OE E) (z i : OE E)) ∧ (∀ w : ModP Φ j, b ^ e • w = 0) ∧
    ∀ i, ∃ y ∈ Ideal.span (Set.range g) ^ i, ∀ w : ModP Φ j,
      (b - weightSpaceMap Φ (Φ.f (PowerSeries.C F.ϖ * ∏ a, ∏ c ∈ weightBox F.Lc.Emb k, fac Ψ (ζ : OE E) (ε a c))) - y) • w = 0
end BlockScalarStatements
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField IsLocalRing
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace InteriorCohomologyKernel
section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {F : UnitaryHeckeFrame l E L q U} {Z : TwistedFamilyData F} [IsLocalRing (PS E 2)] {o : F.Lc.V → Bool}
def muK (Z : TwistedFamilyData F) (o : F.Lc.V → Bool) (k : ℕ) : F.Lc.Emb → Fin (2 * Rank.r) → ℤ :=
  fun e i => wtU F.Lc.pl o Z.β Rank.r e i + l ^ k * wtU F.Lc.pl o Z.η 0 e i
def sK (E : Cf l) (k : ℕ) : PS E 2 := MvPowerSeries.X 0 - (l : PS E 2) ^ k
def IsClassicalModuleAt (Φ : PowerSeriesCellFamily Z o) (k : ℕ) (y : F.UnitaryPolynomialRing →+* Ql l) : Prop := ∀ ιc : E →+* ℂ, ∃ (d : ℕ)
    (W : F.Lc.G (2 * Rank.r) →* Matrix (Fin d) (Fin d) E) (W₀ : F.Pt.Δ →* Matrix (Fin d) (Fin d) (OE E)) (M' : ProfiniteCoefficientModule (PS E 2) F.Pt.Δ),
    IsAlgW ιc F.v₀ (muK Z o k) W ∧
    (∀ (δ : F.Pt.Δ) (a : F.Lc.V → Fin (2 * Rank.r) → ℤ), (∀ w, Antitone (a w)) → ∀ x ∈ F.Lc.SemilocalIwahoriSubgroup (2 * Rank.r), ∀ x' ∈ F.Lc.SemilocalIwahoriSubgroup (2 * Rank.r),
      (δ : F.Lc.G (2 * Rank.r)) = x * F.Lc.tor a * x' →
      W δ = (∏ e ∈ Finset.univ.filter (F.Lc.pl · = F.v₀), F.Lc.τ e (F.Lc.ϖ (F.Lc.pl e) : F.Lc.K (F.Lc.pl e)) ^ ∑ i, muK Z o k e i * a F.v₀ i) •
        (W₀ δ).map (algebraMap (OE E) E)) ∧
    (∀ δ : F.Pt.Δ, (∀ w ≠ F.v₀, (δ : F.Lc.G (2 * Rank.r)) w = 1) → M'.act δ = 1) ∧ IsTopologicallyNilpotentOn (maximalIdeal (PS E 2)) M' ∧
    (∀ i, ∃ j, ∀ δ : F.Pt.Δ, LocalDataAtPrime.Deep {w | w ≠ F.v₀} j (δ : F.Lc.G (2 * Rank.r)) → (δ : F.Lc.G (2 * Rank.r)) ∈ F.Lc.SemilocalIwahoriSubgroup (2 * Rank.r) →
      ∀ x, M'.act δ x - x ∈ M'.F i) ∧
    (∀ x : F.Lc.G (2 * Rank.r), (∀ i j, (x F.v₀).val i j ∈ F.Lc.Ov F.v₀ ∧ (x F.v₀)⁻¹.val i j ∈ F.Lc.Ov F.v₀) →
      ∀ a b, W x a b ∈ (algebraMap (OE E) E).range) ∧
    (∀ v : M'.X, sK E k • v = 0) ∧
    let V := tensorWithMatrixAction ((algebraMap (OE E) (PS E 2)).mapMatrix.toMonoidHom.comp W₀) M'
    IsFiniteUpToPower (Φ.𝒳t.al (IxU Rank.r)) l (((Φ.𝒳t.cy (Y := UnitaryLines L) F.Pt IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp V).cone Φ.θU).L U (AutomorphicCohomology.middleDegree L + 1)) ∧
    ¬ ZeroAt (RingHom.ker y) (LinearMap.range (((Φ.𝒳t.int F.Pt (bdU L) V).cone Φ.θU).lm U (AutomorphicCohomology.middleDegree L + 1)))
def Goal (𝒢 : PointGaloisData Z) (o : F.Lc.V → Bool) (k : ℕ) (y : F.UnitaryPolynomialRing →+* Ql l) : Prop :=
  let μ : F.Lc.Emb → Fin (2 * Rank.r) → ℤ := fun e i => wtU F.Lc.pl o Z.β Rank.r e i + l ^ k * wtU F.Lc.pl o Z.η 0 e i
  let u := normalisedUpEigenvalue F.v₀ (l ^ 𝒢.f) μ (F.yU y)
  ∃ (wt : (L →+* ℂ) → Fin (2 * Rank.r) → ℤ) (κ : Ql l) (a : ℕ → Ql l), κ ≠ 0 ∧ (∀ τ, Antitone (wt τ)) ∧
    (∀ δ i, htW 𝒢.ι wt 𝒢.j δ i = μ (𝒢.em δ) i + i.val) ∧
    ∑ e ∈ Finset.range (2 * Rank.r + 1), Polynomial.C (a e) * Polynomial.X ^ e =
      Polynomial.C κ * ∏ i : Fin (2 * Rank.r), (Polynomial.X - Polynomial.C (u (i.val + 1) / u i.val)) ∧
    CuspLim 𝒢.ι U F.PlacesWithAuxiliary (F.pv F.v₀) wt κ (F.yT y) a
end

section
def SpreadNz : Prop := T.SidonMultisetUnique → T.ForallBoundedGaloisData fun l _ E L _ _ q U _ _ F Z 𝒢 => ∀ o (Φ : PowerSeriesCellFamily Z o) M s, Φ.Ok → IsSidonDirection (Z := Z) (o := o) M s →
  ∃ N k₀ : ℕ, ∀ k ≥ k₀, ∀ y : F.UnitaryPolynomialRing →+* Ql l, IsIntegralPoint₂ ((Φ.𝒳t.al (IxU Rank.r)).comp MvPowerSeries.C) y →
    (∀ t, ‖y t - Φ.pointOnThirdRing t‖ ≤ ‖(l : Ql l)‖ ^ N) →
    let u := normalisedUpEigenvalue F.v₀ (l ^ 𝒢.f) (muK Z o k) (F.yU y)
    (∀ i ≤ 2 * Rank.r, u i ≠ 0) ∧ ∀ a b : Fin (2 * Rank.r), a ≠ b →
      u (a.val + 1) / u a.val ≠ ((l ^ 𝒢.f : ℕ) : Ql l) * (u (b.val + 1) / u b.val)
def Cls : Prop := T.TowerLongExactSequence → T.TwLaw → T.TwOf → T.Coef → T.ClS → T.MonomialModuleProperties → T.MonomialModuleCompactness → T.IntCl →
  T.ForallBoundedGaloisData fun l _ E L _ _ q U _ _ F Z 𝒢 => ∀ o (Φ : PowerSeriesCellFamily Z o) M s, Φ.Ok → IsSidonDirection (Z := Z) (o := o) M s →
  ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ y : F.UnitaryPolynomialRing →+* Ql l, IsIntegralPoint₂ ((Φ.𝒳t.al (IxU Rank.r)).comp MvPowerSeries.C) y →
    IsFiniteUpToPower (Φ.𝒳t.al (IxU Rank.r)) l (((Φ.𝒳t.cy (Y := UnitaryLines L) F.Pt IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp
      (filteredQuotientSMul Φ.Mt (MvPowerSeries.X 0 - (l : PS E 2) ^ k))).cone Φ.θU).L U (AutomorphicCohomology.middleDegree L + 1)) →
    ¬ ZeroAt (RingHom.ker y) (LinearMap.range (((Φ.𝒳t.int F.Pt (bdU L) (filteredQuotientSMul Φ.Mt (MvPowerSeries.X 0 - (l : PS E 2) ^ k))).cone Φ.θU).lm U
      (AutomorphicCohomology.middleDegree L + 1))) → IsClassicalModuleAt Φ k y
def Lev : Prop := SpreadNz → T.TwLaw → T.IntPt → T.ConeInt → T.OperatorQuotientFinite → T.KerLaw → T.IntAdj → T.IntSh → T.LevelIsInducedModule → T.UnitaryCohomologyVanishing → T.IwahoriHeckeIdentity →
  (∀ [Rank], T.IwahoriGaloisDeterminant) → T.SidonMultisetUnique →
  T.ForallBoundedGaloisData fun l _ E L _ _ q U _ _ F Z 𝒢 => ∀ o (Φ : PowerSeriesCellFamily Z o) M s, Φ.Ok → IsSidonDirection (Z := Z) (o := o) M s →
  ∃ N k₀ : ℕ, ∀ k ≥ k₀, ∀ y : F.UnitaryPolynomialRing →+* Ql l, IsIntegralPoint₂ ((Φ.𝒳t.al (IxU Rank.r)).comp MvPowerSeries.C) y →
    (∀ t, ‖y t - Φ.pointOnThirdRing t‖ ≤ ‖(l : Ql l)‖ ^ N) → IsClassicalModuleAt Φ k y → Goal 𝒢 o k y
end
end InteriorCohomologyKernel
end Classicality
end
end
section

open ChangeOfWeight Filter
open CharactersWithLocalConditions (Fld)
open LocalLiftingRing (Cf OE)
open IwahoriModel (Rank)

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace GenericElementNonvanishing₂
def GenNzA : Prop := T.ForallBoundedGaloisData fun l _ E L _ _ q U _ _ F Z 𝒢 => ∀ bad : ℕ → Finset ℕ, ∃ (ℓ : ℕ → ℕ) (g : ∀ n, F.𝒬t.T F.I n),
  (∀ n, (ℓ n).Prime ∧ ℓ n ∉ bad n ∧ MiddleDegreeVanishing.SplitsCompletelyIn L (ℓ n) ∧ IsGenU F.𝒬t F.twistedPlaceIndex F.I n (ℓ n) (g n)) ∧
  Z.ζ (cR _ fun n => Z.ρW n (F.𝒬t.tW F.I n (g n))) ≠ 0
theorem genNz (h : GenNzA) : BoundaryPointStatements.GenNz := by
  intro Rk l _ E L _ _ q U _ _ F Z hF hZ hB 𝒢 h𝒢 bad N
  obtain ⟨ℓ, g, hg, hz⟩ := h l E L q U F Z hF hZ hB 𝒢 h𝒢 bad
  refine ⟨ℓ, g, hg, ?_⟩
  have e : (cR _ fun n => Z.ρW n ((Fintype.card (NormFunctor.WQ q (2 * Rank.r)) : F.𝒬t.WeylInvariantLevelRing F.I n) * F.𝒬t.tW F.I n (g n ^ N))) =
      ((Fintype.card (NormFunctor.WQ q (2 * Rank.r)) : ℕ) : ∀ n, MvPolynomial (IxG F.Lc.V Rank.r) (F.𝒬₂.WeylInvariantLevelRing F.I n)) *
        (cR _ fun n => Z.ρW n (F.𝒬t.tW F.I n (g n))) ^ N := by
    funext n
    simp [cR, map_mul, map_pow, map_natCast]
  rw [e, map_mul, map_pow, map_natCast]
  exact mul_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (pow_ne_zero _ hz)
end GenericElementNonvanishing₂
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField
open AdelicSymplecticBasics (Pl)
open CharactersWithLocalConditions (Fld)
open LocalLiftingRing (Cf OE)
open IwahoriModel (Rank)
open UnitaryLift (cP)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace GenericElementValue
def GenVal : Prop := T.ForallBoundedGaloisData fun l _ E L _ _ q U _ _ F Z 𝒢 => ∀ bad : ℕ → Finset ℕ, ∃ ℓ : ℕ → ℕ,
  (∀ n, (ℓ n).Prime ∧ ℓ n ∉ bad n ∧ MiddleDegreeVanishing.SplitsCompletelyIn L (ℓ n) ∧ ∀ w : Pl L, ((ℓ n : ℕ) : 𝓞 L) ∈ w.asIdeal → w ∈ 𝒢.W n) ∧
  ∀ g : ∀ n, F.𝒬t.T F.I n, (∀ n, IsGenU F.𝒬t F.twistedPlaceIndex F.I n (ℓ n) (g n)) → Z.ζ (cR _ fun n => Z.ρW n (F.𝒬t.tW F.I n (g n))) ≠ 0
section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
def tV (F : UnitaryHeckeFrame l E L q U) (n : ℕ) (w : Pl L) (k : ℕ) : F.𝒬t.T F.I n :=
  if k = 0 then 1 else if h : ∃ i, F.twistedPlaceIndex n i = (w, k) then MvPolynomial.X h.choose else 0
theorem genEx [IsDiscreteValuationRing (OE E)] {F : UnitaryHeckeFrame l E L q U} {Z : TwistedFamilyData F} (𝒢 : PointGaloisData Z) (hF : F.Ok) (n ℓ : ℕ)
    (hW : ∀ w : Pl L, ((ℓ : ℕ) : 𝓞 L) ∈ w.asIdeal → w ∈ 𝒢.W n) :
    IsGenU F.𝒬t F.twistedPlaceIndex F.I n ℓ (∏ᶠ w ∈ {w : Pl L | ((ℓ : ℕ) : 𝓞 L) ∈ w.asIdeal}, WeightedShifting.heckeResultantGenericElement (2 * Rank.r) ℓ (tV F n w)) := by
  refine ⟨tV F n, rfl, fun w hw => ⟨by simp [tV], fun k hk1 hk2 => ?_⟩⟩
  obtain ⟨h1, h2, -⟩ : w ∉ F.PlacesWithAuxiliary n ∧ cP w ≠ w ∧ _ := hW w hw
  have hS : w ∉ F.S ∧ ∀ a, w ≠ F.Λ.w n a ∧ w ≠ cP (F.Λ.w n a) := by
    refine ⟨fun h => h1 (Finset.mem_union_left _ (Finset.mem_union_left _ h)), fun a => ⟨fun h => h1 ?_, fun h => h1 ?_⟩⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨a, Finset.mem_univ _, h.symm⟩))
    · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨a, Finset.mem_univ _, h.symm⟩)
  have h : ∃ i, F.twistedPlaceIndex n i = (w, k) := hF.existsIndex n w k hS.1 h2 hS.2 hk2
  refine ⟨h.choose, h.choose_spec, ?_⟩
  simp only [tV, if_neg (show k ≠ 0 by omega), dif_pos h]
end
theorem genNzA (hV : GenVal) : GenericElementNonvanishing₂.GenNzA := by
  intro Rk l _ E L _ _ q U _ _ F Z hF hZ hB 𝒢 h𝒢 bad
  obtain ⟨ℓ, hℓ, hv⟩ := hV l E L q U F Z hF hZ hB 𝒢 h𝒢 bad
  have hg := fun n => genEx 𝒢 hF n (ℓ n) (hℓ n).2.2.2
  exact ⟨ℓ, _, fun n => ⟨(hℓ n).1, (hℓ n).2.1, (hℓ n).2.2.1, hg n⟩, hv _ hg⟩
end GenericElementValue
end Classicality
end
end
