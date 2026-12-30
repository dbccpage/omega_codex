import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.PrimeTrichotomy
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Gln.Functoriality.SmallRank.Assembly.VanishingBelowMiddleDegree.TrivialCharacter
import Gln.Reciprocity.RegularWeight.Algebra.CompleteLocalRings.DepthAssociatedPrimes
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.AutomorphicDatumExistence
import Gln.Reciprocity.RegularWeight.Statements.ChangeOfWeight.FrobeniusDensity
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PatchingBase.LocalData
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PatchingBase.CoefficientRing
import Gln.Reciprocity.RegularWeight.RepresentationTheory.Weights.KroneckerProducts
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PatchingBase.GeneralisedInverse
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.FramedDeformations.TangentSpaces
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.FullComponents
import Gln.Reciprocity.RegularWeight.NumberFields.CMFields.SplitPlaces
section

open scoped NumberField Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField

noncomputable section
namespace NearbyCycles
namespace FrobeniusDecompositionSplit

theorem isFrob_mul_inertia {P : Ideal Zb} {φ i : G} (hφ : IsFrob ⊥ P φ) (hi : i ∈ Ine P) : IsFrob ⊥ P (φ * i) := by
  refine ⟨Gal_bot _, fun x => ?_⟩
  have h1 := hφ.2 (i • x)
  have h2 : (i • x) ^ Nat.card (𝓞 (⊥ : Fld) ⧸ P.under (𝓞 (⊥ : Fld))) -
      x ^ Nat.card (𝓞 (⊥ : Fld) ⧸ P.under (𝓞 (⊥ : Fld))) ∈ P := by
    obtain ⟨c, hc⟩ := sub_dvd_pow_sub_pow (i • x) x (Nat.card (𝓞 (⊥ : Fld) ⧸ P.under (𝓞 (⊥ : Fld))))
    rw [hc]; exact P.mul_mem_right c ((mem_Ine).1 hi x)
  have e : (φ * i) • x - x ^ Nat.card (𝓞 (⊥ : Fld) ⧸ P.under (𝓞 (⊥ : Fld))) =
      (φ • (i • x) - (i • x) ^ Nat.card (𝓞 (⊥ : Fld) ⧸ P.under (𝓞 (⊥ : Fld)))) +
      ((i • x) ^ Nat.card (𝓞 (⊥ : Fld) ⧸ P.under (𝓞 (⊥ : Fld))) -
        x ^ Nat.card (𝓞 (⊥ : Fld) ⧸ P.under (𝓞 (⊥ : Fld)))) := by
    rw [mul_smul]; ring
  rw [e]; exact P.add_mem h1 h2

theorem inertia_le_of_frobenius_inv_mem_coset {N : Fld} (hn : IsGaloisOverRat₂ N) {g₀ : G} {P : Ideal Zb} (hP : P.IsMaximal)
    (hF : ∀ φ, IsFrob ⊥ P φ → ∃ h ∈ Gal N, φ⁻¹ = g₀ * h) : Ine P ≤ Gal N := by
  intro i hi
  have := nf ⊥
  obtain ⟨φ, hφ⟩ := exists_frob ⊥ P
  obtain ⟨h, hh, e⟩ := hF φ hφ
  obtain ⟨h', hh', e'⟩ := hF _ (isFrob_mul_inertia hφ hi)
  rw [mul_inv_rev, e] at e'
  have ei : i⁻¹ = g₀ * (h' * h⁻¹) * g₀⁻¹ := by
    calc i⁻¹ = i⁻¹ * (g₀ * h) * (g₀ * h)⁻¹ := by group
      _ = g₀ * h' * (g₀ * h)⁻¹ := by rw [e']
      _ = _ := by group
  have hm := hn g₀ _ (mul_mem hh' (inv_mem hh))
  rw [← ei] at hm
  simpa using inv_mem hm

theorem dec_le_of {N F : Fld} [FiniteDimensional ℚ N] (hn : IsGaloisOverRat₂ N) (hFN : F ≤ N) {g₀ : G}
    (hg : ∀ σ : G, σ * g₀ * σ⁻¹ ∈ Gal F) {ℓ : ℕ} (hℓ : ℓ.Prime) {P : Ideal Zb} (hP : P.IsMaximal)
    (hℓP : (ℓ : Zb) ∈ P) (hF : ∀ φ, IsFrob ⊥ P φ → ∃ h ∈ Gal N, φ⁻¹ = g₀ * h) (P' : Ideal Zb)
    (hP' : P'.IsMaximal) (hℓP' : (ℓ : Zb) ∈ P') : Dec P' ≤ Gal F := by
  have hNF : Gal N ≤ Gal F := Gal_anti hFN
  have hI := inertia_le_of_frobenius_inv_mem_coset hn hP hF
  have core : ∀ x ∈ Dec P, ∀ σ : G, σ * x * σ⁻¹ ∈ Gal F := by
    intro x hx σ
    have := nf ⊥
    obtain ⟨φ, hφ⟩ := exists_frob ⊥ P
    obtain ⟨j, i, hi, n, hnN, rfl⟩ := CharactersWithLocalConditions.cyc N bot_le hφ (Gal_bot x) hx
    obtain ⟨h, hh, e⟩ := hF φ hφ
    have hφF : σ * φ * σ⁻¹ ∈ Gal F := by
      have e2 : φ = h⁻¹ * g₀⁻¹ := by rw [← inv_inv φ, e, mul_inv_rev]
      have e3 : σ * φ * σ⁻¹ = (σ * h * σ⁻¹)⁻¹ * (σ * g₀ * σ⁻¹)⁻¹ := by rw [e2]; group
      rw [e3]; exact mul_mem (inv_mem (hNF (hn σ h hh))) (inv_mem (hg σ))
    have e4 : σ * (φ ^ j * i * n) * σ⁻¹ = (σ * φ * σ⁻¹) ^ j * (σ * i * σ⁻¹) * (σ * n * σ⁻¹) := by
      rw [conj_pow]; group
    rw [e4]; exact mul_mem (mul_mem (pow_mem hφF j) (hNF (hn σ i (hI hi.1)))) (hNF (hn σ n hnN))
  intro y hy
  obtain ⟨τ, rfl⟩ := same_bot hℓ hP hP' hℓP hℓP'
  have hc := core _ (mem_Dec_smul.1 hy) τ
  have e5 : τ * (τ⁻¹ * y * τ) * τ⁻¹ = y := by group
  rwa [e5] at hc

theorem split_dec {L K0 N : Fld} [NumberField L] [IsCMField L] [FiniteDimensional ℚ N] (hn : IsGaloisOverRat₂ N) (hLN : L ≤ N)
    (hKN : K0 ≤ N) {g₀ : G} (hg : ∀ σ : G, σ * g₀ * σ⁻¹ ∈ Gal L ⊓ Gal K0) {ℓ : ℕ} (hℓ : ℓ.Prime) {P : Ideal Zb}
    (hP : P.IsMaximal) (hℓP : (ℓ : Zb) ∈ P) (hF : ∀ φ, IsFrob ⊥ P φ → ∃ h ∈ Gal N, φ⁻¹ = g₀ * h) :
    MiddleDegreeVanishing.SplitsCompletelyIn L ℓ ∧ ∀ P' : Ideal Zb, P'.IsMaximal → (ℓ : Zb) ∈ P' → Dec P' ≤ Gal K0 :=
  ⟨MiddleDegreeVanishing.PlacesUpToConjugation.splitC hℓ fun P' hP' h' => dec_le_of hn hLN (fun σ => (hg σ).1) hℓ hP hℓP hF P' hP' h',
    fun P' hP' h' => dec_le_of hn hKN (fun σ => (hg σ).2) hℓ hP hℓP hF P' hP' h'⟩

end FrobeniusDecompositionSplit
end NearbyCycles
end
end
section

open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅)
open IwahoriModel (Rank)
open ReciprocityAssembly.A (hyperspecialSubgroup hyperspecialAtResidueCharLevel)
open FramedDeformation (TaylorWilesPrimes GlobalLiftingData OPt BlockMatrix₃)
open FramedDeformation.GlobalPatchedRing (PatchedRingCoordinates Raw IsUltrafilterLimit IsSequenceInSubgroup)
open ChangeOfWeight.PatchingLocalRings

set_option linter.unusedVariables false
noncomputable section
namespace ChangeOfWeight
namespace PatchingBaseLevels
structure BLev [Rank] {l : ℕ} [Fact l.Prime] (E : Cf l) (L : Fld) [NumberField L] [IsCMField L] (q : ℕ)
    (J : LvJ L Rank.r) (S : Finset (AdelicSymplecticBasics.Pl L)) : Type 2 where
  U : Ultrafilter ℕ
  Λ : AuxiliaryLocalData L l q U
  𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)
  𝒬b : GlobalLevelData Λ Rank.r (GLa L Rank.r)
  ix : ∀ n, 𝒬.I n → AdelicSymplecticBasics.Pl L × ℕ × Bool
  ixb : ∀ n, 𝒬b.I n → AdelicSymplecticBasics.Pl L × ℕ × Bool
  ιb : ∀ n, 𝒬.I n → 𝒬b.I n
  Y : ∀ n, TaylorWilesLevelData E L Rank.r q n (GLa L Rank.r) (levelAwayFromPrime l J) (sphericalHeckeMultiset Rank.r S)
  ιx : ∀ n, (Y n).I → 𝒬b.I n
  cP : ℕ
  L₁ : Fld
structure LocalBaseFunctorData [Rank] {l : ℕ} [Fact l.Prime] (E : Cf l) (L : Fld) [NumberField L] [IsCMField L] (q : ℕ)
    (J : LvJ L Rank.r) (S : Finset (AdelicSymplecticBasics.Pl L)) (r : ℕ) : Type 2 extends BLev E L q J S where
  kA : PowerSeriesCompleteLocal E (q + r + 1)
  kS : PowerSeriesCompleteLocal E q
  O' : Subring E
  lO : IsLocalRing O'
  aO : Algebra O' (PS E (q + r + 1))
  LM : LocalBaseOfSize O'
  s : ℕ
  ϖ' : O'
  hL : LocalHypotheses₂ (LM.B Rank.r) s ϖ'
  eb : LM.Emb ≃ (L →+* Ql l)
  sc : OE E
  sA : kS.A.R →ₐ[OE E] kA.A.R
  𝔇 : PatchedFunctor kA.A.R (LM.B Rank.r).IwahoriTorusMonoid (LM.B Rank.r).IwahoriDoubleCoset₃ U
  W : @ConcretePatchedFunctor _ l _ E L _ _ q U Λ 𝒬 (iwahoriLevelAbove l J) (q + r + 1) kA.lr O' (LM.B Rank.r) 𝔇
structure BaseGaloisData [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {q : ℕ} (D : GlobalLiftingData l E Rank.r) (Q : ℕ → TaylorWilesPrimes q) (U : Ultrafilter ℕ)
    (kS : PowerSeriesCompleteLocal E q) (Λp : CompleteNoetherianLocalAlgebra E) : Type 2 where
  Rw : Raw D U (fun _ : Fin 1 => 1) Q
  sZ : kS.A.R →ₐ[OE E] Rw.pat.R.R
  xΛ : Rw.pat.R.R →ₐ[OE E] Λp.R
  fΛ : Finite Λp.R
  G₀ : ℕ
  fr : ℕ
  ξs : OPt Rw.pat.R
  ξR : OPt Rw.pat.R
  aG : (ℕ → G) → OE E
  Fn : ℕ → Fld
section
variable [Rank] {L : Fld} [NumberField L] [IsCMField L] {l : ℕ} [Fact l.Prime] {E : Cf l} {q : ℕ} {J : LvJ L Rank.r}
  {S : Finset (AdelicSymplecticBasics.Pl L)} {r : ℕ}
def BLev.ConjugatePlaceSet (b : BLev E L q J S) (E₀ : Fld) (n : ℕ) : Set (AdelicSymplecticBasics.Pl L) :=
  heckeComparisonPlaces₂ l b.cP E₀ L ∪ Set.range fun i => UnitaryLift.cP ((b.Y n).w i)
structure BLev.Ok (b : BLev E L q J S) (Q : ℕ → TaylorWilesPrimes q) (E₀ : Fld) (n₁ : ℕ → ℕ) : Prop where
  free : (b.U : Filter ℕ) ≤ atTop
  good : IsHyperspecialOutsideLevel l J S ∧ IsHyperspecialOutsideLevel l (iwahoriLevelAbove l J) S
  generalLinearData : GeneralLinearGlobalData b.𝒬 (iwahoriLevelAbove l J) b.ix ∧ GeneralLinearGlobalData b.𝒬b (iwahoriLevelAbove l J) b.ixb
  ixb : ∀ n a, b.ixb n (b.ιb n a) = b.ix n a
  ops : ∀ n a, (b.ix n a).2.2 = true ∧ 0 < (b.ix n a).2.1 ∧ (b.ix n a).2.1 ≤ Rank.r ∧ (b.ix n a).1 ∈ b.ConjugatePlaceSet E₀ n ∧
    (b.ix n a).1 ∉ S ∧ UnitaryLift.cP (b.ix n a).1 ≠ (b.ix n a).1 ∧ ∃ y, ((b.Y n).inj y).1.1 = (b.ix n a).1
  all : ∀ n y, ((b.Y n).inj y).1.1 ∈ b.ConjugatePlaceSet E₀ n → ∃ a, b.ix n a = (((b.Y n).inj y).1.1, ((b.Y n).inj y).2.val + 1, true)
  inj : ∀ n, Function.Injective (b.ix n) ∧ Function.Injective (b.ixb n)
  lev : ∀ n, TwOf (b.Y n) (Q n) (placesOverSplitPrimes E₀ L) ∧ (b.Y n).w = b.Λ.w n ∧ HEq (b.Y n).ϖ (b.Λ.π n) ∧ HEq (b.Y n).u (b.Λ.u n) ∧
    (∀ a, b.ixb n (b.ιx n a) = (((b.Y n).inj a).1.1, ((b.Y n).inj a).2.val + 1, true)) ∧
    ∀ i, l ^ n ∣ Ideal.absNorm ((b.Y n).w i).asIdeal - 1 ∧ IsFrob L ((Q n).P i) ((Q n).φ i)
  twp : (∀ n i, b.Λ.w n i ∉ S ∧ ∀ j, UnitaryLift.cP (b.Λ.w n i) ≠ b.Λ.w n j) ∧ (∀ n, Function.Injective (b.Λ.w n)) ∧
    ∀ i (w : AdelicSymplecticBasics.Pl L), ∀ᶠ n in (b.U : Filter ℕ), b.Λ.w n i ≠ w
  pk : ∀ (E' : Cf l) (A : Type) [CommRing A] [Algebra (OE E') A] (I : Ideal A) (η : Fin q → A), FiniteDimensional ℚ_[l] E' →
    (∀ a, η a ∈ I) → (∀ o : OE E', ‖(o : Ql l)‖ < 1 → algebraMap _ A o ∈ I) → HasPackages b.Λ (OE E') I η
  psi : IsCyclotomicCongruenceField l Rank.r b.cP L E₀ b.L₁
  slow : Classicality.T.Slow b.Λ n₁
  same : b.𝒬b.K = b.𝒬.K ∧ HEq b.𝒬b.D b.𝒬.D ∧ (∀ n, Function.Injective (b.ιb n)) ∧ ∀ n i, b.𝒬b.X n (b.ιb n i) = b.𝒬.X n i
abbrev LocalBaseFunctorData.LocalBaseData (b : LocalBaseFunctorData E L q J S r) : LocalDataAtP b.O' := b.LM.B Rank.r
structure LocalBaseFunctorData.Ok (b : LocalBaseFunctorData E L q J S r) (ϖ : OE E) (iw : Prop) : Prop where
  emb : ∀ (σ : L →+* Ql l) x, σ x ∈ E
  dvr : ∃ _ : IsDiscreteValuationRing (OE E), CoefficientRingConditions l (OE E) E ϖ
  uni : b.ϖ' = b.W.D.oe ϖ
  alg : ∀ x, @algebraMap b.O' (PS E (q + r + 1)) _ _ b.aO (b.W.D.oe x) = MvPowerSeries.C x
  rad : ∀ s, 1 ≤ s → letI := b.lO
    LocalHypotheses₂ b.LocalBaseData s b.ϖ' ∧ PhiModuleTheory.D.Hyp b.LocalBaseData s
  one : 1 ≤ b.s
  ell : (∀ n : ℕ, ¬ l ∣ n → IsUnit ((n : ℕ) : b.O')) ∧
    ∃ (e : ℕ) (w : b.O'ˣ), 0 < e ∧ ((l : ℕ) : b.O') = b.ϖ' ^ e * w ∧ BinomialWeightLine.BinSetting l e b.ϖ' (w : b.O')
  sc : ‖(b.sc : Ql l)‖ < 1
  sA : ∀ i, b.sA (MvPowerSeries.X i) = MvPowerSeries.X (iη q r i)
  sAr : ∀ x, b.sA x = MvPowerSeries.rename (iη q r) x
  discreteValuationCondition : ∃ _ : IsDiscreteValuationRing (OE E), ∀ s, 1 ≤ s → letI := b.lO
    PatchedGaloisInput b.W ϖ s S b.ix
  eb : ∀ e (x : L), b.eb e x = ((b.W.LA.τ (b.W.D.em e) ((b.W.κa _).symm (algebraMap L _ x)) : E) : Ql l)
  dvd : ∀ e, b.ϖ' ∣ b.LocalBaseData.τ e b.LocalBaseData.ϖp
  idl : b.𝔇.I = maximalIdeal (PS E (q + r + 1))
  top : b.𝔇.TopDegree = Fintype.card (AutomorphicRepresentationsGL.CP L) * Rank.r ^ 2 - 1
  eta : ∀ i, b.W.η i = MvPowerSeries.X (iη q r i)
  twin : Twin b.W b.𝒬b b.ιb J (if iw then b.W.LA.SemilocalIwahoriSubgroup Rank.r else hyperspecialSubgroup b.W.LA Rank.r)
  rat : ∀ v (x : ℚ), b.W.κa v (algebraMap ℚ_[l] (b.W.LA.K v) x) = x
  sep : ∀ e e', b.W.LA.pl e = b.W.LA.pl e' → (∀ x : ∀ v, b.W.LA.K v, b.W.LA.τ e (x _) = b.W.LA.τ e' (x _)) → e = e'
  cls : ∀ t : b.LocalBaseData.IwahoriDoubleCoset₃, ∃ (δ : b.LocalBaseData.IwahoriTorusMonoid) (a : b.W.LA.V → Fin Rank.r → ℤ), b.LocalBaseData.cls δ = t ∧ (∀ v, Antitone (a v) ∧ 0 ≤ a v) ∧
    (b.W.D.φ δ : b.W.LA.G Rank.r) = b.W.LA.tor a
  tor : ∀ a : b.W.LA.V → Fin Rank.r → ℤ, (∀ v, Antitone (a v) ∧ 0 ≤ a v) →
    ∃ δ : b.LocalBaseData.IwahoriTorusMonoid, (b.W.D.φ δ : b.W.LA.G Rank.r) = b.W.LA.tor a
  cnt : ∀ v, (Finset.univ.filter fun e => b.W.LA.pl e = v).card = b.W.LA.d v
def LocalBaseFunctorData.ClassicalModules (b : LocalBaseFunctorData E L q J S r) (A₀ : ℕ) (Aμ : ClassicalWeightIndex b.LM.Emb Rank.r r → ℕ)
    (Vμ : ClassicalWeightIndex b.LM.Emb Rank.r r → ProfiniteCoefficientModule b.kA.A.R b.LocalBaseData.IwahoriTorusMonoid) : Prop :=
  (∀ μ : ClassicalWeightIndex b.LM.Emb Rank.r r, letI := b.lO; letI := b.aO; letI := b.kA.lr
    b.hL.IsStd μ.1.1 μ.1.2 (patchingVariableIdeal q r b.sc μ.2.1 μ.2.2) (Vμ μ)) ∧
  ∀ μ : ClassicalWeightIndex b.LM.Emb Rank.r r, (∀ e a, |μ.1.1 e a| ≤ Aμ μ) ∧ ((∀ e a, |μ.1.1 e a| ≤ A₀) → Aμ μ = A₀)
def Boxes (D : GlobalLiftingData l E Rank.r) (A₀ : ℕ) (CA : ℕ → FramedDeformation.BlockLocalCondition l Rank.r) (JA : ℕ → Ideal D.R₀.R) : Prop := JA A₀ = D.J ∧
  ∀ A, FramedDeformation.GlobalLiftingData.Ok { D with J := JA A } ∧ FramedDeformation.IsFrameInvariantIdeal D.pol (FramedDeformation.dgp D.F D.T D.c) D.ρ (JA A) ∧
    ∀ y : PolarisedDeformation.Pt D.R₀, y ∈ PolarisedDeformation.V D.R₀ (JA A) ↔ ∀ P : D.T, (l : Zb) ∈ P.1 → CA A D.L P.1 fun g => (D.ρ (Sum.inl P) g).map y
abbrev BaseGaloisData.Z {D : GlobalLiftingData l E Rank.r} {Q : ℕ → TaylorWilesPrimes q} {U : Ultrafilter ℕ} {kS : PowerSeriesCompleteLocal E q} {Λp : CompleteNoetherianLocalAlgebra E} (b : BaseGaloisData D Q U kS Λp) :
    PatchedRingCoordinates D q 1 := b.Rw.pat
structure BaseGaloisData.Ok {D : GlobalLiftingData l E Rank.r} {Q : ℕ → TaylorWilesPrimes q} {U : Ultrafilter ℕ} {kS : PowerSeriesCompleteLocal E q} {Λp : CompleteNoetherianLocalAlgebra E} (b : BaseGaloisData D Q U kS Λp)
    (L : Fld) (R : G → BlockMatrix₃ Rank.r (OE E)) (rt : G → BlockMatrix₃ Rank.r Λp.R) (x₀ : D.R₀.R →ₐ[OE E] Λp.R) (y₀ y₁ : OPt D.R₀)
    (β : Λp.R) : Prop where
  sZ : ∀ i, b.sZ (MvPowerSeries.X i) = b.Z.η i 0
  xr : ∀ γ, IsSequenceInSubgroup (Gal D.F) γ → ∀ᶠ n in (U : Filter ℕ), (b.Z.r γ).map b.xΛ = rt (γ n)
  xα : (∀ v, (b.Z.α v).map b.xΛ = 1) ∧ (∀ i k, b.xΛ (b.Z.η i k) = 0) ∧ b.xΛ.comp b.Z.f = x₀
  quasiProjective : FramedDeformation.QuasiProjectiveRepresenting Λp.R (FramedDeformation.DerivationsAlong (b.Z.f : D.R₀.R →+* b.Z.R.R) (b.xΛ : b.Z.R.R →+* Λp.R)) β b.G₀
  cnt : b.G₀ = Nat.card (FramedDeformation.Omg Rank.r D.pol) + q ∧
    b.fr + 1 = Nat.card (FramedDeformation.Omg Rank.r D.pol) * (Nat.card (FramedDeformation.FramedPlace D.F D.T) + 1)
  xs : (∀ γ, IsSequenceInSubgroup (Gal D.F) γ → ∀ i j, IsUltrafilterLimit U (fun n => D.R' (γ n) i j) (b.ξs (b.Z.r γ i j))) ∧
    (∀ v, (b.Z.α v).map b.ξs = 1) ∧ (∀ i k, b.ξs (b.Z.η i k) = 0) ∧ b.ξs.comp b.Z.f = y₀
  xR : (∀ γ, IsSequenceInSubgroup (Gal D.F) γ → ∀ i j, IsUltrafilterLimit U (fun n => R (γ n) i j) (b.ξR (b.Z.r γ i j))) ∧
    (∀ v, (b.Z.α v).map b.ξR = 1) ∧ (∀ i k, b.ξR (b.Z.η i k) = 0) ∧ b.ξR.comp b.Z.f = y₁
  aG : ∀ γ, IsUltrafilterLimit U (fun n => D.a (γ n)) (b.aG γ)
  fn : ∀ n, FiniteDimensional ℚ (b.Fn n) ∧ GalOver ⊥ (b.Fn n) ∧ L ≤ b.Fn n ∧ cyc (l ^ n) ≤ b.Fn n
  lv : ∀ γ γ', IsSequenceInSubgroup (Gal D.F) γ → IsSequenceInSubgroup (Gal D.F) γ' → (∀ n, (γ n)⁻¹ * γ' n ∈ Gal (b.Fn n)) → b.Z.r γ = b.Z.r γ'
structure LocalBaseFunctorData.PlacesOverL (b : LocalBaseFunctorData E L q J S r) (D : GlobalLiftingData l E Rank.r) (cx : G) (j₀ : D.T → Bool → Qb →+* Ql l)
    (Pd : PlacesOverPData l Rank.r D.R₀.R b.LM.Emb b.LocalBaseData.IwahoriDoubleCoset₃) (Cp : PlaceComparison (LB := b.LocalBaseData) b.W.D Pd)
    (Gl : PlaceGaloisData (LB := b.LocalBaseData) b.W.pa b.W.κa b.W.D D cx Pd Cp) (eV : Pd.V ≃ D.PlacesAboveResidueChar₂ × Bool) : Prop where
  ok : ∀ [FiniteDimensional ℚ_[l] E], Pd.Ok E
  heV : ∀ v, Gl.PT v = (eV v).1.1 ∧ Gl.b v = (eV v).2
  same : ∀ v δ δ', Pd.em v δ = Pd.em v δ' → SameFixedFieldEmbedding (Pd.H v) δ δ'
  pi : ∀ v, ∀ δ ∈ Pd.T v, Pd.π v δ ≠ 0
  tU : ∀ v v' (i i' : Fin (Rank.r + 1)), 0 < i.val → Pd.tU v i = Pd.tU v' i' → v = v' ∧ i = i'
  ex : (∀ v (i : Fin (Rank.r + 1)) v' i', 0 < i.val → Pd.ex (Pd.tU v i) v' i' = if v' = v ∧ i' = i then 1 else 0) ∧
    ∀ v v' i', Pd.ex (Pd.tU v 0) v' i' = 0
  jj : ∀ v, Pd.j v = j₀ (eV v).1.1 (eV v).2
omit [Rank] in
def IsAuxiliaryPrime₂ (l m cP : ℕ) (L K0 : Fld) [NumberField L] [IsCMField L] (ℓ : ℕ) : Prop := MiddleDegreeVanishing.SplitsCompletelyIn L ℓ ∧
  (∀ k, 0 < k → k ≤ m → ¬ l ^ (cP + 1) ∣ ℓ ^ (2 * k) - 1) ∧ ∀ P : Ideal Zb, P.IsMaximal → (ℓ : Zb) ∈ P → Dec P ≤ Gal K0
omit [Rank] in
def OkE (m A : ℕ) (𝓔 : Finset ℤ) : Prop := ∀ e ∈ 𝓔, e ≤ -2 * (A : ℤ) ∨ 2 * ((m : ℤ) + A) - 2 ≤ e
end
def ForallPatchingInputs (Φ : ∀ {L : Fld} [NumberField L] [IsCMField L] {n₀ mC l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} {E : Cf l},
    PatchingInputRecord L n₀ mC l ι E → Prop) : Prop := ∀ (L : Fld) [NumberField L] [IsCMField L] (n₀ mC l : ℕ) [Fact l.Prime]
  (ι : Ql l ≃+* ℂ) (E : Cf l) (I : PatchingInputRecord L n₀ mC l ι E), Φ I
def ExLev : Prop := ForallPatchingInputs fun {L} _ _ {n₀ mC l} _ {ι E} I => letI := I.rk
  ∀ (cP : ℕ) (L₁ : Fld) (n₁ : ℕ → ℕ), IsCyclotomicCongruenceField l (n₀ * mC) cP L I.E₀ L₁ →
  ∃ b : BLev E L I.q I.J I.S, b.Ok I.Q I.E₀ n₁ ∧ b.cP = cP ∧ b.L₁ = L₁
def ExCon : Prop := ForallPatchingInputs fun {L} _ _ {n₀ mC l} _ {ι E} I => letI := I.rk
  ∀ (b₁ : BLev E L I.q I.J I.S) (n₁ : ℕ → ℕ) (r s : ℕ) (sc : OE E), b₁.Ok I.Q I.E₀ n₁ → 1 ≤ s → ‖(sc : Ql l)‖ < 1 →
  ∃ b : LocalBaseFunctorData E L I.q I.J I.S r, b.toBLev = b₁ ∧ b.s = s ∧ b.sc = sc ∧ b.Ok I.ϖ I.iw
def ExMod : Prop := ForallPatchingInputs fun {L} _ _ {n₀ mC l} _ {ι E} I => letI := I.rk
  ∀ (r : ℕ) (b : LocalBaseFunctorData E L I.q I.J I.S r), b.Ok I.ϖ I.iw → ∃ Aμ Vμ, b.ClassicalModules I.A₀ Aμ Vμ
def ExBox : Prop := ForallPatchingInputs fun {L} _ _ {n₀ mC l} _ {ι E} I => letI := I.rk
  ∃ JA, Boxes I.D I.A₀ (fun A => if A = I.A₀ then I.𝒞.up2 else (I.𝒞A A).up2) JA
def ExGal : Prop := ForallPatchingInputs fun {L} _ _ {n₀ mC l} _ {ι E} I => letI := I.rk
  ∀ (U : Ultrafilter ℕ) (kS : PowerSeriesCompleteLocal E I.q), (U : Filter ℕ) ≤ atTop →
  ∃ g : BaseGaloisData I.D I.Q U kS I.Λ, g.Ok L I.r I.rt I.x₀ I.y₀ I.y₁ (algebraMap _ I.Λ.R I.ϖ ^ I.b) ∧
    (∀ x a', Ideal.Quotient.mk _ a' = I.j (g.xΛ x) → g.ξs x - I.a₀ a' ∈ FramedDeformation.spanAlgebraMapPow I.ϖ I.N (OE E)) ∧
    ∀ x a', Ideal.Quotient.mk _ a' = I.j (g.xΛ x) → g.ξR x - I.a₁ a' ∈ FramedDeformation.spanAlgebraMapPow I.ϖ I.N (OE E)
def ExistsPlaces : Prop := ForallPatchingInputs fun {L} _ _ {n₀ mC l} _ {ι E} I => letI := I.rk
  (AutomorphicRepresentationsGL.IsCx I.cx ∧ I.cx ∈ Gal I.D.F ∧ I.cx ∉ Gal I.D.L ∧ I.cx * I.cx = 1 ∧ ∀ g ∈ Gal I.D.L, I.cx * g * I.cx⁻¹ ∈ Gal I.D.L) ∧
  ∀ (r : ℕ) (b : LocalBaseFunctorData E L I.q I.J I.S r) (j₀ : I.D.T → Bool → Qb →+* Ql l), b.Ok I.ϖ I.iw →
  (∀ (P : I.D.T) s, (l : Zb) ∈ P.1 → PadicHodge.Ind (j₀ P s) P.1) → ∃ Pd Cp Gl eV, b.PlacesOverL I.D I.cx j₀ Pd Cp Gl eV
def ExistsDegreeShift : Prop := ForallPatchingInputs fun {L} _ _ {n₀ mC l} _ {ι E} I => letI := I.rk
  (∃ θ' : IxS (n₀ * mC) I.S → OE E, ∀ x, IsHeckeEigenvalueOfRep I.R' x.1.1 (x.2.val + 1) (θ' x)) ∧
  ∀ (b : BLev E L I.q I.J I.S) (n₁ : ℕ → ℕ) (θ' : IxS (n₀ * mC) I.S → OE E) (dL : ℕ) (cc : Fin dL → Fin dL),
  b.Ok I.Q I.E₀ n₁ → I.ds.choose ≤ b.cP → (∀ x, IsHeckeEigenvalueOfRep I.R' x.1.1 (x.2.val + 1) (θ' x)) →
  DegreeShiftingAtEveryWeight ι I.J θ' I.D.T I.box I.R' (I.rad I.δ₀) (b.ConjugatePlaceSet I.E₀) I.Q b.Y cc (IsAuxiliaryPrime₂ l (n₀ * mC) b.cP L I.K0) (OkE (n₀ * mC))
def ExEll : Prop := ForallPatchingInputs fun {L} _ _ {n₀ mC l} _ {ι E} I => letI := I.rk
  ∃ (dL : ℕ) (cc : Fin dL → Fin dL) (σk : Fin dL → G), (∀ g : G, ∃! k, g * (σk k)⁻¹ ∈ Gal L) ∧
    (∀ k, I.cx * σk k * (σk (cc k))⁻¹ ∈ Gal L) ∧
  ∀ (b : BLev E L I.q I.J I.S) (n₁ : ℕ → ℕ) (Fn : ℕ → Fld) (g₀ : Bool → G), b.Ok I.Q I.E₀ n₁ →
  (∀ n, FiniteDimensional ℚ (Fn n) ∧ GalOver ⊥ (Fn n) ∧ L ≤ Fn n ∧ cyc (l ^ n) ≤ Fn n) →
  (∀ i, (∀ σ : G, σ * g₀ i * σ⁻¹ ∈ Gal L ⊓ Gal I.K0) ∧
    ∀ k, 0 < k → k ≤ n₀ * mC → ‖(l : Ql l)‖ ^ (b.cP + 1) < ‖AutomorphyLiftingStatement.eps l (g₀ i) ^ (2 * k) - 1‖) →
  ∃ Fn' : ℕ → Fld, (∀ n, Fn n ≤ Fn' n ∧ FiniteDimensional ℚ (Fn' n) ∧ GalOver ⊥ (Fn' n)) ∧
  ∀ i n (bad : Finset ℕ), ∃ ℓ : ℕ, ℓ.Prime ∧ ℓ ∉ bad ∧ IsAuxiliaryPrime₂ l (n₀ * mC) b.cP L I.K0 ℓ ∧ ∃ w : Fin dL → AdelicSymplecticBasics.Pl L,
    Function.Injective w ∧ (∀ v : AdelicSymplecticBasics.Pl L, (ℓ : 𝓞 L) ∈ v.asIdeal ↔ v ∈ Set.range w) ∧ (∀ k, w (cc k) = UnitaryLift.cP (w k)) ∧
    ∀ k, Ideal.absNorm (w k).asIdeal = ℓ ∧ (∃ a, (b.ix n a).1 = w k) ∧
      {γ | FrI (w k) γ ∧ γ ∈ {γ | ∃ h ∈ Gal (Fn' n), γ = σk k * (g₀ i * h) * (σk k)⁻¹}}.Infinite
def Asm : Prop := ExLev → ExCon → ExMod → ExBox → ExGal → ExistsPlaces → ExistsDegreeShift → ExEll → T.AutDatEx → T.AnchoredFiniteSlopeDeltaFunctor → T.AnchoredPlainDeltaFunctor →
  GaloisSetting.WDenOf → T.BaseEx
end PatchingBaseLevels
end ChangeOfWeight
end
end
section

open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅)
open IwahoriModel (Rank)
open ReciprocityAssembly.A (hyperspecialSubgroup hyperspecialAtResidueCharLevel)
open ChangeOfWeight.PatchingLocalRings

set_option linter.unusedVariables false
noncomputable section
namespace ChangeOfWeight
namespace PatchingBaseLevels

def AllPowerSeriesCompleteLocal : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (h : ℕ), FiniteDimensional ℚ_[l] E → PowerSeriesCompleteLocal E h

def LocalDegreesSmallAgainstGlobal : Prop := ForallPatchingInputs fun {L} _ _ {n₀ mC l} _ {ι E} I =>
  ∀ (LA : Classicality.LocalDataAtPrime l (OE E) E) (pa : LA.V → AdelicSymplecticBasics.Pl L) (κa : ∀ v, LA.K v ≃+* AdelicSymplecticBasics.Fv L (pa v)),
    IsLocA LA pa κa → (∀ v, LA.d v = Module.finrank ℚ_[l] (LA.K v)) →
    ∀ v, 2 * ((n₀ * mC) ^ 2 + 4) * LA.d v ≤ ∑ v', LA.d v'

namespace SplitPlaceTwinSeparation
theorem ne_of_splitE {L E₀ : Fld} [NumberField L] [IsCMField L] {w : AdelicSymplecticBasics.Pl L} (h : UnitarySimilitudeShimura.SplitE E₀ w) :
    UnitaryLift.cP w ≠ w := by
  obtain ⟨x, hx, -, hn⟩ := h
  intro e
  exact hn (by rw [show AutomorphyLiftingStatement.conjPlace L w = w from e]; exact hx)

theorem level_eq_of_iwahori_cases {L : Fld} [NumberField L] {m : ℕ} (l : ℕ) (J : LvJ L m) (iw : Prop)
    (h : ∀ w ∈ UnitaryTraceFormula.ovP L l, J w = WeightedShifting.iwahoriOrHyperspecialLevel₂ iw m w) :
    (iw → J = ChangeOfWeight.PatchingLocalRings.iwahoriLevelAbove l J) ∧ (¬ iw → J = hyperspecialAtResidueCharLevel l (ChangeOfWeight.PatchingLocalRings.iwahoriLevelAbove l J)) := by
  constructor
  · intro hi
    funext w
    unfold ChangeOfWeight.PatchingLocalRings.iwahoriLevelAbove
    split_ifs with hw
    · rw [h w hw, WeightedShifting.iwahoriOrHyperspecialLevel₂, if_pos hi]
    · rfl
  · intro hi
    funext w
    unfold hyperspecialAtResidueCharLevel ChangeOfWeight.PatchingLocalRings.iwahoriLevelAbove
    split_ifs with hw
    · rw [h w hw, WeightedShifting.iwahoriOrHyperspecialLevel₂, if_neg hi]
    · rfl

theorem X_mem {l : ℕ} [Fact l.Prime] {E : Cf l} {h : ℕ} [IsLocalRing (PS E h)] (i : Fin h) :
    (MvPowerSeries.X i : PS E h) ∈ maximalIdeal (PS E h) := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff,
    MvPowerSeries.constantCoeff_X]
  exact not_isUnit_zero

theorem rat_of {l : ℕ} [Fact l.Prime] {L : Fld} [NumberField L] {E : Cf l} (LA : Classicality.LocalDataAtPrime l (OE E) E)
    (pa : LA.V → AdelicSymplecticBasics.Pl L) (κa : ∀ v, LA.K v ≃+* AdelicSymplecticBasics.Fv L (pa v)) :
    ∀ v (x : ℚ), κa v (algebraMap ℚ_[l] (LA.K v) x) = x := fun v x =>
  (congrArg (κa v) (map_ratCast (algebraMap ℚ_[l] (LA.K v)) x)).trans (map_ratCast (κa v) x)

theorem sep_of {l : ℕ} [Fact l.Prime] {L : Fld} [NumberField L] {E : Cf l} (LA : Classicality.LocalDataAtPrime l (OE E) E)
    (pa : LA.V → AdelicSymplecticBasics.Pl L) (κa : ∀ v, LA.K v ≃+* AdelicSymplecticBasics.Fv L (pa v)) (ebA : LA.Emb ≃ (L →+* Ql l))
    (heb : ∀ e (x : L), ebA e x = (LA.τ e ((κa (LA.pl e)).symm (algebraMap L (AdelicSymplecticBasics.Fv L (pa (LA.pl e))) x)) : Ql l)) :
    ∀ e e', LA.pl e = LA.pl e' → (∀ x : ∀ v, LA.K v, LA.τ e (x _) = LA.τ e' (x _)) → e = e' := by
  intro e₁ e₂ hpl hτ
  apply ebA.injective
  apply RingHom.ext
  intro x
  rw [heb e₁ x, heb e₂ x]
  exact congrArg (fun y : E => (y : Ql l)) (hτ fun v => (κa v).symm (algebraMap L _ x))
open ReciprocityAssembly.A in
theorem twinOf [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
    {Λ : AuxiliaryLocalData L l q U} {𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)} {J : LvJ L Rank.r} {hA : ℕ} [IsLocalRing (PS E hA)] {O' : Subring E}
    {LB : LocalDataAtP O'} {𝔇 : PatchedFunctor (PS E hA) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ U} (W : ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇) (𝒬b : GlobalLevelData Λ Rank.r (GLa L Rank.r))
    (ιb : ∀ n, 𝒬.I n → 𝒬b.I n) (S : Finset (AdelicSymplecticBasics.Pl L)) (h :
    ∃ (Pkb : CochainPackage 𝒬b (maximalIdeal (PS E hA)) (ArithmeticGroupCohomology.GLq L Rank.r) (AdelicGLBiSet L Rank.r) W.η (cStd (OE E) q Rank.r))
      (ρR : ∀ n, 𝒬.R (maximalIdeal (PS E hA)) n →+* 𝒬b.R (maximalIdeal (PS E hA)) n)
      (ρ : ∀ n, 𝒬.WeylInvariantLevelRing (maximalIdeal (PS E hA)) n →+* 𝒬b.WeylInvariantLevelRing (maximalIdeal (PS E hA)) n) (τ : _) (τ' : _),
      (∀ n i, ρR n (𝒬.op (maximalIdeal (PS E hA)) n i) = 𝒬b.op (maximalIdeal (PS E hA)) n (ιb n i)) ∧
      (∀ n a, ρR n (𝒬.o (maximalIdeal (PS E hA)) n a) = 𝒬b.o (maximalIdeal (PS E hA)) n a) ∧
      (∀ n z, ρR n ((𝒬.δ (maximalIdeal (PS E hA)) n z : (𝒬.R (maximalIdeal (PS E hA)) n)ˣ) : 𝒬.R (maximalIdeal (PS E hA)) n) =
          ((𝒬b.δ (maximalIdeal (PS E hA)) n z : (𝒬b.R (maximalIdeal (PS E hA)) n)ˣ) : 𝒬b.R (maximalIdeal (PS E hA)) n) ∧
        ρR n ((𝒬.t (maximalIdeal (PS E hA)) n z : (𝒬.R (maximalIdeal (PS E hA)) n)ˣ) : 𝒬.R (maximalIdeal (PS E hA)) n) =
          ((𝒬b.t (maximalIdeal (PS E hA)) n z : (𝒬b.R (maximalIdeal (PS E hA)) n)ˣ) : 𝒬b.R (maximalIdeal (PS E hA)) n)) ∧
      (∀ n r, InvariantRing.val _ _ (ρ n r) = ρR n (InvariantRing.val _ _ r)) ∧
      Classicality.SemilinearNatMap W.Pk.𝒟 Pkb.𝒟 (fun n r r' => r' = ρ n r) τ ∧ Classicality.SemilinearNatMap Pkb.𝒟 W.Pk.𝒟 (fun n r' r => r' = ρ n r) τ' ∧
      (∀ n X v, τ' n X (τ n X v) = v) ∧ (∀ n X v, τ n X (τ' n X v) = v) ∧
      ∀ (J' : LvJ L Rank.r) (K' : Subgroup (W.LA.G LB.m)), (J' = hyperspecialAtResidueCharLevel l J ∧ K' = hyperspecialSubgroup W.LA LB.m) ∨ (J' = J ∧ K' = W.LA.SemilocalIwahoriSubgroup LB.m) → IsHyperspecialOutsideLevel l J' S →
      ∃ (P' : Classicality.HeckeMonoidDatum (ArithmeticGroupCohomology.GLq L Rank.r) (W.LA.G LB.m) Unit) (𝔇' : PatchedFunctor (PS E hA) P'.Δ Unit U) (φ' : _) (ε' : _)
        (𝔇b : PatchedFunctor (PS E hA) P'.Δ Unit U) (φb : _) (εb : _),
        P'.K = K' ∧ (P'.Δ : Set (W.LA.G LB.m)) = K' ∧ Classicality.GeneralLinearAtP l W.j J' P' ∧
        Classicality.IsPatchedFunctor (Y := GLLines L Rank.r) W.Pk.𝒟 P' IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp (MulEquiv.refl _) 𝔇' φ' ε' ∧ 𝔇'.I = maximalIdeal (PS E hA) ∧
        Classicality.IsPatchedFunctor (Y := GLLines L Rank.r) Pkb.𝒟 P' IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp (MulEquiv.refl _) 𝔇b φb εb ∧ 𝔇b.I = maximalIdeal (PS E hA) ∧
        ∃ Dt : ℕ, ∀ j > Dt, Classicality.KillsAllFiniteCohomology (Y := GLLines L Rank.r) Pkb.ℰ P' IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp j 1)
    (J' : LvJ L Rank.r) (K' : Subgroup (W.LA.G LB.m))
    (hc : (J' = hyperspecialAtResidueCharLevel l J ∧ K' = hyperspecialSubgroup W.LA LB.m) ∨ (J' = J ∧ K' = W.LA.SemilocalIwahoriSubgroup LB.m)) (hg : IsHyperspecialOutsideLevel l J' S) : Twin W 𝒬b ιb J' K' := by
  obtain ⟨Pkb, ρR, ρ, τ₁, τ₂, h1, h2, h3, h4, h5, h6, h7, h8, htw⟩ := h
  obtain ⟨P₀, 𝔇₀, φ₀, ε₀, 𝔇b, φb, εb, hK, hΔ, hat, hpat, hI₀, hpatb, hIb, Dt, hDt⟩ := htw J' K' hc hg
  exact ⟨P₀, 𝔇₀, φ₀, ε₀, hK, hΔ, hat, hpat, hI₀, Pkb, ρR, ρ, τ₁, τ₂, h1, h2, h3, h4, h5, h6, h7,
    ⟨Dt, hDt⟩, 𝔇b, φb, εb, hpatb, hIb⟩
end SplitPlaceTwinSeparation

open SplitPlaceTwinSeparation in
set_option maxHeartbeats 800000 in
theorem exCon_of' (hC : ReciprocityAssembly.A.ConcretePatchedFunctorExists) (hA : Classicality.T.LocExA) (hB : ChangeOfWeight.T.LocBEx) (hP : ChangeOfWeight.T.LocPEx) (hS : AllPowerSeriesCompleteLocal)
    (hM : LocalDegreesSmallAgainstGlobal) : ExCon := by
  intro L _ _ n₀ mC l _ ι E I
  letI := I.rk
  intro b₁ n₁ r s sc hb hs hsc
  have fd : FiniteDimensional ℚ_[l] E := I.top.ok.fd
  obtain ⟨hdvr, coefficientConditions⟩ := NearbyCycles.UniformiserDivisibility.coefficientRingConditions_of_uniformiser fd I.ϖ I.top.unif
  haveI := hdvr
  have hspl : ∀ w ∈ UnitaryTraceFormula.ovP L l, UnitaryLift.cP w ≠ w := fun w hw =>
    ne_of_splitE (I.fld.split w (hb.good.1.ell w hw)).1
  obtain ⟨LA, pa, κa, ebA, hloc, hd, heb⟩ := hA l L hspl E fd I.emb
  obtain ⟨O', lO, LB, D, hm, hok, hunit, e, w, he, hlw, hbin⟩ := hB l (OE E) E I.ϖ LA Rank.r coefficientConditions
  haveI := lO
  obtain ⟨m, Op, ϖp, Emb, τ⟩ := LB
  subst hm
  let LM : LocalBaseOfSize O' := { Op := Op, ϖp := ϖp, Emb := Emb, τ := τ }
  have kA := hS l E (I.q + r + 1) fd
  have kS := hS l E I.q fd
  haveI := kA.lr
  have hiw : ∀ w ∈ UnitaryTraceFormula.ovP L l, iwahoriLevelAbove l I.J w = AutomorphicRepresentationsGL.Iw w Rank.r := fun w hw => by unfold ChangeOfWeight.PatchingLocalRings.iwahoriLevelAbove; rw [if_pos hw]; rfl
  have hpk : ∀ (A : Type) [CommRing A] [Algebra (OE E) A] (Id : Ideal A) (η : Fin I.q → A), (∀ a, η a ∈ Id) →
      algebraMap _ A I.ϖ ∈ Id → HasPackages b₁.Λ (OE E) Id η := fun A _ _ Id η hη hϖ =>
    hb.pk E A Id η fd hη (NearbyCycles.UniformiserDivisibility.lam_mem I.ϖ I.top.unif.2 Id hϖ)
  have hmany := hM L n₀ mC l ι E I LA pa κa hloc hd
  obtain ⟨𝔇, W, hWLA, hpa, hκ, hD, hη, hI, htop, htl⟩ :=
    hC l E L I.q b₁.U b₁.Λ b₁.𝒬 b₁.ix (iwahoriLevelAbove l I.J) I.S b₁.𝒬b b₁.ιb b₁.ixb (I.q + r + 1) I.ϖ LA pa κa O' (LM.B Rank.r) D
      (fun i => MvPowerSeries.X (iη I.q r i)) fd coefficientConditions I.emb (by have := I.one_lt; change 0 < n₀ * mC; omega)
      hb.good.2 hb.generalLinearData.1 hb.generalLinearData.2 hpk hiw hloc rfl (fun s hs => hok s hs) (fun i => X_mem _)
      hb.same.1 hb.same.2.1 hb.same.2.2.1 hb.same.2.2.2
  subst hWLA
  have hpa' := eq_of_heq hpa
  subst hpa'
  have hκ' := eq_of_heq hκ
  subst hκ'
  have hDc := eq_of_heq hD
  subst hDc
  have hJ := level_eq_of_iwahori_cases l I.J I.iw I.lev
  let cO : O' →+* PS E (I.q + r + 1) := (MvPowerSeries.C : OE E →+* PS E (I.q + r + 1)).comp W.D.oe.symm.toRingHom
  refine ⟨⟨b₁, kA, kS, O', lO, cO.toAlgebra, LM, s, W.D.oe I.ϖ, hok s hs, W.D.em.trans ebA, sc,
      MvPowerSeries.rename (iη I.q r), 𝔇,
      W⟩,
    rfl, rfl, rfl, ?_⟩
  refine
    { emb := I.emb
      dvr := ⟨hdvr, coefficientConditions⟩
      uni := rfl
      alg := fun x => ?_
      rad := fun s hs => ⟨hok s hs, (hok s hs).hyp⟩
      one := hs
      ell := ⟨hunit, e, w, he, hlw, hbin⟩
      sc := hsc
      sA := fun i => MvPowerSeries.rename_X _ i
      sAr := fun x => rfl
      discreteValuationCondition := ⟨hdvr, fun s hs => ?_⟩
      eb := fun e x => heb (W.D.em e) x
      dvd := fun e => NearbyCycles.UniformiserDivisibility.dvd_tau I.ϖ coefficientConditions.irr W.D _ ((hok s hs).hyp.hτu e)
      idl := hI
      top := htop
      eta := fun i => congrFun hη i
      twin := ?_
      rat := rat_of W.LA W.pa W.κa
      sep := sep_of W.LA W.pa W.κa ebA heb
      cls := NearbyCycles.LocalDataCountTorus.cls_ex hP W.D
      tor := NearbyCycles.LocalDataCountTorus.tor_ex W.D
      cnt := fun v => NearbyCycles.LocalDataCountTorus.cnt_eq W.LA v }
  · show (MvPowerSeries.C : OE E →+* PS E (I.q + r + 1)) (W.D.oe.symm (W.D.oe x)) = _
    rw [RingEquiv.symm_apply_apply]
  · exact
      { fd := fd
        coefficientConditions := coefficientConditions
        emb := I.emb
        two := I.one_lt
        gj := hb.good.2
        gl := hb.generalLinearData.1
        hS := fun w hw => ⟨ne_of_splitE (I.fld.split w hw).1, (I.fld.split w hw).2⟩
        hQ := hb.twp.1
        hix := fun n i => ⟨(hb.ops n i).2.2.2.2.1, (hb.ops n i).2.2.2.2.2.1⟩
        free := by rw [Nat.cofinite_eq_atTop]; exact hb.free
        unr := I.unr
        deg := fun v => NearbyCycles.LocalDataCountTorus.deg_pos W.LA v
        many := hmany
        iw := hiw
        away := hb.twp.2.2
        loc := hok s hs
        eta := fun a => (congrFun hη a).symm ▸ X_mem _ }
  · refine twinOf W b₁.𝒬b b₁.ιb I.S htl I.J _ ?_ hb.good.1
    by_cases hi : I.iw
    · exact Or.inr ⟨hJ.1 hi, if_pos hi⟩
    · exact Or.inl ⟨hJ.2 hi, if_neg hi⟩
end PatchingBaseLevels
end ChangeOfWeight
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing
open IwahoriModel (Rank)
open ChangeOfWeight.PatchingLocalRings

noncomputable section
namespace NearbyCycles
namespace AuxiliaryBound

def maxWeightBound {Em : Type} [Fintype Em] {m : ℕ} (A₀ : ℕ) (lam : Em → Fin m → ℤ) : ℕ :=
  max A₀ (Finset.univ.sup fun p : Em × Fin m => (lam p.1 p.2).natAbs)

theorem abs_le_weightBound {Em : Type} [Fintype Em] {m : ℕ} (A₀ : ℕ) (lam : Em → Fin m → ℤ) (e : Em) (a : Fin m) :
    |lam e a| ≤ (maxWeightBound A₀ lam : ℤ) := by
  have h : (lam e a).natAbs ≤ maxWeightBound A₀ lam :=
    le_max_of_le_right (Finset.le_sup (f := fun p : Em × Fin m => (lam p.1 p.2).natAbs) (Finset.mem_univ (e, a)))
  rw [Int.abs_eq_natAbs]
  exact_mod_cast h

theorem weightBound_eq_of_abs_le {Em : Type} [Fintype Em] {m : ℕ} (A₀ : ℕ) (lam : Em → Fin m → ℤ)
    (h : ∀ e a, |lam e a| ≤ (A₀ : ℤ)) : maxWeightBound A₀ lam = A₀ := by
  refine max_eq_left (Finset.sup_le fun p _ => ?_)
  have h1 := h p.1 p.2
  rw [Int.abs_eq_natAbs] at h1
  exact_mod_cast h1

end AuxiliaryBound
end NearbyCycles

namespace ChangeOfWeight
namespace PatchingBaseLevels

theorem exMod_of (hS : ChangeOfWeight.T.StdEx) : ExMod := by
  intro L _ _ n₀ mC l _ ι E I r b hb
  letI := I.rk
  obtain ⟨_, hok⟩ := hb.dvr
  have key : ∀ μ : ClassicalWeightIndex b.LM.Emb Rank.r r, ∃ V : ProfiniteCoefficientModule b.kA.A.R b.LocalBaseData.IwahoriTorusMonoid,
      (letI := b.lO; letI := b.aO; letI := b.kA.lr
        b.hL.IsStd μ.1.1 μ.1.2 (patchingVariableIdeal I.q r b.sc μ.2.1 μ.2.2) V) := by
    intro μ
    letI := b.lO; letI := b.aO; letI := b.kA.lr
    exact (hS E b.O' b.LocalBaseData b.s b.ϖ' b.hL μ.1.1 μ.1.2).2 _ _ b.kA.noeth
      (NearbyCycles.ResidueFiniteness₂.resFin (O := OE E) b.kA.res hok.fin)
  choose V hV using key
  letI : Fintype b.LM.Emb := b.LM.ft
  exact ⟨fun μ => NearbyCycles.AuxiliaryBound.maxWeightBound I.A₀ μ.1.1, V, hV, fun μ =>
    ⟨NearbyCycles.AuxiliaryBound.abs_le_weightBound I.A₀ μ.1.1, NearbyCycles.AuxiliaryBound.weightBound_eq_of_abs_le I.A₀ μ.1.1⟩⟩

theorem exBox_of : ExBox := by
  intro L _ _ n₀ mC l _ ι E I
  have hok := I.top.ok
  have fdL : FiniteDimensional ℚ I.D.L := by
    have h := I.fd.1.fd
    rw [← I.top.hL] at h
    exact h
  have hLF : Gal I.D.L ≤ Gal I.D.F := fun g hg => I.top.LF g hg
  have hlarge : ∀ P ∈ I.D.T, (l : Zb) ∈ P → Large E I.D.L P := by
    intro P _ _ j _ a ha
    have ha' : a ∈ L := I.top.hL ▸ ha
    exact I.emb (j.comp (IntermediateField.val L).toRingHom) ⟨a, ha'⟩
  obtain ⟨yS, -, hS2, -⟩ := I.top.nearS
  have hr : ∀ P ∈ I.D.T, (l : Zb) ∈ P → ∀ g ∈ AutomorphyLiftingStatement.loc I.D.L P, ∀ s u,
      ‖(((I.D.R' g - 1) s u : OE E) : Ql l)‖ < 1 := by
    intro P hP _ g hg s u
    have hgF : g ∈ AutomorphyLiftingStatement.loc I.D.F P := Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 hg).1, I.top.LF g (Subgroup.mem_inf.1 hg).2⟩
    have h1 := hS2 ⟨P, hP⟩ g hgF
    have h2 := (hok.locR.1 (Sum.inl ⟨P, hP⟩)).red g hgF s u
    have h3 := LocalLiftingRing.pt_lt yS.pt h2
    have hy : yS (I.D.ρ (Sum.inl ⟨P, hP⟩) g s u) = (1 : FramedDeformation.BlockMatrix₃ (n₀ * mC) (OE E)) s u := by
      rw [← h1]; rfl
    have e : ((I.D.R' g - 1) s u : OE E) =
        -(yS (I.D.ρ (Sum.inl ⟨P, hP⟩) g s u - algebraMap (OE E) I.D.R₀.R (I.D.R' g s u))) := by
      rw [map_sub, AlgHom.commutes, hy]
      exact (neg_sub _ _).symm
    rw [e]
    calc ‖((-(yS (I.D.ρ (Sum.inl ⟨P, hP⟩) g s u - algebraMap (OE E) I.D.R₀.R (I.D.R' g s u))) : OE E) : Ql l)‖
        = ‖-(yS.pt (I.D.ρ (Sum.inl ⟨P, hP⟩) g s u - algebraMap (OE E) I.D.R₀.R (I.D.R' g s u)))‖ := rfl
      _ < 1 := by rw [norm_neg]; exact h3
  have hcut : ∀ A, ∃ J : Ideal I.D.R₀.R, (∀ y : Pt I.D.R₀, y ∈ V I.D.R₀ J ↔
      ∀ P : I.D.T, (l : Zb) ∈ P.1 → (I.𝒞A A).up2 I.D.L P.1 fun g => (I.D.ρ (Sum.inl P) g).map y) ∧
      FramedDeformation.IsFrameInvariantIdeal I.D.pol (FramedDeformation.dgp I.D.F I.D.T I.D.c) I.D.ρ J := fun A =>
    NearbyCycles.InvariantCut.exists_invariant_ideal_cutting_local_conditions I.D (I.𝒞A A) (I.cond_inv_tr_cut A).1 (I.cond_inv_tr_cut A).2.2 hok fdL hLF hlarge hr
  choose JB hJB using hcut
  refine ⟨fun A => if A = I.A₀ then I.D.J else JB A, if_pos rfl, fun A => ?_⟩
  by_cases hA : A = I.A₀
  · subst hA
    have e1 : (if I.A₀ = I.A₀ then I.D.J else JB I.A₀) = I.D.J := if_pos rfl
    have e2 : (if I.A₀ = I.A₀ then I.𝒞.up2 else (I.𝒞A I.A₀).up2) = I.𝒞.up2 := if_pos rfl
    simp only [e1, e2]
    exact ⟨hok, hok.inv, I.top.mem_zeroLocus_iff₂⟩
  · have e1 : (if A = I.A₀ then I.D.J else JB A) = JB A := if_neg hA
    have e2 : (if A = I.A₀ then I.𝒞.up2 else (I.𝒞A A).up2) = (I.𝒞A A).up2 := if_neg hA
    simp only [e1, e2]
    exact ⟨⟨hok.fd, hok.pos, hok.cm, hok.reps, hok.ne, hok.ell, hok.split, hok.conj, hok.lift, hok.unr, hok.sym,
      hok.locR, (hJB A).2, hok.irr, hok.reg⟩, (hJB A).2, (hJB A).1⟩

end PatchingBaseLevels
end ChangeOfWeight
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter
open IwahoriModel (Rank)
open FramedDeformation (TaylorWilesPrimes GlobalLiftingData OPt BlockMatrix₃)
open FramedDeformation.GlobalPatchedRing FramedDeformation.GlobalPatchedRing.PowerSeriesUniversalProperty₃ FramedDeformation.GlobalPatchedRing.NilpotentCoefficientSetting

set_option linter.unusedVariables false
noncomputable section
namespace ChangeOfWeight
namespace PatchingBaseLevels

theorem exGal_of (h1 : FramedDeformation.GlobalPatchedRing.ExistsPatchedRing) (h2 : FramedDeformation.GlobalPatchedRing.PatchedRingGeneration) (h3 : FramedDeformation.GlobalPatchedRing.PatchedRingTangent) (hW : FramedDeformation.T.PoitouTateModPrimePow) (hL : ChangeOfWeight.T.PatchedRingFactorsThroughLevels) :
    ExGal := by
  intro L _ _ n₀ mC l _ ι E I U kS hU
  have T := I.top
  have hD := T.ok
  have hP := T.path
  have := hP.fin
  obtain ⟨W⟩ := h1 l E (n₀ * mC) I.q 1 I.D U (fun _ => 1) I.Q (fun n => I.N₀ + n) hD fun n => (I.tw n).1
  have PA := h2 l E (n₀ * mC) I.q 1 I.D U (fun _ => 1) I.Q W hD hU
  have PB := h3 l E (n₀ * mC) I.q 1 I.D U (fun _ => 1) I.Q (fun n => I.N₀ + n) W hD fun n => (I.tw n).1
  obtain ⟨F, hF, hFlv⟩ := hL l E (n₀ * mC) I.q 1 I.D U (fun _ => 1) I.Q W hD hU
  obtain ⟨ξ₀, r0, α0, η0⟩ := PB.ptO I.D.R' hD.lift hD.unr
  obtain ⟨ξ₁, r1, α1, η1⟩ := PB.ptO I.r hP.liftR hP.unrR
  obtain ⟨xx, rx, αx, ηx, hq⟩ := PB.ptL I.Λ I.rt hP.fin hP.lift hP.unr
  obtain ⟨n, hn⟩ := hq.exists
  have q1 := hW l I.N₀ I.D.F I.Λ.R (FramedDeformation.Omg (n₀ * mC) I.D.pol) _ I.ε I.D.T I.D.c I.q 1 (I.Q n) _ ((2 * I.β) ^ 3)
    (adjoint_cohomology_setting hD hP.lift hP.unr T.char T.cyc) (taylorWiles_mono_baseField (I.tw n).1) (inv_e hD hP.lift hP.unr (I.tw n).1 _) (I.tw n).2.1
  have q2 := hn _ _ (qPrj_of_dvd T.dvd q1)
  have hN : 0 < I.N := by have := T.bN; omega
  have e0 := ends hD PA T.unif hN I.j I.a₀ xx ξ₀ rx αx ηx r0 α0 η0
    fun g hg i i' s hs => (hP.ends g hg i i' s hs).1
  have e1 := ends hD PA T.unif hN I.j I.a₁ xx ξ₁ rx αx ηx r1 α1 η1
    fun g hg i i' s hs => (hP.ends g hg i i' s hs).2
  have lx : xx.comp W.pat.f = I.x₀ := res_loc hD PA xx I.x₀ αx fun v g hg => by
    obtain ⟨_, h⟩ := (rx (fun _ => g) fun _ => framedPlace_decompositionGroup_le v hg).exists
    rw [h, (T.pts v g hg).1]
  have l0 : ξ₀.comp W.pat.f = I.y₀ := res_loc (Λ := integersCompleteLocal E hD.fd) hD PA ξ₀ I.y₀ α0 fun v g hg => by
    refine (T.pts v g hg).2.1.trans ?_
    exact Matrix.ext fun i i' => (lim_const (r0 (fun _ => g) (fun _ => framedPlace_decompositionGroup_le v hg) i i')).symm
  have l1 : ξ₁.comp W.pat.f = I.y₁ := res_loc (Λ := integersCompleteLocal E hD.fd) hD PA ξ₁ I.y₁ α1 fun v g hg => by
    refine (T.pts v g hg).2.2.trans ?_
    exact Matrix.ext fun i i' => (lim_const (r1 (fun _ => g) (fun _ => framedPlace_decompositionGroup_le v hg) i i')).symm
  obtain ⟨Fn, hFn⟩ := NearbyCycles.ExistsGaloisFieldSequence.fn_ex l (Fact.out : l.Prime).pos L F fun n => (hF n).1
  obtain ⟨aG, haG⟩ := NearbyCycles.ExistsGaloisFieldSequence.lim_ex hD.fd U I.D.a
  obtain ⟨s, hs⟩ := (mvPowerSeries_cnl_universal_property hD.fd (Fin I.q) W.pat.R).2 (fun i => W.pat.η i 0) fun i => PA.eta _ _
  have hO : 0 < Nat.card (FramedDeformation.Omg (n₀ * mC) I.D.pol) := by
    have : Nonempty (FramedDeformation.Omg (n₀ * mC) I.D.pol) :=
      ⟨⟨(true, ⟨0, by have := I.one_lt; omega⟩, ⟨0, by have := I.one_lt; omega⟩), fun _ => rfl⟩⟩
    exact Nat.card_pos
  let _ := I.rk
  refine ⟨⟨W, s, xx, hP.fin, Nat.card (FramedDeformation.Omg (n₀ * mC) I.D.pol) + I.q,
    Nat.card (FramedDeformation.Omg (n₀ * mC) I.D.pol) * (Nat.card (FramedDeformation.FramedPlace I.D.F I.D.T) + 1) - 1, ξ₀, ξ₁, aG, Fn⟩, ?_, fun x a' h => e0 x a' h, fun x a' h => e1 x a' h⟩
  refine ⟨fun i => hs i, rx, ⟨αx, fun i k => ηx i k, lx⟩, ?_, ⟨rfl, ?_⟩, ⟨r0, α0, η0, l0⟩, ⟨r1, α1, η1, l1⟩,
    haG, fun n => ⟨(hFn n).1, (hFn n).2.1, (hFn n).2.2.1, (hFn n).2.2.2.1⟩, ?_⟩
  · rw [mul_one] at q2; exact q2
  · have : 1 ≤ Nat.card (FramedDeformation.Omg (n₀ * mC) I.D.pol) * (Nat.card (FramedDeformation.FramedPlace I.D.F I.D.T) + 1) :=
      Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero hO.ne' (Nat.succ_ne_zero _))
    exact Nat.sub_add_cancel this
  · intro γ γ' hγ hγ' h
    exact hFlv γ γ' hγ hγ' fun n => IntermediateField.fixingSubgroup_le (hFn n).2.2.2.2 (h n)

end PatchingBaseLevels
end ChangeOfWeight
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField

set_option linter.unusedVariables false
set_option linter.style.haveILetI false
noncomputable section
namespace NearbyCycles
namespace ComplexConjugationCM₂

theorem complexConjugation_mem_totallyReal {F : Fld} [IsTotallyReal F] {c : G} (hc : AutomorphicRepresentationsGL.IsCx c) : c ∈ Gal F ∧ c * c = 1 := by
  obtain ⟨φ, h⟩ := hc
  exact ⟨mem_Gal.2 fun x hx => φ.injective ((h x).trans (RingHom.congr_fun (InfinitePlace.isReal_mk_iff.1
    (IsTotallyReal.isReal (.mk (φ.comp (algebraMap F Qb))))) ⟨x, hx⟩)), by ext z; exact φ.injective (by simp [h])⟩

theorem complexConjugation_cm_properties {F L : Fld} (hC : PolarisedDeformation.CM F L) {c : G} (hc : AutomorphicRepresentationsGL.IsCx c) :
    AutomorphicRepresentationsGL.IsCx c ∧ c ∈ Gal F ∧ c ∉ Gal L ∧ c * c = 1 ∧ ∀ g ∈ Gal L, c * g * c⁻¹ ∈ Gal L := by
  have := hC.tr.2
  obtain ⟨hcF, hcc⟩ := complexConjugation_mem_totallyReal (F := F) hc
  have hcL : c ∉ Gal L := hC.cx c hc
  have hinv : c⁻¹ = c := inv_eq_of_mul_eq_one_right hcc
  refine ⟨hc, hcF, hcL, hcc, fun g hg => ?_⟩
  have hgF : g ∈ Gal F := IntermediateField.fixingSubgroup_le hC.le hg
  have hcg : c * g ∉ Gal L := fun m => hcL (by simpa using (Gal L).mul_mem m ((Gal L).inv_mem hg))
  rw [hinv]
  exact hC.two (c * g) ((Gal F).mul_mem hcF hgF) c hcF hcg hcL

end ComplexConjugationCM₂
end NearbyCycles

namespace ChangeOfWeight
namespace PatchingBaseLevels
open NearbyCycles.ComplexConjugationCM₂

theorem existsPlaces_of (hD : ChangeOfWeight.T.PlaceDataExists) (hL : ChangeOfWeight.T.PlaceLocalFieldTheory) : ExistsPlaces := by
  unfold ExistsPlaces ForallPatchingInputs
  intro L _ _ n₀ mC l _ ι E I
  letI := I.rk
  have hok := I.top.ok
  haveI : FiniteDimensional ℚ_[l] E := hok.fd
  have hcx : AutomorphicRepresentationsGL.IsCx I.cx := I.zf.isComplexConjugation₈
  refine ⟨complexConjugation_cm_properties hok.cm hcx, ?_⟩
  intro r b j₀ hb hj
  have hLA := b.W.loc
  have hF := hL l E L b.LocalBaseData.m b.W.LA b.W.pa b.W.κa I.D I.cx hok I.top.hL hLA hcx
  obtain ⟨Pd, Cp, Gl, hPd, hjj, hl, hu, hsame, hpi, htU, hex, eq_zero_of_refineMap_eq_zero_of_cocycle⟩ :=
    hD l E L b.O' b.LocalBaseData b.W.LA b.W.pa b.W.κa b.W.D I.D I.cx j₀ (fun P h s => hj P s h) hok I.top.hL hLA hcx
      hb.emb hb.rat hb.sep hb.cls hb.tor hb.cnt hF
  let f : Pd.V → I.D.PlacesAboveResidueChar₂ × Bool := fun v => (⟨Gl.PT v, hl v⟩, Gl.b v)
  have hf : Function.Bijective f := by
    constructor
    · intro v v' e
      have e1 : Gl.PT v = Gl.PT v' := congrArg (fun x => x.1.1) e
      have e2 : Gl.b v = Gl.b v' := congrArg Prod.snd e
      exact (hu (Gl.PT v) (hl v) (Gl.b v)).unique ⟨rfl, rfl⟩ ⟨e1.symm, e2.symm⟩
    · rintro ⟨⟨P, hP⟩, s⟩
      obtain ⟨v, ⟨h1, h2⟩, -⟩ := hu P hP s
      exact ⟨v, by simp only [f, h1, h2]⟩
  refine ⟨Pd, Cp, Gl, Equiv.ofBijective f hf, ?_⟩
  exact
    { ok := fun {_} => hPd
      heV := fun v => ⟨rfl, rfl⟩
      same := hsame
      pi := hpi
      tU := htU
      ex := ⟨hex, eq_zero_of_refineMap_eq_zero_of_cocycle⟩
      jj := hjj }

end PatchingBaseLevels
end ChangeOfWeight
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

set_option linter.unusedVariables false
set_option linter.style.haveILetI false
noncomputable section
namespace ChangeOfWeight
namespace PatchingBaseLevels

theorem existsDegreeShift_holds : ExistsDegreeShift := by
  unfold ExistsDegreeShift ForallPatchingInputs
  intro L _ _ n₀ mC l _ ι E I
  letI := I.rk
  have hm : 0 < n₀ * mC := lt_trans Nat.zero_lt_one I.one_lt
  refine ⟨NearbyCycles.ExistsIntegralHeckeValues.theta_ex hm I.seed fun g hg i j => by
    rw [← (I.blk g hg).1]; exact ((I.D.R' g).toBlocks₁₁ i j).2, ?_⟩
  intro b n₁ θ' dL cc hb hc hθ A wt V _ _ ρC d W hA hanti hwt hlat
  obtain ⟨s, N₁, Kf, 𝓔, Γ, hΓ, h𝓔, hrest⟩ :=
    (I.ds.choose_spec b.cP hc).2 θ' hθ dL cc A wt V ρC d W hA hanti hwt hlat
  refine ⟨s, N₁, Kf, 𝓔, Γ, hΓ, fun h => ?_, h𝓔, ?_⟩
  · have hM : (1 : ℤ) < ((n₀ * mC : ℕ) : ℤ) := by exact_mod_cast I.one_lt
    have hA0 : (0 : ℤ) ≤ (A : ℤ) := Int.natCast_nonneg A
    rcases h𝓔 _ h with h1 | h1 <;> linarith
  · intro n b' hb'
    obtain ⟨bad, hbad⟩ := hrest n b' (b.Y n) hb' (hb.lev n).1
    refine ⟨bad, fun ℓ hℓ hℓb hEll w ix hw hwr hcc hix => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hEll
    exact hbad ℓ hℓ hℓb h1 h2 h3 w ix hw hwr hcc hix

end PatchingBaseLevels
end ChangeOfWeight
end
end
section

open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅)
open IwahoriModel (Rank)
open FramedDeformation (TaylorWilesPrimes GlobalLiftingData OPt BlockMatrix₃)

set_option linter.unusedVariables false
noncomputable section
namespace NearbyCycles
namespace BadPrimeIndexSet

section
variable [Rank] {L : Fld} [NumberField L] [IsCMField L] {l : ℕ} [Fact l.Prime] {E : Cf l} {q : ℕ} {J : LvJ L Rank.r}
  {S : Finset (AdelicSymplecticBasics.Pl L)}

def excludedPrimes (b : ChangeOfWeight.PatchingBaseLevels.BLev E L q J S) (n : ℕ) : Finset ℕ :=
  S.image (fun v => Ideal.absNorm v.asIdeal) ∪ Finset.univ.image fun i => Ideal.absNorm ((b.Y n).w i).asIdeal

theorem exists_index_eq_place {b : ChangeOfWeight.PatchingBaseLevels.BLev E L q J S} {Q : ℕ → TaylorWilesPrimes q} {E₀ : Fld} {n₁ : ℕ → ℕ} (hb : b.Ok Q E₀ n₁)
    (hB : UnitarySimilitudeShimura.Base L E₀) (h1 : 0 < Rank.r) (n : ℕ) {ℓ : ℕ} (hℓ : ℓ.Prime) (hs : MiddleDegreeVanishing.SplitsCompletelyIn L ℓ)
    (hc : ¬ l ^ (b.cP + 1) ∣ ℓ ^ 2 - 1) (hbad : ℓ ∉ excludedPrimes b n) (w : AdelicSymplecticBasics.Pl L) (hw : (ℓ : 𝓞 L) ∈ w.asIdeal) :
    ∃ a, (b.ix n a).1 = w := by
  have hN : Ideal.absNorm w.asIdeal = ℓ := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]; exact (hs w hw).1
  have hS : w ∉ S := fun h => hbad (Finset.mem_union_left _ (Finset.mem_image.2 ⟨w, h, hN⟩))
  have hQ : ∀ i, w ≠ (b.Y n).w i := fun i h =>
    hbad (Finset.mem_union_right _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, by rw [← h, hN]⟩))
  have hE := NormFunctor.CompletelySplitPlaces.splitE_of hB hℓ hs w hw
  obtain ⟨hTw, -⟩ := hb.lev n
  let x : IxS Rank.r S := (⟨w, hS⟩, ⟨0, h1⟩)
  obtain ⟨y, hy⟩ := (hTw.rng x).2 ⟨hE, hQ⟩
  have hcw : ((b.Y n).inj y).1.1 ∈ b.ConjugatePlaceSet E₀ n := by
    rw [hy]; exact Or.inl ⟨hE, by rw [hN]; exact hc⟩
  obtain ⟨a, ha⟩ := hb.all n y hcw
  exact ⟨a, by rw [ha, hy]⟩

end
end BadPrimeIndexSet
end NearbyCycles

namespace ChangeOfWeight
namespace PatchingBaseLevels

theorem exEll_of : ChangeOfWeight.T.EllEx → ChangeOfWeight.T.TransOf → WeilDeligneTheory.Cheb → ExEll := by
  intro hE hT hC L _ _ n₀ mC l _ ι E I
  letI := I.rk
  obtain ⟨dL, cc, σk, hσ, hcc⟩ := NearbyCycles.ExistsTransversal.trans_ex L I.cx
  refine ⟨dL, cc, σk, hσ, hcc, ?_⟩
  intro b n₁ Fn g₀ hb hFn hg₀
  have hMf : ∀ n, FiniteDimensional ℚ (Fn n ⊔ I.K0 ⊔ cyc (l ^ (b.cP + 1)) : Fld) := fun n => by
    haveI := (hFn n).1
    haveI := I.fdK0
    haveI := fd_cyc (pow_pos (Fact.out : l.Prime).pos (b.cP + 1))
    infer_instance
  choose Fn' hFn'f hMle hFn'n using fun n => @CharactersWithLocalConditions.exists_normal (Fn n ⊔ I.K0 ⊔ cyc (l ^ (b.cP + 1))) (hMf n)
  have hFle : ∀ n, Fn n ≤ Fn' n := fun n => le_sup_left.trans (le_sup_left.trans (hMle n))
  have hKle : ∀ n, I.K0 ≤ Fn' n := fun n => le_sup_right.trans (le_sup_left.trans (hMle n))
  have hCle : ∀ n, cyc (l ^ (b.cP + 1)) ≤ Fn' n := fun n => le_sup_right.trans (hMle n)
  have hLle : ∀ n, L ≤ Fn' n := fun n => (hFn n).2.2.1.trans (hFle n)
  refine ⟨Fn', fun n => ⟨hFle n, hFn'f n, IsGaloisOverRat₂.over (hFn'n n) bot_le⟩, ?_⟩
  intro i n bad
  have h1 : 0 < n₀ * mC := lt_trans Nat.zero_lt_one I.one_lt
  obtain ⟨ℓ, hℓ, hbad, hok, w, hinj, hrng, hcc', hk⟩ :=
    hE L dL cc (fun ℓ => ℓ.Prime ∧ IsAuxiliaryPrime₂ l (n₀ * mC) b.cP L I.K0 ℓ) Bool g₀ Fn' σk
      (fun n => {w | ∃ a, (b.ix n a).1 = w}) (fun n => NearbyCycles.BadPrimeIndexSet.excludedPrimes b n)
      (fun i n k => {γ | ∃ h ∈ Gal (Fn' n), γ = σk k * (g₀ i * h) * (σk k)⁻¹}) hC
      (fun i τ => (Subgroup.mem_inf.1 ((hg₀ i).1 τ)).1)
      (fun n => ⟨hFn'f n, IsGaloisOverRat₂.over (hFn'n n) bot_le, hLle n⟩) (fun _ _ _ => rfl)
      (hT L dL cc σk I.cx I.zf.isComplexConjugation₈ hσ hcc)
      (fun i n ℓ P hℓ hP hℓP hF => by
        haveI := hFn'f n
        have sd := NearbyCycles.FrobeniusDecompositionSplit.split_dec (hFn'n n) (hLle n) (hKle n) (hg₀ i).1 hℓ hP hℓP hF
        exact ⟨hℓ, sd.1, NearbyCycles.CyclotomicCharacterFrobeniusBound.cong (hCle n) (hg₀ i).2 hℓ hP hℓP hF, sd.2⟩)
      (fun n ℓ w hok hbad hw => NearbyCycles.BadPrimeIndexSet.exists_index_eq_place hb I.fld.bl.1 h1 n hok.1 hok.2.1
        (by simpa using hok.2.2.1 1 Nat.zero_lt_one h1) hbad w hw) i n bad
  exact ⟨ℓ, hℓ, hbad, hok.2, w, hinj, hrng, hcc', hk⟩

end PatchingBaseLevels
end ChangeOfWeight
end
end
section

open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅)
open IwahoriModel (Rank)
open ReciprocityAssembly.A (hyperspecialSubgroup hyperspecialAtResidueCharLevel)
open FramedDeformation (TaylorWilesPrimes GlobalLiftingData OPt BlockMatrix₃)
open FramedDeformation.GlobalPatchedRing (PatchedRingCoordinates Raw IsUltrafilterLimit IsSequenceInSubgroup)
open ChangeOfWeight.PatchingLocalRings

set_option linter.unusedVariables false
noncomputable section
namespace ChangeOfWeight
namespace PatchingBaseLevels
def ExUnif : Prop := ForallPatchingInputs fun {L} _ _ {n₀ mC l} _ {ι E} I => letI := I.rk
  ∀ (r : ℕ) (b : LocalBaseFunctorData E L I.q I.J I.S r) (j₀ : I.D.T → Bool → Qb →+* Ql l) Pd Cp Gl eV, b.Ok I.ϖ I.iw →
  (∀ (P : I.D.T) s, (l : Zb) ∈ P.1 → PadicHodge.Ind (j₀ P s) P.1) → b.PlacesOverL I.D I.cx j₀ Pd Cp Gl eV →
  ∀ v, ∃ ϖv, SemistableCompatibility.UnifOf (Pd.H v) ϖv ∧ ∀ δ ∈ Pd.T v, Pd.π v δ = δ ϖv
end PatchingBaseLevels
end ChangeOfWeight
end
end
