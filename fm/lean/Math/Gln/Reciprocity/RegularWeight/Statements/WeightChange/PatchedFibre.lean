import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.GlobalData
import Gln.Reciprocity.RegularWeight.Families.SiegelStratum.GeneralLinearDatum
import Gln.Reciprocity.RegularWeight.Families.Patching.FiniteSlopeFunctor
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.EulerLengths
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.AnnihilatorComparison
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.PatchedHeckeAlgebra
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter MvPolynomial
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅)

noncomputable section
namespace ChangeOfWeight
namespace T

def PatchedFibreOccurrence : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (L : Fld) [NumberField L] [IsCMField L] (m q d hA : ℕ)
  [IsLocalRing (PS E hA)] (U : Ultrafilter ℕ) (Λ : AuxiliaryLocalData L l q U) (𝒬 : GlobalLevelData Λ m (GLa L m)) (J : LvJ L m)
  (S : Finset (AdelicSymplecticBasics.Pl L)) (ix : ∀ n, 𝒬.I n → AdelicSymplecticBasics.Pl L × ℕ × Bool) (η : Fin q → PS E hA)
  (Pk : CochainPackage 𝒬 (maximalIdeal (PS E hA)) (GLq L m) (AdelicGLBiSet L m) η (cStd (OE E) q m))
  (𝒢 Δ Tp : Type) [Group 𝒢] [Monoid Δ] [One Tp] (jp : GLa L m →* 𝒢) (P : HeckeMonoidDatum (GLq L m) 𝒢 Tp) (e : P.Δ ≃* Δ)
  (𝔇 : PatchedFunctor (PS E hA) Δ Tp U) (φ : ∀ n, MvPolynomial Tp (𝒬.WeylInvariantLevelRing (maximalIdeal (PS E hA)) n) ≃+* 𝔇.H n) ε
  (W : levelArithmeticSubgroup l J →* Matrix (Fin d) (Fin d) (OE E)) (f : PS E hA →ₐ[OE E] OE E) (V : ProfiniteCoefficientModule (PS E hA) Δ)
  (eV : V.X ≃+ (Fin d → OE E)) (a₀ : (Level.triv (OE E) (levelAwayFromPrime l J)).Act (MvPolynomial (IxS m S) (OE E)))
  (β : ∀ n, MvPolynomial (𝒬.I n ⊕ Fin q × Fin m) (OE E) →+* 𝒬.WeylInvariantLevelRing (maximalIdeal (PS E hA)) n)
  (dn : ∀ n, 𝒬.I n ⊕ Fin q × Fin m → IxS m S),
  FiniteDimensional ℚ_[l] E → 0 < m → (U : Filter ℕ) ≤ atTop → IsHyperspecialOutsideLevel l J S → GeneralLinearGlobalData 𝒬 J ix → GeneralLinearAtP l jp J P →
  IsPatchedFunctor (Y := GLLines L m) Pk.𝒟 P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp e 𝔇 φ ε → IsSys a₀ (sphericalHeckeMultiset m S) → (∀ D ≥ m ^ 2 * Module.finrank ℚ L,
    FinAt E (arithmeticSubgroupEmbedding l J) W (levelAwayFromPrime l J) D) →
  (∀ a, f (η a) = 0) → (∀ x v, eV (x • v) = f x • eV v) → (∀ i, V.F i = maximalIdeal (PS E hA) ^ i • ⊤) →
  (∀ (γ : levelArithmeticSubgroup l J) (h : jp (rationalToAdelicGL₅ L m γ) ∈ P.Δ) x, eV (V.act (e ⟨_, h⟩) x) = (W γ).mulVec (eV x)) →
  (∀ n, (∀ o, InvariantRing.val _ _ (β n (C o)) = 𝒬.o _ n (algebraMap (OE E) (PS E hA) o)) ∧
    (∀ a, β n (X (Sum.inl a)) = 𝒬.tW _ n (X a) ∧
      ix n a = ((dn n (Sum.inl a)).1.1, (dn n (Sum.inl a)).2.val + 1, true)) ∧
    ∀ v : Fin q × Fin m, 𝒬.IsElementarySymmetricInvariant _ n v.1 (v.2.val + 1) (β n (X (Sum.inr v))) ∧
      (dn n (Sum.inr v)).1.1 = Λ.w n v.1 ∧ (dn n (Sum.inr v)).2 = v.2) →
  let up : (∀ n, 𝒬.WeylInvariantLevelRing (maximalIdeal (PS E hA)) n) → ∀ n, 𝔇.H n := fun r n => φ n (C (r n))
  (∀ j (b : ∀ n, MvPolynomial (𝒬.I n ⊕ Fin q × Fin m) (OE E)),
    (∀ r, ∀ᶠ n in (U : Filter ℕ), AnnihilatesLatticeCohomology a₀ (arithmeticSubgroupEmbedding l J) W (IntegersModMaximalPow E r) j (rename (dn n) (b n))) →
    up (fun n => β n (b n)) ∈ (𝔇.PatchedCohomologyLimit V j).annihilator) ∧
  (∃ N : ℕ, ∀ j (b : ∀ n, MvPolynomial (𝒬.I n ⊕ Fin q × Fin m) (OE E)),
    up (fun n => β n (b n)) ∈ (𝔇.PatchedCohomologyLimit V j).annihilator → ∀ r, ∀ᶠ n in (U : Filter ℕ),
      AnnihilatesLatticeCohomology a₀ (arithmeticSubgroupEmbedding l J) W (IntegersModMaximalPow E r) j ((l : MvPolynomial (IxS m S) (OE E)) ^ N * rename (dn n) (b n))) ∧
  (∀ j, (𝔇.PatchedCohomologyLimit V j).annihilator = (ChangeOfWeight.Pk.klSub0 𝔇 V j).annihilator) ∧
  ∀ r : ∀ n, 𝒬.WeylInvariantLevelRing (maximalIdeal (PS E hA)) n, ∃ (b : ∀ n, MvPolynomial (𝒬.I n ⊕ Fin q × Fin m) (OE E)),
    ∀ j, up (fun n => r n - β n (b n)) ∈ (𝔇.PatchedCohomologyLimit V j).annihilator
end T
end ChangeOfWeight
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅)

noncomputable section
namespace ChangeOfWeight
namespace T

def TorHs : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (L : Fld) [NumberField L] [IsCMField L] (m q d D hA s N₁ : ℕ)
  [IsLocalRing (PS E hA)] (U : Ultrafilter ℕ) (Λ : AuxiliaryLocalData L l q U) (𝒬 : GlobalLevelData Λ m (GLa L m)) (J : LvJ L m)
  (S : Finset (AdelicSymplecticBasics.Pl L)) (ix : ∀ n, 𝒬.I n → AdelicSymplecticBasics.Pl L × ℕ × Bool) (η : Fin q → PS E hA)
  (Pk : CochainPackage 𝒬 (maximalIdeal (PS E hA)) (GLq L m) (AdelicGLBiSet L m) η (cStd (OE E) q m))
  (𝒢 : Type) [Group 𝒢] (jp : GLa L m →* 𝒢) (P : HeckeMonoidDatum (GLq L m) 𝒢 Unit) (𝔇 : PatchedFunctor (PS E hA) P.Δ Unit U)
  (φ : ∀ n, MvPolynomial Unit (𝒬.WeylInvariantLevelRing (maximalIdeal (PS E hA)) n) ≃+* 𝔇.H n) ε
  (Y : ∀ n, TaylorWilesLevelData E L m q n (GLa L m) (levelAwayFromPrime l J) (sphericalHeckeMultiset m S)) (Q : ℕ → FramedDeformation.TaylorWilesPrimes q) (Iw : Set (AdelicSymplecticBasics.Pl L))
  (ιx : ∀ n, (Y n).I → 𝒬.I n) (W : levelArithmeticSubgroup l J →* Matrix (Fin d) (Fin d) (OE E)) (B : Type) [CommRing B]
  [Algebra (PS E hA) B] (V : ProfiniteCoefficientModule (PS E hA) P.Δ) (eV : V.X ≃ₗ[PS E hA] (Fin d → B)) (b : ℕ → ℕ)
  (g : ∀ n, MvPolynomial (Y n).I (OE E)) (𝔍 : ∀ n, Fin (s + 1) → Ideal (Y n).T₁)
  (σ : PS E (q * 1) →ₐ[OE E] PS E hA) (β : ∀ n, (Y n).PP →+* 𝒬.WeylInvariantLevelRing (maximalIdeal (PS E hA)) n)
  (z' : (∀ n, 𝔇.H n) →+* Ql l),
  FiniteDimensional ℚ_[l] E → 0 < m → IsHyperspecialOutsideLevel l J S → GeneralLinearGlobalData 𝒬 J ix → GeneralLinearAtP l jp J P →
  IsPatchedFunctor (Y := GLLines L m) Pk.𝒟 P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp (MulEquiv.refl _) 𝔇 φ ε → 𝔇.I = maximalIdeal (PS E hA) →
  Function.Surjective (algebraMap (PS E hA) B) → (∀ i, V.F i = maximalIdeal (PS E hA) ^ i • ⊤) →
  (∀ (γ : levelArithmeticSubgroup l J) (h : jp (rationalToAdelicGL₅ L m γ) ∈ P.Δ) x,
    eV (V.act ⟨_, h⟩ x) = ((W γ).map ((algebraMap (PS E hA) B).comp (algebraMap (OE E) (PS E hA)))).mulVec (eV x)) →
  (∀ j, D < j → ((Pk.ℰ.tw P V).cy (Y := GLLines L m) IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp).KillsCohomology₂ U j 1) →
  (∀ i, σ (etaVariable E i) = η i) →
  (∀ n, TwOf (Y n) (Q n) Iw ∧ (Y n).w = Λ.w n ∧ HEq (Y n).ϖ (Λ.π n) ∧ HEq (Y n).u (Λ.u n) ∧
    (∀ a, ix n (ιx n a) = (((Y n).inj a).1.1, ((Y n).inj a).2.val + 1, true)) ∧
    (∀ x, InvariantRing.val _ _ (β n (MvPolynomial.C x)) = 𝒬.o _ n (σ x)) ∧
    (∀ a, InvariantRing.val _ _ (β n (MvPolynomial.X (Sum.inl a))) = 𝒬.op _ n (ιx n a)) ∧
    (∀ v : Fin q × Fin m, 𝒬.IsElementarySymmetricInvariant _ n v.1 (v.2.val + 1) (β n (MvPolynomial.X (Sum.inr v)))) ∧
    FinAt E (arithmeticSubgroupEmbedding l J) W ((Y n).D.lev (IwahoriPowerSubgroupPi (Y n).w m (l ^ n))) D ∧
    ∀ f ∈ (Ideal.span {MvPolynomial.rename Sum.inl (g n)} * ∏ i, 𝔍 n i) ^ N₁, ∀ j,
      AnnihilatesLatticeCohomology (Y n).a₁ (arithmeticSubgroupEmbedding l J) W (IntegersModPrimePow E (b n)) j f) →
  Filter.Tendsto b (U : Filter ℕ) Filter.atTop → 𝔇.PatchedCohomologyAnnihilator₂ V ≤ RingHom.ker z' →
  (∀ o : OE E, z' (fun n => 𝔇.s n (algebraMap (OE E) (PS E hA) o)) = o) →
  let z : (∀ n, (Y n).PP) →+* Ql l := z'.comp (RingHom.pi fun n =>
    (((φ n).toRingHom.comp MvPolynomial.C).comp (β n)).comp (Pi.evalRingHom _ n))
  z (fun n => (Y n).up (g n)) ≠ 0 →
  (∀ f, (∀ᶠ n in (U : Filter ℕ), f n = 0) → z f = 0) ∧ ∃ i, TorPt Y U (fun n => 𝔍 n i) z
end T
end ChangeOfWeight
end
end
