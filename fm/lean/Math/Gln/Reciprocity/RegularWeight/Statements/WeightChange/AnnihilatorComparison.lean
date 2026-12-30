import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.GlobalData

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField
open AdelicSymplecticBasics (Pl)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅)

noncomputable section
namespace ChangeOfWeight
namespace T

def ShapiroGhostComparison : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (L : Fld) [NumberField L] [IsCMField L] (m q d D : ℕ)
  (U : Ultrafilter ℕ) (Λ : AuxiliaryLocalData L l q U) (𝒬 : GlobalLevelData Λ m (GLa L m)) (J : LvJ L m) (S : Finset (AdelicSymplecticBasics.Pl L))
  (ix : ∀ n, 𝒬.I n → AdelicSymplecticBasics.Pl L × ℕ × Bool) (A B : Type) [CommRing A] [CommRing B] [Algebra (OE E) A] [Algebra A B]
  (I : Ideal A) (𝒞 : PrimeToPFunctor A (GLq L m) U (𝒬.R I)) e (𝒢 σ : Type) [Group 𝒢] (jp : GLa L m →* 𝒢)
  (P : HeckeMonoidDatum (GLq L m) 𝒢 σ) (Y : ∀ n, TaylorWilesLevelData E L m q n (GLa L m) (levelAwayFromPrime l J) (sphericalHeckeMultiset m S)) (Q : ℕ → FramedDeformation.TaylorWilesPrimes q)
  (Iw : Set (AdelicSymplecticBasics.Pl L)) (ιx : ∀ n, (Y n).I → 𝒬.I n) (W : levelArithmeticSubgroup l J →* Matrix (Fin d) (Fin d) (OE E))
  (V : ProfiniteCoefficientModule A P.Δ) (eV : V.X ≃ₗ[A] (Fin d → B)) (ψ : ∀ n, (Y n).T₁ →+* 𝒬.R I n) (b : ℕ → ℕ)
  (𝔞 : ∀ n, Ideal (Y n).T₁),
  FiniteDimensional ℚ_[l] E → IsHyperspecialOutsideLevel l J S → GeneralLinearGlobalData 𝒬 J ix → IsC 𝒬 I (GLq L m) (AdelicGLBiSet L m) 𝒞 e → GeneralLinearAtP l jp J P →
  (l : A) ∈ I → (∀ i, V.F i = I ^ i • ⊤) →
  (∀ (γ : levelArithmeticSubgroup l J) (h : jp (rationalToAdelicGL₅ L m γ) ∈ P.Δ) x,
    eV (V.act ⟨_, h⟩ x) = ((W γ).map ((algebraMap A B).comp (algebraMap (OE E) A))).mulVec (eV x)) →
  (∀ n, TwOf (Y n) (Q n) Iw ∧ (Y n).w = Λ.w n ∧ HEq (Y n).ϖ (Λ.π n) ∧ HEq (Y n).u (Λ.u n) ∧
    (∀ a, ix n (ιx n a) = (((Y n).inj a).1.1, ((Y n).inj a).2.val + 1, true)) ∧
    (∀ o, ψ n (MvPolynomial.C o) = 𝒬.o I n (algebraMap (OE E) A o)) ∧
    (∀ a, ψ n (MvPolynomial.X (Sum.inl a)) = 𝒬.op I n (ιx n a)) ∧
    (∀ z, ψ n (MvPolynomial.X (Sum.inr (Sum.inl z))) = 𝒬.δ I n z) ∧
    (∀ z : Fin q × Fin m, ψ n (MvPolynomial.X (Sum.inr (Sum.inr z))) =
      ∏ i ∈ TameTaylorWilesSystems.firstS m (z.2.val + 1), (𝒬.t I n (z.1, i) : 𝒬.R I n)) ∧
    FinAt E (arithmeticSubgroupEmbedding l J) W ((Y n).D.lev (IwahoriPowerSubgroupPi (Y n).w m (l ^ n))) D ∧
    ∀ f ∈ 𝔞 n, ∀ j, AnnihilatesLatticeCohomology (Y n).a₁ (arithmeticSubgroupEmbedding l J) W (IntegersModPrimePow E (b n)) j f) →
  Filter.Tendsto b (U : Filter ℕ) Filter.atTop →
  ∀ x : ∀ n, MvPolynomial σ (𝒬.R I n),
    (∀ n, x n ∈ ((𝔞 n).map ((MvPolynomial.C : 𝒬.R I n →+* MvPolynomial σ (𝒬.R I n)).comp (ψ n))) ^ (D + 1)) →
    ∀ j, ((𝒞.tw P V).cy (Y := GLLines L m) IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp).KillsCohomology₂ U j x
end T
end ChangeOfWeight
