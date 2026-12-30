import Gln.Reciprocity.RegularWeight.HeckeAlgebras.PatchedCohomology.TwistedLatticeFiltration
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.InducedModules.LevelChangedAtSplitPlaces
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.NormFunctor.ComparisonLemmas
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.PatchedCohomology.DiagonalUnitDecomposition
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Annihilators.QuotientOfProduct
import Gln.Reciprocity.RegularWeight.Families.CoefficientRings.SemilinearMaps
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter MvPolynomial ChangeOfWeight
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅)

noncomputable section
namespace IntegralDuality
namespace LevelLemmaSplit

def trRes {A Δ Δ' : Type} [CommRing A] [Monoid Δ] [Monoid Δ'] (e : Δ' →* Δ) (V : ProfiniteCoefficientModule A Δ) (k : ℕ) :
    FiniteCoefficientModule.Hom (restrictFiniteModule₂ e (V.q (k + 1))) (restrictFiniteModule₂ e (V.q k)) := ⟨(V.tr k).1, fun δ w => (V.tr k).2 _ w⟩

def InducedLevelLemma : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (L : Fld) [NumberField L] [IsCMField L] (m q d hA : ℕ)
  [IsLocalRing (PS E hA)] (U : Ultrafilter ℕ) (Λ : AuxiliaryLocalData L l q U) (𝒬 : GlobalLevelData Λ m (GLa L m)) (J : LvJ L m)
  (S : Finset (AdelicSymplecticBasics.Pl L)) (ix : ∀ n, 𝒬.I n → AdelicSymplecticBasics.Pl L × ℕ × Bool) (η : Fin q → PS E hA)
  (Pk : CochainPackage 𝒬 (maximalIdeal (PS E hA)) (GLq L m) (AdelicGLBiSet L m) η (cStd (OE E) q m))
  (𝒢 Δ Tp : Type) [Group 𝒢] [Monoid Δ] [One Tp] (jp : GLa L m →* 𝒢) (P : HeckeMonoidDatum (GLq L m) 𝒢 Tp) (e : P.Δ ≃* Δ)
  (W : levelArithmeticSubgroup l J →* Matrix (Fin d) (Fin d) (OE E)) (f : PS E hA →ₐ[OE E] OE E) (V : ProfiniteCoefficientModule (PS E hA) Δ)
  (eV : V.X ≃+ (Fin d → OE E)) (a₀ : (Level.triv (OE E) (levelAwayFromPrime l J)).Act (MvPolynomial (IxS m S) (OE E)))
  (β : ∀ n, MvPolynomial (𝒬.I n ⊕ Fin q × Fin m) (OE E) →+* 𝒬.WeylInvariantLevelRing (maximalIdeal (PS E hA)) n)
  (dn : ∀ n, 𝒬.I n ⊕ Fin q × Fin m → IxS m S),
  FiniteDimensional ℚ_[l] E → 0 < m → (U : Filter ℕ) ≤ atTop → IsHyperspecialOutsideLevel l J S → GeneralLinearGlobalData 𝒬 J ix → GeneralLinearAtP l jp J P →
  IsSys a₀ (sphericalHeckeMultiset m S) → (∀ D ≥ m ^ 2 * Module.finrank ℚ L, FinAt E (arithmeticSubgroupEmbedding l J) W (levelAwayFromPrime l J) D) →
  (∀ a, f (η a) = 0) → (∀ x v, eV (x • v) = f x • eV v) → (∀ i, V.F i = maximalIdeal (PS E hA) ^ i • ⊤) →
  (∀ (γ : levelArithmeticSubgroup l J) (h : jp (rationalToAdelicGL₅ L m γ) ∈ P.Δ) x, eV (V.act (e ⟨_, h⟩) x) = (W γ).mulVec (eV x)) →
  (∀ n, (∀ o, InvariantRing.val _ _ (β n (C o)) = 𝒬.o _ n (algebraMap (OE E) (PS E hA) o)) ∧
    (∀ a, β n (X (Sum.inl a)) = 𝒬.tW _ n (X a) ∧
      ix n a = ((dn n (Sum.inl a)).1.1, (dn n (Sum.inl a)).2.val + 1, true)) ∧
    ∀ v : Fin q × Fin m, 𝒬.IsElementarySymmetricInvariant _ n v.1 (v.2.val + 1) (β n (X (Sum.inr v))) ∧
      (dn n (Sum.inr v)).1.1 = Λ.w n v.1 ∧ (dn n (Sum.inr v)).2 = v.2) →
  ∀ n, ∃ Ψ : ∀ k j : ℕ, ComplexCohomology (cyC (IntegralDuality.InvariantDownwardFamily.all : IntegralDuality.InvariantDownwardFamily (GLq L m) (GLLines L m)) IntegralDuality.InvariantDownwardFamily.emp
      (indRep P (Pk.𝒟.F n) (restrictFiniteModule₂ e.toMonoidHom (V.q k)))) j →+ AutomorphicCohomology.coefficientCohomology a₀ (latticeRepBaseChange W (IntegersModMaximalPow E k)) (arithmeticSubgroupEmbedding l J) j,
    ∀ k, k ≤ Λ.κ n → k ≤ n → ∀ j, Function.Bijective (Ψ k j) ∧
      (∀ b y, Ψ k j ((C (β n b) : MvPolynomial Tp (𝒬.WeylInvariantLevelRing (maximalIdeal (PS E hA)) n)) • y) = rename (dn n) b • Ψ k j y) ∧
      (k + 1 ≤ Λ.κ n → k + 1 ≤ n → ∀ y,
        Ψ k j (hm (coefficientChangeMap IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp (indMap P (Pk.𝒟.F n) (trRes e.toMonoidHom V k))) j y) =
          (TwistedLatticeFiltration.cohomologyReductionSucc a₀ (arithmeticSubgroupEmbedding l J) W k j).hom (Ψ (k + 1) j y))

def QuotientIsFreeTruncated : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (d hA : ℕ) [IsLocalRing (PS E hA)] (Δ : Type) [Monoid Δ]
  (f : PS E hA →ₐ[OE E] OE E) (V : ProfiniteCoefficientModule (PS E hA) Δ) (eV : V.X ≃+ (Fin d → OE E)), FiniteDimensional ℚ_[l] E →
  (∀ x v, eV (x • v) = f x • eV v) → (∀ i, V.F i = maximalIdeal (PS E hA) ^ i • ⊤) →
  ∀ k, ∃ t : (V.q k).X ≃+ (Fin d → IntegersModMaximalPow E k),
    ∀ v : V.X, t (Submodule.Quotient.mk v) = fun i => Ideal.Quotient.mk (DerivedPatching.maximalIdealExtension₂ E (OE E) ^ k) (eV v i)

def OperatorActsAsMultiset : Prop := ∀ {F : Type} [Field F] [NumberField F] {l q : ℕ} [Fact l.Prime] {U : Ultrafilter ℕ} (Λ : AuxiliaryLocalData F l q U)
  (m : ℕ) {ℋ : Type} [Group ℋ] (𝒬 : GlobalLevelData Λ m ℋ) {A : Type} [CommRing A] (J : Ideal A) (Γ Z : Type) [Group Γ]
  [MulAction ℋ Z] [MulAction Γ Z] {O : Type} [CommRing O] [Algebra O A] {h : ℕ} (η : Fin h → A)
  (c : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m) (Pk : CochainPackage 𝒬 J Γ Z η c) (n : ℕ) (X : ModuleCat.{0} A), 0 < m → Finite X →
  (∀ a (v : X), η a • v = 0) → (∀ v : CoefficientReduction Λ J n X, (l ^ n) • v = 0) →
  (∀ (i : 𝒬.I n) (v : ((Pk.𝒟.F n).obj X).V) (z : Z),
    Pk.g n X (𝒬.tW J n (MvPolynomial.X i) • v) z = ((𝒬.X n i).map fun y => Pk.g n X v (y⁻¹ • z)).sum) ∧
  ∀ (r : 𝒬.WeylInvariantLevelRing J n) (x : A), InvariantRing.val _ _ r = 𝒬.o J n x → ∀ (v : ((Pk.𝒟.F n).obj X).V) (z : Z),
    Pk.g n X (r • v) z = Ideal.Quotient.mk (J ^ Λ.κ n) x • Pk.g n X v z

def HcNat : Prop := ∀ (T Γ Y : Type) [CommRing T] [Group Γ] [MulAction Γ Y] [Nonempty Y] (j : ℕ),
  ∃ G : ∀ N : _root_.Rep.{0} T Γ, ComplexCohomology (cyC (IntegralDuality.InvariantDownwardFamily.all : IntegralDuality.InvariantDownwardFamily Γ Y) IntegralDuality.InvariantDownwardFamily.emp N) j ≃ₗ[T] groupCohomology N j,
    ∀ (N N' : _root_.Rep.{0} T Γ) (u : N ⟶ N') y,
      G N' (hm (coefficientChangeMap IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp u) j y) = ((groupCohomology.functor T Γ j).map u).hom (G N y)

def ShNat : Prop := ∀ (Λ T T' Γ 𝒢 M₁ M₂ : Type) [CommRing Λ] [CommRing T] [Algebra Λ T] [CommRing T'] [Algebra Λ T']
  [Group Γ] [Group 𝒢] [AddCommGroup M₁] [Module Λ M₁] [AddCommGroup M₂] [Module Λ M₂] (Kp : Subgroup 𝒢)
  (Γ' : Subgroup Γ) (ι : Γ →* 𝒢) (e : 𝒢 →* 𝒢) (𝓜₁ 𝓜₂ : _root_.Rep.{0} T Γ) (ev₁ : 𝓜₁.V →+ (𝒢 → M₁))
  (ev₂ : 𝓜₂.V →+ (𝒢 → M₂)) (a : (Level.triv Λ Kp).Act T') (ρ₁ : Representation Λ Γ' M₁)
  (ρ₂ : Representation Λ Γ' M₂) (u : 𝓜₁ ⟶ 𝓜₂) (φ : M₁ →ₗ[Λ] M₂) (hφ : ∀ γ x, φ (ρ₁ γ x) = ρ₂ γ (φ x))
  (b₁ : 𝓜₁.V →+ ArithmeticGroupCohomology.Fn a M₁) (b₂ : 𝓜₂.V →+ ArithmeticGroupCohomology.Fn a M₂) (j : ℕ)
  (β₁ : groupCohomology 𝓜₁ j →+ AutomorphicCohomology.coefficientCohomology a ρ₁ (ι.comp Γ'.subtype) j)
  (β₂ : groupCohomology 𝓜₂ j →+ AutomorphicCohomology.coefficientCohomology a ρ₂ (ι.comp Γ'.subtype) j),
  (∀ x g, (b₁ x).val g = ev₁ x ((e g)⁻¹ * g)) → (∀ x g, (b₂ x).val g = ev₂ x ((e g)⁻¹ * g)) →
  (∀ x g, ev₂ (u.hom x) g = φ (ev₁ x g)) →
  ArithmeticGroupCohomology.Induces Γ'.subtype 𝓜₁ (AutomorphicCohomology.coefficientModule a ρ₁ (ι.comp Γ'.subtype)) b₁ j β₁ →
  ArithmeticGroupCohomology.Induces Γ'.subtype 𝓜₂ (AutomorphicCohomology.coefficientModule a ρ₂ (ι.comp Γ'.subtype)) b₂ j β₂ →
  ∀ y, β₂ (((groupCohomology.functor T Γ j).map u).hom y) =
    ((groupCohomology.functor T' Γ' j).map (PrimePowerCoefficientShortExact.fnHom a (ι.comp Γ'.subtype) ρ₁ ρ₂ φ hφ)).hom (β₁ y)

def SphericalDoubleCosetList : Prop := ∀ (L : Fld) [NumberField L] [IsCMField L] (m l q : ℕ) (U : Ultrafilter ℕ) (Λ : AuxiliaryLocalData L l q U)
  (𝒬 : GlobalLevelData Λ m (GLa L m)) (J : LvJ L m) (ix : ∀ n, 𝒬.I n → AdelicSymplecticBasics.Pl L × ℕ × Bool), GeneralLinearGlobalData 𝒬 J ix →
  ∀ n i k, (𝒬.D n).IsDoubleCosetList (MaximalCompactAtQ (Λ.w n) m) (piQ (Λ.π n) i (TameTaylorWilesSystems.firstS m k)) (sphX m (Λ.w n i) k)

end LevelLemmaSplit
end IntegralDuality
end
end
section

open ChangeOfWeight CategoryTheory Classicality NormFunctor
open scoped Classical

noncomputable section
namespace IntegralDuality
namespace InvariantAlgebraAction

variable {F : Type} [Field F] [NumberField F] {l q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {m : ℕ} {ℋ : Type}
  [Group ℋ] {𝒬 : GlobalLevelData Λ m ℋ} {A : Type} [CommRing A] {J : Ideal A} {O : Type} [CommRing O] [Algebra O A] {Γ Z : Type}
  [Group Γ] [MulAction ℋ Z] [MulAction Γ Z] {h : ℕ} {η : Fin h → A} {c : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m}

theorem w_alg (n : ℕ) (σ : NormFunctor.WQ q m) (t : 𝒬.T J n) :
    σ • (algebraMap (𝒬.T J n) (𝒬.R J n) t) = algebraMap (𝒬.T J n) (𝒬.R J n) t :=
  NormFunctor.DiamondLaurentRing.smul_alg (NormFunctor.WQ q m) σ t

theorem g_smul (Pk : CochainPackage 𝒬 J Γ Z η c) (n : ℕ) (X : ModuleCat.{0} A) (hX : Finite X) (hη : ∀ a (v : X), η a • v = 0)
    (r : 𝒬.WeylInvariantLevelRing J n) (t : 𝒬.T J n) (hr : InvariantRing.val _ _ r = algebraMap (𝒬.T J n) (𝒬.R J n) t)
    (v : ((Pk.𝒟.F n).obj X).V) : ∃ x, ∀ Y : Finset (GQ (Λ.w n) m),
      (∀ k ∈ MaximalCompactAtQ (Λ.w n) m, ∃! y, y ∈ Y ∧ y⁻¹ * k ∈ IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)) → (∀ y ∈ Y, y ∈ MaximalCompactAtQ (Λ.w n) m) →
      ∀ z, Pk.g n X v z = ∑ y ∈ Y, Pk.e n X x (((𝒬.D n).j y)⁻¹ • z) ∧
        Pk.g n X (r • v) z = ∑ y ∈ Y, Pk.e n X (algebraMap (𝒬.T J n) (𝒬.R J n) t • x) (((𝒬.D n).j y)⁻¹ • z) := by
  obtain ⟨x, hx, hg⟩ := IntegralDuality.CosetRepresentativeAction.g_rep Pk n X hX hη v
  refine ⟨x, fun Y h1 h2 z => ⟨hg Y h1 h2 z, Pk.g_val n X hX hη _ _ Y h1 h2 ?_ z⟩⟩
  rw [Pk.hD.lin, hx, hr, Finset.smul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [NormFunctor.InjectiveEmbeddingTransfer.clsSmul, Pk.hD.s_smul, w_alg]

theorem e_const (Pk : CochainPackage 𝒬 J Γ Z η c) (n : ℕ) (X : ModuleCat.{0} A) (a : A) (x : ((Pk.𝒞.F n).obj X).V) (z : Z) :
    Pk.e n X (algebraMap (𝒬.T J n) (𝒬.R J n) (MvPolynomial.C (Ideal.Quotient.mk _ a)) • x) z =
      Ideal.Quotient.mk (J ^ Λ.κ n) a • Pk.e n X x z := by
  have h1 := Pk.𝒞.smul n X a x
  rw [Pk.hC.s n] at h1
  have h2 : algebraMap (𝒬.T J n) (𝒬.R J n) (MvPolynomial.C (Ideal.Quotient.mk _ a)) • x =
      ((Pk.𝒞.F n).map (ModuleCat.ofHom (a • LinearMap.id : X →ₗ[A] X))).hom x := h1.symm
  rw [h2, Pk.hC.nat]
  obtain ⟨w, hw⟩ := Submodule.Quotient.mk_surjective _ (Pk.e n X x z)
  rw [← hw]
  rfl

end InvariantAlgebraAction
end IntegralDuality
end
end
section

open ChangeOfWeight CategoryTheory Classicality NormFunctor

noncomputable section
namespace IntegralDuality

theorem operatorActsAsMultiset_holds : IntegralDuality.LevelLemmaSplit.OperatorActsAsMultiset := by
  intro F _ _ l q _ U Λ m ℋ _ 𝒬 A _ J Γ Z _ _ _ O _ _ h η c Pk n X hm hX hη hl
  obtain ⟨Y, hY1, hY2⟩ := IntegralDuality.CosetRepresentativeAction.exists_iwahoriPower_coset_representatives (Λ.w n) m (l ^ n)
  refine ⟨fun i v z => ?_, fun r x hr v z => ?_⟩
  · obtain ⟨x, hg⟩ := InvariantAlgebraAction.g_smul Pk n X hX hη (𝒬.tW J n (MvPolynomial.X i)) (MvPolynomial.X i) rfl v
    rw [(hg Y hY1 hY2 z).2]
    have e1 : ((𝒬.X n i).map fun y => Pk.g n X v (y⁻¹ • z)) =
        (𝒬.X n i).map fun y => ∑ k ∈ Y, Pk.e n X x (((𝒬.D n).j k)⁻¹ • y⁻¹ • z) :=
      Multiset.map_congr rfl fun y _ => (hg Y hY1 hY2 _).1
    rw [e1]
    refine Eq.trans ?_ (Multiset.sum_map_sum_map (𝒬.X n i) Y.val
      (f := fun y k => Pk.e n X x (((𝒬.D n).j k)⁻¹ • y⁻¹ • z))).symm
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show algebraMap (𝒬.T J n) (𝒬.R J n) (MvPolynomial.X i) = 𝒬.op J n i from rfl, Pk.hC.operatorDatum]
    congr 1
    refine Multiset.map_congr rfl fun y hy => ?_
    rw [smul_smul, smul_smul, ← mul_inv_rev, ← mul_inv_rev, ((𝒬.D n).cm y k (𝒬.away n i y hy)).eq]
  · obtain ⟨x', hg⟩ := InvariantAlgebraAction.g_smul Pk n X hX hη r (MvPolynomial.C (Ideal.Quotient.mk _ x)) hr v
    rw [(hg Y hY1 hY2 z).2, (hg Y hY1 hY2 z).1, Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ => InvariantAlgebraAction.e_const Pk n X x x' _

end IntegralDuality

end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter MvPolynomial ChangeOfWeight
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅)

noncomputable section
namespace IntegralDuality
namespace PatchedLimitStatements

def OlI : Prop := TwistedLatticeFiltration.OcS → ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (L : Fld) [NumberField L] [IsCMField L] (m q d hA : ℕ)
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
  ∀ j (b : ∀ n, MvPolynomial (𝒬.I n ⊕ Fin q × Fin m) (OE E)),
    (∀ r, ∀ᶠ n in (U : Filter ℕ), AnnihilatesLatticeCohomology a₀ (arithmeticSubgroupEmbedding l J) W (IntegersModMaximalPow E r) j (rename (dn n) (b n))) →
    up (fun n => β n (b n)) ∈ (𝔇.PatchedCohomologyLimit V j).annihilator

def LimitAnnihilatorsKillBase : Prop := TwistedLatticeFiltration.OcS → TwistedLatticeFiltration.LatticeTorsionUniformBound → ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (L : Fld) [NumberField L] [IsCMField L] (m q d hA : ℕ)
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
  ∃ N : ℕ, ∀ j (b : ∀ n, MvPolynomial (𝒬.I n ⊕ Fin q × Fin m) (OE E)),
    up (fun n => β n (b n)) ∈ (𝔇.PatchedCohomologyLimit V j).annihilator → ∀ r, ∀ᶠ n in (U : Filter ℕ),
      AnnihilatesLatticeCohomology a₀ (arithmeticSubgroupEmbedding l J) W (IntegersModMaximalPow E r) j ((l : MvPolynomial (IxS m S) (OE E)) ^ N * rename (dn n) (b n))

def InvariantsActOnLimit : Prop := TwistedLatticeFiltration.OcS → TwistedLatticeFiltration.OcF → ChangeOfWeight.T.OpGen → ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (L : Fld) [NumberField L] [IsCMField L] (m q d hA : ℕ)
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
  ∀ r : ∀ n, 𝒬.WeylInvariantLevelRing (maximalIdeal (PS E hA)) n, ∃ (b : ∀ n, MvPolynomial (𝒬.I n ⊕ Fin q × Fin m) (OE E)),
    ∀ j, up (fun n => r n - β n (b n)) ∈ (𝔇.PatchedCohomologyLimit V j).annihilator

end PatchedLimitStatements
end IntegralDuality
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter MvPolynomial ChangeOfWeight
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅)

noncomputable section
namespace IntegralDuality
namespace PatchedLimitAssembly

theorem olI : PatchedLimitStatements.OlI := by
  intro hS l _ E L _ _ m q d hA _ U Λ 𝒬 J S ix η Pk 𝒢 Δ Tp _ _ _ jp P e 𝔇 φ ε W f V eV a₀ β dn h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 up j b hb
  choose Θ hΘ using hS l E L m q d hA U Λ 𝒬 J S ix η Pk 𝒢 Δ Tp jp P e 𝔇 φ ε W f V eV a₀ β dn h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  rw [Submodule.mem_annihilator]
  intro x _
  funext k
  obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (x k)
  rw [Pi.smul_apply, Pi.zero_apply, ← hy, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  change ∀ᶠ n in (U : Filter ℕ), _ = 0
  filter_upwards [hb k, Λ.lim (eventually_ge_atTop k), h3 (eventually_ge_atTop k)] with n hK hk1 hk2
  obtain ⟨hbij, hsm, -⟩ := hΘ n k hk1 hk2 j
  apply hbij.1
  rw [map_zero]
  exact (hsm (b n) (y n)).trans (hK _)

theorem limit_occurrence_of_invariantsActOnLimit (hI : PatchedLimitStatements.OlI) (hII : PatchedLimitStatements.LimitAnnihilatorsKillBase) (hIV : PatchedLimitStatements.InvariantsActOnLimit) : TwistedLatticeFiltration.OcL := by
  intro hS hT hF hG l _ E L _ _ m q d hA _ U Λ 𝒬 J S ix η Pk 𝒢 Δ Tp _ _ _ jp P e 𝔇 φ ε W f V eV a₀ β dn h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  exact ⟨hI hS l E L m q d hA U Λ 𝒬 J S ix η Pk 𝒢 Δ Tp jp P e 𝔇 φ ε W f V eV a₀ β dn h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14, hII hS hT l E L m q d hA U Λ 𝒬 J S ix η Pk 𝒢 Δ Tp jp P e 𝔇 φ ε W f V eV a₀ β dn h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14, fun j => LimitAnnihilatorEquality.ann_eq 𝔇 V j,
    hIV hS hF hG l E L m q d hA U Λ 𝒬 J S ix η Pk 𝒢 Δ Tp jp P e 𝔇 φ ε W f V eV a₀ β dn h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14⟩

end PatchedLimitAssembly
end IntegralDuality
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing CategoryTheory
open ArithmeticGroupCohomology (Level)

noncomputable section
namespace IntegralDuality
namespace ReductionCompatibility

section
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {Γ : Type} [Group Γ] {d : ℕ}
variable {𝒢 T : Type} [CommRing T] [Algebra (OE E) T] [Group 𝒢] {K : Subgroup 𝒢}
  (a : (Level.triv (OE E) K).Act T) (ι : Γ →* 𝒢) (W : Γ →* Matrix (Fin d) (Fin d) (OE E))

theorem reductionStep_reduction_succ (k : ℕ) (v : Fin d → OE E) :
    TwistedLatticeFiltration.vectorReductionSucc E d k (CoefficientCohomologyEigenclass.vectorReductionModPow E d (k + 1) v) = CoefficientCohomologyEigenclass.vectorReductionModPow E d k v := rfl

theorem fnHom_eq (r : ℕ) :
    PrimePowerCoefficientShortExact.fnHom a ι (latticeRepBaseChange W (OE E)) (latticeRepBaseChange W (IntegersModMaximalPow E r)) (CoefficientCohomologyEigenclass.vectorReductionModPow E d r) (TwistedLatticeFiltration.vectorReductionModPow_equivariant W r) =
      PrimePowerCoefficientShortExact.fnHom a ι (latticeRepBaseChange W (OE E)) (latticeRepBaseChange W (IntegersModMaximalPow E (r + 1))) (CoefficientCohomologyEigenclass.vectorReductionModPow E d (r + 1)) (TwistedLatticeFiltration.vectorReductionModPow_equivariant W (r + 1)) ≫
      PrimePowerCoefficientShortExact.fnHom a ι (latticeRepBaseChange W (IntegersModMaximalPow E (r + 1))) (latticeRepBaseChange W (IntegersModMaximalPow E r)) (TwistedLatticeFiltration.vectorReductionSucc E d r) (TwistedLatticeFiltration.vectorReductionSucc_equivariant W r) := rfl

theorem cohomologyReduction_succ (r j : ℕ) (x : AutomorphicCohomology.coefficientCohomology a (latticeRepBaseChange W (OE E)) ι j) :
    (TwistedLatticeFiltration.latticeCohomologyReduction a ι W r j).hom x = (TwistedLatticeFiltration.cohomologyReductionSucc a ι W r j).hom ((TwistedLatticeFiltration.latticeCohomologyReduction a ι W (r + 1) j).hom x) := by
  unfold TwistedLatticeFiltration.latticeCohomologyReduction TwistedLatticeFiltration.cohomologyReductionSucc
  rw [fnHom_eq, Functor.map_comp]
  rfl
end

end ReductionCompatibility
end IntegralDuality
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter MvPolynomial ChangeOfWeight
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅)

noncomputable section
namespace IntegralDuality

theorem limitAnnihilatorsKillBase_holds : IntegralDuality.PatchedLimitStatements.LimitAnnihilatorsKillBase := by
  intro hS hTor l _ E L _ _ m q d hA _ U Λ 𝒬 J S ix η Pk 𝒢 Δ Tp _ _ _ jp P e 𝔇 φ ε W f V eV a₀ β dn hfd hm hU hJ
    hGL hAt hPat hSys hFin hfη hsm hF hW hβ up
  obtain ⟨N, hN⟩ := hTor l E L m J S d W a₀ hfd hm hJ hSys hFin
  have hS' := hS l E L m q d hA U Λ 𝒬 J S ix η Pk 𝒢 Δ Tp jp P e 𝔇 φ ε W f V eV a₀ β dn hfd hm hU hJ hGL hAt hPat
    hSys hFin hfη hsm hF hW hβ
  choose Θ hΘ using hS'
  refine ⟨N, fun j b hann r => ?_⟩
  obtain ⟨i, hi⟩ := UltraproductAnnihilatorLift.exists_smul_iteratedTransition_eq_zero 𝔇 V j _ hann r
  have h1 := UltraproductAnnihilatorLift.up_kill 𝔇 V j _ r i hi
  have h2 : ∀ᶠ n in (U : Filter ℕ), r + i ≤ Λ.κ n := Λ.lim.eventually (eventually_ge_atTop _)
  have h3 : ∀ᶠ n in (U : Filter ℕ), r + i ≤ n := hU (eventually_ge_atTop _)
  filter_upwards [h1, h2, h3] with n hn hκ hn'
  apply hN j r
  intro x
  let Zc : ℕ → Type := fun k => AutomorphicCohomology.coefficientCohomology a₀ (latticeRepBaseChange W (IntegersModMaximalPow E k)) (arithmeticSubgroupEmbedding l J) j
  let tZ : ∀ k, Zc (k + 1) → Zc k := fun k => (TwistedLatticeFiltration.cohomologyReductionSucc a₀ (arithmeticSubgroupEmbedding l J) W k j).hom
  have e1 : (TwistedLatticeFiltration.latticeCohomologyReduction a₀ (arithmeticSubgroupEmbedding l J) W r j).hom x =
      ReductionSequenceMaps.dnR (X := Zc) tZ r i ((TwistedLatticeFiltration.latticeCohomologyReduction a₀ (arithmeticSubgroupEmbedding l J) W (r + i) j).hom x) :=
    ReductionSequenceMaps.eq_iteratedTransition_of_compatible tZ (fun k => (TwistedLatticeFiltration.latticeCohomologyReduction a₀ (arithmeticSubgroupEmbedding l J) W k j).hom)
      (fun k x => ReductionCompatibility.cohomologyReduction_succ a₀ (arithmeticSubgroupEmbedding l J) W k j x) r i x
  obtain ⟨y, hy⟩ := (hΘ n (r + i) hκ hn' j).1.2 ((TwistedLatticeFiltration.latticeCohomologyReduction a₀ (arithmeticSubgroupEmbedding l J) W (r + i) j).hom x)
  have e2 : Θ n r j (UltraproductAnnihilatorLift.dN 𝔇 V j n r i y) = ReductionSequenceMaps.dnR (X := Zc) tZ r i (Θ n (r + i) j y) :=
    ReductionSequenceMaps.iteratedTransition_naturality (UltraproductAnnihilatorLift.tN 𝔇 V j n) tZ (fun k => Θ n k j) r i
      (fun k hk1 hk2 y => (hΘ n k (by omega) (by omega) j).2.2 (by omega) (by omega) y) y
  rw [e1, ← hy, ← e2, ← (hΘ n r (by omega) (by omega) j).2.1]
  exact (congrArg (Θ n r j) (hn y)).trans (map_zero _)

end IntegralDuality

end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter MvPolynomial ChangeOfWeight
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅)

noncomputable section
namespace IntegralDuality
namespace LevelLemmaFromInduced

section
variable {S S' : Type} [CommRing S] [CommRing S'] {ψ : S →+* S'} {X Y : Type} [AddCommGroup X] [Module S X]
  [AddCommGroup Y] [Module S' Y]
def biInv (g : X →ₛₗ[ψ] Y) (hg : Function.Bijective g) : Y →+ X :=
  (AddEquiv.ofBijective g.toAddMonoidHom hg).symm.toAddMonoidHom
theorem bi_g (g : X →ₛₗ[ψ] Y) (hg : Function.Bijective g) (x : X) : biInv g hg (g x) = x :=
  (AddEquiv.ofBijective g.toAddMonoidHom hg).symm_apply_apply x
theorem bi_bij (g : X →ₛₗ[ψ] Y) (hg : Function.Bijective g) : Function.Bijective (biInv g hg) :=
  (AddEquiv.ofBijective g.toAddMonoidHom hg).symm.bijective
theorem inv_smul (g : X →ₛₗ[ψ] Y) (hg : Function.Bijective g) (c : S) (y : Y) :
    biInv g hg (ψ c • y) = c • biInv g hg y := by
  obtain ⟨x, rfl⟩ := hg.2 y
  rw [← g.map_smulₛₗ, bi_g, bi_g]
theorem inv_nat {X' Y' : Type} [AddCommGroup X'] [Module S X'] [AddCommGroup Y'] [Module S' Y'] (g : X →ₛₗ[ψ] Y)
    (hg : Function.Bijective g) (g' : X' →ₛₗ[ψ] Y') (hg' : Function.Bijective g') (u : X → X') (u' : Y → Y')
    (h : ∀ x, g' (u x) = u' (g x)) (y : Y) : biInv g' hg' (u' y) = u (biInv g hg y) := by
  obtain ⟨x, rfl⟩ := hg.2 y
  rw [← h, bi_g, bi_g]
end

theorem occurrence_of_inducedLevelLemma (hL : LevelLemmaSplit.InducedLevelLemma) : TwistedLatticeFiltration.OcS := by
  intro l _ E L _ _ m q d hA _ U Λ 𝒬 J S ix η Pk 𝒢 Δ Tp _ _ _ jp P e 𝔇 φ ε W f V eV a₀ β dn hE hm hU hJ hG hAt hP hS
    hFin hf heV hF hW hβ n
  obtain ⟨Ψ, hΨ⟩ := hL l E L m q d hA U Λ 𝒬 J S ix η Pk 𝒢 Δ Tp jp P e W f V eV a₀ β dn hE hm hU hJ hG hAt hS hFin hf
    heV hF hW hβ n
  let B := fun k j => (LevelNaturality.patchedSemilinearComparison hP n (V.q k)).hmap j
  have hB : ∀ k j, Function.Bijective (B k j) := fun k j =>
    SemilinearComplexMap.SMap.semilinear_cohomologyMap_bijective _ (fun j => (ε n _ j).bijective) j
  refine ⟨fun k j => (Ψ k j).comp (biInv (B k j) (hB k j)),
    fun k hk hkn j => ⟨(hΨ k hk hkn j).1.comp (bi_bij _ _), fun b y => ?_, fun hk1 hkn1 y => ?_⟩⟩
  · exact (congrArg (Ψ k j) (inv_smul (B k j) (hB k j) (C (β n b)) y)).trans ((hΨ k hk hkn j).2.1 b _)
  · exact (congrArg (Ψ k j) (inv_nat (B (k + 1) j) (hB (k + 1) j) (B k j) (hB k j)
      (Classicality.hm (coefficientChangeMap IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp (indMap P (Pk.𝒟.F n) (LevelLemmaSplit.trRes e.toMonoidHom V k))) j)
      ((𝔇.map n (V.tr k)).hmap j)
      (fun x => SemilinearComplexMap.SMap.semilinear_cohomologyMap_naturality (LevelNaturality.patchedSemilinearComparison hP n (V.q (k + 1))) (LevelNaturality.patchedSemilinearComparison hP n (V.q k))
        (coefficientChangeMap IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp (indMap P (Pk.𝒟.F n) (LevelLemmaSplit.trRes e.toMonoidHom V k))) (𝔇.map n (V.tr k))
        (fun j v => hP.nat n _ _ (V.tr k) j v) j x) y)).trans ((hΨ k hk hkn j).2.2 hk1 hkn1 _)

end LevelLemmaFromInduced
end IntegralDuality
end
end
