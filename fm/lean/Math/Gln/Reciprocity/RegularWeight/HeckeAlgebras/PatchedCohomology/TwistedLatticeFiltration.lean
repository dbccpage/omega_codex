import Gln.Reciprocity.RegularWeight.Statements.WeightChange.PatchedFibre
import Gln.Reciprocity.RegularWeight.AutomorphicForms.TaylorWilesLevel.ComplexBaseChange
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.HeckeGenerators
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.PatchedCohomology.CentralDoubleCosets
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.InducedModules.LevelChangedAtSplitPlaces
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter MvPolynomial ChangeOfWeight
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅)

noncomputable section
namespace IntegralDuality
namespace TwistedLatticeFiltration

section
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {Γ : Type} [Group Γ] {d : ℕ}
theorem vectorReductionModPow_equivariant (W : Γ →* Matrix (Fin d) (Fin d) (OE E)) (r : ℕ) (γ : Γ) (v : Fin d → OE E) :
    CoefficientCohomologyEigenclass.vectorReductionModPow E d r (latticeRepBaseChange W (OE E) γ v) = latticeRepBaseChange W (IntegersModMaximalPow E r) γ (CoefficientCohomologyEigenclass.vectorReductionModPow E d r v) := by
  funext i
  simp [NormFunctor.latticeRepBaseChange, Matrix.mulVec, dotProduct, Matrix.map_apply]

def latticeCohomologyReduction {𝒢 T : Type} [CommRing T] [Algebra (OE E) T] [Group 𝒢] {K : Subgroup 𝒢} (a : (Level.triv (OE E) K).Act T)
    (ι : Γ →* 𝒢) (W : Γ →* Matrix (Fin d) (Fin d) (OE E)) (r j : ℕ) :
    AutomorphicCohomology.coefficientCohomology a (latticeRepBaseChange W (OE E)) ι j ⟶ AutomorphicCohomology.coefficientCohomology a (latticeRepBaseChange W (IntegersModMaximalPow E r)) ι j :=
  (groupCohomology.functor T Γ j).map
    (PrimePowerCoefficientShortExact.fnHom a ι (latticeRepBaseChange W (OE E)) (latticeRepBaseChange W (IntegersModMaximalPow E r)) (CoefficientCohomologyEigenclass.vectorReductionModPow E d r) (vectorReductionModPow_equivariant W r))
end

def OcF : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (hA d : ℕ) [IsLocalRing (PS E hA)] (Δ : Type) [Monoid Δ]
  (f : PS E hA →ₐ[OE E] OE E) (V : ChangeOfWeight.ProfiniteCoefficientModule (PS E hA) Δ) (eV : V.X ≃+ (Fin d → OE E)), FiniteDimensional ℚ_[l] E →
  (∀ x v, eV (x • v) = f x • eV v) → (∀ i, V.F i = maximalIdeal (PS E hA) ^ i • ⊤) →
  ∀ (k : ℕ) (v : V.X), v ∈ V.F k ↔ ∀ i, eV v i ∈ DerivedPatching.maximalIdealExtension₂ E (OE E) ^ k

def LatticeTorsionUniformBound : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (L : CharactersWithLocalConditions.Fld) [NumberField L] [IsCMField L] (m : ℕ)
  (J : LvJ L m) (S : Finset (AdelicSymplecticBasics.Pl L)) (d : ℕ) (W : levelArithmeticSubgroup l J →* Matrix (Fin d) (Fin d) (OE E))
  (a₀ : (Level.triv (OE E) (levelAwayFromPrime l J)).Act (MvPolynomial (IxS m S) (OE E))),
  FiniteDimensional ℚ_[l] E → 0 < m → IsHyperspecialOutsideLevel l J S → IsSys a₀ (sphericalHeckeMultiset m S) →
  (∀ D ≥ m ^ 2 * Module.finrank ℚ L, FinAt E (arithmeticSubgroupEmbedding l J) W (levelAwayFromPrime l J) D) →
  ∃ N : ℕ, ∀ (j r : ℕ) (f : MvPolynomial (IxS m S) (OE E)),
    (∀ x : AutomorphicCohomology.coefficientCohomology a₀ (latticeRepBaseChange W (OE E)) (arithmeticSubgroupEmbedding l J) j, f • (latticeCohomologyReduction a₀ (arithmeticSubgroupEmbedding l J) W r j).hom x = 0) →
    ∀ y : AutomorphicCohomology.coefficientCohomology a₀ (latticeRepBaseChange W (IntegersModMaximalPow E r)) (arithmeticSubgroupEmbedding l J) j, ((l : MvPolynomial (IxS m S) (OE E)) ^ N * f) • y = 0

section
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {Γ : Type} [Group Γ] {d : ℕ}
abbrev vectorReductionSucc (E : Cf l) (d k : ℕ) : (Fin d → IntegersModMaximalPow E (k + 1)) →ₗ[OE E] (Fin d → IntegersModMaximalPow E k) :=
  (Ideal.Quotient.factorₐ (OE E) (Ideal.pow_le_pow_right (Nat.le_succ k))).toLinearMap.compLeft (Fin d)
theorem vectorReductionSucc_equivariant (W : Γ →* Matrix (Fin d) (Fin d) (OE E)) (k : ℕ) (γ : Γ) (v : Fin d → IntegersModMaximalPow E (k + 1)) :
    vectorReductionSucc E d k (latticeRepBaseChange W (IntegersModMaximalPow E (k + 1)) γ v) = latticeRepBaseChange W (IntegersModMaximalPow E k) γ (vectorReductionSucc E d k v) := by
  funext i
  simp [NormFunctor.latticeRepBaseChange, Matrix.mulVec, dotProduct, Matrix.map_apply]
def cohomologyReductionSucc {𝒢 T : Type} [CommRing T] [Algebra (OE E) T] [Group 𝒢] {K : Subgroup 𝒢} (a : (Level.triv (OE E) K).Act T)
    (ι : Γ →* 𝒢) (W : Γ →* Matrix (Fin d) (Fin d) (OE E)) (k j : ℕ) :
    AutomorphicCohomology.coefficientCohomology a (latticeRepBaseChange W (IntegersModMaximalPow E (k + 1))) ι j ⟶ AutomorphicCohomology.coefficientCohomology a (latticeRepBaseChange W (IntegersModMaximalPow E k)) ι j :=
  (groupCohomology.functor T Γ j).map
    (PrimePowerCoefficientShortExact.fnHom a ι (latticeRepBaseChange W (IntegersModMaximalPow E (k + 1))) (latticeRepBaseChange W (IntegersModMaximalPow E k)) (vectorReductionSucc E d k) (vectorReductionSucc_equivariant W k))
end

def OcE : Prop := ∀ {F : Type} [Field F] [NumberField F] {l q : ℕ} [Fact l.Prime] {U : Ultrafilter ℕ} (Λ : AuxiliaryLocalData F l q U)
  (m : ℕ) {ℋ : Type} [Group ℋ] (𝒬 : GlobalLevelData Λ m ℋ) {A : Type} [CommRing A] (J : Ideal A) (Γ Z : Type) [Group Γ]
  [MulAction ℋ Z] [MulAction Γ Z] {O : Type} [CommRing O] [Algebra O A] {h : ℕ} (η : Fin h → A)
  (c : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m) (Pk : CochainPackage 𝒬 J Γ Z η c) (n : ℕ) (X : ModuleCat.{0} A) (i : Fin q) (k : ℕ)
  (x : 𝒬.WeylInvariantLevelRing J n) (Y : Multiset ℋ), 0 < m → Finite X → (∀ a (v : X), η a • v = 0) →
  (∀ v : CoefficientReduction Λ J n X, (l ^ n) • v = 0) → k ≤ m → 𝒬.IsElementarySymmetricInvariant J n i k x →
  (𝒬.D n).IsDoubleCosetList (MaximalCompactAtQ (Λ.w n) m) (piQ (Λ.π n) i (TameTaylorWilesSystems.firstS m k)) Y →
  ∀ (v : ((Pk.𝒟.F n).obj X).V) (z : Z), Pk.g n X (x • v) z = (Y.map fun y => Pk.g n X v (y⁻¹ • z)).sum

def OcS : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (L : Fld) [NumberField L] [IsCMField L] (m q d hA : ℕ)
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
  ∀ n, ∃ Θ : ∀ k j : ℕ, (𝔇.D n (V.q k)).H j →+ AutomorphicCohomology.coefficientCohomology a₀ (latticeRepBaseChange W (IntegersModMaximalPow E k)) (arithmeticSubgroupEmbedding l J) j,
    ∀ k, k ≤ Λ.κ n → k ≤ n → ∀ j, Function.Bijective (Θ k j) ∧
      (∀ b y, Θ k j (φ n (C (β n b)) • y) = rename (dn n) b • Θ k j y) ∧
      (k + 1 ≤ Λ.κ n → k + 1 ≤ n → ∀ y,
        Θ k j ((𝔇.map n (V.tr k)).hmap j y) = (cohomologyReductionSucc a₀ (arithmeticSubgroupEmbedding l J) W k j).hom (Θ (k + 1) j y))

def OcL : Prop := OcS → LatticeTorsionUniformBound → OcF → ChangeOfWeight.T.OpGen → ChangeOfWeight.T.PatchedFibreOccurrence
end TwistedLatticeFiltration
end IntegralDuality
end
end
section

open CategoryTheory IsDedekindDomain NumberField NormFunctor ChangeOfWeight Classicality
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality
namespace CohomologyClassOccurrence
open HeckeModuleTraceDoubleCoset FixedVectorTraceLevel IwahoriPowerInvariants UnitOperatorAction DeepLevelModule

attribute [local instance] zmodModuleOfTorsion

section cast
variable {A R Γ : Type} [CommRing A] [CommRing R] [Group Γ]
theorem cls_add {E C' : ModuleCat.{0} A ⥤ Rep.{0} R Γ} {I : Ideal R} (hEF : E = C' ⋙ idealQuotientRepFunctor I) (X : ModuleCat.{0} A)
    (hT : ((C'.obj X).V ⧸ (I • ⊤ : Submodule R (C'.obj X).V)) = (E.obj X).V) (x y : (C'.obj X).V) :
    cast hT (Submodule.Quotient.mk (x + y)) = cast hT (Submodule.Quotient.mk x) + cast hT (Submodule.Quotient.mk y) := by
  subst hEF; rfl
theorem cls_smul {E C' : ModuleCat.{0} A ⥤ Rep.{0} R Γ} {I : Ideal R} (hEF : E = C' ⋙ idealQuotientRepFunctor I) (X : ModuleCat.{0} A)
    (hT : ((C'.obj X).V ⧸ (I • ⊤ : Submodule R (C'.obj X).V)) = (E.obj X).V) (r : R) (x : (C'.obj X).V) :
    cast hT (Submodule.Quotient.mk (r • x)) = r • cast hT (Submodule.Quotient.mk x) := by
  subst hEF; rfl
theorem cls_eq {E C' : ModuleCat.{0} A ⥤ Rep.{0} R Γ} {I : Ideal R} (hEF : E = C' ⋙ idealQuotientRepFunctor I) (X : ModuleCat.{0} A)
    (hT : ((C'.obj X).V ⧸ (I • ⊤ : Submodule R (C'.obj X).V)) = (E.obj X).V) (x y : (C'.obj X).V)
    (h : cast hT (Submodule.Quotient.mk x) = cast hT (Submodule.Quotient.mk y)) : x - y ∈ (I • ⊤ : Submodule R (C'.obj X).V) :=
  (Submodule.Quotient.eq _).1 ((cast_inj hT).1 h)
end cast

section pk
variable {F : Type} [Field F] [NumberField F] {l q : ℕ} [Fact l.Prime] {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {m : ℕ}
  {ℋ : Type} [Group ℋ] {𝒬 : GlobalLevelData Λ m ℋ} {A : Type} [CommRing A] {J : Ideal A} {O : Type} [CommRing O] [Algebra O A]
  {Γ Z : Type} [Group Γ] [MulAction ℋ Z] [MulAction Γ Z] {h : ℕ} {η : Fin h → A} {c : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m}
  (Pk : CochainPackage 𝒬 J Γ Z η c) (n : ℕ) (X : ModuleCat.{0} A)

theorem clsE_add (x y : ((Pk.𝒞.F n).obj X).V) : eliminationClass Pk.hE n X (x + y) = eliminationClass Pk.hE n X x + eliminationClass Pk.hE n X y := by
  unfold eliminationClass; exact cls_add (Pk.hE.F n) X _ x y
theorem clsE_smul (r : 𝒬.R J n) (x : ((Pk.𝒞.F n).obj X).V) : eliminationClass Pk.hE n X (r • x) = r • eliminationClass Pk.hE n X x := by
  unfold eliminationClass; exact cls_smul (Pk.hE.F n) X _ r x
theorem clsE_sum {ι : Type} (s : Finset ι) (x : ι → ((Pk.𝒞.F n).obj X).V) :
    eliminationClass Pk.hE n X (∑ i ∈ s, x i) = ∑ i ∈ s, eliminationClass Pk.hE n X (x i) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    have := clsE_smul Pk n X 0 0
    rwa [zero_smul, zero_smul] at this
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, clsE_add, ih]

theorem o_eta (hη : ∀ a (v : X), η a • v = 0) (a : Fin h) (y : ((Pk.𝒞.F n).obj X).V) : 𝒬.o J n (η a) • y = 0 := by
  have h1 := Pk.𝒞.smul n X (η a) y
  rw [Pk.hC.s] at h1
  rw [← h1]
  have h0 : (η a • LinearMap.id : X →ₗ[A] X) = 0 := LinearMap.ext fun v => hη a v
  rw [h0]
  have := Pk.𝒞.add n
  unfold fm
  rw [ModuleCat.ofHom_zero, Functor.map_zero]
  rfl
end pk

section pk2
variable {F : Type} [Field F] [NumberField F] {l q : ℕ} [Fact l.Prime] {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {m : ℕ}
  {ℋ : Type} [Group ℋ] {𝒬 : GlobalLevelData Λ m ℋ} {A : Type} [CommRing A] {J : Ideal A} {O : Type} [CommRing O] [Algebra O A]
  {Γ Z : Type} [Group Γ] [MulAction ℋ Z] [MulAction Γ Z] {h : ℕ} {η : Fin h → A} {c : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m}
  (Pk : CochainPackage 𝒬 J Γ Z η c) (n : ℕ) (X : ModuleCat.{0} A) [Fact (∀ v : CoefficientReduction Λ J n X, (l ^ n) • v = 0)]

def tau : ((Pk.𝒞.F n).obj X).V →+ (Z → CoefficientReduction Λ J n X) where
  toFun x := traceToIwahori (psi Pk n X x)
  map_zero' := by
    rw [show psi Pk n X 0 = 0 from Subtype.ext (map_zero (Pk.e n X)), map_zero]
  map_add' x y := by
    rw [show psi Pk n X (x + y) = psi Pk n X x + psi Pk n X y from Subtype.ext (map_add (Pk.e n X) x y), map_add]

theorem tau_apply (x : ((Pk.𝒞.F n).obj X).V) : tau Pk n X x = traceToIwahori (psi Pk n X x) := rfl

variable (hm : 0 < m)
include hm

theorem psi_delta_smul_eq_diamondOperator (z : PlaceRankIndex q m) (x : ((Pk.𝒞.F n).obj X).V) :
    psi Pk n X ((𝒬.δ J n z : 𝒬.R J n) • x) = diamondOperator (hyp Pk n X hm) z (psi Pk n X x) := by
  apply Subtype.ext
  rw [diamondOperator_apply]
  funext y
  exact Pk.hC.dia n X z x y

theorem tau_delta_smul (z : PlaceRankIndex q m) (x : ((Pk.𝒞.F n).obj X).V) : tau Pk n X ((𝒬.δ J n z : 𝒬.R J n) • x) = tau Pk n X x := by
  rw [tau_apply, tau_apply, psi_delta_smul_eq_diamondOperator Pk n X hm, trace_diamondOperator]

theorem tau_elim (hη : ∀ a (v : X), η a • v = 0) (y : ((Pk.𝒞.F n).obj X).V)
    (hy : y ∈ (NormFunctor.diamondEliminationIdeal (𝒬.δ J n) (𝒬.P J η c n) • ⊤ : Submodule (𝒬.R J n) ((Pk.𝒞.F n).obj X).V)) :
    tau Pk n X y = 0 := by
  refine Submodule.smul_induction_on hy (fun r hr y' _ => ?_) (fun a b ha hb => by rw [map_add, ha, hb, add_zero])
  induction hr using Submodule.span_induction generalizing y' with
  | mem r hr =>
    obtain ⟨z, rfl⟩ := hr
    have hP : 𝒬.P J η c n z • y' = 0 := by
      unfold GlobalLevelData.P
      rw [Finset.sum_smul]
      exact Finset.sum_eq_zero fun a _ => by rw [mul_comm, mul_smul, o_eta Pk n X hη, smul_zero]
    rw [sub_smul, sub_smul, one_smul, hP, sub_zero, map_sub, tau_delta_smul Pk n X hm, sub_self]
  | zero => rw [zero_smul, map_zero]
  | add a b _ _ ha hb => rw [add_smul, map_add, ha y' trivial, hb y' trivial, add_zero]
  | smul a r _ hr => rw [smul_eq_mul, mul_comm, mul_smul, hr _ trivial]

theorem tau_cls (hη : ∀ a (v : X), η a • v = 0) (x y : ((Pk.𝒞.F n).obj X).V)
    (h : eliminationClass Pk.hE n X x = eliminationClass Pk.hE n X y) : tau Pk n X x = tau Pk n X y := by
  unfold eliminationClass at h
  have := tau_elim Pk n X hm hη _ (cls_eq (Pk.hE.F n) X _ x y h)
  rwa [map_sub, sub_eq_zero] at this
end pk2

section pk3
variable {F : Type} [Field F] [NumberField F] {l q : ℕ} [Fact l.Prime] {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {m : ℕ}
  {ℋ : Type} [Group ℋ] {𝒬 : GlobalLevelData Λ m ℋ} {A : Type} [CommRing A] {J : Ideal A} {O : Type} [CommRing O] [Algebra O A]
  {Γ Z : Type} [Group Γ] [MulAction ℋ Z] [MulAction Γ Z] {h : ℕ} {η : Fin h → A} {c : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m}
  (Pk : CochainPackage 𝒬 J Γ Z η c) (n : ℕ) (X : ModuleCat.{0} A) [Fact (∀ v : CoefficientReduction Λ J n X, (l ^ n) • v = 0)]
  (hm : 0 < m)
include hm

theorem op_rng (σ : NormFunctor.WQ q m) (x : ((Pk.𝒞.F n).obj X).V) :
    ((iwahoriPowerHeckeOp (hyp Pk n X hm) (permElementPi σ) (psi Pk n X x) : IwahoriPowerFixed _ _) : Z → CoefficientReduction Λ J n X) ∈ Set.range (Pk.e n X) := by
  set H := hyp Pk n X hm
  have hfin := (H.exact.1 (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)) (by simp) (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)) (by simp) (permElementPi σ)).1
  obtain ⟨Yσ, hYσ⟩ := SphericalDoubleCosets₂.exists_doubleCoset_reps_of_finite (𝒬.D n) _ _ hfin
  set f := ((iwahoriPowerHeckeOp H (permElementPi σ) (psi Pk n X x) : IwahoriPowerFixed _ _) : Z → CoefficientReduction Λ J n X)
  have hfY : ∀ z, f z = (Yσ.map fun y => Pk.e n X x (y⁻¹ • z)).sum := fun z =>
    heckeOperator_eq_sum_doubleCoset (𝒬.D n) _ _ Yσ hYσ hfin _ (e_fix Pk n X x) z
  have hfK : ∀ u ∈ IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n), ∀ z, f ((𝒬.D n).j u • z) = f z :=
    (mem_fixed_zmodTranslationRep_iff _ _ _ _ _ _).1 (iwahoriPowerHeckeOp H (permElementPi σ) (psi Pk n X x)).2
  have hex : ∀ k ∈ (𝒬.D n).lev (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)), ∀ z, Pk.e n X x (k • z) = Pk.e n X x z :=
    (Pk.hC.rng n X _).1 ⟨x, rfl⟩
  have hf0 : ∀ k, (𝒬.D n).p k = 1 → k ∈ 𝒬.K → ∀ z, f (k • z) = f z := by
    intro k hk hkK z
    rw [hfY, hfY]
    obtain ⟨Z', rfl, -, -⟩ := hYσ
    rw [Multiset.map_map, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun y _ => ?_
    show Pk.e n X x (((𝒬.D n).j y)⁻¹ • k • z) = Pk.e n X x (((𝒬.D n).j y)⁻¹ • z)
    rw [← map_inv, ← mul_smul, ← ((𝒬.D n).cm k y⁻¹ hk).eq, mul_smul]
    refine hex k ⟨hkK, ?_⟩ _
    show (𝒬.D n).p k ∈ IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)
    rw [hk]; exact one_mem _
  refine (Pk.hC.rng n X f).2 fun k hk z => ?_
  obtain ⟨hkK, hkp⟩ := hk
  have hjg : (𝒬.D n).j ((𝒬.D n).p k) ∈ 𝒬.K := (𝒬.D n).jK _ (WeylValueOnFunctions.k1_le n hkp)
  have h1 : (𝒬.D n).p (k * ((𝒬.D n).j ((𝒬.D n).p k))⁻¹) = 1 := by simp [(𝒬.D n).pj]
  have e2 := hf0 _ h1 (𝒬.K.mul_mem hkK (𝒬.K.inv_mem hjg)) ((𝒬.D n).j ((𝒬.D n).p k) • z)
  rw [← mul_smul, mul_assoc, inv_mul_cancel, mul_one] at e2
  exact e2.trans (hfK _ hkp z)

theorem g_tau (hX : Finite X) (hη : ∀ a (v : X), η a • v = 0) (v : ((Pk.𝒟.F n).obj X).V)
    (x₀ : ((Pk.𝒞.F n).obj X).V) (h0 : eliminationClass Pk.hE n X x₀ = Pk.i n X v) : Pk.g n X v = tau Pk n X x₀ := by
  set H := hyp Pk n X hm
  obtain ⟨Y, hY1, hY2⟩ := CosetRepresentativeAction.exists_iwahoriPower_coset_representatives (Λ.w n) m (l ^ n)
  obtain ⟨x, hx, hg⟩ := CosetRepresentativeAction.g_rep Pk n X hX hη v
  have hfinK := (H.exact.1 (MaximalCompactAtQ (Λ.w n) m) (by simp) (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)) (by simp) 1).1
  have e1 : Pk.g n X v = hkG (rho Pk n X) (MaximalCompactAtQ (Λ.w n) m) (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)) 1 (psi Pk n X x) := by
    funext z
    rw [hg Y hY1 hY2 z]
    exact (heckeOperator_one_eq_sum_cosets (𝒬.D n) _ _ Y hY1 hY2 hfinK _ (e_fix Pk n X x) z).symm
  have hσ : ∀ σ : NormFunctor.WQ q m, ∃ xσ, psi Pk n X xσ = iwahoriPowerHeckeOp H (permElementPi σ) (psi Pk n X x) ∧
      eliminationClass Pk.hE n X xσ = Pk.s n σ X (eliminationClass Pk.hE n X x) := by
    intro σ
    obtain ⟨xσ, hxσ⟩ := op_rng Pk n X hm σ x
    have hfin := (H.exact.1 (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)) (by simp) (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)) (by simp) (permElementPi σ)).1
    obtain ⟨Yσ, hYσ⟩ := SphericalDoubleCosets₂.exists_doubleCoset_reps_of_finite (𝒬.D n) _ _ hfin
    refine ⟨xσ, Subtype.ext hxσ, (Pk.weylOperator₃ n σ X x xσ Yσ hYσ fun z => ?_).symm⟩
    rw [hxσ]
    exact heckeOperator_eq_sum_doubleCoset (𝒬.D n) _ _ Yσ hYσ hfin _ (e_fix Pk n X x) z
  choose xs hxs1 hxs2 using hσ
  have e2 := (H.level.1 (psi Pk n X x : Z → CoefficientReduction Λ J n X) (psi Pk n X x).2).2
  have e3 : Pk.g n X v = ∑ σ, tau Pk n X (xs σ) := by
    rw [e1, e2]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [tau_apply, hxs1, TraceToIwahoriLevel.tr_op H _ (DiagonalPermutationIdentities.mon_permElementPi σ)]
    rfl
  rw [e3, ← map_sum]
  refine tau_cls Pk n X hm hη _ _ ?_
  rw [clsE_sum, h0, hx]
  exact Finset.sum_congr rfl fun σ _ => hxs2 σ

theorem smul_eq_sphericalOperator_sum (hX : Finite X) (hη : ∀ a (v : X), η a • v = 0) (i : Fin q) (k : ℕ) (hk : k ≤ m) (x : 𝒬.WeylInvariantLevelRing J n)
    (hE : 𝒬.IsElementarySymmetricInvariant J n i k x) (Y : Multiset ℋ) (hY : (𝒬.D n).IsDoubleCosetList (MaximalCompactAtQ (Λ.w n) m) (piQ (Λ.π n) i (TameTaylorWilesSystems.firstS m k)) Y)
    (v : ((Pk.𝒟.F n).obj X).V) (z : Z) :
    Pk.g n X (x • v) z = (Y.map fun y => Pk.g n X v (y⁻¹ • z)).sum := by
  set H := hyp Pk n X hm
  obtain ⟨x₀, h0⟩ := CosetRepresentativeAction.exists_clsE_eq Pk.hE n X (Pk.i n X v)
  have h1 : eliminationClass Pk.hE n X (InvariantRing.val _ _ x • x₀) = Pk.i n X (x • v) := by rw [clsE_smul, h0, Pk.hD.lin]
  have gv := g_tau Pk n X hm hX hη v x₀ h0
  have gxv := g_tau Pk n X hm hX hη (x • v) _ h1
  have hgK : Pk.g n X v ∈ fixedVectors₂ (rho Pk n X) (MaximalCompactAtQ (Λ.w n) m) := (mem_fixed_zmodTranslationRep_iff _ _ _ _ _ _).2 fun u hu z =>
    ((Pk.g_inj n X hX hη).2 (Pk.g n X v)).1 ⟨v, rfl⟩ _ ((𝒬.D n).jK u hu) z
  have hK : traceToIwahori (psi Pk n X x₀) ∈ fixedVectors₂ (rho Pk n X) (MaximalCompactAtQ (Λ.w n) m) := by
    rw [← tau_apply, ← gv]; exact hgK
  have hfin := (H.exact.1 (MaximalCompactAtQ (Λ.w n) m) (by simp) (MaximalCompactAtQ (Λ.w n) m) (by simp) (piQ (Λ.π n) i (TameTaylorWilesSystems.firstS m k))).1
  rw [gxv, tau_apply, hE, trK Pk n X hm i k hk x₀ hK, ← tau_apply, ← gv]
  exact heckeOperator_eq_sum_doubleCoset (𝒬.D n) _ _ Y hY hfin _ hgK z
end pk3

theorem ocE : TwistedLatticeFiltration.OcE := by
  intro F _ _ l q _ U Λ m ℋ _ 𝒬 A _ J Γ Z _ _ _ O _ _ h η c Pk n X i k x Y hm hX hη hl hk hE hY v z
  haveI : Fact (∀ v : CoefficientReduction Λ J n X, (l ^ n) • v = 0) := ⟨hl⟩
  exact smul_eq_sphericalOperator_sum Pk n X hm hX hη i k hk x hE Y hY v z
end CohomologyClassOccurrence
end IntegralDuality
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor IsLocalRing

noncomputable section
namespace IntegralDuality
namespace MaximalIdealPowerMap

section
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {hA : ℕ} [IsLocalRing (PS E hA)]

theorem map_max (f : PS E hA →ₐ[OE E] OE E) {x : PS E hA} (hx : x ∈ maximalIdeal (PS E hA)) :
    f x ∈ maximalIdeal (OE E) := by
  rw [mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  obtain ⟨u, hu'⟩ := hu
  have h1 : x * algebraMap (OE E) (PS E hA) (↑u⁻¹ : OE E) ∈ maximalIdeal (PS E hA) :=
    Ideal.mul_mem_right _ _ hx
  have h2 : IsUnit (1 - x * algebraMap (OE E) (PS E hA) (↑u⁻¹ : OE E)) :=
    isUnit_one_sub_self_of_mem_nonunits _ h1
  have h3 := h2.map f
  rw [map_sub, map_one, map_mul, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, ← hu', Units.mul_inv, sub_self] at h3
  exact not_isUnit_zero h3

theorem map_pow_max (f : PS E hA →ₐ[OE E] OE E) (k : ℕ) {x : PS E hA}
    (hx : x ∈ maximalIdeal (PS E hA) ^ k) : f x ∈ maximalIdeal (OE E) ^ k := by
  have h : Ideal.map f.toRingHom (maximalIdeal (PS E hA)) ≤ maximalIdeal (OE E) :=
    Ideal.map_le_iff_le_comap.2 fun y hy => map_max f hy
  have h2 := Ideal.mem_map_of_mem f.toRingHom hx
  rw [Ideal.map_pow] at h2
  exact Ideal.pow_right_mono h k h2

theorem alg_max (f : PS E hA →ₐ[OE E] OE E) {ϖ : OE E} (hϖ : ϖ ∈ maximalIdeal (OE E)) :
    algebraMap (OE E) (PS E hA) ϖ ∈ maximalIdeal (PS E hA) := by
  rw [mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  have h := hu.map f
  rw [AlgHom.commutes] at h
  exact (mem_nonunits_iff.1 ((mem_maximalIdeal _).1 hϖ)) h
end
end MaximalIdealPowerMap

open MaximalIdealPowerMap in
theorem ocF : IntegralDuality.TwistedLatticeFiltration.OcF := by
  intro l _ E hA d _ Δ _ f V eV fd hsm hF k v
  obtain ⟨-, ϖ, hmax, -, hlam⟩ := IntegralDuality.IntegerRingTorsionBound.facts fd
  rw [hlam, hF k]
  constructor
  · intro hv
    refine Submodule.smul_induction_on hv (fun a ha w _ i => ?_) (fun x y hx hy i => ?_)
    · rw [hsm, Pi.smul_apply, smul_eq_mul]
      exact Ideal.mul_mem_right _ _ (map_pow_max f k ha)
    · rw [map_add, Pi.add_apply]
      exact Ideal.add_mem _ (hx i) (hy i)
  · intro hv
    have hw : ∀ i, ∃ a : OE E, a * ϖ ^ k = eV v i := fun i => by
      have := hv i
      rw [hmax, Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at this
      exact this
    choose w hw using hw
    have hϖ : ϖ ∈ maximalIdeal (OE E) := by rw [hmax]; exact Ideal.mem_span_singleton_self ϖ
    have hv' : v = (algebraMap (OE E) (PS E hA) ϖ) ^ k • eV.symm w := by
      apply eV.injective
      rw [hsm, map_pow, AlgHom.commutes, AddEquiv.apply_symm_apply]
      funext i
      rw [Pi.smul_apply, smul_eq_mul, Algebra.algebraMap_self, RingHom.id_apply, ← hw i, mul_comm]
    rw [hv']
    exact Submodule.smul_mem_smul (Ideal.pow_mem_pow (alg_max f hϖ) k) Submodule.mem_top

end IntegralDuality
end
end
