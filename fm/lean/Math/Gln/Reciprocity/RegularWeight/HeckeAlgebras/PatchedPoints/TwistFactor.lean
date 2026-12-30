import Gln.Reciprocity.RegularWeight.Families.MonomialModules.PointExistenceStatements
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Reciprocity.RegularWeight.Families.SiegelStratum.Statement
import Gln.Reciprocity.RegularWeight.PadicGroups.Iwahori.IdentityTheorem
import Gln.Reciprocity.RegularWeight.Families.AnalyticFunctions.IwahoriAction
import Gln.Reciprocity.RegularWeight.Families.DistributionModules.IwahoriULDecomposition
import Gln.Reciprocity.RegularWeight.Families.Classicality.TwistedExponents
import Gln.Reciprocity.RegularWeight.Families.DistributionModules.LocalDataComparison
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
import Gln.Reciprocity.RegularWeight.RigidGeometry.TateSeries.AdicSum
import Gln.Reciprocity.RegularWeight.Families.Distributions.AdicSums
import Gln.Reciprocity.RegularWeight.Families.Classicality.TwistedCocycleKernel
import Gln.Reciprocity.RegularWeight.Families.DistributionModules.ChangeOfRadius
import Gln.Reciprocity.RegularWeight.Analysis.PowerSeries.DecayInterpolation
import Gln.Reciprocity.RegularWeight.PadicGroups.Iwahori.LocalDatum
import Gln.Reciprocity.RegularWeight.Families.SiegelStratum.ConstantTermMap
import Gln.Reciprocity.RegularWeight.Families.PatchedFunctor.RadicalOfKernel
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.KonigLemma
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.CoefficientMaps
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.AdditiveMaps
import Gln.Reciprocity.RegularWeight.Families.CoefficientRings.MatrixDivisibility
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Annihilators.LevelAnnihilation
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.CochainTowers.QuasiIsomorphismBaseChange
section

open ChangeOfWeight Filter CategoryTheory NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation
open ArithmeticGroupCohomology (GLa GLq localComponentGL)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace RadiusChangeAbstract
open PointExistenceSteps

theorem eqvStd (O : Type) [CommRing O] (q m : ℕ) : Eqv (cStd O q m) := by
  intro n w z a
  have hz : (w • z).1 = z.1 := rfl
  simp only [cStd, hz]
  split_ifs with h
  · rw [AddMonoidAlgebra.mapDomain_single]
    congr 1
    funext y
    simp only [Pi.single_apply, inv_smul_eq_iff]
  · simp

theorem tameFree {F : Type} [Field F] [NumberField F] {l q m : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {ℋ Z : Type}
    [Group ℋ] [MulAction ℋ Z] (𝒬 : GlobalLevelData Λ m ℋ) (hf : ∀ (a b : ℋ) (z : Z), a • z = b • z → a = b) : 𝒬.Tame Z := by
  intro n z k hk x hx e
  have h1 := hf _ _ _ e
  have hp : (𝒬.D n).p x = 1 := Subgroup.mem_bot.1 hx.2
  have : k = 1 := by rw [← (𝒬.D n).pj k, h1, hp]
  subst this
  refine ⟨1, Nat.coprime_one_left _, fun i a b => ?_⟩
  simp

theorem adelicGLBiSet_eq_of_smul_eq (L : Fld) [NumberField L] (m : ℕ) : ∀ (a b : GLa L m) (z : AdelicGLBiSet L m), a • z = b • z → a = b :=
  fun a b z e => inv_injective (mul_left_cancel (a := (show GLa L m from z)) e)

theorem smulCommClass_adelicGLBiSet (L : Fld) [NumberField L] (m : ℕ) : SMulCommClass (GLq L m) (GLa L m) (AdelicGLBiSet L m) :=
  ⟨fun γ h z => (mul_assoc (ArithmeticGroupCohomology.rationalToAdelicGL₅ L m γ) (show GLa L m from z) h⁻¹).symm⟩

theorem cMax {O σ : Type} [CommRing O] [IsLocalRing O] [IsLocalRing (MvPowerSeries σ O)] {x : O} (hx : x ∈ maximalIdeal O) :
    (MvPowerSeries.C x : MvPowerSeries σ O) ∈ maximalIdeal (MvPowerSeries σ O) := by
  rw [mem_maximalIdeal, mem_nonunits_iff] at hx ⊢
  intro h
  have := h.map (MvPowerSeries.constantCoeff (σ := σ) (R := O))
  rw [MvPowerSeries.constantCoeff_C] at this
  exact hx this

theorem maxLe {A B : Type} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B] (g : A →+* B) (hg : Function.Surjective g) :
    maximalIdeal A ≤ (maximalIdeal B).comap g := by
  have := IsLocalHom.of_surjective g hg
  intro x hx
  exact map_nonunit g x hx

theorem radTr {A B O Δ Δ' Δ₀ : Type} [CommRing A] [CommRing B] [Monoid O] [Monoid Δ] [Monoid Δ'] [Monoid Δ₀] (g : A →+* B) (h : O →* B)
    (χ : Δ →* O) (φ : Δ →* Δ₀) (e : Δ' →* Δ) (M : ProfiniteCoefficientModule A Δ) (M₀ : ProfiniteCoefficientModule B Δ₀) (t : Δ) (t' : Δ') (ht : e t' = t)
    (H : FactorsThroughEquivariantly t M (profiniteRestrictScalars g (twP (h.comp χ) (resP φ M₀)))) :
    FactorsThroughEquivariantly t' (resP e M) (profiniteRestrictScalars g (twP (h.comp (χ.comp e)) (resP (φ.comp e) M₀))) := by
  obtain ⟨ι, ψ, h1, h2, h3⟩ := H
  refine ⟨⟨ι.1, fun δ v => ι.2.1 (e δ) v, ι.2.2⟩, ψ, h1, fun v => (h2 v).trans (by rw [← ht]; rfl), fun δ₁ δ₂ δ₃ δ₄ hδ v => ?_⟩
  exact h3 (e δ₁) (e δ₂) (e δ₃) (e δ₄) (by rw [← ht, ← map_mul, ← map_mul, hδ, map_mul, map_mul]) v

theorem nilMono {B₀ B Δ Mo : Type} [CommRing B₀] [CommRing B] [IsLocalRing B] [Monoid Δ] {ϖ : B₀} {deg : Mo → ℕ} {C : ℕ}
    {𝔞 : MonoidActionMatrices B₀ Δ Mo ϖ deg C} {f : B₀ →+* B} {S : Set Mo} {M : ProfiniteCoefficientModule B Δ} (h : IsMono 𝔞 f S M) : IsTopologicallyNilpotentOn (maximalIdeal B) M := by
  obtain ⟨e, he, -⟩ := h
  intro i
  refine ⟨i, Submodule.smul_le.2 fun r hr v _ => (he i _).2 fun j => ?_⟩
  rw [map_smul, Pi.smul_apply, smul_eq_mul]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_le_pow_right ((Nat.div_le_self _ _).trans (Nat.sub_le _ _)) hr)

theorem mapSurj (σ : Type) {R R' : ℕ → Type} [∀ n, CommRing (R n)] [∀ n, CommRing (R' n)] (ρ : ∀ n, R n →+* R' n)
    (h : ∀ n, Function.Surjective (ρ n)) : Function.Surjective (piMvPolynomialMap σ ρ) := by
  intro y
  choose x hx using fun n => MvPolynomial.map_surjective (σ := σ) (ρ n) (h n) (y n)
  exact ⟨x, funext hx⟩

section tor
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E]
theorem torPow (L : LocalDataAtPrime p O E) {N : ℕ} (a : L.V → Fin N → ℤ) (s : ℕ) : L.tor (fun v i => s * a v i) = L.tor a ^ s := by
  funext v
  apply Units.ext
  rw [Pi.pow_apply, Units.val_pow_eq_pow_val]
  show Matrix.diagonal _ = (Matrix.diagonal _) ^ s
  rw [Matrix.diagonal_pow]
  congr 1
  funext i
  rw [Pi.pow_apply, ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul, mul_comm]

theorem dict_map_t0_eq_tor {O' : Subring E} {LB : LocalDataAtP O'} {LC : LocalDataAtPrime p O E} (D : PhiModuleTheory.D.LocalDataDictionary O' LB LC) :
    (D.φ ⟨LB.t0, LB.t0_mem⟩ : LC.G LB.m) = LC.tor fun _ i => ((LB.m - 1 - i.val : ℕ) : ℤ) := by
  funext v
  apply Units.ext
  ext i j
  rw [D.φ_eq]
  show ((D.op (Matrix.diagonal (fun i : Fin LB.m => LB.ϖp ^ (LB.m - 1 - (i : ℕ))) i j) v : LC.Ov v) : LC.K v) = Matrix.diagonal _ i j
  by_cases h : i = j
  · subst h
    rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, map_pow, Pi.pow_apply, zpow_natCast, Units.val_pow_eq_pow_val, ← D.op_ϖ]
    simp
  · rw [Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ h, map_zero]; rfl
end tor

section pk
variable {F : Type} [Field F] [NumberField F] {l q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {m : ℕ} {ℋ : Type} [Group ℋ]
  {𝒬 : GlobalLevelData Λ m ℋ} {O A A' Γ Z : Type} [CommRing O] [CommRing A] [CommRing A'] [Algebra O A] [Algebra O A'] [Group Γ] [MulAction ℋ Z]
  [MulAction Γ Z] {J : Ideal A} {J' : Ideal A'} {h : ℕ} {η : Fin h → A} {η' : Fin h → A'} {c : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m}
theorem invR_val_scalar (Pk : CochainPackage 𝒬 J Γ Z η c) (n : ℕ) (a : A) : InvariantRing.val _ _ (Pk.𝒟.s n a) = 𝒬.o J n a := by
  rw [Pk.hD.hs, Pk.hE.s, Pk.hC.s]
theorem coeffBaseChange_scalar (Pk : CochainPackage 𝒬 J Γ Z η c) (Pk' : CochainPackage 𝒬 J' Γ Z η' c) (f : A →+* A') (ρ : _) (hρ : 𝒬.IsCoeffBaseChange J J' f ρ) (n : ℕ) (a : A) :
    ρ n (Pk.𝒟.s n a) = Pk'.𝒟.s n (f a) := by
  obtain ⟨ρ', h1, h2, -⟩ := hρ n
  have inj : Function.Injective (InvariantRing.val (𝒬.R J' n) (NormFunctor.WQ q m)) := Subtype.val_injective
  apply inj
  rw [h1, invR_val_scalar, invR_val_scalar, h2]
theorem map_scalar_eq_scalar_map (Pk : CochainPackage 𝒬 J Γ Z η c) (Pk' : CochainPackage 𝒬 J' Γ Z η' c) (f : A →+* A') (ρ : _) (hρ : 𝒬.IsCoeffBaseChange J J' f ρ) (σ : Type) (a : A) :
    piMvPolynomialMap σ ρ (Pk.𝒟.al σ a) = Pk'.𝒟.al σ (f a) := by
  funext n
  show MvPolynomial.map (ρ n) (MvPolynomial.C (Pk.𝒟.s n a)) = MvPolynomial.C (Pk'.𝒟.s n (f a))
  rw [MvPolynomial.map_C, coeffBaseChange_scalar Pk Pk' f ρ hρ]
theorem mapTh (Pk : CochainPackage 𝒬 J Γ Z η c) (Pk' : CochainPackage 𝒬 J' Γ Z η' c) (f : A →+* A') (ρ : _) (hρ : 𝒬.IsCoeffBaseChange J J' f ρ) (σ : Type) (a : σ) (u : A) :
    piMvPolynomialMap σ ρ (Pk.𝒟.th a u) = Pk'.𝒟.th a (f u) := by
  unfold PrimeToPFunctor.th
  rw [map_sub, map_scalar_eq_scalar_map Pk Pk' f ρ hρ]
  congr 1
  funext n
  exact MvPolynomial.map_X (ρ n) a

theorem toQuot (hB : T.BaseCh) (hS : T.PtSurj) (f : A →ₐ[O] A') (Pk : CochainPackage 𝒬 J Γ Z η c) (Pk' : CochainPackage 𝒬 J' Γ Z (f ∘ η) c)
    (hJ : J ≤ J'.comap f) (hf : Function.Surjective f) {𝒢 σ K : Type} [Group 𝒢] [Field K] (Y : Type) [MulAction Γ Y] (P : HeckeMonoidDatum Γ 𝒢 σ)
    (N : ProfiniteCoefficientModule A' P.Δ) (hN : IsTopologicallyNilpotentOn J' N) (a : σ) (u : A) (ζ : (∀ n, MvPolynomial σ (𝒬.WeylInvariantLevelRing J n)) →+* K)
    (hz : HeckeConeNonzeroAt Y Pk.𝒟 P (profiniteRestrictScalars (f : A →+* A') N) a u ζ) :
    ∃ (ρ : _) (ζ' : (∀ n, MvPolynomial σ (𝒬.WeylInvariantLevelRing J' n)) →+* K), 𝒬.IsCoeffBaseChange J J' (f : A →+* A') ρ ∧ ζ'.comp (piMvPolynomialMap σ ρ) = ζ ∧
      (∀ x, ζ' (Pk'.𝒟.al σ (f x)) = ζ (Pk.𝒟.al σ x)) ∧ HeckeConeNonzeroAt Y Pk'.𝒟 P N a (f u) ζ' := by
  obtain ⟨ρ, hρ, hs, hT⟩ := hB O A Γ F ℋ Z l q m h U Λ 𝒬 J η c Pk A' J' f Pk' hJ
  obtain ⟨j, hj⟩ := hz
  obtain ⟨-, ε, hε⟩ := hT 𝒢 σ Y P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp (profiniteRestrictScalars (f : A →+* A') N) N (AddEquiv.refl _) [Pk.𝒟.th a u] j hN
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => Iff.rfl)
  obtain ⟨ζ', h1, h2⟩ := hS _ _ _ _ K (piMvPolynomialMap σ ρ) ε ζ (mapSurj σ ρ fun n => (hs hf n).1) hε hj
  refine ⟨ρ, ζ', hρ, h1, fun x => ?_, j, ?_⟩
  · rw [← h1]
    exact congrArg ζ' (map_scalar_eq_scalar_map Pk Pk' _ ρ hρ σ x).symm
  · have e := mapTh Pk Pk' _ ρ hρ σ a u
    have e' : Pk'.𝒟.th a (f u) = piMvPolynomialMap σ ρ (Pk.𝒟.th a u) := e.symm
    rw [e']
    exact h2
end pk

theorem radNz (hR : T.VanishingTransferOfFactorisation) (hO : T.TwOf) (hL : T.TwLaw) (hM : T.HeckeOperatorMultiplicativity) {A Γ 𝒢 σ K : Type} [CommRing A] [Group Γ] [Group 𝒢] [Field K]
    {U : Ultrafilter ℕ} {R : ℕ → Type} [∀ n, CommRing (R n)] (Y : Type) [MulAction Γ Y] (𝒳 : PrimeToPFunctor A Γ U R) (P : HeckeMonoidDatum Γ 𝒢 σ) (D : ℕ)
    (hD : 𝒳.HasBoundedCohomology (Y := Y) P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp D) (M M₀ : ProfiniteCoefficientModule A P.Δ) (a b : σ) (e : ℕ) (u : A)
    (ζ : (∀ n, MvPolynomial σ (R n)) →+* K) (Kp Km : Subgroup 𝒢) (Tp : Submonoid 𝒢) (hI : IwahoriFactorization P.K Kp Km Tp) (ha : (P.t a : 𝒢) ∈ Tp)
    (hb : (P.t b : 𝒢) = (P.t a : 𝒢) ^ e) (hu : ζ (𝒳.al σ u) ≠ 0) (hr : FactorsThroughEquivariantly (P.t b) M M₀) (hz : HeckeConeNonzeroAt Y 𝒳 P M a u ζ) :
    HeckeConeNonzeroAt Y 𝒳 P M₀ a u ζ := by
  have := RingHom.ker_isPrime ζ
  obtain ⟨j, hj⟩ := hz
  exact ⟨j, fun h => hj (hR hO hL A Γ 𝒢 σ Y U R 𝒳 P _ _ D hD M M₀ a b e u (RingHom.ker ζ) hu hr
    (hM A Γ 𝒢 σ Y U R 𝒳 P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp Kp Km Tp a b e hI ha hb) j h)⟩

theorem occurs_in_tower_of_nonzero (hK : T.PatchedFunctorToTowerLimit) {A Γ 𝒢 Δ Tp K : Type} [CommRing A] [Group Γ] [Group 𝒢] [Monoid Δ] [One Tp] [Field K] (Y : Type) [MulAction Γ Y]
    {U : Ultrafilter ℕ} {R : ℕ → Type} [∀ n, CommRing (R n)] (𝒳 : PrimeToPFunctor A Γ U R) (P : HeckeMonoidDatum Γ 𝒢 Tp) (e : P.Δ ≃* Δ) (𝔇 : PatchedFunctor A Δ Tp U) φ ε
    (t : Tp) (u : A) (p : ℕ) (𝒦 : DeltaFunctor (𝔇.Tr p) (ProfiniteCoefficientModule A Δ)) (M : ProfiniteCoefficientModule A Δ) (z : 𝔇.Tr p →+* K) [(RingHom.ker z).IsPrime]
    (hP : IsPatchedFunctor (Y := Y) 𝒳 P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp e 𝔇 φ ε) (hl : ∀ j, Nonempty (𝒦.K j M ≃ₗ[𝔇.Tr p]
      LocalizedModule (Submonoid.powers ((p : ℕ) : ∀ n, 𝔇.H n)) (Pk.FiniteSlopeCohomologyLimit 𝔇 t u M j))) (hv : ¬ 𝒦.Van (RingHom.ker z) M) :
    HeckeConeNonzeroAt Y 𝒳 P (resP e.toMonoidHom M) t u (z.comp ((algebraMap (∀ n, 𝔇.H n) (𝔇.Tr p)).comp (RingEquiv.piCongrRight φ).toRingHom)) ∧
    ∀ a, (z.comp ((algebraMap (∀ n, 𝔇.H n) (𝔇.Tr p)).comp (RingEquiv.piCongrRight φ).toRingHom)) (𝒳.al Tp a) = z (𝔇.alg p a) := by
  constructor
  · have h := hK A Γ 𝒢 Δ Tp Y U R 𝒳 P _ _ e 𝔇 φ ε t u p 𝒦 M (RingHom.ker z) hP hl
    rw [h, RingHom.comap_ker] at hv
    exact not_forall.1 hv
  · intro a
    refine congrArg (fun x => z (algebraMap (∀ n, 𝔇.H n) (𝔇.Tr p) x)) (funext fun n => ?_)
    exact (hP.s n a).symm
end RadiusChangeAbstract
end Classicality
end
end
section

open ChangeOfWeight Filter CategoryTheory NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation
open ArithmeticGroupCohomology (GLa GLq localComponentGL)
open IwahoriModel (Rank)
open NormFunctor (LvJ IsHyperspecialOutsideLevel)
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace RadicalPointExistence
open PointExistenceSteps RadiusChangeAbstract

section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U}
  {𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)} {J : LvJ L Rank.r} {hA : ℕ} [IsLocalRing (PS E hA)] {O' : Subring E} {LB : LocalDataAtP O'}
  {𝔇 : PatchedFunctor (PS E hA) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ U} (W : ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇)
theorem equiv_torus_class_eq (δ : LB.IwahoriTorusMonoid) (a) (h : (W.D.φ δ : W.LA.G LB.m) = W.LA.tor a) : W.e (W.P.t (LB.cls δ)) = δ := by
  have : W.P.t (LB.cls δ) = W.e.symm δ := Subtype.ext (by
    rw [W.tcl δ a h, ← h, ← W.he (W.e.symm δ), MulEquiv.apply_symm_apply])
  rw [this, MulEquiv.apply_symm_apply]
theorem phiPow (s : ℕ) : (W.D.φ (⟨LB.t0, LB.t0_mem⟩ ^ s : LB.IwahoriTorusMonoid) : W.LA.G LB.m) =
    W.LA.tor fun v i => (s : ℤ) * ((LB.m - 1 - i.val : ℕ) : ℤ) := by
  rw [torPow W.LA (fun _ i => ((LB.m - 1 - i.val : ℕ) : ℤ)) s, map_pow, SubmonoidClass.coe_pow, dict_map_t0_eq_tor]
theorem tPow (s : ℕ) : (W.P.t (LB.cls (⟨LB.t0, LB.t0_mem⟩ ^ s)) : W.LA.G LB.m) = (W.P.t LB.t0c : W.LA.G LB.m) ^ s := by
  rw [W.tcl _ _ (phiPow W s), torPow W.LA (fun _ i => ((LB.m - 1 - i.val : ℕ) : ℤ)) s]
  exact congrArg (· ^ s) (W.tcl _ _ (dict_map_t0_eq_tor W.D)).symm
end

section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  [IsDiscreteValuationRing (OE E)] {Λ : AuxiliaryLocalData L l q U} {𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)} {ix : ∀ n, 𝒬.I n → AdelicSymplecticBasics.Pl L × ℕ × Bool}
  {J : LvJ L Rank.r} {S : Finset (AdelicSymplecticBasics.Pl L)}
  {hA hB : ℕ} [IsLocalRing (PS E hA)] {O' : Subring E} [IsLocalRing O'] {LB : LocalDataAtP O'} {𝔇 : PatchedFunctor (PS E hA) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ U}
  {W : ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇} {ϖ : OE E} {s : ℕ} [Algebra (PS E hA) (PS E hB)] [IsScalarTower (OE E) (PS E hA) (PS E hB)]
  [Algebra O' (PS E hB)] {lam i : LB.Emb → Fin LB.m → ℤ} {M : ProfiniteCoefficientModule (PS E hA) LB.IwahoriTorusMonoid} {u : PS E hA} {𝒦 : DeltaFunctor (𝔇.Tr l) (ProfiniteCoefficientModule (PS E hA) LB.IwahoriTorusMonoid)}
  {z : 𝔇.Tr l →+* Ql l} {f : PS E hA →ₐ[OE E] OE E} {w₀ : AdelicSymplecticBasics.Pl L} [(RingHom.ker z).IsPrime] [IsLocalRing (PS E hB)]
  (hy : FramePointStatements.Hy l E L q U Λ 𝒬 ix J S hA hB O' LB 𝔇 W ϖ s lam i M u 𝒦 z f w₀)
include hy

theorem exRad (hLR : T.LocRad) : ∃ (χ : LB.IwahoriTorusMonoid →* OE E) (C : ℕ)
    (𝔞 : MonoidActionMatrices (PowerSeries (OE E)) (W.LA.IwahoriDominantMonoid LB.m) (W.LA.MonomialExponent LB.m) (PowerSeries.C ϖ) LocalDataAtPrime.deg C) (M₀ : ProfiniteCoefficientModule (PS E hB) (W.LA.IwahoriDominantMonoid LB.m)),
    LocRadD LB W.LA W.D s (PS E hA) (PS E hB) (algebraMap _ _) (MvPowerSeries.C.comp PowerSeries.constantCoeff) lam i M χ C ϖ 𝔞 M₀ := by
  have hC : ∀ x, algebraMap (PS E hA) (PS E hB) (MvPowerSeries.C x) = MvPowerSeries.C x := fun x =>
    (IsScalarTower.algebraMap_apply (OE E) (PS E hA) (PS E hB) x).symm
  have hf₀ : ∀ x, (MvPowerSeries.C.comp PowerSeries.constantCoeff : PowerSeries (OE E) →+* PS E hB) (PowerSeries.C x) =
      MvPowerSeries.C x := fun x => by
    rw [RingHom.comp_apply, PowerSeries.constantCoeff_C]
  exact hLR l E O' LB W.LA W.D s hA ϖ (PS E hB) lam i M _ hy.fd hy.coefficientConditions hy.hyp hy.dv hy.sur inferInstance
    (NoZeroDivisors.to_isDomain _) (fun x => (hy.oe x).trans (hf₀ x).symm) (fun x => (hC x).trans (hf₀ x).symm)
    (by rw [hf₀]; exact fun h => hy.coefficientConditions.irr.ne_zero (MvPowerSeries.C_injective (h.trans (map_zero _).symm)))
    (by rw [RingHom.comp_apply, PowerSeries.constantCoeff_X, map_zero]) hy.dom hy.bad

theorem nonempty_cochainPackage_maximalIdeal (η : Fin q → PS E hB) (hη : ∀ a, η a ∈ maximalIdeal (PS E hB)) :
    Nonempty (CochainPackage 𝒬 (maximalIdeal (PS E hB)) (GLq L Rank.r) (AdelicGLBiSet L Rank.r) η (cStd (OE E) q Rank.r)) := by
  have hϖ : ϖ ∈ maximalIdeal (OE E) := hy.coefficientConditions.irr.not_isUnit
  have := smulCommClass_adelicGLBiSet L Rank.r
  exact (hy.pk (PS E hB) (maximalIdeal _) η hη (cMax hϖ)).2 Rank.r (GLa L Rank.r) (GLq L Rank.r)
    (AdelicGLBiSet L Rank.r) 𝒬 (cStd (OE E) q Rank.r) hy.rk (tameFree 𝒬 (adelicGLBiSet_eq_of_smul_eq L Rank.r)) (eqvStd _ _ _)

theorem exists_bound_patched (hF : T.BrF) (hG : T.GeneralLinearCohomologyBounds) : ∃ D, W.Pk.𝒟.HasBoundedCohomology (Y := GLLines L Rank.r) W.P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp D := by
  have hl : ((l : ℕ) : PS E hA) ∈ maximalIdeal (PS E hA) := by
    have := cMax (σ := Fin hA) hy.coefficientConditions.pm
    rwa [map_natCast] at this
  exact ⟨_, (hF _ _ _ _ _ U _ W.Pk.𝒟 W.P _ _).1 _ (hG L Rank.r l q q U Λ 𝒬 J S ix (OE E) (PS E hA) _ _ _ W.η _ W.Pk W.P W.j hy.rk hy.generalLinearData
    hy.gj W.generalLinearAtP₂ hy.eta_mem_maximalIdeal hl).1⟩

theorem exists_iwahori_factorization (hI : T.LocalIwahoriFactorisation) : ∃ Kp Km Tp, IwahoriFactorization W.P.K Kp Km Tp ∧ (W.P.t LB.t0c : W.LA.G LB.m) ∈ Tp := by
  obtain ⟨-, iw2, -, ⟨Kp, Km, iw4, -⟩, -⟩ := hI l (OE E) E ϖ W.LA hy.coefficientConditions LB.m
  obtain ⟨a, h1, h2⟩ := W.tor LB.t0c
  exact ⟨Kp, Km, _, by rw [W.kk]; exact iw4, (iw2 _).2 ⟨a, fun v => (h1 v).1, h2⟩⟩

theorem nzRad (hR : T.VanishingTransferOfFactorisation) (hO : T.TwOf) (hL : T.TwLaw) (hM : T.HeckeOperatorMultiplicativity) (hI : T.LocalIwahoriFactorisation) (hF : T.BrF) (hG : T.GeneralLinearCohomologyBounds)
    (ζA : (∀ n, MvPolynomial LB.IwahoriDoubleCoset₃ (𝒬.WeylInvariantLevelRing (maximalIdeal (PS E hA)) n)) →+* Ql l) (N : ProfiniteCoefficientModule (PS E hA) W.P.Δ)
    (n1 : HeckeConeNonzeroAt (GLLines L Rank.r) W.Pk.𝒟 W.P (resP W.e.toMonoidHom M) LB.t0c u ζA) (n2 : ∀ a, ζA (W.Pk.𝒟.al LB.IwahoriDoubleCoset₃ a) = (f a : Ql l))
    (hr : FactorsThroughEquivariantly (W.P.t (LB.cls (⟨LB.t0, LB.t0_mem⟩ ^ s))) (resP W.e.toMonoidHom M) N) : HeckeConeNonzeroAt (GLLines L Rank.r) W.Pk.𝒟 W.P N LB.t0c u ζA := by
  obtain ⟨D, bnd⟩ := exists_bound_patched hy hF hG
  obtain ⟨Kp, Km, Tp, h1, h2⟩ := exists_iwahori_factorization hy hI
  have hu : ζA (W.Pk.𝒟.al LB.IwahoriDoubleCoset₃ u) ≠ 0 := by
    rw [n2]
    exact fun h => hy.fu (Subtype.ext h)
  exact radNz hR hO hL hM (GLLines L Rank.r) W.Pk.𝒟 W.P D bnd _ N LB.t0c _ s u ζA Kp Km Tp h1 h2 (tPow W s) hu hr n1

theorem exists_occurring_point_of_nonzero (hK : T.PatchedFunctorToTowerLimit) : HeckeConeNonzeroAt (GLLines L Rank.r) W.Pk.𝒟 W.P (resP W.e.toMonoidHom M) LB.t0c u
      (z.comp ((algebraMap (∀ n, 𝔇.H n) (𝔇.Tr l)).comp (RingEquiv.piCongrRight W.φ).toRingHom)) ∧
    ∀ a, (z.comp ((algebraMap (∀ n, 𝔇.H n) (𝔇.Tr l)).comp (RingEquiv.piCongrRight W.φ).toRingHom)) (W.Pk.𝒟.al LB.IwahoriDoubleCoset₃ a) = (f a : Ql l) :=
  have h := occurs_in_tower_of_nonzero hK (GLLines L Rank.r) W.Pk.𝒟 W.P W.e 𝔇 W.φ W.ε LB.t0c u l 𝒦 M z W.pat hy.kl hy.nv
  ⟨h.1, fun a => (h.2 a).trans (hy.alg a)⟩
end

theorem exists_algHom_extending {O A B T K : Type} [CommRing O] [CommRing A] [CommRing B] [Algebra O A] [Algebra O B] [CommRing T] [Field K]
    (c : O →+* K) (hc : Function.Injective c) (gA : A →ₐ[O] B) (hs : Function.Surjective gA) (f : A →ₐ[O] O) (α : B →+* T) (ζ : T →+* K)
    (h : ∀ x, ζ (α (gA x)) = c (f x)) : ∃ g : B →ₐ[O] O, g.comp gA = f ∧ ∀ b, ζ (α b) = c (g b) := by
  have hk : RingHom.ker gA.toRingHom ≤ RingHom.ker f.toRingHom := fun x hx => by
    have h0 : gA x = 0 := hx
    have := h x
    rw [h0, map_zero, map_zero] at this
    exact hc (this.symm.trans (map_zero c).symm)
  refine ⟨AlgHom.liftOfSurjective gA hs f hk, AlgHom.liftOfSurjective_comp _ _ _ _, fun b => ?_⟩
  obtain ⟨x, rfl⟩ := hs b
  rw [h, AlgHom.liftOfSurjective_apply]

theorem towSurj {O A B : Type} [CommRing O] [CommRing A] [CommRing B] [Algebra O A] [Algebra O B] [Algebra A B] [IsScalarTower O A B]
    (h : Function.Surjective (algebraMap A B)) : Function.Surjective (IsScalarTower.toAlgHom O A B) := h

theorem maxLeA {O A B : Type} [CommRing O] [CommRing A] [CommRing B] [Algebra O A] [Algebra O B] [IsLocalRing A] [IsLocalRing B]
    (g : A →ₐ[O] B) (h : Function.Surjective g) : maximalIdeal A ≤ (maximalIdeal B).comap g := maxLe (g : A →+* B) h

theorem nilTw {B Δ Δ' : Type} [CommRing B] [Monoid Δ] [Monoid Δ'] {I : Ideal B} {M : ProfiniteCoefficientModule B Δ} (χ : Δ' →* B) (φ : Δ' →* Δ)
    (h : IsTopologicallyNilpotentOn I M) : IsTopologicallyNilpotentOn I (twP χ (resP φ M)) := h

theorem radPtOf (hK : T.PatchedFunctorToTowerLimit) (hR : T.VanishingTransferOfFactorisation) (hO : T.TwOf) (hL : T.TwLaw) (hM : T.HeckeOperatorMultiplicativity) (hI : T.LocalIwahoriFactorisation) (hF : T.BrF) (hG : T.GeneralLinearCohomologyBounds)
    (hB : T.BaseCh) (hS : T.PtSurj) (hLR : T.LocRad) : RadPt := by
  intro _ l _ E L _ _ q U _ Λ 𝒬 ix J S hA hB' _ O' _ LB 𝔇 W ϖ s _ _ _ lam i M u 𝒦 z f w₀ _ _ hy f₀ gA
  obtain ⟨χ, C, 𝔞, M₀, hD⟩ := exRad hy hLR
  have hsur : Function.Surjective gA := towSurj hy.sur
  have hle : maximalIdeal (PS E hA) ≤ (maximalIdeal (PS E hB')).comap gA := maxLeA gA hsur
  refine Nonempty.elim (nonempty_cochainPackage_maximalIdeal hy (gA ∘ W.η) (fun a => Ideal.mem_comap.1 (hle (hy.eta_mem_maximalIdeal a)))) fun PkB => ?_
  have n1 := exists_occurring_point_of_nonzero hy hK
  have n3 := nzRad hy hR hO hL hM hI hF hG _ _ n1.1 n1.2
    (radTr (gA : PS E hA →+* PS E hB') (f₀.comp PowerSeries.C).toMonoidHom χ W.D.φ W.e.toMonoidHom M M₀ _ _ (equiv_torus_class_eq W _ _ (phiPow W s)) hD.rad)
  have hq := toQuot hB hS gA W.Pk PkB hle hsur (GLLines L Rank.r) W.P
    (twP (((f₀.comp PowerSeries.C).toMonoidHom).comp (χ.comp W.e.toMonoidHom)) (resP (W.D.φ.comp W.e.toMonoidHom) M₀))
    (nilTw _ _ (nilMono hD.mono)) LB.t0c u _ n3
  refine Exists.elim hq fun ρ hq => Exists.elim hq fun ζ r => ?_
  have hg := exists_algHom_extending (OE E).subtype Subtype.val_injective gA hsur f (PkB.𝒟.al LB.IwahoriDoubleCoset₃) ζ fun x => (r.2.2.1 x).trans (n1.2 x)
  refine Exists.elim hg fun g hg => ?_
  exact ⟨χ, C, 𝔞, M₀, PkB, ρ, g, ζ, hD, r.1, hg.1, r.2.1, hg.2, r.2.2.2⟩
end RadicalPointExistence
end Classicality
end
end
section

open ChangeOfWeight IsLocalRing LocalLiftingRing
noncomputable section
namespace PhiModuleTheory.LocalHeckeOperatorComparison

variable {l : ℕ} [Fact l.Prime] {E : Cf l} {O' : Subring E} {LB : LocalDataAtP O'} {LA : Classicality.LocalDataAtPrime l (OE E) E}
  (D : PhiModuleTheory.D.LocalDataDictionary O' LB LA)

theorem phi_val (δ : LB.IwahoriTorusMonoid) (v : LA.V) (i j : Fin LB.m) :
    (((D.φ δ : LA.G LB.m) v).val i j) = ((D.op ((δ : LB.IntegralMatrix₂) i j) v : LA.Ov v) : LA.K v) := D.φ_eq δ v i j

theorem op_ext {x y : LB.Op} (h : ∀ v, ((D.op x v : LA.Ov v) : LA.K v) = ((D.op y v : LA.Ov v) : LA.K v)) : x = y :=
  D.op.injective (funext fun v => Subtype.ext (h v))

theorem lower_mem {x : LB.Op} (h : ∀ v, ((D.op x v : LA.Ov v) : LA.K v) * ((LA.ϖ v)⁻¹ : (LA.K v)ˣ) ∈ LA.Ov v) :
    x ∈ Ideal.span {LB.ϖp} := by
  refine Ideal.mem_span_singleton'.2 ⟨D.op.symm fun v => ⟨_, h v⟩, op_ext D fun v => ?_⟩
  rw [map_mul, RingEquiv.apply_symm_apply]
  show ((D.op x v : LA.Ov v) : LA.K v) * ((LA.ϖ v)⁻¹ : (LA.K v)ˣ) * ((D.op LB.ϖp v : LA.Ov v) : LA.K v) = _
  rw [D.op_ϖ, mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]

theorem mem_iwS_of_map_mem_iwahori [IsDiscreteValuationRing (OE E)] {ϖ : OE E} (hO : Classicality.CoefficientRingConditions l (OE E) E ϖ) {δ : LB.IwahoriTorusMonoid}
    (h : (D.φ δ : LA.G LB.m) ∈ LA.SemilocalIwahoriSubgroup LB.m) : (δ : LB.IntegralMatrix₂) ∈ LB.IwahoriSet₂ := by
  have hm := ((Classicality.locIw_holds l (OE E) E ϖ LA hO LB.m).1 _).1 h
  refine ⟨?_, fun i j hij => lower_mem D fun v => ?_⟩
  · let δ' : LB.IntegralMatrix₂ := fun i j => D.op.symm fun v => ⟨((D.φ δ : LA.G LB.m) v)⁻¹.val i j, (hm v i j).2.1⟩
    refine Matrix.isUnit_det_of_right_inverse (B := δ') ?_
    ext i j
    refine op_ext D fun v => ?_
    have e1 : ((D.op (((δ : LB.IntegralMatrix₂) * δ') i j) v : LA.Ov v) : LA.K v) =
        ∑ k, (((D.φ δ : LA.G LB.m) v).val i k) * ((D.φ δ : LA.G LB.m) v)⁻¹.val k j := by
      simp only [Matrix.mul_apply, map_sum, map_mul, Finset.sum_apply, Pi.mul_apply]
      push_cast
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [phi_val D]
      simp [δ']
    rw [e1, ← Matrix.mul_apply, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.one_apply_ne hij]
  · rw [← phi_val D]
    exact (hm v i j).2.2 hij

theorem tor_entry {a : LA.V → Fin LB.m → ℤ} {δ : LB.IwahoriTorusMonoid} (h : (D.φ δ : LA.G LB.m) = LA.tor a) (v : LA.V)
    (i j : Fin LB.m) : ((D.op ((δ : LB.IntegralMatrix₂) i j) v : LA.Ov v) : LA.K v) =
      Matrix.diagonal (fun k => ((LA.ϖ v ^ a v k : (LA.K v)ˣ) : LA.K v)) i j := by
  rw [← phi_val D, h]
  rfl

theorem offDiag_eq_zero_of_map_eq_tor {a : LA.V → Fin LB.m → ℤ} {δ : LB.IwahoriTorusMonoid} (h : (D.φ δ : LA.G LB.m) = LA.tor a) {i j : Fin LB.m}
    (hij : i ≠ j) : (δ : LB.IntegralMatrix₂) i j = 0 :=
  op_ext D fun v => by rw [tor_entry D h, Matrix.diagonal_apply_ne _ hij, map_zero]; rfl

theorem tor_diag {a : LA.V → Fin LB.m → ℤ} {δ : LB.IwahoriTorusMonoid} (h : (D.φ δ : LA.G LB.m) = LA.tor a) :
    (δ : LB.IntegralMatrix₂) = Matrix.diagonal fun k => (δ : LB.IntegralMatrix₂) k k := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · rw [Matrix.diagonal_apply_ne _ hij, offDiag_eq_zero_of_map_eq_tor D h hij]

theorem zpow_nonneg (v : LA.V) {a : ℤ} (hmem : ((LA.ϖ v ^ a : (LA.K v)ˣ) : LA.K v) ∈ LA.Ov v) : 0 ≤ a := by
  by_contra hn
  push Not at hn
  obtain ⟨n, hn'⟩ : ∃ n : ℕ, a = -((n : ℤ) + 1) := ⟨(-a - 1).toNat, by omega⟩
  have e : ((LA.ϖ v)⁻¹ : (LA.K v)ˣ).val = ((LA.ϖ v ^ a : (LA.K v)ˣ) : LA.K v) * (LA.ϖ v : LA.K v) ^ n := by
    rw [hn', ← Units.val_pow_eq_pow_val, ← Units.val_mul, zpow_neg]
    congr 1
    group
  exact (LA.mem v).2 (e ▸ mul_mem hmem (pow_mem (LA.mem v).1 n))

theorem tor_nonneg {a : LA.V → Fin LB.m → ℤ} {δ : LB.IwahoriTorusMonoid} (h : (D.φ δ : LA.G LB.m) = LA.tor a) (v : LA.V)
    (k : Fin LB.m) : 0 ≤ a v k := by
  refine zpow_nonneg v ?_
  rw [← Matrix.diagonal_apply_eq (fun k => ((LA.ϖ v ^ a v k : (LA.K v)ˣ) : LA.K v)) k, ← tor_entry D h]
  exact (D.op ((δ : LB.IntegralMatrix₂) k k) v).2

theorem tor_val {a : LA.V → Fin LB.m → ℤ} {δ : LB.IwahoriTorusMonoid} (h : (D.φ δ : LA.G LB.m) = LA.tor a) (v : LA.V)
    (k : Fin LB.m) : ((D.op ((δ : LB.IntegralMatrix₂) k k) v : LA.Ov v) : LA.K v) = (LA.ϖ v : LA.K v) ^ (a v k).toNat := by
  rw [tor_entry D h, Matrix.diagonal_apply_eq]
  conv_lhs => rw [← Int.toNat_of_nonneg (tor_nonneg D h v k)]
  rw [zpow_natCast, Units.val_pow_eq_pow_val]

theorem tor_tau {a : LA.V → Fin LB.m → ℤ} {δ : LB.IwahoriTorusMonoid} (h : (D.φ δ : LA.G LB.m) = LA.tor a) (e : LB.Emb)
    (k : Fin LB.m) : LB.τ e ((δ : LB.IntegralMatrix₂) k k) = LB.τ e LB.ϖp ^ (a (LA.pl (D.em e)) k).toNat := by
  refine Subtype.ext ?_
  rw [Subring.coe_pow, D.τ_eq, D.τ_eq, tor_val D h, D.op_ϖ, map_pow]

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
include D in
theorem tau_div (hO : ∀ o₁ o₂ : OE E, algebraMap (OE E) E o₁ = algebraMap (OE E) E o₂ → o₁ = o₂)
    (e : LB.Emb) (x : LB.Op) (k : ℕ) (hx : x ∣ LB.ϖp ^ k) :
    ∃ u : O'ˣ, ∃ j : ℕ, LB.τ e x = u * LB.τ e LB.ϖp ^ j := by
  obtain ⟨y, hy⟩ := hx
  set v := LA.pl (D.em e)
  have hz : ((D.op x v : LA.Ov v) : LA.K v) ≠ 0 := by
    intro h0
    have h1 : ((D.op (LB.ϖp ^ k) v : LA.Ov v) : LA.K v) = (LA.ϖ v : LA.K v) ^ k := by
      rw [map_pow, Pi.pow_apply, SubmonoidClass.coe_pow, D.op_ϖ]
    rw [hy, map_mul, Pi.mul_apply, MulMemClass.coe_mul, h0, zero_mul] at h1
    exact pow_ne_zero k (Units.ne_zero _) h1.symm
  obtain ⟨j, u, hu, hu', hzu⟩ := LA.fac v (Units.mk0 _ hz)
  have hj : 0 ≤ j := by
    refine zpow_nonneg v ?_
    have : ((LA.ϖ v ^ j : (LA.K v)ˣ) : LA.K v) = ((D.op x v : LA.Ov v) : LA.K v) * (u⁻¹ : (LA.K v)ˣ) := by
      rw [← Units.val_mk0 hz, hzu, Units.val_mul, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
    rw [this]
    exact mul_mem (D.op x v).2 hu'
  obtain ⟨o₁, ho₁⟩ := LA.τint (D.em e) _ hu
  obtain ⟨o₂, ho₂⟩ := LA.τint (D.em e) _ hu'
  have h12 : o₁ * o₂ = 1 := hO _ _ (by
    rw [map_mul, ho₁, ho₂, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one, map_one])
  refine ⟨⟨D.oe o₁, D.oe o₂, by rw [← map_mul, h12, map_one], by rw [← map_mul, mul_comm, h12, map_one]⟩, j.toNat, ?_⟩
  refine Subtype.ext ?_
  rw [D.τ_eq, Subring.coe_mul, Subring.coe_pow, D.τ_eq, D.op_ϖ]
  show _ = ((D.oe o₁ : O') : E) * _
  rw [D.coe_integerMap_eq_algebraMap, ho₁, ← Units.val_mk0 hz, hzu, Units.val_mul, map_mul, mul_comm]
  congr 1
  conv_lhs => rw [← Int.toNat_of_nonneg hj]
  rw [zpow_natCast, Units.val_pow_eq_pow_val, map_pow]

section loc
variable [IsDiscreteValuationRing (OE E)] {ϖ : OE E} (hO : Classicality.CoefficientRingConditions l (OE E) E ϖ)
include hO

theorem algebraMap_integers_inj : ∀ o₁ o₂ : OE E, algebraMap (OE E) E o₁ = algebraMap (OE E) E o₂ → o₁ = o₂ :=
  fun _ _ h => (hO.frac.injective (R := OE E) (K := E)) h

include D in
theorem isAdicComplete_span_oe : IsAdicComplete (Ideal.span {(D.oe ϖ : O')}) O' := by
  have h1 : IsAdicComplete (maximalIdeal (OE E)) (OE E) := hO.cpl
  have h2 : maximalIdeal (OE E) = Ideal.span {ϖ} := (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hO.irr
  rw [h2] at h1
  have := (IsAdicComplete.congr_ringEquiv (Ideal.span {ϖ}) D.oe).2 h1
  rwa [Ideal.map_span, Set.image_singleton] at this

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
theorem locH_of_dvd_uniformiser [IsLocalRing O'] {s : ℕ} (hh : PhiModuleTheory.D.Hyp LB s) (hdiv : ∀ e, D.oe ϖ ∣ LB.τ e LB.ϖp) :
    ChangeOfWeight.LoFn.LocalBaseHypotheses LB (D.oe ϖ) where
  jacP := hh.hJ
  uniformizer_mem_nonZeroDivisors := hh.hϖ
  tauNe := hh.hτ
  tauNu := hh.hτu
  isAdicComplete_emb := hh.cpl
  inSpan e := Ideal.mem_span_singleton.2 (hdiv e)
  inMax := by
    rw [mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    exact hO.irr.not_isUnit (by simpa using hu.map D.oe.symm)
  tauDiv := tau_div D (algebraMap_integers_inj hO)

theorem lowUp [IsLocalRing O'] {s : ℕ} (hh : PhiModuleTheory.D.Hyp LB s) (hdiv : ∀ e, D.oe ϖ ∣ LB.τ e LB.ϖp)
    (S : Finset LB.Emb) : ChangeOfWeight.LoFn.LowUp LB s S :=
  haveI := isAdicComplete_span_oe D hO
  ChangeOfWeight.LoFn.lowUp_of ChangeOfWeight.claimMatHolds (locH_of_dvd_uniformiser D hO hh hdiv) hh.one S

end loc

end PhiModuleTheory.LocalHeckeOperatorComparison
end
end
section

open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.IwahoriLUDecomposition ChangeOfWeight.LowerUpperIntegrality ChangeOfWeight.GoodLowerTriangular ChangeOfWeight.LoFn PhiModuleTheory.D PhiModuleTheory.O.TwistedExponentWeight IsLocalRing LocalLiftingRing
noncomputable section
namespace PhiModuleTheory.TwistExponentCharacter

section pt
variable {F : Type} [Field F] {O : Subring F} [IsLocalRing O] {L : LocalDataAtP O} {s : ℕ} {S : Finset L.Emb}
  (lam i : L.Emb → Fin L.m → ℤ)

theorem twExp_indep (hh : Hyp L s) (hU : LowUp L s S) {γ : L.IntegralMatrix₂} (hγ : γ ∈ L.IwahoriTorusMonoid) (p p' : Pt L s S) (e : S) :
    twExp lam i γ p e = twExp lam i γ p' e := by
  induction hγ using Submonoid.closure_induction generalizing p p' with
  | mem x hx =>
    rcases hx with hx | ⟨d, n, hd, hn, rfl⟩
    · rw [twistExponent_eq_zero_of_mem_iwahori lam i hh hx, twistExponent_eq_zero_of_mem_iwahori lam i hh hx]
    · unfold twExp
      rw [PhiModuleTheory.D.IwahoriMonoidCharacter.tor_low hh.hJ hh.hϖ hh.hτ hh.hτu hd hn p e,
        PhiModuleTheory.D.IwahoriMonoidCharacter.tor_low hh.hJ hh.hϖ hh.hτ hh.hτu hd hn p' e]
  | one => rw [twExp_one lam i hh, twExp_one lam i hh]
  | mul x y hx hy ihx ihy =>
    rw [twExp_mul lam i hh hU hx hy p e, twExp_mul lam i hh hU hx hy p' e, ihx (ptAct y p) (ptAct y p'), ihy p p']

omit [IsLocalRing O] in
theorem twExp_self (γ : L.IntegralMatrix₂) (p : Pt L s S) (e : S) : twExp i i γ p e = 0 := by
  unfold twExp
  simp

def twistFactor (p₀ : Pt L s S) (γ : L.IntegralMatrix₂) : O := ∏ e : S, L.τ e L.ϖp ^ (twExp lam i γ p₀ e).toNat

theorem twistFactor_one (hh : Hyp L s) (p₀ : Pt L s S) : twistFactor lam i p₀ 1 = 1 := by
  simp [twistFactor, twExp_one lam i hh]

theorem twistFactor_mul (hh : Hyp L s) (hU : LowUp L s S) (hi : ∀ e, PhiModuleTheory.O.DomLe (i e) (lam e)) (p₀ : Pt L s S)
    {γ γ' : L.IntegralMatrix₂} (hγ : γ ∈ L.IwahoriTorusMonoid) (hγ' : γ' ∈ L.IwahoriTorusMonoid) : twistFactor lam i p₀ (γ * γ') = twistFactor lam i p₀ γ * twistFactor lam i p₀ γ' := by
  unfold twistFactor
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [twExp_mul lam i hh hU hγ hγ' p₀ e, twExp_indep lam i hh hU hγ (ptAct γ' p₀) p₀ e,
    Int.toNat_add (twExp_nonneg lam i hh hU hi hγ p₀ e) (twExp_nonneg lam i hh hU hi hγ' p₀ e), pow_add]

theorem twW_eq_mul_twistFactor {B : Type} [CommRing B] [Algebra O B] (hh : Hyp L s) (hU : LowUp L s S) (p₀ : Pt L s S)
    {γ : L.IntegralMatrix₂} (hγ : γ ∈ L.IwahoriTorusMonoid) (p : Pt L s S) :
    PhiModuleTheory.O.twW L s S B lam i γ p = PhiModuleTheory.O.twW L s S B i i γ p * algebraMap O B (twistFactor lam i p₀ γ) := by
  rw [twistedWeight_eq_kappaPow, twistedWeight_eq_kappaPow, twistFactor, map_prod]
  simp only [twExp_self, Int.toNat_zero, pow_zero, Finset.prod_const_one, mul_one, map_pow]
  congr 1
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [twExp_indep lam i hh hU hγ p p₀ e]

omit [IsLocalRing O] in
theorem lowB_diagonal₂ {d : Fin L.m → L.Op} (p : Pt L s S) (e : S) (hne : ∀ k, ((L.τ e (d k) : O) : F) ≠ 0) :
    lowB (Matrix.diagonal d) p e = embeddedMatrix (Matrix.diagonal d) e := by
  set D : Fin L.m → F := fun k => ((L.τ e (d k) : O) : F) with hD
  have hg : embeddedMatrix (Matrix.diagonal d) e = Matrix.diagonal D := by
    rw [embeddedMatrix, PhiModuleTheory.D.IwahoriMonoidCharacter.mapM_diag]
    ext i j
    simp [omap, Matrix.diagonal_apply, hD]
    split_ifs <;> simp
  have hP := isUni_pointMatrix p e
  refine (upper_lower_factors_eq_of_eq_mul (N := Matrix.diagonal D * PointMatrix p e * Matrix.diagonal D⁻¹) ?_ ?_ ?_).2.trans hg.symm
  · refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]
      rw [hP.1 hij]; simp
    · simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, hP.2 i, Pi.inv_apply]
      rw [mul_one, mul_inv_cancel₀ (hne i)]
  · refine ⟨Matrix.blockTriangular_diagonal _, fun i => ?_⟩
    rw [Matrix.diagonal_apply_eq]
    exact mem_nonZeroDivisors_of_ne_zero (hne i)
  · rw [hg, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
    have : (fun i => D⁻¹ i * D i) = fun _ => (1 : F) := funext fun i => by simp only [Pi.inv_apply]; exact inv_mul_cancel₀ (hne i)
    rw [this, Matrix.diagonal_one, Matrix.mul_one]

theorem twExp_diag (hh : Hyp L s) {d : Fin L.m → L.Op} {n : Fin L.m → ℕ} (e : S)
    (hd : ∀ k, L.τ e (d k) = L.τ e L.ϖp ^ n k) (p : Pt L s S) :
    twExp lam i (Matrix.diagonal d) p e = ∑ k, (i e k.rev - lam e k.rev) * (n k : ℤ) := by
  have hne : ∀ k, ((L.τ e (d k) : O) : F) ≠ 0 := fun k => by
    rw [hd, Subring.coe_pow]; exact pow_ne_zero _ (PhiModuleTheory.O.DiagonalExponent.embedding_uniformizer_ne_zero hh e)
  unfold twExp
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [lowB_diagonal₂ p e hne, PhiModuleTheory.O.DiagonalExponent.tor_entry, hd k, Subring.coe_pow]
  have := PhiModuleTheory.O.UniformizerExponentSign.uniformizerExponent_eq (PhiModuleTheory.O.DiagonalExponent.embedding_uniformizer_ne_zero hh e) (hh.hτu e) 1 (n k)
  rw [Units.val_one, OneMemClass.coe_one, one_mul] at this
  rw [this]

end pt

section dict
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {O' : Subring E} [IsLocalRing O'] {LB : LocalDataAtP O'}
  {LA : Classicality.LocalDataAtPrime l (OE E) E} (D : PhiModuleTheory.D.LocalDataDictionary O' LB LA) {s : ℕ} (lam i : LB.Emb → Fin LB.m → ℤ)
  (hh : Hyp LB s) (hU : LowUp LB s Finset.univ) (hi : ∀ e, PhiModuleTheory.O.DomLe (i e) (lam e))
  (p₀ : Pt LB s Finset.univ)

def twistFactorCharacter : LB.IwahoriTorusMonoid →* OE E where
  toFun δ := D.oe.symm (twistFactor lam i p₀ (δ : LB.IntegralMatrix₂))
  map_one' := by simp [twistFactor_one lam i hh]
  map_mul' δ δ' := by
    simp only [Submonoid.coe_mul]
    rw [twistFactor_mul lam i hh hU hi p₀ δ.2 δ'.2, map_mul]

theorem oe_twistFactorCharacter (δ : LB.IwahoriTorusMonoid) : D.oe (twistFactorCharacter D lam i hh hU hi p₀ δ) = twistFactor lam i p₀ (δ : LB.IntegralMatrix₂) :=
  D.oe.apply_symm_apply _

theorem twistFactorCharacter_eq_one_of_mem_iwahori [IsDiscreteValuationRing (OE E)] {ϖ : OE E} (hO : Classicality.CoefficientRingConditions l (OE E) E ϖ) (δ : LB.IwahoriTorusMonoid)
    (h : (D.φ δ : LA.G LB.m) ∈ LA.SemilocalIwahoriSubgroup LB.m) : twistFactorCharacter D lam i hh hU hi p₀ δ = 1 := by
  refine D.oe.injective ?_
  rw [oe_twistFactorCharacter, map_one, twistFactor]
  simp [twistExponent_eq_zero_of_mem_iwahori lam i hh (PhiModuleTheory.LocalHeckeOperatorComparison.mem_iwS_of_map_mem_iwahori D hO h)]

theorem chi_tor (δ : LB.IwahoriTorusMonoid) (a : LA.V → Fin LB.m → ℤ) (h : (D.φ δ : LA.G LB.m) = LA.tor a) :
    algebraMap (OE E) E (twistFactorCharacter D lam i hh hU hi p₀ δ) =
      ∏ e, ((LB.τ e LB.ϖp : O') : E) ^ (∑ k : Fin LB.m, (i e k.rev - lam e k.rev) * a (LA.pl (D.em e)) k).toNat := by
  rw [← D.coe_integerMap_eq_algebraMap, oe_twistFactorCharacter, twistFactor]
  have hδ := PhiModuleTheory.LocalHeckeOperatorComparison.tor_diag D h
  have hex : ∀ e : (Finset.univ : Finset LB.Emb), twExp lam i (δ : LB.IntegralMatrix₂) p₀ e =
      ∑ k : Fin LB.m, (i e k.rev - lam e k.rev) * a (LA.pl (D.em e)) k := fun e => by
    rw [hδ, twExp_diag lam i hh e (fun k => PhiModuleTheory.LocalHeckeOperatorComparison.tor_tau D h e k) p₀]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Int.toNat_of_nonneg (PhiModuleTheory.LocalHeckeOperatorComparison.tor_nonneg D h _ k)]
  simp only [hex]
  rw [SubmonoidClass.coe_finsetProd]
  simp only [SubmonoidClass.coe_pow]
  exact Finset.prod_coe_sort Finset.univ (fun e => ((LB.τ e LB.ϖp : O') : E) ^
    (∑ k : Fin LB.m, (i e k.rev - lam e k.rev) * a (LA.pl (D.em e)) k).toNat)

theorem chi_split {B : Type} [CommRing B] [Algebra O' B] (f₀ : PowerSeries (OE E) →+* B)
    (hc : ∀ x, algebraMap O' B (D.oe x) = f₀ (PowerSeries.C x)) (δ : LB.IwahoriTorusMonoid) (p : Pt LB s Finset.univ) :
    PhiModuleTheory.O.twW LB s Finset.univ B lam i (δ : LB.IntegralMatrix₂) p =
      PhiModuleTheory.O.twW LB s Finset.univ B i i (δ : LB.IntegralMatrix₂) p * f₀ (PowerSeries.C (twistFactorCharacter D lam i hh hU hi p₀ δ)) := by
  rw [twW_eq_mul_twistFactor lam i hh hU p₀ δ.2 p, ← oe_twistFactorCharacter D lam i hh hU hi p₀, hc]

end dict

end PhiModuleTheory.TwistExponentCharacter
end
end
section

open ChangeOfWeight
noncomputable section
namespace PhiModuleTheory.RadiusChangeTwist

section
variable {A B Δ : Type} [CommRing A] [CommRing B] [Monoid Δ] {t : Δ}

theorem radD_restrictScalars (g : A →+* B) {M N : ProfiniteCoefficientModule B Δ} (h : Classicality.FactorsThroughEquivariantly t M N) : Classicality.FactorsThroughEquivariantly t (Classicality.profiniteRestrictScalars g M) (Classicality.profiniteRestrictScalars g N) := by
  obtain ⟨ι, ψ, hc, hψ, hr⟩ := h
  let ιl : (Classicality.profiniteRestrictScalars g M).X →ₗ[A] (Classicality.profiniteRestrictScalars g N).X :=
    { toFun := ι.1, map_add' := ι.1.map_add, map_smul' := fun a v => ι.1.map_smul (g a) v }
  let ψl : (Classicality.profiniteRestrictScalars g N).X →ₗ[A] (Classicality.profiniteRestrictScalars g M).X :=
    { toFun := ψ, map_add' := ψ.map_add, map_smul' := fun a v => ψ.map_smul (g a) v }
  exact ⟨⟨ιl, fun δ v => ι.2.1 δ v, ι.2.2⟩, ψl, hc, hψ, hr⟩

theorem radD_twist (χ : Δ →* B) {M N : ProfiniteCoefficientModule B Δ} (h : Classicality.FactorsThroughEquivariantly t M N) :
    Classicality.FactorsThroughEquivariantly t (Classicality.twP χ M) (Classicality.twP χ N) := by
  obtain ⟨ι, ψ, hc, hψ, hr⟩ := h
  have key : ∀ δ₁ δ₂ (v : N.X), χ δ₁ • M.act δ₁ (χ t • ψ (χ δ₂ • N.act δ₂ v)) =
      χ (δ₁ * t * δ₂) • M.act δ₁ (ψ (N.act δ₂ v)) := fun δ₁ δ₂ v => by
    rw [map_smul, map_smul, map_smul, smul_smul, smul_smul, map_mul, map_mul]
  refine ⟨⟨ι.1, fun δ v => ?_, ι.2.2⟩, χ t • ψ, fun i => ?_, fun v => ?_, fun δ₁ δ₂ δ₃ δ₄ ht v => ?_⟩
  · show ι.1 (χ δ • M.act δ v) = χ δ • N.act δ (ι.1 v)
    rw [map_smul]
    exact congrArg (χ δ • ·) (ι.2.1 δ v)
  · obtain ⟨k, hk⟩ := hc i
    exact ⟨k, fun v hv => Submodule.smul_mem _ _ (hk v hv)⟩
  · show χ t • ψ (ι.1 v) = χ t • M.act t v
    exact congrArg (χ t • ·) (hψ v)
  · show χ δ₁ • M.act δ₁ (χ t • ψ (χ δ₂ • N.act δ₂ v)) = χ δ₃ • M.act δ₃ (χ t • ψ (χ δ₄ • N.act δ₄ v))
    have e : χ (δ₁ * t * δ₂) • M.act δ₁ (ψ (N.act δ₂ v)) = χ (δ₃ * t * δ₄) • M.act δ₃ (ψ (N.act δ₄ v)) := by
      rw [ht, hr δ₁ δ₂ δ₃ δ₄ ht v]
    exact (key δ₁ δ₂ v).trans (e.trans (key δ₃ δ₄ v).symm)

theorem radD_of_linearEquiv {M M' N : ProfiniteCoefficientModule A Δ} (e : M'.X ≃ₗ[A] M.X) (hact : ∀ δ v, e (M'.act δ v) = M.act δ (e v))
    (hF : ∀ i v, v ∈ M'.F i ↔ e v ∈ M.F i) (h : Classicality.FactorsThroughEquivariantly t M N) : Classicality.FactorsThroughEquivariantly t M' N := by
  obtain ⟨ι, ψ, hc, hψ, hr⟩ := h
  have hact' : ∀ δ w, M'.act δ (e.symm w) = e.symm (M.act δ w) := fun δ w => by
    exact e.injective (by rw [hact, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply])
  refine ⟨⟨ι.1 ∘ₗ e.toLinearMap, fun δ v => ?_, fun i => ?_⟩, e.symm.toLinearMap ∘ₗ ψ, fun i => ?_, fun v => ?_,
    fun δ₁ δ₂ δ₃ δ₄ ht v => ?_⟩
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hact, ι.2.1]
  · obtain ⟨k, hk⟩ := ι.2.2 i
    exact ⟨k, fun v hv => hk _ ((hF k v).1 hv)⟩
  · obtain ⟨k, hk⟩ := hc i
    exact ⟨k, fun v hv => (hF i _).2 (by simpa using hk v hv)⟩
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hψ]
    rw [← hact, LinearEquiv.symm_apply_apply]
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hact', hr δ₁ δ₂ δ₃ δ₄ ht]

end

end PhiModuleTheory.RadiusChangeTwist
end
end
section

open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.LoFn PhiModuleTheory.D PhiModuleTheory.O.TwistedExponentWeight IsLocalRing LocalLiftingRing
noncomputable section
namespace PhiModuleTheory.MaximalIdealCompleteness

section
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {O' : Subring E} [IsLocalRing O'] {LB : LocalDataAtP O'}
  {LA : Classicality.LocalDataAtPrime l (OE E) E} (D : PhiModuleTheory.D.LocalDataDictionary O' LB LA) {s : ℕ} (i : LB.Emb → Fin LB.m → ℤ)
  {B : Type} [CommRing B] [Algebra O' B]

theorem twW_self_eq_prod_units_zpow (hh : Hyp LB s) {γ : LB.IntegralMatrix₂} (q : Pt LB s Finset.univ)
    (u : ↥(Finset.univ : Finset LB.Emb) → Fin LB.m → O'ˣ) (k : ↥(Finset.univ : Finset LB.Emb) → Fin LB.m → ℕ)
    (hq : ∀ e j, lowB γ q e j j = ((u e j : O') : E) * ((LB.τ e LB.ϖp : O') : E) ^ k e j) :
    PhiModuleTheory.O.twW LB s Finset.univ B i i γ q = algebraMap O' B ((∏ e, ∏ j,
      u e j ^ (fun (e' : LA.Emb) (k : Fin LB.m) => i (D.em.symm e') k.rev) (D.em e) j : O'ˣ) : O') := by
  have hup : upt γ q = fun x => u x.1 x.2 := funext fun x => by
    show upart _ (lowB γ q x.1 x.2 x.2) = _
    rw [hq]
    exact upart_eq (PhiModuleTheory.O.DiagonalExponent.embedding_uniformizer_ne_zero hh x.1) (hh.hτu x.1) _ _
  rw [twistedWeight_eq_kappaPow]
  simp only [PhiModuleTheory.TwistExponentCharacter.twExp_self, Int.toNat_zero, pow_zero, Finset.prod_const_one, mul_one, hup,
    Equiv.symm_apply_apply]
  rw [kapPow]
  simp only [MonoidHom.coe_mk, OneHom.coe_mk, Units.coe_prod, RingHom.toMonoidHom_eq_coe, map_prod]
  rw [Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun e _ => Finset.prod_congr rfl fun j _ => ?_
  rw [← map_zpow, Units.coe_map]
  rfl
end

section ring
variable {A B : Type} [CommRing A] [IsLocalRing A] [CommRing B] [IsLocalRing B] (g : A →+* B)
  (hg : Function.Surjective g)
include hg

theorem max_map : (maximalIdeal A).map g = maximalIdeal B := map_maximalIdeal_of_surjective g hg

theorem map_maximalIdeal_pow (k : ℕ) : ((maximalIdeal A) ^ k).map g = (maximalIdeal B) ^ k := by
  rw [Ideal.map_pow, max_map g hg]

theorem isAdicComplete_maximalIdeal_of_isAdicComplete [IsNoetherianRing B] (h : IsAdicComplete (maximalIdeal A) A) : IsAdicComplete (maximalIdeal B) B := by
  have : IsPrecomplete (maximalIdeal B) B := max_map g hg ▸ LocalLiftingRing.prec_surj g hg
  exact ⟨⟩

end ring

theorem row_null {A Δ B J : Type} [CommRing A] [Monoid Δ] [CommRing B] [Algebra A B] {ϖ : A} {𝔪 : Ideal A}
    {deg : J → ℕ} {K : Δ → J → J → B} (hK : Ker A Δ ϖ 𝔪 B J deg K) (δ : Δ) (j : J) :
    ChangeOfWeight.TateRestrictedSeries.IsNull (Ideal.span {algebraMap A B ϖ}) (K δ j) := fun k =>
  (hK.lev (deg j + k)).subset fun x hx => by
    by_contra hn
    apply hx
    simp only [Set.mem_ofPred_eq, not_le] at hn
    rw [Ideal.span_singleton_pow]
    exact Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ (by omega)) (hK.wt δ j x)

end PhiModuleTheory.MaximalIdealCompleteness
end
end
section

open ChangeOfWeight ChangeOfWeight.TateRestrictedSeries PhiModuleTheory.D
noncomputable section
namespace PhiModuleTheory.TwistIsomorphism

variable {A B Δ J : Type} [CommRing A] [CommRing B] [Algebra A B] [Monoid Δ] {ϖA : A} {𝔪A : Ideal A} {ϖB : B}
  {𝔪B : Ideal B} {deg : J → ℕ} {K K' : Δ → J → J → B} {M : ProfiniteCoefficientModule A Δ} {M' : ProfiniteCoefficientModule B Δ}
  {ε : M.X ≃ₗ[A] (J → B)} {ε' : M'.X ≃ₗ[B] (J → B)}

def isoE (ε : M.X ≃ₗ[A] (J → B)) (ε' : M'.X ≃ₗ[B] (J → B)) (χ : Δ →* B) :
    M.X ≃ₗ[A] (Classicality.profiniteRestrictScalars (algebraMap A B) (Classicality.twP χ M')).X where
  toFun v := ε'.symm (ε v)
  invFun w := ε.symm (ε' w)
  map_add' v w := by rw [map_add, map_add]; rfl
  map_smul' a v := by
    show ε'.symm (ε (a • v)) = algebraMap A B a • ε'.symm (ε v)
    rw [← LinearEquiv.map_smul, LinearEquiv.map_smul]
    congr 1
    funext j
    simp [Algebra.smul_def]
  left_inv v := by simp
  right_inv w := by
    show ε'.symm (ε (ε.symm (ε' w))) = w
    rw [LinearEquiv.apply_symm_apply]
    exact ε'.symm_apply_apply w

theorem iso_tw (hDM : IsDistributionModule ϖA 𝔪A deg K M ε) (hDM' : IsDistributionModule ϖB 𝔪B deg K' M' ε')
    (hϖ : algebraMap A B ϖA = algebraMap B B ϖB)
    (h𝔪 : ∀ i, (𝔪A ^ i).map (algebraMap A B) = (𝔪B ^ i).map (algebraMap B B)) (χ : Δ →* B)
    (hKK : ∀ δ j l, K δ j l = χ δ * K' δ j l) (hnull : ∀ δ j, IsNull (Ideal.span {algebraMap B B ϖB}) (K' δ j))
    [IsAdicComplete (Ideal.span {algebraMap B B ϖB}) B] :
    (∀ δ v, isoE ε ε' χ (M.act δ v) = (Classicality.profiniteRestrictScalars (algebraMap A B) (Classicality.twP χ M')).act δ (isoE ε ε' χ v)) ∧
      ∀ i v, v ∈ M.F i ↔ isoE ε ε' χ v ∈ (Classicality.profiniteRestrictScalars (algebraMap A B) (Classicality.twP χ M')).F i := by
  refine ⟨fun δ v => ?_, fun i v => ?_⟩
  · have h2 : ε'.symm (ε (M.act δ v)) = χ δ • M'.act δ (ε'.symm (ε v)) := ε'.injective (funext fun j => by
      rw [LinearEquiv.apply_symm_apply, LinearEquiv.map_smul, Pi.smul_apply, hDM.act, hDM'.act,
        LinearEquiv.apply_symm_apply, pair, pair, hϖ, smul_eq_mul,
        ← nsum_mul_left_of_isNull (PhiModuleTheory.D.NullFamilyProducts.null_mul_right _ (hnull δ j) (ε v))]
      congr 1
      funext l
      rw [hKK, mul_assoc])
    exact h2
  · have h2 := hDM'.fil i (ε'.symm (ε v))
    rw [LinearEquiv.apply_symm_apply, ← hϖ, ← h𝔪] at h2
    exact (hDM.fil i v).trans h2.symm

end PhiModuleTheory.TwistIsomorphism
end
end
section

open ChangeOfWeight IsLocalRing LocalLiftingRing
noncomputable section
namespace PhiModuleTheory.CoefficientMapInjective

section
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {B : Type} [CommRing B] (f₀ : PowerSeries (OE E) →+* B)

theorem f0_eq (hX : f₀ PowerSeries.X = 0) : (f₀.comp PowerSeries.C).comp PowerSeries.constantCoeff = f₀ :=
  RingHom.ext fun φ => by
    conv_rhs => rw [PowerSeries.eq_shift_mul_X_add_const φ]
    simp [hX]

theorem injective_comp_powerSeriesC [IsDomain B] [IsDiscreteValuationRing (OE E)] {ϖ : OE E} (hO : Classicality.CoefficientRingConditions l (OE E) E ϖ)
    (hne : f₀ (PowerSeries.C ϖ) ≠ 0) : Function.Injective (f₀.comp PowerSeries.C) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  by_contra h0
  obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible h0 hO.irr
  rw [map_mul, map_pow, mul_eq_zero] at hx
  rcases hx with hx | hx
  · exact ((u.isUnit.map (f₀.comp PowerSeries.C)).ne_zero) hx
  · exact hne (pow_eq_zero_iff'.1 hx).1

theorem alg_inj [IsDomain B] [IsDiscreteValuationRing (OE E)] {ϖ : OE E} (hO : Classicality.CoefficientRingConditions l (OE E) E ϖ)
    (hne : f₀ (PowerSeries.C ϖ) ≠ 0) {O' : Subring E} [Algebra O' B] (oe : OE E ≃+* O')
    (hc : ∀ x, algebraMap O' B (oe x) = f₀ (PowerSeries.C x)) : Function.Injective (algebraMap O' B) := by
  intro x y h
  rw [← oe.apply_symm_apply x, ← oe.apply_symm_apply y, hc, hc] at h
  simpa using injective_comp_powerSeriesC f₀ hO hne h
end

end PhiModuleTheory.CoefficientMapInjective
end
end
section

open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries ChangeOfWeight.LoFn PhiModuleTheory.D IsLocalRing LocalLiftingRing PolarisedDeformation
noncomputable section
namespace Classicality

theorem locRad_holds : T.LocRad := by
  intro l _ E _ O' _ LB LA D s hA _ ϖ B _ _ _ _ lam i M f₀ fd hO hh hdiv hsurj hnoe hdom hc hcomp hne hX hlam hbad
  have : IsDomain B := hdom
  obtain ⟨K, ε, hKer, hDM, hRep⟩ := hbad
  set g := algebraMap (PS E hA) B with hg
  have hϖg : g (MvPowerSeries.C ϖ) = f₀ (PowerSeries.C ϖ) := hcomp ϖ
  have hU : LowUp LB s Finset.univ := PhiModuleTheory.LocalHeckeOperatorComparison.lowUp D hO hh hdiv Finset.univ
  have hi : ∀ e, PhiModuleTheory.O.DomLe (i e) (lam e) := fun e => (hlam e).2
  let p₀ : Pt LB s Finset.univ := (Quotient.mk _ ⟨1, ChangeOfWeight.LowerUpperIntegrality.uni_one⟩, fun _ _ => 0)
  let χ := PhiModuleTheory.TwistExponentCharacter.twistFactorCharacter D lam i hh hU hi p₀
  have hmax : ∀ k, ((maximalIdeal (PS E hA)) ^ k).map g = (maximalIdeal B) ^ k := PhiModuleTheory.MaximalIdealCompleteness.map_maximalIdeal_pow g hsurj
  have hcplB : IsAdicComplete (Ideal.span {algebraMap B B (f₀ (PowerSeries.C ϖ))}) B := by
    have := hKer.cpl
    rwa [hϖg] at this
  have hfinB : ∀ k, Finite (B ⧸ ((maximalIdeal B) ^ k).map (algebraMap B B)) := fun k => by
    have := hKer.fin k
    rwa [hmax k, ← Ideal.map_id ((maximalIdeal B) ^ k)] at this
  have hmemB : f₀ (PowerSeries.C ϖ) ∈ maximalIdeal B := by
    rw [← hϖg, ← PhiModuleTheory.MaximalIdealCompleteness.max_map g hsurj]
    exact Ideal.mem_map_of_mem g hKer.mem
  have hinj : Function.Injective (algebraMap O' B) := PhiModuleTheory.CoefficientMapInjective.alg_inj f₀ hO hne D.oe hc
  obtain ⟨M', K', ε', hKer', hDM', hRep'⟩ := PhiModuleTheory.O.badEx E O' LB s B (f₀ (PowerSeries.C ϖ)) (maximalIdeal B) B i i (D.oe ϖ)
    hh ChangeOfWeight.claimMatHolds (hc ϖ) hdiv hmemB hcplB hfinB hne hinj hU (fun e => ⟨rfl, fun _ => le_rfl⟩)
  letI : Algebra (OE E) B := (f₀.comp PowerSeries.C).toAlgebra
  obtain ⟨C₀, N₀, -, hmod⟩ := Classicality.modEx_holds l (OE E) E ϖ LA hO LB.m
  obtain ⟨𝔞, hPts⟩ := hmod C₀ le_rfl (fun e k => i (D.em.symm e) k.rev) (fun _ _ => 0) (fun _ _ => dvd_zero _)
  have hres : Finite (ResidueField B) := by
    have := hfinB 1
    rw [pow_one, Algebra.algebraMap_self, Ideal.map_id] at this
    exact this
  have hGood : CompleteLocalCoefficient B (f₀ (PowerSeries.C ϖ)) :=
    ⟨hnoe, PhiModuleTheory.MaximalIdealCompleteness.isAdicComplete_maximalIdeal_of_isAdicComplete g hsurj (LocalLiftingRing.A.mvPowerSeriesCompleteLocal fd (Fin hA)).complete, hres, hmemB,
      mem_nonZeroDivisors_of_ne_zero hne⟩
  obtain ⟨M₀, hM₀⟩ := (Classicality.monoA_holds (PowerSeries (OE E)) B (LA.IwahoriDominantMonoid LB.m) (LA.MonomialExponent LB.m) (PowerSeries.C ϖ) Classicality.LocalDataAtPrime.deg C₀
    𝔞 f₀ hGood).1
  have hM₀' : Classicality.IsMono 𝔞 ((algebraMap (OE E) B).comp PowerSeries.constantCoeff) Set.univ M₀ := by
    rw [RingHom.algebraMap_toAlgebra, PhiModuleTheory.CoefficientMapInjective.f0_eq f₀ hX]
    exact hM₀
  have hrad := PhiModuleTheory.D.radDOf l (OE E) E O' LB LA D s B ϖ (f₀ (PowerSeries.C ϖ)) (fun e k => i (D.em.symm e) k.rev)
    (fun _ _ => 0) C₀ 𝔞 (fun γ q _ _ => PhiModuleTheory.O.twW LB s Finset.univ B i i γ q) K' M' ε' M₀ hh hc rfl hdiv hmemB hne hcplB
    (fun γ _ q u k hq => PhiModuleTheory.MaximalIdealCompleteness.twW_self_eq_prod_units_zpow D i hh q u k hq) hPts hKer' hRep' hDM' hM₀'
  set χB : LB.IwahoriTorusMonoid →* B := (↑(f₀.comp PowerSeries.C) : OE E →* B).comp χ with hχB
  have hsplit : ∀ γ : LB.IwahoriTorusMonoid, ∀ p, PhiModuleTheory.O.twW LB s Finset.univ B lam i γ.1 p =
      PhiModuleTheory.O.twW LB s Finset.univ B i i γ.1 p * χB γ := fun γ p =>
    PhiModuleTheory.TwistExponentCharacter.chi_split D lam i hh hU hi p₀ f₀ hc γ p
  have hKKn : ∀ γ j, IsNull (Ideal.span {algebraMap B B (f₀ (PowerSeries.C ϖ))}) (K γ j) := fun γ j => by
    have := PhiModuleTheory.MaximalIdealCompleteness.row_null hKer γ j
    rwa [hϖg] at this
  have hK'n : ∀ γ j, IsNull (Ideal.span {algebraMap B B (f₀ (PowerSeries.C ϖ))}) (K' γ j) := fun γ j =>
    PhiModuleTheory.MaximalIdealCompleteness.row_null hKer' γ j
  have hRepB : ∀ γ : LB.IwahoriTorusMonoid, PhiModuleTheory.D.Repr (algebraMap B B (f₀ (PowerSeries.C ϖ))) (cosetMonomialValue LB s Finset.univ B) (ptAct γ.1)
      (fun p _ _ => PhiModuleTheory.O.twW LB s Finset.univ B lam i γ.1 p) (K γ) := fun γ => by
    have := hRep γ
    rwa [hϖg] at this
  have hKK := PhiModuleTheory.TwistedCocycleKernel.ker_tw lam i hh hU hi (ϖB := f₀ (PowerSeries.C ϖ)) (ϖO := D.oe ϖ) (hc ϖ) hdiv hmemB hcplB
    hfinB hne χB hsplit K K' hKKn hK'n hRepB hRep'
  have h𝔪 : ∀ k, ((maximalIdeal (PS E hA)) ^ k).map (algebraMap (PS E hA) B) =
      ((maximalIdeal B) ^ k).map (algebraMap B B) := fun k => by
    rw [Algebra.algebraMap_self, Ideal.map_id, ← hg, hmax k]
  have := hcplB
  have hiso := PhiModuleTheory.TwistIsomorphism.iso_tw hDM hDM' hϖg h𝔪 χB hKK hK'n
  refine ⟨χ, C₀, 𝔞, M₀, ⟨fun δ h => PhiModuleTheory.TwistExponentCharacter.twistFactorCharacter_eq_one_of_mem_iwahori D lam i hh hU hi p₀ hO δ h,
    fun δ a h => PhiModuleTheory.TwistExponentCharacter.chi_tor D lam i hh hU hi p₀ δ a h, hPts, hM₀, ?_⟩⟩
  exact PhiModuleTheory.RadiusChangeTwist.radD_of_linearEquiv (PhiModuleTheory.TwistIsomorphism.isoE ε ε' χB) hiso.1 hiso.2
    (PhiModuleTheory.RadiusChangeTwist.radD_restrictScalars g (PhiModuleTheory.RadiusChangeTwist.radD_twist χB hrad))

end Classicality
end
end
section

namespace Classicality
namespace PointExistenceSteps
theorem radPt_holds : Classicality.PointExistenceSteps.RadPt :=
  RadicalPointExistence.radPtOf patchedFunctorToTowerLimit_holds radicalOfKernel_holds (twOf_holds towerLongExactSequence_holds twLaw_holds) twLaw_holds heckeOperatorMultiplicativity_holds locIw_holds brF_holds IntegralDuality.generalLinearCohomologyBounds_holds
    SiegelCochainTowers.baseCh ptSurj_holds locRad_holds
end PointExistenceSteps
end Classicality
end
