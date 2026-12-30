import Gln.Reciprocity.RegularWeight.HeckeAlgebras.PatchedCohomology.VariableExtensionStatement
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.PatchedCohomology.VariableExtension
import Gln.Reciprocity.RegularWeight.Statements.ChangeOfWeight.StandardBaseChoices
import Gln.Reciprocity.RegularWeight.Families.WeightChange.StepData
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.AutomorphicDatumExistence
import Gln.Reciprocity.RegularWeight.Families.Patching.HeckeActionTransfer
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
import Gln.Reciprocity.RegularWeight.LinearAlgebra.LUDecomposition.Integrality
import Gln.Reciprocity.RegularWeight.Families.AnalyticFunctions.LowerFactorWeight
import Gln.Reciprocity.RegularWeight.Algebra.PowerSeriesVariables.RegularParameters
section

open ChangeOfWeight Classicality Classicality.T CategoryTheory IntegralDuality.InducedCoefficientMaps IntegralDuality.LevelKilledModules IntegralDuality.PatchedVariableExtension

set_option linter.unusedVariables false
noncomputable section
namespace ChangeOfWeight.HeckeVariableExtension₂

def CoefficientExtensionForSubring {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] {Tp : Type} [One Tp] {U : Ultrafilter ℕ}
    (𝔇 : PatchedFunctor A Δ Tp U) (y : A) (A₀ : Subring A) (B : ∀ n, Subring (𝔇.H n)) : Prop :=
  (∀ n, ∀ c ∈ A₀, 𝔇.s n c ∈ B n) ∧ (∀ n, B n ≤ 𝔇.H0 n) ∧
    (∀ n, Algebra.adjoin (B n) (insert (𝔇.s n y) (Set.range (𝔇.ut n))) = ⊤) ∧
    ∀ n (a b : FiniteCoefficientModule A Δ) (k : ℕ) (e : b.X ≃+ (Fin k → a.X)), (∀ v : a.X, y • v = 0) →
      (∀ δ v, e (b.act δ v) = fun i => a.act δ (e v i)) → (∀ c ∈ A₀, ∀ v, e (c • v) = fun i => c • e v i) →
      (∀ v i, e (y • v) i = if h : (i : ℕ) = 0 then 0 else e v ⟨i - 1, by omega⟩) →
      (𝔇.I ^ 𝔇.κ n • ⊤ : Submodule A b.X) = ⊥ → (𝔇.I ^ 𝔇.κ n • ⊤ : Submodule A a.X) = ⊥ →
      ∃ E : ∀ j, (𝔇.D n b).X j ≃+ (Fin k → (𝔇.D n a).X j),
        (∀ j v, E (j + 1) ((𝔇.D n b).d j v) = fun i => (𝔇.D n a).d j (E j v i)) ∧
        (∀ j (h : 𝔇.H n), h ∈ B n ∨ h ∈ Set.range (𝔇.ut n) → ∀ v, E j (h • v) = fun i => h • E j v i) ∧
        ∀ j v i, E j (𝔇.s n y • v) i = if h : (i : ℕ) = 0 then 0 else E j v ⟨i - 1, by omega⟩

theorem yExtB_of_adjoin_eq_top {A Γ 𝒢 Δ Tp Yt : Type} [CommRing A] [Group Γ] [Group 𝒢] [Monoid Δ] [One Tp] [MulAction Γ Yt] {U : Ultrafilter ℕ}
    {R : ℕ → Type} [∀ n, CommRing (R n)] (𝒳 : PrimeToPFunctor A Γ U R) (P : HeckeMonoidDatum Γ 𝒢 Tp) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Yt) (ee : P.Δ ≃* Δ)
    (𝔇 : PatchedFunctor A Δ Tp U) (φH : ∀ n, MvPolynomial Tp (R n) ≃+* 𝔇.H n)
    (ε : ∀ n (a : FiniteCoefficientModule A Δ) j, (cyC 𝒜 ℬ (indRep P (𝒳.F n) (restrictFiniteModule₂ ee.toMonoidHom a))).X j ≃+ (𝔇.D n a).X j)
    (hp : IsPatchedFunctor 𝒳 P 𝒜 ℬ ee 𝔇 φH ε) (A₀ : Subring A) (R₀ : ∀ n, Subring (R n))
    (φ : ∀ n (X Y : ModuleCat.{0} A), (X →ₗ[A₀] Y) → (((𝒳.F n).obj X).V →+ ((𝒳.F n).obj Y).V)) (hP : PNat 𝒳 A₀ R₀ φ) (y : A)
    (hg : ∀ n, Algebra.adjoin ((R₀ n).map ((φH n).toRingHom.comp MvPolynomial.C))
      (insert (φH n (MvPolynomial.C (𝒳.s n y))) (Set.range fun t => φH n (MvPolynomial.X t))) = ⊤) : CoefficientExtensionForSubring 𝔇 y A₀ (fun n => (R₀ n).map ((φH n).toRingHom.comp MvPolynomial.C)) := by
  refine ⟨fun n c hc => ?_, fun n => ?_, fun n => ?_, ?_⟩
  · rw [hp.s]; exact ⟨_, hP.mem n c hc, rfl⟩
  · rintro _ ⟨r, _, rfl⟩; exact (hp.h0 n _).2 ⟨r, rfl⟩
  · have hu : 𝔇.ut n = fun t => φH n (MvPolynomial.X t) := funext (hp.ut n)
    rw [hu, hp.s n y]; exact hg n
  intro n a b k e hya he hA₀ hsh hIb hIa
  have ha : IsKilledByLevel (𝒳 := 𝒳) n a.X := by show (𝒳.I ^ 𝒳.κ n • ⊤ : Submodule A a.X) = ⊥; rw [← hp.I, ← hp.κ]; exact hIa
  have hb : IsKilledByLevel (𝒳 := 𝒳) n b.X := by show (𝒳.I ^ 𝒳.κ n • ⊤ : Submodule A b.X) = ⊥; rw [← hp.I, ← hp.κ]; exact hIb
  let CPn := fun i j => cochainProjection φ hP n P ee.toMonoidHom a b e hA₀ he ha hb 𝒜 ℬ i j
  let CIn := fun i j => ciMap φ hP n P ee.toMonoidHom a b e hA₀ he ha hb 𝒜 ℬ i j
  have hsymm : ∀ (c : MvPolynomial Tp (R n)) j v, (ε n b j).symm (φH n c • v) = c • (ε n b j).symm v := fun c j v => by
    apply (ε n b j).injective
    rw [AddEquiv.apply_symm_apply, hp.lin, AddEquiv.apply_symm_apply]
  let E : ∀ j, (𝔇.D n b).X j ≃+ (Fin k → (𝔇.D n a).X j) := fun j =>
    { toFun := fun v i => ε n a j (CPn i j ((ε n b j).symm v))
      invFun := fun w => ε n b j (∑ i, CIn i j ((ε n a j).symm (w i)))
      left_inv := fun v => by
        simp only [CPn, CIn, AddEquiv.symm_apply_apply, sum_ciMap_cochainProjection, AddEquiv.apply_symm_apply]
      right_inv := fun w => funext fun i => by
        simp only [CPn, CIn, AddEquiv.symm_apply_apply, map_sum, cochainProjection_ciMap]
        simp only [apply_ite (ε n a j), map_zero, AddEquiv.apply_symm_apply, Finset.sum_ite_eq',
          Finset.mem_univ, if_true]
      map_add' := fun v w => funext fun i => by
        show ε n a j (CPn i j ((ε n b j).symm (v + w))) = ε n a j (CPn i j ((ε n b j).symm v)) + ε n a j (CPn i j ((ε n b j).symm w))
        rw [map_add, map_add, map_add] }
  have hEsm : ∀ (c : MvPolynomial Tp (R n)), (∀ i v, inPMap φ hP n P ee.toMonoidHom a b e hA₀ he ha hb i (c • v) =
      c • inPMap φ hP n P ee.toMonoidHom a b e hA₀ he ha hb i v) → ∀ j v, E j (φH n c • v) = fun i => φH n c • E j v i := by
    intro c hc j v; funext i
    show ε n a j (CPn i j ((ε n b j).symm (φH n c • v))) = φH n c • ε n a j (CPn i j ((ε n b j).symm v))
    rw [hsymm, ← hp.lin]
    exact congrArg (ε n a j) (cochainProjection_smul φ hP n P ee.toMonoidHom a b e hA₀ he ha hb 𝒜 ℬ i j c (hc i) _)
  refine ⟨E, fun j v => funext fun i => ?_, ?_, fun j v i => ?_⟩
  · show ε n a (j + 1) (CPn i (j + 1) ((ε n b (j + 1)).symm ((𝔇.D n b).d j v))) = (𝔇.D n a).d j (ε n a j (CPn i j ((ε n b j).symm v)))
    have h1 : (ε n b (j + 1)).symm ((𝔇.D n b).d j v) = (cyC 𝒜 ℬ _).d j ((ε n b j).symm v) := by
      apply (ε n b (j + 1)).injective
      rw [AddEquiv.apply_symm_apply, hp.dif, AddEquiv.apply_symm_apply]
    rw [h1, ← hp.dif]
    exact congrArg (ε n a (j + 1)) (cochainProjection_d φ hP n P ee.toMonoidHom a b e hA₀ he ha hb 𝒜 ℬ i j _)
  · rintro j h (⟨r, hr, rfl⟩ | ⟨t, rfl⟩) v
    · exact hEsm (MvPolynomial.C r) (fun i w => inPMap_C_smul φ hP n P ee.toMonoidHom a b e hA₀ he ha hb i r hr w) j v
    · rw [hp.ut]
      exact hEsm (MvPolynomial.X t) (fun i w => inPMap_X_smul φ hP n P ee.toMonoidHom a b e hA₀ he ha hb i t w) j v
  · show ε n a j (CPn i j ((ε n b j).symm (𝔇.s n y • v))) = _
    rw [hp.s, hsymm]
    show ε n a j (cochainProjection φ hP n P ee.toMonoidHom a b e hA₀ he ha hb 𝒜 ℬ i j (MvPolynomial.C (𝒳.s n y) • _)) = _
    rw [cochainProjection_smul_eq_shift φ hP n P ee.toMonoidHom a b e hA₀ he ha hb 𝒜 ℬ y hsh]
    split_ifs
    · exact map_zero _
    · rfl

theorem yExtOfB (hN : NormsNatural) : ForallPackage fun O A Γ F ℋ Z _ _ _ _ _ _ _ _ _ l q m h U Λ 𝒬 J η c Pk =>
  ∀ (𝒢 Δ Tp Y : Type) [Group 𝒢] [Monoid Δ] [One Tp] [MulAction Γ Y] (P : HeckeMonoidDatum Γ 𝒢 Tp) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) (e : P.Δ ≃* Δ)
    (𝔇 : PatchedFunctor A Δ Tp U) φ ε (A₀ : Subring A) (y : A), IsPatchedFunctor Pk.𝒟 P 𝒜 ℬ e 𝔇 φ ε → (∀ a, η a ∈ A₀) →
    (∀ o, algebraMap O A o ∈ A₀) → (∀ x : A, ∃ x₀ ∈ A₀, ∃ x₁, x = x₀ + y * x₁) → y ∈ J →
    CoefficientExtensionForSubring 𝔇 y A₀ (fun n => (𝒬.sub J A₀ n).map ((φ n).toRingHom.comp MvPolynomial.C)) := by
  intro O A Γ F ℋ Z _ _ _ _ _ _ _ _ _ l q m h U Λ 𝒬 J η c Pk 𝒢 Δ Tp Y _ _ _ _ P 𝒜 ℬ e 𝔇 φH ε A₀ y hp hη hO hs hyJ
  obtain ⟨⟨φ, hP⟩, hspl⟩ := hN O A Γ F ℋ Z l q m h U Λ 𝒬 J η c Pk A₀ hη hO
  have hS : Spl (subringCoeffPolynomials Tp (𝒬.sub J A₀)) (fun n => MvPolynomial.C (Pk.𝒟.s n y)) := hspl Tp y hs
  have hnil : ∀ n, Pk.𝒟.s n y ^ Λ.κ n = 0 := fun n => by
    apply Subtype.val_injective
    show InvariantRing.val (𝒬.R J n) (NormFunctor.WQ q m) (Pk.𝒟.s n y ^ Λ.κ n) = InvariantRing.val (𝒬.R J n) (NormFunctor.WQ q m) 0
    rw [map_pow, map_zero, Pk.hD.hs, Pk.hE.s, Pk.hC.s, ← map_pow, GlobalLevelData.o, RingHom.comp_apply, RingHom.comp_apply,
      (Ideal.Quotient.eq_zero_iff_mem).2 (Ideal.pow_mem_pow hyJ _)]
    simp
  exact yExtB_of_adjoin_eq_top Pk.𝒟 P 𝒜 ℬ e 𝔇 φH ε hp A₀ (𝒬.sub J A₀) φ hP y
    (fun n => IntegralDuality.InducedCoefficientMaps.adjoin_variables_eq_top (𝒬.sub J A₀) (fun n => Pk.𝒟.s n y) hS n (Λ.κ n) (hnil n) (φH n))

end ChangeOfWeight.HeckeVariableExtension₂
end
end
section

open scoped Classical Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter
open IwahoriModel (Rank)
open FramedDeformation (TaylorWilesPrimes GlobalLiftingData OPt BlockMatrix₃ spanAlgebraMapPow TanLe)
open FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements ChangeOfWeight.PatchingLocalRings ChangeOfWeight.WeightChangeSteps

set_option linter.unusedVariables false
noncomputable section
namespace ChangeOfWeight.WeightDescent₂
namespace T
def ForAllStandardBases (Φ : ∀ {L : Fld} [NumberField L] [IsCMField L] {n₀ mC l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} {E : Cf l}
    (I : PatchingInputRecord L n₀ mC l ι E) {r : ℕ}, I.Base r → Cx I.D I.Λ → Prop) : Prop :=
  ∀ {L : Fld} [NumberField L] [IsCMField L] {n₀ mC l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} {E : Cf l}
    (I : PatchingInputRecord L n₀ mC l ι E) (r : ℕ) (b : I.Base r) (e : ℕ) hc, I.Std b e → Small I → Φ I b (I.x b e hc)
def ForallBaseWithEndpoint (Φ : ∀ {L : Fld} [NumberField L] [IsCMField L] {n₀ mC l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} {E : Cf l}
    (I : PatchingInputRecord L n₀ mC l ι E) {r : ℕ}, I.Base r → ∀ x : Cx I.D I.Λ, OPt x.A₀ → Prop) : Prop :=
  ∀ {L : Fld} [NumberField L] [IsCMField L] {n₀ mC l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} {E : Cf l}
    (I : PatchingInputRecord L n₀ mC l ι E) (r : ℕ) (b : I.Base r) (e : ℕ) hc, I.Std b e → Small I → Φ I b (I.x b e hc) I.a₁
def SmallEx : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (δ₁ δ₀ : ℝ), 0 < m → 0 < δ₁ → 0 < δ₀ → ∃ ε₁ > (0 : ℝ),
  ∀ ε, 0 < ε → ε ≤ ε₁ → SmallN l m δ₁ δ₀ ε
def FinOf : Prop := ForAllStandardBases fun I _ b x => letI := I.rk; StandardModulesFinite b
def StandardFinitenessImplication : Prop := ForAllStandardBases fun I _ b x => letI := I.rk; StandardModulesFinite b → FoB b x
def NearOf : Prop :=
  ∀ {L : Fld} [NumberField L] [IsCMField L] {n₀ mC l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} {E : Cf l}
    (I : PatchingInputRecord L n₀ mC l ι E) (r : ℕ) (b : I.Base r) (e : ℕ) hc, I.Std b e → Small I → letI := I.rk
    PathEndpointsNearness b (I.x b e hc) I.a₁
def BallOf : Prop :=
  ∀ {L : Fld} [NumberField L] [IsCMField L] {n₀ mC l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} {E : Cf l}
    (I : PatchingInputRecord L n₀ mC l ι E) (r : ℕ) (b : I.Base r) (e : ℕ) hc, I.Std b e → Small I → letI := I.rk
    PathEndpointsNearness b (I.x b e hc) I.a₁ → RigidNearBasePoint b (I.x b e hc)
def TestElementsNearPointHolds : Prop := ForAllStandardBases fun I _ b x => letI := I.rk; TestElementsNearPoint b
def GaloisInputAtGenericPointHolds : Prop := ForAllStandardBases fun I _ b x => letI := I.rk; GaloisInputAtPoint b x
def RootOf : Prop := ForAllStandardBases fun I _ b x => letI := I.rk; ∀ i, I.IsGenericForStepPoints (b.g₀ i) → ConjugateRootsAgree b x i
def TestElementsNearBaseOfGeneric : Prop := ForAllStandardBases fun I _ b x => letI := I.rk; TestElementsNearPoint b → (∀ i, I.IsGenericForStepPoints (b.g₀ i) → ConjugateRootsAgree b x i) → TestElementsNearBasePoint b x
def GaloisInputNearBaseOfGeneric : Prop :=
  ∀ {L : Fld} [NumberField L] [IsCMField L] {n₀ mC l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} {E : Cf l}
    (I : PatchingInputRecord L n₀ mC l ι E) (r : ℕ) (b : I.Base r) (e : ℕ) hc, I.Std b e → Small I → letI := I.rk
    PathEndpointsNearness b (I.x b e hc) I.a₁ → GaloisInputAtPoint b (I.x b e hc) → (∀ i, I.IsGenericForStepPoints (b.g₀ i) → ConjugateRootsAgree b (I.x b e hc) i) → GaloisInputNearBasePoint b (I.x b e hc)
def DeRhamOnBaseHolds : Prop := ForAllStandardBases fun I _ b x => letI := I.rk; DeRhamOnBase b
def LimOf : Prop := ∀ (l q : ℕ) [Fact l.Prime], ∃ n₁ : ℕ → ℕ,
  ∀ {L : Fld} [NumberField L] [IsCMField L] {n₀ mC : ℕ} {ι : Ql l ≃+* ℂ} {E : Cf l}
    (I : PatchingInputRecord L n₀ mC l ι E) (r : ℕ) (b : I.Base r) (e : ℕ) hc, I.q = q → I.Std b e → Small I → letI := I.rk
    Classicality.T.Slow b.Λ n₁ → RingAndLocalBaseConditions b (I.x b e hc) → StandardModulesFinite b → A2B b (I.x b e hc) ∧ PlainLimitOnBase b
def NeedGGlue : Prop := SmallEx → FinOf → NearOf → BallOf → TestElementsNearPointHolds → GaloisInputAtGenericPointHolds → RootOf → TestElementsNearBaseOfGeneric → GaloisInputNearBaseOfGeneric → DeRhamOnBaseHolds → LimOf →
  ChangeOfWeight.T.NeedGOf
def NeedEGlue : Prop := SmallEx → FinOf → NearOf → TestElementsNearPointHolds → GaloisInputAtGenericPointHolds → ChangeOfWeight.T.NeedEOf
end T
end ChangeOfWeight.WeightDescent₂
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter
open IwahoriModel (Rank)
open FramedDeformation (TaylorWilesPrimes GlobalLiftingData OPt BlockMatrix₃ spanAlgebraMapPow TanLe)
open FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements ChangeOfWeight.PatchingLocalRings

set_option linter.unusedVariables false
noncomputable section
namespace ChangeOfWeight.WeightStepBaseData
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ}
  {D : GlobalLiftingData l E Rank.r} {Q : ℕ → TaylorWilesPrimes q} {J : LvJ L Rank.r} {S : Finset (AdelicSymplecticBasics.Pl L)} {r : ℕ} {Λp : CompleteNoetherianLocalAlgebra E}

theorem deRham_of_baseAt {p : ℕ} [Fact p.Prime] {m : ℕ} {R Em Tp : Type} [CommRing R] (Pd : PlacesOverPData p m R Em Tp)
    (y : R →+* PadicHodge.Qp p) (Sv : Finset Em) (lam : Em → Fin m → ℤ) (u : Tp → PadicHodge.Qp p) (h : Pd.BaseAt y Sv lam u) :
    Pd.DeR y := by
  intro v
  obtain ⟨E', fd, g, IsB, kB, IsA, lo, hi, ρ₀, η₀, wt, ew, β, -, -, hRp, hOK, -, -, hconj, -, -⟩ := h v
  exact ⟨E', fd, ρ₀, β, hconj, hRp, fun δ => ⟨wt δ, hOK.2.2.2.1 δ⟩⟩

theorem baseAt_of_ok_zero {b : WeightChangeBaseData E L D Q J S r Λp} {x : WeightChangeSteps.Cx D Λp} (R : WeightChangeSteps.WeightChangeLocalGaloisData b) (k : ℕ) (h : R.Ok x k) (hk : k = 0) :
    b.Pd.BaseAt (p := l) (OPt.pt (x.yk 0) : D.R₀.R →+* Ql l) R.Sv (R.lam 0).1 (R.uE 0) := by
  subst hk
  exact h.base 0

theorem dg_zero_comp_eq_yk_of_ok_zero {b : WeightChangeBaseData E L D Q J S r Λp} {x : WeightChangeSteps.Cx D Λp} (R : WeightChangeSteps.WeightChangeLocalGaloisData b) (k : ℕ) (h : R.Ok x k) (hk : k = 0) :
    (R.dg 0).comp R.ιR = x.yk 0 := by
  subst hk
  exact h.pt 0

set_option maxHeartbeats 1000000 in
theorem linear_condition_of_linked {b : WeightChangeBaseData E L D Q J S r Λp} {x : WeightChangeSteps.Cx D Λp} (ξ : OPt b.Z.R) (z : b.𝒜.𝔇.Tr l →+* Ql l)
    (hlk : (WeightChangeSteps.PlainSetting b x).HeckeGaloisLinkedPlain b.GaloisSubsetSequence z (OPt.pt ξ)) : WeightChangeSteps.Lin b z := by
  intro o
  have e1 : b.sA (algebraMap (OE E) b.kS.A.R o) = algebraMap (OE E) b.A.R o := b.sA.commutes o
  have e2 : b.sZ (algebraMap (OE E) b.kS.A.R o) = algebraMap (OE E) b.Z.R.R o := b.sZ.commutes o
  have e3 : ξ (algebraMap (OE E) b.Z.R.R o) = o := ξ.commutes o
  have h : z (b.𝒜.𝔇.alg l (b.sA (algebraMap (OE E) b.kS.A.R o))) =
      ((ξ (b.sZ (algebraMap (OE E) b.kS.A.R o)) : OE E) : Ql l) := hlk.2 _
  exact (congrArg (fun y => z (b.𝒜.𝔇.alg l y)) e1).symm.trans
    (h.trans (congrArg (fun y : OE E => (y : Ql l)) ((congrArg ξ e2).trans e3)))

set_option maxHeartbeats 1000000 in
theorem ident (h2 : T.UValuesNonzeroAtSupport) (h3 : T.HeckeOperatorMonomial₂) (h4 : T.HeckeGenerationHypothesis) (h5 : T.AnchoredAnnihilation) (b : WeightChangeBaseData E L D Q J S r Λp)
    (x : WeightChangeSteps.Cx D Λp) (hN : WeightChangeSteps.Need b x) (R : Fin (x.Kn + 1) → WeightChangeSteps.WeightChangeLocalGaloisData b) (hR : WeightChangeSteps.Rings x R)
    (hfin : ∀ j, IsFiniteAfterInvertingP (b.𝒜.𝔇.alg l) l (b.𝒜.𝒦₀.K j ((R 0).EndCoefficientVariant 0))) (ξ : OPt b.Z.R) (z : b.𝒜.𝔇.Tr l →+* Ql l)
    (hξ : ξ.comp b.Z.f = ((R 0).dg 0).comp (R 0).ιR) (hnear : (WeightChangeSteps.PlainSetting b x).Near x.p₀ (x.cs 0) ξ)
    (hlk : (WeightChangeSteps.PlainSetting b x).HeckeGaloisLinkedPlain b.GaloisSubsetSequence z (OPt.pt ξ)) (hgood : Good b.𝒜.𝒦₀ ((R 0).EndCoefficientVariant 0) (RingHom.ker z) x.δ) :
    Relation.ReflTransGen (b.Pd.IsAdjacentSwap ((R 0).lam 0).1) (fun t => z (b.𝒜.𝔇.utT l t)) ((R 0).uE 0) := by
  classical
  have hsup : b.𝒜.𝒦₀.Sup (RingHom.ker z) ((R 0).EndCoefficientVariant 0) := sup_of_good _ _ _ _ hgood
  have hlin : WeightChangeSteps.Lin b z := linear_condition_of_linked ξ z hlk
  have hk0 : ((0 : Fin (x.Kn + 1)) : ℕ) = 0 := by simp
  have hξ0 : ξ.comp b.Z.f = x.yk 0 := hξ.trans (dg_zero_comp_eq_yk_of_ok_zero (R 0) _ (hR.ok 0) hk0)
  have hle : x.cm ≤ x.cs 0 := by
    unfold WeightChangeSteps.Cx.cm WeightChangeSteps.Cx.cs
    exact Nat.sub_le_sub_left (Nat.mul_le_mul_right _ (by omega)) _
  have hcm : (WeightChangeSteps.PlainSetting b x).Near x.p₀ x.cm ξ := fun y a' ha =>
    Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ hle) (hnear y a' ha)
  have hck := hN.A.ck
  have h46 : 4 * x.bb ≤ (x.Kn + 6) * x.bb := Nat.mul_le_mul_right _ (by omega)
  have fo := hN.H.fo (R 0).ν₀ 0 x.c (by omega) hck.2
  have hun := mulU_and_ne_zero_at_standard_module h2 h3 h4 b x hN ((R 0).lam 0) ((R 0).av 0) hfin z hlin hsup
  have hnull : ∀ f : ∀ n, b.𝒜.𝔇.H n, (∀ᶠ n in (b.U : Filter ℕ), f n = 0) →
      z (algebraMap _ (WeightChangeSteps.Tr b) f) = 0 := by
    intro f hf
    have hk := (h5 b.A.R b.LocalRingAtRank.IwahoriTorusMonoid b.LocalRingAtRank.IwahoriDoubleCoset₃ b.U b.𝒜.𝔇 l Fact.out b.𝒜.t b.𝒜.u b.𝒜.𝒦₀ (Or.inr b.𝒜.anchor₀)).1
      ((R 0).EndCoefficientVariant 0) f (fun W => hf.mono fun n hn j v => by rw [hn, zero_smul])
    exact (RingHom.mem_ker).1 (mem_of_sup b.𝒜.𝒦₀ _ (RingHom.ker z) hsup _ hk)
  have hball := hN.G.ball ξ hcm
  have hgal : WeightChangeSteps.BaseGaloisPointRelation b z ((OPt.pt ξ).comp b.Z.f : D.R₀.R →+* Ql l) :=
    Exists.elim (hN.G.galoisCondition 0 ξ ⟨Nat.zero_le _, hξ0, hcm⟩) fun ε hε => hε.2 (OPt.pt ξ) z hlin hnull
      (fun γ hγ e he => ⟨hlk.1 γ hγ ⟨e, he⟩, by
        rw [show OPt.pt ξ (WeightChangeSteps.cfZ b γ e) = ((ξ (WeightChangeSteps.cfZ b γ e) : OE E) : Ql l) from rfl, sub_self, norm_zero]
        exact hε.1.le⟩)
      (fun i a => by
        have hs1 : b.sZ ((WeightChangeSteps.PlainSetting b x).ηS i a) = b.Z.η i a := (fo.sη i a).1
        have hs2 : b.sA ((WeightChangeSteps.PlainSetting b x).ηS i a) = b.𝒜.η i a := (fo.sη i a).2
        have h : z (b.𝒜.𝔇.alg l (b.sA ((WeightChangeSteps.PlainSetting b x).ηS i a))) = OPt.pt ξ (b.sZ ((WeightChangeSteps.PlainSetting b x).ηS i a)) := hlk.2 _
        rw [hs1, hs2] at h
        refine ⟨h, ?_⟩
        rw [show OPt.pt ξ (b.Z.η i a) = ((ξ (b.Z.η i a) : OE E) : Ql l) from rfl, sub_self, norm_zero]
        exact hε.1.le)
      (fun γ hγ i j s' hlim => hball.1.2.2.2 γ hγ i j s' hlim) hun.2
  have hy : (OPt.pt ξ).comp b.Z.f = OPt.pt (x.yk 0) :=
    (AlgHom.comp_assoc _ _ _).trans (congrArg (fun y => (Algebra.ofId (OE E) (Ql l)).comp y) hξ0)
  have hgal' : WeightChangeSteps.BaseGaloisPointRelation b z (OPt.pt (x.yk 0) : D.R₀.R →+* Ql l) := hy ▸ hgal
  have hdeR := deRham_of_baseAt b.Pd _ _ _ _ (baseAt_of_ok_zero (R 0) _ (hR.ok 0) hk0)
  let cj : b.Pd.V → b.Pd.V := fun v => Classical.choose (b.Gl.pair v)
  have hcj : ∀ v, b.Gl.PT (cj v) = b.Gl.PT v ∧ b.Gl.b (cj v) = !b.Gl.b v :=
    fun v => Classical.choose_spec (b.Gl.pair v)
  exact Exists.elim (hN.G.plain_limit ((R 0).lam 0, (R 0).av 0, true) z _ cj hlin hsup hcj hgal' hdeR).1
    fun w hw => hR.idt cj w _ hcj hun.1 hun.2 hw.2

end ChangeOfWeight.WeightStepBaseData
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter
open IwahoriModel (Rank)
open FramedDeformation (TaylorWilesPrimes GlobalLiftingData OPt BlockMatrix₃ spanAlgebraMapPow TanLe)
open FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements ChangeOfWeight.PatchingLocalRings

set_option linter.unusedVariables false
noncomputable section
namespace ChangeOfWeight.WeightChangeSteps

theorem locInYHolds (h1 : ChangeOfWeight.T.AdjacentSwapsPreserveGood) (h2 : ChangeOfWeight.T.UValuesNonzeroAtSupport) (h3 : ChangeOfWeight.T.HeckeOperatorMonomial₂) (h4 : ChangeOfWeight.T.HeckeGenerationHypothesis) (h5 : ChangeOfWeight.T.AnchoredAnnihilation) :
    ChangeOfWeight.WeightChangeSteps.T.LocInY := by
  intro _ l _ E L _ _ q D Q J S r Λp b x hN R s hR hsR hfin
  obtain rfl : R = fun k => (s k).R := funext fun k => (hsR k).symm
  refine ⟨fun k => ChangeOfWeight.WeightStepBaseData.swOk_standardModule h1 h3 h4 b x hN ((s k).R.lam 0) ((s k).R.av 0) (hfin k), ?_,
    fun k => hR.saturated_chain_join k⟩
  intro ξ z hξ hnear hlk hgood
  exact ChangeOfWeight.WeightStepBaseData.ident h2 h3 h4 h5 b x hN _ hR (hfin 0) ξ z hξ hnear hlk hgood

end ChangeOfWeight.WeightChangeSteps
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing
open IwahoriModel (Rank)
open ChangeOfWeight.PatchingLocalRings

set_option linter.unusedVariables false
noncomputable section
namespace ChangeOfWeight.HeckeVariableExtension₂
section
variable {l : ℕ} [Fact l.Prime] {E : Cf l}
def A0 (q r : ℕ) : Subring (PS E (q + r + 1)) where
  carrier := {f | ∀ d : Fin (q + r + 1) →₀ ℕ, d (iy q r) ≠ 0 → MvPowerSeries.coeff d f = 0}
  mul_mem' := by
    intro f g hf hg d hd
    rw [MvPowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    have h := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
    by_cases h1 : p.1 (iy q r) = 0
    · have h2 : p.2 (iy q r) ≠ 0 := by
        intro h2; apply hd; rw [← h]; simp [h1, h2]
      rw [hg _ h2, mul_zero]
    · rw [hf _ h1, zero_mul]
  one_mem' := by
    intro d hd; rw [MvPowerSeries.coeff_one, if_neg]; rintro rfl; exact hd rfl
  add_mem' := by intro f g hf hg d hd; rw [map_add, hf d hd, hg d hd, add_zero]
  zero_mem' := by intro d hd; rw [map_zero]
  neg_mem' := by intro f hf d hd; rw [map_neg, hf d hd, neg_zero]
theorem mem_A0 {q r : ℕ} (f : PS E (q + r + 1)) :
    f ∈ A0 q r ↔ ∀ d : Fin (q + r + 1) →₀ ℕ, d (iy q r) ≠ 0 → MvPowerSeries.coeff d f = 0 := Iff.rfl
theorem alg_mem_A0 {q r : ℕ} (o : OE E) : algebraMap (OE E) (PS E (q + r + 1)) o ∈ A0 q r := by
  intro d hd
  rw [MvPowerSeries.algebraMap_apply, MvPowerSeries.coeff_C, if_neg]
  rintro rfl; exact hd rfl
theorem alg_unit {A Δ Tp : Type} [CommRing A] [Algebra (OE E) A] [Monoid Δ] [One Tp] {U : Ultrafilter ℕ}
    (𝔇 : PatchedFunctor A Δ Tp U) (uc : OE E) (hu : uc ≠ 0) : IsUnit (𝔇.alg l (algebraMap (OE E) A uc)) := by
  have hpos : 0 < ‖(uc : Ql l)‖ := norm_pos_iff.2 (fun h => hu (Subtype.ext h))
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hpos (LocalLiftingRing.norm_l (l := l))
  have hdvd : uc ∣ (l : OE E) ^ N := dvd_of_norm (fun h => hu (Subtype.ext h)) (by
    rw [show (((l : OE E) ^ N : OE E) : Ql l) = (l : Ql l) ^ N by push_cast; rfl, norm_pow]; exact hN.le)
  obtain ⟨v, hv⟩ := hdvd
  have hl : IsUnit (𝔇.alg l (algebraMap (OE E) A ((l : OE E) ^ N))) := by
    rw [map_pow, map_pow, map_natCast, map_natCast]
    refine IsUnit.pow _ ?_
    have := IsLocalization.Away.algebraMap_isUnit (S := 𝔇.Tr l) ((l : ℕ) : ∀ n, 𝔇.H n)
    rwa [map_natCast] at this
  rw [hv, map_mul, map_mul] at hl
  exact isUnit_of_mul_isUnit_left hl
end
end ChangeOfWeight.HeckeVariableExtension₂
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing
open IwahoriModel (Rank)
open FramedDeformation (TaylorWilesPrimes GlobalLiftingData)
open ChangeOfWeight.PatchingLocalRings
open ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.LoFn ChangeOfWeight.LoCm ChangeOfWeight.MinorMonomialLattice PhiModuleTheory.D

set_option linter.unusedVariables false
noncomputable section
namespace ChangeOfWeight.HeckeVariableExtension₂
theorem fam_mem {R : Type} [CommRing R] (T : Subring R) (x : ℕ → R) (m : ℕ)
    (hlt : ∀ k : Fin m, x (m - (k.val + 1)) ∈ T) (hm : x m = 1) (hgt : ∀ e > m, x e = 0) (e : ℕ) : x e ∈ T := by
  rcases lt_trichotomy e m with h | h | h
  · have := hlt ⟨m - 1 - e, by omega⟩
    rwa [show m - ((m - 1 - e) + 1) = e by omega] at this
  · rw [h, hm]; exact T.one_mem
  · rw [hgt e h]; exact T.zero_mem
theorem neg_one_pow_mem_subring {R : Type} [CommRing R] (T : Subring R) (k : ℕ) : ((-1 : R) ^ k) ∈ T :=
  T.pow_mem (T.neg_mem T.one_mem) k
theorem mem_subring_of_neg_one_pow_mul_mem {R : Type} [CommRing R] (T : Subring R) (k : ℕ) (y : R) (h : (-1 : R) ^ k * y ∈ T) : y ∈ T := by
  have e : y = (-1 : R) ^ k * ((-1 : R) ^ k * y) := by
    rw [← mul_assoc, ← mul_pow]; simp
  rw [e]; exact T.mul_mem (neg_one_pow_mem_subring T k) h
section
variable {F : Type} [Field F] [NumberField F] {l q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {m : ℕ} {ℋ : Type} [Group ℋ]
  (𝒬 : GlobalLevelData Λ m ℋ) {A : Type} [CommRing A] (J : Ideal A) (A₀ : Subring A)
theorem sub_iff (n : ℕ) (x : 𝒬.WeylInvariantLevelRing J n) : x ∈ 𝒬.sub J A₀ n ↔ InvariantRing.val _ _ x ∈ Subring.closure (𝒬.o J n '' A₀ ∪
    Set.range (𝒬.op J n) ∪ Set.range (fun z => (𝒬.δ J n z : 𝒬.R J n)) ∪ Set.range (fun z => (𝒬.t J n z : 𝒬.R J n)) ∪
    Set.range fun z => ((𝒬.t J n z)⁻¹ : (𝒬.R J n)ˣ).val) := Iff.rfl
theorem isE_mem (n : ℕ) (i : Fin q) (k : ℕ) (x : 𝒬.WeylInvariantLevelRing J n) (h : 𝒬.IsElementarySymmetricInvariant J n i k x) : x ∈ 𝒬.sub J A₀ n := by
  rw [sub_iff, h]
  refine Subring.sum_mem _ fun S _ => Subring.prod_mem _ fun a _ => Subring.subset_closure ?_
  exact Or.inl (Or.inr ⟨(i, a), rfl⟩)
theorem tW_mem (n : ℕ) (a : 𝒬.I n) : 𝒬.tW J n (MvPolynomial.X a) ∈ 𝒬.sub J A₀ n := by
  rw [sub_iff]
  exact Subring.subset_closure (Or.inl (Or.inl (Or.inl (Or.inr ⟨a, rfl⟩))))
end

section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ}
  {D : GlobalLiftingData l E Rank.r} {Q : ℕ → TaylorWilesPrimes q} {J : LvJ L Rank.r} {S : Finset (AdelicSymplecticBasics.Pl L)} {r : ℕ} {Λp : CompleteNoetherianLocalAlgebra E}
  (b : WeightChangeBaseData E L D Q J S r Λp) (x : ChangeOfWeight.WeightChangeSteps.Cx D Λp)
theorem thn_mem_sub (hH : ChangeOfWeight.WeightChangeSteps.AutomorphicDatumConditions b x) (n : ℕ) (g : G) (e : ℕ) :
    b.levelwiseMap n g e ∈ b.𝒬.sub (@maximalIdeal _ _ b.kA.lr) (A0 q r) n := by
  by_cases hg : g ∈ b.GaloisSubsetSequence n
  · rcases hH.hkD n g hg with ⟨i, rfl⟩ | ⟨a, -, ⟨a', -, hx, h1, h0⟩⟩
    · obtain ⟨hE, h1, h0⟩ := hH.hkQ n i
      refine fam_mem _ (b.levelwiseMap n ((Q n).φ i)⁻¹) Rank.r (fun k => ?_) h1 h0 e
      exact mem_subring_of_neg_one_pow_mul_mem _ (k.val + 1) _ (isE_mem _ _ _ n _ _ _ (hE k))
    · refine fam_mem _ (b.levelwiseMap n g) Rank.r (fun k => ?_) h1 h0 e
      rw [hx k]
      exact Subring.mul_mem _ (Subring.mul_mem _ (neg_one_pow_mem_subring _ _) (Subring.pow_mem _ (natCast_mem _ _) _))
        (tW_mem _ _ _ n _)
  · rw [hH.thOff n g e hg]; exact Subring.zero_mem _
end
end ChangeOfWeight.HeckeVariableExtension₂
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing
open IwahoriModel (Rank)
open FramedDeformation (TaylorWilesPrimes GlobalLiftingData)
open ChangeOfWeight.PatchingLocalRings

set_option linter.unusedVariables false
noncomputable section
namespace ChangeOfWeight.HeckeVariableExtension₂
section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ}
  {D : GlobalLiftingData l E Rank.r} {Q : ℕ → TaylorWilesPrimes q} {J : LvJ L Rank.r} {S : Finset (AdelicSymplecticBasics.Pl L)} {r : ℕ} {Λp : CompleteNoetherianLocalAlgebra E}
  (b : WeightChangeBaseData E L D Q J S r Λp) (x : ChangeOfWeight.WeightChangeSteps.Cx D Λp)
theorem sA_mem (hA : ChangeOfWeight.WeightChangeSteps.RingAndLocalBaseConditions b x) (s : b.kS.A.R) : b.sA s ∈ A0 q r := hA.coeff_free_of_variable s
theorem eta_mem (hA : ChangeOfWeight.WeightChangeSteps.RingAndLocalBaseConditions b x) (hH : ChangeOfWeight.WeightChangeSteps.AutomorphicDatumConditions b x) (i : Fin q) (a : Fin 1) : b.𝒜.η i a ∈ A0 q r := by
  have hc : 4 * x.bb + 4 ≤ x.c := le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _) hA.ck.1
  have h := (hH.fo ⟨fun _ _ => 0, fun _ => antitone_const⟩ 0 x.c hc hA.ck.2).sη i a
  have h2 : b.sA (MvPowerSeries.X i) = b.𝒜.η i a := h.2
  rw [← h2]
  exact sA_mem b x hA _
theorem y_max : b.y ∈ @maximalIdeal _ _ b.kA.lr := by
  letI := b.kA.lr
  rw [mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  have h := hu.map (MvPowerSeries.constantCoeff (R := OE E))
  rw [WeightChangeBaseData.y, MvPowerSeries.constantCoeff_X] at h
  exact not_isUnit_zero h
theorem coefficientExtensionForSubring_base (hN : Classicality.T.NormsNatural) (hA : ChangeOfWeight.WeightChangeSteps.RingAndLocalBaseConditions b x) (hH : ChangeOfWeight.WeightChangeSteps.AutomorphicDatumConditions b x)
    (hs : ∀ a : PS E (q + r + 1), ∃ a₀ ∈ A0 q r, ∃ a₁, a = a₀ + b.y * a₁) :
    CoefficientExtensionForSubring b.𝒜.𝔇 b.y (A0 q r)
      (fun n => (b.𝒬.sub (@maximalIdeal _ _ b.kA.lr) (A0 q r) n).map ((b.W.φ n).toRingHom.comp MvPolynomial.C)) :=
  yExtOfB hN _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ b.W.Pk _ _ _ _ _ _ _ _ b.𝒜.𝔇 b.W.φ b.W.ε (A0 q r) b.y b.W.pat
    (fun a => by rw [← hA.wη a 0]; exact eta_mem b x hA hH a 0) alg_mem_A0 hs (y_max b)
end
end ChangeOfWeight.HeckeVariableExtension₂
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing
open IwahoriModel (Rank)
open FramedDeformation (TaylorWilesPrimes GlobalLiftingData)
open ChangeOfWeight.PatchingLocalRings

set_option linter.unusedVariables false
noncomputable section
namespace ChangeOfWeight.HeckeVariableExtension₂
section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ}
  {D : GlobalLiftingData l E Rank.r} {Q : ℕ → TaylorWilesPrimes q} {J : LvJ L Rank.r} {S : Finset (AdelicSymplecticBasics.Pl L)} {r : ℕ} {Λp : CompleteNoetherianLocalAlgebra E}
  (b : WeightChangeBaseData E L D Q J S r Λp) (x : ChangeOfWeight.WeightChangeSteps.Cx D Λp)
theorem varpi_max (hA : ChangeOfWeight.WeightChangeSteps.RingAndLocalBaseConditions b x) : x.ϖ ∈ maximalIdeal (OE E) := by
  by_contra h
  rw [mem_maximalIdeal, mem_nonunits_iff, not_not] at h
  obtain ⟨e, w, he, hl, -, -⟩ := hA.ram
  have hl' : ((l : ℕ) : OE E) = x.ϖ ^ e * b.W.D.oe.symm (w : b.O') := by
    have := congrArg b.W.D.oe.symm hl
    rwa [map_natCast, map_mul, map_pow, hA.hϖ, RingEquiv.symm_apply_apply] at this
  have hlu : IsUnit ((l : ℕ) : OE E) := hl' ▸ (h.pow e).mul (w.isUnit.map b.W.D.oe.symm)
  exact (unit_iff.1 hlu) norm_natCast_coefficientRing_lt_one
theorem parameterValues_eq_C (hA : ChangeOfWeight.WeightChangeSteps.RingAndLocalBaseConditions b x) (a : Fin r → ℕ) (i : Fin r) :
    parameterValues b.A.R b.ϖ' x.c₁ a i = MvPowerSeries.C (x.ϖ ^ x.c₁ * (a i : OE E)) := by
  have hn : ((a i : ℕ) : b.O') = b.W.D.oe (a i : OE E) := (map_natCast _ _).symm
  simp only [parameterValues]
  rw [hA.hϖ, hn, ← map_pow, ← map_mul, hA.alg, MvPowerSeries.algebraMap_apply]
  rfl
theorem Imu_eq (hA : ChangeOfWeight.WeightChangeSteps.RingAndLocalBaseConditions b x) (a : Fin r → ℕ) :
    ChangeOfWeight.WeightChangeSteps.Iμ b x a false = parI (fun i : Fin r => (MvPowerSeries.X (iσ q r i) : b.A.R) - MvPowerSeries.C 0) r
      (parameterValues b.A.R b.ϖ' x.c₁ a) := by
  simp only [ChangeOfWeight.WeightChangeSteps.Iμ, patchingVariableIdeal, parI, parameterValues_eq_C b x hA, map_zero, sub_zero]
  simp
  congr 1
  ext z
  constructor
  · rintro ⟨i, rfl⟩; exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩; exact ⟨i, rfl⟩
theorem Imu_eq_true (hA : ChangeOfWeight.WeightChangeSteps.RingAndLocalBaseConditions b x) (a : Fin r → ℕ) :
    ChangeOfWeight.WeightChangeSteps.Iμ b x a true = parI (fun i : Fin r => (MvPowerSeries.X (iσ q r i) : b.A.R) - MvPowerSeries.C 0) r
      (parameterValues b.A.R b.ϖ' x.c₁ a) ⊔ Ideal.span {(MvPowerSeries.X (iy q r) : b.A.R)} := by
  rw [← Imu_eq b x hA a]; simp [ChangeOfWeight.WeightChangeSteps.Iμ, patchingVariableIdeal]
omit [Rank] in
theorem sigmaIndex_inj : Function.Injective (iσ q r) := by
  intro i j h
  have := congrArg Fin.val h
  simp [iσ] at this
  exact Fin.ext this
omit [Rank] in
theorem sigmaIndex_ne (i : Fin r) : iσ q r i ≠ iy q r := by
  simp only [iσ, iy]
  exact Fin.castSucc_ne_last _
theorem std_out (hA : ChangeOfWeight.WeightChangeSteps.RingAndLocalBaseConditions b x) (lam : ChangeOfWeight.WeightChangeSteps.Dom b) (a : Fin r → ℕ) :
    ProfiniteCoefficientModule.IsCokernelOfSmul b.y (b.Vμ (lam, a, false)) (b.Vμ (lam, a, true)) ∧ (∀ v : (b.Vμ (lam, a, true)).X, b.y • v = 0) ∧
    (∀ a' : b.A.R, ∃ b' ∈ A0 (E := E) q r, ∃ c : b.A.R, a' = b' + b.y * c) ∧
    ∃ eV : (b.Vμ (lam, a, false)).X ≃+ (ℕ → (b.Vμ (lam, a, true)).X),
      (∀ δ v, eV ((b.Vμ (lam, a, false)).act δ v) = fun k => (b.Vμ (lam, a, true)).act δ (eV v k)) ∧
      (∀ c ∈ A0 (E := E) q r, ∀ v, eV (c • v) = fun k => c • eV v k) ∧
      (∀ v k, eV (b.y • v) k = if k = 0 then 0 else eV v (k - 1)) ∧
      (∀ i, ∃ k, ∀ v ∈ (b.Vμ (lam, a, false)).F k, ∀ m < i, eV v m ∈ (b.Vμ (lam, a, true)).F i) ∧
      ∀ i, ∃ k, ∀ v, (∀ m < k, eV v m ∈ (b.Vμ (lam, a, true)).F k) → v ∈ (b.Vμ (lam, a, false)).F i := by
  letI : Algebra b.O' (MvPowerSeries (Fin (q + r + 1)) (OE E)) := b.aO
  letI : IsLocalRing (MvPowerSeries (Fin (q + r + 1)) (OE E)) := b.kA.lr
  have h1 := hA.std (lam, a, false)
  have h2 := hA.std (lam, a, true)
  rw [Imu_eq b x hA] at h1
  rw [Imu_eq_true b x hA] at h2
  exact _root_.ChangeOfWeight.stdYHolds _ b.O' b.LocalRingAtRank b.s b.ϖ' b.hL lam.1 lam.2 (OE E) b.W.D.oe (q + r + 1) r x.c₁ (iσ q r) (iy q r) a 0
    (A0 q r) _ _ (noethO hA.fd) (complO' hA.fd)
    (by rw [hA.hϖ, RingEquiv.symm_apply_apply]; exact varpi_max b x hA) hA.c₁.1 sigmaIndex_inj sigmaIndex_ne
    (fun _ => zero_mem _) (fun o => by
      have h := hA.alg (b.W.D.oe.symm o)
      rw [RingEquiv.apply_symm_apply] at h
      refine h.trans ?_
      rw [MvPowerSeries.algebraMap_apply]; rfl) mem_A0 h1 h2
end
end ChangeOfWeight.HeckeVariableExtension₂
end
end
