import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TorsionLimits.CentralCharacter
section

open ChangeOfWeight Filter NumberField IsLocalRing CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace CuspidalLimitParts
open InteriorCohomologyKernel
section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {F : UnitaryHeckeFrame l E L q U} {Z : TwistedFamilyData F} [IsLocalRing (PS E 2)] {o : F.Lc.V → Bool}
variable (F) in
abbrev RRn (n : ℕ) : Type := MvPolynomial (IxU Rank.r) (TensorExtensionRing (OE E) (PS E 2) (F.𝒬t.WeylInvariantLevelRing F.I n))
variable (F) in
abbrev ROn (n : ℕ) : Type := MvPolynomial (Option ℕ) (RRn F n)
structure PatchedPointChosenData (Φ : PowerSeriesCellFamily Z o) : Type 1 where
  D : ClassicalWeightData F
  w : AutomorphicCohomology.UnitaryWeight L
  a : (ArithmeticGroupCohomology.Level.triv ℚ (AutomorphicRepresentationsGL.Iw (F.pv F.v₀) (2 * Rank.r))).Act (MvPolynomial (Fin (2 * Rank.r) ⊕ Fin (2 * Rank.r)) ℚ)
  eK : MonoidAlgebra ℚ (LocalGeneralLinearGroup₂ F)
  r : ℕ
  h : Fin r → MonoidAlgebra ℚ (LocalGeneralLinearGroup₂ F)
  h' : Fin r → MonoidAlgebra ℚ (LocalGeneralLinearGroup₂ F)
  e : ℕ
  c : Ql l
  c' : Ql l
  β : Option ℕ → ∀ n i, (ClassicalModuleTower D Φ).N n i ⟶ (ClassicalModuleTower D Φ).N n i
  𝒩' : RepTower (ROn F) (IwahoriModel.VH.UUq L)
  ε : ∀ n i, (𝒩'.N n i).V ≃+ ((ClassicalModuleTower D Φ).N n i).V
  y' : (∀ n, ROn F n) →+* Ql l
  ℓ : ℕ → ℕ
  g : ∀ n, F.𝒬t.T F.I n
  g₀ : ∀ n, F.𝒬t.T F.I n
  N₀ : ℕ
  i : ℕ → ℕ
  x : ℕ → ∀ n, ROn F n → Ql l
structure PatchedPointChosenData.Ok (𝒢 : PointGaloisData Z) {Φ : PowerSeriesCellFamily Z o} (k : ℕ) (y : F.UnitaryPolynomialRing →+* Ql l) (bad : ℕ → Finset ℕ) (P : PatchedPointChosenData Φ) : Prop where
  phi : Φ.Ok
  dok : P.D.Ok (muK Z o k)
  weightAtPlace : AutomorphicCohomology.WeightComponentContinuity 𝒢.ι P.w (F.pv F.v₀) P.D.LocalWeightRep
  hts : ∀ δ i, htW 𝒢.ι P.w.a 𝒢.j δ i = muK Z o k (𝒢.em δ) i + i.val
  ihd : IwahoriHeckeIdentityData (F.pv F.v₀) (2 * Rank.r) P.a P.eK P.h P.h' P.e
  hint : ClearsDenominators P.D P.c' P.h P.h'
  ops : HasOps P.D Φ P.c P.c' (coeffDiscriminantHeckeElement P.a P.e) P.β
  cnz : P.c ≠ 0
  c_prime_ne_zero : P.c' ≠ 0
  auxiliaryPoint : IsIntegralPoint₂ ((Φ.𝒳t.al (IxU Rank.r)).comp MvPowerSeries.C) y
  one : ∀ n i (f : ((ClassicalModuleTower P.D Φ).N n i).V), heckePolynomialElement Φ (MvPolynomial.X 0) n • f = f
  rel : ∀ x, ∃ p p' : MvPolynomial (Fin (2 * Rank.r + 1)) (OE E),
      (∀ n i (f : ((ClassicalModuleTower P.D Φ).N n i).V), heckePolynomialElement Φ p n • (P.β x n i).hom f = heckePolynomialElement Φ p' n • f) ∧
      ∀ u : ℕ → Ql l, u 0 = 1 → (∀ i ≤ 2 * Rank.r, u i ≠ 0) → MvPolynomial.eval₂ (OE E).subtype (fun k => u k.val) p ≠ 0 ∧
        MvPolynomial.eval₂ (OE E).subtype (fun k => u k.val) p' = MvPolynomial.eval₂ (OE E).subtype (fun k => u k.val) p *
          coeffDiscriminantValue P.c P.c' ((l ^ 𝒢.f : ℕ) : Ql l) P.e (fun i : Fin (2 * Rank.r) =>
            normalisedUpEigenvalue F.v₀ (l ^ 𝒢.f) (muK Z o k) u (i.val + 1) / normalisedUpEigenvalue F.v₀ (l ^ 𝒢.f) (muK Z o k) u i.val) x
  adj : IsAdj (ClassicalModuleTower P.D Φ) P.β P.𝒩' P.ε
  ext : ∀ b : F.UnitaryPolynomialRing, P.y' (fun n => MvPolynomial.C (b n)) = y b
  fin : ∃ E' : Cf l, FiniteDimensional ℚ_[l] E' ∧ ∀ t, P.y' t ∈ OE E'
  eqZeroOfKills : ∀ b : ∀ n, ROn F n, (∀ i, ∀ᶠ n in (U : Filter ℕ), ∀ v : (P.𝒩'.N n i).V, b n • v = 0) → P.y' b = 0
  near : ∀ K (b : ∀ n, ROn F n), ∀ᶠ n in (U : Filter ℕ), ‖P.x K n (b n) - P.y' b‖ ≤ ‖(l : Ql l)‖ ^ K
  primeConditions : ∀ n, (P.ℓ n).Prime ∧ P.ℓ n ∉ bad n ∧ MiddleDegreeVanishing.SplitsCompletelyIn L (P.ℓ n) ∧ (∀ v : Pl L, ((P.ℓ n : ℕ) : 𝓞 L) ∈ v.asIdeal → v ∉ F.PlacesWithAuxiliary n) ∧
    IsGenU F.𝒬t F.twistedPlaceIndex F.I n (P.ℓ n) (P.g n) ∧
    ∀ j < AutomorphicCohomology.middleDegree L, KillsCohomologyAtLevel (Y := UnitaryLines L) Z.Pkt.𝒞 F.Pt IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp n j (algebraMap (F.𝒬t.T F.I n) (F.𝒬t.R F.I n) (P.g n ^ P.N₀))
  lev : ∀ K, ∀ᶠ n in (U : Filter ℕ), (Φ.𝒳t.I ^ Φ.𝒳t.κ n • ⊤ : Submodule (PS E 2) (P.D.V.q (P.i K)).X) = ⊥ ∧ ApH K (P.x K n) ∧
    (∀ o' : OE E, ‖P.x K n (MvPolynomial.C (Φ.𝒳t.al _ (MvPowerSeries.C o') n)) - (o' : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ K) ∧
    ∀ b, (∀ v ∈ interiorCohomology₂ (bdU L) (P.𝒩'.N n (P.i K)) (AutomorphicCohomology.middleDegree L), b • v = 0) → ‖P.x K n (MvPolynomial.C (F.tU n (P.g₀ n)) * b)‖ ≤ ‖(l : Ql l)‖ ^ K
  gnz : y (fun n => F.tU n (P.g₀ n)) ≠ 0
  tnz : y (fun n => F.tU n (P.g n)) ≠ 0
  unz : ∀ i ≤ 2 * Rank.r, normalisedUpEigenvalue F.v₀ (l ^ 𝒢.f) (muK Z o k) (F.yU y) i ≠ 0
  eigenvalueRatiosSeparated : ∀ a b : Fin (2 * Rank.r), a ≠ b → normalisedUpEigenvalue F.v₀ (l ^ 𝒢.f) (muK Z o k) (F.yU y) (a.val + 1) / normalisedUpEigenvalue F.v₀ (l ^ 𝒢.f) (muK Z o k) (F.yU y) a.val ≠
    ((l ^ 𝒢.f : ℕ) : Ql l) * (normalisedUpEigenvalue F.v₀ (l ^ 𝒢.f) (muK Z o k) (F.yU y) (b.val + 1) / normalisedUpEigenvalue F.v₀ (l ^ 𝒢.f) (muK Z o k) (F.yU y) b.val)
def LevB (𝒢 : PointGaloisData Z) (N₁ N₂ : ℕ) (bad : ℕ → Finset ℕ) : Prop :=
  ∀ o (Φ : PowerSeriesCellFamily Z o) μ (D : ClassicalWeightData F) (w : AutomorphicCohomology.UnitaryWeight L) a eK (r : ℕ) (h h' : Fin r → _) (e : ℕ) (c c' : Ql l) β
    (𝒩' : RepTower (fun n => MvPolynomial (Option ℕ) (MvPolynomial (IxU Rank.r) (TensorExtensionRing (OE E) (PS E 2) (F.𝒬t.WeylInvariantLevelRing F.I n)))) (IwahoriModel.VH.UUq L)) ε
    (n i K ℓ N₀ : ℕ) (g g₀ : F.𝒬t.T F.I n)
    (x : MvPolynomial (Option ℕ) (MvPolynomial (IxU Rank.r) (TensorExtensionRing (OE E) (PS E 2) (F.𝒬t.WeylInvariantLevelRing F.I n))) → Ql l), Φ.Ok → D.Ok μ → AutomorphicCohomology.WeightComponentContinuity 𝒢.ι w (F.pv F.v₀) D.LocalWeightRep → IwahoriHeckeIdentityData (F.pv F.v₀) (2 * Rank.r) a eK h h' e →
    ClearsDenominators D c' h h' → HasOps D Φ c c' (coeffDiscriminantHeckeElement a e) β → IsAdj (ClassicalModuleTower D Φ) β 𝒩' ε → (Φ.𝒳t.I ^ Φ.𝒳t.κ n • ⊤ : Submodule (PS E 2) (D.V.q i).X) = ⊥ →
    ℓ.Prime → ℓ ∉ bad n → MiddleDegreeVanishing.SplitsCompletelyIn L ℓ → (∀ v : Pl L, (ℓ : 𝓞 L) ∈ v.asIdeal → v ∉ F.PlacesWithAuxiliary n) → IsGenU F.𝒬t F.twistedPlaceIndex F.I n ℓ g →
    (∀ j < AutomorphicCohomology.middleDegree L, KillsCohomologyAtLevel (Y := UnitaryLines L) Z.Pkt.𝒞 F.Pt IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp n j (algebraMap (F.𝒬t.T F.I n) (F.𝒬t.R F.I n) (g ^ N₀))) →
    ApH K x → (∀ o' : OE E, ‖x (MvPolynomial.C (Φ.𝒳t.al _ (MvPowerSeries.C o') n)) - (o' : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ K) →
    (∀ b, (∀ v ∈ interiorCohomology₂ (bdU L) (𝒩'.N n i) (AutomorphicCohomology.middleDegree L), b • v = 0) → ‖x (MvPolynomial.C (F.tU n g₀) * b)‖ ≤ ‖(l : Ql l)‖ ^ K) →
    ∃ (m : ℕ) (P : Fin m → Cusp L (Fin (2 * Rank.r))),
      (∀ j, UnitaryTraceFormula.Coh w.a (P j) ∧ UnitaryTraceFormula.SphIn (P j) ∧ (∀ v ∉ F.PlacesWithAuxiliary n, ((P j).loc v).Sph) ∧ ((P j).loc (F.pv F.v₀)).Sph ∧
        ∀ y, ‖scaledHeckeEigenvalues 𝒢.ι (F.PlacesWithAuxiliary n) (F.pv F.v₀) c (P j) y‖ ≤ 1) ∧
      ∀ Q : MvPolynomial (UnitaryTraceFormula.Ix (2 * Rank.r) (F.PlacesWithAuxiliary n) ⊕ ℕ) (Ol l), (∀ j, MvPolynomial.aeval (scaledHeckeEigenvalues 𝒢.ι (F.PlacesWithAuxiliary n) (F.pv F.v₀) c (P j)) Q = 0) →
        ‖x (MvPolynomial.C (F.tU n g₀)) * (Fintype.card (NormFunctor.WQ q (2 * Rank.r)) : Ql l) * x (MvPolynomial.C (F.tU n g)) ^ (N₀ * N₂ + N₁) *
          x (MvPolynomial.X none) * MvPolynomial.aeval (Sum.elim (fun y => x (MvPolynomial.C (F.tU n (F.iU n y))))
            fun k => x (MvPolynomial.X (some k))) Q‖ ≤ ‖(l : Ql l)‖ ^ K
end
def GenericChoiceWithApproximation : Prop := WtOf → KerEx → GenericElementValue.GenVal → T.TowerBaseRingChange → T.BrF → T.TwOf → SpreadNz → T.TwLaw → T.IntPt → T.ConeInt → T.OperatorQuotientFinite → T.KerLaw → T.IntAdj → T.IntSh → T.LevelIsInducedModule → T.UnitaryCohomologyVanishing → T.IwahoriHeckeIdentity →
  (∀ [Rank], T.IwahoriGaloisDeterminant) → T.SidonMultisetUnique → 
  T.ForallBoundedGaloisData fun l _ E L _ _ q U _ _ F Z 𝒢 => ∀ o (Φ : PowerSeriesCellFamily Z o) M s, Φ.Ok → IsSidonDirection (Z := Z) (o := o) M s → ∀ bad : ℕ → Finset ℕ,
  ∃ N k₀ : ℕ, ∀ k ≥ k₀, ∀ y : F.UnitaryPolynomialRing →+* Ql l, IsIntegralPoint₂ ((Φ.𝒳t.al (IxU Rank.r)).comp MvPowerSeries.C) y →
    (∀ t, ‖y t - Φ.pointOnThirdRing t‖ ≤ ‖(l : Ql l)‖ ^ N) → IsClassicalModuleAt Φ k y → ∃ P : PatchedPointChosenData Φ, P.Ok 𝒢 k y bad
def PatchedPointOperatorValues : Prop := T.ForallBoundedGaloisData fun l _ E L _ _ q U _ _ F Z 𝒢 => ∀ o (Φ : PowerSeriesCellFamily Z o) k (y : F.UnitaryPolynomialRing →+* Ql l) bad (P : PatchedPointChosenData Φ), P.Ok 𝒢 k y bad →
  ∀ x, P.y' (fun _ => MvPolynomial.X x) = coeffDiscriminantValue P.c P.c' ((l ^ 𝒢.f : ℕ) : Ql l) P.e (fun i : Fin (2 * Rank.r) =>
    normalisedUpEigenvalue F.v₀ (l ^ 𝒢.f) (muK Z o k) (F.yU y) (i.val + 1) / normalisedUpEigenvalue F.v₀ (l ^ 𝒢.f) (muK Z o k) (F.yU y) i.val) x
def CuspLimitOfLevelBound : Prop := T.ForallBoundedGaloisData fun l _ E L _ _ q U _ _ F Z 𝒢 => ∀ N₁ N₂ bad, LevB 𝒢 N₁ N₂ bad →
  ∀ o (Φ : PowerSeriesCellFamily Z o) k (y : F.UnitaryPolynomialRing →+* Ql l) (P : PatchedPointChosenData Φ), P.Ok 𝒢 k y bad →
  (∀ x, P.y' (fun _ => MvPolynomial.X x) = coeffDiscriminantValue P.c P.c' ((l ^ 𝒢.f : ℕ) : Ql l) P.e (fun i : Fin (2 * Rank.r) =>
    normalisedUpEigenvalue F.v₀ (l ^ 𝒢.f) (muK Z o k) (F.yU y) (i.val + 1) / normalisedUpEigenvalue F.v₀ (l ^ 𝒢.f) (muK Z o k) (F.yU y) i.val) x) → Goal 𝒢 o k y
theorem asm_of (hA : GenericChoiceWithApproximation) (hB : PatchedPointOperatorValues) (hC : CuspLimitOfLevelBound) : Asm := by
  intro hW hK hLv hG hBC hBr hTw hSp h2 h5 h6 h7 hKL hIA hIS hIU hVU hFa hGD hSd _ l _ E L _ _ q U _ _ F Z hF hZ hB' 𝒢 h𝒢 o Φ M s hΦ hD
  obtain ⟨N₁, N₂, bad, hbad⟩ := hLv hKL hIS hIU hGD l E L q U F Z hF hZ hB' 𝒢 h𝒢
  obtain ⟨N, k₀, hk⟩ := hA hW hK hG hBC hBr hTw hSp h2 h5 h6 h7 hKL hIA hIS hIU hVU hFa hGD hSd l E L q U F Z hF hZ hB' 𝒢 h𝒢
    o Φ M s hΦ hD bad
  refine ⟨N, k₀, fun k hk₀ y hy hN hCl => ?_⟩
  obtain ⟨P, hP⟩ := hk k hk₀ y hy hN hCl
  exact hC l E L q U F Z hF hZ hB' 𝒢 h𝒢 N₁ N₂ bad hbad o Φ k y P hP (hB l E L q U F Z hF hZ hB' 𝒢 h𝒢 o Φ k y bad P hP)
end CuspidalLimitParts
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField IsLocalRing CategoryTheory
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
namespace TowerKillingConditions
open InteriorCohomologyKernel CuspidalLimitParts
def WeightEventuallyMonotone : Prop := T.ForallBoundedGaloisData fun l _ E L _ _ q U _ _ F Z 𝒢 => ∀ o (Φ : PowerSeriesCellFamily Z o) M s, Φ.Ok → IsSidonDirection (Z := Z) (o := o) M s →
  ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ e, F.Lc.pl e = F.v₀ → Monotone (muK Z o k e)
def TowerAnnihilatorChoice : Prop := WtOf → KerEx → GenericElementValue.GenVal → T.TowerBaseRingChange → T.BrF → T.TwOf → SpreadNz → T.TwLaw → T.IntPt → T.ConeInt → T.OperatorQuotientFinite → T.KerLaw → T.IntAdj → T.IntSh → T.LevelIsInducedModule → T.UnitaryCohomologyVanishing → T.IwahoriHeckeIdentity →
  (∀ [Rank], T.IwahoriGaloisDeterminant) → T.SidonMultisetUnique → 
  T.ForallBoundedGaloisData fun l _ E L _ _ q U _ _ F Z 𝒢 => ∀ o (Φ : PowerSeriesCellFamily Z o) M s, Φ.Ok → IsSidonDirection (Z := Z) (o := o) M s → ∀ bad : ℕ → Finset ℕ,
  ∃ (N N₀ : ℕ) (ℓ : ℕ → ℕ) (g g₀ : ∀ n, F.𝒬t.T F.I n),
    (∀ n, (ℓ n).Prime ∧ ℓ n ∉ bad n ∧ MiddleDegreeVanishing.SplitsCompletelyIn L (ℓ n) ∧ (∀ v : Pl L, ((ℓ n : ℕ) : 𝓞 L) ∈ v.asIdeal → v ∉ F.PlacesWithAuxiliary n) ∧
      IsGenU F.𝒬t F.twistedPlaceIndex F.I n (ℓ n) (g n) ∧
      ∀ j < AutomorphicCohomology.middleDegree L, KillsCohomologyAtLevel (Y := UnitaryLines L) Z.Pkt.𝒞 F.Pt IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp n j (algebraMap (F.𝒬t.T F.I n) (F.𝒬t.R F.I n) (g n ^ N₀))) ∧
    (∀ μ (D : ClassicalWeightData F), D.Ok μ → ((ClassicalModuleTower D Φ).cy IntegralDuality.InvariantDownwardFamily.all (bdU L)).KillsCohomology₂ U (AutomorphicCohomology.middleDegree L + 1) fun n => F.tU n (g₀ n)) ∧
    ∀ y : F.UnitaryPolynomialRing →+* Ql l, IsIntegralPoint₂ ((Φ.𝒳t.al (IxU Rank.r)).comp MvPowerSeries.C) y → (∀ t, ‖y t - Φ.pointOnThirdRing t‖ ≤ ‖(l : Ql l)‖ ^ N) →
      y (fun n => F.tU n (g n)) ≠ 0 ∧ y (fun n => F.tU n (g₀ n)) ≠ 0
def TowerSideConditions : Prop := WtOf → KerEx → GenericElementValue.GenVal → T.TowerBaseRingChange → T.BrF → T.TwOf → SpreadNz → T.TwLaw → T.IntPt → T.ConeInt → T.OperatorQuotientFinite → T.KerLaw → T.IntAdj → T.IntSh → T.LevelIsInducedModule → T.UnitaryCohomologyVanishing → T.IwahoriHeckeIdentity →
  (∀ [Rank], T.IwahoriGaloisDeterminant) → T.SidonMultisetUnique → 
  T.ForallBoundedGaloisData fun l _ E L _ _ q U _ _ F Z 𝒢 => ∀ o (Φ : PowerSeriesCellFamily Z o) μ (D : ClassicalWeightData F), Φ.Ok → D.Ok μ →
    FiniteDimensional ℚ_[l] E ∧ ((ClassicalModuleTower D Φ).cy IntegralDuality.InvariantDownwardFamily.all (bdU L)).Bdd U ∧ ((ClassicalModuleTower D Φ).cy (Y := UnitaryLines L) IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp).Bdd U ∧
    (∀ x ∈ maximalIdeal (PS E 2), ((ClassicalModuleTower D Φ).cy (Y := UnitaryLines L) IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp).Nil U (Φ.𝒳t.al (IxU Rank.r) x)) ∧
    ∀ i, ∀ᶠ n in (U : Filter ℕ), (Φ.𝒳t.I ^ Φ.𝒳t.κ n • ⊤ : Submodule (PS E 2) (D.V.q i).X) = ⊥
end TowerKillingConditions
end Classicality
end
end
section

open Filter
open AutomorphyLiftingStatement (Ql)
open LocalLiftingRing (Cf OE)

noncomputable section
namespace Classicality
namespace CoefficientApproximation
def UniformApproximationOnConstants : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (R : ℕ → Type) [∀ n, CommRing (R n)] (U : Ultrafilter ℕ)
  (f : OE E →+* ∀ n, R n) (y : (∀ n, R n) →+* Ql l) (x : ∀ n, R n → Ql l) (K : ℕ), FiniteDimensional ℚ_[l] E →
  (∀ c, y (f c) = c) → (∀ᶠ n in (U : Filter ℕ), ApH K (x n)) →
  (∀ b : ∀ n, R n, ∀ᶠ n in (U : Filter ℕ), ‖x n (b n) - y b‖ ≤ ‖(l : Ql l)‖ ^ K) →
  ∀ᶠ n in (U : Filter ℕ), ∀ c : OE E, ‖x n (f c n) - c‖ ≤ ‖(l : Ql l)‖ ^ K
end CoefficientApproximation
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField IsLocalRing CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open IwahoriModel (Rank)

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace GenericChoiceAssembly
open InteriorCohomologyKernel CuspidalLimitParts TowerKillingConditions CoefficientApproximation
theorem norm_natCast_prime_le_one (l : ℕ) [Fact l.Prime] : ‖(l : Ql l)‖ ≤ 1 := by
  have h := AutomorphyLiftingStatement.mem_padicClosureIntegers_iff_norm_le_one₂.mp (l : Ol l).2
  simpa using h
set_option maxHeartbeats 3000000 in
theorem genericChoiceWithApproximation_of (hM : WeightEventuallyMonotone) (hK : TowerAnnihilatorChoice) (hS : TowerSideConditions) (hC : UniformApproximationOnConstants) : GenericChoiceWithApproximation := by
  intro hW hKE hG hBC hBr hTw hSp h2 h5 h6 h7 hKL hIA hIS hIU hVU hFa hGD hSd _ l _ E L _ _ q U _ _ F Z hF hZ hB' 𝒢 h𝒢 o Φ M s hΦ hD bad
  obtain ⟨k₁, hk₁⟩ := hM l E L q U F Z hF hZ hB' 𝒢 h𝒢 o Φ M s hΦ hD
  obtain ⟨N₂, k₂, hsp⟩ := hSp hSd l E L q U F Z hF hZ hB' 𝒢 h𝒢 o Φ M s hΦ hD
  obtain ⟨N₃, N₀, ℓ, g, g₀, hℓ, hkil, hnz⟩ := hK hW hKE hG hBC hBr hTw hSp h2 h5 h6 h7 hKL hIA hIS hIU hVU hFa hGD hSd l E L q U F Z hF hZ hB' 𝒢 h𝒢 o Φ M s hΦ hD bad
  refine ⟨max N₂ N₃, max k₁ k₂, fun k hk y hy hN hCl => ?_⟩
  have hl0 : (0 : ℝ) ≤ ‖(l : Ql l)‖ := norm_nonneg _
  have hN₂ : ∀ t, ‖y t - Φ.pointOnThirdRing t‖ ≤ ‖(l : Ql l)‖ ^ N₂ := fun t =>
    (hN t).trans (pow_le_pow_of_le_one hl0 (norm_natCast_prime_le_one l) (le_max_left _ _))
  have hN₃ : ∀ t, ‖y t - Φ.pointOnThirdRing t‖ ≤ ‖(l : Ql l)‖ ^ N₃ := fun t =>
    (hN t).trans (pow_le_pow_of_le_one hl0 (norm_natCast_prime_le_one l) (le_max_right _ _))
  obtain ⟨hu, hspr⟩ := hsp k (le_of_max_le_right hk) y hy hN₂
  obtain ⟨D, w, hDok, hwt, hht, hfin, hz⟩ := hW l E L q U F Z hF hZ hB' 𝒢 h𝒢 o Φ k y (hk₁ k (le_of_max_le_left hk)) hCl
  obtain ⟨a, eK, r, h, h', e, hI⟩ := iwahoriHeckeIdentityData_of_identity hFa L (F.pv F.v₀) (2 * Rank.r)
  obtain ⟨c, c', β, hc, hc', hInt, hOps, hcomm, htr, hone, hrel⟩ :=
    hKE hKL l E L q U F Z hF hZ hB' 𝒢 h𝒢 o Φ (muK Z o k) D a eK r h h' e hΦ hDok hI
  obtain ⟨hE, hBd1, hBd2, hNil, hbot⟩ := hS hW hKE hG hBC hBr hTw hSp h2 h5 h6 h7 hKL hIA hIS hIU hVU hFa hGD hSd l E L q U F Z hF hZ hB' 𝒢 h𝒢 o Φ (muK Z o k) D hΦ hDok
  obtain ⟨hg, hg₀⟩ := hnz y hy hN₃
  obtain ⟨𝒩', eA, y', hadj, hext, hfin', hkil', hx⟩ := hIA h2 h5 h6 h7 l E 2 (RRn F) U (IwahoriModel.VH.UUq L) (UnitaryLines L) (Option ℕ)
    (Φ.𝒳t.al (IxU Rank.r)) (ClassicalModuleTower D Φ) (bdU L) β Φ.θU (fun n => F.tU n (g₀ n)) (AutomorphicCohomology.middleDegree L) y hE (by with_reducible_and_instances exact hcomm) (by with_reducible_and_instances exact htr)
    (by with_reducible_and_instances exact hBd1) (by with_reducible_and_instances exact hBd2) (by with_reducible_and_instances exact hNil) (by with_reducible_and_instances exact hfin) (by with_reducible_and_instances exact hy)
    (by with_reducible_and_instances exact hkil _ D hDok) (by with_reducible_and_instances exact hz)
  choose iK xK hxK using hx
  let fC : OE E →+* ∀ n, ROn F n := (Pi.ringHom fun n => (MvPolynomial.C).comp (Pi.evalRingHom (RRn F) n)).comp
    ((Φ.𝒳t.al (IxU Rank.r)).comp MvPowerSeries.C)
  have hcf : ∀ K, ∀ᶠ n in (U : Filter ℕ), ∀ c : OE E, ‖xK K n (fC c n) - c‖ ≤ ‖(l : Ql l)‖ ^ K := fun K =>
    hC l E (ROn F) U fC y' (xK K) K hE (fun c => (hext _).trans (hy.con c)) ((hxK K).1.mono fun n hn => hn.2) (hxK K).2
  refine ⟨⟨D, w, a, eK, r, h, h', e, c, c', β, 𝒩', eA, y', ℓ, g, g₀, N₀, iK, xK⟩, ?_⟩
  exact ⟨hΦ, hDok, hwt, hht, hI, hInt, hOps, hc, hc', hy, hone, hrel, hadj, hext, hfin', hkil', fun K => (hxK K).2, hℓ,
    fun K => ((hbot (iK K)).and ((hxK K).1.and (hcf K))).mono fun n hn => ⟨hn.1, hn.2.1.2, hn.2.2, hn.2.1.1⟩, hg₀, hg, hu, hspr⟩
end GenericChoiceAssembly
end Classicality
end
end
section

open IwahoriModel (Rank)

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace WeightMonotonicity
open InteriorCohomologyKernel TowerKillingConditions
theorem weightEventuallyMonotone_holds : WeightEventuallyMonotone := by
  intro _ l _ E L _ _ q U _ _ F Z hF hZ hB' 𝒢 h𝒢 o Φ M s hΦ hD
  obtain ⟨hM, hη, hs, -, -⟩ := hD
  classical
  let B : ℤ := ∑ e, ∑ i, |wtU F.Lc.pl o Z.β Rank.r e i|
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨B.toNat * 2 + 1, fun k hk e he => ?_⟩
  have hbd : ∀ i, |wtU F.Lc.pl o Z.β Rank.r e i| ≤ B := fun i =>
    (Finset.single_le_sum (f := fun i => |wtU F.Lc.pl o Z.β Rank.r e i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans
      (Finset.single_le_sum (f := fun e => ∑ i, |wtU F.Lc.pl o Z.β Rank.r e i|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ e))
  have hlk : (k : ℤ) < (l : ℤ) ^ k := by exact_mod_cast Nat.lt_pow_self (Fact.out : l.Prime).one_lt
  have hkB : 2 * B + 1 ≤ (k : ℤ) := by
    have : (B.toNat : ℤ) = B := Int.toNat_of_nonneg hB0
    omega
  have hM1 : (1 : ℤ) ≤ (M : ℤ) := by exact_mod_cast hM
  intro i j hij
  rcases eq_or_lt_of_le hij with h | h
  · rw [h]
  have hsij : s i + 1 ≤ s j := hs h
  have hi := abs_le.mp (hbd i)
  have hj := abs_le.mp (hbd j)
  have hprod : (1 : ℤ) ≤ (M : ℤ) * (s j - s i) := by nlinarith
  have hP : (l : ℤ) ^ k ≤ (l : ℤ) ^ k * ((M : ℤ) * (s j - s i)) := by
    have : (0 : ℤ) ≤ (l : ℤ) ^ k := by positivity
    nlinarith
  show wtU F.Lc.pl o Z.β Rank.r e i + (l : ℤ) ^ k * wtU F.Lc.pl o Z.η 0 e i ≤
    wtU F.Lc.pl o Z.β Rank.r e j + (l : ℤ) ^ k * wtU F.Lc.pl o Z.η 0 e j
  rw [hη e he]
  simp only
  nlinarith
end WeightMonotonicity
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField IsLocalRing CategoryTheory
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open IwahoriModel (Rank)
open AutomorphyLiftingStatement (Ql Ol)
open CharactersWithLocalConditions (Fld)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace UOperatorPointValues
open InteriorCohomologyKernel CuspidalLimitParts
section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {F : UnitaryHeckeFrame l E L q U} {Z : TwistedFamilyData F} [IsLocalRing (PS E 2)] {o : F.Lc.V → Bool}

set_option maxHeartbeats 2000000 in
theorem pointValue_eq_of_smul_eq {𝒢 : PointGaloisData Z} {Φ : PowerSeriesCellFamily Z o} {k : ℕ} {y : F.UnitaryPolynomialRing →+* Ql l} {bad : ℕ → Finset ℕ} (P : PatchedPointChosenData Φ)
    (hP : P.Ok 𝒢 k y bad) (t s : ∀ n, ROn F n)
    (h : ∀ n i (v : (P.𝒩'.N n i).V), P.ε n i (t n • v) = P.ε n i (s n • v)) : P.y' t = P.y' s := by
  have h0 : P.y' (t - s) = 0 := by
    apply hP.eqZeroOfKills
    intro i
    refine Filter.Eventually.of_forall fun n v => ?_
    have e1 : (t - s) n • v = t n • v - s n • v := sub_smul (t n) (s n) v
    have e2 : P.ε n i ((t - s) n • v) = 0 := by
      rw [e1, AddEquiv.map_sub, h, sub_self]
    exact (AddEquiv.map_eq_zero_iff _).mp e2
  exact sub_eq_zero.mp ((map_sub P.y' t s).symm.trans h0)

theorem polU_eq_eval2 (Φ : PowerSeriesCellFamily Z o) (p : MvPolynomial (Fin (2 * Rank.r + 1)) (OE E)) :
    heckePolynomialElement Φ p = MvPolynomial.eval₂ ((Φ.𝒳t.al (IxU Rank.r)).comp MvPowerSeries.C)
      (fun k => fun _ => MvPolynomial.X (.inr k)) p := by
  funext n
  have := MvPolynomial.eval₂_comp_left (Pi.evalRingHom (fun n => RRn F n) n)
    ((Φ.𝒳t.al (IxU Rank.r)).comp MvPowerSeries.C) (fun k => fun _ => MvPolynomial.X (.inr k)) p
  rw [Pi.evalRingHom_apply] at this
  rw [this]
  rfl

set_option maxHeartbeats 2000000 in
theorem point_uPolynomial_eq_eval {𝒢 : PointGaloisData Z} {Φ : PowerSeriesCellFamily Z o} {k : ℕ} {y : F.UnitaryPolynomialRing →+* Ql l} {bad : ℕ → Finset ℕ} (P : PatchedPointChosenData Φ)
    (hP : P.Ok 𝒢 k y bad) (p : MvPolynomial (Fin (2 * Rank.r + 1)) (OE E)) :
    P.y' (fun n => MvPolynomial.C (heckePolynomialElement Φ p n)) = MvPolynomial.eval₂ (OE E).subtype (fun k => F.yU y k.val) p := by
  rw [hP.ext (heckePolynomialElement Φ p), polU_eq_eval2, MvPolynomial.eval₂_comp_left]
  congr 1
  · exact RingHom.ext fun c => hP.auxiliaryPoint.con c
  · funext j
    simp [UnitaryHeckeFrame.yU, j.isLt]

set_option maxHeartbeats 2000000 in
theorem yU_zero_eq_one {𝒢 : PointGaloisData Z} {Φ : PowerSeriesCellFamily Z o} {k : ℕ} {y : F.UnitaryPolynomialRing →+* Ql l} {bad : ℕ → Finset ℕ} (P : PatchedPointChosenData Φ)
    (hP : P.Ok 𝒢 k y bad) : F.yU y 0 = 1 := by
  have h1 := pointValue_eq_of_smul_eq P hP (fun n => MvPolynomial.C (heckePolynomialElement Φ (MvPolynomial.X 0) n)) 1 (fun n i v => by
    rw [hP.adj.con, hP.one, Pi.one_apply, one_smul])
  rw [point_uPolynomial_eq_eval P hP, map_one, MvPolynomial.eval₂_X] at h1
  simpa using h1

theorem yU_ne_zero_of_le {𝒢 : PointGaloisData Z} {Φ : PowerSeriesCellFamily Z o} {k : ℕ} {y : F.UnitaryPolynomialRing →+* Ql l} {bad : ℕ → Finset ℕ} (P : PatchedPointChosenData Φ)
    (hP : P.Ok 𝒢 k y bad) (i : ℕ) (hi : i ≤ 2 * Rank.r) : F.yU y i ≠ 0 := by
  have h := hP.unz i hi
  unfold normalisedUpEigenvalue at h
  exact right_ne_zero_of_mul (left_ne_zero_of_mul h)

end
end UOperatorPointValues
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField IsLocalRing CategoryTheory
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open IwahoriModel (Rank)
open AutomorphyLiftingStatement (Ql Ol)
open CharactersWithLocalConditions (Fld)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace PointValueRelations
open InteriorCohomologyKernel CuspidalLimitParts UOperatorPointValues
section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {F : UnitaryHeckeFrame l E L q U} {Z : TwistedFamilyData F} [IsLocalRing (PS E 2)] {o : F.Lc.V → Bool}

set_option maxHeartbeats 2000000 in
theorem act_rel {𝒢 : PointGaloisData Z} {Φ : PowerSeriesCellFamily Z o} {k : ℕ} {y : F.UnitaryPolynomialRing →+* Ql l} {bad : ℕ → Finset ℕ} (P : PatchedPointChosenData Φ)
    (hP : P.Ok 𝒢 k y bad) (x : Option ℕ) (a b : F.UnitaryPolynomialRing)
    (hop : ∀ n i (f : ((ClassicalModuleTower P.D Φ).N n i).V), a n • (P.β x n i).hom f = b n • f) (n i : ℕ) (v : (P.𝒩'.N n i).V) :
    P.ε n i ((MvPolynomial.C (a n) * MvPolynomial.X x : ROn F n) • v) = P.ε n i ((MvPolynomial.C (b n) : ROn F n) • v) := by
  rw [mul_smul, hP.adj.con, hP.adj.var, hP.adj.con]
  exact hop n i _

set_option maxHeartbeats 2000000 in
theorem val_b {𝒢 : PointGaloisData Z} {Φ : PowerSeriesCellFamily Z o} {k : ℕ} {y : F.UnitaryPolynomialRing →+* Ql l} {bad : ℕ → Finset ℕ} (P : PatchedPointChosenData Φ)
    (hP : P.Ok 𝒢 k y bad) (x : Option ℕ) :
    P.y' (fun _ => MvPolynomial.X x) = coeffDiscriminantValue P.c P.c' ((l ^ 𝒢.f : ℕ) : Ql l) P.e (fun i : Fin (2 * Rank.r) =>
      normalisedUpEigenvalue F.v₀ (l ^ 𝒢.f) (muK Z o k) (F.yU y) (i.val + 1) / normalisedUpEigenvalue F.v₀ (l ^ 𝒢.f) (muK Z o k) (F.yU y) i.val) x := by
  obtain ⟨p, p', hop, hev⟩ := hP.rel x
  have hu0 : F.yU y 0 = 1 := yU_zero_eq_one P hP
  have hun : ∀ i ≤ 2 * Rank.r, F.yU y i ≠ 0 := yU_ne_zero_of_le P hP
  obtain ⟨hne, heq⟩ := hev (F.yU y) hu0 hun
  have h1 := pointValue_eq_of_smul_eq P hP (fun n => MvPolynomial.C (heckePolynomialElement Φ p n) * MvPolynomial.X x)
    (fun n => MvPolynomial.C (heckePolynomialElement Φ p' n)) (act_rel P hP x (heckePolynomialElement Φ p) (heckePolynomialElement Φ p') hop)
  have hm : P.y' (fun n => MvPolynomial.C (heckePolynomialElement Φ p n) * MvPolynomial.X x) =
      P.y' (fun n => MvPolynomial.C (heckePolynomialElement Φ p n)) * P.y' (fun _ => MvPolynomial.X x) :=
    map_mul P.y' (fun n => MvPolynomial.C (heckePolynomialElement Φ p n)) (fun _ => MvPolynomial.X x)
  rw [hm, point_uPolynomial_eq_eval P hP, point_uPolynomial_eq_eval P hP, heq] at h1
  exact mul_left_cancel₀ hne h1

end
end PointValueRelations

namespace CuspidalLimitParts
theorem patchedPointOperatorValues_holds : PatchedPointOperatorValues := by
  intro _ l _ E L _ _ q U _ _ F Z hF hZ hB' 𝒢 h𝒢 o Φ k y bad P hP x
  exact PointValueRelations.val_b P hP x
end CuspidalLimitParts
end Classicality

end
end
section

open CharactersWithLocalConditions (Fld)
open AdelicSymplecticBasics (Pl)
open AutomorphicRepresentationsGL (Cusp)

namespace Classicality
namespace SatakeCuspidalLimit
def SphericalSatakeMultisetCard : Prop := ∀ (L : Fld) [NumberField L] (N : ℕ) (P : Cusp L (Fin N)) (v : Pl L), 0 < N → (P.loc v).Sph →
  Multiset.card (AutomorphicTensorProduct.sat (P.loc v)) = N
def CuspLimitOfSatake : Prop := SphericalSatakeMultisetCard → CuspidalLimitParts.CuspLimitOfLevelBound
end SatakeCuspidalLimit
end Classicality
end
