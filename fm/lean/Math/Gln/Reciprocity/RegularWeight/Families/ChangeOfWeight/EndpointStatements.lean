import Gln.Reciprocity.RegularWeight.Statements.WeightChange.Main
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.OneParameterDatum
import Gln.Reciprocity.RegularWeight.Families.ChangeOfWeight.UltraproductPowers
section

open scoped Matrix Classical NumberField Pointwise
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open AutomorphyLiftingStatement hiding Pl
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (Cusp)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL IsLev)
open FramedDeformation (Trc HasRepresentativeNear TaylorWilesPrimes CyclotomicTowerGroup BlockMatrix₃ GlobalLiftingData BlockLocalCondition OPt)
open NormFunctor
set_option linter.unusedVariables false

noncomputable section
namespace ChangeOfWeight
namespace T

def WeightChangeEndpoint : Prop := NormFunctor.TorsionSystemsToEigenclasses → NormFunctor.C.IrreducibleEigenclassIsCuspidal → AutomorphicCohomology.A2o → NormFunctor.GalAe →
  ∀ {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m} {U : Ultrafilter ℕ} (Dn : ℕ → Set G)
  {A Δ Tp : Type} [CommRing A] [Algebra (OE E) A] [Monoid Δ] [One Tp]
  (F : FixedWeightSetting E m q k D U A Δ Tp) (V : ProfiniteCoefficientModule A Δ) (ge : F.𝒜.𝔇.Tr l) (P : Ideal (F.𝒜.𝔇.Tr l)) [P.IsPrime]
  (zR : F.𝒜.𝔇.Tr l →+* Ql l) (ξR : OPt F.Z.R) (L : Fld) [NumberField L] [IsCMField L] (ι : Ql l ≃+* ℂ)
  (R : Rep m (Ol l)) (ν : HodgeTateWeightFamily l) (J : LvJ L m) (S : Finset (Pl L)) (wt : (L →+* ℂ) → Fin m → ℤ) (E₀ L₁ : Fld)
  (c d : ℕ) (V' : Type) [AddCommGroup V'] [Module ℂ V'] (ρC : Representation ℂ (GLq L m) V')
  (W : levelArithmeticSubgroup l J →* Matrix (Fin d) (Fin d) (OE E)) (a₀ : (Level.triv (OE E) (levelAwayFromPrime l J)).Act (MvPolynomial (IxS m S) (OE E)))
  (aC : (Level.triv ℂ (prodGL J)).Act (MvPolynomial (IxS m S) ℂ)) (Hs : Set (F.𝒜.𝔇.Tr l)) (Tc : IxS m S → F.𝒜.𝔇.Tr l),
  0 < m → IsHyperspecialOutsideLevel l J S → FiniteDimensional ℚ_[l] E → LatOf ι ρC W → IsSys a₀ (sphericalHeckeMultiset m S) → IsSys aC (sphericalHeckeMultiset m S) →
  (∀ x : IxS m S, AutomorphicCohomology.ActsAsSphericalHeckeOperator aC x.1.1 (x.2.val + 1) (X x)) → AutomorphicCohomology.IsWt wt ρC → WeightMatchesHodgeTate ι L (hf m) ν wt →
  IsCyclotomicCongruenceField l m c L E₀ L₁ → IsRep (Gal L) R → Submodule.span (Ql l) ((fun g => (gen R g).val) '' CyclotomicTowerGroup l L) = ⊤ →
  F.𝒜.𝒦.Sup P V → ge ∉ P → P ≤ RingHom.ker zR → F.HeckeGaloisLinkedPlain Dn zR (OPt.pt ξR) →
  (∀ i b, F.sZ (F.ηS i b) = F.Z.η i b ∧ F.sA (F.ηS i b) = F.𝒜.η i b) → (∀ i b, ξR (F.Z.η i b) = 0) →
  (∀ f ∉ P, ∃ z : F.𝒜.𝔇.Tr l →+* Ql l, P ≤ RingHom.ker z ∧ z f ≠ 0) →
  (∀ z : F.𝒜.𝔇.Tr l →+* Ql l, F.𝒜.𝒦.Sup (RingHom.ker z) V → z ge ≠ 0 → ∀ f ∈ Hs, z f = 0) →
  (∀ z : F.𝒜.𝔇.Tr l →+* Ql l, (∀ f ∈ Hs, z f = 0) → (∀ i b, z (F.𝒜.𝔇.alg l (F.𝒜.η i b)) = 0) →
    (∀ o : OE E, z (F.𝒜.𝔇.alg l (algebraMap (OE E) A o)) = (o : Ql l)) →
    ∃ (j : ℕ) (θ : MvPolynomial (IxS m S) (OE E) →+* Ql l), (∀ o, θ (C o) = o) ∧
      (∀ f, (∀ r, AnnihilatesLatticeCohomology a₀ (arithmeticSubgroupEmbedding l J) W (IntegersModMaximalPow E r) j f) → θ f = 0) ∧
      ∀ i, i.1.1 ∈ heckeComparisonPlaces₂ l c E₀ L → θ (X i) = z (Tc i)) →
  (∀ z : F.𝒜.𝔇.Tr l →+* Ql l, F.HeckeGaloisLinkedPlain Dn z (OPt.pt ξR) → ∀ w ∈ heckeComparisonPlaces₂ l c E₀ L, w ∉ S → ∀ P₁ φ, TameTaylorWilesSystems.Ov w P₁ →
    IsFrob L P₁ φ → ∃ (i : IxS m S) (P₂ : Ideal Zb), i.2.val = 0 ∧ i.1.1 ∈ heckeComparisonPlaces₂ l c E₀ L ∧ TameTaylorWilesSystems.Ov i.1.1 P₂ ∧ IsFrob L P₂ φ ∧
      (gen R φ⁻¹).val.trace = z (Tc i)) →
  ∃ (π : Cusp L (Fin m)) (wt₁ : (L →+* ℂ) → Fin m → ℤ), π.Wt wt₁ ∧ WeightMatchesHodgeTate ι L (hf m) ν wt₁ ∧ HasLocalFixedVectors π J ∧
    IsAttachedHalfExponent π ι (hf m) R

end T
end ChangeOfWeight
end
end
section

open scoped Matrix Classical NumberField Pointwise
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open AutomorphyLiftingStatement hiding Pl
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (Cusp)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL IsLev)
open FramedDeformation (Trc HasRepresentativeNear TaylorWilesPrimes CyclotomicTowerGroup BlockMatrix₃ GlobalLiftingData BlockLocalCondition OPt)
open NormFunctor
set_option linter.unusedVariables false


attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
noncomputable section
namespace ChangeOfWeight
namespace WeightChangeData
section
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m} {U : Ultrafilter ℕ} {A' : CompleteNoetherianLocalAlgebra E} {Δ Tp : Type}
  [Monoid Δ] [One Tp] (F : FixedWeightSetting E m q k D U A'.R Δ Tp) (ex : Fin k → ℕ) (Q : ℕ → TaylorWilesPrimes q) (Dn : ℕ → Set G) (δ : ℕ)
  (c₀ : G) (hc : ∀ g ∈ Gal D.L, c₀ * g * c₀⁻¹ ∈ Gal D.L) (a : (ℕ → G) → OE E) (ε₀ : ℝ) {r Kn : ℕ}

def GalIn (Xs : Fin (Kn + 1) → WeightStepData F r) (p₀ p₁ : OPt F.A₀) (Js Je : Ideal D.R₀.R) (cs ce d : ℕ)
    (gs ge : F.𝒜.𝔇.Tr l) (ξs ξR : OPt F.Z.R) : Prop :=
  (F.upd ((Xs 0).Vp 0) Js cs d gs).Ok ex Q Dn δ c₀ a ε₀ ∧
  (F.upd ((Xs (Fin.last Kn)).Vp 1) Je ce d ge).Ok ex Q Dn δ c₀ a ε₀ ∧
  FramedDeformation.Chain F.ϖ cs F.N Js d (F.jΛ.comp (F.xΛ.comp F.Z.f)) (ξs.comp F.Z.f, p₀) (((Xs 0).dg 0).comp (Xs 0).ιR, p₀) ∧
  F.Near p₁ ce ξR ∧
  FramedDeformation.Chain F.ϖ ce F.N Je d (F.jΛ.comp (F.xΛ.comp F.Z.f))
    (((Xs (Fin.last Kn)).dg 1).comp (Xs (Fin.last Kn)).ιR, p₀) (ξR.comp F.Z.f, p₁) ∧
  (∀ i b, F.sZ (F.ηS i b) = F.Z.η i b ∧ F.sA (F.ηS i b) = F.𝒜.η i b) ∧ ∀ i b, ξR (F.Z.η i b) = 0

def StepIn (Xs : Fin (Kn + 1) → WeightStepData F r) (p₀ : OPt F.A₀) (Je : Ideal D.R₀.R) (cs ce d : ℕ)
    (ge : F.𝒜.𝔇.Tr l) : Prop :=
  (∀ s, ((Xs s).W ex Q Dn p₀).Hyp δ c₀ hc a ε₀ ∧ (Xs s).PlainStepCompatibility p₀ δ) ∧
  (∀ s : Fin Kn, ((Xs s.castSucc).dg 1).comp (Xs s.castSucc).ιR = ((Xs s.succ).dg 0).comp (Xs s.succ).ιR ∧
    (Xs s.castSucc).Vp 1 = (Xs s.succ).Vp 0 ∧ (Xs s.succ).c ≤ (Xs s.castSucc).c - F.b) ∧
  (Xs 0).c ≤ cs - F.b ∧ ce ≤ (Xs (Fin.last Kn)).c - F.b ∧
  ∀ (ξ : OPt F.Z.R) (z : F.𝒜.𝔇.Tr l →+* Ql l),
    ξ.comp F.Z.f = ((Xs (Fin.last Kn)).dg 1).comp (Xs (Fin.last Kn)).ιR → F.Near p₀ ce ξ → F.HeckeGaloisLinkedPlain Dn z (OPt.pt ξ) →
    (∀ t, z (F.𝒜.𝔇.utT l t) = (((Xs (Fin.last Kn)).dg 1 ((Xs (Fin.last Kn)).bR t) : OE E) : Ql l)) →
    F.𝒜.𝒦.Sup (RingHom.ker z) ((Xs (Fin.last Kn)).Vp 1) →
    (F.upd ((Xs (Fin.last Kn)).Vp 1) Je ce d ge).At ex Q Dn c₀ hc a ε₀ z ξ p₀

def LocIn (Xs : Fin (Kn + 1) → WeightStepData F r) (Sw : Fin (Kn + 1) → (Tp → Ql l) → (Tp → Ql l) → Prop)
    (p₀ : OPt F.A₀) : Prop :=
  (∀ s, F.MovesPreserveGood ((Xs s).Vp 0) (Sw s) δ) ∧
  (∀ (ξ : OPt F.Z.R) (z : F.𝒜.𝔇.Tr l →+* Ql l), ξ.comp F.Z.f = ((Xs 0).dg 0).comp (Xs 0).ιR →
    F.Near p₀ (Xs 0).c ξ → F.HeckeGaloisLinkedPlain Dn z (OPt.pt ξ) → Good F.𝒜.𝒦 ((Xs 0).Vp 0) (RingHom.ker z) δ →
    Relation.ReflTransGen (Sw 0) (fun t => z (F.𝒜.𝔇.utT l t)) fun t => (((Xs 0).dg 0 ((Xs 0).bR t) : OE E) : Ql l)) ∧
  ∀ s : Fin Kn, Relation.ReflTransGen (Sw s.succ)
    (fun t => (((Xs s.castSucc).dg 1 ((Xs s.castSucc).bR t) : OE E) : Ql l))
    fun t => (((Xs s.succ).dg 0 ((Xs s.succ).bR t) : OE E) : Ql l)

def SeedIn (ξs : OPt F.Z.R) (p₀ : OPt F.A₀) : Prop :=
  ∃ (Φ : ModuleCat.{0} F.S.R → ProfiniteCoefficientModule A'.R Δ) (𝔫 : Ideal F.S.R) (I : Ideal (F.𝒜.𝔇.Tr l)) (a' l₀ dS : ℕ),
  F.CoefficientFunctorLaws Φ I ∧
  (∀ 𝔭 : Ideal F.S.R, 𝔭.IsPrime → ∃ s : List F.S.R, (∀ x ∈ s, x ∈ 𝔭) ∧ (s.length : ℕ∞) = 𝔭.height ∧
    RingTheory.Sequence.IsWeaklyRegular F.S.R s) ∧
  (∃ s : List F.S.R, Ideal.ofList s = 𝔫 ∧ RingTheory.Sequence.IsWeaklyRegular F.S.R s) ∧
  (∀ (P : Ideal (F.𝒜.𝔇.Tr l)) (_ : P.IsPrime), I ≤ P →
    ringKrullDim (F.𝒜.𝔇.Tr l ⧸ P) + ((P.comap F.ιS).height : WithBot ℕ∞) = dS) ∧
  δ = dS - l₀ ∧ l₀ ≤ dS ∧ ∃ z, F.OccursInFibreSupport Φ 𝔫 a' l₀ z ∧ F.At ex Q Dn c₀ hc a ε₀ z ξs p₀

def EndIn (V : ProfiniteCoefficientModule A'.R Δ) (ge : F.𝒜.𝔇.Tr l) (ξR : OPt F.Z.R) (L : Fld) [NumberField L] [IsCMField L]
    (ι : Ql l ≃+* ℂ) (R : Rep m (Ol l)) (ν : HodgeTateWeightFamily l) (J : LvJ L m) (S : Finset (Pl L)) (E₀ : Fld) (c : ℕ) : Prop :=
  ∃ (wt : (L →+* ℂ) → Fin m → ℤ) (V' : Type) (_ : AddCommGroup V') (_ : Module ℂ V')
    (ρE : Representation ℂ (GLq L m) V') (dE : ℕ) (WE : levelArithmeticSubgroup l J →* Matrix (Fin dE) (Fin dE) (OE E))
    (aL : (Level.triv (OE E) (levelAwayFromPrime l J)).Act (MvPolynomial (IxS m S) (OE E)))
    (aC : (Level.triv ℂ (prodGL J)).Act (MvPolynomial (IxS m S) ℂ)) (Hs : Set (F.𝒜.𝔇.Tr l))
    (Tc : IxS m S → F.𝒜.𝔇.Tr l),
  IsHyperspecialOutsideLevel l J S ∧ FiniteDimensional ℚ_[l] E ∧ LatOf ι ρE WE ∧ IsSys aL (sphericalHeckeMultiset m S) ∧ IsSys aC (sphericalHeckeMultiset m S) ∧
  (∀ x : IxS m S, AutomorphicCohomology.ActsAsSphericalHeckeOperator aC x.1.1 (x.2.val + 1) (X x)) ∧ AutomorphicCohomology.IsWt wt ρE ∧ T.WeightMatchesHodgeTate ι L (hf m) ν wt ∧
  (∀ (P : Ideal (F.𝒜.𝔇.Tr l)) (_ : P.IsPrime), F.𝒜.𝒦.Sup P V → ge ∉ P →
    ∀ f ∉ P, ∃ z : F.𝒜.𝔇.Tr l →+* Ql l, P ≤ RingHom.ker z ∧ z f ≠ 0) ∧
  (∀ z : F.𝒜.𝔇.Tr l →+* Ql l, F.𝒜.𝒦.Sup (RingHom.ker z) V → z ge ≠ 0 → ∀ f ∈ Hs, z f = 0) ∧
  (∀ z : F.𝒜.𝔇.Tr l →+* Ql l, (∀ f ∈ Hs, z f = 0) → (∀ i b, z (F.𝒜.𝔇.alg l (F.𝒜.η i b)) = 0) →
    (∀ o : OE E, z (F.𝒜.𝔇.alg l (algebraMap (OE E) A'.R o)) = (o : Ql l)) →
    ∃ (j : ℕ) (θ : MvPolynomial (IxS m S) (OE E) →+* Ql l), (∀ o, θ (C o) = o) ∧
      (∀ f, (∀ r, AnnihilatesLatticeCohomology aL (arithmeticSubgroupEmbedding l J) WE (IntegersModMaximalPow E r) j f) → θ f = 0) ∧
      ∀ i, i.1.1 ∈ heckeComparisonPlaces₂ l c E₀ L → θ (X i) = z (Tc i)) ∧
  ∀ z : F.𝒜.𝔇.Tr l →+* Ql l, F.HeckeGaloisLinkedPlain Dn z (OPt.pt ξR) → ∀ w ∈ heckeComparisonPlaces₂ l c E₀ L, w ∉ S → ∀ P₁ φ, TameTaylorWilesSystems.Ov w P₁ →
    IsFrob L P₁ φ → ∃ (i : IxS m S) (P₂ : Ideal Zb), i.2.val = 0 ∧ i.1.1 ∈ heckeComparisonPlaces₂ l c E₀ L ∧ TameTaylorWilesSystems.Ov i.1.1 P₂ ∧
      IsFrob L P₂ φ ∧ (gen R φ⁻¹).val.trace = z (Tc i)
end

def WeightChangeSetupConclusion {l : ℕ} [Fact l.Prime] {E : Cf l} {m q : ℕ} (D : GlobalLiftingData l E m) (Q : ℕ → TaylorWilesPrimes q) (L : Fld) [NumberField L]
    [IsCMField L] (ι : Ql l ≃+* ℂ) (R : Rep m (Ol l)) (ν : HodgeTateWeightFamily l) (J : LvJ L m) (S : Finset (Pl L)) (E₀ : Fld) : Prop :=
  ∃ (c : ℕ) (L₁ : Fld) (k : ℕ) (U : Ultrafilter ℕ) (ex : Fin k → ℕ) (Dn : ℕ → Set G) (A' : CompleteNoetherianLocalAlgebra E) (Δ Tp : Type) (_ : Monoid Δ) (_ : One Tp)
    (F : FixedWeightSetting E m q k D U A'.R Δ Tp) (δ : ℕ) (c₀ : G) (hc : ∀ g ∈ Gal D.L, c₀ * g * c₀⁻¹ ∈ Gal D.L)
    (a : (ℕ → G) → OE E) (ε₀ : ℝ) (r Kn : ℕ) (Xs : Fin (Kn + 1) → WeightStepData F r)
    (Sw : Fin (Kn + 1) → (Tp → Ql l) → (Tp → Ql l) → Prop) (p₀ p₁ : OPt F.A₀) (Js Je : Ideal D.R₀.R) (cs ce d : ℕ)
    (gs ge : F.𝒜.𝔇.Tr l) (ξs ξR : OPt F.Z.R),
  IsCyclotomicCongruenceField l m c L E₀ L₁ ∧ GalIn F ex Q Dn δ c₀ a ε₀ Xs p₀ p₁ Js Je cs ce d gs ge ξs ξR ∧
  StepIn F ex Q Dn δ c₀ hc a ε₀ Xs p₀ Je cs ce d ge ∧ LocIn F Dn δ Xs Sw p₀ ∧
  SeedIn (F.upd ((Xs 0).Vp 0) Js cs d gs) ex Q Dn δ c₀ hc a ε₀ ξs p₀ ∧
  EndIn F Dn ((Xs (Fin.last Kn)).Vp 1) ge ξR L ι R ν J S E₀ c
end WeightChangeData

namespace T
def WeightChangeSetupExists : Prop := ∀ (n₀ mC l : ℕ) [Fact l.Prime] (δ₁ δ₀ : ℝ), 0 < δ₁ → 0 < δ₀ → ∃ ε₁ > (0 : ℝ),
  ∀ (L : Fld) [NumberField L] [IsCMField L] (ι : Ql l ≃+* ℂ) (E : Cf l) (I : PatchingInputRecord L n₀ mC l ι E),
  I.δ₁ = δ₁ → I.δ₀ = δ₀ → I.ε₀ ≤ ε₁ → WeightChangeData.WeightChangeSetupConclusion I.D I.Q L ι I.R I.ν I.J I.S I.E₀

def CoreYOf : Prop := WeightChangeSetupExists → SeedGood → P2C → WeightChangeEndpoint → OneDegF → OneGlue → OneGood → ClFib → NormFunctor.TorsionSystemsToEigenclasses → NormFunctor.C.IrreducibleEigenclassIsCuspidal →
  AutomorphicCohomology.A2o → NormFunctor.GalAe → WeightChangeOverFinalField
end T
end ChangeOfWeight
end
end
section

open scoped Matrix Classical NumberField Pointwise
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open AutomorphyLiftingStatement hiding Pl
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (Cusp)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL IsLev)
open FramedDeformation (Trc HasRepresentativeNear TaylorWilesPrimes CyclotomicTowerGroup BlockMatrix₃ GlobalLiftingData BlockLocalCondition OPt)
open NormFunctor
set_option linter.unusedVariables false


noncomputable section
namespace ChangeOfWeight
namespace WeightChangeData

theorem ofSetC (hSd : T.SeedGood) (hP : T.P2C) (hE : T.WeightChangeEndpoint) (h1 : T.OneDegF) (h2 : T.OneGlue) (h3 : T.OneGood)
    (h4 : T.ClFib) (t1 : NormFunctor.TorsionSystemsToEigenclasses) (t2 : NormFunctor.C.IrreducibleEigenclassIsCuspidal) (t3 : AutomorphicCohomology.A2o) (t4 : NormFunctor.GalAe)
    {l : ℕ} [Fact l.Prime] {E : Cf l} {m q : ℕ} (D : GlobalLiftingData l E m) (Q : ℕ → TaylorWilesPrimes q) (L : Fld) [NumberField L]
    [IsCMField L] (ι : Ql l ≃+* ℂ) (R : Rep m (Ol l)) (ν : HodgeTateWeightFamily l) (J : LvJ L m) (S : Finset (Pl L)) (E₀ : Fld)
    (hS : WeightChangeSetupConclusion D Q L ι R ν J S E₀) (hm : 0 < m) (hR : IsRep (Gal L) R)
    (hsp : Submodule.span (Ql l) ((fun g => (gen R g).val) '' CyclotomicTowerGroup l L) = ⊤) :
    ∃ (π : Cusp L (Fin m)) (wt : (L →+* ℂ) → Fin m → ℤ), π.Wt wt ∧ T.WeightMatchesHodgeTate ι L (hf m) ν wt ∧ HasLocalFixedVectors π J ∧
      IsAttachedHalfExponent π ι (hf m) R := by
  obtain ⟨c, L₁, k, U, ex, Dn, A', Δ, Tp, _, _, F, δ, c₀, hc, a, ε₀, r, Kn, Xs, Sw, p₀, p₁, Js, Je, cs, ce, d, gs, ge,
    ξs, ξR, hPsi, hG, hT, hL, hSe, hEn⟩ := hS
  obtain ⟨hvalidZero, hvalidOne, hCh0, hNr, hCh1, hη, hξR⟩ := hG
  obtain ⟨hStep, hJun, hc0, hce, hAtE⟩ := hT
  obtain ⟨hSw, hId0, hIdJ⟩ := hL
  obtain ⟨Φ, 𝔫, I, a', l₀, dS, hPhi, hCM, hn, hdim, hδ, hl₀, hOcc⟩ := hSe
  obtain ⟨wt, V', _, _, ρE, dE, WE, aL, aC, Hs, Tc, hGJ, hFD, hLat, hSysL, hSysC, hSph, hWt, hHT, hJac, hIw, hOcE,
    hFr⟩ := hEn
  obtain ⟨zs, hAts, hGood⟩ := hSd h1 h2 h3 h4 (F.upd ((Xs 0).Vp 0) Js cs d gs) δ c₀ hc a ε₀ ξs p₀ Φ 𝔫 I a' l₀ dS
    hvalidZero hPhi hCM hn hdim hδ hl₀ hOcc
  obtain ⟨P, hPp, zR, hSup, hge, hPz, hLk⟩ := hP ex Q Dn F r δ Kn Xs Sw c₀ hc a ε₀ p₀ p₁ Js Je cs ce d gs ge zs ξs ξR
    hvalidZero hAts hCh0 hGood hc0 hId0 (fun s => ⟨(hStep s).1, (hStep s).2, hSw s⟩)
    (fun s => ⟨(hJun s).1, (hJun s).2.1, (hJun s).2.2, hIdJ s⟩) hvalidOne hce hAtE hNr hCh1
  exact hE t1 t2 t3 t4 Dn F ((Xs (Fin.last Kn)).Vp 1) ge P zR ξR L ι R ν J S wt E₀ L₁ c dE V' ρE WE aL aC Hs Tc
    hm hGJ hFD hLat hSysL hSysC hSph hWt hHT hPsi hR hsp hSup hge hPz hLk hη hξR (hJac P hPp hSup hge) hIw hOcE hFr
end WeightChangeData

namespace T
theorem coreYOfHolds : CoreYOf := by
  intro hS hSd hP hE h1 h2 h3 h4 t1 t2 t3 t4 n₀ mC l _ δ₁ δ₀ p₁ p₀
  obtain ⟨ε₁, hε, H⟩ := hS n₀ mC l δ₁ δ₀ p₁ p₀
  refine ⟨ε₁, hε, fun L _ _ ι E I e₁ e₀ le => ?_⟩
  exact WeightChangeData.ofSetC hSd hP hE h1 h2 h3 h4 t1 t2 t3 t4 I.D I.Q L ι I.R I.ν I.J I.S I.E₀ (H L ι E I e₁ e₀ le)
    (Nat.zero_lt_of_lt I.one_lt) I.rep I.spanR
end T
end ChangeOfWeight
end
end
