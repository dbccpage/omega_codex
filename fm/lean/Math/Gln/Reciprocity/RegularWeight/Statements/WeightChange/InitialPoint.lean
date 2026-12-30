import Gln.Reciprocity.RegularWeight.Families.WeightChange.StepData
import Gln.Reciprocity.RegularWeight.Algebra.CompleteLocalRings.DepthAssociatedPrimes
import Gln.Reciprocity.RegularWeight.Families.Patching.AutomorphicDataStatements
import Gln.Reciprocity.RegularWeight.Families.Patching.OccurrenceComparison
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.AutomorphicDatumExistence
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.RefinedBlockLimits
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.LocalFamily

open scoped Classical Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter
open IwahoriModel (Rank)
open AutomorphicRepresentationsGL (Cusp)
open FramedDeformation (TaylorWilesPrimes GlobalLiftingData OPt BlockMatrix₃ spanAlgebraMapPow TanLe CyclotomicTowerGroup)
open FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements ChangeOfWeight.PatchingLocalRings ChangeOfWeight.WeightChangeSteps

set_option linter.unusedVariables false
noncomputable section
namespace ChangeOfWeight.InitialPointExistence
def IsSeedTestElement {l m : ℕ} [Fact l.Prime] (R' : Rep m (Ol l)) (c : ℕ) (g : G) : Prop := (∀ i : ℕ, 0 < i → AutomorphyLiftingStatement.eps l g ^ i ≠ 1) ∧
  (∀ (σ σ' : G) (x y : Ql l), (gen R' (σ * g * σ⁻¹)).val.charpoly.IsRoot x → (gen R' (σ' * g * σ'⁻¹)).val.charpoly.IsRoot y →
    x ≠ AutomorphyLiftingStatement.eps l g * y ∧ x * AutomorphyLiftingStatement.eps l g ≠ y ∧ ∀ e : ℤ, e ≠ (m : ℤ) - 1 → x * y * AutomorphyLiftingStatement.eps l g ^ e ≠ 1) ∧
  ∀ k, 0 < k → k ≤ (4 * m) ^ 2 + 2 → ‖(l : Ql l)‖ ^ (c + 1) < ‖AutomorphyLiftingStatement.eps l g ^ (2 * k) - 1‖

variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ}
  {D : GlobalLiftingData l E Rank.r} {Q : ℕ → TaylorWilesPrimes q} {J : LvJ L Rank.r} {S : Finset (AdelicSymplecticBasics.Pl L)} {r : ℕ} {Λp : CompleteNoetherianLocalAlgebra E}
section
variable (b : WeightChangeBaseData E L D Q J S r Λp) (x : Cx D Λp)
abbrev InitialSetting (lam : Dom b) (a : Fin r → ℕ) : FixedWeightSetting E Rank.r q 1 D b.U b.A.R b.LocalRingAtRank.IwahoriTorusMonoid b.LocalRingAtRank.IwahoriDoubleCoset₃ :=
  (PlainSetting b x).upd (b.Vμ (lam, a, true)) D.J x.c x.dF 1
def aug : b.kS.A.R →ₐ[OE E] OE E := b.ξs.comp b.sZ
def patchedFirstBlock (ψ : b.Z.R.R →+* Ql l) (g : G) : Matrix (Fin Rank.r) (Fin Rank.r) (Ql l) :=
  ((b.Z.r fun _ => g).toBlocks₁₁).map ψ
def GaloisInputAtGenericTestPoint : Prop := ∀ (ψ : Pt b.Z.R) (z : Tr b →+* Ql l) (i : b.𝒜.Ig), Lin b z →
  (∀ f : ∀ n, b.𝒜.𝔇.H n, (∀ᶠ n in (b.U : Filter ℕ), f n = 0) → z (algebraMap _ (Tr b) f) = 0) →
  (∀ k, 0 < k → k ≤ (4 * Rank.r) ^ 2 + 2 → ‖(l : Ql l)‖ ^ (b.cP + 1) < ‖AutomorphyLiftingStatement.eps l (b.g₀ i) ^ (2 * k) - 1‖) →
  (∀ (σ : G) (α β : Ql l), (patchedFirstBlock b (ψ : b.Z.R.R →+* Ql l) (σ * b.g₀ i * σ⁻¹)).charpoly.IsRoot α →
    (patchedFirstBlock b (ψ : b.Z.R.R →+* Ql l) (σ * b.g₀ i * σ⁻¹)).charpoly.IsRoot β → α * AutomorphyLiftingStatement.eps l (b.g₀ i) ≠ β) →
  (∀ γ, (∀ n, γ n ∈ b.GaloisSubsetSequence n) → ∀ e < Rank.r, z (b.𝒜.Th γ e) = ψ (cfZ b γ e)) →
  (∀ j a, z (b.𝒜.𝔇.alg l (b.𝒜.η j a)) = ψ (b.Z.η j a) ∧ ‖ψ (b.Z.η j a)‖ ≤ x.ε₀) →
  (∀ γ, IsSequenceInSubgroup (Gal D.F) γ → ∀ s t (s' : OE E), IsUltrafilterLimit b.U (fun n => D.R' (γ n) s t) s' → ‖ψ (b.Z.r γ s t) - s'‖ ≤ x.ε₀) →
  (∀ t, z (b.𝒜.𝔇.utT l t) ≠ 0) → BaseGaloisPointRelation b z (ψ.comp b.Z.f : D.R₀.R →+* Ql l)

structure InitialPointHypotheses (ι : Ql l ≃+* ℂ) (R' : Rep Rank.r (Ol l)) (π' : Cusp L (Fin Rank.r)) (wt' : (L →+* ℂ) → Fin Rank.r → ℤ)
    (E₀ K0 : Fld) (rad : ℝ → ℝ) (lam : Dom b) : Prop where
  need : Need b x
  okL : b.TaylorWilesLevelConditions E₀
  okA : b.OkA x.ϖ x.iw x.B₀
  okP : b.PatchedComplexLaws x.ϖ
  okH : b.HeckeIdealLaws x.iw R' rad K0
  two : 2 ≤ Rank.r
  hD : D.L = L ∧ D.F = kp L ∧ ¬ D.pol
  blk : ∀ g ∈ Gal L, (D.R' g).toBlocks₁₁.map ((↑) : OE E → Ql l) = (gen R' g).val
  span : Submodule.span (Ql l) ((fun g => (gen R' g).val) '' CyclotomicTowerGroup l L) = ⊤
  seed : SeedAt ι wt' π' J S R'
  lev : ∀ w ∈ UnitaryTraceFormula.ovP L l, AutomorphicRepresentationsGL.Iw w Rank.r ≤ J w
  seedP : IsSemistableInitialPoint L R' x.iw E
  wt : ∀ e i, wt' ((ι : Ql l →+* ℂ).comp (b.eb e)) i = lam.1 e i
  bd : ∀ e i, |lam.1 e i| ≤ x.B₀
  sZ : ∀ i, b.sZ (MvPowerSeries.X i) = b.Z.η i 0
  xs : (∀ γ, IsSequenceInSubgroup (Gal D.F) γ → ∀ i j, IsUltrafilterLimit b.U (fun n => D.R' (γ n) i j) (b.ξs (b.Z.r γ i j))) ∧
    ∀ i k, b.ξs (b.Z.η i k) = 0
  pts : ∀ v, ∀ g ∈ FramedDeformation.dgp D.F D.T D.c v, (D.ρ v g).map (b.ξs.comp b.Z.f) = D.R' g
  near : (PlainSetting b x).Near x.p₀ x.c b.ξs
  tan : TanLe D.J x.dF (b.ξs.comp b.Z.f)
  dl : x.δ = q - AutomorphicCohomology.lz L Rank.r ∧ AutomorphicCohomology.lz L Rank.r ≤ q
  el : ∃ i, IsSeedTestElement R' b.cP (b.g₀ i)
  galoisCondition : GaloisInputAtGenericTestPoint b x

structure InitialPointRings (a : Fin r → ℕ) : Prop where
  bij : Function.Bijective ((Ideal.Quotient.mk (Iμ b x a true)).comp (b.sA : b.kS.A.R →+* b.A.R))
  ker : RingHom.ker (aug b) = Ideal.span (Set.range fun i : Fin q => (MvPowerSeries.X i : PS E q))
  fin : Finite (b.A.R ⧸ maximalIdeal b.A.R)
  pt : ∃ f : b.A.R →ₐ[OE E] OE E, f.comp b.sA = aug b ∧
    RingHom.ker f = Iμ b x a true ⊔ (RingHom.ker (aug b)).map b.sA
def IsIwahoriLatticeFibre (ι : Ql l ≃+* ℂ) (wt : (L →+* ℂ) → Fin Rank.r → ℤ) (lam : Dom b) (a : Fin r → ℕ) : Prop :=
  ∃ (d : ℕ) (Wm : levelArithmeticSubgroup l (PatchingLocalRings.iwahoriLevelAbove l J) →* Matrix (Fin d) (Fin d) (OE E))
    (ρC : Representation ℂ (ArithmeticGroupCohomology.GLq L Rank.r) (Fin d → ℂ)) (M₀ : ProfiniteCoefficientModule b.A.R b.LocalRingAtRank.IwahoriTorusMonoid) (eV : M₀.X ≃+ (Fin d → OE E))
    (f : b.A.R →ₐ[OE E] OE E), AutomorphicCohomology.IsWt wt ρC ∧ LatOf ι ρC Wm ∧
    RedBy ((RingHom.ker (aug b)).map b.sA) (b.Vμ (lam, a, true)) M₀ ∧ (∀ i, M₀.F i = maximalIdeal b.A.R ^ i • ⊤) ∧
    f.comp b.sA = aug b ∧ (∀ y v, eV (y • v) = f y • eV v) ∧
    letI := b.kA.lr
    ∀ (γ : levelArithmeticSubgroup l (PatchingLocalRings.iwahoriLevelAbove l J)) (h : b.W.j (ArithmeticGroupCohomology.rationalToAdelicGL₅ L Rank.r γ) ∈ b.W.P.Δ) v,
      eV (M₀.act (b.W.e ⟨_, h⟩) v) = (Wm γ).mulVec (eV v)
structure SdPt (lam : Dom b) (a : Fin r → ℕ) (z : Tr b →+* Ql l) : Prop where
  lk : (PlainSetting b x).HeckeGaloisLinkedPlain b.GaloisSubsetSequence z (OPt.pt b.ξs)
  sup : b.𝒜.𝒦₀.Sup (RingHom.ker z) (b.Vμ (lam, a, true))
def SdOrd (lam : Dom b) (z : Tr b →+* Ql l) : Prop := ∃ α : b.Pd.V → Fin Rank.r → Ql l,
  b.Pd.Ord lam.1 α (fun _ => 1) (fun t => z (b.𝒜.𝔇.utT l t)) ∧ (∀ v i, α v i ∈ E ∧ α v i ≠ 0) ∧
    (¬ x.iw → ∀ v i i', α v i ≠ (l : Ql l) ^ b.Pd.f v * α v i')
end

namespace T
def ForAllInitialData (Φ : ∀ [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ}
    {D : GlobalLiftingData l E Rank.r} {Q : ℕ → TaylorWilesPrimes q} {J : LvJ L Rank.r} {S : Finset (AdelicSymplecticBasics.Pl L)} {r : ℕ} {Λp : CompleteNoetherianLocalAlgebra E}
    (b : WeightChangeBaseData E L D Q J S r Λp), Cx D Λp → Dom b → (Fin r → ℕ) → Prop) : Prop :=
  ∀ [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ}
    {D : GlobalLiftingData l E Rank.r} {Q : ℕ → TaylorWilesPrimes q} {J : LvJ L Rank.r} {S : Finset (AdelicSymplecticBasics.Pl L)} {r : ℕ} {Λp : CompleteNoetherianLocalAlgebra E}
    (b : WeightChangeBaseData E L D Q J S r Λp) (x : Cx D Λp) (ι : Ql l ≃+* ℂ) (R' : Rep Rank.r (Ol l)) (π' : Cusp L (Fin Rank.r))
    (wt' : (L →+* ℂ) → Fin Rank.r → ℤ) (E₀ K0 : Fld) (rad : ℝ → ℝ) (lam : Dom b) (a : Fin r → ℕ),
    InitialPointHypotheses b x ι R' π' wt' E₀ K0 rad lam → Φ b x lam a

def SdRing : Prop := ForAllInitialData fun {_} {l} _ {E} {L} _ _ {q} _ _ _ _ _ _ b x lam a => InitialPointRings b x a
def SdLat : Prop := ∀ [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ}
    {D : GlobalLiftingData l E Rank.r} {Q : ℕ → TaylorWilesPrimes q} {J : LvJ L Rank.r} {S : Finset (AdelicSymplecticBasics.Pl L)} {r : ℕ} {Λp : CompleteNoetherianLocalAlgebra E}
    (b : WeightChangeBaseData E L D Q J S r Λp) (x : Cx D Λp) (ι : Ql l ≃+* ℂ) (R' : Rep Rank.r (Ol l)) (π' : Cusp L (Fin Rank.r))
    (wt' : (L →+* ℂ) → Fin Rank.r → ℤ) (E₀ K0 : Fld) (rad : ℝ → ℝ) (lam : Dom b) (a : Fin r → ℕ),
    InitialPointHypotheses b x ι R' π' wt' E₀ K0 rad lam → InitialPointRings b x a → IsIwahoriLatticeFibre b ι wt' lam a
def SdPhi : Prop := SdRing → ForAllInitialData fun {_} {l} _ {E} {L} _ _ {q} _ _ _ _ _ _ b x lam a =>
  ∃ I : Ideal (Tr b), (InitialSetting b x lam a).CoefficientFunctorLaws ((InitialSetting b x lam a).Phi (maximalIdeal b.A.R)) I ∧
  (∀ 𝔭 : Ideal b.kS.A.R, 𝔭.IsPrime → ∃ s : List b.kS.A.R, (∀ y ∈ s, y ∈ 𝔭) ∧ (s.length : ℕ∞) = 𝔭.height ∧
    RingTheory.Sequence.IsWeaklyRegular b.kS.A.R s) ∧
  (∃ s : List b.kS.A.R, Ideal.ofList s = RingHom.ker (aug b) ∧ RingTheory.Sequence.IsWeaklyRegular b.kS.A.R s) ∧
  ∀ (P : Ideal (Tr b)) (_ : P.IsPrime), I ≤ P →
    ringKrullDim (Tr b ⧸ P) + ((P.comap (InitialSetting b x lam a).ιS).height : WithBot ℕ∞) = q
def SeedOccurrence : Prop := SdRing → SdLat → ForAllInitialData fun {_} {l} _ {E} {L} _ _ {q} _ _ _ _ _ _ b x lam a =>
  ∃ z, (InitialSetting b x lam a).OccursInFibreSupport ((InitialSetting b x lam a).Phi (maximalIdeal b.A.R)) (RingHom.ker (aug b)) (AutomorphicCohomology.cohomologyBottomDegree L Rank.r)
    (AutomorphicCohomology.lz L Rank.r) z ∧ (PlainSetting b x).HeckeGaloisLinkedPlain b.GaloisSubsetSequence z (OPt.pt b.ξs)
def SdSup : Prop := ForAllInitialData fun {_} {l} _ {E} {L} _ _ {q} _ _ _ _ _ _ b x lam a => ∀ (I : Ideal (Tr b)) (a' l₀ : ℕ)
  (z : Tr b →+* Ql l),
  (InitialSetting b x lam a).CoefficientFunctorLaws ((InitialSetting b x lam a).Phi (maximalIdeal b.A.R)) I →
  (∃ s : List b.kS.A.R, Ideal.ofList s = RingHom.ker (aug b) ∧ RingTheory.Sequence.IsWeaklyRegular b.kS.A.R s) →
  (InitialSetting b x lam a).OccursInFibreSupport ((InitialSetting b x lam a).Phi (maximalIdeal b.A.R)) (RingHom.ker (aug b)) a' l₀ z →
  b.𝒜.𝒦₀.Sup (RingHom.ker z) (b.Vμ (lam, a, true))
def SdU : Prop := ForAllInitialData fun {_} {l} _ {E} {L} _ _ {q} _ _ _ _ _ _ b x lam a => ∀ z, SdPt b x lam a z →
  b.Pd.IsMultiplicativelyDetermined (fun t => z (b.𝒜.𝔇.utT l t)) ∧ ∀ t, z (b.𝒜.𝔇.utT l t) ≠ 0 ∧ ‖z (b.𝒜.𝔇.utT l t)‖ ≤ 1
def SdRoot : Prop := ForAllInitialData fun {_} {l} _ {E} {L} _ _ {q} _ _ _ _ _ _ b x lam a =>
  ∃ (i : b.𝒜.Ig) (α : Fin b.𝒜.dL → Fin Rank.r → Ql l),
    (∀ c (e : Fin Rank.r), ((b.ξs (cfZ b (b.𝒜.γg i c) e) : OE E) : Ql l) =
      (∏ s, (Polynomial.X - Polynomial.C (α c s))).coeff e) ∧
    (∀ k, 0 < k → k ≤ (4 * Rank.r) ^ 2 + 2 → ‖(l : Ql l)‖ ^ (b.cP + 1) < ‖AutomorphyLiftingStatement.eps l (b.g₀ i) ^ (2 * k) - 1‖) ∧
    b.𝒜.qL i ≠ 0 ∧ (∀ e, 1 ≤ e → e ≤ 2 * Rank.r → b.𝒜.qL i ^ e ≠ 1) ∧ (∀ c s, α c s ≠ 0) ∧
    (∀ c s s', α c s ≠ b.𝒜.qL i * α c s') ∧
    (∀ c s s', ∀ e ∈ b.𝒜.𝓔 (lam, a, true), α c s * α (b.𝒜.cc c) s' ≠ b.𝒜.qL i ^ e) ∧
    ∀ (σ : G) (u v : Ql l), (patchedFirstBlock b (OPt.pt b.ξs : b.Z.R.R →+* Ql l) (σ * b.g₀ i * σ⁻¹)).charpoly.IsRoot u →
      (patchedFirstBlock b (OPt.pt b.ξs : b.Z.R.R →+* Ql l) (σ * b.g₀ i * σ⁻¹)).charpoly.IsRoot v → u * AutomorphyLiftingStatement.eps l (b.g₀ i) ≠ v
def IdentS (p : ℕ) [Fact p.Prime] : Prop := ∀ (m : ℕ) (H : Subgroup (PadicHodge.Γ p)) (f : ℕ) (T : Finset (PadicHodge.Γ p))
  (π : PadicHodge.Γ p → PadicHodge.Qp p) (ρ ρ₂ : PadicHodge.Γ p → Matrix (Fin m) (Fin m) (PadicHodge.Qp p)) (x₁ x₂ : PadicHodge.LRep p m)
  (w₁ : PadicHodge.Γ p → Fin m → ℤ) (a : ℕ → PadicHodge.Qp p), IsOpen (H : Set (PadicHodge.Γ p)) → Classicality.EmbeddingRepresentatives H f T π →
  (∃ β : GL (Fin m) (PadicHodge.Qp p), ∀ h ∈ H, ρ h * β.val = β.val * (x₁ h).val) → PadicHodge.SSt H x₁ →
  (∃ β : GL (Fin m) (PadicHodge.Qp p), ∀ h ∈ H, ρ₂ h * β.val = β.val * ((x₂ h)⁻¹).valᵀ) → PadicHodge.SSt H x₂ →
  (∀ i ≤ m, a i ≠ 0) → a 0 = 1 → LimAt2 H f T π ρ ρ₂ w₁ a →
  ∃ α : Fin m → PadicHodge.Qp p, SemistableCompatibility.IsStableFlagFrobeniusEigenvalues H f x₁ α ∧ (∀ i, α i ≠ 0) ∧ ∀ i ≤ m, a i = ∏ k : Fin m, if k.val < i then α k else 1
def SdIdent : Prop := SdU → SdRoot → (∀ (p : ℕ) [Fact p.Prime], IdentS p) →
  ForAllInitialData fun {_} {l} _ {E} {L} _ _ {q} _ _ _ _ _ _ b x lam a => ∀ z, SdPt b x lam a z → SdOrd b x lam z
def SdGen : Prop := ForAllInitialData fun {_} {l} _ {E} {L} _ _ {q} _ _ _ _ _ _ b x lam a => ∀ z : Tr b →+* Ql l, SdOrd b x lam z →
  (∀ t, ‖z (b.𝒜.𝔇.utT l t)‖ ≤ 1) →
  (∀ t, ∃ o : OE E, z (b.𝒜.𝔇.utT l t) = (o : Ql l)) ∧ (x.iw ∨ BaseGenericCharacter b lam.1 fun t => z (b.𝒜.𝔇.utT l t))
def SdAt : Prop := SdRoot → ForAllInitialData fun {_} {l} _ {E} {L} _ _ {q} _ Q _ _ _ _ b x lam a => ∀ z, SdPt b x lam a z →
  (∀ t, ∃ o : OE E, z (b.𝒜.𝔇.utT l t) = (o : Ql l)) → (x.iw ∨ BaseGenericCharacter b lam.1 fun t => z (b.𝒜.𝔇.utT l t)) →
  (InitialSetting b x lam a).At (fun _ => 1) Q b.GaloisSubsetSequence x.c₀ x.hc b.aG x.ε₀ z b.ξs x.p₀
def SeedCore : Prop := ForAllInitialData fun {_} {l} _ {E} {L} _ _ {q} _ Q _ _ _ _ b x lam a =>
  WeightChangeData.SeedIn (InitialSetting b x lam a) (fun _ => 1) Q b.GaloisSubsetSequence x.δ x.c₀ x.hc b.aG x.ε₀ b.ξs x.p₀
omit [Rank] in
theorem seedCore_of (h0 : SdRing) (h0' : SdLat) (h1 : SdPhi) (h2 : SeedOccurrence) (h3 : SdSup) (h4 : SdU) (h5 : SdRoot) (h6a : ∀ (p : ℕ) [Fact p.Prime], IdentS p)
    (h6 : SdIdent) (h7 : SdGen) (h8 : SdAt) : SeedCore := by
  intro _ l _ E L _ _ q D Q J S r Λp b x ι R' π' wt' E₀ K0 rad lam a hB
  obtain ⟨I, p1, p2, p3, p4⟩ := h1 h0 b x ι R' π' wt' E₀ K0 rad lam a hB
  obtain ⟨z, o1, o2⟩ := h2 h0 h0' b x ι R' π' wt' E₀ K0 rad lam a hB
  have pt : SdPt b x lam a z := ⟨o2, h3 b x ι R' π' wt' E₀ K0 rad lam a hB I _ _ z p1 p3 o1⟩
  have u := h4 b x ι R' π' wt' E₀ K0 rad lam a hB z pt
  have g := h7 b x ι R' π' wt' E₀ K0 rad lam a hB z (h6 h4 h5 h6a b x ι R' π' wt' E₀ K0 rad lam a hB z pt)
    fun t => (u.2 t).2
  exact ⟨_, _, I, _, _, q, p1, p2, p3, p4, hB.dl.1, hB.dl.2, z, o1,
    h8 h5 b x ι R' π' wt' E₀ K0 rad lam a hB z pt g.1 g.2⟩
end T
end ChangeOfWeight.InitialPointExistence
