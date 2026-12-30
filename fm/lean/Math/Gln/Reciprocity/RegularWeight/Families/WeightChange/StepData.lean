import Gln.Reciprocity.RegularWeight.Algebra.CompleteLocalRings.DepthAssociatedPrimes
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.GaloisPointData
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.OneParameterDatum
import Gln.Reciprocity.RegularWeight.Families.Patching.FiniteSlopeFunctor
import Gln.Reciprocity.RegularWeight.Families.ChangeOfWeight.EndpointStatements
import Gln.Reciprocity.RegularWeight.Analysis.BinomialWeights.BinomialSeries
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.GaloisDatum
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.AutomorphicDatumExistence
import Gln.Reciprocity.RegularWeight.Families.WeightChange.WeightCombinatorics
import Gln.Reciprocity.RegularWeight.Families.Patching.HeckeActionTransfer
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.WeightChangeAtP.NormalisedFrobeniusValue
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter
open IwahoriModel (Rank)
open FramedDeformation (TaylorWilesPrimes GlobalLiftingData OPt BlockMatrix₃ spanAlgebraMapPow TanLe)
open FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements ChangeOfWeight.PatchingLocalRings

set_option linter.unusedVariables false
noncomputable section
namespace ChangeOfWeight.WeightChangeSteps

structure Cx {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ} (D : GlobalLiftingData l E m) (Λp : CompleteNoetherianLocalAlgebra E) : Type 1 where
  ϖ : OE E
  bb : ℕ
  c : ℕ
  N : ℕ
  A₀ : CompleteNoetherianLocalAlgebra E
  t : A₀.R
  j : Λp.R →ₐ[OE E] A₀.R ⧸ spanAlgebraMapPow ϖ N A₀.R
  p₀ : OPt A₀
  Kn : ℕ
  yk : ℕ → OPt D.R₀
  c₁ : ℕ
  dk : ℕ
  B₀ : ℕ
  dF : ℕ
  δ : ℕ
  iw : Prop
  c₀ : G
  hc : ∀ g ∈ Gal D.L, c₀ * g * c₀⁻¹ ∈ Gal D.L
  ε₀ : ℝ
  ν : HodgeTateWeightFamily l
  ν' : HodgeTateWeightFamily l
def Cx.cs {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ} {D : GlobalLiftingData l E m} {Λp : CompleteNoetherianLocalAlgebra E} (x : Cx D Λp) (k : ℕ) : ℕ :=
  x.c - (k + 1) * x.bb
def Cx.cm {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ} {D : GlobalLiftingData l E m} {Λp : CompleteNoetherianLocalAlgebra E} (x : Cx D Λp) : ℕ :=
  x.c - (x.Kn + 2) * x.bb

variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ}
  {D : GlobalLiftingData l E Rank.r} {Q : ℕ → TaylorWilesPrimes q} {J : LvJ L Rank.r} {S : Finset (AdelicSymplecticBasics.Pl L)} {r : ℕ} {Λp : CompleteNoetherianLocalAlgebra E}

instance instIsLocalRingBase (b : WeightChangeBaseData E L D Q J S r Λp) : IsLocalRing b.O' := b.lO
instance instCommRingBaseLocal (b : WeightChangeBaseData E L D Q J S r Λp) : CommRing b.LM.Op := b.LM.cr
instance instAlgebraBaseCoefficients (b : WeightChangeBaseData E L D Q J S r Λp) : Algebra b.O' b.A.R := b.aO

section
variable (b : WeightChangeBaseData E L D Q J S r Λp) (x : Cx D Λp)
abbrev PlainSetting : FixedWeightSetting E Rank.r q 1 D b.U b.A.R b.LocalRingAtRank.IwahoriTorusMonoid b.LocalRingAtRank.IwahoriDoubleCoset₃ := b.F x.ϖ x.bb x.N x.A₀ x.t x.j
abbrev Tr : Type := b.𝒜.𝔇.Tr l
abbrev Dom : Type := {lam : b.LM.Emb → Fin Rank.r → ℤ // ∀ e, Antitone (lam e)}
def Lin (z : Tr b →+* Ql l) : Prop := ∀ o : OE E, z (b.𝒜.𝔇.alg l (algebraMap (OE E) b.A.R o)) = (o : Ql l)
def cfZ (γ : ℕ → G) (i : ℕ) : b.Z.R.R := (b.Z.r γ).toBlocks₁₁.charpoly.coeff i
def σs (a : Fin r → ℕ) (i : Fin r) : b.A.R := b.σ i - algebraMap (OE E) b.A.R (x.ϖ ^ x.c₁ * (a i : OE E))
def Iμ (a : Fin r → ℕ) (y0 : Bool) : Ideal b.A.R := patchingVariableIdeal q r (x.ϖ ^ x.c₁) a y0
def StepRefinementRelation (μ : ClassicalWeightIndex b.LM.Emb Rank.r r) (y : Pt D.R₀) (u : b.LocalRingAtRank.IwahoriDoubleCoset₃ → Ql l) : Prop :=
  b.Pd.IsLimitOfRefinedPoints (IsDominatedWeight μ.1.1) μ.1.1 (y : D.R₀.R →+* Ql l) u
def slopeElement (uc : OE E) : b.A.R := algebraMap (OE E) b.A.R uc * (1 + b.y)
end

structure WeightChangeLocalGaloisData (b : WeightChangeBaseData E L D Q J S r Λp) : Type 1 where
  Sv : Finset b.LM.Emb
  ν₀ : Dom b
  dir : Fin r → b.LM.Emb → Fin Rank.r → ℤ
  n₁ : Fin r → ℕ
  hν₁ : ∀ e, Antitone (wtN ν₀.1 dir n₁ e)
  a : Fin r → ℕ
  Rt : CompleteNoetherianLocalAlgebra E
  ιR : D.R₀.R →ₐ[OE E] Rt.R
  σR : Fin r → Rt.R
  bR : b.LocalRingAtRank.IwahoriDoubleCoset₃ → Rt.R
  J₁ : Ideal Rt.R
  dg : Fin 2 → OPt Rt
  d₀ : OPt Rt
  XP : Pt Rt → Prop
  nY : ℕ
  tY : Fin nY → b.LocalRingAtRank.IwahoriDoubleCoset₃
  cY : ℕ
  yR : Rt.R
  vΛ : Rt.R →ₐ[OE E] Λp.R

section
variable {b : WeightChangeBaseData E L D Q J S r Λp} (R : WeightChangeLocalGaloisData b) (x : Cx D Λp)
def WeightChangeLocalGaloisData.nE (e : Fin 2) : Fin r → ℕ := if e = 0 then 0 else R.n₁
def WeightChangeLocalGaloisData.lam (e : Fin 2) : Dom b := if e = 0 then R.ν₀ else ⟨_, R.hν₁⟩
def WeightChangeLocalGaloisData.av (e : Fin 2) : Fin r → ℕ := R.a + R.nE e
def WeightChangeLocalGaloisData.uE (e : Fin 2) (t : b.LocalRingAtRank.IwahoriDoubleCoset₃) : Ql l := ((R.dg e (R.bR t) : OE E) : Ql l)
def WeightChangeLocalGaloisData.uc : OE E := R.dg 0 (R.bR b.LocalRingAtRank.t0c)
def WeightChangeLocalGaloisData.EndCoefficientModule (e : Fin 2) : ProfiniteCoefficientModule b.A.R b.LocalRingAtRank.IwahoriTorusMonoid := b.Vμ (R.lam e, R.av e, false)
def WeightChangeLocalGaloisData.EndCoefficientVariant (e : Fin 2) : ProfiniteCoefficientModule b.A.R b.LocalRingAtRank.IwahoriTorusMonoid := b.Vμ (R.lam e, R.av e, true)
def WeightChangeLocalGaloisData.μc (e : Fin r → b.A.R) : ClassicalWeightIndex b.LM.Emb Rank.r r :=
  if h : ∃ n : Fin r → ℕ, (∀ ε, Antitone (wtN R.ν₀.1 R.dir n ε)) ∧ e = parameterValues b.A.R b.ϖ' x.c₁ n then
    (⟨_, h.choose_spec.1⟩, R.a + h.choose, false) else (R.ν₀, R.a, false)

structure WeightChangeLocalGaloisData.Ok (k : ℕ) : Prop where
  pt : ∀ e : Fin 2, (R.dg e).comp R.ιR = x.yk (k + e)
  off : ∀ i, ∀ e ∉ R.Sv, R.dir i e = 0
  str : ∀ i : Fin r, (i : ℕ) + 1 = r → ∀ e ∈ R.Sv, StrictAnti (R.dir i e)
  kap : ∀ (i : Fin r) (β : Fin b.LocalRingAtRank.m → b.LM.Op), (∀ j, ∃ k : ℕ, β j ∣ b.LM.ϖp ^ k) → b.ϖ' ^ (x.c₁ + 1 + x.dk) ∣
    ((∏ z : R.Sv × Fin b.LocalRingAtRank.m, LoFn.upart (b.LocalRingAtRank.τ z.1 b.LocalRingAtRank.ϖp) ((b.LocalRingAtRank.τ z.1 (β z.2) : b.O') : E) ^
      R.dir i z.1.1 z.2.rev : b.O'ˣ) : b.O') - 1
  bd : ∀ e ε i, |(R.lam e).1 ε i| ≤ x.B₀
  σm : ∀ i, R.σR i ∈ maximalIdeal R.Rt.R
  σv : ∀ e i, R.dg e (R.σR i) = x.ϖ ^ x.c₁ * (R.nE e i : OE E)
  tY : ∃ eY : Fin R.nY ≃ b.Pd.V × Fin Rank.r, ∀ j, R.tY j = b.Pd.tU (eY j).1 (eY j).2.succ
  mon : ∀ t, R.bR t = ∏ v, ∏ i : Fin (Rank.r + 1), R.bR (b.Pd.tU v i) ^ b.Pd.ex t v i
  one : ∀ v, R.bR (b.Pd.tU v 0) = 1
  ym : R.yR ∈ maximalIdeal R.Rt.R
  uy : R.bR b.LocalRingAtRank.t0c = algebraMap (OE E) R.Rt.R R.uc * (1 + R.yR)
  ne : ∀ e t, R.uE e t ≠ 0
  tanK : ∀ (s : Fin 2) (k : ℕ), k ≤ r → TanLe (R.J₁ ⊔ Ideal.span {z | ∃ i : Fin r, (i : ℕ) < k ∧
    z = R.σR i - algebraMap (OE E) R.Rt.R (R.dg s (R.σR i))}) (x.dF + (r - k)) (R.dg s)
  k1 : ∀ (B : CompleteNoetherianLocalAlgebra E) (f : R.Rt.R →ₐ[OE E] B.R), IsDomain B.R →
    (∀ z : B.R, z ≠ 0 → ∃ y : Pt B, y z ≠ 0 ∧ R.XP (y.comp f)) → R.J₁ ≤ RingHom.ker f
  rtU : ∀ (s : Fin 2) (B : CompleteNoetherianLocalAlgebra E) (φ : D.R₀.R →ₐ[OE E] B.R) (σv : Fin r → B.R) (uv : Fin R.nY → B.R),
    (∀ z : B.R, (l : B.R) * z = 0 → z = 0) →
    (∀ a, φ a - algebraMap (OE E) B.R (R.dg s (R.ιR a)) ∈ spanAlgebraMapPow x.ϖ R.cY B.R) →
    (∀ i, σv i - algebraMap (OE E) B.R (R.dg s (R.σR i)) ∈ spanAlgebraMapPow x.ϖ R.cY B.R) →
    (∀ j, uv j - algebraMap (OE E) B.R (R.dg s (R.bR (R.tY j))) ∈ spanAlgebraMapPow x.ϖ R.cY B.R) →
    ∃ v : R.Rt.R →ₐ[OE E] B.R, v.comp R.ιR = φ ∧ (∀ i, v (R.σR i) = σv i) ∧ ∀ j, v (R.bR (R.tY j)) = uv j
  rtExt : ∀ (B : CompleteNoetherianLocalAlgebra E) (v v' : R.Rt.R →ₐ[OE E] B.R), (∀ z : B.R, (l : B.R) * z = 0 → z = 0) →
    v.comp R.ιR = v'.comp R.ιR → (∀ i, v (R.σR i) = v' (R.σR i)) →
    (∀ j, v (R.bR (R.tY j)) = v' (R.bR (R.tY j))) → v = v'
  refX : ∀ (n : Fin r → ℕ) (y : Pt D.R₀) (p : Pt R.Rt) (β : FramedDeformation.FramedPlace D.F D.T → BlockMatrix₃ Rank.r (Ql l)),
    (∀ ε, Antitone (wtN R.ν₀.1 R.dir n ε)) →
    b.Pd.IsLimitOfRefinedPoints (IsDominatedWeight (wtN R.ν₀.1 R.dir n)) (wtN R.ν₀.1 R.dir n) (y : D.R₀.R →+* Ql l) (fun t => p (R.bR t)) →
    (∀ w, FramedDeformation.IsIdentityComponentMultiplierOne D.pol (β w) ∧ IsUnit (β w)) →
    (∀ w, ∀ h ∈ FramedDeformation.dgp D.F D.T D.c w, (D.ρ w h).map (p.comp R.ιR) * β w = β w * (D.ρ w h).map y) →
    (∀ i, p (R.σR i) = ((x.ϖ ^ x.c₁ * (n i : OE E) : OE E) : Ql l)) → R.XP p
  curve : ∃ (B : CompleteNoetherianLocalAlgebra E) (φ : R.Rt.R →ₐ[OE E] B.R) (p p' : OPt B), IsDomain B.R ∧ (l : B.R) ≠ 0 ∧
    R.J₁ ≤ RingHom.ker φ ∧ (∀ z, φ z - algebraMap (OE E) B.R (R.d₀ z) ∈ spanAlgebraMapPow x.ϖ (x.cs k) B.R) ∧
    p.comp φ = R.dg 0 ∧ p'.comp φ = R.dg 1
  vι : R.vΛ.comp R.ιR = b.xΛ.comp b.Z.f
  vd : ∀ z a', Ideal.Quotient.mk _ a' = x.j (R.vΛ z) → R.d₀ z - x.p₀ a' ∈ spanAlgebraMapPow x.ϖ (x.cs k) (OE E)
  base : ∀ e : Fin 2, b.Pd.BaseAt (p := l) (OPt.pt (x.yk (k + e)) : D.R₀.R →+* Ql l) R.Sv (R.lam e).1 (R.uE e)
  gen : ∀ e, x.iw ∨ @IsGenericOperatorValues _ l _ E L _ _ q b.U b.Λ b.𝒬 _ _ b.kA.lr b.O' b.LocalRingAtRank b.𝒜.𝔇 b.W (R.lam e).1 (R.uE e)
end

structure Rings {b : WeightChangeBaseData E L D Q J S r Λp} (x : Cx D Λp) (R : Fin (x.Kn + 1) → WeightChangeLocalGaloisData b) : Prop where
  ok : ∀ k, (R k).Ok x k
  jw : ∀ k : Fin x.Kn, (R k.castSucc).lam 1 = (R k.succ).lam 0 ∧ (R k.castSucc).av 1 = (R k.succ).av 0
  w₀ : ∀ v δ, Finset.univ.val.map (b.Pd.hw ((R 0).lam 0).1 v δ) = x.ν' ((δ : Ql l →+* Ql l).comp (b.Gl.jj v))
  w₁ : ∀ v δ, Finset.univ.val.map (b.Pd.hw ((R (Fin.last _)).lam 1).1 v δ) = x.ν ((δ : Ql l →+* Ql l).comp (b.Gl.jj v))
  saturated_chain_join : ∀ k : Fin x.Kn, Relation.ReflTransGen (b.Pd.IsAdjacentSwap ((R k.succ).lam 0).1) ((R k.castSucc).uE 1) ((R k.succ).uE 0)
  idt : ∀ (cj : b.Pd.V → b.Pd.V) (w : b.LM.Emb → Fin Rank.r → ℤ) (u : b.LocalRingAtRank.IwahoriDoubleCoset₃ → Ql l),
    (∀ v, b.Gl.PT (cj v) = b.Gl.PT v ∧ b.Gl.b (cj v) = !b.Gl.b v) →
    b.Pd.IsMultiplicativelyDetermined u → (∀ t, u t ≠ 0) → b.Pd.RefinedLimitTwoBlocks cj ((R 0).lam 0).1 w (OPt.pt (x.yk 0) : D.R₀.R →+* Ql l) u →
    Relation.ReflTransGen (b.Pd.IsAdjacentSwap ((R 0).lam 0).1) u ((R 0).uE 0)

structure WeightChangeGaloisRing {b : WeightChangeBaseData E L D Q J S r Λp} (R : WeightChangeLocalGaloisData b) : Type 1 where
  𝓔 : CompleteNoetherianLocalAlgebra E
  f' : R.Rt.R →ₐ[OE E] 𝓔.R
  g' : b.Z.R.R →ₐ[OE E] 𝓔.R
  aE : b.A.R →ₐ[OE E] 𝓔.R
  xE : 𝓔.R →ₐ[OE E] Λp.R
structure WeightChangeGaloisRing.Ok {b : WeightChangeBaseData E L D Q J S r Λp} {R : WeightChangeLocalGaloisData b} (X : WeightChangeGaloisRing R) (x : Cx D Λp) (k : ℕ) : Prop where
  push : X.g'.comp b.Z.f = X.f'.comp R.ιR
  pushU : ∀ (B : CompleteNoetherianLocalAlgebra E) (u : b.Z.R.R →ₐ[OE E] B.R) (v : R.Rt.R →ₐ[OE E] B.R), u.comp b.Z.f = v.comp R.ιR →
    ∃! w : X.𝓔.R →ₐ[OE E] B.R, w.comp X.g' = u ∧ w.comp X.f' = v
  quasiProjective : FramedDeformation.QuasiProjectiveRepresenting Λp.R (FramedDeformation.DerivationsAlong (X.f' : R.Rt.R →+* X.𝓔.R) (X.xE : X.𝓔.R →+* Λp.R)) (algebraMap _ Λp.R x.ϖ ^ x.bb) b.G₀
  sE : ∀ z, X.aE (b.sA z) = X.g' (b.sZ z)
  aσ : ∀ i, X.aE (σs b x R.a i) = X.f' (R.σR i)
  ay : X.aE b.y = X.f' R.yR
  xg : X.xE.comp X.g' = b.xΛ
  dgN : ∀ z a', Ideal.Quotient.mk _ a' = x.j (X.xE (X.f' z)) → R.dg 0 z - x.p₀ a' ∈ spanAlgebraMapPow x.ϖ (x.cs k) (OE E)
  curve : FramedDeformation.Chain x.ϖ (x.cs k) x.N R.J₁ (x.dF + r) (x.j.comp (X.xE.comp X.f')) (R.dg 0, x.p₀) (R.dg 1, x.p₀)

structure WeightChangeLocalFamily {b : WeightChangeBaseData E L D Q J S r Λp} (R : WeightChangeLocalGaloisData b) : Type 2 where
  𝒦 : DeltaFunctor (Tr b) (ProfiniteCoefficientModule b.A.R b.LocalRingAtRank.IwahoriTorusMonoid)
  Lf : LocFamR b.A.R b.LocalRingAtRank.IwahoriTorusMonoid b.LocalRingAtRank.IwahoriDoubleCoset₃ b.U b.𝒜.𝔇 b.LocalRingAtRank.t0c (slopeElement b R.uc) l r
  h : ℕ
structure WeightChangeLocalFamily.Ok {b : WeightChangeBaseData E L D Q J S r Λp} {R : WeightChangeLocalGaloisData b} (C : WeightChangeLocalFamily R) (x : Cx D Λp) : Prop where
  ses : ∀ a a' a'', C.𝒦.Ses a a' a'' ↔ ProfiniteCoefficientModule.ShortExactExists a a' a''
  mul : ∀ (z : b.A.R) a c, ProfiniteCoefficientModule.IsCokernelOfSmul z a c → C.𝒦.SesX (b.𝒜.𝔇.alg l z) a c ∧ ∀ j (v : C.𝒦.K j c), b.𝒜.𝔇.alg l z • v = 0
  small : ∀ N, SmallSl b.𝒜.𝔇 b.LocalRingAtRank.t0c (slopeElement b R.uc) l N → ∀ j, Subsingleton (C.𝒦.K j N)
  isAnchoredToCones₂ : IsAnchoredToCones b.𝒜.𝔇 b.LocalRingAtRank.t0c (slopeElement b R.uc) l C.𝒦
  slope : ∃ v : b.A.Rˣ, slopeElement b R.uc = algebraMap (OE E) b.A.R x.ϖ ^ C.h * v
  hσ : C.Lf.σ = σs b x R.a
  adm : C.Lf.Adm = Set.range fun j : ℕ => algebraMap b.O' b.A.R (b.ϖ' ^ x.c₁ * (j : b.O'))
  ends : ∀ e : Fin 2, (if e = 0 then C.Lf.e₀ else C.Lf.e₁) = parameterValues b.A.R b.ϖ' x.c₁ (R.nE e)
  cls : C.Lf.Cls = {a | ∃ n, IsDominantWithGaps R.Sv C.h (wtN R.ν₀.1 R.dir n) ∧ a = parameterValues b.A.R b.ϖ' x.c₁ n}
  latE : ∀ e : Fin 2, LatIn l (if e = 0 then C.Lf.V₀ else C.Lf.V₁) (R.EndCoefficientModule e)
  latC : ∀ a ∈ C.Lf.Cls, LatIn l (C.Lf.Vc a) (b.Vμ (R.μc x a))
  bad : ∀ (e : Fin 2) i, (if e = 0 then C.Lf.bad₀ i else C.Lf.bad₁ i) → ∃ w, PhiModuleTheory.O.BadWeights b.LocalRingAtRank R.Sv (R.lam e).1 w ∧
    PhiModuleTheory.O.IsBad b.LocalRingAtRank b.s b.A.R (algebraMap (OE E) b.A.R x.ϖ) (maximalIdeal b.A.R) (b.A.R ⧸ Iμ b x (R.av e) false)
      (R.lam e).1 w (C.Lf.Bad i)

structure WeightChangeData₂ (b : WeightChangeBaseData E L D Q J S r Λp) : Type 2 where
  R : WeightChangeLocalGaloisData b
  G : WeightChangeGaloisRing R
  C : WeightChangeLocalFamily R
def WeightChangeData₂.X {b : WeightChangeBaseData E L D Q J S r Λp} (s : WeightChangeData₂ b) (x : Cx D Λp) (k : ℕ) : WeightStepData (PlainSetting b x) r :=
  { Wt := ClassicalWeightIndex b.LM.Emb Rank.r r, Vw := b.Vμ, J := fun μ => b.JA (b.Aμ μ), Ref := StepRefinementRelation b, t := b.LocalRingAtRank.t0c,
    u := slopeElement b s.R.uc, 𝒦 := s.C.𝒦, g := 1, L := s.C.Lf, Rt := s.R.Rt, ιR := s.R.ιR, σR := s.R.σR, J₁ := s.R.J₁,
    dg := s.R.dg, XP := s.R.XP, 𝓔 := s.G.𝓔, f' := s.G.f', g' := s.G.g', aE := (s.G.aE : b.A.R →+* s.G.𝓔.R),
    bR := s.R.bR, μc := s.R.μc x, nY := s.R.nY, tY := s.R.tY, cY := s.R.cY, yA := b.y, uc := s.R.uc, c := x.cs k,
    dT := x.dF, xΛ := s.G.xE, Vy := s.R.EndCoefficientModule, Vp := s.R.EndCoefficientVariant }
abbrev WeightChangeData₂.W {b : WeightChangeBaseData E L D Q J S r Λp} (s : WeightChangeData₂ b) (x : Cx D Λp) (k : ℕ) :=
  (s.X x k).W (fun _ => 1) Q b.GaloisSubsetSequence x.p₀
structure WeightChangeData₂.Pre {b : WeightChangeBaseData E L D Q J S r Λp} (s : WeightChangeData₂ b) (x : Cx D Λp) (k : ℕ) : Prop where
  hk : k ≤ x.Kn
  R : s.R.Ok x k
  G : s.G.Ok x k
  C : s.C.Ok x
structure WeightChangeData₂.Ok {b : WeightChangeBaseData E L D Q J S r Λp} (s : WeightChangeData₂ b) (x : Cx D Λp) (k : ℕ) : Prop where
  hyp : (s.W x k).Hyp x.δ x.c₀ x.hc b.aG x.ε₀
  jn : (s.X x k).PlainStepCompatibility x.p₀ x.δ
end ChangeOfWeight.WeightChangeSteps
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
section
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m} {U : Ultrafilter ℕ} {ex : Fin k → ℕ}
  {Q : ℕ → TaylorWilesPrimes q} {Dn : ℕ → Set G} {A Δ Tp : Type} [CommRing A] [IsLocalRing A] [Algebra (OE E) A] [Monoid Δ] [One Tp] {Wt : Type}
  {V : Wt → ProfiniteCoefficientModule A Δ} {J : Wt → Ideal D.R₀.R} {Ref : Wt → Pt D.R₀ → (Tp → Ql l) → Prop}
  {x₀ : (ℕ → G) → Ql l} {r : ℕ} (W : OneParameterSetting E m q k D U ex Q Dn A Δ Tp Wt V J Ref x₀ r)
def WeightAccumulationHypothesis : Prop := ∀ (s : Fin 2) (t M : ℕ), t < r → ∀ f : PolarisedDeformation.PS E (r - t), f ≠ 0 →
    ∃ (o : Fin r → OE E) (y : PolarisedDeformation.PS E (r - t) →ₐ[OE E] OE E), (fun i => algebraMap (OE E) A (o i)) ∈ W.L.Cls ∧
      (∀ i : Fin r, (i : ℕ) < t → o i = W.dg s (W.σR i)) ∧
      (∀ (j : Fin (r - t)) (i : Fin r), (i : ℕ) = t + j → o i - W.dg s (W.σR i) = W.ϖ ^ M * y (MvPowerSeries.X j)) ∧
      y f ≠ 0
structure ConeFunctorHypotheses : Prop where
  kz : ∀ (x : A) (M : ProfiniteCoefficientModule A Δ), (∀ v : M.X, x • v = 0) → ∀ j (v : W.𝒜.𝒦.K j M), W.𝒜.𝔇.alg l x • v = 0
  finA : ∀ N, FinDat W.𝒜.𝔇 W.𝒜.t W.𝒜.u l N → ∀ j, IsFiniteAfterInvertingP (W.𝒜.𝔇.alg l) l (W.𝒜.𝒦.K j N)
  cone0 : ∀ (M : ProfiniteCoefficientModule A Δ) j (v : W.𝒜.𝒦.K j M), (W.𝒜.𝔇.utT l W.𝒜.t - W.𝒜.𝔇.alg l W.𝒜.u) ^ 2 • v = 0
  tgen : ∀ t, ∃ n : Fin W.nY → ℕ, W.bR t = ∏ j, W.bR (W.tY j) ^ n j ∧
    ∀ (M : ProfiniteCoefficientModule A Δ) i (v : W.𝒜.𝒦.K i M), (W.𝒜.𝔇.utT l t - ∏ j, W.𝒜.𝔇.utT l (W.tY j) ^ n j) • v = 0
structure HeckeSurjectivityHypothesis : Prop where
  sur : ∀ (M₁ M₂ : ProfiniteCoefficientModule A Δ),
    (M₁ = W.L.V₀ ∨ M₁ = W.L.V₁ ∨ ∃ (j : ℕ) (a' : Fin j → A), (∀ i, a' i ∈ W.L.Adm) ∧ M₁ = W.L.Dp j a') →
    (M₂ = W.L.V₀ ∨ M₂ = W.L.V₁ ∨ ∃ (j : ℕ) (a' : Fin j → A), (∀ i, a' i ∈ W.L.Adm) ∧ M₂ = W.L.Dp j a') →
    ∀ f : W.𝒜.𝔇.Tr l, ∃ (g : W.PP) (n : ℕ), (∀ j (v : W.𝒜.𝒦.K j M₁), (((l : ℕ) : W.𝒜.𝔇.Tr l) ^ n * f - W.α g) • v = 0) ∧
      ∀ j (v : W.𝒜.𝒦.K j M₂), (((l : ℕ) : W.𝒜.𝔇.Tr l) ^ n * f - W.α g) • v = 0
  intF : ∀ (j : ℕ) (a' : Fin j → A), (∀ i, a' i ∈ W.L.Adm) → ∃ s : Finset W.PP, ∀ g : W.PP, ∃ c : W.PP → A,
    ∀ i (v : W.𝒜.𝒦.K i (W.L.Dp j a')), W.α (g - ∑ x ∈ s, MvPolynomial.C (c x) * x) • v = 0
def LinkedDiagonalPointHypothesis : Prop := ∀ (s : Fin 2) (c' : ℕ) (z : W.𝒜.𝔇.Tr l →+* Ql l) (ξ : OPt W.𝓔), W.c - W.b ≤ c' → ξ ∈ W.DiagonalGaloisPoints s c' →
    W.HeckeGaloisLinked z (OPt.pt ξ) → ∀ i, (if s = 0 then W.L.bad₀ i else W.L.bad₁ i) → W.𝒜.𝒦.Van (RingHom.ker z) (W.L.Bad i)
def FibreHypothesis (δ : ℕ) : Prop := ∀ (s : Fin 2) (c' : ℕ) (z : W.𝒜.𝔇.Tr l →+* Ql l) (ξ : OPt W.𝓔), W.c - W.b ≤ c' → ξ ∈ W.DiagonalGaloisPoints s c' →
    W.HeckeGaloisLinked z (OPt.pt ξ) → ∀ (P : Ideal (W.𝒜.𝔇.Tr l)) (_ : P.IsPrime), P ≤ RingHom.ker z →
    W.𝒜.𝒦.Sup P (if s = 0 then W.L.V₀ else W.L.V₁) → ringKrullDim (W.𝒜.𝔇.Tr l ⧸ P) ≤ (δ : WithBot ℕ∞)
def GaloisPointHypothesis (ε₀ : ℝ) : Prop := ∀ (s : Fin 2) (c' : ℕ) (ξ : OPt W.𝓔), W.c - W.b ≤ c' → ξ ∈ W.DiagonalGaloisPoints s c' → ∃ ε' > (0 : ℝ),
    ∀ e ∈ W.L.Cls, ∀ z : W.𝒜.𝔇.Tr l →+* Ql l, W.𝒜.𝒦.Sup (RingHom.ker z) (W.L.Vc e) → z W.𝒜.g ≠ 0 →
      (∀ o : OE E, z (W.𝒜.𝔇.alg l (algebraMap (OE E) A o)) = (o : Ql l)) →
      (∀ p : W.PP, ‖z (W.α p) - ((ξ (W.β p) : OE E) : Ql l)‖ ≤ ε') →
      ∃ y : Pt D.R₀, GalPtY { D with J := J (W.μc e) } U ex Q Dn ε₀ (fun i b => z (W.𝒜.𝔇.alg l (W.𝒜.η i b)))
        (fun γ => z (W.𝒜.X γ)) (fun γ i => z (W.𝒜.Th γ i)) y ∧ Ref (W.μc e) y (fun t => z (W.𝒜.𝔇.utT l t))
end
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ}
  {D : GlobalLiftingData l E Rank.r} {Q : ℕ → TaylorWilesPrimes q} {J : LvJ L Rank.r} {S : Finset (AdelicSymplecticBasics.Pl L)} {r : ℕ} {Λp : CompleteNoetherianLocalAlgebra E}

section
variable (b : WeightChangeBaseData E L D Q J S r Λp) (x : Cx D Λp)
abbrev BaseGaloisPointRelation (z : Tr b →+* Ql l) (y : D.R₀.R →+* Ql l) : Prop :=
  @GalIn _ l _ E L _ _ q b.U b.Λ b.𝒬 _ _ b.kA.lr b.O' b.LocalRingAtRank b.𝒜.𝔇 b.W z S b.ix D b.cx b.Pd b.Cp b.Gl y
abbrev BaseGenericCharacter (lam : b.LM.Emb → Fin Rank.r → ℤ) (u : b.LocalRingAtRank.IwahoriDoubleCoset₃ → Ql l) : Prop :=
  @IsGenericOperatorValues _ l _ E L _ _ q b.U b.Λ b.𝒬 _ _ b.kA.lr b.O' b.LocalRingAtRank b.𝒜.𝔇 b.W lam u
def Over (k : ℕ) (ξ : OPt b.Z.R) : Prop := k ≤ x.Kn + 1 ∧ ξ.comp b.Z.f = x.yk k ∧ (PlainSetting b x).Near x.p₀ x.cm ξ

structure RingAndLocalBaseConditions : Prop where
  fd : FiniteDimensional ℚ_[l] E
  base : FramedDeformation.Unif x.ϖ ∧ ∃ E₀ A₀ R' rad K0 R rt x₀ y₀ y₁ β CA, b.TaylorWilesLevelConditions E₀ ∧ b.OkA x.ϖ x.iw A₀ ∧ b.PatchedComplexLaws x.ϖ ∧
    b.HeckeIdealLaws x.iw R' rad K0 ∧ b.GaloisSideConditions R rt x₀ y₀ y₁ β CA
  ipr : ∀ a, (Iμ b x a false).IsPrime ∧ Function.Injective (algebraMap b.O' (b.A.R ⧸ Iμ b x a false))
  ck : (x.Kn + 6) * x.bb + 4 ≤ x.c ∧ x.c ≤ x.N
  rpos : 0 < r
  c₁ : 1 ≤ x.c₁ ∧ x.c₁ + 2 + x.dk ≤ b.s
  hϖ : b.ϖ' = b.W.D.oe x.ϖ
  alg : ∀ o, algebraMap b.O' b.A.R (b.W.D.oe o) = algebraMap (OE E) b.A.R o
  ram : ∃ (e : ℕ) (w : b.O'ˣ), 0 < e ∧ ((l : ℕ) : b.O') = b.ϖ' ^ e * w ∧ BinomialWeightLine.BinSetting l e b.ϖ' (w : b.O') ∧
    e ≤ x.dk * (l - 1)
  sA : ∀ i, b.sA (MvPowerSeries.X i) = (MvPowerSeries.X (iη q r i) : PS E (q + r + 1))
  coeff_free_of_variable : ∀ (s : b.kS.A.R) (d : Fin (q + r + 1) →₀ ℕ), d (iy q r) ≠ 0 →
    MvPowerSeries.coeff d (b.sA s : PS E (q + r + 1)) = 0
  univ : ∀ (a : Fin r → ℕ) (B : CompleteNoetherianLocalAlgebra E) (φ : b.kS.A.R →ₐ[OE E] B.R) (σv : Fin r → B.R) (yv : B.R),
    (∀ i, σv i ∈ maximalIdeal B.R) → yv ∈ maximalIdeal B.R →
    ∃ ψ : b.A.R →ₐ[OE E] B.R, ψ.comp b.sA = φ ∧ (∀ i, ψ (σs b x a i) = σv i) ∧ ψ b.y = yv
  adjoin_dense₂ : ∀ (a : Fin r → ℕ) (z : b.A.R) (K : ℕ), ∃ z' ∈ Algebra.adjoin (OE E)
    ((Set.range fun ib : Fin q × Fin 1 => b.𝒜.η ib.1 ib.2) ∪ Set.range (σs b x a) ∪ {b.y}), z - z' ∈ maximalIdeal b.A.R ^ K
  wη : ∀ i a, b.𝒜.η i a = b.W.η i
  dc : ∀ t, {g : b.𝒜.𝔇.Gp ⧸ b.𝒜.𝔇.IwG | ∃ δ, b.𝒜.𝔇.cls δ = t ∧ ((b.𝒜.𝔇.emb δ : b.𝒜.𝔇.Gp) : b.𝒜.𝔇.Gp ⧸ b.𝒜.𝔇.IwG) = g}.Finite
  dc0 : PhiModuleTheory.D.DcH b.𝒜.𝔇 b.LocalRingAtRank.t0c ⟨b.LocalRingAtRank.t0, b.LocalRingAtRank.t0_mem⟩
  iwS : ∀ k : b.LocalRingAtRank.IwahoriTorusMonoid, b.𝒜.𝔇.cls k = 1 ↔ k.1 ∈ b.LocalRingAtRank.IwahoriSet₂
  bi : ∀ k δ k', b.𝒜.𝔇.cls k = 1 → b.𝒜.𝔇.cls k' = 1 → b.𝒜.𝔇.cls (k * δ * k') = b.𝒜.𝔇.cls δ
  std : ∀ μ : ClassicalWeightIndex b.LM.Emb Rank.r r, b.hL.IsStd μ.1.1 μ.1.2 (Iμ b x μ.2.1 μ.2.2) (b.Vμ μ)
  pd : haveI := fd; b.Pd.Ok E
  pπ : ∀ v, ∀ δ ∈ b.Pd.T v, b.Pd.π v δ ≠ 0
  tU : ∀ v v' (i i' : Fin (Rank.r + 1)), 0 < i.val → b.Pd.tU v i = b.Pd.tU v' i' → v = v' ∧ i = i'
  ex : ∀ v (i : Fin (Rank.r + 1)) v' i', 0 < i.val → b.Pd.ex (b.Pd.tU v i) v' i' = if v' = v ∧ i' = i then 1 else 0
  ex0 : ∀ v v' i', b.Pd.ex (b.Pd.tU v 0) v' i' = 0

structure AutomorphicDatumConditions : Prop where
  g1 : b.𝒜.g = 1
  hI : b.𝒜.𝔇.I = maximalIdeal b.A.R
  datumShortExactIff : ∀ a a' a'', b.𝒜.𝒦₀.Ses a a' a'' ↔ ProfiniteCoefficientModule.ShortExactExists a a' a''
  th : ∀ γ e, b.𝒜.Th γ e = algebraMap (∀ n, b.𝒜.𝔇.H n) (Tr b) fun n => b.W.φ n (MvPolynomial.C (b.levelwiseMap n (γ n) e))
  hkQ : ∀ n i, (∀ k : Fin Rank.r, b.𝒬.IsElementarySymmetricInvariant _ n i (k.val + 1) ((-1) ^ (k.val + 1) * b.levelwiseMap n ((Q n).φ i)⁻¹ (Rank.r - (k.val + 1)))) ∧
    b.levelwiseMap n ((Q n).φ i)⁻¹ Rank.r = 1 ∧ ∀ e > Rank.r, b.levelwiseMap n ((Q n).φ i)⁻¹ e = 0
  hkD : ∀ n, ∀ γ ∈ b.GaloisSubsetSequence n, (∃ i, γ = ((Q n).φ i)⁻¹) ∨ ∃ a, FrI (b.ix n a).1 γ ∧
    HkP b.ix n (b.ix n a).1 (b.levelwiseMap n γ)
  hkA : ∀ n a, ∃ γ, FrI (b.ix n a).1 γ ∧ HkP b.ix n (b.ix n a).1 (b.levelwiseMap n γ)
  thOff : ∀ n g e, g ∉ b.GaloisSubsetSequence n → b.levelwiseMap n g e = 0
  levelNonempty : ∀ n, (b.GaloisSubsetSequence n).Nonempty
  top : ∀ γ e, (∀ n, γ n ∈ b.GaloisSubsetSequence n) → Rank.r ≤ e → b.𝒜.th₀ γ e = if e = Rank.r then 1 else 0
  dlp : ∀ μ (u : b.LocalRingAtRank.IwahoriDoubleCoset₃ → Ql l), x.iw ∨ BaseGenericCharacter b μ.1.1 u →
    MvPolynomial.eval₂ (algebraMap (OE E) (Ql l)) u (b.𝒜.dlP μ) ≠ 0
  box : ∀ μ : ClassicalWeightIndex b.LM.Emb Rank.r r, μ.2.2 = true → (∀ e i, |μ.1.1 e i| ≤ x.B₀) → b.JA (b.Aμ μ) = D.J
  fo : ∀ (lam : Dom b) (a : Fin r → ℕ) (c' : ℕ), 4 * x.bb + 4 ≤ c' → c' ≤ x.N →
    ((PlainSetting b x).upd (b.Vμ (lam, a, true)) D.J c' x.dF 1).Ok (fun _ => 1) Q b.GaloisSubsetSequence x.δ x.c₀ b.aG x.ε₀

structure GaloisTangentConditions : Prop where
  tan : ∀ k ≤ x.Kn + 1, TanLe D.J x.dF (x.yk k)
  ball : ∀ ξ : OPt b.Z.R, (PlainSetting b x).Near x.p₀ x.cm ξ →
    (RigAt D.pol (thC D x.c₀ x.hc) (fun γ => b.aG γ.1) (tP b.Z ξ) (FramedDeformation.PatchedFullnessStatements.valueAtConstant b.Z x.c₀ ξ) x.ε₀ ∧
    Spans (fun γ : GaloisSequenceSubgroup₂ D => (tP b.Z ξ γ).toBlocks₁₁) ∧ HasRegularElement (fun γ : GaloisSequenceSubgroup₂ D => (tP b.Z ξ γ).toBlocks₁₁) ∧
    ∀ γ, IsSequenceInSubgroup (Gal D.F) γ → ∀ i j (s' : OE E), IsUltrafilterLimit b.U (fun n => D.R' (γ n) i j) s' →
      ‖((ξ (b.Z.r γ i j) : OE E) : Ql l) - s'‖ ≤ x.ε₀) ∧
    (∃ L₁, FrobeniusSetsDense D L₁ b.GaloisSubsetSequence ∧ SpansOn b.Z L₁ ξ) ∧
    (∀ i a, ‖((ξ (b.Z.η i a) : OE E) : Ql l)‖ ≤ b.𝒜.rad x.ε₀) ∧
    ∀ γ, (∀ n, γ n ∈ b.GaloisSubsetSequence n) → ∀ e < Rank.r, ‖((ξ (cfZ b γ e) : OE E) : Ql l) - b.𝒜.th₀ γ e‖ ≤ b.𝒜.rad x.ε₀
  gne : ∀ k ξ, Over b x k ξ → ∃ ε > (0 : ℝ), ∀ z : Tr b →+* Ql l, Lin b z →
    (∃ (M : ProfiniteCoefficientModule b.A.R b.LocalRingAtRank.IwahoriTorusMonoid) (j : ℕ), ∀ f : Tr b, (∀ v : b.𝒜.𝒦₀.K j M, f • v = 0) → z f = 0) →
    (∀ γ, (∀ n, γ n ∈ b.GaloisSubsetSequence n) → ∀ e < Rank.r, ‖z (b.𝒜.Th γ e) - ((ξ (cfZ b γ e) : OE E) : Ql l)‖ ≤ ε) →
    ∀ μ, ∃ i, z (b.𝒜.gW i μ) ≠ 0
  galoisCondition : ∀ k ξ, Over b x k ξ → ∃ ε > (0 : ℝ), ∀ (ψ : Pt b.Z.R) (z : Tr b →+* Ql l), Lin b z →
    (∀ f : ∀ n, b.𝒜.𝔇.H n, (∀ᶠ n in (b.U : Filter ℕ), f n = 0) → z (algebraMap _ (Tr b) f) = 0) →
    (∀ γ, (∀ n, γ n ∈ b.GaloisSubsetSequence n) → ∀ e < Rank.r, z (b.𝒜.Th γ e) = ψ (cfZ b γ e) ∧
      ‖ψ (cfZ b γ e) - ((ξ (cfZ b γ e) : OE E) : Ql l)‖ ≤ ε) →
    (∀ i a, z (b.𝒜.𝔇.alg l (b.𝒜.η i a)) = ψ (b.Z.η i a) ∧ ‖ψ (b.Z.η i a) - ((ξ (b.Z.η i a) : OE E) : Ql l)‖ ≤ ε) →
    (∀ γ, IsSequenceInSubgroup (Gal D.F) γ → ∀ i j (s' : OE E), IsUltrafilterLimit b.U (fun n => D.R' (γ n) i j) s' → ‖ψ (b.Z.r γ i j) - s'‖ ≤ x.ε₀) →
    (∀ t, z (b.𝒜.𝔇.utT l t) ≠ 0) → BaseGaloisPointRelation b z (ψ.comp b.Z.f : D.R₀.R →+* Ql l)
  dR : ∀ (A : ℕ) (y : Pt D.R₀), y ∈ PolarisedDeformation.V D.R₀ (b.JA A) → b.Pd.DeR (y : D.R₀.R →+* Ql l)
  a2 : ∀ (Sv : Finset b.LM.Emb) (lam : Dom b) (a : Fin r → ℕ) (w : b.LM.Emb → Fin Rank.r → ℤ) (M : ProfiniteCoefficientModule b.A.R b.LocalRingAtRank.IwahoriTorusMonoid)
    (u : b.A.R) (𝒦 : DeltaFunctor (Tr b) (ProfiniteCoefficientModule b.A.R b.LocalRingAtRank.IwahoriTorusMonoid)) (z : Tr b →+* Ql l) (f : b.A.R →ₐ[OE E] OE E)
    (y : D.R₀.R →+* Ql l), PhiModuleTheory.O.BadWeights b.LocalRingAtRank Sv lam.1 w →
    PhiModuleTheory.O.IsBad b.LocalRingAtRank b.s b.A.R (algebraMap (OE E) b.A.R x.ϖ) (maximalIdeal b.A.R) (b.A.R ⧸ Iμ b x a false) lam.1 w M →
    IsAnchoredToCones b.𝒜.𝔇 b.LocalRingAtRank.t0c u l 𝒦 → (∃ (h : ℕ) (v : b.A.Rˣ), u = algebraMap (OE E) b.A.R x.ϖ ^ h * v) →
    (∀ a, z (b.𝒜.𝔇.alg l a) = (f a : Ql l)) → f u ≠ 0 → BaseGaloisPointRelation b z y →
    b.Pd.BaseAt (p := l) y Sv lam.1 (fun t => z (b.𝒜.𝔇.utT l t)) → 𝒦.Van (RingHom.ker z) M
  plain_limit : ∀ (μ : ClassicalWeightIndex b.LM.Emb Rank.r r) (z : Tr b →+* Ql l) (y : D.R₀.R →+* Ql l) (cj : b.Pd.V → b.Pd.V), Lin b z →
    b.𝒜.𝒦₀.Sup (RingHom.ker z) (b.Vμ μ) →
    (∀ v, b.Gl.PT (cj v) = b.Gl.PT v ∧ b.Gl.b (cj v) = !b.Gl.b v) → BaseGaloisPointRelation b z y → b.Pd.DeR y →
    (∃ w, IsDominatedWeight μ.1.1 w ∧ b.Pd.RefinedLimitTwoBlocks cj μ.1.1 w y fun t => z (b.𝒜.𝔇.utT l t)) ∧
      b.Pd.IsLimitOfRefinedPoints (IsDominatedWeight μ.1.1) μ.1.1 y fun t => z (b.𝒜.𝔇.utT l t)
structure Need : Prop where
  A : RingAndLocalBaseConditions b x
  H : AutomorphicDatumConditions b x
  G : GaloisTangentConditions b x

def PlainConeAtStandardModule (uc : OE E) (𝒦 : DeltaFunctor (Tr b) (ProfiniteCoefficientModule b.A.R b.LocalRingAtRank.IwahoriTorusMonoid)) (lam : Dom b) (a : Fin r → ℕ) : Prop :=
  (∀ z : Tr b →+* Ql l, z (b.𝒜.𝔇.alg l b.y) = 0 → ‖z (b.𝒜.𝔇.utT l b.LocalRingAtRank.t0c) / (uc : Ql l) - 1‖ < 1 →
    Good b.𝒜.𝒦₀ (b.Vμ (lam, a, true)) (RingHom.ker z) x.δ → Lin b z →
    ∃ z' : Tr b →+* Ql l, (PlainSetting b x).HeckeValuesAgree z z' ∧ (∀ t, z' (b.𝒜.𝔇.utT l t) = z (b.𝒜.𝔇.utT l t)) ∧
      z' (b.𝒜.𝔇.alg l b.y) = z (b.𝒜.𝔇.utT l b.LocalRingAtRank.t0c) / (uc : Ql l) - 1 ∧
      Good 𝒦 (b.Vμ (lam, a, false)) (RingHom.ker z') x.δ) ∧
  ∀ z' : Tr b →+* Ql l, (∃ (P' : Ideal (Tr b)) (_ : P'.IsPrime), P' ≤ RingHom.ker z' ∧ 𝒦.Sup P' (b.Vμ (lam, a, false))) →
    ∃ z : Tr b →+* Ql l, (PlainSetting b x).HeckeValuesAgree z' z ∧ (∀ t, z (b.𝒜.𝔇.utT l t) = z' (b.𝒜.𝔇.utT l t)) ∧
      (Good 𝒦 (b.Vμ (lam, a, false)) (RingHom.ker z') x.δ → Good b.𝒜.𝒦₀ (b.Vμ (lam, a, true)) (RingHom.ker z) x.δ) ∧
      ∀ (P' : Ideal (Tr b)) (_ : P'.IsPrime), P' ≤ RingHom.ker z' → 𝒦.Sup P' (b.Vμ (lam, a, false)) →
        ∃ (P : Ideal (Tr b)) (_ : P.IsPrime), P ≤ RingHom.ker z ∧ b.𝒜.𝒦₀.Sup P (b.Vμ (lam, a, true)) ∧
          ringKrullDim (Tr b ⧸ P') ≤ ringKrullDim (Tr b ⧸ P)
def AtEnd (R : WeightChangeLocalGaloisData b) (k : ℕ) : Prop :=
  ∀ (e : Fin 2) (c' : ℕ) (ξ : OPt b.Z.R) (z : Tr b →+* Ql l), x.cm ≤ c' → ξ.comp b.Z.f = (R.dg e).comp R.ιR →
    (PlainSetting b x).Near x.p₀ c' ξ → (PlainSetting b x).HeckeGaloisLinkedPlain b.GaloisSubsetSequence z (OPt.pt ξ) → (∀ t, z (b.𝒜.𝔇.utT l t) = R.uE e t) →
    b.𝒜.𝒦₀.Sup (RingHom.ker z) (R.EndCoefficientVariant e) →
    ((PlainSetting b x).upd (R.EndCoefficientVariant e) D.J c' x.dF 1).At (fun _ => 1) Q b.GaloisSubsetSequence x.c₀ x.hc b.aG x.ε₀ z ξ x.p₀
def GenNearAt : Prop := ∀ (lam₀ : Dom b) (u₀ : b.LocalRingAtRank.IwahoriDoubleCoset₃ → Ql l), BaseGenericCharacter b lam₀.1 u₀ →
  ∃ ε > (0 : ℝ), ∀ (lam : Dom b) (u : b.LocalRingAtRank.IwahoriDoubleCoset₃ → Ql l), (∀ e i, ‖((lam.1 e i - lam₀.1 e i : ℤ) : Ql l)‖ ≤ ε) →
    (∀ t, ‖u t - u₀ t‖ ≤ ε) → BaseGenericCharacter b lam.1 u
def PlainConeAllStandardModules : Prop := ∀ (uc : OE E) (𝒦 : DeltaFunctor (Tr b) (ProfiniteCoefficientModule b.A.R b.LocalRingAtRank.IwahoriTorusMonoid)) (lam : Dom b) (a : Fin r → ℕ),
  uc ≠ 0 → IsAnchoredToCones b.𝒜.𝔇 b.LocalRingAtRank.t0c (slopeElement b uc) l 𝒦 → PlainConeAtStandardModule b x uc 𝒦 lam a
def StepsAt : Prop := ∀ R : Fin (x.Kn + 1) → WeightChangeLocalGaloisData b, Rings x R →
  ∃ s : Fin (x.Kn + 1) → WeightChangeData₂ b, (∀ k, (s k).R = R k) ∧ (∀ k, (s k).Pre x k ∧ (s k).Ok x k ∧ AtEnd b x (R k) k) ∧
    ∀ ge : Tr b, (∀ z : Tr b →+* Ql l, Lin b z → (∀ t, z (b.𝒜.𝔇.utT l t) = (R (Fin.last _)).uE 1 t) → z ge ≠ 0) →
      WeightChangeData.StepIn (PlainSetting b x) (fun _ => 1) Q b.GaloisSubsetSequence x.δ x.c₀ x.hc b.aG x.ε₀ (fun k => (s k).X x k) x.p₀ D.J x.c x.cm x.dF ge
end

namespace T
def ForAllWeightChangeBases (Φ : ∀ [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ}
    {D : GlobalLiftingData l E Rank.r} {Q : ℕ → TaylorWilesPrimes q} {J : LvJ L Rank.r} {S : Finset (AdelicSymplecticBasics.Pl L)} {r : ℕ} {Λp : CompleteNoetherianLocalAlgebra E},
    WeightChangeBaseData E L D Q J S r Λp → Cx D Λp → Prop) : Prop :=
  ∀ [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ}
    {D : GlobalLiftingData l E Rank.r} {Q : ℕ → TaylorWilesPrimes q} {J : LvJ L Rank.r} {S : Finset (AdelicSymplecticBasics.Pl L)} {r : ℕ} {Λp : CompleteNoetherianLocalAlgebra E}
    (b : WeightChangeBaseData E L D Q J S r Λp) (x : Cx D Λp), Need b x → Φ b x

def GalEx : Prop := ForAllWeightChangeBases fun b x => ∀ (R : WeightChangeLocalGaloisData b) k, R.Ok x k → ∃ G : WeightChangeGaloisRing R, G.Ok x k
def ExistsLocalFamily : Prop := ForAllWeightChangeBases fun b x => ∀ (R : WeightChangeLocalGaloisData b) k, R.Ok x k → ∃ C : WeightChangeLocalFamily R, C.Ok x
def StepSettingValid : Prop := ForAllWeightChangeBases fun b x => ∀ (s : WeightChangeData₂ b) k, s.Pre x k → (s.W x k).Ok ∧ WeightAccumulationHypothesis (s.W x k)
def ConeFunctorHypothesesHold : Prop := ForAllWeightChangeBases fun b x => ∀ (s : WeightChangeData₂ b) k, s.Pre x k → ConeFunctorHypotheses (s.W x k)
def StepHeckeSurjectivity : Prop := ForAllWeightChangeBases fun b x => ∀ (s : WeightChangeData₂ b) k, s.Pre x k → HeckeSurjectivityHypothesis (s.W x k)
def A2Y : Prop := ForAllWeightChangeBases fun b x => ∀ (s : WeightChangeData₂ b) k, s.Pre x k → LinkedDiagonalPointHypothesis (s.W x k)
def GenNear : Prop := ForAllWeightChangeBases fun b x => GenNearAt b
def AtY : Prop := ForAllWeightChangeBases fun b x => GenNearAt b → ∀ (R : WeightChangeLocalGaloisData b) k, k ≤ x.Kn → R.Ok x k → AtEnd b x R k
def PcY : Prop := ForAllWeightChangeBases fun b x => PlainConeAllStandardModules b x
def JnY : Prop := ForAllWeightChangeBases fun b x => ∀ (s : WeightChangeData₂ b) k, s.Pre x k →
  (∀ e, PlainConeAtStandardModule b x s.R.uc s.C.𝒦 (s.R.lam e) (s.R.av e)) → AtEnd b x s.R k →
  (s.X x k).PlainStepCompatibility x.p₀ x.δ ∧ FibreHypothesis (s.W x k) x.δ
def GaloisPointHypothesisHolds : Prop := ForAllWeightChangeBases fun b x => GenNearAt b → ∀ (s : WeightChangeData₂ b) k, s.Pre x k → ConeFunctorHypotheses (s.W x k) → GaloisPointHypothesis (s.W x k) x.ε₀

def StepEx : Prop := ForAllWeightChangeBases fun b x => StepsAt b x
end T
end ChangeOfWeight.WeightChangeSteps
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

variable {L : Fld} [NumberField L] [IsCMField L] {n₀ mC l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} {E : Cf l}
def chainNumbersOf (I : PatchingInputRecord L n₀ mC l ι E) (e δ : ℕ) (c₀ : G) (hc : ∀ g ∈ Gal I.D.L, c₀ * g * c₀⁻¹ ∈ Gal I.D.L) (ε₀ : ℝ) : Cx I.D I.Λ :=
  { ϖ := I.ϖ, bb := I.b, c := I.c, N := I.N, A₀ := I.A, t := I.t, j := I.j, p₀ := I.a₀, Kn := I.Ks - 1,
    yk := fun k => I.yk ⟨min k I.Ks, by omega⟩, c₁ := I.c + 2, dk := e, B₀ := I.A₀, dF := I.D.dim I.dp, δ := δ,
    iw := I.iw, c₀ := c₀, hc := hc, ε₀ := ε₀, ν := I.ν, ν' := I.ν' }

structure StD {R Em Tp : Type} [CommRing R] (Pd : PlacesOverPData l (n₀ * mC) R Em Tp) (E : Cf l) (K : ℕ) : Type where
  c' : ℕ
  d : ℕ
  a : ℕ
  Hv : Pd.V → Subgroup (PadicHodge.Γ l)
  C : Pd.V → Fin n₀ → PadicHodge.LRep l mC
  S : Pd.V → Fin K → SemistableCompatibility.WeightChangeStepData l n₀ mC
  β : Pd.V → GL (Fin (n₀ * mC)) (OE E)

section
variable (I : PatchingInputRecord L n₀ mC l ι E) {r : ℕ} (b : I.Base r)
structure WeightChangeCompatibility (T : StD (n₀ := n₀) (mC := mC) (@WeightChangeBaseData.Pd I.rk l _ E L _ _ I.q I.D I.Q I.J I.S r I.Λ b) E I.Ks) (e : ℕ) : Prop where
  two : 2 ≤ r
  pos : 0 < I.Ks
  iw : I.iw ∨ mC = 1
  ram : ∃ w : (OE E)ˣ, (l : OE E) = I.ϖ ^ e * w
  x₀ : (@WeightChangeBaseData.xΛ I.rk l _ E L _ _ I.q I.D I.Q I.J I.S r I.Λ b).comp
    (@WeightChangeBaseData.Z I.rk l _ E L _ _ I.q I.D I.Q I.J I.S r I.Λ b).f = I.x₀
  plc : ∀ v, SemistableCompatibility.LocalWeightChangeData (T.Hv v) (T.C v) T.c' I.Ks (T.S v) ∧ PlacesOverPData.H (@WeightChangeBaseData.Pd I.rk l _ E L _ _ I.q I.D I.Q I.J I.S r I.Λ b) v ≤ T.Hv v
  rdy : ∀ k, PeriodModule.IsStepFamilyAtPlaces (@WeightChangeBaseData.Pd I.rk l _ E L _ _ I.q I.D I.Q I.J I.S r I.Λ b) E T.d (fun v => T.S v k) T.C
  dep : T.a + 2 ≤ T.d ∧ I.ϖ ^ (I.c + 2) ∣ (l : OE E) ^ T.a
  real : ∀ v (k : Fin I.Ks) (ε : Fin 2), ∀ γ ∈ PlacesOverPData.H (@WeightChangeBaseData.Pd I.rk l _ E L _ _ I.q I.D I.Q I.J I.S r I.Λ b) v,
    ((PlacesOverPData.ρ (@WeightChangeBaseData.Pd I.rk l _ E L _ _ I.q I.D I.Q I.J I.S r I.Λ b) v (PadicHodge.res (PlacesOverPData.j (@WeightChangeBaseData.Pd I.rk l _ E L _ _ I.q I.D I.Q I.J I.S r I.Λ b) v) γ)).map (if ε = 0 then I.yk k.castSucc else I.yk k.succ)).map ((↑) : OE E → Ql l) *
      (T.β v).val.map ((↑) : OE E → Ql l) = (T.β v).val.map ((↑) : OE E → Ql l) * ((T.S v k).pt (T.C v) ε.val γ).val
  wts : ∀ v δ, (∀ k : Fin I.Ks, k.val = 0 → Finset.univ.val.map ((T.S v k).wt 0 δ) = I.ν' ((δ : Ql l →+* Ql l).comp (PlaceGaloisData.jj (@WeightChangeBaseData.Gl I.rk l _ E L _ _ I.q I.D I.Q I.J I.S r I.Λ b) v))) ∧
    (∀ k : Fin I.Ks, k.val + 1 = I.Ks → Finset.univ.val.map ((T.S v k).wt 1 δ) = I.ν ((δ : Ql l →+* Ql l).comp (PlaceGaloisData.jj (@WeightChangeBaseData.Gl I.rk l _ E L _ _ I.q I.D I.Q I.J I.S r I.Λ b) v))) ∧
    ∀ k k' : Fin I.Ks, k'.val = k.val + 1 → Finset.univ.val.map ((T.S v k').wt 0 δ) = Finset.univ.val.map ((T.S v k).wt 1 δ)
  eV : ∀ v, PlaceGaloisData.PT (@WeightChangeBaseData.Gl I.rk l _ E L _ _ I.q I.D I.Q I.J I.S r I.Λ b) v =
      (@WeightChangeBaseData.eV I.rk l _ E L _ _ I.q I.D I.Q I.J I.S r I.Λ b v).1.1 ∧
    PlaceGaloisData.b (@WeightChangeBaseData.Gl I.rk l _ E L _ _ I.q I.D I.Q I.J I.S r I.Λ b) v = (@WeightChangeBaseData.eV I.rk l _ E L _ _ I.q I.D I.Q I.J I.S r I.Λ b v).2
end

section
variable (I : PatchingInputRecord L n₀ mC l ι E) {r : ℕ} (b : I.Base r) (x : Cx I.D I.Λ)
  (T : StD (n₀ := n₀) (mC := mC) (@WeightChangeBaseData.Pd I.rk l _ E L _ _ I.q I.D I.Q I.J I.S r I.Λ b) E I.Ks)
def MatchesStepWeights (k : Fin I.Ks) (M : ℕ) (l₀ : Fin r) (Sv : Finset (@WeightChangeBaseData.LM I.rk l _ E L _ _ I.q I.D I.Q I.J I.S r I.Λ b).Emb)
    (ν₀ : (@WeightChangeBaseData.LM I.rk l _ E L _ _ I.q I.D I.Q I.J I.S r I.Λ b).Emb → Fin (n₀ * mC) → ℤ)
    (dir : Fin r → (@WeightChangeBaseData.LM I.rk l _ E L _ _ I.q I.D I.Q I.J I.S r I.Λ b).Emb → Fin (n₀ * mC) → ℤ) : Prop :=
  letI := I.rk
  (∀ ε, Antitone (ν₀ ε) ∧ Antitone (wtN ν₀ dir (Pi.single l₀ 1) ε)) ∧
  PeriodModule.HasHodgeTateWeightsOfStep b.Pd (fun v => T.S v k) 0 ν₀ ∧ PeriodModule.HasHodgeTateWeightsOfStep b.Pd (fun v => T.S v k) 1 (wtN ν₀ dir (Pi.single l₀ 1)) ∧
  (∀ v δ, (T.S v k).IsB δ ↔ b.Pd.em v δ ∈ Sv) ∧ (∀ i, ∀ ε ∉ Sv, dir i ε = 0) ∧
  (∀ i, i ≠ l₀ → ∀ ε a, (M : ℤ) ∣ dir i ε a) ∧ (∀ i : Fin r, (i : ℕ) + 1 = r → ∀ ε ∈ Sv, StrictAnti (dir i ε)) ∧
  (∀ (i : Fin r) (β : Fin b.LocalRingAtRank.m → b.LM.Op), (∀ j, ∃ k : ℕ, β j ∣ b.LM.ϖp ^ k) → b.ϖ' ^ (x.c₁ + 1 + x.dk) ∣
    ((∏ z : Sv × Fin b.LocalRingAtRank.m, LoFn.upart (b.LocalRingAtRank.τ z.1 b.LocalRingAtRank.ϖp) ((b.LocalRingAtRank.τ z.1 (β z.2) : b.O') : E) ^
      dir i z.1.1 z.2.rev : b.O'ˣ) : b.O') - 1) ∧
  ∀ ε a, |ν₀ ε a| ≤ x.B₀ ∧ |wtN ν₀ dir (Pi.single l₀ 1) ε a| ≤ x.B₀
def TauAt : Prop :=
  letI := I.rk
  ∀ (v : b.Pd.V) (z : b.LM.Op), ∃ z' : Ql l, (∀ h ∈ b.Pd.H v, h z' = z') ∧
    ∀ δ : PadicHodge.Γ l, (((b.LocalRingAtRank.τ (b.Pd.em v δ) z : b.O') : E) : Ql l) = δ z'
def IsWeightChangeRing (k : Fin I.Ks) (l₀ : Fin r) (R : @WeightChangeLocalGaloisData I.rk l _ E L _ _ I.q I.D I.Q I.J I.S r I.Λ b) : Prop :=
  letI := I.rk
  R.Ok x k ∧ R.n₁ = Pi.single l₀ 1 ∧ ∀ ε : Fin 2, PeriodModule.HasHodgeTateWeightsOfStep b.Pd (fun v => T.S v k) ε (R.lam ε).1 ∧
    b.Pd.Ord (R.lam ε).1 (fun v a => (T.S v k).twistedFrobeniusEigenvalue ε a ^ b.Pd.f v) (fun _ => 1) (R.uE ε)
end

namespace T
def AllR (Φ : ∀ {L : Fld} [NumberField L] [IsCMField L] {n₀ mC l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} {E : Cf l}
    (I : PatchingInputRecord L n₀ mC l ι E) (r : ℕ) (b : I.Base r) (x : Cx I.D I.Λ),
    StD (n₀ := n₀) (mC := mC) (@WeightChangeBaseData.Pd I.rk l _ E L _ _ I.q I.D I.Q I.J I.S r I.Λ b) E I.Ks → Prop) : Prop :=
  ∀ {L : Fld} [NumberField L] [IsCMField L] {n₀ mC l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} {E : Cf l}
  (I : PatchingInputRecord L n₀ mC l ι E) (r : ℕ) (b : I.Base r) (e δ : ℕ) (c₀ : G) hc (ε₀ : ℝ)
  (T : StD (n₀ := n₀) (mC := mC) (@WeightChangeBaseData.Pd I.rk l _ E L _ _ I.q I.D I.Q I.J I.S r I.Λ b) E I.Ks),
  letI := I.rk
  RingAndLocalBaseConditions b (chainNumbersOf I e δ c₀ hc ε₀) → WeightChangeCompatibility I b T e → Φ I r b (chainNumbersOf I e δ c₀ hc ε₀) T
def TauGal : Prop := AllR fun I r b x T => TauAt I b
def WeightsAndDirectionsExist : Prop := AllR fun I r b x T => TauAt I b → ∀ (k : Fin I.Ks) (M : ℕ) (l₀ : Fin r), 0 < M → l₀.val = 0 →
  ∃ Sv ν₀ dir, MatchesStepWeights I b x T k M l₀ Sv ν₀ dir
def RingOf : Prop := AllR fun I r b x T => ∃ M, 0 < M ∧ ∀ (k : Fin I.Ks) (l₀ : Fin r) Sv ν₀ dir (a : Fin r → ℕ),
  MatchesStepWeights I b x T k M l₀ Sv ν₀ dir → letI := I.rk; ∃ R : WeightChangeLocalGaloisData b, R.a = a ∧ IsWeightChangeRing I b x T k l₀ R
def RingsOf : Prop := AllR fun I r b x T => letI := I.rk; ∀ (l₀ : Fin r) (R : Fin (x.Kn + 1) → WeightChangeLocalGaloisData b),
  (∀ (k : Fin (x.Kn + 1)) (k' : Fin I.Ks), k'.val = k.val → IsWeightChangeRing I b x T k' l₀ (R k) ∧ (R k).a = Pi.single l₀ k.val) →
  Rings x R
def RingEx : Prop := ∀ {L : Fld} [NumberField L] [IsCMField L] {n₀ mC l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} {E : Cf l}
  (I : PatchingInputRecord L n₀ mC l ι E) (r : ℕ) (b : I.Base r) (e δ : ℕ) (c₀ : G) hc (ε₀ : ℝ)
  (T : StD (n₀ := n₀) (mC := mC) (@WeightChangeBaseData.Pd I.rk l _ E L _ _ I.q I.D I.Q I.J I.S r I.Λ b) E I.Ks),
  letI := I.rk
  RingAndLocalBaseConditions b (chainNumbersOf I e δ c₀ hc ε₀) → WeightChangeCompatibility I b T e →
  ∃ R : Fin ((chainNumbersOf I e δ c₀ hc ε₀).Kn + 1) → WeightChangeLocalGaloisData b, Rings (chainNumbersOf I e δ c₀ hc ε₀) R ∧ (R 0).a = 0
end T
end ChangeOfWeight.WeightChangeSteps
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
open FramedDeformation hiding Ext in
def DeepAt (l : ℕ) [Fact l.Prime] (m : ℕ) (δ₁ ε : ℝ) : Prop :=
  ∀ (E : Cf l) (q k : ℕ) (D : GlobalLiftingData l E m) (U : Ultrafilter ℕ) (Z : PatchedRingCoordinates D q k) (c₀ : G)
    (hc : ∀ g ∈ Gal D.L, c₀ * g * c₀⁻¹ ∈ Gal D.L) (a : (ℕ → G) → OE E) (L₁ : Fld) (ξs ξ : OPt Z.R),
    D.Ok → Z.A U → Gal D.L ≤ Gal D.F → c₀ ∈ Gal D.F → c₀ ∉ Gal D.L → c₀ * c₀ = 1 →
    (D.pol → D.a c₀ = 1) → (∀ γ, IsUltrafilterLimit U (fun n => D.a (γ n)) (a γ)) →
    (∀ γ, IsSequenceInSubgroup (Gal D.F) γ → ∀ i j, IsUltrafilterLimit U (fun n => D.R' (γ n) i j) (ξs (Z.r γ i j))) →
    (∃ g : Fin m × Fin m → G, (∀ i, g i ∈ Gal L₁ ∧ g i ∈ Gal D.L) ∧ δ₁ ≤ ‖(((Matrix.of fun i j =>
      ((D.R' (g i)).toBlocks₁₁ * (D.R' (g j)).toBlocks₁₁).trace).det : OE E) : Ql l)‖) →
    (∃ h ∈ Gal D.L, ∃ t : Fin m → OE E, (D.R' h).toBlocks₁₁.charpoly = ∏ i, (Polynomial.X - Polynomial.C (t i)) ∧
      ∀ i j, i ≠ j → δ₁ ≤ ‖((t i - t j : OE E) : Ql l)‖) →
    (∀ x, ‖((ξ x - ξs x : OE E) : Ql l)‖ ≤ ε) →
    RigAt D.pol (thC D c₀ hc) (fun γ => a γ.1) (tP Z ξ) (FramedDeformation.PatchedFullnessStatements.valueAtConstant Z c₀ ξ) ε ∧
    Spans (fun γ : GaloisSequenceSubgroup₂ D => (tP Z ξ γ).toBlocks₁₁) ∧ HasRegularElement (fun γ : GaloisSequenceSubgroup₂ D => (tP Z ξ γ).toBlocks₁₁) ∧
    (∀ γ, IsSequenceInSubgroup (Gal D.F) γ → ∀ i j (s' : OE E), IsUltrafilterLimit U (fun n => D.R' (γ n) i j) s' →
      ‖((ξ (Z.r γ i j) : OE E) : Ql l) - s'‖ ≤ ε) ∧ SpansOn Z L₁ ξ
structure SmallN (l : ℕ) [Fact l.Prime] (m : ℕ) (δ₁ δ₀ ε : ℝ) : Prop where
  one : ε < 1
  lt₁ : ε < δ₁
  ltN : ε < ‖((m * l : ℕ) : Ql l)‖
  K₀ : ∃ K₀ : ℕ, 0 < K₀ ∧ ε ≤ ‖(l : Ql l)‖ ^ K₀ ∧ ‖(l : Ql l)‖ ^ K₀ < δ₀
  deep : DeepAt l m δ₁ ε
abbrev Small {L : Fld} [NumberField L] [IsCMField L] {n₀ mC l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} {E : Cf l}
    (I : PatchingInputRecord L n₀ mC l ι E) : Prop := SmallN l (n₀ * mC) I.δ₁ I.δ₀ I.ε₀

section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ}
  {D : GlobalLiftingData l E Rank.r} {Q : ℕ → TaylorWilesPrimes q} {J : LvJ L Rank.r} {S : Finset (AdelicSymplecticBasics.Pl L)} {r : ℕ} {Λp : CompleteNoetherianLocalAlgebra E}
  (b : WeightChangeBaseData E L D Q J S r Λp) (x : Cx D Λp)
structure PathEndpointsNearness (p₁ : OPt x.A₀) : Prop where
  nearS : (PlainSetting b x).Near x.p₀ x.N b.ξs
  nearR : (PlainSetting b x).Near p₁ x.N b.ξR
  close : ∀ (c' : ℕ) (ξ : OPt b.Z.R), c' ≤ x.N → (PlainSetting b x).Near x.p₀ c' ξ → ∀ z, ξ z - b.ξs z ∈ spanAlgebraMapPow x.ϖ c' (OE E)
def StandardModulesFinite : Prop := ∀ μ : ClassicalWeightIndex b.LM.Emb Rank.r r, Module.Finite b.A.R (b.Vμ μ).X ∧
  (∀ a ∈ patchingVariableIdeal q r b.sc μ.2.1 μ.2.2, ∀ v : (b.Vμ μ).X, (a : b.A.R) • v = 0) ∧
  ∀ j, IsFiniteAfterInvertingP (b.𝒜.𝔇.alg l) l (b.𝒜.𝒦₀.K j (b.Vμ μ))
def blkAt (ψ : b.Z.R.R →+* Ql l) (g : G) : Matrix (Fin Rank.r) (Fin Rank.r) (Ql l) :=
  ((b.Z.r fun _ => g).toBlocks₁₁).map ψ
def GaloisInputAtPoint : Prop := ∀ (ψ : Pt b.Z.R) (z : Tr b →+* Ql l) (i : b.𝒜.Ig), Lin b z →
  (∀ f : ∀ n, b.𝒜.𝔇.H n, (∀ᶠ n in (b.U : Filter ℕ), f n = 0) → z (algebraMap _ (Tr b) f) = 0) →
  (∀ k, 0 < k → k ≤ (4 * Rank.r) ^ 2 + 2 → ‖(l : Ql l)‖ ^ (b.cP + 1) < ‖AutomorphyLiftingStatement.eps l (b.g₀ i) ^ (2 * k) - 1‖) →
  (∀ (σ : G) (α β : Ql l), (blkAt b (ψ : b.Z.R.R →+* Ql l) (σ * b.g₀ i * σ⁻¹)).charpoly.IsRoot α →
    (blkAt b (ψ : b.Z.R.R →+* Ql l) (σ * b.g₀ i * σ⁻¹)).charpoly.IsRoot β → α * AutomorphyLiftingStatement.eps l (b.g₀ i) ≠ β) →
  (∀ γ, (∀ n, γ n ∈ b.GaloisSubsetSequence n) → ∀ e < Rank.r, z (b.𝒜.Th γ e) = ψ (cfZ b γ e)) →
  (∀ j a, z (b.𝒜.𝔇.alg l (b.𝒜.η j a)) = ψ (b.Z.η j a) ∧ ‖ψ (b.Z.η j a)‖ ≤ x.ε₀) →
  (∀ γ, IsSequenceInSubgroup (Gal D.F) γ → ∀ s t (s' : OE E), IsUltrafilterLimit b.U (fun n => D.R' (γ n) s t) s' → ‖ψ (b.Z.r γ s t) - s'‖ ≤ x.ε₀) →
  (∀ t, z (b.𝒜.𝔇.utT l t) ≠ 0) → BaseGaloisPointRelation b z (ψ.comp b.Z.f : D.R₀.R →+* Ql l)
def TestElementsNearPoint : Prop := ∀ (ξ : OPt b.Z.R) (i : b.𝒜.Ig) (β : Fin b.𝒜.dL → Fin Rank.r → Ql l) (κ : ℝ) (𝒳 : Set ℤ), 0 < κ →
  (∀ k, (blkAt b (OPt.pt ξ : b.Z.R.R →+* Ql l) (b.σk k * b.g₀ i * (b.σk k)⁻¹)).charpoly =
    ∏ j, (Polynomial.X - Polynomial.C (β k j))) →
  (∀ e, 1 ≤ e → e ≤ 2 * Rank.r → b.𝒜.qL i ^ e ≠ 1) → (∀ k j, β k j ≠ 0) → (∀ k j j', β k j ≠ b.𝒜.qL i * β k j') →
  (∀ k j j', ∀ e ∈ 𝒳, κ ≤ ‖β k j * β (b.𝒜.cc k) j' - b.𝒜.qL i ^ e‖) →
  ∃ ε > (0 : ℝ), ∀ z : Tr b →+* Ql l, Lin b z →
    (∃ (M : ProfiniteCoefficientModule b.A.R b.LocalRingAtRank.IwahoriTorusMonoid) (j : ℕ), ∀ f : Tr b, (∀ v : b.𝒜.𝒦₀.K j M, f • v = 0) → z f = 0) →
    (∀ γ, (∀ n, γ n ∈ b.GaloisSubsetSequence n) → ∀ e < Rank.r, ‖z (b.𝒜.Th γ e) - ((ξ (cfZ b γ e) : OE E) : Ql l)‖ ≤ ε) →
    ∀ μ, (∀ e ∈ b.𝒜.𝓔 μ, e ∈ 𝒳) → z (b.𝒜.gW i μ) ≠ 0
def ConjugateRootsAgree (i : b.𝒜.Ig) : Prop := ∀ k ξ, Over b x k ξ → ∃ β : G → Fin Rank.r → Ql l,
  (∀ σ : G, (blkAt b (OPt.pt ξ : b.Z.R.R →+* Ql l) (σ * b.g₀ i * σ⁻¹)).charpoly = ∏ j, (Polynomial.X - Polynomial.C (β σ j))) ∧
  ∀ σ σ' a a', β σ a ≠ 0 ∧ β σ a * AutomorphyLiftingStatement.eps l (b.g₀ i) ≠ β σ a' ∧ β σ a * β σ' a' ∉ Set.range (algebraMap ℚ_[l] (Ql l))
def FoB : Prop := ∀ (lam : Dom b) (a : Fin r → ℕ) (c' : ℕ), 4 * x.bb + 4 ≤ c' → c' ≤ x.N →
    ((PlainSetting b x).upd (b.Vμ (lam, a, true)) D.J c' x.dF 1).Ok (fun _ => 1) Q b.GaloisSubsetSequence x.δ x.c₀ b.aG x.ε₀
def RigidNearBasePoint : Prop := ∀ ξ : OPt b.Z.R, (PlainSetting b x).Near x.p₀ x.cm ξ →
    (RigAt D.pol (thC D x.c₀ x.hc) (fun γ => b.aG γ.1) (tP b.Z ξ) (FramedDeformation.PatchedFullnessStatements.valueAtConstant b.Z x.c₀ ξ) x.ε₀ ∧
    Spans (fun γ : GaloisSequenceSubgroup₂ D => (tP b.Z ξ γ).toBlocks₁₁) ∧ HasRegularElement (fun γ : GaloisSequenceSubgroup₂ D => (tP b.Z ξ γ).toBlocks₁₁) ∧
    ∀ γ, IsSequenceInSubgroup (Gal D.F) γ → ∀ i j (s' : OE E), IsUltrafilterLimit b.U (fun n => D.R' (γ n) i j) s' →
      ‖((ξ (b.Z.r γ i j) : OE E) : Ql l) - s'‖ ≤ x.ε₀) ∧
    (∃ L₁, FrobeniusSetsDense D L₁ b.GaloisSubsetSequence ∧ SpansOn b.Z L₁ ξ) ∧
    (∀ i a, ‖((ξ (b.Z.η i a) : OE E) : Ql l)‖ ≤ b.𝒜.rad x.ε₀) ∧
    ∀ γ, (∀ n, γ n ∈ b.GaloisSubsetSequence n) → ∀ e < Rank.r, ‖((ξ (cfZ b γ e) : OE E) : Ql l) - b.𝒜.th₀ γ e‖ ≤ b.𝒜.rad x.ε₀
def TestElementsNearBasePoint : Prop := ∀ k ξ, Over b x k ξ → ∃ ε > (0 : ℝ), ∀ z : Tr b →+* Ql l, Lin b z →
    (∃ (M : ProfiniteCoefficientModule b.A.R b.LocalRingAtRank.IwahoriTorusMonoid) (j : ℕ), ∀ f : Tr b, (∀ v : b.𝒜.𝒦₀.K j M, f • v = 0) → z f = 0) →
    (∀ γ, (∀ n, γ n ∈ b.GaloisSubsetSequence n) → ∀ e < Rank.r, ‖z (b.𝒜.Th γ e) - ((ξ (cfZ b γ e) : OE E) : Ql l)‖ ≤ ε) →
    ∀ μ, ∃ i, z (b.𝒜.gW i μ) ≠ 0
def GaloisInputNearBasePoint : Prop := ∀ k ξ, Over b x k ξ → ∃ ε > (0 : ℝ), ∀ (ψ : Pt b.Z.R) (z : Tr b →+* Ql l), Lin b z →
    (∀ f : ∀ n, b.𝒜.𝔇.H n, (∀ᶠ n in (b.U : Filter ℕ), f n = 0) → z (algebraMap _ (Tr b) f) = 0) →
    (∀ γ, (∀ n, γ n ∈ b.GaloisSubsetSequence n) → ∀ e < Rank.r, z (b.𝒜.Th γ e) = ψ (cfZ b γ e) ∧
      ‖ψ (cfZ b γ e) - ((ξ (cfZ b γ e) : OE E) : Ql l)‖ ≤ ε) →
    (∀ i a, z (b.𝒜.𝔇.alg l (b.𝒜.η i a)) = ψ (b.Z.η i a) ∧ ‖ψ (b.Z.η i a) - ((ξ (b.Z.η i a) : OE E) : Ql l)‖ ≤ ε) →
    (∀ γ, IsSequenceInSubgroup (Gal D.F) γ → ∀ i j (s' : OE E), IsUltrafilterLimit b.U (fun n => D.R' (γ n) i j) s' → ‖ψ (b.Z.r γ i j) - s'‖ ≤ x.ε₀) →
    (∀ t, z (b.𝒜.𝔇.utT l t) ≠ 0) → BaseGaloisPointRelation b z (ψ.comp b.Z.f : D.R₀.R →+* Ql l)
def DeRhamOnBase : Prop := ∀ (A : ℕ) (y : Pt D.R₀), y ∈ PolarisedDeformation.V D.R₀ (b.JA A) → b.Pd.DeR (y : D.R₀.R →+* Ql l)
def A2B : Prop := ∀ (Sv : Finset b.LM.Emb) (lam : Dom b) (a : Fin r → ℕ) (w : b.LM.Emb → Fin Rank.r → ℤ) (M : ProfiniteCoefficientModule b.A.R b.LocalRingAtRank.IwahoriTorusMonoid)
    (u : b.A.R) (𝒦 : DeltaFunctor (Tr b) (ProfiniteCoefficientModule b.A.R b.LocalRingAtRank.IwahoriTorusMonoid)) (z : Tr b →+* Ql l) (f : b.A.R →ₐ[OE E] OE E)
    (y : D.R₀.R →+* Ql l), PhiModuleTheory.O.BadWeights b.LocalRingAtRank Sv lam.1 w →
    PhiModuleTheory.O.IsBad b.LocalRingAtRank b.s b.A.R (algebraMap (OE E) b.A.R x.ϖ) (maximalIdeal b.A.R) (b.A.R ⧸ Iμ b x a false) lam.1 w M →
    IsAnchoredToCones b.𝒜.𝔇 b.LocalRingAtRank.t0c u l 𝒦 → (∃ (h : ℕ) (v : b.A.Rˣ), u = algebraMap (OE E) b.A.R x.ϖ ^ h * v) →
    (∀ a, z (b.𝒜.𝔇.alg l a) = (f a : Ql l)) → f u ≠ 0 → BaseGaloisPointRelation b z y →
    b.Pd.BaseAt (p := l) y Sv lam.1 (fun t => z (b.𝒜.𝔇.utT l t)) → 𝒦.Van (RingHom.ker z) M
def PlainLimitOnBase : Prop := ∀ (μ : ClassicalWeightIndex b.LM.Emb Rank.r r) (z : Tr b →+* Ql l) (y : D.R₀.R →+* Ql l) (cj : b.Pd.V → b.Pd.V), Lin b z →
    b.𝒜.𝒦₀.Sup (RingHom.ker z) (b.Vμ μ) →
    (∀ v, b.Gl.PT (cj v) = b.Gl.PT v ∧ b.Gl.b (cj v) = !b.Gl.b v) → BaseGaloisPointRelation b z y → b.Pd.DeR y →
    (∃ w, IsDominatedWeight μ.1.1 w ∧ b.Pd.RefinedLimitTwoBlocks cj μ.1.1 w y fun t => z (b.𝒜.𝔇.utT l t)) ∧
      b.Pd.IsLimitOfRefinedPoints (IsDominatedWeight μ.1.1) μ.1.1 y fun t => z (b.𝒜.𝔇.utT l t)
end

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
namespace ChangeOfWeight.WeightChangeSteps
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ}
  {D : GlobalLiftingData l E Rank.r} {Q : ℕ → TaylorWilesPrimes q} {J : LvJ L Rank.r} {S : Finset (AdelicSymplecticBasics.Pl L)} {r : ℕ} {Λp : CompleteNoetherianLocalAlgebra E}

omit [Rank] in
theorem spanAlgebraMapPow_le_of_le₂ (ϖ : OE E) {c c' : ℕ} (h : c ≤ c') (A : Type) [CommRing A] [Algebra (OE E) A] :
    spanAlgebraMapPow ϖ c' A ≤ spanAlgebraMapPow ϖ c A :=
  Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ h)

theorem near_mono {b : WeightChangeBaseData E L D Q J S r Λp} {x : Cx D Λp} {c c' : ℕ} (h : c ≤ c') {ξ : OPt b.Z.R}
    (hξ : (PlainSetting b x).Near x.p₀ c' ξ) : (PlainSetting b x).Near x.p₀ c ξ :=
  fun z a' ha => spanAlgebraMapPow_le_of_le₂ _ h _ (hξ z a' ha)

theorem cm_le {x : Cx D Λp} {k : ℕ} (hk : k ≤ x.Kn) : x.cm ≤ x.cs k - x.bb := by
  have h : (k + 2) * x.bb ≤ (x.Kn + 2) * x.bb := Nat.mul_le_mul_right _ (by omega)
  have h2 : (k + 2) * x.bb = (k + 1) * x.bb + x.bb := by ring
  unfold Cx.cm Cx.cs; omega

theorem near_of_mem_Dg {b : WeightChangeBaseData E L D Q J S r Λp} {x : Cx D Λp} {s : WeightChangeData₂ b} {k : ℕ} (hs : s.Pre x k) {e : Fin 2} {c' : ℕ}
    {ξ : OPt s.G.𝓔} (hc : x.cs k - x.bb ≤ c') (hξ : ξ ∈ (s.W x k).DiagonalGaloisPoints e c') :
    (PlainSetting b x).Near x.p₀ x.cm (ξ.comp s.G.g') := by
  intro z a' ha
  have h1 : s.G.xE (s.G.g' z) = b.xΛ z := AlgHom.congr_fun hs.G.xg z
  exact spanAlgebraMapPow_le_of_le₂ _ ((cm_le hs.hk).trans hc) _ (hξ.2 (s.G.g' z) a' (ha.trans (congrArg x.j h1.symm)))

theorem hyp_of {b : WeightChangeBaseData E L D Q J S r Λp} {x : Cx D Λp} (hN : Need b x) {s : WeightChangeData₂ b} {k : ℕ} (hs : s.Pre x k)
    (h1 : (s.W x k).Ok) (h2 : WeightAccumulationHypothesis (s.W x k)) (h3 : ConeFunctorHypotheses (s.W x k)) (h4 : HeckeSurjectivityHypothesis (s.W x k)) (h5 : LinkedDiagonalPointHypothesis (s.W x k))
    (h6 : FibreHypothesis (s.W x k) x.δ) (h7 : GaloisPointHypothesis (s.W x k) x.ε₀) : (s.W x k).Hyp x.δ x.c₀ x.hc b.aG x.ε₀ := by
  have hck := hN.A.ck
  have h46 : 4 * x.bb ≤ (x.Kn + 6) * x.bb := Nat.mul_le_mul_right _ (by omega)
  have fo := hN.H.fo s.R.ν₀ 0 x.c (by omega) hck.2
  exact
    { ok := h1, dok := fo.dok, za := fo.za, zc := fo.zc, galoisPointsArePatched := fo.galoisPointsArePatched, mpos := Rank.pos, rpos := hN.A.rpos,
      free := fo.free, patchedClosureApprox := fo.patchedClosureApprox, den := fo.den,
      frobeniusDensity₆ := fun e c' ξ hc hξ => (hN.G.ball _ (near_of_mem_Dg hs hc hξ)).2.1,
      εpos := fo.εpos, εlt := fo.εlt, gle := fo.gle, c₀F := fo.c₀F, c₀L := fo.c₀L, c₀sq := fo.c₀sq, pol := fo.pol,
      lim := fo.lim, deep := fun e c' ξ hc hξ => (hN.G.ball _ (near_of_mem_Dg hs hc hξ)).1,
      ses := hs.C.ses, mul := hs.C.mul, kz := h3.kz, small := hs.C.small, finA := h3.finA, cone0 := h3.cone0,
      tgen := h3.tgen, sur := h4.sur, intF := h4.intF, trX := fun _ γ => fo.trX γ.1 γ.2, auxCountIdentity := fo.auxCountIdentity, dlt := fo.dlt,
      gne := fun e c' z ξ _ _ _ => by
        show z 1 ≠ 0
        rw [map_one]; exact one_ne_zero
      bad_modules_vanish := h5, fib := h6, galD := h7, acc := h2 }

omit [Rank] in
theorem stepEx_of (h1 : T.GalEx) (h2 : T.ExistsLocalFamily) (h3 : T.StepSettingValid) (h4 : T.ConeFunctorHypothesesHold) (h5 : T.StepHeckeSurjectivity) (h6 : T.A2Y) (h7 : T.GenNear)
    (h8 : T.AtY) (h9 : T.PcY) (h10 : T.JnY) (h11 : T.GaloisPointHypothesisHolds) : T.StepEx := by
  intro _ l _ E L _ _ q D Q J S r Λp b x hN R hR
  choose G hG using fun k => h1 b x hN (R k) k (hR.ok k)
  choose C hC using fun k => h2 b x hN (R k) k (hR.ok k)
  have hk : ∀ k : Fin (x.Kn + 1), (k : ℕ) ≤ x.Kn := fun k => Nat.lt_succ_iff.1 k.2
  have pre : ∀ k : Fin (x.Kn + 1), WeightChangeData₂.Pre ⟨R k, G k, C k⟩ x k := fun k => ⟨hk k, hR.ok k, hG k, hC k⟩
  have gn := h7 b x hN
  have ate : ∀ k : Fin (x.Kn + 1), AtEnd b x (R k) k := fun k => h8 b x hN gn (R k) k (hk k) (hR.ok k)
  have jf := fun k : Fin (x.Kn + 1) => h10 b x hN _ k (pre k)
    (fun e => h9 b x hN _ _ _ _ (fun h0 => (hR.ok k).ne 0 b.LocalRingAtRank.t0c (by
      show (((R k).uc : OE E) : Ql l) = 0
      exact (congrArg ((↑) : OE E → Ql l) h0).trans rfl)) (hC k).isAnchoredToCones₂) (ate k)
  have ok : ∀ k : Fin (x.Kn + 1), WeightChangeData₂.Ok ⟨R k, G k, C k⟩ x k := fun k =>
    ⟨hyp_of hN (pre k) (h3 b x hN _ k (pre k)).1 (h3 b x hN _ k (pre k)).2 (h4 b x hN _ k (pre k))
      (h5 b x hN _ k (pre k)) (h6 b x hN _ k (pre k)) (jf k).2 (h11 b x hN gn _ k (pre k) (h4 b x hN _ k (pre k))), (jf k).1⟩
  refine ⟨fun k => ⟨R k, G k, C k⟩, fun _ => rfl, fun k => ⟨pre k, ok k, ate k⟩, fun ge hge => ?_⟩
  refine ⟨fun k => ⟨(ok k).hyp, (ok k).jn⟩, fun k => ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · exact ((hR.ok k.castSucc).pt 1).trans (((hR.ok k.succ).pt 0).trans (by simp)).symm
  · show (R k.castSucc).EndCoefficientVariant 1 = (R k.succ).EndCoefficientVariant 0
    unfold WeightChangeLocalGaloisData.EndCoefficientVariant; rw [(hR.jw k).1, (hR.jw k).2]
  · show x.cs k.succ ≤ x.cs k.castSucc - x.bb
    have h2 : ((k : ℕ) + 1 + 1) * x.bb = ((k : ℕ) + 1) * x.bb + x.bb := by ring
    simp only [Cx.cs, Fin.val_succ, Fin.val_castSucc]; omega
  · show x.cs ((0 : Fin (x.Kn + 1)) : ℕ) ≤ x.c - x.bb
    simp [Cx.cs]
  · exact cm_le (hk _)
  · intro ξ z hξ hn hl hu hs
    have h := ate (Fin.last _) 1 x.cm ξ z le_rfl hξ hn hl hu hs
    have hlin : Lin b z := fun o => by
      have h' := hl.2 (algebraMap (OE E) b.kS.A.R o)
      have e1 : b.sA (algebraMap (OE E) b.kS.A.R o) = algebraMap (OE E) b.A.R o := b.sA.commutes o
      have e2 : OPt.pt ξ (b.sZ (algebraMap (OE E) b.kS.A.R o)) = (o : Ql l) := by
        rw [b.sZ.commutes o]; exact (OPt.pt ξ).commutes o
      exact (congrArg (fun a => z (b.𝒜.𝔇.alg l a)) e1).symm.trans (h'.trans e2)
    obtain ⟨ε, hε, hg⟩ := h.gal
    exact
      { near := h.near, lk := h.lk, zO := h.zO, rig := h.rig, spans := h.spans, reg := h.reg, seed := h.seed,
        frobeniusDensity₆ := h.frobeniusDensity₆, tan := h.tan, gne := hge z hlin hu,
        gal := ⟨ε, hε, fun z' h1 _ h3 h4 => hg z' h1 (by
          show z' 1 ≠ 0
          rw [map_one]; exact one_ne_zero) h3 h4⟩ }
end ChangeOfWeight.WeightChangeSteps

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

theorem ringEx_of (h₀ : T.TauGal) (h1 : T.WeightsAndDirectionsExist) (h2 : T.RingOf) (h3 : T.RingsOf) : T.RingEx := by
  intro L _ _ n₀ mC l _ ι E I r b e δ c₀ hc ε₀ T hA hR
  let _ := I.rk
  have h0 : 0 < r := lt_of_lt_of_le (by omega) hR.two
  obtain ⟨M, hM, hring⟩ := h2 I r b e δ c₀ hc ε₀ T hA hR
  have hp := hR.pos
  have hk : ∀ k : Fin ((chainNumbersOf I e δ c₀ hc ε₀).Kn + 1), k.val < I.Ks := fun k => by
    have := k.2
    change k.val < I.Ks - 1 + 1 at this
    omega
  have ex : ∀ k : Fin ((chainNumbersOf I e δ c₀ hc ε₀).Kn + 1), ∃ R : WeightChangeLocalGaloisData b, R.a = Pi.single (⟨0, h0⟩ : Fin r) k.val ∧
      IsWeightChangeRing I b (chainNumbersOf I e δ c₀ hc ε₀) T ⟨k.val, hk k⟩ ⟨0, h0⟩ R := fun k => by
    obtain ⟨Sv, ν₀, dir, hW⟩ := h1 I r b e δ c₀ hc ε₀ T hA hR (h₀ I r b e δ c₀ hc ε₀ T hA hR) ⟨k.val, hk k⟩ M ⟨0, h0⟩ hM rfl
    exact hring _ _ Sv ν₀ dir _ hW
  choose R hRa hRD using ex
  refine ⟨R, h3 I r b e δ c₀ hc ε₀ T hA hR ⟨0, h0⟩ R fun k k' hk' => ⟨?_, hRa k⟩, ?_⟩
  · have : k' = ⟨k.val, hk k⟩ := Fin.ext hk'
    rw [this]; exact hRD k
  · rw [hRa]; simp
end ChangeOfWeight.WeightChangeSteps

end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField
open IwahoriModel (Rank)
open FramedDeformation.GlobalPatchedRing ChangeOfWeight.PatchingLocalRings

set_option linter.unusedVariables false
noncomputable section
namespace ChangeOfWeight.WeightChangeSteps
def PlainFunctorFinite [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ}
    {D : FramedDeformation.GlobalLiftingData l E Rank.r} {Q : ℕ → FramedDeformation.TaylorWilesPrimes q} {J : LvJ L Rank.r} {S : Finset (AdelicSymplecticBasics.Pl L)} {r : ℕ} {Λp : CompleteNoetherianLocalAlgebra E}
    (b : WeightChangeBaseData E L D Q J S r Λp) (V : ProfiniteCoefficientModule b.A.R b.LocalRingAtRank.IwahoriTorusMonoid) : Prop := ∀ j, IsFiniteAfterInvertingP (b.𝒜.𝔇.alg l) l (b.𝒜.𝒦₀.K j V)
namespace T
def LocInY : Prop := ForAllWeightChangeBases fun b x => ∀ (R : Fin (x.Kn + 1) → WeightChangeLocalGaloisData b) (s : Fin (x.Kn + 1) → WeightChangeData₂ b), Rings x R →
  (∀ k, (s k).R = R k) → (∀ k, PlainFunctorFinite b ((R k).EndCoefficientVariant 0)) →
  WeightChangeData.LocIn (PlainSetting b x) b.GaloisSubsetSequence x.δ (fun k => (s k).X x k) (fun k => b.Pd.IsAdjacentSwap ((R k).lam 0).1) x.p₀
end T
end ChangeOfWeight.WeightChangeSteps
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

theorem finite_residueField_coefficientRing (b : WeightChangeBaseData E L D Q J S r Λp) (fd : FiniteDimensional ℚ_[l] E) :
    Finite (b.A.R ⧸ maximalIdeal b.A.R) := by
  let f : OE E →+* b.A.R ⧸ maximalIdeal b.A.R := (Ideal.Quotient.mk _).comp (algebraMap (OE E) b.A.R)
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨o, ho⟩ := b.kA.res x
    exact ⟨o, (Ideal.Quotient.eq.2 ho).symm⟩
  letI := Ideal.Quotient.field (maximalIdeal b.A.R)
  have hmax : (RingHom.ker f).IsMaximal := RingHom.ker_isMaximal_of_surjective f hs
  have hker : RingHom.ker f = maximalIdeal (OE E) := IsLocalRing.eq_maximalIdeal hmax
  haveI := fd
  haveI : Finite (OE E ⧸ maximalIdeal (OE E)) := SemistableCompatibility.UniformUnitExponent₂.fin_res E
  let g : OE E ⧸ maximalIdeal (OE E) →+* b.A.R ⧸ maximalIdeal b.A.R :=
    Ideal.Quotient.lift _ f (fun a ha => by rw [← hker] at ha; exact (RingHom.mem_ker).1 ha)
  refine Finite.of_surjective g ?_
  intro y
  obtain ⟨o, rfl⟩ := hs y
  exact ⟨Ideal.Quotient.mk _ o, rfl⟩

theorem gen_abs (h4 : T.HeckeGenerationHypothesis) {A Δ Tp : Type} [CommRing A] [Monoid Δ] [One Tp] {U : Ultrafilter ℕ}
    (𝔇 : PatchedFunctor A Δ Tp U) (p : ℕ) (hp : p.Prime) (𝒦 : DeltaFunctor (𝔇.Tr p) (ProfiniteCoefficientModule A Δ)) (V : ProfiniteCoefficientModule A Δ) (han : IsAnchoredToPlainComplexes 𝔇 p 𝒦)
    {Vs : Type} [Fintype Vs] (m : ℕ) (tU : Vs → ℕ → Tp) (ex : Tp → Vs → Fin (m + 1) → ℕ)
    (hmon : ∀ t n (a : FiniteCoefficientModule A Δ) j (v : (𝔇.D n a).X j),
      𝔇.ut n t • v = (∏ w, ∏ i : Fin (m + 1), 𝔇.ut n (tU w i) ^ ex t w i) • v)
    (hmonic : ∀ t, ∃ P : Polynomial A, P.Monic ∧ ∀ j (v : 𝒦.K j V), P.eval₂ (𝔇.alg p) (𝔇.utT p t) • v = 0) :
    ∀ f : 𝔇.Tr p, ∃ g ∈ Subring.closure (T.PrimeToPHeckeImage 𝔇 p ∪ Set.range (𝔇.utT p)), ∃ N : ℕ,
      ∀ j (v : 𝒦.K j V), (((p : ℕ) : 𝔇.Tr p) ^ N * f) • v = g • v := by
  classical
  let eq : Vs × Fin (m + 1) ≃ Fin (Fintype.card (Vs × Fin (m + 1))) := Fintype.equivFin _
  refine h4 A Δ Tp U 𝔇 p hp 𝒦 V _ (fun i => tU (eq.symm i).1 (eq.symm i).2) han ?_ (fun i => hmonic _)
  intro t
  refine ⟨fun i => ex t (eq.symm i).1 (eq.symm i).2, fun n a j v => ?_⟩
  rw [hmon t n a j v, ← Fintype.prod_prod_type']
  congr 1
  exact Fintype.prod_equiv eq _ _ (fun y => by simp)

set_option maxHeartbeats 1000000 in
theorem gen_at (h3 : T.HeckeOperatorMonomial₂) (h4 : T.HeckeGenerationHypothesis) (b : WeightChangeBaseData E L D Q J S r Λp) (x : WeightChangeSteps.Cx D Λp) (V : ProfiniteCoefficientModule b.A.R b.LocalRingAtRank.IwahoriTorusMonoid)
    (fo : ((WeightChangeSteps.PlainSetting b x).upd V D.J x.c x.dF 1).Ok (fun _ => 1) Q b.GaloisSubsetSequence x.δ x.c₀ b.aG x.ε₀) :
    ∀ f : b.𝒜.𝔇.Tr l, ∃ g ∈ Subring.closure (T.PrimeToPHeckeImage b.𝒜.𝔇 l ∪ Set.range (b.𝒜.𝔇.utT l)), ∃ N : ℕ,
      ∀ j (v : b.𝒜.𝒦₀.K j V), (((l : ℕ) : b.𝒜.𝔇.Tr l) ^ N * f) • v = g • v :=
  gen_abs h4 b.𝒜.𝔇 l Fact.out b.𝒜.𝒦₀ V b.𝒜.anchor₀ b.LocalRingAtRank.m b.Pd.tU b.Pd.ex
    (fun t n a j v => h3 l E L q b.U b.Λ b.𝒬 (iwahoriLevelAbove l J) (q + r + 1) b.O' b.LocalRingAtRank b.𝒜.𝔇 b.W D.R₀.R b.Pd b.Cp t n a j v)
    (fun t => monic_of_fin (T := b.𝒜.𝔇.Tr l) (M := fun j => b.𝒜.𝒦₀.K j V) (b.sA : b.kS.A.R →+* b.A.R)
      (b.𝒜.𝔇.alg l)
      (Sum.elim (fun y : {γ : ℕ → G // ∀ n, γ n ∈ b.GaloisSubsetSequence n} × Fin Rank.r => b.𝒜.Th y.1.1 y.2) (b.𝒜.𝔇.utT l))
      fo.intF (Sum.inr t))

theorem swOf_of_uniformizer_eq (h1 : T.AdjacentSwapsPreserveGood) [Rank] (l : ℕ) [Fact l.Prime] (E : Cf l) (L : Fld) [NumberField L] [IsCMField L] (q : ℕ)
    (U : Ultrafilter ℕ) (Λ : Classicality.AuxiliaryLocalData L l q U) (𝒬 : Classicality.GlobalLevelData Λ Rank.r (ArithmeticGroupCohomology.GLa L Rank.r)) (J : LvJ L Rank.r) (hA : ℕ)
    [IsLocalRing (PS E hA)] (O' : Subring E) [IsLocalRing O'] (LB : LocalDataAtP O') (𝔇 : PatchedFunctor (PS E hA) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ U)
    (W : Classicality.ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇) (s : ℕ) (ϖ : OE E) [Algebra O' (PS E hA)] (I : Ideal (PS E hA))
    (R : Type) [CommRing R] (Pd : PlacesOverPData l LB.m R LB.Emb LB.IwahoriDoubleCoset₃) (C : PlaceComparison W.D Pd) (w0 : O') (hw : w0 = W.D.oe ϖ)
    (hL : LocalHypotheses₂ LB s w0) (lam : LB.Emb → Fin LB.m → ℤ) (hlam : ∀ e, Antitone (lam e)) (V : ProfiniteCoefficientModule (PS E hA) LB.IwahoriTorusMonoid)
    (𝒦 : DeltaFunctor (𝔇.Tr l) (ProfiniteCoefficientModule (PS E hA) LB.IwahoriTorusMonoid)) (δ : ℕ) (z : 𝔇.Tr l →+* Ql l) (hno : IsNoetherianRing (PS E hA)) (hfr : Finite (PS E hA ⧸ maximalIdeal (PS E hA)))
    (hram : ∃ (e : ℕ) (w : O'ˣ), 0 < e ∧ ((l : ℕ) : O') = w0 ^ e * w)
    (hal : ∀ x, algebraMap O' (PS E hA) (W.D.oe x) = MvPowerSeries.C x) (hstd : hL.IsStd lam hlam I V)
    (han : IsAnchoredToPlainComplexes 𝔇 l 𝒦)
    (hgen : ∀ f : 𝔇.Tr l, ∃ g ∈ Subring.closure (T.PrimeToPHeckeImage 𝔇 l ∪ Set.range (𝔇.utT l)), ∃ N : ℕ,
      ∀ j (v : 𝒦.K j V), (((l : ℕ) : 𝔇.Tr l) ^ N * f) • v = g • v)
    (hfin : ∀ j, IsFiniteAfterInvertingP (𝔇.alg l) l (𝒦.K j V)) (hlin : ∀ o : OE E, z (𝔇.alg l (MvPowerSeries.C o)) = (o : Ql l))
    (hgood : Good 𝒦 V (RingHom.ker z) δ) (u' : LB.IwahoriDoubleCoset₃ → Ql l) (hsw : Pd.IsAdjacentSwap lam (fun t => z (𝔇.utT l t)) u') :
    ∃ z' : 𝔇.Tr l →+* Ql l, (∀ f ∈ T.PrimeToPHeckeImage 𝔇 l, z' f = z f) ∧ (∀ t, z' (𝔇.utT l t) = u' t) ∧
      Good 𝒦 V (RingHom.ker z') δ := by
  subst hw
  exact (h1 l E L q U Λ 𝒬 J hA O' LB 𝔇 W s ϖ I R Pd C hL lam hlam V 𝒦 δ z hno hfr hram hal hstd han hgen hfin hlin hgood).2 u' hsw

theorem unzC_of_isAnchoredToPlainComplexes (h2 : T.UValuesNonzeroAtSupport) [Rank] (l : ℕ) [Fact l.Prime] (E : Cf l) (L : Fld) [NumberField L] [IsCMField L] (q : ℕ)
    (U : Ultrafilter ℕ) (Λ : Classicality.AuxiliaryLocalData L l q U) (𝒬 : Classicality.GlobalLevelData Λ Rank.r (ArithmeticGroupCohomology.GLa L Rank.r)) (J : LvJ L Rank.r) (hA : ℕ)
    [IsLocalRing (PS E hA)] (O' : Subring E) [IsLocalRing O'] (LB : LocalDataAtP O') (𝔇 : PatchedFunctor (PS E hA) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ U)
    (W : Classicality.ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇) (s : ℕ) (ϖ : OE E) [Algebra O' (PS E hA)] (I : Ideal (PS E hA))
    (R : Type) [CommRing R] (Pd : PlacesOverPData l LB.m R LB.Emb LB.IwahoriDoubleCoset₃) (C : PlaceComparison W.D Pd) (w0 : O') (hw : w0 = W.D.oe ϖ)
    (hL : LocalHypotheses₂ LB s w0) (lam : LB.Emb → Fin LB.m → ℤ) (hlam : ∀ e, Antitone (lam e)) (V : ProfiniteCoefficientModule (PS E hA) LB.IwahoriTorusMonoid)
    (𝒦 : DeltaFunctor (𝔇.Tr l) (ProfiniteCoefficientModule (PS E hA) LB.IwahoriTorusMonoid)) (z : 𝔇.Tr l →+* Ql l) (hno : IsNoetherianRing (PS E hA)) (hfr : Finite (PS E hA ⧸ maximalIdeal (PS E hA)))
    (hram : ∃ (e : ℕ) (w : O'ˣ), 0 < e ∧ ((l : ℕ) : O') = w0 ^ e * w)
    (hal : ∀ x, algebraMap O' (PS E hA) (W.D.oe x) = MvPowerSeries.C x) (hstd : hL.IsStd lam hlam I V)
    (han : IsAnchoredToPlainComplexes 𝔇 l 𝒦)
    (hgen : ∀ f : 𝔇.Tr l, ∃ g ∈ Subring.closure (T.PrimeToPHeckeImage 𝔇 l ∪ Set.range (𝔇.utT l)), ∃ N : ℕ,
      ∀ j (v : 𝒦.K j V), (((l : ℕ) : 𝔇.Tr l) ^ N * f) • v = g • v)
    (hfin : ∀ j, IsFiniteAfterInvertingP (𝔇.alg l) l (𝒦.K j V)) (hlin : ∀ o : OE E, z (𝔇.alg l (MvPowerSeries.C o)) = (o : Ql l))
    (hsup : 𝒦.Sup (RingHom.ker z) V) : Pd.IsMultiplicativelyDetermined (fun t => z (𝔇.utT l t)) ∧ ∀ t, z (𝔇.utT l t) ≠ 0 := by
  subst hw
  exact h2 l E L q U Λ 𝒬 J hA O' LB 𝔇 W s ϖ I R Pd C hL lam hlam V 𝒦 z hno hfr hram hal hstd han hgen hfin hlin hsup

set_option maxHeartbeats 1000000 in
theorem swOk_standardModule (h1 : T.AdjacentSwapsPreserveGood) (h3 : T.HeckeOperatorMonomial₂) (h4 : T.HeckeGenerationHypothesis) (b : WeightChangeBaseData E L D Q J S r Λp) (x : WeightChangeSteps.Cx D Λp)
    (hN : WeightChangeSteps.Need b x) (lam : WeightChangeSteps.Dom b) (a : Fin r → ℕ)
    (hfin : ∀ j, IsFiniteAfterInvertingP (b.𝒜.𝔇.alg l) l (b.𝒜.𝒦₀.K j (b.Vμ (lam, a, true)))) :
    (WeightChangeSteps.PlainSetting b x).MovesPreserveGood (b.Vμ (lam, a, true)) (b.Pd.IsAdjacentSwap lam.1) x.δ := by
  intro z u' hsw hlin hgood
  have hck := hN.A.ck
  have h46 : 4 * x.bb ≤ (x.Kn + 6) * x.bb := Nat.mul_le_mul_right _ (by omega)
  have fo := hN.H.fo lam a x.c (by omega) hck.2
  have hgen := gen_at h3 h4 b x (b.Vμ (lam, a, true)) fo
  have hram : ∃ (e : ℕ) (w : b.O'ˣ), 0 < e ∧ ((l : ℕ) : b.O') = b.ϖ' ^ e * w :=
    hN.A.ram.imp fun e h => h.imp fun w h' => ⟨h'.1, h'.2.1⟩
  have key := swOf_of_uniformizer_eq h1 l E L q b.U b.Λ b.𝒬 (iwahoriLevelAbove l J) (q + r + 1) b.O' b.LocalRingAtRank b.𝒜.𝔇 b.W b.s x.ϖ
    (WeightChangeSteps.Iμ b x a true) D.R₀.R b.Pd b.Cp b.ϖ' hN.A.hϖ b.hL lam.1 lam.2 (b.Vμ (lam, a, true)) b.𝒜.𝒦₀ x.δ z
    b.kA.noeth (finite_residueField_coefficientRing b hN.A.fd) hram (fun o => hN.A.alg o) (hN.A.std (lam, a, true)) b.𝒜.anchor₀ hgen hfin
    hlin hgood u' hsw
  refine Exists.elim key fun z' hz' => ⟨z', ⟨fun γ i => ?_, fun s => ?_⟩, hz'.2.1, hz'.2.2⟩
  · exact Exists.elim (b.𝒜.hTh γ i) fun f hf => hz'.1 _ ⟨f, hf.1, hf.2⟩
  · exact hz'.1 _ ⟨fun n => b.𝒜.𝔇.s n (b.sA s), fun n => b.𝒜.𝔇.s0 n _, rfl⟩

set_option maxHeartbeats 1000000 in
theorem mulU_and_ne_zero_at_standard_module (h2 : T.UValuesNonzeroAtSupport) (h3 : T.HeckeOperatorMonomial₂) (h4 : T.HeckeGenerationHypothesis) (b : WeightChangeBaseData E L D Q J S r Λp) (x : WeightChangeSteps.Cx D Λp)
    (hN : WeightChangeSteps.Need b x) (lam : WeightChangeSteps.Dom b) (a : Fin r → ℕ)
    (hfin : ∀ j, IsFiniteAfterInvertingP (b.𝒜.𝔇.alg l) l (b.𝒜.𝒦₀.K j (b.Vμ (lam, a, true)))) (z : b.𝒜.𝔇.Tr l →+* Ql l)
    (hlin : WeightChangeSteps.Lin b z) (hsup : b.𝒜.𝒦₀.Sup (RingHom.ker z) (b.Vμ (lam, a, true))) :
    b.Pd.IsMultiplicativelyDetermined (fun t => z (b.𝒜.𝔇.utT l t)) ∧ ∀ t, z (b.𝒜.𝔇.utT l t) ≠ 0 := by
  have hck := hN.A.ck
  have h46 : 4 * x.bb ≤ (x.Kn + 6) * x.bb := Nat.mul_le_mul_right _ (by omega)
  have fo := hN.H.fo lam a x.c (by omega) hck.2
  have hgen := gen_at h3 h4 b x (b.Vμ (lam, a, true)) fo
  have hram : ∃ (e : ℕ) (w : b.O'ˣ), 0 < e ∧ ((l : ℕ) : b.O') = b.ϖ' ^ e * w :=
    hN.A.ram.imp fun e h => h.imp fun w h' => ⟨h'.1, h'.2.1⟩
  exact unzC_of_isAnchoredToPlainComplexes h2 l E L q b.U b.Λ b.𝒬 (iwahoriLevelAbove l J) (q + r + 1) b.O' b.LocalRingAtRank b.𝒜.𝔇 b.W b.s x.ϖ
    (WeightChangeSteps.Iμ b x a true) D.R₀.R b.Pd b.Cp b.ϖ' hN.A.hϖ b.hL lam.1 lam.2 (b.Vμ (lam, a, true)) b.𝒜.𝒦₀ z
    b.kA.noeth (finite_residueField_coefficientRing b hN.A.fd) hram (fun o => hN.A.alg o) (hN.A.std (lam, a, true)) b.𝒜.anchor₀ hgen hfin
    hlin hsup

end ChangeOfWeight.WeightStepBaseData
end
end
