import Gln.Reciprocity.RegularWeight.Statements.WeightChange.AutomorphicDatum
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.AbstractStep
import Gln.Reciprocity.RegularWeight.Families.Patching.FiniteSlopeFunctor
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.EndPoint
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.FramedDeformations.TangentSpaces
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.FullComponents
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriHecke.RelationsAndIntertwiners
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation FramedDeformation.GlobalPatchedRing

noncomputable section
namespace ChangeOfWeight

abbrev HeckePolynomialVariable (Dn : ℕ → Set G) (m : ℕ) (Tp : Type) : Type := ({γ : ℕ → G // ∀ n, γ n ∈ Dn n} × Fin m) ⊕ Tp

structure HeckeSideData {l : ℕ} [Fact l.Prime] (E : Cf l) (q k : ℕ) (U : Ultrafilter ℕ) (A Δ Tp : Type) [CommRing A]
    [Monoid Δ] [One Tp] : Type 2 where
  𝔇 : PatchedFunctor A Δ Tp U
  t : Tp
  u : A
  𝒦 : DeltaFunctor (𝔇.Tr l) (ProfiniteCoefficientModule A Δ)
  η : Fin q → Fin k → A
  X : (ℕ → G) → 𝔇.Tr l
  g : 𝔇.Tr l
  Th : (ℕ → G) → ℕ → 𝔇.Tr l

structure OneParameterSetting {l : ℕ} [Fact l.Prime] (E : Cf l) (m q k : ℕ) (D : GlobalLiftingData l E m) (U : Ultrafilter ℕ)
    (ex : Fin k → ℕ) (Q : ℕ → TaylorWilesPrimes q) (Dn : ℕ → Set G) (A Δ Tp : Type) [CommRing A] [IsLocalRing A] [Algebra (OE E) A] [Monoid Δ] [One Tp]
    (Wt : Type) (V : Wt → ProfiniteCoefficientModule A Δ) (J : Wt → Ideal D.R₀.R) (Ref : Wt → Pt D.R₀ → (Tp → Ql l) → Prop) (x₀ : (ℕ → G) → Ql l) (r : ℕ) :
    Type 2 where
  Z : PatchedRingCoordinates D q k
  𝒜 : HeckeSideData E q k U A Δ Tp
  L : LocFamR A Δ Tp U 𝒜.𝔇 𝒜.t 𝒜.u l r
  Rt : CompleteNoetherianLocalAlgebra E
  ιR : D.R₀.R →ₐ[OE E] Rt.R
  σR : Fin r → Rt.R
  J₁ : Ideal Rt.R
  dg : Fin 2 → OPt Rt
  XP : Pt Rt → Prop
  𝓔 : CompleteNoetherianLocalAlgebra E
  f' : Rt.R →ₐ[OE E] 𝓔.R
  g' : Z.R.R →ₐ[OE E] 𝓔.R
  aE : A →+* 𝓔.R
  bU : Tp → 𝓔.R
  bR : Tp → Rt.R
  μc : (Fin r → A) → Wt
  nY : ℕ
  tY : Fin nY → Tp
  cY : ℕ
  yA : A
  uc : OE E
  ϖ : OE E
  b : ℕ
  c : ℕ
  N : ℕ
  G₀ : ℕ
  dT : ℕ
  fr : ℕ
  Λ : Type
  [crΛ : CommRing Λ]
  [alΛ : Algebra (OE E) Λ]
  [fiΛ : Finite Λ]
  xΛ : 𝓔.R →ₐ[OE E] Λ
  A₀ : CompleteNoetherianLocalAlgebra E
  u₀ : A₀.R
  jΛ : Λ →ₐ[OE E] A₀.R ⧸ spanAlgebraMapPow ϖ N A₀.R
  a₀ : OPt A₀
attribute [instance] OneParameterSetting.crΛ OneParameterSetting.alΛ OneParameterSetting.fiΛ

section
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m} {U : Ultrafilter ℕ} {ex : Fin k → ℕ}
  {Q : ℕ → TaylorWilesPrimes q} {Dn : ℕ → Set G} {A Δ Tp : Type} [CommRing A] [IsLocalRing A] [Algebra (OE E) A] [Monoid Δ] [One Tp] {Wt : Type}
  {V : Wt → ProfiniteCoefficientModule A Δ} {J : Wt → Ideal D.R₀.R} {Ref : Wt → Pt D.R₀ → (Tp → Ql l) → Prop} {x₀ : (ℕ → G) → Ql l} {r : ℕ}
  (W : OneParameterSetting E m q k D U ex Q Dn A Δ Tp Wt V J Ref x₀ r)
abbrev OneParameterSetting.PP (_W : OneParameterSetting E m q k D U ex Q Dn A Δ Tp Wt V J Ref x₀ r) : Type := MvPolynomial (HeckePolynomialVariable Dn m Tp) A
abbrev OneParameterSetting.TT : Type := Localization.Away ((l : ℕ) : W.PP)
def OneParameterSetting.α : W.PP →+* W.𝒜.𝔇.Tr l :=
  MvPolynomial.eval₂Hom (W.𝒜.𝔇.alg l) (Sum.elim (fun x : {γ : ℕ → G // ∀ n, γ n ∈ Dn n} × Fin m => W.𝒜.Th x.1.1 x.2) (W.𝒜.𝔇.utT l))
def OneParameterSetting.cf (M : BlockMatrix₃ m W.𝓔.R) (i : Fin m) : W.𝓔.R := (M.toBlocks₁₁.charpoly).coeff i
def OneParameterSetting.β : W.PP →+* W.𝓔.R :=
  MvPolynomial.eval₂Hom W.aE (Sum.elim (fun x : {γ : ℕ → G // ∀ n, γ n ∈ Dn n} × Fin m => W.cf ((W.Z.r x.1.1).map W.g') x.2) W.bU)
abbrev OneParameterSetting.𝓔l : Type := Localization.Away ((l : ℕ) : W.𝓔.R)
def OneParameterSetting.DiagonalGaloisPoints (s : Fin 2) (c' : ℕ) : Set (OPt W.𝓔) :=
  {ξ | ξ.comp W.f' = W.dg s ∧ ∀ r a, Ideal.Quotient.mk _ a = W.jΛ (W.xΛ r) → ξ r - W.a₀ a ∈ spanAlgebraMapPow W.ϖ c' (OE E)}
end

structure OneParameterSetting.Ok {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m} {U : Ultrafilter ℕ}
    {ex : Fin k → ℕ} {Q : ℕ → TaylorWilesPrimes q} {Dn : ℕ → Set G} {A Δ Tp : Type} [CommRing A] [IsLocalRing A] [Algebra (OE E) A] [Monoid Δ] [One Tp]
    {Wt : Type} {V : Wt → ProfiniteCoefficientModule A Δ} {J : Wt → Ideal D.R₀.R} {Ref : Wt → Pt D.R₀ → (Tp → Ql l) → Prop} {x₀ : (ℕ → G) → Ql l} {r : ℕ}
    (W : OneParameterSetting E m q k D U ex Q Dn A Δ Tp Wt V J Ref x₀ r) : Prop where
  fd : FiniteDimensional ℚ_[l] E
  unif : Unif W.ϖ
  cN : 4 * W.b + 4 ≤ W.c ∧ W.c ≤ W.N ∧ 6 * W.b + 6 ≤ W.N
  disc : IsDisc W.A₀ W.u₀
  push : W.g'.comp W.Z.f = W.f'.comp W.ιR
  pushU : ∀ (B : CompleteNoetherianLocalAlgebra E) (u : W.Z.R.R →ₐ[OE E] B.R) (v : W.Rt.R →ₐ[OE E] B.R), u.comp W.Z.f = v.comp W.ιR →
    ∃! w : W.𝓔.R →ₐ[OE E] B.R, w.comp W.g' = u ∧ w.comp W.f' = v
  quasiProjective : QuasiProjectiveRepresenting W.Λ (DerivationsAlong (W.f' : W.Rt.R →+* W.𝓔.R) (W.xΛ : W.𝓔.R →+* W.Λ)) (algebraMap _ W.Λ W.ϖ ^ W.b) W.G₀
  aη : ∀ i b, W.aE (W.𝒜.η i b) = W.g' (W.Z.η i b)
  aσ : ∀ i, W.aE (W.L.σ i) = W.f' (W.σR i)
  ae : ∀ (s : Fin 2) i, W.aE (if s = 0 then W.L.e₀ i else W.L.e₁ i) = algebraMap (OE E) W.𝓔.R (W.dg s (W.σR i))
  tanK : ∀ (s : Fin 2) (k : ℕ), k ≤ r → TanLe (W.J₁ ⊔ Ideal.span {x | ∃ i : Fin r, (i : ℕ) < k ∧
    x = W.σR i - algebraMap (OE E) W.Rt.R (W.dg s (W.σR i))}) (W.dT + (r - k)) (W.dg s)
  k1 : ∀ (B : CompleteNoetherianLocalAlgebra E) (f : W.Rt.R →ₐ[OE E] B.R), IsDomain B.R →
    (∀ x : B.R, x ≠ 0 → ∃ y : Pt B, y x ≠ 0 ∧ W.XP (y.comp f)) → W.J₁ ≤ RingHom.ker f
  operatorEqImage : ∀ t, W.bU t = W.f' (W.bR t)
  rtU : ∀ (s : Fin 2) (B : CompleteNoetherianLocalAlgebra E) (φ : D.R₀.R →ₐ[OE E] B.R) (σv : Fin r → B.R) (uv : Fin W.nY → B.R),
    (∀ x : B.R, (l : B.R) * x = 0 → x = 0) →
    (∀ a, φ a - algebraMap (OE E) B.R (W.dg s (W.ιR a)) ∈ spanAlgebraMapPow W.ϖ W.cY B.R) →
    (∀ i, σv i - algebraMap (OE E) B.R (W.dg s (W.σR i)) ∈ spanAlgebraMapPow W.ϖ W.cY B.R) →
    (∀ j, uv j - algebraMap (OE E) B.R (W.dg s (W.bR (W.tY j))) ∈ spanAlgebraMapPow W.ϖ W.cY B.R) →
    ∃ v : W.Rt.R →ₐ[OE E] B.R, v.comp W.ιR = φ ∧ (∀ i, v (W.σR i) = σv i) ∧ ∀ j, v (W.bR (W.tY j)) = uv j
  rtExt : ∀ (B : CompleteNoetherianLocalAlgebra E) (v v' : W.Rt.R →ₐ[OE E] B.R), (∀ x : B.R, (l : B.R) * x = 0 → x = 0) →
    v.comp W.ιR = v'.comp W.ιR → (∀ i, v (W.σR i) = v' (W.σR i)) →
    (∀ j, v (W.bR (W.tY j)) = v' (W.bR (W.tY j))) → v = v'
  aO : ∀ o : OE E, W.aE (algebraMap (OE E) A o) = algebraMap (OE E) W.𝓔.R o
  ec : ∀ (s : Fin 2) i, (if s = 0 then W.L.e₀ i else W.L.e₁ i) = algebraMap (OE E) A (W.dg s (W.σR i))
  hu : W.𝒜.u = algebraMap (OE E) A W.uc * (1 + W.yA) ∧ W.uc ≠ 0
  aU : W.aE W.𝒜.u = W.bU W.𝒜.t
  adjoin_dense₂ : ∀ (a : A) (K : ℕ), ∃ a' ∈ Algebra.adjoin (OE E) ((Set.range fun ib : Fin q × Fin k => W.𝒜.η ib.1 ib.2) ∪
      Set.range W.L.σ ∪ {W.yA}), a - a' ∈ IsLocalRing.maximalIdeal A ^ K
  refX : ∀ e ∈ W.L.Cls, ∀ (y : Pt D.R₀) (p : Pt W.Rt) (β : FramedPlace D.F D.T → BlockMatrix₃ m (Ql l)),
    y ∈ PolarisedDeformation.V D.R₀ (J (W.μc e)) → Ref (W.μc e) y (fun t => p (W.bR t)) → (∀ v, IsIdentityComponentMultiplierOne D.pol (β v) ∧ IsUnit (β v)) →
    (∀ v, ∀ g ∈ dgp D.F D.T D.c v, (D.ρ v g).map (p.comp W.ιR) * β v = β v * (D.ρ v g).map y) →
    (∀ i, ∃ o : OE E, e i = algebraMap (OE E) A o ∧ p (W.σR i) = (o : Ql l)) → W.XP p
  curve : Chain W.ϖ W.c W.N W.J₁ (W.dT + r) (W.jΛ.comp (W.xΛ.comp W.f')) (W.dg 0, W.a₀) (W.dg 1, W.a₀)
end ChangeOfWeight
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements

noncomputable section
namespace ChangeOfWeight
instance kerPrimeI {R K : Type} [CommRing R] [Field K] (z : R →+* K) : (RingHom.ker z).IsPrime :=
  RingHom.ker_isPrime z

section
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m} {U : Ultrafilter ℕ} {ex : Fin k → ℕ}
  {Q : ℕ → TaylorWilesPrimes q} {Dn : ℕ → Set G} {A Δ Tp : Type} [CommRing A] [IsLocalRing A] [Algebra (OE E) A] [Monoid Δ] [One Tp] {Wt : Type}
  {V : Wt → ProfiniteCoefficientModule A Δ} {J : Wt → Ideal D.R₀.R} {Ref : Wt → Pt D.R₀ → (Tp → Ql l) → Prop}
  {x₀ : (ℕ → G) → Ql l} {r : ℕ}
def OneParameterSetting.HeckeGaloisLinked (W : OneParameterSetting E m q k D U ex Q Dn A Δ Tp Wt V J Ref x₀ r) (z : W.𝒜.𝔇.Tr l →+* Ql l) (ξ : Pt W.𝓔) :
    Prop :=
  (∀ x : {γ : ℕ → G // ∀ n, γ n ∈ Dn n} × Fin m, z (W.𝒜.Th x.1.1 x.2) = ξ (W.cf ((W.Z.r x.1.1).map W.g') x.2)) ∧
  (∀ s, z (W.𝒜.𝔇.utT l s) = ξ (W.bU s)) ∧ ∀ a, z (W.𝒜.𝔇.alg l a) = ξ (W.aE a)

structure OneParameterSetting.Hyp (W : OneParameterSetting E m q k D U ex Q Dn A Δ Tp Wt V J Ref x₀ r) (δ : ℕ) (c₀ : G)
    (hc : ∀ g ∈ Gal D.L, c₀ * g * c₀⁻¹ ∈ Gal D.L) (a : (ℕ → G) → OE E) (ε₀ : ℝ) : Prop where
  ok : W.Ok
  dok : D.Ok
  za : W.Z.A U
  zc : W.Z.C U ex Q
  galoisPointsArePatched : GaloisPointsArePatchedPoints W.Z U ex Q
  mpos : 0 < m
  rpos : 0 < r
  free : (U : Filter ℕ) ≤ Filter.atTop
  patchedClosureApprox : PatchedClosureApproximation W.Z
  den : ∀ n, Dn n ⊆ Gal D.L
  frobeniusDensity₆ : ∀ (s : Fin 2) (c' : ℕ) (ξ : OPt W.𝓔), W.c - W.b ≤ c' → ξ ∈ W.DiagonalGaloisPoints s c' →
    ∃ L₁, FrobeniusSetsDense D L₁ Dn ∧ SpansOn W.Z L₁ (ξ.comp W.g')
  εpos : 0 < ε₀
  εlt : ε₀ < 1
  gle : Gal D.L ≤ Gal D.F
  c₀F : c₀ ∈ Gal D.F
  c₀L : c₀ ∉ Gal D.L
  c₀sq : c₀ * c₀ = 1
  pol : D.pol → D.a c₀ = 1
  lim : ∀ γ, IsUltrafilterLimit U (fun n => D.a (γ n)) (a γ)
  deep : ∀ (s : Fin 2) (c' : ℕ) (ξ : OPt W.𝓔), W.c - W.b ≤ c' → ξ ∈ W.DiagonalGaloisPoints s c' →
    RigAt D.pol (thC D c₀ hc) (fun γ => a γ.1) (tP W.Z (ξ.comp W.g')) (valueAtConstant W.Z c₀ (ξ.comp W.g')) ε₀ ∧
    Spans (fun γ : GaloisSequenceSubgroup₂ D => (tP W.Z (ξ.comp W.g') γ).toBlocks₁₁) ∧
    HasRegularElement (fun γ : GaloisSequenceSubgroup₂ D => (tP W.Z (ξ.comp W.g') γ).toBlocks₁₁) ∧
    ∀ γ, IsSequenceInSubgroup (Gal D.F) γ → ∀ i j (s' : OE E), IsUltrafilterLimit U (fun n => D.R' (γ n) i j) s' →
      ‖((ξ (W.g' (W.Z.r γ i j)) : OE E) : Ql l) - s'‖ ≤ ε₀
  ses : ∀ a b c, W.𝒜.𝒦.Ses a b c ↔ ProfiniteCoefficientModule.ShortExactExists a b c
  mul : ∀ (x : A) a c, ProfiniteCoefficientModule.IsCokernelOfSmul x a c → W.𝒜.𝒦.SesX (W.𝒜.𝔇.alg l x) a c ∧
    ∀ j (v : W.𝒜.𝒦.K j c), W.𝒜.𝔇.alg l x • v = 0
  kz : ∀ (x : A) (M : ProfiniteCoefficientModule A Δ), (∀ v : M.X, x • v = 0) → ∀ j (v : W.𝒜.𝒦.K j M), W.𝒜.𝔇.alg l x • v = 0
  small : ∀ N, SmallSl W.𝒜.𝔇 W.𝒜.t W.𝒜.u l N → ∀ j, Subsingleton (W.𝒜.𝒦.K j N)
  finA : ∀ N, FinDat W.𝒜.𝔇 W.𝒜.t W.𝒜.u l N → ∀ j, IsFiniteAfterInvertingP (W.𝒜.𝔇.alg l) l (W.𝒜.𝒦.K j N)
  cone0 : ∀ (M : ProfiniteCoefficientModule A Δ) j (v : W.𝒜.𝒦.K j M), (W.𝒜.𝔇.utT l W.𝒜.t - W.𝒜.𝔇.alg l W.𝒜.u) ^ 2 • v = 0
  tgen : ∀ t, ∃ n : Fin W.nY → ℕ, W.bR t = ∏ j, W.bR (W.tY j) ^ n j ∧
    ∀ (M : ProfiniteCoefficientModule A Δ) i (v : W.𝒜.𝒦.K i M), (W.𝒜.𝔇.utT l t - ∏ j, W.𝒜.𝔇.utT l (W.tY j) ^ n j) • v = 0
  sur : ∀ (M₁ M₂ : ProfiniteCoefficientModule A Δ),
    (M₁ = W.L.V₀ ∨ M₁ = W.L.V₁ ∨ ∃ (j : ℕ) (a' : Fin j → A), (∀ i, a' i ∈ W.L.Adm) ∧ M₁ = W.L.Dp j a') →
    (M₂ = W.L.V₀ ∨ M₂ = W.L.V₁ ∨ ∃ (j : ℕ) (a' : Fin j → A), (∀ i, a' i ∈ W.L.Adm) ∧ M₂ = W.L.Dp j a') →
    ∀ f : W.𝒜.𝔇.Tr l, ∃ (g : W.PP) (n : ℕ), (∀ j (v : W.𝒜.𝒦.K j M₁), (((l : ℕ) : W.𝒜.𝔇.Tr l) ^ n * f - W.α g) • v = 0) ∧
      ∀ j (v : W.𝒜.𝒦.K j M₂), (((l : ℕ) : W.𝒜.𝔇.Tr l) ^ n * f - W.α g) • v = 0
  intF : ∀ (j : ℕ) (a' : Fin j → A), (∀ i, a' i ∈ W.L.Adm) → ∃ s : Finset W.PP, ∀ g : W.PP, ∃ c : W.PP → A,
    ∀ i (v : W.𝒜.𝒦.K i (W.L.Dp j a')), W.α (g - ∑ x ∈ s, MvPolynomial.C (c x) * x) • v = 0
  trX : ∀ (_ : 0 < m) (γ : {γ : ℕ → G // ∀ n, γ n ∈ Dn n}), W.𝒜.X γ.1 = - W.𝒜.Th γ.1 (m - 1)
  auxCountIdentity : W.fr + (if D.pol then 0 else 1) = Nat.card (Omg m D.pol) * (Nat.card (FramedPlace D.F D.T) + 1)
  dlt : δ + W.fr = W.dT + W.G₀
  gne : ∀ (s : Fin 2) (c' : ℕ) (z : W.𝒜.𝔇.Tr l →+* Ql l) (ξ : OPt W.𝓔), W.c - W.b ≤ c' → ξ ∈ W.DiagonalGaloisPoints s c' →
    W.HeckeGaloisLinked z (OPt.pt ξ) → z W.𝒜.g ≠ 0
  bad_modules_vanish : ∀ (s : Fin 2) (c' : ℕ) (z : W.𝒜.𝔇.Tr l →+* Ql l) (ξ : OPt W.𝓔), W.c - W.b ≤ c' → ξ ∈ W.DiagonalGaloisPoints s c' →
    W.HeckeGaloisLinked z (OPt.pt ξ) → ∀ i, (if s = 0 then W.L.bad₀ i else W.L.bad₁ i) →
    W.𝒜.𝒦.Van (RingHom.ker z) (W.L.Bad i)
  fib : ∀ (s : Fin 2) (c' : ℕ) (z : W.𝒜.𝔇.Tr l →+* Ql l) (ξ : OPt W.𝓔), W.c - W.b ≤ c' → ξ ∈ W.DiagonalGaloisPoints s c' →
    W.HeckeGaloisLinked z (OPt.pt ξ) → ∀ (P : Ideal (W.𝒜.𝔇.Tr l)) (_ : P.IsPrime), P ≤ RingHom.ker z →
    W.𝒜.𝒦.Sup P (if s = 0 then W.L.V₀ else W.L.V₁) → ringKrullDim (W.𝒜.𝔇.Tr l ⧸ P) ≤ (δ : WithBot ℕ∞)
  galD : ∀ (s : Fin 2) (c' : ℕ) (ξ : OPt W.𝓔), W.c - W.b ≤ c' → ξ ∈ W.DiagonalGaloisPoints s c' → ∃ ε' > (0 : ℝ),
    ∀ e ∈ W.L.Cls, ∀ z : W.𝒜.𝔇.Tr l →+* Ql l, W.𝒜.𝒦.Sup (RingHom.ker z) (W.L.Vc e) → z W.𝒜.g ≠ 0 →
      (∀ o : OE E, z (W.𝒜.𝔇.alg l (algebraMap (OE E) A o)) = (o : Ql l)) →
      (∀ p : W.PP, ‖z (W.α p) - ((ξ (W.β p) : OE E) : Ql l)‖ ≤ ε') →
      ∃ y : Pt D.R₀, GalPtY { D with J := J (W.μc e) } U ex Q Dn ε₀ (fun i b => z (W.𝒜.𝔇.alg l (W.𝒜.η i b)))
        (fun γ => z (W.𝒜.X γ)) (fun γ i => z (W.𝒜.Th γ i)) y ∧ Ref (W.μc e) y (fun t => z (W.𝒜.𝔇.utT l t))
  acc : ∀ (s : Fin 2) (t M : ℕ), t < r → ∀ f : PolarisedDeformation.PS E (r - t), f ≠ 0 →
    ∃ (o : Fin r → OE E) (y : PolarisedDeformation.PS E (r - t) →ₐ[OE E] OE E), (fun i => algebraMap (OE E) A (o i)) ∈ W.L.Cls ∧
      (∀ i : Fin r, (i : ℕ) < t → o i = W.dg s (W.σR i)) ∧
      (∀ (j : Fin (r - t)) (i : Fin r), (i : ℕ) = t + j → o i - W.dg s (W.σR i) = W.ϖ ^ M * y (MvPowerSeries.X j)) ∧
      y f ≠ 0
end

namespace T
def ClassicalPointDensity : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (d : ℕ) (B : CompleteNoetherianLocalAlgebra E) (φ : PolarisedDeformation.PS E (d + 1) →ₐ[OE E] B.R)
  (sk : ℕ → OE E) (s₀ : OE E) (k₀ : ℕ), FiniteDimensional ℚ_[l] E → IsDomain B.R → Function.Injective φ →
  RingHom.Finite (φ : PolarisedDeformation.PS E (d + 1) →+* B.R) → (∀ k, sk k ≠ s₀) → ‖((s₀ : OE E) : Ql l)‖ < 1 →
  Filter.Tendsto (fun k => ((sk k : OE E) : Ql l)) Filter.atTop (nhds (s₀ : Ql l)) →
  ∀ x : B.R, x ≠ 0 → ∃ y : Pt B, y x ≠ 0 ∧ ∃ k ≥ k₀, y (φ (MvPowerSeries.X 0)) = sk k

def ConcreteWeightStep : Prop := ∀ {l : ℕ} [Fact l.Prime] (E : Cf l) (m q k : ℕ) (D : GlobalLiftingData l E m) (U : Ultrafilter ℕ)
  (ex : Fin k → ℕ) (Q : ℕ → TaylorWilesPrimes q) (Dn : ℕ → Set G) (A' : CompleteNoetherianLocalAlgebra E) (Δ Tp : Type) [Monoid Δ] [One Tp]
  (Wt : Type) (V : Wt → ProfiniteCoefficientModule A'.R Δ) (J : Wt → Ideal D.R₀.R) (Ref : Wt → Pt D.R₀ → (Tp → Ql l) → Prop)
  (x₀ : (ℕ → G) → Ql l) (r : ℕ) (W : OneParameterSetting E m q k D U ex Q Dn A'.R Δ Tp Wt V J Ref x₀ r) (δ : ℕ)
  (z₀ : W.𝒜.𝔇.Tr l →+* Ql l) (ξ₀ : OPt W.𝓔) (c₀ : G) (hc : ∀ g ∈ Gal D.L, c₀ * g * c₀⁻¹ ∈ Gal D.L)
  (a : (ℕ → G) → OE E) (ε₀ : ℝ), W.Hyp δ c₀ hc a ε₀ →
  ξ₀ ∈ W.DiagonalGaloisPoints 0 W.c → W.HeckeGaloisLinked z₀ (OPt.pt ξ₀) → Good W.𝒜.𝒦 W.L.V₀ (RingHom.ker z₀) δ →
  ∃ (ξ₁ : OPt W.𝓔) (z₁ : W.𝒜.𝔇.Tr l →+* Ql l), ξ₁ ∈ W.DiagonalGaloisPoints 1 (W.c - W.b) ∧ W.HeckeGaloisLinked z₁ (OPt.pt ξ₁) ∧
    Good W.𝒜.𝒦 W.L.V₁ (RingHom.ker z₁) δ
end T
end ChangeOfWeight
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements

noncomputable section
namespace ChangeOfWeight

structure FixedWeightSetting {l : ℕ} [Fact l.Prime] (E : Cf l) (m q k : ℕ) (D : GlobalLiftingData l E m) (U : Ultrafilter ℕ) (A Δ Tp : Type)
    [CommRing A] [Algebra (OE E) A] [Monoid Δ] [One Tp] : Type 2 where
  Z : PatchedRingCoordinates D q k
  𝒜 : HeckeSideData E q k U A Δ Tp
  V : ProfiniteCoefficientModule A Δ
  S : CompleteNoetherianLocalAlgebra E
  sA : S.R →ₐ[OE E] A
  sZ : S.R →ₐ[OE E] Z.R.R
  ηS : Fin q → Fin k → S.R
  J' : Ideal D.R₀.R
  ϖ : OE E
  b : ℕ
  c : ℕ
  N : ℕ
  G₀ : ℕ
  d : ℕ
  fr : ℕ
  Λ : Type
  [crΛ : CommRing Λ]
  [alΛ : Algebra (OE E) Λ]
  [fiΛ : Finite Λ]
  xΛ : Z.R.R →ₐ[OE E] Λ
  A₀ : CompleteNoetherianLocalAlgebra E
  u₀ : A₀.R
  jΛ : Λ →ₐ[OE E] A₀.R ⧸ spanAlgebraMapPow ϖ N A₀.R
attribute [instance] FixedWeightSetting.crΛ FixedWeightSetting.alΛ FixedWeightSetting.fiΛ

section
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m} {U : Ultrafilter ℕ} {A Δ Tp : Type}
  [CommRing A] [Algebra (OE E) A] [Monoid Δ] [One Tp] (F : FixedWeightSetting E m q k D U A Δ Tp)
def FixedWeightSetting.α (Dn : ℕ → Set G) : MvPolynomial (HeckePolynomialVariable Dn m Tp) F.S.R →+* F.𝒜.𝔇.Tr l :=
  MvPolynomial.eval₂Hom ((F.𝒜.𝔇.alg l).comp (F.sA : F.S.R →+* A))
    (Sum.elim (fun x : {γ : ℕ → G // ∀ n, γ n ∈ Dn n} × Fin m => F.𝒜.Th x.1.1 x.2) (F.𝒜.𝔇.utT l))
def FixedWeightSetting.HeckeGaloisLinkedPlain (Dn : ℕ → Set G) (z : F.𝒜.𝔇.Tr l →+* Ql l) (ξ : Pt F.Z.R) : Prop :=
  (∀ γ, (∀ n, γ n ∈ Dn n) → ∀ i : Fin m, z (F.𝒜.Th γ i) = ξ ((F.Z.r γ).toBlocks₁₁.charpoly.coeff i)) ∧
    ∀ s, z (F.𝒜.𝔇.alg l (F.sA s)) = ξ (F.sZ s)
def FixedWeightSetting.Near (a : OPt F.A₀) (c' : ℕ) (ξ : OPt F.Z.R) : Prop :=
  ∀ r a', Ideal.Quotient.mk _ a' = F.jΛ (F.xΛ r) → ξ r - a a' ∈ spanAlgebraMapPow F.ϖ c' (OE E)

structure FixedWeightSetting.Ok (ex : Fin k → ℕ) (Q : ℕ → TaylorWilesPrimes q) (Dn : ℕ → Set G) (δ : ℕ) (c₀ : G) (a : (ℕ → G) → OE E)
    (ε₀ : ℝ) : Prop where
  unif : Unif F.ϖ
  cN : 4 * F.b + 4 ≤ F.c ∧ F.c ≤ F.N ∧ 6 * F.b + 6 ≤ F.N
  disc : IsDisc F.A₀ F.u₀
  quasiProjective : QuasiProjectiveRepresenting F.Λ (DerivationsAlong (F.Z.f : D.R₀.R →+* F.Z.R.R) (F.xΛ : F.Z.R.R →+* F.Λ)) (algebraMap _ F.Λ F.ϖ ^ F.b) F.G₀
  dok : D.Ok
  za : F.Z.A U
  zc : F.Z.C U ex Q
  galoisPointsArePatched : GaloisPointsArePatchedPoints F.Z U ex Q
  free : (U : Filter ℕ) ≤ Filter.atTop
  patchedClosureApprox : PatchedClosureApproximation F.Z
  den : ∀ n, Dn n ⊆ Gal D.L
  εpos : 0 < ε₀
  εlt : ε₀ < 1
  gle : Gal D.L ≤ Gal D.F
  c₀F : c₀ ∈ Gal D.F
  c₀L : c₀ ∉ Gal D.L
  c₀sq : c₀ * c₀ = 1
  pol : D.pol → D.a c₀ = 1
  lim : ∀ γ, IsUltrafilterLimit U (fun n => D.a (γ n)) (a γ)
  sη : ∀ i b, F.sZ (F.ηS i b) = F.Z.η i b ∧ F.sA (F.ηS i b) = F.𝒜.η i b
  adjoin_eta_dense : ∀ (s : F.S.R) (K : ℕ), ∃ s' ∈ Algebra.adjoin (OE E) (Set.range fun ib : Fin q × Fin k => F.ηS ib.1 ib.2),
    s - s' ∈ IsLocalRing.maximalIdeal F.S.R ^ K
  jinv : IsFrameInvariantIdeal D.pol (dgp D.F D.T D.c) D.ρ F.J'
  finS : ∀ j, IsFiniteAfterInvertingP ((F.𝒜.𝔇.alg l).comp (F.sA : F.S.R →+* A)) l (F.𝒜.𝒦.K j F.V)
  intF : ∃ s : Finset (MvPolynomial (HeckePolynomialVariable Dn m Tp) F.S.R), ∀ g, ∃ c : MvPolynomial (HeckePolynomialVariable Dn m Tp) F.S.R → F.S.R,
    ∀ i (v : F.𝒜.𝒦.K i F.V), F.α Dn (g - ∑ x ∈ s, MvPolynomial.C (c x) * x) • v = 0
  trX : ∀ γ, (∀ n, γ n ∈ Dn n) → F.𝒜.X γ = - F.𝒜.Th γ (m - 1)
  auxCountIdentity : F.fr + (if D.pol then 0 else 1) = Nat.card (Omg m D.pol) * (Nat.card (FramedPlace D.F D.T) + 1)
  dlt : δ + F.fr = F.d + F.G₀

structure FixedWeightSetting.At (ex : Fin k → ℕ) (Q : ℕ → TaylorWilesPrimes q) (Dn : ℕ → Set G) (c₀ : G)
    (hc : ∀ g ∈ Gal D.L, c₀ * g * c₀⁻¹ ∈ Gal D.L) (a : (ℕ → G) → OE E) (ε₀ : ℝ)
    (z₀ : F.𝒜.𝔇.Tr l →+* Ql l) (ξ₀ : OPt F.Z.R) (a₀ : OPt F.A₀) : Prop where
  near : F.Near a₀ F.c ξ₀
  lk : F.HeckeGaloisLinkedPlain Dn z₀ (OPt.pt ξ₀)
  zO : ∀ t, ∃ o : OE E, z₀ (F.𝒜.𝔇.utT l t) = (o : Ql l)
  rig : RigAt D.pol (thC D c₀ hc) (fun γ => a γ.1) (tP F.Z ξ₀) (valueAtConstant F.Z c₀ ξ₀) ε₀
  spans : Spans (fun γ : GaloisSequenceSubgroup₂ D => (tP F.Z ξ₀ γ).toBlocks₁₁)
  reg : HasRegularElement (fun γ : GaloisSequenceSubgroup₂ D => (tP F.Z ξ₀ γ).toBlocks₁₁)
  seed : ∀ γ, IsSequenceInSubgroup (Gal D.F) γ → ∀ i j (s' : OE E), IsUltrafilterLimit U (fun n => D.R' (γ n) i j) s' →
    ‖((ξ₀ (F.Z.r γ i j) : OE E) : Ql l) - s'‖ ≤ ε₀
  frobeniusDensity₆ : ∃ L₁, FrobeniusSetsDense D L₁ Dn ∧ SpansOn F.Z L₁ ξ₀
  tan : TanLe F.J' F.d (ξ₀.comp F.Z.f)
  gne : z₀ F.𝒜.g ≠ 0
  gal : ∃ ε' > (0 : ℝ), ∀ z : F.𝒜.𝔇.Tr l →+* Ql l, F.𝒜.𝒦.Sup (RingHom.ker z) F.V → z F.𝒜.g ≠ 0 →
    (∀ o : OE E, z (F.𝒜.𝔇.alg l (algebraMap (OE E) A o)) = (o : Ql l)) →
    (∀ p, ‖z (F.α Dn p) - z₀ (F.α Dn p)‖ ≤ ε') →
    ∃ y : Pt D.R₀, GalPtY { D with J := F.J' } U ex Q Dn ε₀ (fun i b => z (F.𝒜.𝔇.alg l (F.𝒜.η i b)))
      (fun γ => z (F.𝒜.X γ)) (fun γ i => z (F.𝒜.Th γ i)) y
end

namespace T
def FullComponentFixedWeight : Prop := ∀ {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m} {U : Ultrafilter ℕ} {ex : Fin k → ℕ}
  {Q : ℕ → TaylorWilesPrimes q} {Dn : ℕ → Set G} {A Δ Tp : Type} [CommRing A] [Algebra (OE E) A] [Monoid Δ] [One Tp]
  (F : FixedWeightSetting E m q k D U A Δ Tp) (δ : ℕ) (c₀ : G) (hc : ∀ g ∈ Gal D.L, c₀ * g * c₀⁻¹ ∈ Gal D.L)
  (a : (ℕ → G) → OE E) (ε₀ : ℝ) (z₀ : F.𝒜.𝔇.Tr l →+* Ql l) (ξ₀ : OPt F.Z.R) (a₀ : OPt F.A₀),
  F.Ok ex Q Dn δ c₀ a ε₀ → F.At ex Q Dn c₀ hc a ε₀ z₀ ξ₀ a₀ →
  ∀ (P : Ideal (F.𝒜.𝔇.Tr l)) (_ : P.IsPrime), P ≤ RingHom.ker z₀ → F.𝒜.𝒦.Sup P F.V →
  ∃ (D₀ : ℕ) (B Ω : CompleteNoetherianLocalAlgebra E) (cB : MvPolynomial (HeckePolynomialVariable Dn m Tp) F.S.R →+* B.R) (ψ : F.Z.R.R →ₐ[OE E] Ω.R)
    (ι : B.R →ₐ[OE E] Ω.R), ringKrullDim (F.𝒜.𝔇.Tr l ⧸ P) = (D₀ : WithBot ℕ∞) ∧ Function.Surjective cB ∧
    (∀ p, cB p = 0 ↔ F.α Dn p ∈ P) ∧ IsDomain Ω.R ∧ ((l : ℕ) : Ω.R) ≠ 0 ∧ Function.Injective ι ∧
    (∀ (γ : {γ : ℕ → G // ∀ n, γ n ∈ Dn n}) (i : Fin m),
      ψ ((F.Z.r γ.1).toBlocks₁₁.charpoly.coeff i) = ι (cB (MvPolynomial.X (Sum.inl (γ, i))))) ∧
    (∀ s, ψ (F.sZ s) = ι (cB (MvPolynomial.C s))) ∧ RingHom.ker ψ ≤ RingHom.ker ξ₀ ∧
    F.J'.map F.Z.f ≤ RingHom.ker ψ ∧ (D₀ + F.fr + 1 : ℕ) ≤ quotientKrullDim F.Z.R (RingHom.ker ψ)
def ClFib : Prop := ∀ {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m} {U : Ultrafilter ℕ} {ex : Fin k → ℕ}
  {Q : ℕ → TaylorWilesPrimes q} {Dn : ℕ → Set G} {A Δ Tp : Type} [CommRing A] [Algebra (OE E) A] [Monoid Δ] [One Tp]
  (F : FixedWeightSetting E m q k D U A Δ Tp) (δ : ℕ) (c₀ : G) (hc : ∀ g ∈ Gal D.L, c₀ * g * c₀⁻¹ ∈ Gal D.L)
  (a : (ℕ → G) → OE E) (ε₀ : ℝ) (z₀ : F.𝒜.𝔇.Tr l →+* Ql l) (ξ₀ : OPt F.Z.R) (a₀ : OPt F.A₀),
  F.Ok ex Q Dn δ c₀ a ε₀ → F.At ex Q Dn c₀ hc a ε₀ z₀ ξ₀ a₀ →
  ∀ (P : Ideal (F.𝒜.𝔇.Tr l)) (_ : P.IsPrime), P ≤ RingHom.ker z₀ → F.𝒜.𝒦.Sup P F.V →
    ringKrullDim (F.𝒜.𝔇.Tr l ⧸ P) ≤ (δ : WithBot ℕ∞)
def PlainMove : Prop := ∀ {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m} {U : Ultrafilter ℕ} {ex : Fin k → ℕ}
  {Q : ℕ → TaylorWilesPrimes q} {Dn : ℕ → Set G} {A Δ Tp : Type} [CommRing A] [Algebra (OE E) A] [Monoid Δ] [One Tp]
  (F : FixedWeightSetting E m q k D U A Δ Tp) (δ : ℕ) (c₀ : G) (hc : ∀ g ∈ Gal D.L, c₀ * g * c₀⁻¹ ∈ Gal D.L)
  (a : (ℕ → G) → OE E) (ε₀ : ℝ) (z₀ : F.𝒜.𝔇.Tr l →+* Ql l) (ξ₀ : OPt F.Z.R) (a₀ : OPt F.A₀) (y₁ : OPt D.R₀) (a₁ : OPt F.A₀),
  F.Ok ex Q Dn δ c₀ a ε₀ → F.At ex Q Dn c₀ hc a ε₀ z₀ ξ₀ a₀ →
  Chain F.ϖ F.c F.N F.J' F.d (F.jΛ.comp (F.xΛ.comp F.Z.f)) (ξ₀.comp F.Z.f, a₀) (y₁, a₁) →
  ∀ (P : Ideal (F.𝒜.𝔇.Tr l)) (_ : P.IsPrime), P ≤ RingHom.ker z₀ → F.𝒜.𝒦.Sup P F.V →
    (δ : WithBot ℕ∞) ≤ ringKrullDim (F.𝒜.𝔇.Tr l ⧸ P) →
  ∃ (ξ₁ : OPt F.Z.R) (z₁ : F.𝒜.𝔇.Tr l →+* Ql l), ξ₁.comp F.Z.f = y₁ ∧ F.Near a₁ (F.c - F.b) ξ₁ ∧
    F.HeckeGaloisLinkedPlain Dn z₁ (OPt.pt ξ₁) ∧ P ≤ RingHom.ker z₁
def PlainEnd : Prop := ∀ {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m} {U : Ultrafilter ℕ} {ex : Fin k → ℕ}
  {Q : ℕ → TaylorWilesPrimes q} {Dn : ℕ → Set G} {A Δ Tp : Type} [CommRing A] [Algebra (OE E) A] [Monoid Δ] [One Tp]
  (F : FixedWeightSetting E m q k D U A Δ Tp) (δ : ℕ) (c₀ : G) (hc : ∀ g ∈ Gal D.L, c₀ * g * c₀⁻¹ ∈ Gal D.L)
  (a : (ℕ → G) → OE E) (ε₀ : ℝ) (z₀ : F.𝒜.𝔇.Tr l →+* Ql l) (ξ₀ : OPt F.Z.R) (a₀ : OPt F.A₀) (ξ₁ : OPt F.Z.R) (a₁ : OPt F.A₀),
  F.Ok ex Q Dn δ c₀ a ε₀ → F.At ex Q Dn c₀ hc a ε₀ z₀ ξ₀ a₀ → F.Near a₁ F.c ξ₁ →
  Chain F.ϖ F.c F.N F.J' F.d (F.jΛ.comp (F.xΛ.comp F.Z.f)) (ξ₀.comp F.Z.f, a₀) (ξ₁.comp F.Z.f, a₁) →
  ∀ (P : Ideal (F.𝒜.𝔇.Tr l)) (_ : P.IsPrime), P ≤ RingHom.ker z₀ → F.𝒜.𝒦.Sup P F.V →
    (δ : WithBot ℕ∞) ≤ ringKrullDim (F.𝒜.𝔇.Tr l ⧸ P) →
  ∃ z₁ : F.𝒜.𝔇.Tr l →+* Ql l, F.HeckeGaloisLinkedPlain Dn z₁ (OPt.pt ξ₁) ∧ P ≤ RingHom.ker z₁
end T
end ChangeOfWeight
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements

noncomputable section
namespace ChangeOfWeight
section
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m} {U : Ultrafilter ℕ} {A Δ Tp : Type}
  [CommRing A] [IsLocalRing A] [Algebra (OE E) A] [Monoid Δ] [One Tp]

def FixedWeightSetting.upd (F : FixedWeightSetting E m q k D U A Δ Tp) (V : ProfiniteCoefficientModule A Δ) (J' : Ideal D.R₀.R) (c d : ℕ) (g : F.𝒜.𝔇.Tr l) :
    FixedWeightSetting E m q k D U A Δ Tp :=
  { F with V := V, J' := J', c := c, d := d, 𝒜 := { F.𝒜 with g := g } }

structure WeightStepData (F : FixedWeightSetting E m q k D U A Δ Tp) (r : ℕ) : Type 2 where
  Wt : Type
  Vw : Wt → ProfiniteCoefficientModule A Δ
  J : Wt → Ideal D.R₀.R
  Ref : Wt → Pt D.R₀ → (Tp → Ql l) → Prop
  t : Tp
  u : A
  𝒦 : DeltaFunctor (F.𝒜.𝔇.Tr l) (ProfiniteCoefficientModule A Δ)
  g : F.𝒜.𝔇.Tr l
  L : LocFamR A Δ Tp U F.𝒜.𝔇 t u l r
  Rt : CompleteNoetherianLocalAlgebra E
  ιR : D.R₀.R →ₐ[OE E] Rt.R
  σR : Fin r → Rt.R
  J₁ : Ideal Rt.R
  dg : Fin 2 → OPt Rt
  XP : Pt Rt → Prop
  𝓔 : CompleteNoetherianLocalAlgebra E
  f' : Rt.R →ₐ[OE E] 𝓔.R
  g' : F.Z.R.R →ₐ[OE E] 𝓔.R
  aE : A →+* 𝓔.R
  bR : Tp → Rt.R
  μc : (Fin r → A) → Wt
  nY : ℕ
  tY : Fin nY → Tp
  cY : ℕ
  yA : A
  uc : OE E
  c : ℕ
  dT : ℕ
  xΛ : 𝓔.R →ₐ[OE E] F.Λ
  Vy : Fin 2 → ProfiniteCoefficientModule A Δ
  Vp : Fin 2 → ProfiniteCoefficientModule A Δ

def WeightStepData.W {F : FixedWeightSetting E m q k D U A Δ Tp} {r : ℕ} (X : WeightStepData F r) (ex : Fin k → ℕ) (Q : ℕ → TaylorWilesPrimes q)
    (Dn : ℕ → Set G) (a₀ : OPt F.A₀) : OneParameterSetting E m q k D U ex Q Dn A Δ Tp X.Wt X.Vw X.J X.Ref (fun _ => 0) r :=
  { Z := F.Z, 𝒜 := { F.𝒜 with t := X.t, u := X.u, 𝒦 := X.𝒦, g := X.g }, L := X.L, Rt := X.Rt, ιR := X.ιR,
    σR := X.σR, J₁ := X.J₁, dg := X.dg, XP := X.XP, 𝓔 := X.𝓔, f' := X.f', g' := X.g', aE := X.aE,
    bU := fun t => X.f' (X.bR t), bR := X.bR, μc := X.μc, nY := X.nY, tY := X.tY, cY := X.cY, yA := X.yA,
    uc := X.uc, ϖ := F.ϖ, b := F.b, c := X.c, N := F.N, G₀ := F.G₀, dT := X.dT, fr := F.fr, Λ := F.Λ,
    xΛ := X.xΛ, A₀ := F.A₀, u₀ := F.u₀, jΛ := F.jΛ, a₀ := a₀ }

def FixedWeightSetting.HeckeValuesAgree (F : FixedWeightSetting E m q k D U A Δ Tp) (z z' : F.𝒜.𝔇.Tr l →+* Ql l) : Prop :=
  (∀ γ i, z' (F.𝒜.Th γ i) = z (F.𝒜.Th γ i)) ∧ ∀ x, z' (F.𝒜.𝔇.alg l (F.sA x)) = z (F.𝒜.𝔇.alg l (F.sA x))

structure WeightStepData.PlainStepCompatibility {F : FixedWeightSetting E m q k D U A Δ Tp} {r : ℕ} (X : WeightStepData F r) (a₀ : OPt F.A₀) (δ : ℕ) : Prop where
  xg : X.xΛ.comp X.g' = F.xΛ
  dgN : ∀ x a', Ideal.Quotient.mk _ a' = F.jΛ (X.xΛ (X.f' x)) → X.dg 0 x - a₀ a' ∈ spanAlgebraMapPow F.ϖ X.c (OE E)
  sE : ∀ x, X.aE (F.sA x) = X.g' (F.sZ x)
  sη : ∀ i b, F.sA (F.ηS i b) = F.𝒜.η i b
  ym : X.yA ∈ IsLocalRing.maximalIdeal A
  ky : ∀ j (v : F.𝒜.𝒦.K j (X.Vp 0)), F.𝒜.𝔇.alg l X.yA • v = 0
  lat : ∀ (s : Fin 2) (P : Ideal (F.𝒜.𝔇.Tr l)),
    Good X.𝒦 (X.Vy s) P δ ↔ Good X.𝒦 (if s = 0 then X.L.V₀ else X.L.V₁) P δ
  pcF : ∀ z : F.𝒜.𝔇.Tr l →+* Ql l, z (F.𝒜.𝔇.alg l X.yA) = 0 →
    ‖z (F.𝒜.𝔇.utT l X.t) / ((X.uc : OE E) : Ql l) - 1‖ < 1 → Good F.𝒜.𝒦 (X.Vp 0) (RingHom.ker z) δ →
    (∀ o : OE E, z (F.𝒜.𝔇.alg l (algebraMap (OE E) A o)) = (o : Ql l)) →
    ∃ z' : F.𝒜.𝔇.Tr l →+* Ql l, F.HeckeValuesAgree z z' ∧ (∀ t, z' (F.𝒜.𝔇.utT l t) = z (F.𝒜.𝔇.utT l t)) ∧
      z' (F.𝒜.𝔇.alg l X.yA) = z (F.𝒜.𝔇.utT l X.t) / ((X.uc : OE E) : Ql l) - 1 ∧
      Good X.𝒦 (X.Vy 0) (RingHom.ker z') δ
  pcB : ∀ z' : F.𝒜.𝔇.Tr l →+* Ql l, Good X.𝒦 (X.Vy 1) (RingHom.ker z') δ →
    ∃ z : F.𝒜.𝔇.Tr l →+* Ql l, F.HeckeValuesAgree z' z ∧ (∀ t, z (F.𝒜.𝔇.utT l t) = z' (F.𝒜.𝔇.utT l t)) ∧
      Good F.𝒜.𝒦 (X.Vp 1) (RingHom.ker z) δ

def FixedWeightSetting.MovesPreserveGood (F : FixedWeightSetting E m q k D U A Δ Tp) (V : ProfiniteCoefficientModule A Δ) (Sw : (Tp → Ql l) → (Tp → Ql l) → Prop) (δ : ℕ) : Prop :=
  ∀ (z : F.𝒜.𝔇.Tr l →+* Ql l) (u' : Tp → Ql l), Sw (fun t => z (F.𝒜.𝔇.utT l t)) u' →
    (∀ o : OE E, z (F.𝒜.𝔇.alg l (algebraMap (OE E) A o)) = (o : Ql l)) →
    Good F.𝒜.𝒦 V (RingHom.ker z) δ → ∃ z' : F.𝒜.𝔇.Tr l →+* Ql l, F.HeckeValuesAgree z z' ∧
      (∀ t, z' (F.𝒜.𝔇.utT l t) = u' t) ∧ Good F.𝒜.𝒦 V (RingHom.ker z') δ
end

namespace T
def WStepP : Prop := ∀ {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m} {U : Ultrafilter ℕ}
  (ex : Fin k → ℕ) (Q : ℕ → TaylorWilesPrimes q) (Dn : ℕ → Set G) {A' : CompleteNoetherianLocalAlgebra E} {Δ Tp : Type} [Monoid Δ] [One Tp]
  (F : FixedWeightSetting E m q k D U A'.R Δ Tp) (r δ : ℕ) (X : WeightStepData F r) (c₀ : G)
  (hc : ∀ g ∈ Gal D.L, c₀ * g * c₀⁻¹ ∈ Gal D.L) (a : (ℕ → G) → OE E) (ε₀ : ℝ) (a₀ : OPt F.A₀)
  (ξ : OPt F.Z.R) (z : F.𝒜.𝔇.Tr l →+* Ql l),
  (X.W ex Q Dn a₀).Hyp δ c₀ hc a ε₀ → X.PlainStepCompatibility a₀ δ →
  ξ.comp F.Z.f = (X.dg 0).comp X.ιR → F.Near a₀ X.c ξ → F.HeckeGaloisLinkedPlain Dn z (OPt.pt ξ) →
  (∀ t, z (F.𝒜.𝔇.utT l t) = ((X.dg 0 (X.bR t) : OE E) : Ql l)) → Good F.𝒜.𝒦 (X.Vp 0) (RingHom.ker z) δ →
  ∃ (ξ' : OPt F.Z.R) (z' : F.𝒜.𝔇.Tr l →+* Ql l), ξ'.comp F.Z.f = (X.dg 1).comp X.ιR ∧ F.Near a₀ (X.c - F.b) ξ' ∧
    F.HeckeGaloisLinkedPlain Dn z' (OPt.pt ξ') ∧ (∀ t, z' (F.𝒜.𝔇.utT l t) = ((X.dg 1 (X.bR t) : OE E) : Ql l)) ∧
    Good F.𝒜.𝒦 (X.Vp 1) (RingHom.ker z') δ

def P2C : Prop := ∀ {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m} {U : Ultrafilter ℕ}
  (ex : Fin k → ℕ) (Q : ℕ → TaylorWilesPrimes q) (Dn : ℕ → Set G) {A' : CompleteNoetherianLocalAlgebra E} {Δ Tp : Type} [Monoid Δ] [One Tp]
  (F : FixedWeightSetting E m q k D U A'.R Δ Tp) (r δ Ks : ℕ) (X : Fin (Ks + 1) → WeightStepData F r)
  (Sw : Fin (Ks + 1) → (Tp → Ql l) → (Tp → Ql l) → Prop) (c₀ : G)
  (hc : ∀ g ∈ Gal D.L, c₀ * g * c₀⁻¹ ∈ Gal D.L) (a : (ℕ → G) → OE E) (ε₀ : ℝ) (a₀ a₁ : OPt F.A₀)
  (Js Je : Ideal D.R₀.R) (cs ce d : ℕ) (gs ge : F.𝒜.𝔇.Tr l) (zs : F.𝒜.𝔇.Tr l →+* Ql l) (ξs ξR : OPt F.Z.R),
  (F.upd ((X 0).Vp 0) Js cs d gs).Ok ex Q Dn δ c₀ a ε₀ →
  (F.upd ((X 0).Vp 0) Js cs d gs).At ex Q Dn c₀ hc a ε₀ zs ξs a₀ →
  Chain F.ϖ cs F.N Js d (F.jΛ.comp (F.xΛ.comp F.Z.f)) (ξs.comp F.Z.f, a₀) (((X 0).dg 0).comp (X 0).ιR, a₀) →
  Good F.𝒜.𝒦 ((X 0).Vp 0) (RingHom.ker zs) δ → (X 0).c ≤ cs - F.b →
  (∀ (ξ : OPt F.Z.R) (z : F.𝒜.𝔇.Tr l →+* Ql l), ξ.comp F.Z.f = ((X 0).dg 0).comp (X 0).ιR → F.Near a₀ (X 0).c ξ →
    F.HeckeGaloisLinkedPlain Dn z (OPt.pt ξ) → Good F.𝒜.𝒦 ((X 0).Vp 0) (RingHom.ker z) δ →
    Relation.ReflTransGen (Sw 0) (fun t => z (F.𝒜.𝔇.utT l t)) fun t => (((X 0).dg 0 ((X 0).bR t) : OE E) : Ql l)) →
  (∀ s, ((X s).W ex Q Dn a₀).Hyp δ c₀ hc a ε₀ ∧ (X s).PlainStepCompatibility a₀ δ ∧ F.MovesPreserveGood ((X s).Vp 0) (Sw s) δ) →
  (∀ s : Fin Ks, ((X s.castSucc).dg 1).comp (X s.castSucc).ιR = ((X s.succ).dg 0).comp (X s.succ).ιR ∧
    (X s.castSucc).Vp 1 = (X s.succ).Vp 0 ∧ (X s.succ).c ≤ (X s.castSucc).c - F.b ∧
    Relation.ReflTransGen (Sw s.succ) (fun t => (((X s.castSucc).dg 1 ((X s.castSucc).bR t) : OE E) : Ql l))
      fun t => (((X s.succ).dg 0 ((X s.succ).bR t) : OE E) : Ql l)) →
  (F.upd ((X (Fin.last Ks)).Vp 1) Je ce d ge).Ok ex Q Dn δ c₀ a ε₀ → ce ≤ (X (Fin.last Ks)).c - F.b →
  (∀ (ξ : OPt F.Z.R) (z : F.𝒜.𝔇.Tr l →+* Ql l),
    ξ.comp F.Z.f = ((X (Fin.last Ks)).dg 1).comp (X (Fin.last Ks)).ιR → F.Near a₀ ce ξ → F.HeckeGaloisLinkedPlain Dn z (OPt.pt ξ) →
    (∀ t, z (F.𝒜.𝔇.utT l t) = (((X (Fin.last Ks)).dg 1 ((X (Fin.last Ks)).bR t) : OE E) : Ql l)) →
    F.𝒜.𝒦.Sup (RingHom.ker z) ((X (Fin.last Ks)).Vp 1) →
    (F.upd ((X (Fin.last Ks)).Vp 1) Je ce d ge).At ex Q Dn c₀ hc a ε₀ z ξ a₀) →
  F.Near a₁ ce ξR →
  Chain F.ϖ ce F.N Je d (F.jΛ.comp (F.xΛ.comp F.Z.f))
    (((X (Fin.last Ks)).dg 1).comp (X (Fin.last Ks)).ιR, a₀) (ξR.comp F.Z.f, a₁) →
  ∃ (P : Ideal (F.𝒜.𝔇.Tr l)) (_ : P.IsPrime) (zR : F.𝒜.𝔇.Tr l →+* Ql l),
    F.𝒜.𝒦.Sup P ((X (Fin.last Ks)).Vp 1) ∧ ge ∉ P ∧ P ≤ RingHom.ker zR ∧ F.HeckeGaloisLinkedPlain Dn zR (OPt.pt ξR)
end T
end ChangeOfWeight
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation

noncomputable section
namespace ChangeOfWeight
namespace T
end T

namespace T
def PrimeToPHeckeImage {A Δ Tp : Type} [CommRing A] [Monoid Δ] [One Tp] {U : Ultrafilter ℕ} (𝔇 : PatchedFunctor A Δ Tp U) (p : ℕ) :
    Set (𝔇.Tr p) :=
  {f | ∃ g : ∀ n, 𝔇.H n, (∀ n, g n ∈ 𝔇.H0 n) ∧ f = algebraMap (∀ n, 𝔇.H n) (𝔇.Tr p) g}
def AdjacentRelabellingPlainFunctor : Prop := ∀ (A Δ Tp : Type) [CommRing A] [Monoid Δ] [One Tp] (U : Ultrafilter ℕ) (𝔇 : PatchedFunctor A Δ Tp U)
  (p m : ℕ) [Fact p.Prime] (𝒦 : DeltaFunctor (𝔇.Tr p) (ProfiniteCoefficientModule A Δ)) (expT : (Fin m → ℕ) → Tp) (V : ProfiniteCoefficientModule A Δ)
  (Mo : Submonoid 𝔇.Gp) (ρ : Mo →* Module.End A V.X) (nv : Tp → A)
  (z : 𝔇.Tr p →+* Ql p) (θ : Fin m → Ql p) (w : Equiv.Perm (Fin m)) (i : Fin m) (hi : (i : ℕ) + 1 < m) (δ : ℕ)
  (K Gp' : Type) [Field K] [Group Gp'] (L : EichlerShimuraIwahori.IwahoriHeckeStatements.DiscretelyValuedFieldData K) (IwG' : Subgroup Gp')
  (ι : 𝔇.Gp ≃* (GL (Fin m) K × Gp')),
  𝔇.IwG.map ι.toMonoidHom = (EichlerShimuraIwahori.IwahoriHeckeStatements.iwahoriSubgroup L m).prod IwG' → (∃ f, 0 < f ∧ L.q = p ^ f) →
  (∀ e, Antitone e → ∀ g : 𝔇.Gp, (∃ δ', 𝔇.cls δ' = expT e ∧ 𝔇.emb δ' = g) ↔
    ∃ a ∈ EichlerShimuraIwahori.IwahoriHeckeStatements.iwahoriSubgroup L m, ∃ b ∈ EichlerShimuraIwahori.IwahoriHeckeStatements.iwahoriSubgroup L m,
      (ι g).1 = a * EichlerShimuraIwahori.IwahoriHeckeStatements.diagonalUnitGL m (fun j => L.ϖ ^ e j) * b ∧ (ι g).2 ∈ IwG') →
  (∀ g : 𝔇.Gp, EichlerShimuraIwahori.IwahoriHeckeStatements.hasIntegralEntries₂ L m ((ι g).1 : Matrix (Fin m) (Fin m) K) → (ι g).2 ∈ IwG' → g ∈ Mo) →
  (∀ δ', ∃ h : 𝔇.emb δ' ∈ Mo, ρ ⟨_, h⟩ = nv (𝔇.cls δ') • V.act δ') → nv 1 = 1 →
  (∀ t, ∃ N : ℕ, nv t ∣ (p : A) ^ N) →
  (∃ (c : A) (N : ℕ), c ∣ (p : A) ^ N ∧ ∀ g : Mo, ι g = (EichlerShimuraIwahori.IwahoriHeckeStatements.diagonalUnitGL m (fun _ => L.ϖ), 1) → ∀ v, ρ g v = c • v) →
  (∀ (g : Mo) k, ∀ v ∈ V.F k, ρ g v ∈ V.F k) →
  Function.Injective 𝔇.emb → (∀ k δ' k', 𝔇.cls k = 1 → 𝔇.cls k' = 1 → 𝔇.cls (k * δ' * k') = 𝔇.cls δ') →
  (∀ t, {x : 𝔇.Gp ⧸ 𝔇.IwG | ∃ δ', 𝔇.cls δ' = t ∧ ((𝔇.emb δ' : 𝔇.Gp) : 𝔇.Gp ⧸ 𝔇.IwG) = x}.Finite) →
  (∀ f : 𝔇.Tr p, ∃ g ∈ Subring.closure (PrimeToPHeckeImage 𝔇 p ∪ Set.range (𝔇.utT p)), ∃ N : ℕ,
    ∀ j (v : 𝒦.K j V), (((p : ℕ) : 𝔇.Tr p) ^ N * f) • v = g • v) →
  (∀ j (v : 𝒦.K j V), 𝔇.utT p 1 • v = v) →
  (∀ j, IsFiniteAfterInvertingP (𝔇.alg p) p (𝒦.K j V)) →
  (∀ t, ∃ e, Antitone e ∧ ∃ t', (∀ j (v : 𝒦.K j V), (𝔇.utT p t - 𝔇.utT p (expT e) * 𝔇.utT p t') • v = 0) ∧
    ∀ δ', 𝔇.cls δ' = t' → (ι (𝔇.emb δ')).1 ∈ EichlerShimuraIwahori.IwahoriHeckeStatements.iwahoriSubgroup L m) →
  (∀ (M : ProfiniteCoefficientModule A Δ) j, Nonempty (𝒦.K j M ≃ₗ[𝔇.Tr p]
      LocalizedModule (Submonoid.powers ((p : ℕ) : ∀ n, 𝔇.H n)) (Pk.PlainCohomologyLimit 𝔇 M j))) →
  (∀ e, Antitone e → z (𝔇.alg p (nv (expT e)) * 𝔇.utT p (expT e)) =
    (∏ j : Fin m, ((L.q : Ql p)⁻¹) ^ ((j : ℕ) * e j)) * ∏ j, θ (w j) ^ e j) →
  θ (w i) ≠ θ (w ⟨i + 1, hi⟩) ∧ θ (w i) ≠ (L.q : Ql p) * θ (w ⟨i + 1, hi⟩) ∧
    θ (w ⟨i + 1, hi⟩) ≠ (L.q : Ql p) * θ (w i) →
  Good 𝒦 V (RingHom.ker z) δ →
  ∃ z' : 𝔇.Tr p →+* Ql p, (∀ f ∈ PrimeToPHeckeImage 𝔇 p, z' f = z f) ∧
    (∀ t', (∀ δ', 𝔇.cls δ' = t' → (ι (𝔇.emb δ')).1 ∈ EichlerShimuraIwahori.IwahoriHeckeStatements.iwahoriSubgroup L m) → z' (𝔇.utT p t') = z (𝔇.utT p t')) ∧
    (∀ e, Antitone e → z' (𝔇.alg p (nv (expT e)) * 𝔇.utT p (expT e)) =
      (∏ j : Fin m, ((L.q : Ql p)⁻¹) ^ ((j : ℕ) * e j)) * ∏ j, θ ((w * Equiv.swap i ⟨i + 1, hi⟩) j) ^ e j) ∧
    Good 𝒦 V (RingHom.ker z') δ
def PlainCone : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (A' : CompleteNoetherianLocalAlgebra E) (Δ Tp : Type) [Monoid Δ] [One Tp]
  (U : Ultrafilter ℕ) (𝔇 : PatchedFunctor A'.R Δ Tp U) (𝒦₀ 𝒦 : DeltaFunctor (𝔇.Tr l) (ProfiniteCoefficientModule A'.R Δ)) (t : Tp) (u₀ yA : A'.R)
  (Vy V₀ : ProfiniteCoefficientModule A'.R Δ) (δ : ℕ) (A₀ : Subring A'.R) (B : ∀ n, Subring (𝔇.H n)) (eV : Vy.X ≃+ (ℕ → V₀.X)),
  FiniteDimensional ℚ_[l] E →
  (∀ (M : ProfiniteCoefficientModule A'.R Δ) j, Nonempty (𝒦₀.K j M ≃ₗ[𝔇.Tr l]
      LocalizedModule (Submonoid.powers ((l : ℕ) : ∀ n, 𝔇.H n)) (Pk.PlainCohomologyLimit 𝔇 M j))) →
  (∀ (M : ProfiniteCoefficientModule A'.R Δ) j, Nonempty (𝒦.K j M ≃ₗ[𝔇.Tr l]
      LocalizedModule (Submonoid.powers ((l : ℕ) : ∀ n, 𝔇.H n)) (Pk.FiniteSlopeCohomologyLimit 𝔇 t (u₀ * (1 + yA)) M j))) →
  ProfiniteCoefficientModule.IsCokernelOfSmul yA Vy V₀ →
  (∀ v : V₀.X, yA • v = 0) → (∀ δ' v, eV (Vy.act δ' v) = fun m => V₀.act δ' (eV v m)) →
  (∀ c ∈ A₀, ∀ v, eV (c • v) = fun m => c • eV v m) →
  (∀ v m, eV (yA • v) m = if m = 0 then 0 else eV v (m - 1)) →
  (∀ i, ∃ k, ∀ v ∈ Vy.F k, ∀ m < i, eV v m ∈ V₀.F i) →
  (∀ i, ∃ k, ∀ v, (∀ m < k, eV v m ∈ V₀.F k) → v ∈ Vy.F i) →
  u₀ ∈ A₀ → (∀ a : A'.R, ∃ b ∈ A₀, ∃ c : A'.R, a = b + yA * c) →
  (∀ n, ∀ c ∈ A₀, 𝔇.s n c ∈ B n) → (∀ n, B n ≤ 𝔇.H0 n) →
  (∀ n, Algebra.adjoin (B n) (insert (𝔇.s n yA) (Set.range (𝔇.ut n))) = ⊤) →
  (∀ n (a b : FiniteCoefficientModule A'.R Δ) (k : ℕ) (e : b.X ≃+ (Fin k → a.X)), (∀ v : a.X, yA • v = 0) →
      (∀ δ' v, e (b.act δ' v) = fun i => a.act δ' (e v i)) → (∀ c ∈ A₀, ∀ v, e (c • v) = fun i => c • e v i) →
      (∀ v i, e (yA • v) i = if h : (i : ℕ) = 0 then 0 else e v ⟨i - 1, by omega⟩) →
      (𝔇.I ^ 𝔇.κ n • ⊤ : Submodule A'.R b.X) = ⊥ → (𝔇.I ^ 𝔇.κ n • ⊤ : Submodule A'.R a.X) = ⊥ →
      ∃ Ew : ∀ j, (𝔇.D n b).X j ≃+ (Fin k → (𝔇.D n a).X j),
        (∀ j v, Ew (j + 1) ((𝔇.D n b).d j v) = fun i => (𝔇.D n a).d j (Ew j v i)) ∧
        (∀ j (h : 𝔇.H n), h ∈ B n ∨ h ∈ Set.range (𝔇.ut n) → ∀ v, Ew j (h • v) = fun i => h • Ew j v i) ∧
        ∀ j v i, Ew j (𝔇.s n yA • v) i = if h : (i : ℕ) = 0 then 0 else Ew j v ⟨i - 1, by omega⟩) →
  (∀ o : OE E, algebraMap (OE E) A'.R o ∈ A₀) →
  (∀ j, ∃ (s : Finset (Pk.PlainCohomologyLimit 𝔇 V₀ j)) (c : ℕ), ∀ x : Pk.PlainCohomologyLimit 𝔇 V₀ j, ∃ coef : Pk.PlainCohomologyLimit 𝔇 V₀ j → A'.R,
    (((l : ℕ) : ∀ n, 𝔇.H n) ^ c) • x = ∑ y ∈ s, (RingHom.pi fun n => 𝔇.s n) (coef y) • y) →
  IsUnit (𝔇.alg l u₀) →
  (∀ (z : 𝔇.Tr l →+* Ql l), (∀ o : OE E, z (𝔇.alg l (algebraMap (OE E) A'.R o)) = (o : Ql l)) →
    z (𝔇.alg l yA) = 0 → ‖z (𝔇.utT l t) / z (𝔇.alg l u₀) - 1‖ < 1 → Good 𝒦₀ V₀ (RingHom.ker z) δ →
    ∃ z' : 𝔇.Tr l →+* Ql l,
      (∀ g : ∀ n, 𝔇.H n, (∀ n, g n ∈ B n) → z' (algebraMap _ (𝔇.Tr l) g) = z (algebraMap _ (𝔇.Tr l) g)) ∧
      (∀ a ∈ A₀, z' (𝔇.alg l a) = z (𝔇.alg l a)) ∧ (∀ o : OE E, z' (𝔇.alg l (algebraMap (OE E) A'.R o)) = (o : Ql l)) ∧
      (∀ t', z' (𝔇.utT l t') = z (𝔇.utT l t')) ∧ z' (𝔇.alg l yA) = z (𝔇.utT l t) / z (𝔇.alg l u₀) - 1 ∧
      Good 𝒦 Vy (RingHom.ker z') δ) ∧
  ∀ (z' : 𝔇.Tr l →+* Ql l), (∃ (P' : Ideal (𝔇.Tr l)) (_ : P'.IsPrime), P' ≤ RingHom.ker z' ∧ 𝒦.Sup P' Vy) →
    ∃ z : 𝔇.Tr l →+* Ql l, z (𝔇.alg l yA) = 0 ∧
      (∀ g : ∀ n, 𝔇.H n, (∀ n, g n ∈ B n) → z (algebraMap _ (𝔇.Tr l) g) = z' (algebraMap _ (𝔇.Tr l) g)) ∧
      (∀ a ∈ A₀, z (𝔇.alg l a) = z' (𝔇.alg l a)) ∧ (∀ t', z (𝔇.utT l t') = z' (𝔇.utT l t')) ∧
      (Good 𝒦 Vy (RingHom.ker z') δ → Good 𝒦₀ V₀ (RingHom.ker z) δ) ∧
      ∀ (P' : Ideal (𝔇.Tr l)) (_ : P'.IsPrime), P' ≤ RingHom.ker z' → 𝒦.Sup P' Vy →
        ∃ (P : Ideal (𝔇.Tr l)) (_ : P.IsPrime), P ≤ RingHom.ker z ∧ 𝒦₀.Sup P V₀ ∧
          ringKrullDim (𝔇.Tr l ⧸ P') ≤ ringKrullDim (𝔇.Tr l ⧸ P)
end T
end ChangeOfWeight
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements

noncomputable section
namespace ChangeOfWeight
namespace T
def FibOf : Prop := ∀ {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m} {U : Ultrafilter ℕ}
  (ex : Fin k → ℕ) (Q : ℕ → TaylorWilesPrimes q) (Dn : ℕ → Set G) {A' : CompleteNoetherianLocalAlgebra E} {Δ Tp : Type} [Monoid Δ] [One Tp]
  (F : FixedWeightSetting E m q k D U A'.R Δ Tp) (r δ d : ℕ) (X : WeightStepData F r) (c₀ : G)
  (hc : ∀ g ∈ Gal D.L, c₀ * g * c₀⁻¹ ∈ Gal D.L) (a : (ℕ → G) → OE E) (ε₀ : ℝ) (a₀ : OPt F.A₀)
  (J' : Fin 2 → Ideal D.R₀.R) (gF : Fin 2 → F.𝒜.𝔇.Tr l),
  X.g'.comp F.Z.f = X.f'.comp X.ιR → X.xΛ.comp X.g' = F.xΛ → (∀ x, X.aE (F.sA x) = X.g' (F.sZ x)) →
  (∀ (s : Fin 2) j, Nonempty (X.𝒦.K j (if s = 0 then X.L.V₀ else X.L.V₁) ≃ₗ[F.𝒜.𝔇.Tr l] X.𝒦.K j (X.Vy s))) →
  (∀ (s : Fin 2) (z' : F.𝒜.𝔇.Tr l →+* Ql l) (P' : Ideal (F.𝒜.𝔇.Tr l)) (_ : P'.IsPrime), P' ≤ RingHom.ker z' →
    X.𝒦.Sup P' (X.Vy s) → ∃ (z : F.𝒜.𝔇.Tr l →+* Ql l) (P : Ideal (F.𝒜.𝔇.Tr l)) (_ : P.IsPrime), F.HeckeValuesAgree z' z ∧
      (∀ t, z (F.𝒜.𝔇.utT l t) = z' (F.𝒜.𝔇.utT l t)) ∧ P ≤ RingHom.ker z ∧ F.𝒜.𝒦.Sup P (X.Vp s) ∧
      ringKrullDim (F.𝒜.𝔇.Tr l ⧸ P') ≤ ringKrullDim (F.𝒜.𝔇.Tr l ⧸ P)) →
  (∀ s, (F.upd (X.Vp s) (J' s) (X.c - F.b) d (gF s)).Ok ex Q Dn δ c₀ a ε₀) →
  (∀ (s : Fin 2) (ξ : OPt F.Z.R) (z : F.𝒜.𝔇.Tr l →+* Ql l), ξ.comp F.Z.f = (X.dg s).comp X.ιR →
    F.Near a₀ (X.c - F.b) ξ → F.HeckeGaloisLinkedPlain Dn z (OPt.pt ξ) →
    (∀ t, z (F.𝒜.𝔇.utT l t) = ((X.dg s (X.bR t) : OE E) : Ql l)) → F.𝒜.𝒦.Sup (RingHom.ker z) (X.Vp s) →
    (F.upd (X.Vp s) (J' s) (X.c - F.b) d (gF s)).At ex Q Dn c₀ hc a ε₀ z ξ a₀) →
  ∀ (s : Fin 2) (c' : ℕ) (z : F.𝒜.𝔇.Tr l →+* Ql l) (ξ : OPt X.𝓔), X.c - F.b ≤ c' → ξ ∈ (X.W ex Q Dn a₀).DiagonalGaloisPoints s c' →
    (X.W ex Q Dn a₀).HeckeGaloisLinked z (OPt.pt ξ) → ∀ (P : Ideal (F.𝒜.𝔇.Tr l)) (_ : P.IsPrime), P ≤ RingHom.ker z →
    X.𝒦.Sup P (if s = 0 then X.L.V₀ else X.L.V₁) → ringKrullDim (F.𝒜.𝔇.Tr l ⧸ P) ≤ (δ : WithBot ℕ∞)
end T
end ChangeOfWeight
end
end
section

open scoped Classical Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements

noncomputable section
namespace ChangeOfWeight
namespace T
def UniformRigidity : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (δ₀ : ℝ), 0 < m → 0 < δ₀ → ∃ ε > (0 : ℝ), ε < 1 ∧
  ∀ (E : Cf l) (pol : Prop) (Δ : Type) [Group Δ] (θ : Δ →* Δ) (a : Δ → OE E) (s : Δ → BlockMatrix₃ m (OE E))
    (sc : BlockMatrix₃ m (OE E)), FiniteDimensional ℚ_[l] E → GRep pol θ a s sc →
    (∃ γ : Fin m × Fin m → Δ, δ₀ ≤ ‖(((Matrix.of fun i j =>
      ((s (γ i)).toBlocks₁₁ * (s (γ j)).toBlocks₁₁).trace).det : OE E) : Ql l)‖) →
    RigAt pol θ a s sc ε
def DeepOf : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (δ₀ : ℝ), 0 < m → 0 < δ₀ → ∃ ε₁ > (0 : ℝ), ε₁ < 1 ∧
  ∀ (ε : ℝ) (E : Cf l) (q k : ℕ) (D : GlobalLiftingData l E m) (U : Ultrafilter ℕ) (Z : PatchedRingCoordinates D q k) (c₀ : G)
    (hc : ∀ g ∈ Gal D.L, c₀ * g * c₀⁻¹ ∈ Gal D.L) (a : (ℕ → G) → OE E) (L₁ : Fld) (ξs ξ : OPt Z.R),
    0 < ε → ε ≤ ε₁ → D.Ok → Z.A U → Gal D.L ≤ Gal D.F → c₀ ∈ Gal D.F → c₀ ∉ Gal D.L → c₀ * c₀ = 1 →
    (D.pol → D.a c₀ = 1) → (∀ γ, IsUltrafilterLimit U (fun n => D.a (γ n)) (a γ)) →
    (∀ γ, IsSequenceInSubgroup (Gal D.F) γ → ∀ i j, IsUltrafilterLimit U (fun n => D.R' (γ n) i j) (ξs (Z.r γ i j))) →
    (∃ g : Fin m × Fin m → G, (∀ i, g i ∈ Gal L₁ ∧ g i ∈ Gal D.L) ∧ δ₀ ≤ ‖(((Matrix.of fun i j =>
      ((D.R' (g i)).toBlocks₁₁ * (D.R' (g j)).toBlocks₁₁).trace).det : OE E) : Ql l)‖) →
    (∃ h ∈ Gal D.L, ∃ t : Fin m → OE E, (D.R' h).toBlocks₁₁.charpoly = ∏ i, (Polynomial.X - Polynomial.C (t i)) ∧
      ∀ i j, i ≠ j → δ₀ ≤ ‖((t i - t j : OE E) : Ql l)‖) →
    (∀ x, ‖((ξ x - ξs x : OE E) : Ql l)‖ ≤ ε) →
    RigAt D.pol (thC D c₀ hc) (fun γ => a γ.1) (tP Z ξ) (valueAtConstant Z c₀ ξ) ε ∧
    Spans (fun γ : GaloisSequenceSubgroup₂ D => (tP Z ξ γ).toBlocks₁₁) ∧ HasRegularElement (fun γ : GaloisSequenceSubgroup₂ D => (tP Z ξ γ).toBlocks₁₁) ∧
    (∀ γ, IsSequenceInSubgroup (Gal D.F) γ → ∀ i j (s' : OE E), IsUltrafilterLimit U (fun n => D.R' (γ n) i j) s' →
      ‖((ξ (Z.r γ i j) : OE E) : Ql l) - s'‖ ≤ ε) ∧ SpansOn Z L₁ ξ
def ExtOf : Prop := ∀ {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m} {U : Ultrafilter ℕ} {A' : CompleteNoetherianLocalAlgebra E}
  {Δ Tp : Type} [Monoid Δ] [One Tp] (F : FixedWeightSetting E m q k D U A'.R Δ Tp) (r c dT : ℕ) (σ : Fin r → A'.R) (yA : A'.R)
  (Rt : CompleteNoetherianLocalAlgebra E) (ιR : D.R₀.R →ₐ[OE E] Rt.R) (σR : Fin r → Rt.R) (yR : Rt.R) (J₁ : Ideal Rt.R) (dg : Fin 2 → OPt Rt)
  (d₀ : OPt Rt) (a₀ : OPt F.A₀), FiniteDimensional ℚ_[l] E → c ≤ F.N →
  (∃ Λ' : CompleteNoetherianLocalAlgebra E, Nonempty (F.Λ ≃ₐ[OE E] Λ'.R)) →
  QuasiProjectiveRepresenting F.Λ (DerivationsAlong (F.Z.f : D.R₀.R →+* F.Z.R.R) (F.xΛ : F.Z.R.R →+* F.Λ)) (algebraMap _ F.Λ F.ϖ ^ F.b) F.G₀ →
  (∀ (B : CompleteNoetherianLocalAlgebra E) (φ : F.S.R →ₐ[OE E] B.R) (σv : Fin r → B.R) (yv : B.R),
    (∀ i, σv i ∈ IsLocalRing.maximalIdeal B.R) → yv ∈ IsLocalRing.maximalIdeal B.R →
    ∃ ψ : A'.R →ₐ[OE E] B.R, ψ.comp F.sA = φ ∧ (∀ i, ψ (σ i) = σv i) ∧ ψ yA = yv) →
  (∀ i, σR i ∈ IsLocalRing.maximalIdeal Rt.R) → yR ∈ IsLocalRing.maximalIdeal Rt.R →
  F.xΛ.comp F.Z.f = (Algebra.ofId (OE E) F.Λ).comp (d₀.comp ιR) → TanLe J₁ (dT + r) (dg 0) →
  (∃ (B : CompleteNoetherianLocalAlgebra E) (φ : Rt.R →ₐ[OE E] B.R) (b b' : OPt B), IsDomain B.R ∧ (l : B.R) ≠ 0 ∧ J₁ ≤ RingHom.ker φ ∧
    (∀ x, φ x - algebraMap (OE E) B.R (d₀ x) ∈ spanAlgebraMapPow F.ϖ c B.R) ∧ b.comp φ = dg 0 ∧ b'.comp φ = dg 1) →
  ∃ (𝓔 : CompleteNoetherianLocalAlgebra E) (f' : Rt.R →ₐ[OE E] 𝓔.R) (g' : F.Z.R.R →ₐ[OE E] 𝓔.R) (aE : A'.R →ₐ[OE E] 𝓔.R)
    (xE : 𝓔.R →ₐ[OE E] F.Λ), g'.comp F.Z.f = f'.comp ιR ∧
    (∀ (B : CompleteNoetherianLocalAlgebra E) (u : F.Z.R.R →ₐ[OE E] B.R) (v : Rt.R →ₐ[OE E] B.R), u.comp F.Z.f = v.comp ιR →
      ∃! w : 𝓔.R →ₐ[OE E] B.R, w.comp g' = u ∧ w.comp f' = v) ∧
    QuasiProjectiveRepresenting F.Λ (DerivationsAlong (f' : Rt.R →+* 𝓔.R) (xE : 𝓔.R →+* F.Λ)) (algebraMap _ F.Λ F.ϖ ^ F.b) F.G₀ ∧
    (∀ x, aE (F.sA x) = g' (F.sZ x)) ∧ (∀ i, aE (σ i) = f' (σR i)) ∧ aE yA = f' yR ∧ xE.comp g' = F.xΛ ∧
    (∀ x a', Ideal.Quotient.mk _ a' = F.jΛ (xE (f' x)) → dg 0 x - a₀ a' ∈ spanAlgebraMapPow F.ϖ c (OE E)) ∧
    Chain F.ϖ c F.N J₁ (dT + r) (F.jΛ.comp (xE.comp f')) (dg 0, a₀) (dg 1, a₀)
end T
end ChangeOfWeight
end
end
section

open scoped Classical Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements

noncomputable section
namespace ChangeOfWeight
namespace T
def ExtOf2 : Prop := ∀ {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m} {U : Ultrafilter ℕ} {A' : CompleteNoetherianLocalAlgebra E}
  {Δ Tp : Type} [Monoid Δ] [One Tp] (F : FixedWeightSetting E m q k D U A'.R Δ Tp) (r c dT : ℕ) (σ : Fin r → A'.R) (yA : A'.R)
  (Rt : CompleteNoetherianLocalAlgebra E) (ιR : D.R₀.R →ₐ[OE E] Rt.R) (σR : Fin r → Rt.R) (yR : Rt.R) (J₁ : Ideal Rt.R) (dg : Fin 2 → OPt Rt)
  (d₀ : OPt Rt) (a₀ : OPt F.A₀) (vΛ : Rt.R →ₐ[OE E] F.Λ), FiniteDimensional ℚ_[l] E → c ≤ F.N →
  (∃ Λ' : CompleteNoetherianLocalAlgebra E, Nonempty (F.Λ ≃ₐ[OE E] Λ'.R)) →
  QuasiProjectiveRepresenting F.Λ (DerivationsAlong (F.Z.f : D.R₀.R →+* F.Z.R.R) (F.xΛ : F.Z.R.R →+* F.Λ)) (algebraMap _ F.Λ F.ϖ ^ F.b) F.G₀ →
  (∀ (B : CompleteNoetherianLocalAlgebra E) (φ : F.S.R →ₐ[OE E] B.R) (σv : Fin r → B.R) (yv : B.R),
    (∀ i, σv i ∈ IsLocalRing.maximalIdeal B.R) → yv ∈ IsLocalRing.maximalIdeal B.R →
    ∃ ψ : A'.R →ₐ[OE E] B.R, ψ.comp F.sA = φ ∧ (∀ i, ψ (σ i) = σv i) ∧ ψ yA = yv) →
  (∀ i, σR i ∈ IsLocalRing.maximalIdeal Rt.R) → yR ∈ IsLocalRing.maximalIdeal Rt.R →
  vΛ.comp ιR = F.xΛ.comp F.Z.f →
  (∀ x a', Ideal.Quotient.mk _ a' = F.jΛ (vΛ x) → d₀ x - a₀ a' ∈ spanAlgebraMapPow F.ϖ c (OE E)) → TanLe J₁ (dT + r) (dg 0) →
  (∃ (B : CompleteNoetherianLocalAlgebra E) (φ : Rt.R →ₐ[OE E] B.R) (b b' : OPt B), IsDomain B.R ∧ (l : B.R) ≠ 0 ∧ J₁ ≤ RingHom.ker φ ∧
    (∀ x, φ x - algebraMap (OE E) B.R (d₀ x) ∈ spanAlgebraMapPow F.ϖ c B.R) ∧ b.comp φ = dg 0 ∧ b'.comp φ = dg 1) →
  ∃ (𝓔 : CompleteNoetherianLocalAlgebra E) (f' : Rt.R →ₐ[OE E] 𝓔.R) (g' : F.Z.R.R →ₐ[OE E] 𝓔.R) (aE : A'.R →ₐ[OE E] 𝓔.R)
    (xE : 𝓔.R →ₐ[OE E] F.Λ), g'.comp F.Z.f = f'.comp ιR ∧
    (∀ (B : CompleteNoetherianLocalAlgebra E) (u : F.Z.R.R →ₐ[OE E] B.R) (v : Rt.R →ₐ[OE E] B.R), u.comp F.Z.f = v.comp ιR →
      ∃! w : 𝓔.R →ₐ[OE E] B.R, w.comp g' = u ∧ w.comp f' = v) ∧
    QuasiProjectiveRepresenting F.Λ (DerivationsAlong (f' : Rt.R →+* 𝓔.R) (xE : 𝓔.R →+* F.Λ)) (algebraMap _ F.Λ F.ϖ ^ F.b) F.G₀ ∧
    (∀ x, aE (F.sA x) = g' (F.sZ x)) ∧ (∀ i, aE (σ i) = f' (σR i)) ∧ aE yA = f' yR ∧ xE.comp g' = F.xΛ ∧
    (∀ x a', Ideal.Quotient.mk _ a' = F.jΛ (xE (f' x)) → dg 0 x - a₀ a' ∈ spanAlgebraMapPow F.ϖ c (OE E)) ∧
    Chain F.ϖ c F.N J₁ (dT + r) (F.jΛ.comp (xE.comp f')) (dg 0, a₀) (dg 1, a₀)
end T
end ChangeOfWeight
end
end
