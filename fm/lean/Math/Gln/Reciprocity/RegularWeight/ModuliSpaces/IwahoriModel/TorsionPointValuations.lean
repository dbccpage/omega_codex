import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModel.Defs
import Gln.Functoriality.SmallRank.ModuliSpaces.ShimuraIntegralModels.SplitPlaces
import Gln.Reciprocity.RegularWeight.Adeles.UnitaryGroup.Rank
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModel.IwahoriMatrices
import Gln.Functoriality.SmallRank.EtaleCohomology.ShimuraTower.SmoothProjectiveBaseChange
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModel.GenericFibre
import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.ShimuraVariety
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModel.IntegralPointUniqueness
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModel.DegreeIdentity
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace IwahoriModel.IwahoriLevelModel₂
open UnitaryShimuraModels UnitaryShimuraModels.AbS

def PolyDer : Prop := ∀ (R : Type) [CommRing R] (s : Multiset R), (0 : R) ∈ s →
  ((s.map fun a => Polynomial.X - Polynomial.C a).prod.derivative).eval 0 = ((s.erase 0).map fun a => -a).prod

def OmegaMono : Prop := ∀ (R : Type) [CommRing R] (f : Polynomial R) (hm : f.Monic) (h0 : f.eval 0 = 0),
  letI : Algebra (AdjoinRoot f) R := (AdjoinRoot.lift (RingHom.id R) 0 (by simpa [Polynomial.coeff_zero_eq_eval_zero] using h0)).toAlgebra
  Nonempty (TensorProduct (AdjoinRoot f) R (KaehlerDifferential R (AdjoinRoot f)) ≃ₗ[R]
    (R ⧸ Ideal.span {f.derivative.eval 0}))

structure IsNormalisedRealValuation (c : Ctx) (ν : c.Ω → ℝ) : Prop where
  mul : ∀ a b, a ≠ 0 → b ≠ 0 → ν (a * b) = ν a + ν b
  int : ∀ a, a ≠ 0 → (0 ≤ ν a ↔ a ∈ c.𝒪)
  nrm : ∀ (a : 𝓞 c.k) (n : ℤ), Valued.v (integersToCompletion c.w a) = WithZero.exp (-n) → ν (c.s a : c.Ω) = n

def Iν (c : Ctx) (ν : c.Ω → ℝ) (r : ℝ) : Ideal c.𝒪 := Ideal.span {a | (a : c.Ω) = 0 ∨ r ≤ ν a}

def IsIntegralExtensionPoint (c : Ctx) {B : c.B} {p : c.P} (M : c.M B p) (y : c.D.V) (z : M.u.X.Pt (spm B.inc)) : Prop :=
  spm c.𝒪.subtype ≫ z.1 = (p.μ.η y).1 ≫ M.gA

def zv (c : Ctx) (ν : c.Ω → ℝ) {B : c.B} {p : c.P} (M : c.M B p) (y : c.D.V) : ℝ :=
  sSup {r : ℝ | 0 ≤ r ∧ ∀ z, IsIntegralExtensionPoint c M y z →
    spm (Ideal.Quotient.mk (Iν c ν r)) ≫ z.1 = spm (Ideal.Quotient.mk (Iν c ν r)) ≫ (0 : M.u.X.Pt (spm B.inc)).1}

def IPtUniq : Prop := ∀ (c : Ctx) (B : c.B) (p : c.P) (M : c.M B p) (y : c.D.V) (z z' : M.u.X.Pt (spm B.inc)),
  IsIntegralExtensionPoint c M y z → IsIntegralExtensionPoint c M y z' → z = z'

def ZeroSectionValuationPos : Prop := ∀ (c : Ctx) (ν : c.Ω → ℝ) (B : c.B) (p : c.P) (M : c.M B p) (y : c.D.V), IsNormalisedRealValuation c ν → y ∉ c.D.Λ →
  BddAbove {r : ℝ | 0 ≤ r ∧ ∀ z, IsIntegralExtensionPoint c M y z →
    spm (Ideal.Quotient.mk (Iν c ν r)) ≫ z.1 = spm (Ideal.Quotient.mk (Iν c ν r)) ≫ (0 : M.u.X.Pt (spm B.inc)).1} ∧
  (0 < zv c ν M y ↔ M.sp y = 0)

def ZeroSectionValuationMono : Prop := ∀ (c : Ctx) (ν : c.Ω → ℝ) (B : c.B) (p p' : c.P) (M : c.M B p) (M' : c.M B p')
  (φ : Hom M.u.X M'.u.X) (y y' : c.D.V), IsNormalisedRealValuation c ν → y' ∉ c.D.Λ →
  (p.μ.η y).1 ≫ M.gA ≫ Hom.m φ = (p'.μ.η y').1 ≫ M'.gA → zv c ν M y ≤ zv c ν M' y'

def LieDetKer : Prop := ∀ (c : Ctx) (ν : c.Ω → ℝ) (B : c.B) (p p' : c.P) (M : c.M B p) (M' : c.M B p')
  (φ : Hom M.u.X M'.u.X) (d : M.u.X.Lie) (d' : M'.u.X.Lie) (Dv : c.D.O →+* Module.End B.O d.V)
  (Dv' : c.D.O →+* Module.End B.O d'.V) (Dφ : d.V →ₗ[B.O] d'.V)
  (e : Module.Basis (Fin c.D.N) B.O (LinearMap.ker (Dv c.D.a - B.s₀ (c.D.τ c.D.a) • (1 : Module.End B.O d.V))))
  (e' : Module.Basis (Fin c.D.N) B.O (LinearMap.ker (Dv' c.D.a - B.s₀ (c.D.τ c.D.a) • (1 : Module.End B.O d'.V))))
  (hmap : ∀ x ∈ LinearMap.ker (Dv c.D.a - B.s₀ (c.D.τ c.D.a) • (1 : Module.End B.O d.V)),
    Dφ x ∈ LinearMap.ker (Dv' c.D.a - B.s₀ (c.D.τ c.D.a) • (1 : Module.End B.O d'.V)))
  (F : Finset (Fin c.D.N → Kw c.w)),
  IsNormalisedRealValuation c ν → (∀ b, Lie.IsDifferentialOf d d (End.h (M.u.i b)) (Dv b)) → (∀ b, Lie.IsDifferentialOf d' d' (End.h (M'.u.i b)) (Dv' b)) →
  Lie.IsDifferentialOf d d' φ Dφ → IsOrderLinearHom M.u.i M'.u.i φ → HasQuasiInverse φ →
  (∀ y ∈ F, ∀ z, IsIntegralExtensionPoint c M (c.l.col y) z → Hom.app φ _ z = 0) →
  (∀ y ∈ F, ∀ y' ∈ F, IntV (y - y') → y = y') →
  (∀ y, (∀ z, IsIntegralExtensionPoint c M (c.l.col y) z → Hom.app φ _ z = 0) → ∃ y' ∈ F, IntV (y - y')) →
  ν (((LinearMap.toMatrix e e' (Dφ.restrict hmap)).det : B.O) : c.Ω) = c.D.N * ∑ y ∈ F, zv c ν M (c.l.col y)

open Crystallinity Crystallinity.ShimuraVarietyDatum in
def ModelExistsWithDegreeData : Prop := ∀ (c : UnitaryAlgebraSetting) (T : UnitarySimilitudeShimura.Tower c.C c.I) (_ : ShimuraTowerIdentification₂ c T) (w : Pl c.k) (l : Loc c.D w)
  (ψ : Spl c.B c.D.N w) (i : Lev c.D) (S : Sh i (sW w)), c.b.IsLoc l ψ → UnitarySimilitudeShimura.SplitE c.E₀ w → IsProj S.f →
  l.Good i → ∃ M : UnitarySimilitudeShimura.Model T c.E₀ (c.b.K i) ψ, Nonempty (TorsionValuationDeterminantData M) ∧ ReductionFrobeniusMatching c.E₀ M ∧ ReductionConnectedLineMatching M

def ModelConjX : Prop := ∀ (k E₀ : Fld) [NumberField k] [IsCMField k] (B : Type) [DivisionRing B] [Algebra k B]
  [StarRing B] [StarModule k B] (N : ℕ) [NeZero N] (C : AdConj k) (I : UnitarySimilitudeShimura.Inf k B N) (T : UnitarySimilitudeShimura.Tower C I)
  (K : Subgroup (UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C)) (w : Pl k) (ψ ψ' : Spl B N w) (h : UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C) (M : UnitarySimilitudeShimura.Model T E₀ K ψ),
  T.sm K → (∀ δ, UnitarySimilitudeShimura.cw ψ' (h * δ * h⁻¹) = UnitarySimilitudeShimura.cw ψ δ) → Nonempty (TorsionValuationDeterminantData M) → ReductionFrobeniusMatching E₀ M → ReductionConnectedLineMatching M →
  ∃ M' : UnitarySimilitudeShimura.Model T E₀ (cj h K) ψ', Nonempty (TorsionValuationDeterminantData M') ∧ ReductionFrobeniusMatching E₀ M' ∧ ReductionConnectedLineMatching M'

def XMatConj : Prop := ∀ (k E₀ : Fld) [NumberField k] [IsCMField k] (B : Type) [DivisionRing B] [Algebra k B]
  [StarRing B] [StarModule k B] (N : ℕ) [NeZero N] (C : AdConj k) (I : UnitarySimilitudeShimura.Inf k B N) (T : UnitarySimilitudeShimura.Tower C I)
  (K : Subgroup (UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C)) (w : Pl k) (ψ ψ' : Spl B N w) (h : UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C) (M : UnitarySimilitudeShimura.Model T E₀ K ψ) (hK : T.sm K)
  (hc : ∀ δ, UnitarySimilitudeShimura.cw ψ (h⁻¹ * δ * h) = UnitarySimilitudeShimura.cw ψ' δ) (hc' : ∀ δ, UnitarySimilitudeShimura.cw ψ' (h * δ * h⁻¹) = UnitarySimilitudeShimura.cw ψ δ),
  ReductionFrobeniusMatching E₀ M → ReductionFrobeniusMatching E₀ (UnitaryShimuraModels.Tw.conjModel₂ M hK hc hc')

def XMatWConj : Prop := ∀ (k E₀ : Fld) [NumberField k] [IsCMField k] (B : Type) [DivisionRing B] [Algebra k B]
  [StarRing B] [StarModule k B] (N : ℕ) [NeZero N] (C : AdConj k) (I : UnitarySimilitudeShimura.Inf k B N) (T : UnitarySimilitudeShimura.Tower C I)
  (K : Subgroup (UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C)) (w : Pl k) (ψ ψ' : Spl B N w) (h : UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C) (M : UnitarySimilitudeShimura.Model T E₀ K ψ) (hK : T.sm K)
  (hc : ∀ δ, UnitarySimilitudeShimura.cw ψ (h⁻¹ * δ * h) = UnitarySimilitudeShimura.cw ψ' δ) (hc' : ∀ δ, UnitarySimilitudeShimura.cw ψ' (h * δ * h⁻¹) = UnitarySimilitudeShimura.cw ψ δ),
  ReductionConnectedLineMatching M → ReductionConnectedLineMatching (UnitaryShimuraModels.Tw.conjModel₂ M hK hc hc')
end IwahoriModel.IwahoriLevelModel₂
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace IwahoriModel.IwahoriLevelModel₂
open UnitarySimilitudeShimura

structure NuAx {k : Fld} [NumberField k] {w : Pl k} (ν : Over k w → Qb → ℝ) : Prop where
  mul : ∀ v a b, a ≠ 0 → b ≠ 0 → ν v (a * b) = ν v a + ν v b
  int : ∀ v a, a ≠ 0 → (0 ≤ ν v a ↔ a ∈ (ClosureValuationRing.toQ v.P).range)
  nrm : ∀ v (a : k) (n : ℤ), Valued.v (algebraMap k (Ew k w) a) = WithZero.exp (-n) → ν v (a : Qb) = n

section
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I} {K : Subgroup (UnitarySimilitudeGroupType B C)}
  {w : Pl k} {ψ : Spl B N w}

structure ValAx (M : Model T E₀ K ψ) (val : Over k w → T.Pt → TorsionPointQuotient k w N → ℝ) : Prop where
  nn : ∀ v p x, 0 ≤ val v p x
  zero : ∀ v p, val v p 0 = 0
  pos : ∀ v p x, x ≠ 0 → (0 < val v p x ↔ ∃ a ∈ M.W v p, x = (a : TorsionPointQuotient k w N))
  act : ∀ v p δ (y : Fin N → Ew k w), IsIntegralLocalMatrix₂ (cw ψ δ⁻¹) → ¬ IsIntegralVector₆ (cw ψ δ⁻¹ *ᵥ y) →
    val v p (y : TorsionPointQuotient k w N) ≤ val v (T.act p δ) ((cw ψ δ⁻¹ *ᵥ y : Fin N → Ew k w) : TorsionPointQuotient k w N)

structure FrameDeterminantData (M : Model T E₀ K ψ) (ν : Over k w → Qb → ℝ) (val : Over k w → T.Pt → TorsionPointQuotient k w N → ℝ) : Type 1 where
  A : Type
  U : A → M.X.Opens
  aff : ∀ a, IsAffineOpen (U a)
  cov : ∀ x, ∃ a, x ∈ U a
  g : ∀ a b, Γ(M.X, U a ⊓ U b)ˣ
  θ : T.Pt → UnitarySimilitudeGroupType B C → A → A → Qb
  θ_ne : ∀ p δ a a', ⊤ ≤ ((T.pt K p).1 ≫ M.j) ⁻¹ᵁ U a → ⊤ ≤ ((T.pt K (T.act p δ)).1 ≫ M.j) ⁻¹ᵁ U a' → θ p δ a a' ≠ 0
  θ_K : ∀ p δ a a', ∀ x ∈ K, ∀ x' ∈ K, θ (T.act p x) (x⁻¹ * δ * x') a a' = θ p δ a a'
  θ_chg : ∀ p δ a b a' b' h h', θ p δ b b' * evQ ((T.pt K p).1 ≫ M.j) h (g a b : Γ(M.X, U a ⊓ U b)) =
    θ p δ a a' * evQ ((T.pt K (T.act p δ)).1 ≫ M.j) h' (g a' b' : Γ(M.X, U a' ⊓ U b'))
  θ_mul : ∀ p δ δ' a a' a'', ⊤ ≤ ((T.pt K (T.act p δ)).1 ≫ M.j) ⁻¹ᵁ U a' →
    θ p (δ * δ') a a'' = θ p δ a a' * θ (T.act p δ) δ' a' a''
  θ_reg : ∀ δ K' (s : T.sm K') (s₀ : T.sm K) h₁ h₂ a a', ∃ Θ : Γ(T.S K', (T.t 1 K' K s s₀ h₁ ≫ M.j) ⁻¹ᵁ U a ⊓
    (T.t δ K' K s s₀ h₂ ≫ M.j) ⁻¹ᵁ U a'), ∀ p h, evQ (T.pt K' p).1 h Θ = θ p δ a a'
  θ_val : ∀ v p δ a a', IsIntegralLocalMatrix₂ (cw ψ δ⁻¹) → ⊤ ≤ (M.red v p).1 ⁻¹ᵁ U a → ⊤ ≤ (M.red v (T.act p δ)).1 ⁻¹ᵁ U a' →
    ν v (θ p δ a a') = N * ∑ᶠ x ∈ kerS ψ δ, val v p x
  θ_pi : ∀ v p δ a a' (c : Ew k w) (n : ℤ), cw ψ δ⁻¹ = c • (1 : Matrix (Fin N) (Fin N) (Ew k w)) →
    Valued.v c = WithZero.exp (-n) → ⊤ ≤ (M.red v p).1 ⁻¹ᵁ U a → ⊤ ≤ (M.red v (T.act p δ)).1 ⁻¹ᵁ U a' →
    ν v (θ p δ a a') = N * n

def FrameDeterminantData.deg {M : Model T E₀ K ψ} {ν : Over k w → Qb → ℝ} {val : Over k w → T.Pt → TorsionPointQuotient k w N → ℝ}
    (Θ : FrameDeterminantData M ν val) (hν : NuAx ν) (hv : ValAx M val) : TorsionValuationDeterminantData M where
  ν := ν
  ν_mul := hν.mul
  ν_int := hν.int
  ν_w := hν.nrm
  val := val
  val_nn := hv.nn
  val_zero := hv.zero
  val_pos := hv.pos
  val_act := hv.act
  A := Θ.A
  U := Θ.U
  aff := Θ.aff
  cov := Θ.cov
  g := Θ.g
  θ := Θ.θ
  θ_ne := Θ.θ_ne
  θ_K := Θ.θ_K
  θ_chg := Θ.θ_chg
  θ_mul := Θ.θ_mul
  θ_reg := Θ.θ_reg
  θ_val := Θ.θ_val
  θ_pi := Θ.θ_pi
end

open UnitaryShimuraModels UnitaryShimuraModels.AbS UnitaryShimuraModels.PointsWithModels Crystallinity Crystallinity.ShimuraVarietyDatum

def HNd {c : UnitaryAlgebraSetting} {w : Pl c.k} (l : Loc c.D w) : Prop := ∀ a : c.D.G, (∀ y, a • y ∈ c.D.Λ ↔ y ∈ c.D.Λ) →
  l.InP a → (∀ y, l.Et y → a • y - y ∈ c.D.Λ) → (∀ i j, i ≠ 0 → j ≠ 0 → l.cw a i j = if i = j then 1 else 0) →
  l.InMirabolicUnitSubgroup a

structure FromFam {c : UnitaryAlgebraSetting} {T : UnitarySimilitudeShimura.Tower c.C c.I} (L : ShimuraTowerIdentification₂ c T) {w : Pl c.k} {l : Loc c.D w}
    {ψ : Spl c.B c.D.N w} {i : Lev c.D} (hi : l.Good i) (S : Sh i (sW w)) (hp : IsProper S.f) (X : ∀ v, Cx l v)
    (H : PointsWithModels.Hy) (hN : HNd l) (M : UnitarySimilitudeShimura.Model T c.E₀ (c.b.K i) ψ) : Prop where
  iso : ∃ e : M.X ≅ S.X, M.f = e.hom ≫ S.f ∧
    (∀ (p : InfiniteLevelPoint₂ c.D (sQ c.k)) (u : NaiveModuliObject₂ i Qb), UnitaryShimuraModels.IsImageAtLevel₂ i p u →
      (T.pt (c.b.K i) (L.cls p)).1 ≫ M.j ≫ e.hom ≫ S.c = S.pt (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) u) ∧
    ∀ v p, (M.red v p).1 ≫ e.hom = (Cx.red (X v) hi S hp L H hN p).1
  W : ∀ v p, M.W v p = (Cx.fam (X v) hi S hp L H hN).W p
  Ig : ∀ v p p', M.Ig v p p' ↔ (Cx.fam (X v) hi S hp L H hN).IsSameIgusaPointInFamily p p'

def torsionPointValuation {c : UnitaryAlgebraSetting} {T : UnitarySimilitudeShimura.Tower c.C c.I} (L : ShimuraTowerIdentification₂ c T) {w : Pl c.k} {l : Loc c.D w} {i : Lev c.D}
    (hi : l.Good i) (S : Sh i (sW w)) (hp : IsProper S.f) (X : ∀ v, Cx l v) (H : PointsWithModels.Hy) (hN : HNd l)
    (ν : Over c.k w → Qb → ℝ) (v : Over c.k w) (p : T.Pt) (x : TorsionPointQuotient c.k w c.D.N) : ℝ :=
  zv ((X v).ctx hi) (ν v) ((Cx.fam (X v) hi S hp L H hN).M p) (l.col (QuotientAddGroup.mk_surjective x).choose)

def AllFam (P : ∀ (c : UnitaryAlgebraSetting) (T : UnitarySimilitudeShimura.Tower c.C c.I) (L : ShimuraTowerIdentification₂ c T) (w : Pl c.k) (l : Loc c.D w)
    (ψ : Spl c.B c.D.N w) (i : Lev c.D) (hi : l.Good i) (S : Sh i (sW w)) (hp : IsProper S.f) (X : ∀ v, Cx l v)
    (H : PointsWithModels.Hy) (hN : HNd l) (M : UnitarySimilitudeShimura.Model T c.E₀ (c.b.K i) ψ), Prop) : Prop :=
  ∀ (c : UnitaryAlgebraSetting) (T : UnitarySimilitudeShimura.Tower c.C c.I) (L : ShimuraTowerIdentification₂ c T) (w : Pl c.k) (l : Loc c.D w) (ψ : Spl c.B c.D.N w) (i : Lev c.D)
    (hi : l.Good i) (S : Sh i (sW w)) (hp : IsProper S.f) (X : ∀ v, Cx l v) (H : PointsWithModels.Hy) (hN : HNd l)
    (M : UnitarySimilitudeShimura.Model T c.E₀ (c.b.K i) ψ), c.b.IsLoc l ψ → UnitarySimilitudeShimura.SplitE c.E₀ w → UnitaryShimuraModels.IsProj S.f →
    FromFam L hi S hp X H hN M → P c T L w l ψ i hi S hp X H hN M

def NuEx : Prop := ∀ (k : Fld) [NumberField k] (w : Pl k), ∃ ν : Over k w → Qb → ℝ, NuAx ν

def ModelExistsWithFamily : Prop := ∀ (c : UnitaryAlgebraSetting) (T : UnitarySimilitudeShimura.Tower c.C c.I) (L : ShimuraTowerIdentification₂ c T) (w : Pl c.k) (l : Loc c.D w)
  (ψ : Spl c.B c.D.N w) (i : Lev c.D) (hi : l.Good i) (S : Sh i (sW w)) (hp : IsProper S.f) (X : ∀ v, Cx l v)
  (H : PointsWithModels.Hy) (hN : HNd l), c.b.IsLoc l ψ → UnitarySimilitudeShimura.SplitE c.E₀ w → UnitaryShimuraModels.IsProj S.f →
  ∃ M : UnitarySimilitudeShimura.Model T c.E₀ (c.b.K i) ψ, FromFam L hi S hp X H hN M

def FamVal : Prop := AllFam fun c T L w l ψ i hi S hp X H hN M =>
  ∀ ν : Over c.k w → Qb → ℝ, NuAx ν → ValAx M (torsionPointValuation L hi S hp X H hN ν)

def FamilyFrameDeterminants : Prop := AllFam fun c T L w l ψ i hi S hp X H hN M =>
  ∀ ν : Over c.k w → Qb → ℝ, NuAx ν → ValAx M (torsionPointValuation L hi S hp X H hN ν) → Nonempty (FrameDeterminantData M ν (torsionPointValuation L hi S hp X H hN ν))

def FamMat : Prop := AllFam fun c T L w l ψ i hi S hp X H hN M => ReductionFrobeniusMatching c.E₀ M

def FamMatW : Prop := AllFam fun c T L w l ψ i hi S hp X H hN M => ReductionConnectedLineMatching M

def FamValZ : Prop := AllFam fun c T L w l ψ i hi S hp X H hN M =>
  ∀ ν : Over c.k w → Qb → ℝ, NuAx ν → ∀ v p, torsionPointValuation L hi S hp X H hN ν v p 0 = 0

def FamValP : Prop := AllFam fun c T L w l ψ i hi S hp X H hN M =>
  ∀ ν : Over c.k w → Qb → ℝ, NuAx ν → ∀ v p x, x ≠ 0 →
    (0 < torsionPointValuation L hi S hp X H hN ν v p x ↔ ∃ a ∈ M.W v p, x = (a : TorsionPointQuotient c.k w c.D.N))

def FamValA : Prop := AllFam fun c T L w l ψ i hi S hp X H hN M =>
  ∀ ν : Over c.k w → Qb → ℝ, NuAx ν → ∀ v p δ (y : Fin c.D.N → Ew c.k w), UnitarySimilitudeShimura.IsIntegralLocalMatrix₂ (cw ψ δ⁻¹) →
    ¬ IsIntegralVector₆ (cw ψ δ⁻¹ *ᵥ y) → torsionPointValuation L hi S hp X H hN ν v p (y : TorsionPointQuotient c.k w c.D.N) ≤
      torsionPointValuation L hi S hp X H hN ν v (T.act p δ) ((cw ψ δ⁻¹ *ᵥ y : Fin c.D.N → Ew c.k w) : TorsionPointQuotient c.k w c.D.N)
end IwahoriModel.IwahoriLevelModel₂
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace IwahoriModel
namespace IwahoriLevelReduction
open UnitarySimilitudeShimura IwahoriModel.IwahoriLevelModel₂ UnitaryShimuraModels UnitaryShimuraModels.AbS UnitaryShimuraModels.PointsWithModels Crystallinity Crystallinity.ShimuraVarietyDatum
section
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} [NeZero N] {C : AdConj k} {w : Pl k} {ψ : Spl B N w}

theorem cwM (a b : UnitarySimilitudeGroupType B C) : cw ψ (a * b) = cw ψ a * cw ψ b := by
  simp [UnitarySimilitudeShimura.cw, map_mul]

theorem parabolic_mul₂ {a b : UnitarySimilitudeGroupType B C} (ha : InP ψ a) (hb : InP ψ b) : InP ψ (a * b) := by
  intro i hi
  rw [cwM, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : j = 0
  · subst hj; rw [ha i hi, zero_mul]
  · rw [hb j hj, mul_zero]

theorem isOneModOnQuotient_mul {m : ℕ} {a b : UnitarySimilitudeGroupType B C} (ha : InP ψ a) (hla : IsOneModOnQuotient ψ m a) (hlb : IsOneModOnQuotient ψ m b) :
    IsOneModOnQuotient ψ m (a * b) := by
  intro i j hi hj
  have key : cw ψ (a * b) - 1 = (cw ψ a - 1) + (cw ψ b - 1) + (cw ψ a - 1) * (cw ψ b - 1) := by
    rw [cwM]; noncomm_ring
  have hr : WithZero.exp (-(m : ℤ)) ≤ 1 := by
    rw [← WithZero.exp_zero]; exact WithZero.exp_le_exp.2 (by omega)
  rw [key, Matrix.add_apply, Matrix.add_apply, Matrix.mul_apply]
  refine Valuation.map_add_le _ (Valuation.map_add_le _ (hla i j hi hj) (hlb i j hi hj)) ?_
  refine Valuation.map_sum_le _ fun t _ => ?_
  by_cases ht : t = 0
  · subst ht
    have : (cw ψ a - 1) i 0 = 0 := by
      rw [Matrix.sub_apply, ha i hi, Matrix.one_apply_ne hi, sub_zero]
    rw [this, zero_mul, map_zero]; exact zero_le
  · rw [map_mul]
    calc Valued.v ((cw ψ a - 1) i t) * Valued.v ((cw ψ b - 1) t j)
        ≤ WithZero.exp (-(m : ℤ)) * WithZero.exp (-(m : ℤ)) := mul_le_mul' (hla i t hi ht) (hlb t j ht hj)
      _ ≤ WithZero.exp (-(m : ℤ)) := mul_le_of_le_one_right' hr
theorem czOne [FiniteDimensional k B] {E₀ : Fld} {a : ℚ} {e : UnitarySimilitudeGroupType B C} (h : IsOppositeCentral E₀ w a e) : cw ψ e = 1 := by
  obtain ⟨z, he, hz⟩ := h
  have hn : ¬ Opp E₀ w w := fun h => by obtain ⟨-, x, hx, -, hx'⟩ := h; exact hx' hx
  rw [UnitarySimilitudeShimura.cw, he, localComponent_tmul, hz, if_neg hn, ← Algebra.TensorProduct.one_def, map_one]

theorem parabolic_diagonal_mul_central_mul [FiniteDimensional k B] {E₀ : Fld} {a : ℚ} {d e b : UnitarySimilitudeGroupType B C} (hd : ∀ i j, i ≠ j → cw ψ d i j = 0) (he : IsOppositeCentral E₀ w a e)
    (hb : InP ψ b) : InP ψ (d * e * b) :=
  parabolic_mul₂ (parabolic_mul₂ (fun i hi => hd i 0 hi)
    (fun i hi => by rw [czOne (ψ := ψ) he]; exact Matrix.one_apply_ne hi)) hb
end
end IwahoriLevelReduction

namespace IwahoriLevelModel₂
open UnitarySimilitudeShimura

def IgusaReductionAtPrincipalLevel : Prop := AllFam fun c T L w l ψ i hi S hp X H hN M =>
  ∀ (Z : ITower M) (m : ℕ) (J : Subgroup (UnitarySimilitudeGroupType c.B c.C)) (v : Over c.k w) (q q' : T.Pt),
    (J : Set (UnitarySimilitudeGroupType c.B c.C)) = PrincipalLevelAt (c.b.K i) ψ m → M.Ig v q q → M.Ig v q' q' → Z.rd J v q = Z.rd J v q' →
    ∃ b ∈ c.b.K i, InP ψ b ∧ IsOneModOnQuotient ψ m b ∧ M.Ig v (T.act q b) q'

def FrobeniusAtPrincipalLevel : Prop := AllFam fun c T L w l ψ i hi S hp X H hN M =>
  ∀ (Z : ITower M) (m a : ℕ) (J : Subgroup (UnitarySimilitudeGroupType c.B c.C)) (v : Over c.k w) (p : T.Pt) (d e : UnitarySimilitudeGroupType c.B c.C)
    (σ : primeResidueField v.P →+* primeResidueField v.P), (J : Set (UnitarySimilitudeGroupType c.B c.C)) = PrincipalLevelAt (c.b.K i) ψ m → M.Ig v p p →
    (∀ x, σ x = x ^ Nat.card (𝓞 c.k ⧸ w.asIdeal) ^ a) → AtW w d →
    (∀ i j, i ≠ j → cw ψ d i j = 0) → (∀ i, i ≠ 0 → cw ψ d i i = 1) → Valued.v (cw ψ d 0 0) = WithZero.exp (a : ℤ) →
    IsOppositeCentral c.E₀ w (((qw w : ℚ) ^ a)⁻¹) e →
    ∃ b ∈ c.b.K i, InP ψ b ∧ IsOneModOnQuotient ψ m b ∧ Z.rd J v (T.act (T.act p (d * e)) b) = spectrumMap₂ σ ≫ Z.rd J v p
end IwahoriLevelModel₂
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace IwahoriModel
namespace IwahoriLevelReduction
open UnitarySimilitudeShimura IwahoriModel.IwahoriLevelModel₂
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I}
  {K : Subgroup (UnitarySimilitudeGroupType B C)} {w : Pl k} {ψ : Spl B N w} {M : Model T E₀ K ψ}

theorem exV (m : ℕ) : ∃ a : Ew k w, Valued.v a = WithZero.exp (-(m : ℤ)) := by
  obtain ⟨π, hπ⟩ := IsDedekindDomain.HeightOneSpectrum.intValuation_exists_uniformizer w
  refine ⟨algebraMap k (Ew k w) (algebraMap (𝓞 k) k π) ^ m, ?_⟩
  have hv : Valued.v (algebraMap k (Ew k w) (algebraMap (𝓞 k) k π)) = w.valuation k (algebraMap (𝓞 k) k π) :=
    IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w _
  rw [map_pow, hv, w.valuation_of_algebraMap, hπ, ← WithZero.exp_nsmul]
  congr 1; simp

def valuationBall₂ (m : ℕ) : AddSubgroup (Ew k w) where
  carrier := {x | Valued.v x ≤ WithZero.exp (-(m : ℤ))}
  zero_mem' := by simp
  add_mem' := fun {a b} ha hb => show Valued.v (a + b) ≤ _ from Valuation.map_add_le _ ha hb
  neg_mem' := fun {a} ha => by simpa [Valuation.map_neg] using ha

theorem valuationBall_mem_nhds (m : ℕ) : (valuationBall₂ (k := k) (w := w) m : Set (Ew k w)) ∈ nhds (0 : Ew k w) := by
  obtain ⟨a, ha⟩ := exV (k := k) (w := w) m
  have hpos : Valued.v a ≠ 0 := by rw [ha]; exact WithZero.exp_ne_zero
  have ha0 : a ≠ 0 := fun h => hpos (by rw [h, map_zero])
  have hc : Continuous fun y : Ew k w => a⁻¹ * y := continuous_const.mul continuous_id
  have hU := (IwahoriModel.IwahoriModelAssembly.isOpen_valuation_lt_one (E := k) w).preimage hc
  refine Filter.mem_of_superset (hU.mem_nhds (by simp)) ?_
  intro y hy
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, map_mul, map_inv₀] at hy
  show Valued.v y ≤ WithZero.exp (-(m : ℤ))
  rw [← ha]
  rw [inv_mul_lt_iff₀ (zero_lt_iff.2 hpos), mul_one] at hy
  exact hy.le

theorem isOpen_valuationBall (m : ℕ) : IsOpen (valuationBall₂ (k := k) (w := w) m : Set (Ew k w)) :=
  AddSubgroup.isOpen_of_mem_nhds _ (valuationBall_mem_nhds m)

theorem isClosed_valuationBall (m : ℕ) : IsClosed (valuationBall₂ (k := k) (w := w) m : Set (Ew k w)) :=
  AddSubgroup.isClosed_of_isOpen _ (isOpen_valuationBall m)

theorem principalLevel_eq_inter_balls (m : ℕ) : IwahoriLevelModel₂.PrincipalLevelAt K ψ m = (K : Set (UnitarySimilitudeGroupType B C)) ∩
    ⋂ i : Fin N, ⋂ j : Fin N, (fun a : UnitarySimilitudeGroupType B C => (cw ψ a - 1) i j) ⁻¹' (valuationBall₂ (k := k) (w := w) m : Set (Ew k w)) := by
  ext a; simp [IwahoriLevelModel₂.PrincipalLevelAt, valuationBall₂]

theorem lv_of_eq_principalLevel [FiniteDimensional k B] (hK : T.sm K) {J : Subgroup (UnitarySimilitudeGroupType B C)} {m : ℕ}
    (hJ : (J : Set (UnitarySimilitudeGroupType B C)) = IwahoriLevelModel₂.PrincipalLevelAt K ψ m) : IsOpenCompactConjugateInto K J := by
  have hoc := T.small_isOpen_isCompact K hK
  have hc : ∀ i j : Fin N, Continuous fun a : UnitarySimilitudeGroupType B C => (cw ψ a - 1) i j := fun i j =>
    (continuous_apply_apply i j).comp ((IwahoriModel.IwahoriModelAssembly.continuous_localComponent ψ).sub continuous_const)
  rw [principalLevel_eq_inter_balls] at hJ
  refine ⟨?_, ?_, 1, fun a ha => ?_⟩
  · rw [hJ]
    exact hoc.1.inter (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      (isOpen_valuationBall m).preimage (hc i j))
  · rw [hJ]
    exact hoc.2.inter_right (isClosed_iInter fun i => isClosed_iInter fun j => (isClosed_valuationBall m).preimage (hc i j))
  · rw [← SetLike.mem_coe, hJ] at ha
    simpa using ha.1

theorem red_eq_residue_comp_integralPoint (hT : T.sm K) (hK : IsOpenCompactConjugateInto K K) (Z : ITower M) (v : Over k w) (q : T.Pt) :
    (M.red v q).1 = spectrumMap₂ (IsLocalRing.residue (ClosureValuationRing v.P)) ≫ (Z.pt K v q).1 ≫ Z.e.hom := by
  let x : Pts M.f (LocalizedIntegers.toQ w) := ⟨(T.pt K q).1 ≫ M.j, by
    rw [Category.assoc, M.pb.w, ← Category.assoc, (T.pt K q).2]
    simp only [spectrumMap₂, ← Spec.map_comp, ← CommRingCat.ofHom_comp]; rfl⟩
  let yq : Pts M.f v.toO := ⟨(Z.pt K v q).1 ≫ Z.e.hom, by rw [Category.assoc, Z.e_over, (Z.pt K v q).2]⟩
  have hr : v.Red x ⟨spectrumMap₂ (IsLocalRing.residue (ClosureValuationRing v.P)) ≫ yq.1, by
      rw [Category.assoc, yq.2]; simp only [Over.toRes, spectrumMap₂, Spec.map_comp, CommRingCat.ofHom_comp]⟩ := by
    refine ⟨yq, ?_, rfl⟩
    show spectrumMap₂ (ClosureValuationRing.toQ v.P) ≫ (Z.pt K v q).1 ≫ Z.e.hom = (T.pt K q).1 ≫ M.j
    rw [← Category.assoc, Z.pt_j K hT hK, Category.assoc, Z.j_K]
  have := UnitarySimilitudeShimura.ShimuraTowerCohomology.red_unique v M.sp.2 (M.red_spec v q x rfl) hr
  rw [this]

theorem red_eq_of_reduction_eq_at_level (hT : T.sm K) {J : Subgroup (UnitarySimilitudeGroupType B C)} (hJ : IsOpenCompactConjugateInto K J) (hJK : ∀ a ∈ J, a ∈ K) (Z : ITower M)
    (v : Over k w) (q q' : T.Pt) (h : Z.rd J v q = Z.rd J v q') : M.red v q = M.red v q' := by
  have hK : IsOpenCompactConjugateInto K K := ⟨(T.small_isOpen_isCompact _ hT).1, (T.small_isOpen_isCompact _ hT).2, 1, fun a ha => by simpa using ha⟩
  have h1 : ∀ a ∈ J, (1 : UnitarySimilitudeGroupType B C)⁻¹ * a * 1 ∈ K := fun a ha => by simpa using hJK a ha
  have e : ∀ p, Z.rd J v p ≫ Z.τ 1 J K hJ hK h1 = spectrumMap₂ (IsLocalRing.residue (ClosureValuationRing v.P)) ≫ (Z.pt K v p).1 := by
    intro p
    simp only [ITower.rd, Category.assoc]
    rw [Z.pt_τ, T.act_one]
  apply Subtype.ext
  rw [red_eq_residue_comp_integralPoint hT hK Z, red_eq_residue_comp_integralPoint hT hK Z, ← Category.assoc, ← e, h, e, Category.assoc]
end IwahoriLevelReduction
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
variable [Rank]
namespace IwahoriModel.DegreeCellExistence
open UnitarySimilitudeShimura IwahoriModel.IwahoriLevelModel₂

section mat
variable {k : Fld} [NumberField k] {w : Pl k} {N : ℕ}

def HasEntriesValuationLe (m : ℕ) (A : Matrix (Fin N) (Fin N) (Ew k w)) : Prop := ∀ i j, Valued.v (A i j) ≤ WithZero.exp (-(m : ℤ))

def SmallOffRow (c : Fin N) (A : Matrix (Fin N) (Fin N) (Ew k w)) : Prop :=
  ∀ i j, i ≠ c → Valued.v (A i j) ≤ WithZero.exp (-1 : ℤ)

theorem hasEntriesValuationLe_mul_integral {m : ℕ} {A X : Matrix (Fin N) (Fin N) (Ew k w)} (hA : HasEntriesValuationLe m A) (hX : IsIntegralLocalMatrix₂ X) : HasEntriesValuationLe m (A * X) :=
  fun i j => by
    rw [Matrix.mul_apply]
    refine Valuation.map_sum_le _ fun l _ => ?_
    rw [map_mul]
    calc Valued.v (A i l) * Valued.v (X l j) ≤ WithZero.exp (-(m : ℤ)) * 1 := mul_le_mul' (hA i l) (hX l j)
      _ = _ := mul_one _

theorem hasEntriesValuationLe_integral_mul {m : ℕ} {A X : Matrix (Fin N) (Fin N) (Ew k w)} (hX : IsIntegralLocalMatrix₂ X) (hA : HasEntriesValuationLe m A) : HasEntriesValuationLe m (X * A) :=
  fun i j => by
    rw [Matrix.mul_apply]
    refine Valuation.map_sum_le _ fun l _ => ?_
    rw [map_mul]
    calc Valued.v (X i l) * Valued.v (A l j) ≤ 1 * WithZero.exp (-(m : ℤ)) := mul_le_mul' (hX i l) (hA l j)
      _ = _ := one_mul _

theorem hasEntriesValuationLe_add {m : ℕ} {A A' : Matrix (Fin N) (Fin N) (Ew k w)} (hA : HasEntriesValuationLe m A) (hA' : HasEntriesValuationLe m A') : HasEntriesValuationLe m (A + A') :=
  fun i j => by rw [Matrix.add_apply]; exact (Valued.v.map_add _ _).trans (max_le (hA i j) (hA' i j))

theorem hasEntriesValuationLe_neg {m : ℕ} {A : Matrix (Fin N) (Fin N) (Ew k w)} (hA : HasEntriesValuationLe m A) : HasEntriesValuationLe m (-A) :=
  fun i j => by rw [Matrix.neg_apply, Valuation.map_neg]; exact hA i j

theorem smallOffRow_mul_integral {c : Fin N} {A X : Matrix (Fin N) (Fin N) (Ew k w)} (hA : SmallOffRow c A) (hX : IsIntegralLocalMatrix₂ X) :
    SmallOffRow c (A * X) := fun i j hi => by
  rw [Matrix.mul_apply]
  refine Valuation.map_sum_le _ fun l _ => ?_
  rw [map_mul]
  calc Valued.v (A i l) * Valued.v (X l j) ≤ WithZero.exp (-1 : ℤ) * 1 := mul_le_mul' (hA i l hi) (hX l j)
    _ = _ := mul_one _

theorem int_one : IsIntegralLocalMatrix₂ (1 : Matrix (Fin N) (Fin N) (Ew k w)) := fun i j => by
  rw [Matrix.one_apply]; split_ifs <;> simp

theorem int_sub {A X : Matrix (Fin N) (Fin N) (Ew k w)} (hA : IsIntegralLocalMatrix₂ A) (hX : IsIntegralLocalMatrix₂ X) : IsIntegralLocalMatrix₂ (A - X) := fun i j => by
  rw [Matrix.sub_apply, sub_eq_add_neg]
  exact (Valued.v.map_add _ _).trans (max_le (hA i j) (by rw [Valuation.map_neg]; exact hX i j))

theorem smallOffRow_conj_sub_one {c : Fin N} [NeZero N] {R R' Y : Matrix (Fin N) (Fin N) (Ew k w)} (hRR : R * R' = 1) (hR : IsIntegralLocalMatrix₂ R)
    (hR' : IsIntegralLocalMatrix₂ R') (hc : ∀ i, i ≠ c → Valued.v (R i 0) ≤ WithZero.exp (-1 : ℤ)) (hY : IsIntegralLocalMatrix₂ Y)
    (hYr : ∀ l m, l ≠ 0 → Valued.v ((Y - 1) l m) ≤ WithZero.exp (-1 : ℤ)) : SmallOffRow c (R * Y * R' - 1) := by
  have e : R * Y * R' - 1 = R * (Y - 1) * R' := by rw [mul_sub, sub_mul, mul_one, hRR]
  rw [e]
  refine smallOffRow_mul_integral (fun i j hi => ?_) hR'
  rw [Matrix.mul_apply]
  refine Valuation.map_sum_le _ fun l _ => ?_
  rw [map_mul]
  by_cases hl : l = 0
  · subst hl
    calc Valued.v (R i 0) * Valued.v ((Y - 1) 0 j) ≤ WithZero.exp (-1 : ℤ) * 1 :=
          mul_le_mul' (hc i hi) (int_sub hY int_one 0 j)
      _ = _ := mul_one _
  · calc Valued.v (R i l) * Valued.v ((Y - 1) l j) ≤ 1 * WithZero.exp (-1 : ℤ) := mul_le_mul' (hR i l) (hYr l j hl)
      _ = _ := one_mul _

theorem diagonal_mul_mul_diagonal_apply (d₁ d₂ : Fin N → Ew k w) (A : Matrix (Fin N) (Fin N) (Ew k w)) (i l : Fin N) :
    (diagonal d₁ * A * diagonal d₂) i l = d₁ i * A i l * d₂ l := by
  rw [mul_diagonal, diagonal_mul]

end mat

variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I} {K KI : Subgroup (UnitarySimilitudeGroupType B C)}
  {w : Pl k} {ψ : Spl B N w}

theorem inN_one' : ActsTriviallyOnIgusa ψ E₀ (1 : UnitarySimilitudeGroupType B C) := by
  refine ⟨fun i hi => ?_, ?_, fun i j _ _ => ?_, fun u _ _ => ?_, 1, ?_, ?_⟩
  · simp [IntegralBaseValuation.localComponent_one, hi]
  · simp [IntegralBaseValuation.localComponent_one]
  · simp [IntegralBaseValuation.localComponent_one, Matrix.one_apply]
  · simp
  · simp [Sim, dagger_one, ← Algebra.TensorProduct.one_def]
  · show Valued.v (1 : Ew k w) = 1; simp

theorem concentratedAt_one : AtW w (1 : UnitarySimilitudeGroupType B C) := ⟨1, one_mem _, by simp⟩

theorem isCz_one_pow_zero : IsOppositeCentral E₀ w (((qw w : ℚ) ^ 0)⁻¹) (1 : UnitarySimilitudeGroupType B C) := by
  refine ⟨1, ?_, fun u => ?_⟩
  · simp [Algebra.TensorProduct.one_def]
  · show (1 : Ew k u) = _; simp

theorem localComponent_mul_inv (a : UnitarySimilitudeGroupType B C) : cw ψ a * cw ψ a⁻¹ = 1 := by
  rw [← IntegralBaseValuation.localComponent_mul, mul_inv_cancel, IntegralBaseValuation.localComponent_one]

def kpG (hK : GoodAt E₀ K ψ) (m : ℕ) : Subgroup (UnitarySimilitudeGroupType B C) where
  carrier := PrincipalLevelAt K ψ m
  one_mem' := ⟨K.one_mem, fun i j => by simp [IntegralBaseValuation.localComponent_one]⟩
  mul_mem' := by
    rintro a b ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
    refine ⟨K.mul_mem ha1 hb1, ?_⟩
    have e : cw ψ (a * b) - 1 = (cw ψ a - 1) * cw ψ b + (cw ψ b - 1) := by
      rw [IntegralBaseValuation.localComponent_mul, sub_mul, one_mul]; abel
    rw [e]; exact hasEntriesValuationLe_add (hasEntriesValuationLe_mul_integral ha2 (hK.1 b hb1)) hb2
  inv_mem' := by
    rintro a ⟨ha1, ha2⟩
    refine ⟨K.inv_mem ha1, ?_⟩
    have e : cw ψ a⁻¹ - 1 = -(cw ψ a⁻¹ * (cw ψ a - 1)) := by
      rw [mul_sub, IntegralBaseValuation.localComponent_inv_mul, mul_one]; abel
    rw [e]; exact hasEntriesValuationLe_neg (hasEntriesValuationLe_integral_mul (hK.1 _ (K.inv_mem ha1)) ha2)

theorem coe_principalSubgroup (hK : GoodAt E₀ K ψ) (m : ℕ) : ((kpG hK m : Subgroup (UnitarySimilitudeGroupType B C)) : Set (UnitarySimilitudeGroupType B C)) = PrincipalLevelAt K ψ m := rfl

theorem mem_of_mem_principalSubgroup {hK : GoodAt E₀ K ψ} {m : ℕ} {b : UnitarySimilitudeGroupType B C} (hb : b ∈ kpG hK m) : b ∈ K := hb.1

theorem hasEntriesValuationLe_of_mem_principalSubgroup {hK : GoodAt E₀ K ψ} {m : ℕ} {b : UnitarySimilitudeGroupType B C} (hb : b ∈ kpG hK m) : HasEntriesValuationLe m (cw ψ b - 1) := hb.2

theorem principalSubgroup_isLevel (hT : T.sm K) (hK : GoodAt E₀ K ψ) (m : ℕ) : IsOpenCompactConjugateInto K (kpG hK m) := by
  haveI := IwahoriDoubleCosetMatrices.fd_of_spl ψ
  exact IwahoriLevelReduction.lv_of_eq_principalLevel hT (coe_principalSubgroup hK m)

theorem conj_mem_principalSubgroup (hK : GoodAt E₀ K ψ) (m : ℕ) {a b : UnitarySimilitudeGroupType B C} (ha : a ∈ K) (hb : b ∈ kpG hK m) :
    a * b * a⁻¹ ∈ kpG hK m := by
  refine ⟨K.mul_mem (K.mul_mem ha (mem_of_mem_principalSubgroup hb)) (K.inv_mem ha), ?_⟩
  have e : cw ψ (a * b * a⁻¹) - 1 = cw ψ a * (cw ψ b - 1) * cw ψ a⁻¹ := by
    rw [IntegralBaseValuation.localComponent_mul, IntegralBaseValuation.localComponent_mul, mul_sub, sub_mul, mul_one, localComponent_mul_inv]
  rw [e]; exact hasEntriesValuationLe_mul_integral (hasEntriesValuationLe_integral_mul (hK.1 a ha) (hasEntriesValuationLe_of_mem_principalSubgroup hb)) (hK.1 _ (K.inv_mem ha))

theorem mem_iwahori_of_mem_principalSubgroup (hs : IsStandardIwahoriSetup E₀ T K KI ψ) {m : ℕ} (hm : 1 ≤ m) {b : UnitarySimilitudeGroupType B C} (hb : b ∈ kpG hs.2.1 m) : b ∈ KI := by
  refine (hs.2.2.1 b).2 ⟨mem_of_mem_principalSubgroup hb, fun i j hji => ?_⟩
  have h := hasEntriesValuationLe_of_mem_principalSubgroup hb i j
  rw [Matrix.sub_apply, Matrix.one_apply_ne (ne_of_gt hji), sub_zero] at h
  have hm' : (1 : ℤ) ≤ m := by exact_mod_cast hm
  calc Valued.v (cw ψ b i j) ≤ WithZero.exp (-(m : ℤ)) := h
    _ < 1 := by rw [← WithZero.exp_zero]; exact WithZero.exp_lt_exp.2 (by omega)

theorem valuation_ite_uniformizer_le_one {ϖ : Ew k w} (hϖ : Valued.v ϖ = WithZero.exp (-1 : ℤ)) (c : ℕ) (i : Fin N) :
    Valued.v (if i.val < c then ϖ else 1) ≤ 1 := by
  split_ifs
  · rw [hϖ]; exact WithZero.exp_le_exp.2 (by norm_num)
  · simp

theorem valuation_ite_uniformizer_inv_le_exp_one {ϖ : Ew k w} (hϖ : Valued.v ϖ = WithZero.exp (-1 : ℤ)) (c : ℕ) (i : Fin N) :
    Valued.v (if i.val < c then ϖ⁻¹ else 1) ≤ WithZero.exp 1 := by
  split_ifs
  · rw [map_inv₀, hϖ, ← WithZero.exp_neg, neg_neg]
  · rw [map_one, ← WithZero.exp_zero]; exact WithZero.exp_le_exp.2 (by norm_num)

theorem conj_mem_principalSubgroup_one_of_mem_two (hs : IsStandardIwahoriSetup E₀ T K KI ψ) (ϖ : Ew k w) (hϖ : Valued.v ϖ = WithZero.exp (-1 : ℤ)) (c : ℕ)
    (g : UnitarySimilitudeGroupType B C) (hw : AtW w g) (hg : cw ψ g = IntegralBaseValuation.dgMat ϖ N c) {y : UnitarySimilitudeGroupType B C} (hy : y ∈ kpG hs.2.1 2) :
    g⁻¹ * y * g ∈ kpG hs.2.1 1 := by
  refine ⟨IntegralBaseValuation.conj_mem hs ϖ hϖ c g hw hg y (mem_iwahori_of_mem_principalSubgroup hs (by norm_num) hy), ?_⟩
  have h0 : ϖ ≠ 0 := by rintro rfl; rw [map_zero] at hϖ; exact WithZero.exp_ne_zero hϖ.symm
  have e : cw ψ (g⁻¹ * y * g) - 1 = IntegralBaseValuation.diagonalUniformizerInverse ϖ N c * (cw ψ y - 1) * IntegralBaseValuation.dgMat ϖ N c := by
    rw [IntegralBaseValuation.localComponent_mul, IntegralBaseValuation.localComponent_mul, IntegralBaseValuation.cw_inv_eq_dgInv ϖ h0 c g hg, hg, mul_sub, sub_mul, mul_one,
      IntegralBaseValuation.diagonalUniformizerInverse_mul_dgMat ϖ h0]
  rw [e]
  intro i l
  rw [IntegralBaseValuation.diagonalUniformizerInverse, IntegralBaseValuation.dgMat, diagonal_mul_mul_diagonal_apply, map_mul, map_mul]
  calc _ ≤ 1 * WithZero.exp (-((2 : ℕ) : ℤ)) * WithZero.exp 1 :=
        mul_le_mul' (mul_le_mul' (valuation_ite_uniformizer_le_one hϖ c i) (hasEntriesValuationLe_of_mem_principalSubgroup hy i l)) (valuation_ite_uniformizer_inv_le_exp_one hϖ c l)
    _ = WithZero.exp (-((1 : ℕ) : ℤ)) := by rw [one_mul, ← WithZero.exp_add]; norm_num
end IwahoriModel.DegreeCellExistence
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace IwahoriModel
namespace IwahoriLevelReduction
open UnitarySimilitudeShimura IwahoriModel.IwahoriLevelModel₂
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I}
  {K : Subgroup (UnitarySimilitudeGroupType B C)} {w : Pl k} {ψ : Spl B N w} {M : Model T E₀ K ψ}

def dg (x : Ew k w) : Matrix (Fin N) (Fin N) (Ew k w) := Matrix.diagonal fun i => if i = 0 then x else 1

theorem cw_eq_dg_of_diagonal {d : UnitarySimilitudeGroupType B C} (hd1 : ∀ i j, i ≠ j → cw ψ d i j = 0) (hd2 : ∀ i, i ≠ 0 → cw ψ d i i = 1) :
    cw ψ d = dg (cw ψ d 0 0) := by
  ext i j
  by_cases h : i = j
  · subst h
    by_cases hi : i = 0
    · subst hi; simp [dg]
    · simp [dg, hi, hd2 i hi]
  · simp [dg, Matrix.diagonal_apply_ne _ h, hd1 i j h]

theorem singleDiagonal_mul {x y : Ew k w} : (dg x : Matrix (Fin N) (Fin N) (Ew k w)) * dg y = dg (x * y) := by
  simp only [dg, Matrix.diagonal_mul_diagonal]
  congr 1; ext i; split_ifs <;> simp

theorem cw_inv_eq_dg_inv {d : UnitarySimilitudeGroupType B C} (hd1 : ∀ i j, i ≠ j → cw ψ d i j = 0) (hd2 : ∀ i, i ≠ 0 → cw ψ d i i = 1)
    (h0 : cw ψ d 0 0 ≠ 0) : cw ψ d⁻¹ = dg (cw ψ d 0 0)⁻¹ := by
  have e := cw_eq_dg_of_diagonal hd1 hd2
  set x := cw ψ d 0 0 with hx
  have h1 : cw ψ d * dg x⁻¹ = 1 := by
    rw [e, singleDiagonal_mul, mul_inv_cancel₀ h0]
    simp only [dg]
    rw [← Matrix.diagonal_one]; congr 1; ext i; split_ifs <;> rfl
  have h2 := congrArg (fun M => cw ψ d⁻¹ * M) h1
  rw [← Matrix.mul_assoc, UnitarySimilitudeShimura.B1.splitComponent_inv_mul, Matrix.one_mul, Matrix.mul_one] at h2
  exact h2.symm

theorem det_singleDiagonal (x : Ew k w) : (dg x : Matrix (Fin N) (Fin N) (Ew k w)).det = x := by
  rw [dg, Matrix.det_diagonal, Finset.prod_ite_eq']
  exact if_pos (Finset.mem_univ _)

theorem det_d {d : UnitarySimilitudeGroupType B C} {a : ℕ} (hd1 : ∀ i j, i ≠ j → cw ψ d i j = 0) (hd2 : ∀ i, i ≠ 0 → cw ψ d i i = 1)
    (hd3 : Valued.v (cw ψ d 0 0) = WithZero.exp (a : ℤ)) : Valued.v (cw ψ d).det = WithZero.exp (a : ℤ) := by
  rw [cw_eq_dg_of_diagonal hd1 hd2, det_singleDiagonal]; exact hd3

set_option maxHeartbeats 1000000 in
theorem red_act_eq_frobenius_comp_red {v : Over k w} {p : T.Pt} {d e : UnitarySimilitudeGroupType B C} {a : ℕ} {σ : primeResidueField v.P →+* primeResidueField v.P} (hIp : M.Ig v p p)
    (hσ : ∀ x, σ x = x ^ Nat.card (𝓞 k ⧸ w.asIdeal) ^ a) (hAt : AtW w d)
    (hd1 : ∀ i j, i ≠ j → cw ψ d i j = 0) (hd2 : ∀ i, i ≠ 0 → cw ψ d i i = 1)
    (hd3 : Valued.v (cw ψ d 0 0) = WithZero.exp (a : ℤ)) (hcz : IsOppositeCentral E₀ w (((qw w : ℚ) ^ a)⁻¹) e) :
    (M.red v (T.act p (d * e))).1 = spectrumMap₂ σ ≫ (M.red v p).1 := by
  have h0 : cw ψ d 0 0 ≠ 0 := fun h => by rw [h, map_zero] at hd3; exact WithZero.exp_ne_zero hd3.symm
  have hint : IsIntegralLocalMatrix₂ (cw ψ d⁻¹) := by
    rw [cw_inv_eq_dg_inv hd1 hd2 h0]
    intro i j
    by_cases h : i = j
    · subst h
      by_cases hi : i = 0
      · subst hi
        simp only [dg, Matrix.diagonal_apply_eq, if_true, map_inv₀, hd3]
        rw [← WithZero.exp_neg, ← WithZero.exp_zero]
        exact WithZero.exp_le_exp.2 (by omega)
      · simp [dg, hi]
    · simp [dg, Matrix.diagonal_apply_ne _ h]
  have hW := (M.igusa_standard_line v p p hIp).1
  have hcond : ∀ y : Fin N → Ew k w, (∀ i, Valued.v (y i) ≤ 1) → ∃ y' : Fin N → Ew k w,
      (∀ i, Valued.v (y' i) ≤ 1) ∧ cw ψ d *ᵥ y - y' ∈ M.W v p := by
    intro y hy
    refine ⟨Function.update y 0 0, fun i => ?_, ?_⟩
    · by_cases hi : i = 0
      · subst hi; simp
      · rw [Function.update_of_ne hi]; exact hy i
    · rw [hW]
      have : cw ψ d *ᵥ y - Function.update y 0 0 = (cw ψ d 0 0 * y 0) • Pi.single 0 1 := by
        rw [cw_eq_dg_of_diagonal hd1 hd2]
        ext i
        by_cases hi : i = 0
        · subst hi; simp [dg, Matrix.mulVec_diagonal]
        · simp [dg, Matrix.mulVec_diagonal, hi]
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  have hdet : Valued.v (cw ψ d).det = WithZero.exp (a : ℤ) := det_d hd1 hd2 hd3
  obtain ⟨σ', hσ', h⟩ := M.frob v p d e a hAt hint hcond hdet hcz
  have : σ' = σ := RingHom.ext fun x => by rw [hσ', hσ]
  subst this
  exact h
end IwahoriLevelReduction
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace IwahoriModel
namespace IwahoriLevelReduction
open UnitarySimilitudeShimura IwahoriModel.IwahoriLevelModel₂
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I}
  {K : Subgroup (UnitarySimilitudeGroupType B C)} {w : Pl k} {ψ : Spl B N w} {M : Model T E₀ K ψ}

theorem small_mul_left {A X : Matrix (Fin N) (Fin N) (Ew k w)} {ε : WithZero (Multiplicative ℤ)} (hA : IsIntegralLocalMatrix₂ A)
    (hX : ∀ i j, Valued.v (X i j) ≤ ε) : ∀ i j, Valued.v ((A * X) i j) ≤ ε := fun i j => by
  rw [Matrix.mul_apply]
  refine Valuation.map_sum_le _ fun t _ => ?_
  rw [map_mul]
  calc Valued.v (A i t) * Valued.v (X t j) ≤ 1 * ε := mul_le_mul' (hA i t) (hX t j)
    _ = ε := one_mul _

theorem small_mul_right {X A : Matrix (Fin N) (Fin N) (Ew k w)} {ε : WithZero (Multiplicative ℤ)} (hA : IsIntegralLocalMatrix₂ A)
    (hX : ∀ i j, Valued.v (X i j) ≤ ε) : ∀ i j, Valued.v ((X * A) i j) ≤ ε := fun i j => by
  rw [Matrix.mul_apply]
  refine Valuation.map_sum_le _ fun t _ => ?_
  rw [map_mul]
  calc Valued.v (X i t) * Valued.v (A t j) ≤ ε * 1 := mul_le_mul' (hX i t) (hA t j)
    _ = ε := mul_one _

theorem principalLevel_conj_mem (hKi : ∀ δ ∈ K, IsIntegralLocalMatrix₂ (cw ψ δ)) {m : ℕ} {J : Subgroup (UnitarySimilitudeGroupType B C)}
    (hJ : (J : Set (UnitarySimilitudeGroupType B C)) = PrincipalLevelAt K ψ m) : ∀ a ∈ K, ∀ b ∈ J, a * b * a⁻¹ ∈ J := by
  intro a ha b hb
  rw [← SetLike.mem_coe, hJ] at hb ⊢
  refine ⟨K.mul_mem (K.mul_mem ha hb.1) (K.inv_mem ha), ?_⟩
  have key : cw ψ (a * b * a⁻¹) - 1 = cw ψ a * (cw ψ b - 1) * cw ψ a⁻¹ := by
    rw [cwM, cwM, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, B1.splitComponent_mul_inv ψ a]
  rw [key]
  exact small_mul_right (hKi _ (K.inv_mem ha)) (small_mul_left (hKi a ha) hb.2)

theorem reduction_comp_levelMap (Z : ITower M) {J : Subgroup (UnitarySimilitudeGroupType B C)} (hJ : IsOpenCompactConjugateInto K J) (hK : IsOpenCompactConjugateInto K K) (h1 : ∀ a ∈ J, (1 : UnitarySimilitudeGroupType B C)⁻¹ * a * 1 ∈ K)
    (v : Over k w) (p : T.Pt) : Z.rd J v p ≫ Z.τ 1 J K hJ hK h1 = Z.rd K v p := by
  simp only [ITower.rd, Category.assoc]
  rw [Z.pt_τ, T.act_one]

theorem igusa_frobenius_twist_reduction_eq_up_to_level (hT : T.sm K) (hKi : ∀ δ ∈ K, IsIntegralLocalMatrix₂ (cw ψ δ)) (Z : ITower M) {m a : ℕ} {J : Subgroup (UnitarySimilitudeGroupType B C)}
    (hJ : (J : Set (UnitarySimilitudeGroupType B C)) = PrincipalLevelAt K ψ m) {v : Over k w} {p : T.Pt} {d e : UnitarySimilitudeGroupType B C} {σ : primeResidueField v.P →+* primeResidueField v.P}
    (hIp : M.Ig v p p) (hσ : ∀ x, σ x = x ^ Nat.card (𝓞 k ⧸ w.asIdeal) ^ a) (hAt : AtW w d)
    (hd1 : ∀ i j, i ≠ j → cw ψ d i j = 0) (hd2 : ∀ i, i ≠ 0 → cw ψ d i i = 1)
    (hd3 : Valued.v (cw ψ d 0 0) = WithZero.exp (a : ℤ)) (hcz : IsOppositeCentral E₀ w (((qw w : ℚ) ^ a)⁻¹) e) :
    ∃ b ∈ K, Z.rd J v (T.act (T.act p (d * e)) b) = spectrumMap₂ σ ≫ Z.rd J v p := by
  have hK : IsOpenCompactConjugateInto K K := ⟨(T.small_isOpen_isCompact _ hT).1, (T.small_isOpen_isCompact _ hT).2, 1, fun a ha => by simpa using ha⟩
  have hJl : IsOpenCompactConjugateInto K J := lv_of_eq_principalLevel hT hJ
  have hJK : ∀ a ∈ J, a ∈ K := fun a ha => by rw [← SetLike.mem_coe, hJ] at ha; exact ha.1
  have h1 : ∀ a ∈ J, (1 : UnitarySimilitudeGroupType B C)⁻¹ * a * 1 ∈ K := fun a ha => by simpa using hJK a ha
  have hfr := red_act_eq_frobenius_comp_red (M := M) hIp hσ hAt hd1 hd2 hd3 hcz
  have hrK : ∀ q, Z.rd K v q = (M.red v q).1 ≫ Z.e.inv := fun q => by
    rw [red_eq_residue_comp_integralPoint hT hK Z, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]; rfl
  have hz : (spectrumMap₂ σ ≫ Z.rd J v p) ≫ Z.f J = spectrumMap₂ v.toRes := by
    rw [← Z.τ_over 1 J K hJl hK h1, Category.assoc, ← Category.assoc (Z.rd J v p), reduction_comp_levelMap, hrK, ← Z.e_over,
      Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc, ← hfr]
    exact (M.red v _).2
  obtain ⟨b, hb, h⟩ := Z.orb J K hJl hK h1 v (principalLevel_conj_mem hKi hJ) ⟨_, hz⟩ (T.act p (d * e)) (by
    show (spectrumMap₂ σ ≫ Z.rd J v p) ≫ _ = _
    rw [Category.assoc, reduction_comp_levelMap, hrK, ← Category.assoc, ← hfr, ← hrK]; rfl)
  exact ⟨b, hb, h.symm⟩

end IwahoriLevelReduction
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
variable [Rank]
namespace IwahoriModel.IwahoriLevelModel₂
open UnitarySimilitudeShimura DegreeCellExistence
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I} {K : Subgroup (UnitarySimilitudeGroupType B C)}
  {w : Pl k} {ψ : Spl B N w} {M : Model T E₀ K ψ}

theorem FrobeniusReducedCount.res_frob (v : Over k w) (σ : ClosureValuationRing v.P ≃+* ClosureValuationRing v.P) (g : G) (hg : g ∈ AutomorphyLiftingStatement.loc k v.P)
    (hf : IsFrob k v.P g⁻¹) (hσ : ∀ a, ClosureValuationRing.toQ v.P (σ a) = g (ClosureValuationRing.toQ v.P a)) (x : primeResidueField v.P) :
    (IsLocalRing.ResidueField.mapEquiv σ.symm).toRingHom x = x ^ Nat.card (𝓞 k ⧸ w.asIdeal) ^ 1 := by
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective x
  have h := FrobeniusReducedCount.frob_cong v σ g hg hf hσ (σ.symm a)
  rw [RingEquiv.apply_symm_apply] at h
  rw [pow_one]
  show IsLocalRing.ResidueField.map _ (IsLocalRing.residue (ClosureValuationRing v.P) a) = _
  rw [IsLocalRing.ResidueField.map_residue, ← map_pow, eq_comm, ← sub_eq_zero, ← map_sub,
    IsLocalRing.residue_eq_zero_iff]
  exact h

theorem FrobeniusReducedCount.frob_lvl (hT : T.sm K) (hK : GoodAt E₀ K ψ) (Z : ITower M) (m : ℕ) {v : Over k w} {p : T.Pt}
    {x : UnitarySimilitudeGroupType B C} {σ : primeResidueField v.P →+* primeResidueField v.P} (hfr : (M.red v (T.act p x)).1 = spectrumMap₂ σ ≫ (M.red v p).1) :
    ∃ b ∈ K, Z.rd (kpG hK m) v (T.act (T.act p x) b) = spectrumMap₂ σ ≫ Z.rd (kpG hK m) v p := by
  have := IwahoriDoubleCosetMatrices.fd_of_spl ψ
  have hKK : IsOpenCompactConjugateInto K K := ⟨(T.small_isOpen_isCompact _ hT).1, (T.small_isOpen_isCompact _ hT).2, 1, fun a ha => by simpa using ha⟩
  have hJl : IsOpenCompactConjugateInto K (kpG hK m) := principalSubgroup_isLevel hT hK m
  have h1 : ∀ a ∈ kpG hK m, (1 : UnitarySimilitudeGroupType B C)⁻¹ * a * 1 ∈ K := fun a ha => by simpa using mem_of_mem_principalSubgroup ha
  have hrK : ∀ q, Z.rd K v q = (M.red v q).1 ≫ Z.e.inv := fun q => by
    rw [IwahoriLevelReduction.red_eq_residue_comp_integralPoint hT hKK Z, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]; rfl
  have hz : (spectrumMap₂ σ ≫ Z.rd (kpG hK m) v p) ≫ Z.f (kpG hK m) = spectrumMap₂ v.toRes := by
    rw [← Z.τ_over 1 (kpG hK m) K hJl hKK h1, Category.assoc, ← Category.assoc (Z.rd (kpG hK m) v p),
      IwahoriLevelReduction.reduction_comp_levelMap, hrK, ← Z.e_over, Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc, ← hfr]
    exact (M.red v _).2
  obtain ⟨b, hb, h⟩ := Z.orb (kpG hK m) K hJl hKK h1 v (fun a ha c hc => conj_mem_principalSubgroup hK m ha hc) ⟨_, hz⟩
    (T.act p x) (by
      show (spectrumMap₂ σ ≫ Z.rd (kpG hK m) v p) ≫ _ = _
      rw [Category.assoc, IwahoriLevelReduction.reduction_comp_levelMap, hrK, ← Category.assoc, ← hfr, ← hrK]; rfl)
  exact ⟨b, hb, h.symm⟩


attribute [local instance] EtaleCohomologyTheory.algebra_localization_algClosure
variable [∀ v : Over k w, EtaleCohomologyTheory.Trait (ClosureValuationRing v.P) Qb]

theorem FrobeniusReducedCount.exists_frobenius_match_iwahoriLevel (Z : ITower M) {KI : Subgroup (UnitarySimilitudeGroupType B C)} {v : Over k w} {c : UnitarySimilitudeGroupType B C} (D : TorsionValuationDeterminantData M)
    (hs : IsStandardIwahoriCentralSetup E₀ T K KI ψ c) (b : IwahoriBase Z KI v) (σ : ClosureValuationRing v.P ≃+* ClosureValuationRing v.P) (g : G) (hg : g ∈ AutomorphyLiftingStatement.loc k v.P)
    (hf : IsFrob k v.P g⁻¹) (hσ : ∀ a, ClosureValuationRing.toQ v.P (σ a) = g (ClosureValuationRing.toQ v.P a)) (m : ℕ) (p : T.Pt)
    (d : Fin (N - 1) → ℕ) (hd : ∀ j : Fin (N - 1), ∑ᶠ x ∈ TorsionFlagSubgroup k w N (j.val + 1), D.val v p x = d j)
    (tq : b.X.SpecialFibrePoints₂ → b.X.SpecialFibrePoints₂)
    (htq : ∀ δ : UnitarySimilitudeGroupType B C, (tq (b.ptI (T.act p δ)).red).1 ≫ b.e =
      spectrumMap₂ (IsLocalRing.ResidueField.mapEquiv σ.symm).toRingHom ≫ (b.ptI (T.act p δ)).red.1 ≫ b.e) :
    ∃ (u : Fin N → Ew k w) (ϖ : Ew k w) (δF a : UnitarySimilitudeGroupType B C), M.W v p = Submodule.span (Ew k w) {u} ∧
      (∀ l, Valued.v (u l) ≤ 1) ∧ u (FrobeniusReducedCount.cellIndex₂ d) = 1 ∧ (∀ l : Fin N, FrobeniusReducedCount.cellIndex₂ d < l → Valued.v (u l) < 1) ∧
      Valued.v ϖ = WithZero.exp (-1) ∧ AtW w δF ∧ cw ψ δF = FrobeniusReducedCount.colLine (FrobeniusReducedCount.cellIndex₂ d) ϖ u ∧ a ∈ K ∧
      ∀ δ : UnitarySimilitudeGroupType B C, (∀ y ∈ kpG hs.1.2.1 m, δ⁻¹ * y * δ ∈ KI) →
        tq (b.ptI (T.act p δ)).red = (b.ptI (T.act p (δF * c * a * δ))).red := by
  obtain ⟨u, ϖ, δF, hW, hu, hu1, hlt, hϖ, hAt, hcw, σ₀, hσ₀, hfr⟩ :=
    FrobeniusReducedCount.cell_frob hs.1.2.2.2.2 hs.2 D v p d hd
  obtain ⟨a, ha, hJ⟩ := FrobeniusReducedCount.frob_lvl hs.1.1 hs.1.2.1 Z m hfr
  have hσe : (IsLocalRing.ResidueField.mapEquiv σ.symm).toRingHom = σ₀ := by
    exact RingHom.ext fun x => by rw [FrobeniusReducedCount.res_frob v σ g hg hf hσ x, hσ₀]
  have hLvI : IsOpenCompactConjugateInto K KI := hs.1.2.2.2.1.1
  have hJl := principalSubgroup_isLevel hs.1.1 hs.1.2.1 m
  have hred : ∀ q : T.Pt, (b.ptI q).red.1 ≫ b.e = Z.rd KI v q := fun q => by
    simp only [NearbyCycles.IntegralModel₂.Pt.red, Category.assoc, b.ptI_e]; rfl
  have hext : ∀ x x' : b.X.SpecialFibrePoints₂, x.1 ≫ b.e = x'.1 ≫ b.e → x = x' := fun x x' h =>
    Subtype.ext (b.e_isPullback.hom_ext h (by rw [x.2, x'.2]))
  refine ⟨u, ϖ, δF, a, hW, hu, hu1, hlt, hϖ, hAt, hcw, ha, fun δ h₃ => hext _ _ ?_⟩
  have hτ : ∀ q, Z.rd (kpG hs.1.2.1 m) v q ≫ Z.τ δ _ KI hJl hLvI h₃ = Z.rd KI v (T.act q δ) := fun q => by
    simp only [ITower.rd, Category.assoc, Z.pt_τ]
  have e : T.act p (δF * c * a * δ) = T.act (T.act (T.act p (δF * c)) a) δ := by
    simp only [T.act_mul]
  rw [htq, hred, hred, hσe, e, ← hτ, ← hτ, hJ, Category.assoc]

end IwahoriModel.IwahoriLevelModel₂
end
end
