import Gln.Results.AllFields.RestrictedTensorProducts.Statement
import Gln.Results.Clauses.AutomorphicForms.Eigenforms.ComparisonStatement
import Gln.Results.Clauses.AutomorphicForms.MaassForms.Statement

set_option autoImplicit false

open NumberField IsDedekindDomain Filter Matrix Complex MeasureTheory
open NumberField.mixedEmbedding (normAtPlace latticeBasis mixedSpaceOfRealSpace)
open scoped Classical ComplexConjugate nonZeroDivisors MatrixGroups

noncomputable section
attribute [-instance] AutomorphicRepresentationsGL.instFintypeRP AutomorphicRepresentationsGL.instFintypeCP
namespace MainClauses.ArithmeticGeometry.Congruence
open RamanujanSelberg (G Pl lie uni blockScalarDiagonal Blk q)
open AutomorphicRepresentation (Rep Fam InfiniteAdeleSpace FiniteAdeleRingOf jArch finiteAdelicInclusion SmFin UnitaryMatrices height)
open FlathDecomposition (RealPlace ComplexPlace realPlaceEmbedding₂ complexPlaceAdelicEmbedding)
open GeneralLinearForms.MainStatements₂ (GaloisRep GaloisGroup HasPolynomial HasLevel FiniteLevel monic generated)
open GeneralLinearForms.MainStatements₂.Spectrum (infPart IsSmooth)
open GeneralLinearForms.MainStatements₂.Classical2 (two nm)
open FiniteCoverTheory.Statement (IsAlgebraic HasExponents satake)
open RankTwoForms.Statement (Eigenform)

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

def arch : GL (Fin n) F →* GL (Fin n) (InfiniteAdeleSpace F) := GeneralLinearGroup.map (mixedEmbedding F)
def Γ (N : ℕ) : Set (GL (Fin n) F) := {γ | γ.val.det = 1 ∧ ∀ a b, ∃ x : 𝓞 F, (γ.val - 1) a b = N * x}
def MeanZero {ι : Type} [Fintype ι] (u : (ι → InfiniteAdeleSpace F) → ℂ) : Prop := ∃ M : ℕ, M ≠ 0 ∧ (∀ (b : ι → 𝓞 F) x, u (x + fun i => mixedEmbedding F (M * b i)) = u x) ∧
  ∫ x in Set.univ.pi fun _ : ι => ZSpan.fundamentalDomain (latticeBasis F), u (M • x) = 0
def laplacian {𝕜 H : Type} [RCLike 𝕜] [Group H] (j : GL (Fin n) 𝕜 →* H) (φ : H → ℂ) (g : H) : ℂ :=
  -(1 / 2) * ∑ a, ∑ b, (lie j (single a b 1) (lie j (single b a 1) φ) g - lie j (single a b RCLike.I) (lie j (single b a RCLike.I) φ) g)
def total (φ : G F n → ℂ) : G F n → ℂ := ∑ w, laplacian (realPlaceEmbedding₂ w) φ + ∑ w, laplacian (complexPlaceAdelicEmbedding w) φ
def up (φ : GL (Fin n) (InfiniteAdeleSpace F) → ℂ) : G F n → ℂ := φ ∘ infPart
def Central (φ : GL (Fin n) (InfiniteAdeleSpace F) → ℂ) : Prop := ∃ ω : (InfiniteAdeleSpace F)ˣ →* Circle, (∀ z g, φ (blockScalarDiagonal n z * g) = ω z * φ g) ∧
  ∀ u : (𝓞 F)ˣ, IsOfFinOrder (ω (Units.map ((mixedEmbedding F).comp (algebraMap (𝓞 F) F)).toMonoidHom u))
def FixedRe (φ : G F n → ℂ) (w : RealPlace F) : Prop := GeneralLinearForms.SatakeSystemBackground.IsSpecialOrthogonalInvariant (realPlaceEmbedding₂ w) φ
def FixedCo (φ : G F n → ℂ) (w : ComplexPlace F) : Prop := ∀ κ ∈ UnitaryMatrices n ℂ, ∀ g, φ (g * complexPlaceAdelicEmbedding w κ) = φ g
def AtLeast (x : ℝ) (c : ℂ) : Prop := c.im = 0 ∧ x ≤ c.re

structure IsCuspForm (φ : GL (Fin n) (InfiniteAdeleSpace F) → ℂ) : Prop where
  finite : SmFin (up φ)
  laplace : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun m => total^[m] (up φ)))
  level : ∃ N ≠ 0, ∀ γ ∈ Γ N, ∀ g, φ (arch γ * g) = φ g
  central : Central φ
  growth : ∃ (C : ℝ) (m : ℕ), ∀ g, ‖φ g‖ ≤ C * height g ^ m
  cusp (σ : GL (Fin n) F) (i) : 0 < i → i < n → ∀ g, MeanZero fun x : Blk n i → InfiniteAdeleSpace F => φ (arch σ * uni x * g)

variable (F n) in
structure Selberg : Prop where
  dictionary (φ) : IsCuspForm φ ↔ Central φ ∧ φ ∈ Submodule.span ℂ {χ | ∃ π : Rep F n, π.Cuspidal ∧ π.Unitary ∧ ∃ ψ ∈ π.V, χ = ψ ∘ jArch}
  back (π : Rep F n) : π.Cuspidal → π.Unitary → (∀ ψ ∈ π.V, IsCuspForm (ψ ∘ jArch)) ∧ ∃ ψ ∈ π.V, ψ ∘ jArch ≠ 0
  bounded (φ : GL (Fin n) (InfiniteAdeleSpace F) → ℂ) : IsCuspForm φ → ∃ C, ∀ g, ‖φ g‖ ≤ C
  exponents (φ : GL (Fin n) (InfiniteAdeleSpace F) → ℂ) (τ l) : IsCuspForm φ → φ ≠ 0 → RamanujanSelberg.HasInfinitesimalCharacter τ (up φ) l → ∀ z ∈ l, ∃ m : ℤ, 2 * z.re = m
  real (φ : GL (Fin n) (InfiniteAdeleSpace F) → ℂ) (w) : IsCuspForm φ → φ ≠ 0 → FixedRe (up φ) w →
    (∀ l, RamanujanSelberg.InfAt (realPlaceEmbedding₂ w) (up φ) l → ∀ z ∈ l, z.re = 0) ∧ ∀ c, laplacian (realPlaceEmbedding₂ w) (up φ) = c • up φ → AtLeast ((n ^ 3 - n) / 24) c
  complex (φ : GL (Fin n) (InfiniteAdeleSpace F) → ℂ) (w) : IsCuspForm φ → φ ≠ 0 → FixedCo (up φ) w →
    (∀ l, RamanujanSelberg.InfAt (complexPlaceAdelicEmbedding w) (up φ) l → ∀ z ∈ l, z.re = 0) ∧ ∀ c, laplacian (complexPlaceAdelicEmbedding w) (up φ) = c • up φ → AtLeast ((n ^ 3 - n) / 6) c
  all (φ : GL (Fin n) (InfiniteAdeleSpace F) → ℂ) (c) : IsCuspForm φ → φ ≠ 0 → (∀ w, FixedRe (up φ) w) → (∀ w, FixedCo (up φ) w) → total (up φ) = c • up φ →
    AtLeast ((InfinitePlace.nrRealPlaces F + 4 * InfinitePlace.nrComplexPlaces F) * ((n ^ 3 - n) / 24)) c

variable (F) in
abbrev Pt : Type := InfiniteAdeleSpace F × (InfinitePlace F → ℝ)
def upper : Set (Pt F) := {p | ∀ w, 0 < p.2 w}

section
variable (k : RealPlace F → ℤ) (μ : InfinitePlace F → ℂ) (f : Pt F → ℂ) (g : GL (Fin 2) (InfiniteAdeleSpace F)) (p : Pt F)
def den (w : InfinitePlace F) : ℝ := normAtPlace w (g 1 0 * p.1 + g 1 1) ^ 2 + (normAtPlace w (g 1 0) * p.2 w) ^ 2
def act : Pt F := (((g 0 0 * p.1 + g 0 1) * star (g 1 0 * p.1 + g 1 1) + g 0 0 * star (g 1 0) * mixedSpaceOfRealSpace (p.2 ^ 2)) * mixedSpaceOfRealSpace (den g p)⁻¹,
  fun w => normAtPlace w g.val.det * p.2 w / den g p w)
def slash : ℂ := (∏ w, ((((g 1 0 * p.1 + g 1 1).1 w : ℝ) + ((g 1 0).1 w * p.2 w.1 : ℝ) * I) / √(den g p w.1)) ^ (-k w)) * f (act g p)
def Positive : Prop := ∀ w, 0 < g.val.det.1 w
def lift : ℂ := if Positive g then slash k f g (0, 1) else 0
def along (x : InfiniteAdeleSpace F) (y : InfinitePlace F → ℝ) (u : Pt F → ℂ) (z : Pt F) : ℂ := fderiv ℝ u z (x, y)

structure IsMaass : Prop where
  zero : ∀ p ∉ upper, f p = 0
  smooth : ContDiffOn ℝ (⊤ : ℕ∞) f upper
  real (w : RealPlace F) : let X := along (Pi.single w 1, 0) 0; let Y := along 0 (Pi.single w.1 1)
    ∀ p ∈ upper, -(p.2 w.1 : ℂ) ^ 2 * (X (X f) p + Y (Y f) p) + I * k w * p.2 w.1 * X f p = μ w.1 * f p
  complex (w : ComplexPlace F) : let X := along (0, Pi.single w 1) 0; let X' := along (0, Pi.single w I) 0; let Y := along 0 (Pi.single w.1 1)
    ∀ p ∈ upper, -(p.2 w.1 : ℂ) ^ 2 * (X (X f) p + X' (X' f) p + Y (Y f) p) + p.2 w.1 * Y f p = μ w.1 * f p
  level : ∃ N ≠ 0, ∀ γ ∈ Γ N, slash k f (arch γ) = f
  growth : ∃ (C : ℝ) (m : ℕ), ∀ p, ‖f p‖ ≤ C * (1 + ‖p‖ + ‖p.2⁻¹‖) ^ m
  cusp (σ : GL (Fin 2) F) : σ.val.det = 1 → ∀ p, MeanZero fun x : Unit → InfiniteAdeleSpace F => slash k f (arch σ) (p + (x (), 0))

def Holomorphic (w : RealPlace F) : Prop := ∀ p : Pt F, DifferentiableOn ℂ
  (fun z : ℂ => f ((Function.update p.1.1 w z.re, p.1.2), Function.update p.2 w.1 z.im) / (√z.im : ℝ) ^ k w) {z | 0 < z.im}
end

variable (F) in
structure Hyperbolic : Prop where
  action (k) (f : Pt F → ℂ) : (∀ p, slash k f 1 p = f p) ∧ ∀ g h, Positive h → ∀ p ∈ upper, act h p ∈ upper ∧ slash k (slash k f g) h p = slash k f (g * h) p
  group (k μ) (f : Pt F → ℂ) : IsMaass k μ f ↔ (∀ p ∉ upper, f p = 0) ∧ IsCuspForm (lift k f) ∧
    (∀ w, laplacian (realPlaceEmbedding₂ w) (up (lift k f)) = μ w.1 • up (lift k f)) ∧ ∀ w, laplacian (complexPlaceAdelicEmbedding w) (up (lift k f)) = μ w.1 • up (lift k f)
  bounded (k μ) (f : Pt F → ℂ) : IsMaass k μ f → ∃ C, ∀ p, ‖f p‖ ≤ C
  real (k μ) (f : Pt F → ℂ) (w : RealPlace F) : IsMaass k μ f → (f ≠ 0 → AtLeast (1 / 4) (μ w.1) ∨ ∃ l : ℤ, 2 ≤ l ∧ l ≤ |k w| ∧ Even (k w - l) ∧ μ w.1 = l / 2 * (1 - l / 2)) ∧
    (μ w.1 = k w / 2 * (1 - k w / 2) → Holomorphic k f w)
  complex (k μ) (f : Pt F → ℂ) (w : ComplexPlace F) : IsMaass k μ f → f ≠ 0 → AtLeast 1 (μ w.1)

variable (F) in
abbrev Ideals : Type := (FractionalIdeal (𝓞 F)⁰ F)ˣ
def prime (v : Pl F) : Ideals F := Units.mk0 (v.asIdeal : FractionalIdeal (𝓞 F)⁰ F) (FractionalIdeal.coeIdeal_ne_zero.2 v.ne_bot)

section
variable (𝔫 : Ideal (𝓞 F)) (χ : Ideal (𝓞 F) →* ℂ) (k : RealPlace F → ℤ) (μ : InfinitePlace F → ℂ) (f : Ideals F → Pt F → ℂ) (b : Pl F → ℂ)
def Links (𝔠 : Ideal (𝓞 F)) (𝔞 𝔟 : Ideals F) (γ : GL (Fin 2) F) : Prop := let c : FractionalIdeal (𝓞 F)⁰ F := 𝔠
  γ 0 0 ∈ c * (𝔞 / 𝔟).val ∧ γ 0 1 ∈ c * 𝔞.val ∧ γ 1 0 ∈ c * 𝔫 * 𝔟⁻¹.val ∧ γ 1 1 ∈ c ∧ γ 1 1 - 1 ∈ (𝔫 : FractionalIdeal (𝓞 F)⁰ F) ∧
    FractionalIdeal.spanSingleton _ γ.val.det = c ^ 2 * (𝔞 / 𝔟).val ∧ Positive (arch γ)
structure IsForm : Prop where
  level : 𝔫 ≠ ⊥ ∧ ∀ v : Pl F, v.asIdeal ∣ 𝔫 → χ v.asIdeal = 0
  maass (𝔞) : IsMaass k μ (f 𝔞)
  law (𝔠 𝔞 𝔟 γ) : Links 𝔫 𝔠 𝔞 𝔟 γ → χ 𝔠 • slash k (f 𝔞) (arch γ) = f 𝔟
def hecke (v : Pl F) (𝔞 : Ideals F) (p : Pt F) : ℂ :=
  (∑ᶠ β : 𝔞.val.coeToSubmodule ⧸ (𝔞 * prime v).val.coeToSubmodule.submoduleOf 𝔞.val.coeToSubmodule, f (𝔞 * prime v) (p + (mixedEmbedding F β.out.1, 0)) +
    χ v.asIdeal * f (𝔞 / prime v) p) / √(q v)
structure IsEigenform : Prop extends IsForm 𝔫 χ k μ f where
  ne : f ≠ 0
  eigen (v : Pl F) : ¬v.asIdeal ∣ 𝔫 → hecke χ f v = b v • f
def Adelises (φ : G F 2 → ℂ) : Prop := (∀ v, HasLevel v (multiplicity v.asIdeal 𝔫) φ) ∧ ∀ (𝔞 : Ideals F) (t : (FiniteAdeleRingOf F)ˣ),
  (∀ v : Pl F, Valued.v (t.val v) = WithZero.exp (-FractionalIdeal.count F v 𝔞.val)) → ∀ g, Positive g → φ (jArch g * finiteAdelicInclusion (blockScalarDiagonal 1 t)) = lift k (f 𝔞) g
def Attached (π : Rep F 2) : Prop := π.Cuspidal ∧ π.Unitary ∧ (∀ v : Pl F, ¬v.asIdeal ∣ 𝔫 → π.HasSatakeParameters v (two (b v) (χ v.asIdeal))) ∧ ∃! φ, φ ∈ π.V ∧ Adelises 𝔫 k f φ
end

variable (F) in
structure Hecke : Prop where
  ideles (𝔞 : Ideals F) : ∃ t : (FiniteAdeleRingOf F)ˣ, ∀ v : Pl F, Valued.v (t.val v) = WithZero.exp (-FractionalIdeal.count F v 𝔞.val)
  span (𝔫 : Ideal (𝓞 F)) (χ k μ) : IsForm 𝔫 χ k μ 0 → ∃ S : Submodule ℂ (Ideals F → Pt F → ℂ), FiniteDimensional ℂ S ∧ (∀ f, f ∈ S ↔ IsForm 𝔫 χ k μ f) ∧
    S = Submodule.span ℂ {f | ∃ b, IsEigenform 𝔫 χ k μ f b}
  representation (𝔫 : Ideal (𝓞 F)) (χ k μ f b) : IsEigenform 𝔫 χ k μ f b → (∃! π, Attached 𝔫 χ k f b π) ∧ ∀ v : Pl F, ¬v.asIdeal ∣ 𝔫 → ∀ z ∈ two (b v) (χ v.asIdeal), ‖z‖ = 1
  back (π : Rep F 2) (𝔫 k f) : π.Cuspidal → π.Unitary → 𝔫 ≠ ⊥ → (∀ 𝔞, ∀ p ∉ upper, f 𝔞 p = 0) → ∀ φ ∈ π.V, φ ≠ 0 → Adelises 𝔫 k f φ →
    ∃ χ μ b, IsEigenform 𝔫 χ k μ f b ∧ Attached 𝔫 χ k f b π

def quarter (w : InfinitePlace F) : ℂ := (w.mult : ℂ) ^ 2 / 4
def IsConjugation (w : RealPlace F) (c : GaloisGroup F) : Prop :=
  ∃ ι : AlgebraicClosure F →+* ℂ, ι.comp (algebraMap F _) = w.1.embedding ∧ ∀ x, ι (c x) = conj (ι x)
def Belongs (π : Rep F n) (r : GaloisRep F ℂ n) : Prop := ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec →
  ∃ (ψ : Fam F n) (r' : GaloisGroup F →* GL (Fin n) ℂ), π.Rec rec ψ ∧ ψ.Gal r' ∧ ∀ g, (r' g).val = (r g⁻¹).valᵀ

structure IsArtinOf (𝔫 : Ideal (𝓞 F)) (χ : Ideal (𝓞 F) →* ℂ) (k : RealPlace F → ℤ) (f : Ideals F → Pt F → ℂ) (b : Pl F → ℂ) (r : GaloisRep F ℂ 2) : Prop where
  finite : (Set.range r).Finite
  irreducible : FiniteCoverTheory.Statement.IsIrreducible r
  unramified (v : Pl F) : ¬v.asIdeal ∣ 𝔫 → HasPolynomial r v (monic (two (b v) (χ v.asIdeal)))
  unique (r' : GaloisRep F ℂ 2) : (∀ᶠ v in cofinite, HasPolynomial r' v (monic (two (b v) (χ v.asIdeal)))) ↔ ∃ A, ∀ σ, r' σ = A * r σ * A⁻¹
  everywhere (π) : Attached 𝔫 χ k f b π → Belongs π r
  parity (w c) : IsConjugation w c → (r c).val.det = (-1) ^ k w
  sign (w c) : IsConjugation w c → k w = 0 → ∃ e : ℂ, (r c).val = e • 1 ∧ ∀ t : Fˣ, (∀ w', 0 < (mixedEmbedding F t).1 w' ↔ w' ≠ w) →
    ∀ 𝔞, slash k (f (toPrincipalIdeal (𝓞 F) F t * 𝔞)) (arch (blockScalarDiagonal 1 t)) = e • f 𝔞

variable (F) in
structure Quarter : Prop where
  artin (𝔫 : Ideal (𝓞 F)) (χ k f b) : IsEigenform 𝔫 χ k quarter f b → ∃ r, IsArtinOf 𝔫 χ k f b r
  integral (𝔫 : Ideal (𝓞 F)) (χ k f) : IsForm 𝔫 χ k quarter f → f ≠ 0 → ∃ M > 0, ∀ (v : Pl F) c, ¬v.asIdeal ∣ 𝔫 → hecke χ f v = c • f → c ∈ MaassFormsAdelic.cyclotomicIntegers M
  converse (r : GaloisRep F ℂ 2) (k) : FiniteCoverTheory.Statement.IsIrreducible r → (∀ w c, IsConjugation w c → (r c).val.det = (-1) ^ k w) →
    ∃ 𝔫 χ f b, IsEigenform 𝔫 χ k quarter f b ∧ IsArtinOf 𝔫 χ k f b r ∧ ∀ v : Pl F, ¬v.asIdeal ∣ 𝔫 ↔ ∃ P, HasPolynomial r v P
  only (𝔫 : Ideal (𝓞 F)) (χ k μ f b) (r : GaloisRep F ℂ 2) : IsEigenform 𝔫 χ k μ f b → (∀ᶠ v in cofinite, HasPolynomial r v (monic (two (b v) (χ v.asIdeal)))) → μ = quarter
  nonempty : (∀ k, ∃ (𝔫 : Ideal (𝓞 F)), ∃ χ f b, IsEigenform 𝔫 χ k quarter f b) ∧
    ∀ w : RealPlace F, (∃ c, IsConjugation w c) ∧ ∃ t : Fˣ, ∀ w', 0 < (mixedEmbedding F t).1 w' ↔ w' ≠ w

def HasPolynomials (f : Eigenform F) (r : GaloisRep F ℂ 2) : Prop := ∀ v : Pl F, ¬v.asIdeal ∣ f.level → FiniteCoverTheory.Statement.HasPolynomial r v (FiniteCoverTheory.Statement.polynomial (satake f) 0 v)
def IsVector (φ : G F n → ℂ) (π : Rep F n) : Prop := π.Cuspidal ∧ π.Unitary ∧ ∀ ψ ∈ π.V, ψ ≠ 0 → φ ∈ generated ψ

variable (F) in
structure Tie : Prop where
  forms : (∀ f : Eigenform F, RamanujanSelberg.IsCuspForm f.φ ∧ FiniteLevel (n := 2) f.φ ∧ ∀ v : Pl F, ¬v.asIdeal ∣ f.level → RamanujanSelberg.Sat v f.φ (satake f v)) ∧
    ∀ (φ : G F 2 → ℂ) (S : Finset (Pl F)) (a : Pl F → Multiset ℂ), RamanujanSelberg.IsCuspForm φ → FiniteLevel φ → (∀ v ∉ S, RamanujanSelberg.Sat v φ (a v)) →
      ∃ f : Eigenform F, f.φ = φ ∧ (∀ v : Pl F, v.asIdeal ∣ f.level ↔ v ∈ S) ∧ ∀ v ∉ S, satake f v = a v
  exponents (φ : G F 2 → ℂ) (τ s t) : IsSmooth φ → (HasExponents φ τ s t ↔ RamanujanSelberg.HasInfinitesimalCharacter τ φ {s, t})
  representation (f : Eigenform F) : ∃ π : Rep F 2, (∀ π', IsVector f.φ π' ↔ π' = π) ∧ (∀ π' : Rep F 2, π'.IsUnitaryCuspidalWithSatake (satake f) ↔ π' = π) ∧
    (∀ v : Pl F, ¬v.asIdeal ∣ f.level → π.HasSatakeParameters v (satake f v)) ∧ (SmFin f.φ ↔ f.φ ∈ π.V) ∧ ∀ r, HasPolynomials f r ↔ Belongs π r
  back (π : Rep F 2) : π.Cuspidal → π.Unitary → ∃ f : Eigenform F, f.φ ∈ π.V ∧ ∀ v : Pl F, ¬v.asIdeal ∣ f.level ↔ ∃ a, π.HasSatakeParameters v a
  algebraic (f : Eigenform F) : IsAlgebraic f 0 → ∃ r, HasPolynomials f r
  artin (f : Eigenform F) (r) : HasPolynomials f r → (Set.range r).Finite ∧ FiniteCoverTheory.Statement.IsIrreducible r ∧ (∀ r', HasPolynomials f r' ↔ ∃ A, ∀ σ, r' σ = A * r σ * A⁻¹) ∧
    (SmFin f.φ → IsAlgebraic f 0) ∧ ∀ τ s t, IsSmooth f.φ → HasExponents f.φ τ s t → s = 0 ∧ t = 0
  determinant (f : Eigenform F) (r) : HasPolynomials f r → (∃ (ξ : Rep F 1) (d : GaloisRep F ℂ 1), IsVector (fun g => f.ω (GeneralLinearGroup.det g)) ξ ∧
    (∀ σ, (d σ).val.det = (r σ).val.det) ∧ Belongs ξ d) ∧ ∀ w c, IsConjugation w c → (r c).val.det = f.ω (GeneralLinearGroup.det (realPlaceEmbedding₂ (n := 1) w (-1)))
  converse (r : GaloisRep F ℂ 2) : FiniteCoverTheory.Statement.IsIrreducible r → ∃ f : Eigenform F, IsAlgebraic f 0 ∧ HasPolynomials f r ∧ ∀ v : Pl F, ¬v.asIdeal ∣ f.level ↔ ∃ P, HasPolynomial r v P
  nonempty : ∃ f : Eigenform F, IsAlgebraic f 0

section
open UpperHalfPlane hiding I
open GeneralLinearForms.MainStatements₂.Classical2 (Kind)
variable {N : ℕ} (k : ℤ) (χ : DirichletCharacter ℂ N) (μ : ℂ) (f : ℍ → ℂ)
def phase (γ : SL(2, ℤ)) (z : ℍ) : ℂ := (γ 1 0 * z + γ 1 1) / ‖(γ 1 0 * z + γ 1 1 : ℂ)‖
structure IsMaassForm : Prop where
  smooth : ContDiffOn ℝ (⊤ : ℕ∞) (f ∘ ofComplex) {z : ℂ | 0 < z.im}
  laplace (z : ℍ) : -(z.im : ℂ) ^ 2 * Laplacian.laplacian (f ∘ ofComplex) (z : ℂ) + I * k * z.im * fderiv ℝ (f ∘ ofComplex) z 1 = μ * f z
  modular : ∀ γ ∈ CongruenceSubgroup.Gamma0 N, ∀ z : ℍ, f (γ • z) = χ (γ 1 1) * phase γ z ^ k * f z
  growth (γ : SL(2, ℤ)) : ∃ m : ℕ, (fun z => f (γ • z)) =O[atImInfty] fun z => z.im ^ m
  cuspidal (γ : SL(2, ℤ)) (z : ℍ) : ∫ x in (0 : ℝ)..N, phase γ (x +ᵥ z) ^ (-k) * f (γ • (x +ᵥ z)) = 0
def family (𝔞 : Ideals ℚ) (p : Pt ℚ) : ℂ := if p ∈ upper then
  f (ofComplex ((p.1.1 ⟨Rat.infinitePlace, Rat.isReal_infinitePlace⟩ + p.2 Rat.infinitePlace * I) / FractionalIdeal.absNorm 𝔞.val)) else 0
def onIdeals : Ideal (𝓞 ℚ) →* ℂ := χ.toMonoidHom.comp ((Nat.castRingHom (ZMod N)).toMonoidHom.comp Ideal.absNorm.toMonoidHom)

variable (N) in
structure Rational : Prop where
  zero (χ : DirichletCharacter ℂ N) (μ : ℂ) (f : ℍ → ℂ) : IsMaassForm 0 χ μ f ↔ GeneralLinearForms.MainStatements₂.Classical2.IsMaassForm χ μ f
  forms (k : ℤ) (χ : DirichletCharacter ℂ N) (μ : ℂ) (f : ℍ → ℂ) : (IsMaassForm k χ μ f ↔ IsForm (Ideal.span {(N : 𝓞 ℚ)}) (onIdeals χ) (fun _ => k) (fun _ => μ) (family f)) ∧ (family f = 0 ↔ f = 0) ∧
    (IsMaassForm k χ μ f → ∀ v, hecke (onIdeals χ) (family f) v = family (GeneralLinearForms.MainStatements₂.Classical2.hecke (.maass 0) χ f (nm v)))
  onto (ψ) (k : RealPlace ℚ → ℤ) (μ : InfinitePlace ℚ → ℂ) (g : _) : IsForm (Ideal.span {(N : 𝓞 ℚ)}) ψ k μ g → g ≠ 0 → ∃ (χ : DirichletCharacter ℂ N) (f : _), g = family f ∧ ∀ 𝔠 ≠ ⊥, ψ 𝔠 = onIdeals χ 𝔠
  holomorphic (w : ℕ) (χ : DirichletCharacter ℂ N) (g : ℍ → ℂ) : let f := fun z : ℍ => (√z.im : ℝ) ^ (w + 1) * g z
    (IsMaassForm (w + 1) χ ((1 - w ^ 2) / 4) f ↔ GeneralLinearForms.MainStatements₂.Classical2.IsForm (.hol w) χ g) ∧
    ∀ p > 0, ∀ z, GeneralLinearForms.MainStatements₂.Classical2.hecke (.maass 0) χ f p z = (√z.im : ℝ) ^ (w + 1) * GeneralLinearForms.MainStatements₂.Classical2.hecke (.hol w) χ g p z
end

def SelbergBoundClassicalForms : Prop := (∀ (F : Type) [Field F] [NumberField F], (∀ n > 0, Selberg F n) ∧ Hyperbolic F ∧ Hecke F ∧
  ∀ k, ∃ (𝔫 : Ideal (𝓞 F)), ∃ χ μ f b, IsEigenform 𝔫 χ k μ f b) ∧ ∀ N > 0, Rational N
def EigenvalueOneQuarterClassicalForms : Prop := (∀ (F : Type) [Field F] [NumberField F], Quarter F ∧ Tie F ∧ Hyperbolic F ∧ Hecke F) ∧ ∀ N > 0, Rational N

end MainClauses.ArithmeticGeometry.Congruence
