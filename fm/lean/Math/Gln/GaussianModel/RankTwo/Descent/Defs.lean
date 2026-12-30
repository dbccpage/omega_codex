import Gln.GaussianModel.RankTwo.Descent.CoefficientFields
import Gln.GaussianModel.RankTwo.Descent.DirectImageModel
import Gln.GaussianModel.RankTwo.BaseChange.ClassCalculus.NefClasses
import Gln.GaussianModel.RankTwo.Descent.Pairing.FarFibreMultiplicities
import Gln.GaussianModel.RankTwo.Points.Values.ValuedExtension
import Gln.GaussianModel.RankTwo.Heights.TaylorLayers.Defs

noncomputable section
namespace RankTwoForms.Descent
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology MeasureTheory Surf Points
open scoped RealInnerProductSpace symmDiff
variable {Ω : Lin} [Tensor Ω] [Complete Ω] (S : GenericSurface Ω)

structure Shallow where
  K : Lin
  [tensor : Tensor K]
  [valued : ValuedField K]
  f : SitedFieldEmbedding S.const.lin K
  Q : Quadrics S f
  ξ : ℝ

attribute [instance] Shallow.tensor Shallow.valued

variable {S}

abbrev Shallow.coeff (B : Shallow S) : Coeff S := ⟨B.K, B.f⟩

section
variable (B : Shallow S) {K : Lin} [Tensor K] [ValuedField K] {σ : SitedFieldEmbedding B.K K} {c : ℝ} (s : IsScalingEmbedding σ c)

abbrev Shallow.map : Shallow S := ⟨K, σ.comp B.f, B.Q.map s, B.ξ⟩
@[simps] def Shallow.toMap : B.coeff.Hom (B.map s).coeff := ⟨σ, rfl⟩

end

def level (φ : Lattices.Lat → ℝ) (i : ℚ × Bool) : Set Lattices.Lat := {Λ | (i.1 : ℝ) < φ Λ ↔ i.2}

structure NearData (A : Coeff S) where
  Y : ℚ × Bool → ℕ → Presented A.k S
  d : ℚ × Bool → ℕ → ℝ
  nonneg (i n) : 0 ≤ d i n
  degree (i n) : (Y i n).HasDegree A.f (d i n)
  sound (i n) : (Y i n).Sound A.f

def NearData.NearSidesAt {A : Coeff S} (N : NearData A) {B : Shallow S} (x : A.Spec B.coeff) (φ : Lattices.Lat → ℝ) : Prop :=
  letI s : ℝ × ℝ := (1, Real.exp (-B.ξ))
  ∀ i, ∀ ε > 0, ∀ᶠ n in atTop, 2 * N.d i n ≤ s.1 * (2 - volume.real (level φ i)) + s.2 * (1 + volume.real (level φ i)) + ε ∧
    ∃ (M₀ : (N.Y i n).Meaning A.f) (M : ((N.Y i n).map x.point).Fibre B.f),
      (∀ (J : A.k.Sub Unit) A δ, M₀.Takes J A δ → M.Takes (x.point J) A δ) ∧ M.HasType B.Q s (level φ i) ε

structure Presented.Imitation {F K : Coeff S} (Y : Presented K.k S) (far : F.Hom K) where
  source : Y.source = ⊤
  (R T : Set Site)
  countable : R.Countable ∧ T.Countable
  disjoint : Disjoint R T
  on (n) : On (R ∪ Y.sites) (Y.rel n)
  g : ℕ → Equiv.Perm Site
  copies : Copies R Y.sites g
  subset (i) : g i '' Y.sites ⊆ T
  rel : ℕ → ℕ × ℕ → F.k.Sub Unit
  covers : Heights.Thick.Covers T K.f.range (fun j p => far.emb (rel j p)) fun p => perm (g p.1) (Y.rel p.2)

structure DegreeOneModuleWithFarModel (F : Coeff S) (v : ℝ) where
  K : Coeff S
  far : F.Hom K
  Y : Presented K.k S
  degree : Y.HasDegree K.f 1
  M : Y.Meaning K.f
  generates : M.Generates
  flat : ∃ μ ν, M.HasHull μ ν ∧ 0 < μ ∧ 0 ≤ ν ∧ v ≤ ν ^ 2 / μ
  imitation : Y.Imitation far

structure Sections (A : Coeff S) where
  sites : Set Site
  countable : sites.Countable
  source : A.k.Sub Unit
  on_source : On sites source
  Takes : A.k.Sub Unit → Ω.Sub Unit → ℝ → Prop

@[simps] def Presented.Meaning.sections {A : Coeff S} {Y : Presented A.k S} (M : Y.Meaning A.f) : Sections A :=
  ⟨Y.sites, Y.countable, Y.source, Y.on_source, M.Takes⟩

structure Sections.MapsTo {A B : Coeff S} (Z : Sections A) (g : A.k.Sub Unit → B.k.Sub Unit) (Z' : Sections B) : Prop where
  sites : Z.sites ⊆ Z'.sites
  source : Z'.source = g Z.source
  takes (J A δ) : On Z'.sitesᶜ A → Z.Takes J A δ → Z'.Takes (g J) A δ

def Sections.presented {A : Coeff S} (Z : Sections A) {u : ℝ} (p : 0 < u) : Presented A.k S :=
  { Z with base _ := ⊥, kernel _ := ⊥, off _ := ⟨Class.bot _, Class.bot _⟩, err _ := 0, unit := u, pos := p, rel _ := ⊥ }

abbrev Coeff.proj (A : Coeff S) (X : ℕ → Sys (Fun A.k)) : A.surf.SystemClass₂ := A.surf.proj (A.surf.V.family.cls X)

def Sections.Below {A : Coeff S} (Z : Sections A) {u : ℝ} (p : 0 < u) (α : A.surf.SystemClass₂) : Prop := ∃ X, (Z.presented p).IsModel A.f Z.Takes 1 X ∧ A.proj X ≼ α

structure DegreeOneModuleWithFarModel.At {F R : Coeff S} {v} (W : DegreeOneModuleWithFarModel F v) (far : F.Hom R) {B : Shallow S} (x : R.Spec B.coeff) (ψ : Lattices.Lat → ℝ) (θ : ℝ) where
  R₁ : Coeff S
  K₁ : Lin
  [tensor : Tensor K₁]
  [valued : ValuedField K₁]
  {σ : SitedFieldEmbedding B.K K₁}
  scales : IsScalingEmbedding σ 1
  deep : R.Hom R₁
  x₂ : R₁.Spec (B.map scales).coeff
  comm₂ : x₂.comp deep.spec = (B.toMap scales).spec.comp x
  Z : Sections R₁
  below {α} : Nef α → W.M.sections.Below W.Y.pos (W.far.cl α) → ∀ ε > 0, ∃ β, α ≼ β ∧ (∀ i, β.1 i ≤ α.1 i + ε) ∧ Z.Below W.Y.pos ((deep.comp far).cl β)
  Y₁ : Presented K₁ S
  unit : Y₁.unit = W.Y.unit
  M : Y₁.Fibre (σ.comp B.f)
  maps : Z.MapsTo (x₂.point ·) (M.sections (A := (B.map scales).coeff))
  spread : M.HasSpread θ
  degrees : M.HasDegrees (B.Q.map scales) (fun Λ => 1 - ψ Λ) (fun Λ => 1 + ψ Λ) (θ ^ 2)

structure FarData (F : Coeff S) where
  (c v : ℕ → ℝ)
  tendsto : Tendsto c atTop (𝓝[>] 0)
  volume : ∀ ε > 0, ∀ᶠ j in atTop, 1 - v j ≤ (1 + ε) * c j ^ 2
  W (j) : DegreeOneModuleWithFarModel F (v j)

def FarData.FarCongruenceAt {F R : Coeff S} (D : FarData F) (far : F.Hom R) {B : Shallow S} (x : R.Spec B.coeff) (ψ : Lattices.Lat → ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ j in atTop, ∃ θ > 0, θ ^ 2 ≤ ε * D.c j ∧ Nonempty ((D.W j).At far x (D.c j * ψ ·) θ)

structure IsType (φ : Lattices.Lat → ℝ) : Prop where
  measurable : Measurable φ
  bdd : Bdd φ
  mean : ∫ Λ, φ Λ = 0

variable (S) in
structure Classes where
  IsNear {R : Coeff S} {B : Shallow S} (x : R.Spec B.coeff) (φ : Lattices.Lat → ℝ) (η : R.surf.Prim) : Prop
  exists_near {A : Coeff S} (N : NearData A) {φ} : IsType φ → ∃ η, ∀ (B : Shallow S) (x : A.Spec B.coeff), N.NearSidesAt x φ → IsNear x φ η
  map {R R' : Coeff S} {B : Shallow S} {x : R.Spec B.coeff} (σ : R'.Hom R) {φ η} : IsNear (x.comp σ.spec) φ η → IsNear x φ (σ.prim η)
  unique {R : Coeff S} {B : Shallow S} {x : R.Spec B.coeff} {φ η η'} : IsNear x φ η → IsNear x φ η' → η = η'
  norm {R : Coeff S} {B : Shallow S} {x : R.Spec B.coeff} {φ η} : IsNear x φ η → ‖η‖ ^ 2 ≤ ∫ Λ, φ Λ ^ 2
  nef {φ} (r : ℝ) : IsType φ → ∀ᶠ a : ℝ in atTop, ∀ (R : Coeff S) (B : Shallow S) (x : R.Spec B.coeff) η, |B.ξ| ≤ r → IsNear x φ η →
    Nef ((fun _ => a, η) : R.surf.SystemClass₂) ∧ Nef ((fun _ => a, -η) : R.surf.SystemClass₂)
  reduce {R R' : Coeff S} {B : Shallow S} {x : R.Spec B.coeff} (y : R'.Spec R) {φ η'} : IsNear (x.comp y) φ η' → ∃ η, IsNear x φ η ∧
    ∀ (F : Coeff S) (e' : F.Hom R') (e : F.Hom R), y.comp e'.spec = e.spec → ∀ X, ⟪e'.prim X, η'⟫ = ⟪e.prim X, η⟫
  exists_far {F : Coeff S} (W : FarData F) : ∃ D : F.surf.Prim, ‖D‖ ≤ 1 ∧ ∀ (R : Coeff S) (far : F.Hom R) (B : Shallow S) (x : R.Spec B.coeff) ψ φ η,
    IsType ψ → W.FarCongruenceAt far x ψ → IsNear x φ η → ⟪far.prim D, η⟫ = Real.cosh (B.ξ / 2) * ∫ Λ, ψ Λ * φ Λ
  nef_of_near {F : Coeff S} {a : ℝ} {D : F.surf.Prim} : ‖D‖ < a →
    (∀ ε > 0, ∃ (R : Coeff S) (σ : F.Hom R) (η : _), Nef ((fun _ => a, η) : R.surf.SystemClass₂) ∧ ‖σ.prim D - η‖ ≤ ε) → Nef ((fun _ => a, D) : F.surf.SystemClass₂)

end RankTwoForms.Descent
