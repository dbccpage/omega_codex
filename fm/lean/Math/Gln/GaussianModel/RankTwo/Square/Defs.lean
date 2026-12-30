import Gln.GaussianModel.RankTwo.Square.NormalClosure.Defs

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Integers GaussianFoundations.Places GaussianFoundations.Graphs Lin.Sub Filter Topology MeasureTheory Set Real

variable {L : Lin} [World L] [Sheaves L] [Places L] {ι : Type} [Finite ι]

structure Square (Θ : Integers.Theta L) where
  curve : Curve L posFlow
  code (z) : curve.A z = Θ.A (posFlow.out z)
  O : Θ.Over
  normal : Square.Normal O curve

namespace Square

structure Profile (φ : Posn → ℝ) : Prop where
  nonneg (σ) : 0 ≤ φ σ
  integrable : Integrable φ
  compact : HasCompactSupport φ

def mass (φ : Posn → ℝ) : ℝ := ∫ σ, φ σ
def comass (φ : Posn → ℝ) : ℝ := ∫ σ : Posn, exp σ.1 * φ σ
def shift (t : Posn) (φ : Posn → ℝ) : Posn → ℝ := fun σ => φ (σ - t)
def adj (φ : Posn → ℝ) : Posn → ℝ := fun σ => exp (-σ.1) * φ (-σ)
def strip (ξ : Posn) (ℓ h : ℝ) : Posn → ℝ := (boxAt ξ ℓ).indicator fun _ => h
def slabStrip (ξ : Posn) (a b h : ℝ) : Posn → ℝ := (positionBox ξ a b).indicator fun _ => h

structure Thin (δ : ℝ) (φ : Posn → ℝ) : Prop extends Profile φ where
  pos : 0 < mass φ
  le (σ) : φ σ ≤ δ
  near {σ} : φ σ ≠ 0 → ‖σ‖ ≤ δ

def thin : Filter (Posn → ℝ) := ⨅ δ > 0, 𝓟 {φ | Thin δ φ}

def Thicker (d : Posn) (τ : ℝ) (ψ φ : Posn → ℝ) : Prop := ∀ᵐ σ : Posn, φ (σ + d) ≠ 0 → φ (σ + d) + τ * exp (-min σ.1 (σ + d).1) ≤ ψ σ

def cross (d : Posn) (ψ φ : Posn → ℝ) : ℝ := ∫ σ : Posn, exp (min σ.1 (σ + d).1) * ψ σ * φ (σ + d)

variable {Θ : Integers.Theta L} (Q : Square Θ)

def E (φ : Posn → ℝ) : ℝ := Q.curve.square.E (φ ∘ posFlow.out)
def Tame (φ : Posn → ℝ) : Prop := Q.curve.square.Fin (φ ∘ posFlow.out)

structure Factor where
  raw : Rules.Factor Q.curve.square

namespace Factor
variable {Q} (F G : Q.Factor)

def width : ℝ := F.raw.width
def sites : Set Site := F.raw.sites
def T (w : ℝ) : L.Sub Unit := F.raw.T w
def K (φ : Posn → ℝ) : L.Sub Unit := F.raw.K (φ ∘ posFlow.out)
def D (φ : Posn → ℝ) : L.Sub Unit := G.raw.Γ (F.K φ)

def jets (φ : Posn → ℝ) (U A : L.Sub ι) : ℝ := F.width * exc U (A ⊔ (F.K φ).pow ι) / mass φ

def Uniform (M ε r : ℝ) (U : L.Sub ι) : Prop := ∀ χ φ, Profile χ → Profile φ → mass χ + mass φ ≤ M →
  |F.width * exc (U ⊓ (F.K χ).pow ι) ((F.K (χ + φ)).pow ι) - r * mass φ| ≤ ε * mass φ

def marked {α : Type} (s : Finset α) (φ : α → Posn → ℝ) (A : α → L.Sub ι) (w : ℝ) : L.Sub ι :=
  (F.T w).pow ι ⊓ s.inf fun a => A a ⊔ (F.K (φ a)).pow ι

end Factor

class Kernels : Prop where
  comass_le_ht {ι : Type} [Finite ι] (F : Q.Factor) {φ} {X : L.Sub ι} : Profile φ → Bdl X → X ≤ (F.K φ).pow ι → comass φ * rk X ≤ ht X
  strips : ∃ C > 0, ∀ (ξ : Posn) ℓ h, 0 ≤ ℓ → ℓ ≤ 1 → 0 ≤ h → Q.Tame (strip ξ ℓ h) ∧ Q.E (strip ξ ℓ h) ≤ C * exp ξ.1 * h ^ 2
  slopes_jets : ∀ ε > 0, ∃ δ > 0, ∀ (F : Q.Factor) w (ξ : Posn) ℓ h, 0 < w → w ≤ F.width → 0 < ℓ → ℓ ≤ δ → 0 < h → h ≤ δ * w →
    SlopesGe 0 (F.K (strip ξ ℓ h) ⊓ F.T w) (F.T w) ((1 - ε) * w * exp ξ.1)

class Crossings where
  unit : PrimePlace L → ℝ
  unit_nonneg (x) : 0 ≤ unit x
  measurable_unit (p) : Measurable fun v => unit (p, v)
  integrable_unit (p) : Integrable fun v => unit (p, v)
  integral_unit : ∀ᶠ p : RayPrime in cofinite, ∫ v, unit (p, v) = log p
  integral_unit_le (p : RayPrime) : ∫ v, unit (p, v) ≤ log p
  prime_eq {p q v} : 0 < unit (p, v) → 0 < unit (q, v) → p = q
  comparable : ∀ ε > 0, ∃ c > 0, ∀ᶠ p : RayPrime in cofinite,
    placesOver Θ.primes p {v | unit (p, v) / (log p * order (Θ.primes.div p) v) ∉ Icc c c⁻¹} ≤ ε
  vanishes (F : Q.Factor) {x : PrimePlace L} {χ ψ φ τ w} (n : ℤ) : 0 < unit x → Profile χ → Profile ψ → Profile φ → w ≤ F.width →
    Thicker (n • x.1.frob) τ ψ φ → excessUpToDepth (F.K (χ + ψ) ⊓ F.T w) (F.K (χ + φ) ⊓ F.T w) x.2 (τ * unit x) = 0
  length (F : Q.Factor) {x : PrimePlace L} {χ ψ φ w a} : 0 < unit x → Profile χ → Profile ψ → Profile φ → BddAbove (range φ) → ψ ⊓ φ = 0 →
    mass (χ + ψ + φ) ≤ w → w ≤ F.width → 0 ≤ a →
    a * mass φ - F.width * excessUpToDepth (F.K (χ + ψ) ⊓ F.T w) (F.K (χ + φ) ⊓ F.T w) x.2 a ≤ unit x * ∑' n : ℤ, cross (n • x.1.frob) ψ φ

class Division : Prop where
  out {ι α : Type} [Finite ι] (F : Q.Factor) {s : Finset α} {φ ψ w} {A : α → L.Sub ι} : Profile ψ → w ≤ F.width →
    (∀ a ∈ s, Profile (φ a) ∧ φ a ⊓ ψ = 0 ∧ On F.sitesᶜ (A a)) → rk (F.marked s φ A w ⊓ (F.K ψ).pow ι) = rk (F.marked s φ A (w - mass ψ))

variable [Q.Crossings]

abbrev unit : PrimePlace L → ℝ := Crossings.unit Q

def reductionRankModulo (x : PrimePlace L) (θ : ℝ) (X Y : L.Sub ι) : ℝ := excessUpToDepth X Y x.2 (θ * Q.unit x) / (θ * Q.unit x)

def large : Filter (PrimePlace L) := comap Prod.fst cofinite ⊓ 𝓟 {x | 0 < Q.unit x}

def hugeFor (P : Galois.SubField L) : Filter (PrimePlace L) :=
  Q.large ⊓ ⨅ (n : ℕ) (X : L.Sub (Fin n)) (Y : L.Sub (Fin n)) (θ : ℝ) (_ : P X ∧ P Y ∧ 0 < θ), comap (Q.reductionRankModulo · θ X Y) (𝓝 (exc X Y))

abbrev huge : Filter (PrimePlace L) := Q.hugeFor ⊤

end Square
end RankTwoForms
