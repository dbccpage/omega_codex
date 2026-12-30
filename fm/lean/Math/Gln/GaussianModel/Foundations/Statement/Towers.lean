import Gln.GaussianModel.Foundations.Statement.Codes
import Gln.GaussianModel.Foundations.Statement.GaloisSystems
import Gln.GaussianModel.Foundations.CurveSquare.Defs

noncomputable section
namespace GaussianFoundations.Motives
open Filter Topology MeasureTheory Places Galois Set
open Integers (PrimePlace placesOver window locDist thickDist HoldsForMostPlaces SubspaceFamilyCondition Acts)
open Rules (IsOpenProfile mass comass)
open scoped ENNReal
variable {L : Lin} [World L] [Sheaves L] [Places L] (D : PrimeDivisors L Nat.Primes) {Z Z' : Flow}

abbrev _root_.GaussianFoundations.PrimeDivisors.ord (p : Nat.Primes) (v : L.Place) : ℝ := order (D.div p) v

def ReductionLE (v : L.Place) (a : ℝ) (X Y : L.Sub Unit) : Prop := locDist v a X Y = rk Y - rk X

def constIndicatorProfile (h : ℝ) (U : Set Z) : Z → ℝ := U.indicator fun _ => h

def stripOf (h ξ ι : ℝ) (g : Z.ker) : Z → ℝ := constIndicatorProfile h {z | Z.pos z ∈ Ioo ξ (ξ + ι) ∧ Z.phase z = g}

def IsShort (α : Z → ℝ) : Prop := ∃ ξ, ∀ z, 0 < α z → Z.pos z ∈ Icc ξ (ξ + 1 / 2)

def Equidistributed (θ : PrimePlace L → Z) : Prop := ∀ f : Z → ℝ, Continuous f → HasCompactSupport f →
  Tendsto (fun t => ∑' p : Nat.Primes, Real.log p / p * ∫ v, f (Z.real (-t) * θ (p, v)) ∂placesOver D p) atTop (𝓝 (∫ z, f z))

variable (Z) in
structure Curve where
  good : Set Nat.Primes
  eventually_good : ∀ᶠ p in cofinite, p ∈ good
  frob : PrimePlace L → Z
  measurable_frob : Measurable frob
  pos_frob (x) : Z.pos (frob x) = Real.log x.1
  sites : Set Site
  countable : sites.Countable
  K : ℕ → (Z → ℝ) → L.Sub Unit
  on_K (w ψ) : On sites (K w ψ)
  rk_K {w : ℕ} {ψ} : IsOpenProfile ψ → mass ψ < w → rk (K w ψ) = 1 - mass ψ / w
  K_sup {w : ℕ} {φ ψ} : IsOpenProfile φ → IsOpenProfile ψ → mass (φ ⊔ ψ) < w → K w (φ ⊔ ψ) = K w φ ⊓ K w ψ
  energy : (Z → ℝ) → ℝ≥0∞
  energy_smul {ψ} {h : ℝ} (u : Z) : IsOpenProfile ψ → 0 < h → energy (fun z => h * ψ (z * u⁻¹)) = .ofReal (h ^ 2 * Z.exp u) * energy ψ
  energy_band {h : ℝ} (a b : ℝ) : 0 < h → energy (constIndicatorProfile h (Z.pos ⁻¹' Ioo a b)) ≠ ∞
  energy_strip [Finite Z.ker] {h ι : ℝ} (ξ g) : 0 < h → ι ∈ Ioc 0 (1 / 2) → energy (stripOf h ξ ι g) ≠ ∞
  exists_smooth {φ : Z → ℝ} {ε : ℝ} : IsOpenProfile φ → Continuous φ → 0 < ε →
    ∃ ψ, IsOpenProfile ψ ∧ Continuous ψ ∧ energy ψ ≠ ∞ ∧ ∀ z, ψ z ∈ Icc (φ z - ε) (φ z)
  bdl_K {w : ℕ} {ψ} : IsOpenProfile ψ → mass ψ < w → (Bdl (K w ψ) ↔ energy ψ ≠ ∞)
  ht_K {w : ℕ} {ψ} : IsOpenProfile ψ → mass ψ < w → energy ψ ≠ ∞ → w * ht (K w ψ) = (w - mass ψ) * comass ψ + (energy ψ).toReal
  slopes_K {w : ℕ} {ψ X} : IsOpenProfile ψ → mass ψ < w → Bdl X → X ≤ K w ψ → comass ψ * rk X ≤ ht X
  crossing : ∀ p ∈ good, ∀ᵐ v ∂placesOver D p, ∀ (w : ℕ) (ψ α : Z → ℝ), IsOpenProfile ψ → IsOpenProfile α → IsShort α → mass ψ < w → ∀ h > 0,
    (∀ z, 0 < α z → α z + h / Z.exp z ≤ ψ (z * (frob (p, v))⁻¹)) → ReductionLE v (h * Real.log p / p * D.ord p v) (K w ψ) (K w α)
  conj_frob : ∀ p ∈ good, ∀ g : Z, (placesOver D p).map (fun v => g * frob (p, v) * g⁻¹) = (placesOver D p).map fun v => frob (p, v)
  equidistributed : Equidistributed D frob
  chain [Finite Z.ker] : ∀ p ∈ good, ∀ w : ℕ, 0 < w → ∃ T : ℝ → L.Sub Unit, Antitone T ∧ (∀ a, Neutral (T a) ∧ On sites (T a)) ∧
    (∀ a ∈ Icc (0 : ℝ) w, rk (T a) = 1 - a / w) ∧ ∀ᵐ v ∂placesOver D p, ∀ (a h ξ ι : ℝ) (g), 0 < h → ι ∈ Ioc 0 (1 / 2) →
      a ∈ Ioc (h * Real.log p) w → ReductionLE v ((a - h * Real.log p) * Real.exp ξ * D.ord p v) (T a) (K w (stripOf h ξ ι g))
  apart [Finite Z.ker] : ∀ p ∈ good, ∀ᵐ v ∂placesOver D p, ∀ (w n : ℕ) (h ξ ι : ℝ), 0 < h → ι ∈ Ioc 0 (1 / 2) → n * ι ≤ Real.log p →
    h * Real.log p < w → rk (Lin.Sub.inter fun i : Fin n × Z.ker => val v (K w (stripOf h (ξ + i.1 * ι) ι i.2))) = 1 - n * (h * ι) / w

class Curve.OneClass {D : PrimeDivisors L Nat.Primes} (c : Curve D Z) : Prop where
  out : ∀ p ∈ c.good, ∃ g, ∀ᵐ v ∂placesOver D p, IsConj g (c.frob (p, v))

variable (Z) in
structure FullCurve extends Curve D Z where
  energy_clopen {h : ℝ} (a b : ℝ) {U : Set Z} : 0 < h → IsClopen U → energy (constIndicatorProfile h (Z.pos ⁻¹' Ioo a b ∩ U)) ≠ ∞
  crossing_all : ∀ p ∈ good, ∀ᵐ v ∂placesOver D p, ∀ (w : ℕ) (ψ α : Z → ℝ), IsOpenProfile ψ → IsOpenProfile α → mass ψ < w → ∀ h > 0,
    (∀ z, 0 < α z → α z + h / Z.exp z ≤ ψ (z * (frob (p, v))⁻¹)) → ReductionLE v (h * Real.log p / p * D.ord p v) (K w ψ) (K w α)
  chain_all : ∀ p ∈ good, ∀ w : ℕ, 0 < w → ∃ T : ℝ → L.Sub Unit, Antitone T ∧ (∀ a, Neutral (T a) ∧ On sites (T a)) ∧
    (∀ a ∈ Icc (0 : ℝ) w, rk (T a) = 1 - a / w) ∧ ∀ᵐ v ∂placesOver D p, ∀ (a h ξ : ℝ) (α : Z → ℝ), IsOpenProfile α → mass α < w →
      0 < h → α ≤ constIndicatorProfile h (Z.pos ⁻¹' Ioo ξ (ξ + 1 / 2)) → a ∈ Ioc (h * Real.log p) w →
        ReductionLE v ((a - h * Real.log p) * Real.exp ξ * D.ord p v) (T a) (K w α)
  apart_all : ∀ p ∈ good, ∀ᵐ v ∂placesOver D p, ∀ (w : ℕ) (ξ : ℝ) (φ ψ : Z → ℝ), IsOpenProfile φ → IsOpenProfile ψ → mass (φ ⊔ ψ) < w →
    φ ⊓ ψ = 0 → (∀ z, 0 < (φ ⊔ ψ) z → Z.pos z ∈ Ioo ξ (ξ + Real.log p)) → val v (K w φ) ⊔ val v (K w ψ) = ⊤
  one_class : ∀ p ∈ good, ∃ g, ∀ᵐ v ∂placesOver D p, IsConj g (frob (p, v))

instance (c : FullCurve D Z) : c.OneClass := ⟨c.one_class⟩

structure IsCode (θ : PrimePlace L → Z) (x : Z → L.Sub Unit) : Prop where
  uniformContinuous : UniformContinuous x
  cheap : SubspaceFamilyCondition x
  crosses : ∀ ε > 0, ∃ h > 0, ∀ z, HoldsForMostPlaces D fun ω => thickDist D ω (h * Z.exp z) (x z) (x (z * (θ ω)⁻¹)) ≤ ε

structure Recurrent (A : ℝ → L.Sub Unit) : Prop where
  uniformContinuous : UniformContinuous A
  cheap : ∀ ε > 0, ∃ C, ∀ ξ, ∃ X, Bdl X ∧ dist X (A ξ) ≤ ε ∧ ht X ≤ C * Real.exp ξ
  recurs (Ξ : Finset ℝ) : ∀ ε > 0, ∀ ι > 0, ∃ h > 0, ∃ c > 0, ∀ᶠ P in atTop,
    c ≤ window D ι P {ω | ∀ ξ ∈ Ξ, thickDist D ω h (A ξ) (A (ξ - Real.log ω.1)) ≤ ε}

structure Frobenii where
  toFun : PrimePlace L → GalQ
  measurableSet {U} : IsOpen U → MeasurableSet (toFun ⁻¹' U)
  isFrobenius (p : Nat.Primes) : ∀ᵐ v ∂placesOver D p, ∃ σ, IsFrobenius p σ ∧ σ⁻¹ * toFun (p, v) ∈ inertia p
  exists_part (p) {U} : IsClopen U → ∃ V : L.Div, 0 ≤ V ∧ ∀ᵐ v, order V v = {v | toFun (p, v) ∈ U}.indicator (D.ord p) v

instance : CoeFun (Frobenii D) fun _ => PrimePlace L → GalQ := ⟨Frobenii.toFun⟩

variable (Z Z') in
structure Onto where
  hom : Z →ₜ* Z'
  surjective : Function.Surjective hom
  pos_hom (z) : Z'.pos (hom z) = Z.pos z

instance : CoeFun (Onto Z Z') fun _ => Z → Z' := ⟨fun q => q.hom⟩

def genus (E : Type*) [Field E] [NumberField E] : ℝ := 1 + Real.log (NumberField.rootDiscr E)

variable {D} in
structure Tower (F : Frobenii D) {N : SubField L} (ρ : Acts Z N) where
  frob : PrimePlace L → Z
  measurable_frob : Measurable frob
  pos_frob (x) : Z.pos (frob x) = Real.log x.1
  equidistributed : Equidistributed D frob
  isCode {X : L.Sub Unit} : N X → IsCode D frob fun z => ρ z X
  exists_lie {X : L.Sub Unit} {ε : ℝ} : N X → 0 < ε → ∃ (Z' : Flow) (q : Onto Z Z') (Y : L.Sub Unit), Z'.Lie ∧ N Y ∧ dist X Y < ε ∧ ∀ u, q u = 1 → ρ u Y = Y
  curve {Z' : Flow} : Onto Z Z' → Z'.Lie → FullCurve D Z'
  frob_curve {Z' : Flow} (q : Onto Z Z') (h x) : (curve q h).frob x = q (frob x)
  mem_K {Z' : Flow} (q : Onto Z Z') (h w ψ) : N ((curve q h).K w ψ)
  act_K {Z' : Flow} (q : Onto Z Z') (h u) {w : ℕ} {ψ} : IsOpenProfile ψ → mass ψ < w →
    ρ u ((curve q h).K w ψ) = (curve q h).K w fun z => ψ (z * (q u)⁻¹)
  energy : (Z → ℝ) → ℝ≥0∞
  energy_curve {Z' : Flow} (q : Onto Z Z') (h) {ψ} : IsOpenProfile ψ → (curve q h).energy ψ = energy (ψ ∘ q)
  inertia : Nat.Primes → Subgroup Z
  pos_inertia (p) : ∀ u ∈ inertia p, Z.pos u = 0
  good_iff {Z' : Flow} (q : Onto Z Z') (h p) : p ∈ (curve q h).good ↔ ∀ u ∈ inertia p, q u = 1
  galois : Z →ₜ* GalQ
  surjective : Function.Surjective galois
  galois_frob (p) : ∀ᵐ v ∂placesOver D p, galois (frob (p, v)) = F (p, v)
  galois_inertia (p : Nat.Primes) : ∀ u ∈ inertia p, galois u ∈ Motives.inertia p
  energy_strip : ∃ C : ℝ, ∀ (E : IntermediateField ℚ Qbar) [NumberField E] [IsGalois ℚ E] (g : GalQ) (ξ : ℝ), ∀ h > 0, ∀ ι ∈ Ioc (0 : ℝ) (1 / 2),
    let ψ := constIndicatorProfile h {z | Z.pos z ∈ Ioo ξ (ξ + ι) ∧ g⁻¹ * galois z ∈ E.fixingSubgroup}
    energy ψ ≤ .ofReal (C * h * comass ψ * (genus E + Real.log ι⁻¹))

variable {D} in
def LiesAlong {N : SubField L} (ρ : Acts Z N) (A : ℝ → L.Sub Unit) : Prop := N (A 0) ∧
  ∃ z : ℝ → Z, Continuous z ∧ (∀ s t, z (s + t) = z s * z t) ∧ ∀ ξ, Z.pos (z ξ) = ξ ∧ A ξ = ρ (z ξ) (A 0)

end GaussianFoundations.Motives
