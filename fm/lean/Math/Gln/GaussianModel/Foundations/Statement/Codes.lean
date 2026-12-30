import Gln.GaussianModel.Foundations.Defs.Code
import Gln.GaussianModel.Foundations.Places.Values
import Gln.GaussianModel.Foundations.Galois.Defs
import Gln.GaussianModel.Foundations.Slopes.Height

noncomputable section
namespace GaussianFoundations.Integers
open Lin.Sub Filter Topology MeasureTheory Galois Places
variable {L : Lin} [World L] {ι : Type} [Finite ι] {Z : Flow}

def constants (L : Lin) [World L] : SubField L := ⟨Neutral, closed_neutral, fun g _ => (neutral_perm g).2⟩

def fieldOf {I : Type} (A : I → L.Sub ι) : SubField L := constants L ⊔ ⨆ z, .single (A z)

structure Acts (Z : Flow) (F : SubField L) where
  toFun : Z → PartialFieldEmb F L
  constants_le : constants L ≤ F
  mem {ι : Type} [Finite ι] (u) {X : L.Sub ι} : F X → F (toFun u X)
  one_apply {ι : Type} [Finite ι] {X : L.Sub ι} : F X → toFun 1 X = X
  mul_apply {ι : Type} [Finite ι] (u u') {X : L.Sub ι} : F X → toFun (u * u') X = toFun u' (toFun u X)
  continuous {ι : Type} [Finite ι] {X : L.Sub ι} : F X → Continuous fun u => toFun u X
  const {ι : Type} [Finite ι] (u) {X : L.Sub ι} : Neutral X → toFun u X = X

instance {F : SubField L} : CoeFun (Acts Z F) fun _ => Z → PartialFieldEmb F L := ⟨Acts.toFun⟩

def symmetries (A : Z → L.Sub ι) : Set Z :=
  {u | ∃ τ : PartialFieldEmb (fieldOf A) L, (∀ (κ : Type) [Finite κ] (X : L.Sub κ), Neutral X → τ X = X) ∧ ∀ z, τ (A z) = A (z * u)}

def FiniteHeight (A : Z → L.Sub ι) : Prop := ∃ C, ∀ z, Bdl (A z) ∧ ht (A z) ≤ C * Z.exp z

def SubspaceFamilyCondition (A : Z → L.Sub ι) : Prop := ∀ ε > 0, ∃ C, ∀ z, ∃ X, Bdl X ∧ dist X (A z) ≤ ε ∧ ht X ≤ C * Z.exp z

structure Theta (L : Lin) [World L] where
  primes : PrimeDivisors L Nat.Primes
  A : ℝ → L.Sub Unit
  uniformContinuous : UniformContinuous A
  ht_le : ∃ C, ∀ t, Bdl (A t) ∧ ht (A t) ≤ C * Real.exp t
  congruent : ∃ C, ∀ h > 0, ∀ᶠ p : Nat.Primes in cofinite, ∀ t, ∀ j ≥ (1 : ℕ),
    distAt ((h * Real.exp t * Real.log p) • primes.div p) (A (t + j * Real.log p)) (A t) ≤ C * h
  exists_ne : ∃ s t, A s ≠ A t

def Theta.field (Θ : Theta L) : SubField L := fieldOf Θ.A

structure Above (Θ : Theta L) (Z : Flow) where
  field : SubField L
  act : Acts Z field
  le : Θ.field ≤ field
  act_theta (u t) : act u (Θ.A t) = Θ.A (t + Z.pos u)

structure Cover (Θ : Theta L) (Z : Flow) extends Above Θ Z where
  faithful (g) : Z.pos g = 0 → (∀ (ι : Type) [Finite ι] (X : L.Sub ι), field X → act g X = X) → g = 1
  fixed {ι : Type} [Finite ι] {X : L.Sub ι} : field X → (∀ g, Z.pos g = 0 → act g X = X) → Θ.field X

variable [Sheaves L] [Places L]

instance instMeasurableSpacePrimes : MeasurableSpace Nat.Primes := ⊤

abbrev PrimePlace (L : Lin) [World L] [Sheaves L] [Places L] := Nat.Primes × L.Place

def placesOver (D : PrimeDivisors L Nat.Primes) (p : Nat.Primes) : Measure L.Place :=
  volume.withDensity fun v => .ofReal (order (D.div p) v)

def window (D : PrimeDivisors L Nat.Primes) (ℓ P : ℝ) : Measure (PrimePlace L) :=
  .sum fun p : {p : Nat.Primes // Real.log p ∈ Set.Ico P (P + ℓ)} => ENNReal.ofReal (Real.log p.1 / p.1) • (placesOver D p).map (Prod.mk p.1)

def locDist (v : L.Place) (a : ℝ) (X Y : L.Sub ι) : ℝ :=
  ∫ t in (0 : ℝ)..1, (2 * (Nat.card ι - tailOf (.fst + .snd) (X.prod Y) v (t * a)) - rk X - rk Y)

def thickDist (D : PrimeDivisors L Nat.Primes) (x : PrimePlace L) (h : ℝ) (X Y : L.Sub ι) : ℝ :=
  locDist x.2 (h * (Real.log x.1 / x.1 * order (D.div x.1) x.2)) X Y

structure Classes (D : PrimeDivisors L Nat.Primes) (Z : Flow) where
  given : Set (PrimePlace L)
  cls : PrimePlace L → Z
  measurableSet : MeasurableSet given
  measurable : Measurable cls
  pos_cls (x) : Z.pos (cls x) = Real.log x.1
  length : ℝ
  heavy : ∃ c > 0, ∀ᶠ P in atTop, c ≤ window D length P given

def HoldsForMostPlaces (D : PrimeDivisors L Nat.Primes) (Q : PrimePlace L → Prop) : Prop := ∀ ℓ, Tendsto (fun P => window D ℓ P {x | ¬Q x}) atTop (𝓝 0)

namespace Classes
variable {D : PrimeDivisors L Nat.Primes} (θ : Classes D Z)

def Crosses (A : Z → L.Sub ι) : Prop := ∀ ε > 0, ∃ h > 0, ∀ z, ∀ᶠ P in atTop,
  window D θ.length P {x ∈ θ.given | ε < thickDist D x (h * Z.exp z) (A z) (A (z * (θ.cls x)⁻¹))} ≤ .ofReal ε

structure IsCode (A : Z → L.Sub ι) : Prop where
  uniformContinuous : UniformContinuous A
  cheap : SubspaceFamilyCondition A
  crosses : θ.Crosses A

def Full : Prop := HoldsForMostPlaces D (· ∈ θ.given)

end Classes

def Faithful (A : Z → L.Sub ι) : Prop := ∀ g, Z.pos g = 0 → (∀ z, A (z * g) = A z) → g = 1

def Acts.periods {F : SubField L} (ρ : Acts Z F) (v : L.Place) : Set Z :=
  {u | ∀ (ι : Type) [Finite ι] (B : L.Sub ι), F B → val v (ρ u B) = val v B}

end GaussianFoundations.Integers
