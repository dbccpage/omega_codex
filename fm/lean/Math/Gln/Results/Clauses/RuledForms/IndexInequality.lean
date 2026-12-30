import Mathlib

noncomputable section

open NumberField IsDedekindDomain MeasureTheory Set
open scoped NumberField.AdeleRing

namespace MainClauses.RuledForms

universe u

structure RuledForm (𝒩 : Type*) [AddCommGroup 𝒩] [Module ℝ 𝒩] where
  T : LinearMap.BilinForm ℝ 𝒩
  symm : ∀ D D', T D D' = T D' D
  z : 𝒩
  z' : 𝒩
  z_sq : T z z = 0
  z'_sq : T z' z' = 0
  z_mul_z' : T z z' = 1

namespace RuledForm

variable {𝒩 : Type*} [AddCommGroup 𝒩] [Module ℝ 𝒩] (R : RuledForm 𝒩)

def firstDegree (D : 𝒩) : ℝ := R.T D R.z'

def secondDegree (D : 𝒩) : ℝ := R.T D R.z

def primitivePart (D : 𝒩) : 𝒩 := D - R.firstDegree D • R.z - R.secondDegree D • R.z'

def defect (D D' : 𝒩) : ℝ := R.firstDegree D * R.secondDegree D' + R.secondDegree D * R.firstDegree D' - R.T D D'

def Index : Prop := ∀ D, 0 ≤ R.defect D D

end RuledForm

inductive Place (F : Type u) [Field F] : Type u
  | inf (w : InfinitePlace F)
  | fin (v : HeightOneSpectrum (𝓞 F))

variable {F : Type u} [Field F] [NumberField F]

def resCard (v : HeightOneSpectrum (𝓞 F)) : ℝ := (Ideal.absNorm v.asIdeal : ℝ)

def logNormDifferent (v : HeightOneSpectrum (𝓞 F)) : ℝ :=
  (multiplicity v.asIdeal (differentIdeal ℤ (𝓞 F)) : ℝ) * Real.log (resCard v)

namespace Place

def Completion : Place F → Type u
  | .inf w => w.Completion
  | .fin v => v.adicCompletion F

instance : (v : Place F) → NormedField v.Completion
  | .inf w => (inferInstance : NormedField w.Completion)
  | .fin v => (inferInstance : NormedField (v.adicCompletion F))

instance (v : Place F) : MeasurableSpace v.Completion := borel _

instance (v : Place F) : BorelSpace v.Completion := ⟨rfl⟩

def module : (v : Place F) → v.Completion → ℝ
  | .inf w, y => ‖y‖ ^ w.mult
  | .fin _, y => ‖y‖

def IsFiniteHaar (v : HeightOneSpectrum (𝓞 F)) (μ : Measure (Place.fin v).Completion) : Prop :=
  μ.IsAddHaarMeasure ∧ μ (Metric.sphere 0 1) = ENNReal.ofReal (Real.log (resCard v))

open Classical in
def localAdditiveHaarMeasure : (v : Place F) → Measure v.Completion
  | .inf w =>
    if hw : w.IsReal then
      (2 : ENNReal)⁻¹ • Measure.comap
        (fun y : (Place.inf w).Completion =>
          InfinitePlace.Completion.extensionEmbeddingOfIsReal hw y) volume
    else
      (ENNReal.ofReal Real.pi)⁻¹ • Measure.comap
        (fun y : (Place.inf w).Completion => InfinitePlace.Completion.extensionEmbedding w y) volume
  | .fin v => Classical.epsilon (IsFiniteHaar v)

def multiplicativeHaarMeasure (v : Place F) : Measure v.Completion :=
  v.localAdditiveHaarMeasure.withDensity fun y => ENNReal.ofReal (v.module y)⁻¹

open Classical in
def kernel : (v : Place F) → v.Completion → ℝ → v.Completion → ℝ
  | .inf w, γ, κ, u =>
    if w.IsReal then (Real.sqrt (‖u - γ‖ ^ 2 + κ ^ 2))⁻¹ else (‖u - γ‖ ^ 2 + κ ^ 2)⁻¹
  | .fin _, γ, κ, u => (max ‖u - γ‖ κ)⁻¹

open Classical in
def nearLength (v : Place F) (γ : v.Completion) (κ : ℝ) : ℝ :=
  if κ ≤ ‖γ‖ / 4 then ∫ u in Metric.ball γ (‖γ‖ / 4), v.kernel γ κ u ∂v.localAdditiveHaarMeasure else 0

open Classical in
def single : (v : Place F) → v.Completion → 𝔸[F]
  | .inf w, y => (Pi.single (M := fun w : InfinitePlace F => w.Completion) w y, 0)
  | .fin v, y =>
    (0, RestrictedProduct.single
      (fun w : HeightOneSpectrum (𝓞 F) => w.adicCompletionIntegers F) v y)

def idele : (v : Place F) → v.Completionˣ → 𝔸[F]ˣ
  | .inf w, u => IdeleGroup.ofCompletion (𝓞 F) F w u
  | .fin v, u => IdeleGroup.ofAdicCompletion (𝓞 F) F v u

def DividesLevel (N : ℕ) : Place F → Prop
  | .inf _ => True
  | .fin v => (N : 𝓞 F) ∈ v.asIdeal

def period : Place F → ℝ
  | .inf _ => Real.exp 1
  | .fin v => resCard v

def weilTerm : (v : Place F) → (v.Completion → ℝ) → ℝ
  | .inf w, g =>
    (∫ u, (g u - (Metric.closedBall 1 1).indicator (fun _ => g 1) u)
        / (Place.inf w).module (u - 1) ∂(Place.inf w).localAdditiveHaarMeasure)
      + w.mult * (Real.log (2 * Real.pi) + Real.eulerMascheroniConstant) * g 1
  | .fin v, g =>
    (∫ u in (Metric.sphere 0 1)ᶜ, g u / ‖u - 1‖ ∂(Place.fin v).localAdditiveHaarMeasure)
      + (∫ u in Metric.sphere 0 1, (g u - g 1) / ‖u - 1‖ ∂(Place.fin v).localAdditiveHaarMeasure)
      - g 1 * logNormDifferent v

def ClosedDiscOfRadius (v : Place F) (κ : ℝ) : Type u :=
  {B : Set v.Completion // ∃ γ, B = Metric.closedBall γ κ}

def ClosedDiscOfRadius.centre {v : Place F} {κ : ℝ} (B : v.ClosedDiscOfRadius κ) : v.Completion := B.2.choose

open Classical in
def leafEnergy : (v : Place F) → (e₁ e₂ : v.Completion → ℝ → ℝ) → ℝ
  | .inf w, e₁, e₂ =>
    if hw : w.IsReal then
      let c : ℝ → (Place.inf w).Completion :=
        fun a => (InfinitePlace.Completion.ringEquivRealOfIsReal hw).symm a
      2⁻¹ * ∫ a : ℝ, ∫ κ in Ioi (0 : ℝ),
        (deriv (fun a => e₁ (c a) κ) a * deriv (fun a => e₂ (c a) κ) a
          + deriv (e₁ (c a)) κ * deriv (e₂ (c a)) κ) * κ
    else
      let c : ℝ → ℝ → (Place.inf w).Completion := fun a b =>
        (InfinitePlace.Completion.ringEquivComplexOfIsComplex
          (InfinitePlace.not_isReal_iff_isComplex.1 hw)).symm ⟨a, b⟩
      (2 * Real.pi)⁻¹ * ∫ a : ℝ, ∫ b : ℝ, ∫ κ in Ioi (0 : ℝ),
        (deriv (fun a => e₁ (c a b) κ) a * deriv (fun a => e₂ (c a b) κ) a
          + deriv (fun b => e₁ (c a b) κ) b * deriv (fun b => e₂ (c a b) κ) b
          + deriv (e₁ (c a b)) κ * deriv (e₂ (c a b)) κ) * κ
  | .fin v, e₁, e₂ =>
    ∫ t in Ioi (0 : ℝ), ∑' B : (Place.fin v).ClosedDiscOfRadius t⁻¹,
      deriv (fun t => e₁ B.centre t⁻¹) t * deriv (fun t => e₂ B.centre t⁻¹) t

end Place

variable (F) in
def PrimeTo (N : ℕ) : Type u :=
  {v : HeightOneSpectrum (𝓞 F) // ¬(Place.fin v).DividesLevel N}

def fibreIntegral (v : Place F) (φ : 𝔸[F] → ℝ) : ℝ := ∫ y, φ (v.single y) ∂v.multiplicativeHaarMeasure

def thetaSum (φ : 𝔸[F] → ℝ) (a : 𝔸[F]ˣ) : ℝ := ∑' t : F, φ (a * algebraMap F 𝔸[F] t)

inductive ModelComb : Type
  | node (i : ℤ)
  | edge (i : ℤ) (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1)
  | tooth (i : ℤ) (s : ℝ) (hs : 0 < s)

namespace ModelComb

open Classical in
def edgePt (i : ℤ) (r : ℝ) : ModelComb :=
  if hr : r ∈ Ioo (0 : ℝ) 1 then .edge i r hr else if r ≤ 0 then .node i else .node (i + 1)

def toothPoint (i : ℤ) (s : ℝ) : ModelComb := if hs : 0 < s then .tooth i s hs else .node i

def shift (n : ℤ) : ModelComb → ModelComb
  | .node i => .node (i + n)
  | .edge i r hr => .edge (i + n) r hr
  | .tooth i s hs => .tooth (i + n) s hs

def trunk : Set ModelComb := {p | ∃ i r, p = edgePt i r}

def slopeUp (f : ℝ → ℝ) (x : ℝ) : ℝ := derivWithin f (Ici x) x

def slopeDown (f : ℝ → ℝ) (x : ℝ) : ℝ := -derivWithin f (Iic x) x

def edgeWeight (q : ℝ) (i : ℤ) : ℝ := q ^ (-i) / (q - 1)

def toothWeight (q : ℝ) (i : ℤ) : ℝ := q ^ (-i) * Real.log q

def laplacian (q : ℝ) (η : ModelComb → ℝ) : ModelComb → ℝ
  | .node i =>
    edgeWeight q i * slopeUp (fun r => η (edgePt i r)) 0
      + edgeWeight q (i - 1) * slopeDown (fun r => η (edgePt (i - 1) r)) 1
      + toothWeight q i * slopeUp (fun s => η (toothPoint i s)) 0
  | .edge i r _ =>
    edgeWeight q i * (slopeUp (fun r => η (edgePt i r)) r + slopeDown (fun r => η (edgePt i r)) r)
  | .tooth i s _ =>
    toothWeight q i
      * (slopeUp (fun s => η (toothPoint i s)) s + slopeDown (fun s => η (toothPoint i s)) s)

def AffineOn (f : ℝ → ℝ) (I : Set ℝ) : Prop := ∃ c d : ℝ, ∀ x ∈ I, f x = c * x + d

def PiecewiseAffineOn (f : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∃ B : Finset ℝ, ∀ a b, Icc a b ⊆ I → (∀ x ∈ B, x ∉ Ioo a b) → AffineOn f (Icc a b)

def IsHarmonic (q : ℝ) (η : ModelComb → ℝ) : Prop :=
  ∀ i, AffineOn (fun r => η (edgePt i r)) (Icc 0 1) ∧ AffineOn (fun s => η (toothPoint i s)) (Ici 0)
    ∧ laplacian q η (.node i) = 0

def IsPiecewiseAffine (η : ModelComb → ℝ) : Prop :=
  ∀ i, PiecewiseAffineOn (fun r => η (edgePt i r)) (Icc 0 1)
    ∧ PiecewiseAffineOn (fun s => η (toothPoint i s)) (Ici 0)

def IsTent (η : ModelComb → ℝ) : Prop :=
  IsPiecewiseAffine η
    ∧ ∃ M : ℕ, ∀ i : ℤ, ∀ x : ℝ,
      ((M : ℤ) < |i| → η (edgePt i x) = 0 ∧ η (toothPoint i x) = 0)
        ∧ ((M : ℝ) < x → η (toothPoint i x) = 0)

end ModelComb

end MainClauses.RuledForms
