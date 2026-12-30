import Gln.GaussianModel.RankTwo.Lift.NearModule.Limit.Defs
import Gln.GaussianModel.RankTwo.Lift.NearModule.Limit.SlowGrowthDiagonals
import Gln.GaussianModel.RankTwo.Lift.NearModule.Series.Defs
import Gln.GaussianModel.RankTwo.Heights.Sizes.ExplicitLegs
import Gln.GaussianModel.RankTwo.Points.Legs.CanonicalQuadrics

noncomputable section
namespace RankTwoForms.Lift.Near
open GaussianFoundations GaussianFoundations.Galois Maass Planes Points Descent Arithmetic Filter MeasureTheory Real

variable {τ : Scale} {L Ω : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {Θ : Integers.Theta L} (Q : Square Θ) [Q.Crossings]
  [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {Y : Coordinate W} (R : S.Realises Y)

def HasReference [HasCopies L] : Prop := ∃ᶠ F in typicalFar W, ∃ (E : Lin) (_ : Tensor E) (_ : Complete E) (_ : IsRich E) (j : SitedFieldEmbedding S.const.lin E)
  (𝒢 : Heights.Ground Q R j) (ℬ : 𝒢.AtPrime F) (γ : _) (g : (F.sample R ((ℬ.emb 0).comp j)).IsGeneric γ) (c : ℝ) (l : (0 : ℝ) < 1),
    Concrete 𝒢 (ℬ.legs g l) c ∧ HasDemands (ℬ.legs g l)

abbrev presented {k : Lin} [Tensor k] (s : Shape S) (ξ : ℝ) (rel : ℕ → k.Sub Unit) : Presented k S := ⟨s, ⊤, Class.top _, exp ξ / 2, by positivity, rel⟩

structure Works {N : Coeff S} (X : Presented N.k S) {B : Shallow S} (x : N.Spec B.coeff) (V : Set Lattices.Lat) : Prop where
  degree : X.HasDegree N.f ((2 - volume.real V + (1 + volume.real V) / exp B.ξ) / 2)
  out : ∃ (M₀ : X.Meaning N.f) (M : (X.map x.point).Fibre B.f), M₀.Generates ∧ (∀ (J : N.k.Sub Unit) A δ, M₀.Takes J A δ → M.Takes (x.point J) A δ) ∧
    ∀ ε > 0, M.HasSides B.Q V (1 / (1 + ε)) (2 / exp B.ξ / (1 + ε)) ε ∧ M.HasSides B.Q Vᶜ (2 / (1 + ε)) (1 / exp B.ξ / (1 + ε)) ε

def HasSeries (t d : ℕ → ℝ) : Prop := ∀ V, MeasurableSet V → volume.real V ∈ Set.Ioo 0 1 →
  ∃ (α : Type) (_ : Countable α) (J : α → ℕ → Posn → L.Sub Unit), (∀ a, Q.Rational Θ.field atTop t (J a)) ∧ (∀ a n σ, On (zone 0 ∪ reserved ∪ zone 6) (J a n σ)) ∧
    ∃ s ∈ typicalFar W, ∃ u ∈ usual Θ t, ∀ ξ : LogLeg, ∃ (shape : Shape S) (a : ℕ → α),
      ∀ (P : Arithmetic.Path W) (B : P.Chosen R (Canonical R)) (n : P.I → ℕ) (A : B.Residue Q (d ∘ n)) (N : Coeff S) (e : N.Hom A.toCoeff) (rel : ℕ → _),
        P.toFar ∈ s → P.ξ = ξ → Tendsto n P.𝒰 atTop → (∀ᶠ i in P.𝒰, (n i, P.x i) ∈ u) →
          (∀ k, e.emb (rel k) = A.red (ulim P.𝒰 fun i => J (a k) (n i) (P.p i).frob)) → Works (presented shape ξ.1 rel) (A.spec.comp e.spec) V

end RankTwoForms.Lift.Near
