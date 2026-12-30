import Gln.GaussianModel.QuaternionForms.Plane.Defs.Translates

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Metric
variable {E : Type} [VField E] [HasLimits E] {ι : Type} [Fintype ι]

def Plane.push (P : Plane E) (a : ℂ → E) (x : Spot E) : E := directIntegralInMeasure (P.pos x) a

structure Plane.Holo (P : Plane E) (r : ℝ) (a : ℂ → E) : Prop where
  isFun : IsFun (ball 0 r) a
  limit (g : 𝔖) (t t' : ℝ) : g • P ⫫ (ball 0 r).domRestrict a → Real.exp (-t) < r → MeanLimit powerSeriesMonomial {x | x.depth ∈ Icc t t'} ((g • P).push a)

def polydisc (r : ι → ℝ) : Set (ι → ℂ) := {z | ∀ i, ‖z i‖ < r i}

def polyPos (P : ι → Plane E) (x : ι → Spot E) : Label E (ι → ℂ) := jointLabel fun i => (P i).pos (x i)

def polyPush (P : ι → Plane E) (a : (ι → ℂ) → E) (x : ι → Spot E) : E := directIntegralInMeasure (polyPos P x) a

structure FreshCopies {γ : Type*} [MulAction 𝔖 γ] (P P' : ι → Plane E) (z : γ) : Prop where
  copy (i : ι) : ∃ g : 𝔖, g • P i = P' i
  pairwise : Pairwise (P' · ⫫ P' ·)
  apart (i : ι) : P' i ⫫ z

structure PolyHolo (P : ι → Plane E) (r : ι → ℝ) (a : (ι → ℂ) → E) : Prop where
  isFun : IsFun (polydisc r) a
  limit (P' : ι → Plane E) (t t' : ι → ℝ) : FreshCopies P P' ((polydisc r).domRestrict a) → (∀ i, Real.exp (-t i) < r i) →
    MeanLimit mvPowerSeriesMonomial {x | ∀ i, (x i).depth ∈ Icc (t i) (t' i)} (polyPush P' a)

end QuaternionForms
