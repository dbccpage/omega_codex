import Gln.Motives.AbelianVarieties.Shtukas.Galois.AlgebraicPrimes
import Gln.GaussianModel.Foundations.Motives.NumberFields.Defs
import Gln.GaussianModel.Foundations.Motives.Arithmetic.FrobeniusInertia
import Gln.GaussianModel.Foundations.Motives.GaloisCurves.Energy
import Gln.GaussianModel.Foundations.Statement.Germs

noncomputable section
namespace AbelianMotives.BaseExistence₄
open GaussianFoundations GaussianFoundations.Places GaussianFoundations.Motives GaussianFoundations.Motives.Fields NumberField MeasureTheory Filter Topology
open GaussianFoundations.Integers (Cover Realisation placesOver)
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow}

def AtPrimes (S : Splitting L) (per : L.Place → Set Z) (γ : Z →ₜ* GalQ) : Prop :=
  ∀ (p : Nat.Primes) (n : ℕ) (𝔭 : Ideles.Place (layer n)), (p.1 : 𝓞 (layer n)) ∈ 𝔭.asIdeal → ∀ᵐ v, 0 < order (S.part n 𝔭) v →
    ∀ u ∈ per v, Z.pos u = Real.log p → Fields.IsFrob p 𝔭 (GalQ.res (layer n) (γ u))

def Lies (u : ShtukaTheory.AlgebraicPrime) {n : ℕ} (𝔭 : Ideles.Place (layer n)) : Prop :=
  u.p.Prime ∧ ∀ x : 𝓞 (layer n), x ∈ 𝔭.asIdeal ↔ u.abs (algebraMap (layer n) Qbar x) < 1

def SelectsPrimeBelow (S : Splitting L) (v : L.Place) (u : ShtukaTheory.AlgebraicPrime) : Prop := ∀ n, ∃ 𝔭, 0 < order (S.part n 𝔭) v ∧ Lies u 𝔭

def overIdeal {n : ℕ} (𝔭 : Ideles.Place (layer n)) : ShtukaTheory.AlgebraicPrime → ℝ := {u | Lies u 𝔭}.indicator 1

def Periods (Θ : Integers.Theta L) : Prop := ∀ p : Nat.Primes, ∀ᵐ v ∂placesOver Θ.primes p,
  ∀ t, (∃ u ∈ Θ.cover.act.periods v, Flow.line.pos u = t) ↔ t ∈ AddSubgroup.zmultiples (Real.log p)

def HasCurve (Θ : Integers.Theta L) : Prop := ∃ c : Moduli.SmoothCurve L, ∀ z, c.A z = Θ.A (Flow.line.pos z)

end AbelianMotives.BaseExistence₄
