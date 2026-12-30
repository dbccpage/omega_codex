import Gln.GaussianModel.RankTwo.Descent.Defs
import Gln.GaussianModel.RankTwo.Descent.Sides.Defs

noncomputable section
namespace RankTwoForms.Descent
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology MeasureTheory Surf Points
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {R R' : Coeff S} {B : Shallow S}

abbrev Shallow.sides (B : Shallow S) : ℝ × ℝ := (1, Real.exp (-B.ξ))

theorem Shallow.sides_pos (B : Shallow S) : 0 < B.sides.1 ∧ 0 < B.sides.2 := ⟨one_pos, Real.exp_pos _⟩

def nearDegrees (s : ℝ × ℝ) (U : Set Lattices.Lat) : Fin 2 → ℝ := ![s.1 * (2 - volume.real U), s.2 * (1 + volume.real U)]

abbrev nearSum {k : Lin} [Tensor k] [Complete k] {T : Surf k} (s : ℝ × ℝ) : T.SystemClass₂ := (![3 * s.1, 3 * s.2], 0)

def centred (U : Set Lattices.Lat) (Λ : Lattices.Lat) : ℝ := U.indicator 1 Λ - volume.real U

def Coeff.Spec.Takes (x : R.Spec R') (α : R.surf.SystemClass₂) (β : R'.surf.SystemClass₂) : Prop :=
  (α, β) ∈ closure ((fun X => (R.surf.cls X, R'.surf.cls (Fun.sys x.point X))) '' {X | R.surf.Fixed X ∧ X.kernel ≤ X.source})

structure IsNearSet (x : R.Spec B.coeff) (U : Set Lattices.Lat) (η : R.surf.SystemClass₂) (ν : B.coeff.surf.SystemClass₂) : Prop where
  measurable : MeasurableSet U
  near : B.Q.IsNear B.sides U ν
  takes : x.Takes η ν
  takes_compl : x.Takes (nearSum B.sides - η) (nearSum B.sides - ν)

structure IsNear (x : R.Spec B.coeff) (φ : Lattices.Lat → ℝ) (η : R.surf.Prim) : Prop where
  isType : IsType φ
  out : ∃ θ : ℚ → R.surf.SystemClass₂, (∀ q : ℚ, ∃ ν, IsNearSet x {Λ | q < φ Λ} (θ q) ν) ∧
    ∀ (t : Finset ℚ) (c : ℚ → ℝ), ‖η - ∑ q ∈ t, c q • Real.exp (B.ξ / 2) • (θ q).2‖ ^ 2 ≤ ∫ Λ, (φ Λ - ∑ q ∈ t, c q * centred {Λ | q < φ Λ} Λ) ^ 2

end RankTwoForms.Descent
