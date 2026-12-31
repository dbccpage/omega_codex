import Gln.GaussianModel.Foundations.Laurent.Dirichlet.HarmonicMeasure
import Gln.GaussianModel.Foundations.CompactLieGroups.RankOne.Rotation

noncomputable section
namespace GaussianFoundations.Laurent.Poisson
open MeasureTheory GaussianFoundations.Lie Dirichlet

scoped instance : MeasurableSpace S3 := borel _
scoped instance : CGroup S3 := { borel := ⟨rfl⟩ }

def poisson (r : ℝ) : Measure S3 := (haarLaw S3).withDensity fun g => .ofReal ((1 - r ^ 2) / ‖1 - r • g.1‖ ^ 4)

def QuaternionsAppear : Prop :=
  ∀ (F G : Type) [OpField F] [Group G] [TopologicalSpace G] [MeasurableSpace G] [CGroup G] [IsLie G] (Y : Cover (Ser F) G),
    Y.Tame → Y.StronglyConnected → Subgroup.center G = ⊥ →
      (Subsingleton G ∨ Nonempty (G ≃ₜ* SpecialOrthogonalThree)) ∧ ∃ (𝒟 : Disc F G) (n : ℕ), 𝒟.Y = Y.image (Ser.expand (n + 1)) ∧ 𝒟.HasEquivalentFibres

def HarmonicIsPoisson : Prop :=
  ∀ (F F' G : Type) [OpField F] [OpField F'] [Group G] [TopologicalSpace G] [MeasurableSpace G] [CGroup G] [IsLie G] (𝒟 : Disc F G) [𝒟.HasEquivalentFibres]
    (φ : F →ₒ F') (p q : Point φ), q.n < p.n → let y : ℝ := p.n / q.n
      ∃ ν, (∀ μ, 𝒟.Harmonic p q μ ↔ μ = ν) ∧
        (∀ (ρ : Irrep G) (i k), ∫ g, ρ.hom g i k ∂ν = (if i = k then y ^ (-((ρ.dim - 1) / 2) : ℝ) else 0 : ℝ)) ∧
        ∀ e : SpecialOrthogonalThree ≃ₜ* G, ν = (poisson (y ^ (-(1 / 2) : ℝ))).map fun g => e (rot g)

end GaussianFoundations.Laurent.Poisson
