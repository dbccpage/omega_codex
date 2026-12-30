import Gln.GaussianModel.RankTwo.Heights.CompleteSystems.Defs
import Gln.GaussianModel.RankTwo.Points.Cuts.Defs
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.SampledSystems
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.Operators
import Gln.GaussianModel.RankTwo.Congruence.Fibre.LayerMultiplicity

noncomputable section
namespace RankTwoForms.Congruence.Fibre
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Component Heights Heights.Complete Filter Topology MeasureTheory
variable {K : Lin} [Tensor K] {P : Type}

structure IsCuttingBlock (V : Samp K P) (v : ℝ) : Prop where
  size : V.size = 1
  pos : 0 < v
  rank (z) : V.rank z = v

class Roots : Prop where
  out {k : ℕ} {e : ℝ} : 0 < k → 0 < e → ∃ γ > 0, ∃ Λ > 0, ∀ {K : Lin} [Tensor K] [Complete K] [IsRich K] {P : Type} (w : Weight P) [w.IsMean]
    {A : P → K.Sub Unit} [HasLim A] {E J R : K.Sub Unit} {V W N : Samp K P} {x v v' n κ α B ν : ℝ}, J ≤ E → R ≤ E → (∀ z, exc E (A z) = x) →
    IsCuttingBlock V v → IsCuttingBlock W v' → (∀ z, N.rank z = n) → 0 < x → 0 < n → 0 < κ → 0 < α → 0 < B → 0 < ν →
    (sampledSystem₂ E A).SampledCutSharesBounded w V ((1 + γ) / α) γ → (sampledSystem₂ E A * V * W).hull w (Λ * (κ * α * B)) ≤ (1 + γ) * (κ * α * B) * (x * v * v') →
    (1 - γ) * (ν * B) * (n * v') ≤ (N * W).hull w (ν * B) →
    (sampledSystem₂ J A * V * N).hull w (Λ * ν) + (sampledSystem₂ R (fun z => A z ⊔ J) * V * N).hull w (Λ * ν) ≤ (1 + γ) * ν * (x * v * n) →
      cube k (twoHull w A R J κ x) ≤ 3 + e

variable [ValuedField K]

structure Chart (M : K.Mod Unit) where
  φ : K.Map Unit Unit
  E : K.Sub Unit
  act : φ.act (lat E) = M

namespace Chart
variable {M : K.Mod Unit} (c : Chart M) (A : P → K.Sub Unit) (Y : K.Mod Unit)
def kernel (z : P) : K.Res.Sub Unit := red (c.E ⊓ c.φ.preimage (A z))
def leads : K.Res.Sub Unit := fib (lat c.E ⊓ c.φ.submodulePreimage Y)
def fibre : Samp K.Res P := sampledSystem₂ (c.leads Y) (c.kernel A)
end Chart

variable (𝓢 : Surface K P)

structure Between (X : Frame K P) (m : Level) (b k η : ℝ) (M : K.Mod Unit) : Prop where
  le : M ≤ X.lat
  within : X.lat ≲ M
  defect : X.defect 𝓢 m b M ≤ η
  gauss : (𝓢.g fun z => len (twist (b + k) X.lat) (M ⊔ sub (X.kernel z))) ≤ η * X.rank

variable {𝓢} (𝓕 : Frames 𝓢)

def TwoStep : Prop := ∀ ε > 0, ∀ᶠ ζ in 𝓝[>] (0 : ℝ), ∀ n ∈ Set.Icc (1 / 2 : ℝ) 1, ∀ (a b : ℝ) (m : Fin 2 → Level), 0 < a → 0 < b →
  (∀ j, 0 ≤ m j ∧ b - n - ζ ≤ ∫ Λ, m j Λ) →
  ∀ᶠ A in atTop, ∀ Λ > 0, ∃ η > 0, ∀ᶠ X in 𝓕.frames a b, X.toSample₂.Steady 𝓢.g → ∀ M : Fin 2 → K.Mod Unit, (∀ j, Between 𝓢 X (m j) b ζ η (M j)) →
    ∀ c : Chart (M 0 ⊔ M 1), ∀ J ≤ c.leads (M 0), ∀ᶠ N in 𝓕.frames A ζ, ∀ C ≤ N.lat, twist (2 * ζ) N.lat ≤ C → ∀ d : Chart C,
      (sampledSystem₂ J (c.kernel X.kernel) * d.fibre N.kernel C).hull 𝓢.g (Λ * (A * N.κ)) +
        (sampledSystem₂ (c.leads (M 1)) (fun z => c.kernel X.kernel z ⊔ J) * d.fibre N.kernel C).hull 𝓢.g (Λ * (A * N.κ)) ≤
          (n + ε) * (A * N.κ) * (X.rank * N.rank)

def FibreCutGainLE (g : Weight P) (X V : Samp K P) (d γ : ℝ) : Prop := ∀ M, X.Iso M → (M.map red).SampledCutSharesBounded g (V.map red) d γ

structure Rules : Prop where
  steady {a b : ℝ} : 0 < a → 0 < b → ∀ᶠ X in 𝓕.late a b, X.1.Steady 𝓢.g
  first {γ : ℝ} : 0 < γ → ∃ C, ∀ {a b A : ℝ}, 1 ≤ b → C * b ≤ a → 0 < a → a ≤ A → ∀ s ∈ 𝓕.late (a + A) b, ∃ V v, IsCuttingBlock V v ∧
    ∀ᶠ X in 𝓕.late a b, (X.1 * V, X.2) ∈ s ∧ FibreCutGainLE 𝓢.g X.1 V ((1 + γ) * a / A) γ
  second {γ Λ : ℝ} : 0 < γ → 0 < Λ → ∃ C, ∀ {b B : ℝ}, 0 < b → 0 < B → ∃ W v, IsCuttingBlock W v ∧ ∀ᶠ a in atTop,
    (∀ᶠ X in 𝓕.late a b, FibreCutGainLE 𝓢.g X.1 W ((1 + γ) * b / B) γ) ∧ ∀ b' > 0, C * b' ≤ B →
      ∀ᶠ X in 𝓕.late a b', (X.1 * W).hull 𝓢.g (Λ * (X.2 * a * B)) ≤ (1 + γ) * (X.2 * a * B) * (𝓢.w X.1.rank * v)

def Cubes : Prop := ∀ k : ℕ, 0 < k → ∃ ζ > 0, ∃ C, ∀ n ∈ Set.Icc (1 / 2 : ℝ) 1, ∀ (a b : ℝ) (m : Fin 2 → Level), 0 < a → 1 ≤ b → C * b ≤ a →
  (∀ j, 0 ≤ m j ∧ b - n - ζ ≤ ∫ Λ, m j Λ) → ∃ η > 0, ∀ᶠ X in 𝓕.frames a b, ∀ M : Fin 2 → K.Mod Unit, (∀ j, Between 𝓢 X (m j) b ζ η (M j)) →
    ∃ c : Chart (M 0 ⊔ M 1), ∀ J ≤ c.leads (M 0), cube k (twoHull 𝓢.g (c.kernel X.kernel) (c.leads (M 1)) J (n * a * X.κ) X.rank) ≤ 3 + 1 / k

end RankTwoForms.Congruence.Fibre
