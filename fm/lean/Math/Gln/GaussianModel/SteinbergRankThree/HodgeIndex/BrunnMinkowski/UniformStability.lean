import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Volume.Stability

namespace SteinbergRankThree.Hodge.Minkowski
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {V : Variety Ω} (sharp : V.IsSharp) {ε η : ℝ}
include sharp

theorem eventually_pad_pow (e : 0 < ε) (w : 0 < η) : ∀ᶠ n : ℕ in atTop, ∀ s > 0, ∀ᶠ m in V.pads (s / n), ∀ᶠ q in V.pads (η * s),
    q.2 * s ^ 2 * (1 - ε) ≤ (q.1 * m.1 ^ n).hull V.const (q.2 * s ^ 2) :=
  have : V.Scales (𝓟 (.Ioi 0)) := ⟨.inr ⟨sharp, rfl⟩⟩
  V.eventually_pad_pow e w (𝓟 (.Ioi 0))

theorem stable (e : 0 < ε) : ∃ δ > 0, ∀ θ ∈ Set.Ioc 0 δ, ∀ t > 0, ∀ Z, V.Width Z (δ * t) → ∀ᶠ p in V.pads t, ∀ᶠ q in V.pads (θ * t),
    V.Controls ε p (q.1 * Z, q.2) :=
  have : V.Scales (𝓟 (.Ioi 0)) := ⟨.inr ⟨sharp, rfl⟩⟩
  V.stable e (𝓟 (.Ioi 0))

end SteinbergRankThree.Hodge.Minkowski
