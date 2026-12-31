import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Volume.Main

namespace SteinbergRankThree.Hodge.Family

open GaussianFoundations GaussianFoundations.Galois Maass Filter

variable {Ω : Lin} [Tensor Ω] {V : Variety Ω} (𝓕 : Family V)

structure Modest (Y : ℕ → Sys Ω) : Prop where
  «over» : 𝓕.Over Y
  le : ∃ c : ℝ, ∀ (M : ℕ → Sys Ω) (w : ℝ), (∀ᶠ n in 𝓕.𝒰, V.Width (M n) (w * 𝓕.unit n)) → ∀ Λ ≥ 0, 𝓕.hull (Y * M) Λ ≤ c * (1 + w) ^ 2

structure Equivalent (X X' : ℕ → Sys Ω) : Prop where
  left : 𝓕.Over X
  right : 𝓕.Over X'
  hull_eq {Y Λ} : 𝓕.Modest Y → 0 ≤ Λ → 𝓕.hull (Y * X) Λ = 𝓕.hull (Y * X') Λ

structure Inverse (L L' : ℕ → Sys Ω) : Prop where
  left (n) : (L n).Over V.const V.field
  right (n) : (L' n).Over V.const V.field
  equivalent : ∀ᶠ W in 𝓕.pads 𝓕.unit, 𝓕.Equivalent (L * L') fun n => (W n).1

noncomputable def bases : Filter (ℕ → Sys Ω × ℝ) := 𝓕.slow.bind fun k => 𝓕.pads fun n => 𝓕.unit n / k n

end SteinbergRankThree.Hodge.Family
