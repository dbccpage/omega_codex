import Gln.GaussianModel.AllRanks.CountingFunctions.Sizes

namespace FormsAsCovers.Blur.Long
open GaussianFoundations GaussianFoundations.Galois Maass Grand Grand.Count Filter Topology

variable {Ω : Lin} [Tensor Ω] (k : SubField Ω) {I : Type} (𝒰 : Ultrafilter I) (hull : (I → Sys Ω) → ℝ → ℝ) (W : I → Sys Ω)

variable {k} in
def bounded (H : Count.Sizes k) : Submonoid (I → Sys Ω) := ⟨⟨{X | H.Bounded 𝒰 X}, Sizes.Bounded.mul⟩, Sizes.Bounded.one⟩

def LongLe (X Y : I → Sys Ω) : Prop := ∀ ε > (0 : ℝ), ∀ᶠ m : ℕ in atTop, ∀ M, Systems k 𝒰 M → ∀ Λ ≥ 0,
  hull (X ^ m * M) Λ ≤ hull (Y ^ m * W ^ ⌈ε * m⌉₊ * M) Λ + ε * Λ

structure Volumes (𝓑 : Submonoid (I → Sys Ω)) (d : ℕ) where
  inter : Multiset (I → Sys Ω) → ℝ
  pad : W ∈ 𝓑
  nonneg (L) : 0 ≤ inter L
  mul {X Y L} : X ∈ 𝓑 → Y ∈ 𝓑 → inter (X * Y ::ₘ L) = inter (X ::ₘ L) + inter (Y ::ₘ L)
  mono {X Y L} : X ∈ 𝓑 → Y ∈ 𝓑 → LongLe k 𝒰 hull W X Y → inter (X ::ₘ L) ≤ inter (Y ::ₘ L)
  tendsto {X Λ} : X ∈ 𝓑 → 0 ≤ Λ →
    Tendsto (fun m : ℕ => hull ((X * W) ^ m) (Λ * m ^ d) / m ^ d) atTop (𝓝 (min (inter (.replicate d (X * W)) / d.factorial) Λ))
  bogomolov {X} {α : Type} {s : Finset α} {c Λ : α → ℝ} : X ∈ 𝓑 → (∀ j ∈ s, 0 ≤ c j ∧ 0 ≤ Λ j) →
    (∀ r ≥ 0, ∑ j ∈ s, c j * min (r ^ d) (Λ j) ≤ r) → (∑ j ∈ s, c j * hull X (Λ j)) ^ d ≤ inter (.replicate d X) / d.factorial

variable {k 𝒰 hull W} in
noncomputable def Volumes.vol {𝓑 d} (𝓥 : Volumes k 𝒰 hull W 𝓑 d) (X : I → Sys Ω) : ℝ := 𝓥.inter (.replicate d X) / d.factorial

end FormsAsCovers.Blur.Long
