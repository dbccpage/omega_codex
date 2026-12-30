import Gln.Motives.AbelianVarieties.Shtukas.Model.ReductionsAnyDepth
import Gln.Motives.AbelianVarieties.Model.Layers.Kernel
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace ShtukaTheory.ModelOverPrimes.Site
open Filter Topology Model
open GaussianFoundations (Lin Sheaves Places PrimeDivisors)
variable {L : Lin} [GaussianFoundations.World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {S : Sites D}

theorem tendsto_share_zero (ω : Site S) {Δ : ℝ} (p) (h : Δ ≤ 0) : Tendsto (fun d => ω.share d p) (𝓝[>] 0) (𝓝 (ω.share Δ p)) := by
  obtain ⟨x, t⟩ := (Layer.Rep.eval (v := ω.v) id p).exists_tendsto ω.regular
  have d : Tendsto (fun d : ℝ => d * ω.ord) (𝓝[>] 0) (𝓝[>] 0) := by
    simpa using Filter.TendstoNhdsWithinIoi.mul_const ω.ord_pos (tendsto_id (x := 𝓝[>] (0 : ℝ)))
  have u : Tendsto (fun d => ω.share d p) (𝓝[>] 0) (𝓝 x) := (t.comp d).congr' <| eventually_nhdsWithin_of_forall fun d (q : 0 < d) =>
    (ω.share_of_pos q p).symm
  rwa [tendsto_nhds_unique (ω.tendsto_share' Δ p) (u.mono_left (depths_le h))]

end ShtukaTheory.ModelOverPrimes.Site
