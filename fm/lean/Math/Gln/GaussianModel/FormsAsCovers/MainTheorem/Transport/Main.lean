import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.BoundaryRemoval
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.FixedThickness
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.StabilityConditions.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.ThinSheafRoofs.Main

namespace FormsAsCovers.Summit.Transport
open Grand.Limit (Divisors)

variable (d : ℕ) [NeZero d]

theorem exists_frames (K : ℝ) : ∃ c, HasFrames d K c := (Frame.exists_rounds d K).exists

theorem exists_transports : ∃ C ≥ 0, ∃ δ > 0, ∀ ⦃P : Type⦄ [Divisors P] ⦃X : Summit.Model P d⦄, IsSpare X → Transports X C δ := by
  obtain ⟨K, K1, roofs⟩ := exists_hasRoofs d
  obtain ⟨⟨c, short⟩, c', long⟩ := And.intro (exists_frames d 1) (exists_frames d K)
  have := short.1; have := long.1; have := cost_twist_constant_pos d 1; have := this.trans_le (cost_const_one_le_slip d); have := swell_nonneg d c
  exact ⟨_, by positivity, _, by positivity, fun _ _ _ s => transports short long K1 fun η p => (roofs η p).imp fun _ h => ⟨h.1, h.2 s⟩⟩

theorem exists_hasRate : ∃ c, HasFrames d 1 c ∧ ∃ δ > 0, ∃ C, ∀ ⦃P : Type⦄ [Divisors P] ⦃X : Summit.Model P d⦄, IsSpare X → ∀ n e, ∃ C', HasRate X c δ C n e C' := by
  obtain ⟨K, K1, roofs⟩ := exists_hasRoofs d
  obtain ⟨⟨c, short⟩, c', long⟩ := And.intro (exists_frames d 1) (exists_frames d K)
  obtain ⟨η, η0, rate⟩ := exists_rate (hasClears long K1) (by linarith [one_le_pow₀ (n := 3) long.1]) short.1 K1
  obtain ⟨δ', pos, roofs⟩ := roofs η η0
  obtain ⟨δ, δ0, C, rate⟩ := rate δ' pos
  exact ⟨c, short, δ, δ0, C, fun _ _ _ s => rate (roofs s)⟩

theorem exists_boundsTame : ∃ C > 0, ∃ δ > 0, ∀ ⦃P : Type⦄ [Divisors P] ⦃X : Summit.Model P d⦄, IsSpare X → BoundsTame X C δ :=
  let ⟨_, frames, δ, δ0, _, rate⟩ := exists_hasRate d
  ⟨_, mul_pos (inv_pos.2 δ0) (cost_twist_constant_pos d 1), δ, δ0, fun _ _ _ s => boundsTame δ0 (rate s) frames⟩

end FormsAsCovers.Summit.Transport
