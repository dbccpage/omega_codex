import Gln.GaussianModel.RankTwo.Congruence.Fibre.GaussFibre.HullPreservation.Defs
import Gln.GaussianModel.RankTwo.MainComponent.Ruzsa.Main

namespace RankTwoForms.Congruence.Fibre
open GaussianFoundations GaussianFoundations.Galois Maass Filter Points Heights.Complete
variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [ValuedField K] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K} {Q : Sample S f}
  {𝓢 : Component.Surface K Q.P} {𝓕 : Frames 𝓢}

theorem padded [Counted 𝓢] (alg : 𝓕.Algebraic Q) (R : Near.Rules Q 𝓢) (keep : Q.KeepsShares 𝓢.g) (B : 𝓕.Blocks) (both : 𝓕.AbsorbsBoth Q) : Padded Q 𝓕 := by
  intro ε e
  obtain ⟨ξ, p, h⟩ := Frames.pad_hull_le alg R keep B both e one_pos
  refine ⟨ξ, p, fun ν p => ?_⟩
  obtain ⟨y, (y0 : 0 < y), h⟩ := (eventually_mem_nhdsWithin.and (h ν p)).exists
  refine ⟨y, y0, h.mono fun q h d d0 => (h 1 one_pos d d0).mono fun σ h s s0 s1 τ v k a b mean μ l => ?_⟩
  simpa only [k, mul_one] using h _ a _ ⟨v.b, b⟩ _ v.m mean μ (by linarith) _ _ (S.over_prod s)
    (fun i Λ l => (S.tilt_prod s i l).trans (by fin_cases i <;> dsimp <;> linarith)) (Q.evaluates_plain _ s) (by simp [S.rank_prod])

end RankTwoForms.Congruence.Fibre
