import Gln.GaussianModel.RankTwo.MainComponent.Ruzsa.Defs
import Gln.GaussianModel.RankTwo.Heights.Frames.Exact.Filters.Main

namespace RankTwoForms.Heights
open GaussianFoundations GaussianFoundations.Galois Maass Points Component ExactFrameFilter

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E}
  {ℋ : Huge S j} {𝓢 : Surface ℋ.K ℋ.Q.toSample.P}

theorem Huge.Fits.frames_absorbsBoth (F : ℋ.Fits 𝓢) : F.frames.AbsorbsBoth ℋ.Q.toSample := by
  intro a b Λ ε Z Y p q l e z y
  filter_upwards [F.frames_algebraic.absorbs p q (mul_pos two_pos l) e z (.inl rfl) (y.of_le ae_left),
    Complete.tendsto_pair.eventually (frameFilter_le_pads (ExactFrameFilter.eventually_pos (𝓢 := 𝓢) (a := ![b, a])))] with X h x
  obtain ⟨_, -, -, v⟩ := x.1.exists_evaluates F.fits
  obtain ⟨N, A, B, U, c, -, -, -, o, v, -, eq⟩ := (v.mul y).exists_off Set.countable_empty
  have := HasLim.of_on c o; have : 0 < X.κ := x.2
  have two (J : ℋ.K.Sub Unit) : (𝓢.w + 𝓢.g).share B J = 2 * 𝓢.w.share B J := by
    change 𝓢.w.share B J + 𝓢.g.share B J = _
    rw [F.fits.generic.share_eq (v.of_le ae_left), F.fits.gauss.share_eq (v.of_le ae_right), two_mul]
  refine le_trans ?_ h
  rw [← show _ = X.toSample₂ * Y from eq, Samp.hull_sampled .., Samp.hull_sampled ..]
  exact 𝓢.w.le_hull fun J => ((𝓢.w + 𝓢.g).hull_le _ N B J).trans_eq (by rw [two]; ring)

end RankTwoForms.Heights
