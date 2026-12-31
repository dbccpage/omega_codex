import Gln.GaussianModel.RankTwo.Heights.CompleteSystems.NearScales.Main
import Gln.GaussianModel.RankTwo.MainComponent.Frames.FarSurface
import Gln.GaussianModel.RankTwo.Points.Skew.Main
import Gln.GaussianModel.RankTwo.Points.Cuts.ExactBlocks
import Gln.GaussianModel.RankTwo.Points.Cuts.ShortDirections.Main

namespace RankTwoForms.Heights.Complete.Near
open GaussianFoundations GaussianFoundations.Galois Maass Planes ValuedField Component Points Filter

theorem still_shuffle {K : Lin} [Tensor K] [ValuedField K] {P : Type} {w : Weight P} {G : Grids K w} {A Θ δ} (h : G.Still A Θ δ) : G.shuffle.Still A Θ δ :=
  G.eventually_shuffle <| h.mono fun C h m r c c' =>
    G.shuffle_le (fun σ π ω => distMod Θ (A (C.pt ω (Component.Frames.first m σ r) (π c))) (A (C.pt ω (Component.Frames.first m σ r) (π c')))) fun _ _ => h ..

theorem steady_piece {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [ValuedField K] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K} {Q : Sample S f}
    {𝓢 : Surface K Q.P} {s σ X} (h : Q.Steady 𝓢.g) (p : 𝓢.Piece s σ X) : X.Steady 𝓢.g := by
  obtain ⟨_, a⟩ := (X.sampled_source_kernel.symm ▸ p.1.mono le_sup_right).exists_values
  simpa [Samp.Steady] using h.allSteady a

variable {τ : Scale} {L Ω : Lin} [World L] [Sheaves L] [Places L] [IsRich L] {W : AllFields τ L} [Tensor Ω] [Complete Ω] {S : GenericSurface Ω}
  {Y : Coordinate W} (R : S.Realises Y)

theorem algebraic_piece {F : Far W} {f s σ O t X} (e : F.Embeds R f) (fits : F.surface.Fits (F.sample R f)) (p : F.surface.Piece (Q := F.sample R f) s σ O)
    (i : (O * (F.sample R f).plain t).Iso X) :
    ∃ x, X.HasRank F.gauss x ∧ F.Algebraic F.gauss.ae X.kernel (F.gauss X.rank * (Member.degree s 0 / σ + Member.degree t 0)) := by
  obtain ⟨Z, z, l⟩ := p.exists_sys fits.generic i
  have g : (F.sample R f).IsGeneric F.gauss := fits.gauss
  replace l := l.of_le (v := F.gauss) (le_sup_right.trans F.ae_add.ge)
  exact ⟨_, l.hasRank g, by rw [l.mean_rank g, rank_sysOver]; exact e.algebraic le_sup_right g.type z.isOver z.formula z.tilt l⟩

theorem typical_rules {Θ : Integers.Theta L} (Q : Square Θ) [Q.Crossings] [Q.Taylor] [Q.HasMembers Y] (same : ∀ p, Θ.primes.div p = W.primes.div p) :
    ∀ᶠ F in typicalFar W, ∀ f, F.Embeds R f → F.surface.Fits (F.sample R f) → Rules (F.sample R f) F.surface := by
  have := Knives.Short.blocksFill R.unitDegree
  filter_upwards [typical_isSkew R Q same, typical_rowGap_tendsto_zero Y, Grid.typical_blocksFill R.unitDegree (limitEx_rate Y), typical_sharpTurn_gauss R] with F skew rows fill sharp f e fits
  have still : (F.sample R f).StillRows F.grids.shuffle := fun m Θ p δ q => (rows.stillRows R f m Θ p δ q).mono fun _ h => still_shuffle h
  refine ⟨fits, still.maximum _, (skew f e fits.generic).hulls_gauss, steady_piece (Far.steady_gauss R f), fun γ g => ?_, fun γ g => ?_,
    fun z m t => Far.member_eq_of_near _ fun _ p => .of_forall fun _ => (Member.near_of_legs (by simp) (by simp) 0 (by
      simp [Leg.ext_iff, Leg.unit, Prod.ext_iff, funext_iff]; grind) _).mono p.le⟩
  · exact (fill.one_turn γ g).mono fun _ h => h.mono fun _ h δ p l u => (h δ p (by linarith [abs_nonneg δ.log]) u).2.swap_shuffle
  filter_upwards [sharp f γ g] with n h δ d
  filter_upwards [h (max δ δ⁻¹) (by positivity)] with r h u s σ O t X p i
  obtain ⟨x, rank, a⟩ := algebraic_piece R e fits p i
  exact h δ ⟨inv_le_of_inv_le₀ d le_sup_right, le_sup_left⟩ u (add_nonneg (div_nonneg (Member.degree_nonneg s 0) p.pos.le) (Member.degree_nonneg t 0)) rank a

end RankTwoForms.Heights.Complete.Near
