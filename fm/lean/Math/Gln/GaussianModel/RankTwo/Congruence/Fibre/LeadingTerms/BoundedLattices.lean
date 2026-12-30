import Gln.GaussianModel.RankTwo.Congruence.Fibre.LeadingTerms.BoundedLattices.Frames
import Gln.GaussianModel.RankTwo.Congruence.Fibre.LeadingTerms.BoundedLattices.FlatLattice
import Gln.GaussianModel.RankTwo.Heights.Frames.Exact.ConcreteSurfaceFit
import Gln.GaussianModel.RankTwo.Points.RandomPoints.Sequences

namespace RankTwoForms.Congruence.Fibre
open GaussianFoundations GaussianFoundations.Galois Maass ValuedField Planes Points Component Heights Filter Topology Bounded
open RankTwoForms.Integers (Piece DegreeLe)

variable {τ : Scale} {L Ω E : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} [Tensor Ω] [GaussianFoundations.Complete Ω] {S : GenericSurface Ω} {Y : Coordinate W}
  {R : S.Realises Y} {F : Far W} {f : SitedFieldEmbedding S.const.lin F.K} {𝓒 : Class (Data.lin F.K)} {a b : ℝ}

theorem ae_rank_piece (h : F.surface.Fits (F.sample R f)) (N : Piece S) : ∀ᶠ z in F.w.ae ⊔ F.gauss.ae, exc (f N.C) (N.kernel Y F f z) = N.sys.rank := by
  have m : Measurable fun z => exc (f N.C) (N.kernel Y F f z) :=
    ValuedLimit.Definable.measurable_excess₂ (.const _) (.sup (.finsetSup (fun _ => (F.definable_value ..).perm _) _) (.const _))
  have k {μ w} (l : Weight.IsLimit F.𝒰 μ w) (g : (F.sample R f).IsGeneric w) : ∀ᶠ z in w.ae, exc (f N.C) (N.kernel Y F f z) = N.sys.rank := by
    have t := g.type.tendsto_excess ((F.sample R f).values_of_const w (S.const.incl_mem N.C)) (values_eval (F.sample R f) N w)
    simp only [← fnEmb_apply, (fnEmb S f).excess_hom_eq, SubField.toLin_incl] at t
    rw [← Sys.rank_sys] at t
    exact (l.ae_forall (fun _ => measurableSet_le (m.dist measurable_const) measurable_const) fun n : ℕ =>
      (Metric.tendsto_nhds.1 t (1 / (n + 1)) (by positivity)).mono fun _ => le_of_lt).mono fun _ h =>
        dist_le_zero.1 (ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat h)
  exact ⟨k F.isLimit_w h.generic, k (F.isLimit_w.map₂ (Weight.isLimit_ultralimit F.𝒰 fun i => slopes (F.p i))
    fun i z k => gaussAt (F.p i) z.1 k) h.gauss⟩

theorem Bounded.enough (h : F.surface.Fits (F.sample R f)) (H : ∀ N : Piece S, N.HasFrames Y f 𝓒) : Enough (Q := F.sample R f) F.surface (𝓒 ·) := by
  refine ⟨ae_rank_piece h, fun ε e => ?_⟩
  obtain ⟨γ, ⟨g0, g1⟩, -, g2⟩ := ((Exact.small one_pos).and (Exact.small (half_pos e))).exists
  refine ⟨γ * ε / 20, by positivity, fun N μ k θ r m p q le => ?_⟩
  have rank : F.w.share (N.kernel Y F f) (f N.C) = N.sys.rank := (F.w.congr_ae (g := fun _ => N.sys.rank) (ae_rank_piece h N).1).trans (by simp)
  obtain ⟨M, c, i, v, flat⟩ := (H N).flat_points (flat_of_le (δ := γ * ε / 20 * N.sys.rank) le_rfl (.refl _) rank p m (le.trans' (by linarith)))
    (inv_pos.2 m) (by positivity) p ⟨g0, g1⟩ q
  refine ⟨M, c, i, v, le_of_mul_le_mul_left (le_trans ?_ (le_of_flat (Λ := μ) i v rank q flat (by positivity) (by simp [m.ne', g0.le]))) (by positivity)⟩
  field_simp; nlinarith [mul_pos g0 e]

variable {Θ : Integers.Theta L} {Q : Square Θ} [Q.Crossings] [Tensor E] [GaussianFoundations.Complete E] [IsRich E] {j : SitedFieldEmbedding S.const.lin E} {𝒢 : Ground Q R j}

theorem exists_bounded_frame (𝒜 : 𝒢.AtPrime F) (𝓕 : Heights.Complete.Frames F.surface) (h : F.surface.Fits (F.sample R f))
    (late : ExactFrameFilter.late (Q := F.sample R f) F.surface ![b, a] ≤ 𝓕.late a b) (H : ∀ N : Piece S, N.HasFrames Y f 𝓒) (p : 0 < a) (q : 0 < b)
    (e : (𝒜.emb 0).comp j = f := by rfl) :
    ∃ (I : Type) (𝒰 : Ultrafilter I) (_ : Unbounded (𝒰 : Filter I)) (X : I → Heights.Complete.Frame F.K F.Pt), (∀ i, (X i).Valid) ∧
      Tendsto X 𝒰 (𝓕.frames a b) ∧ F.surface.IsFrame 𝒰 (fun i => (X i).toSample₂) (fun i => (X i).κ) a b ∧ Tendsto (fun i => (X i).κ) 𝒰 atTop ∧
      ∀ ε > 0, ∀ᶠ i in 𝒰, ∃ (N : Piece S) (M : _), DegreeLe S N.sys 0 (b + ε) ∧ DegreeLe S N.sys 1 (a + ε) ∧ N.sys.rank = (X i).rank ∧ 𝓒 M ∧
        M ≤ lat (f N.C) ∧ lat (f N.C) ≲ M ∧ Nonempty (Presents F.surface (X i) M (N.kernel Y F f)) := by
  subst e
  obtain ⟨I, 𝒰, u, X, v, t, k⟩ := Enough.exists_frame (𝒜.fits h) (enough h H) p q
  exact ⟨I, 𝒰, u, X, v, t.mono_right (inf_le_inf_right _ (comap_mono late)), k⟩

end RankTwoForms.Congruence.Fibre
