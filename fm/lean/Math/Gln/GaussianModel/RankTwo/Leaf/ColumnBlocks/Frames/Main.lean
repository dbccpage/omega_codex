import Gln.GaussianModel.RankTwo.Leaf.ColumnBlocks.Frames.CellLattice
import Gln.GaussianModel.RankTwo.Leaf.ColumnBlocks.Spans.Main
import Gln.GaussianModel.RankTwo.MainComponent.Frames.FarSurface
import Gln.GaussianModel.RankTwo.Points.Balance.Frames.Main

noncomputable section
namespace RankTwoForms.Leaf.Near
open GaussianFoundations GaussianFoundations.Galois Maass ValuedField Filter Topology Points Component Descent MeasureTheory

variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [ValuedField K] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K} {Q : Sample S f}
  {𝓢 : Surface K Q.P} {U : Set Lattices.Lat} {Z B B' : Samp K Q.P} {D b b' β t μ ε ζ Θ Λ : ℝ}

theorem Reaches.like (h : Reaches 𝓢 Z B U μ b Λ) (k : SameHulls 𝓢.w Θ ε B B') (z : Even 𝓢.w Z) (t : 1 ≤ Θ) (m : 0 < μ) (l : 0 ≤ Λ) :
    Reaches 𝓢 Z B' U μ (b - Λ * ε) Λ := fun θ i => by
  have a := neg_le_of_abs_le (k.le z (𝓢.w.restrict_le (𝓢.plane ⁻¹' U)) ⟨i.1, i.2.trans t⟩ (mul_nonneg l m.le))
  rw [mul_comm B, mul_comm B'] at a
  exact (le_div_iff₀ (z.mul k.right).pos).1 (by linarith [(le_div_iff₀ (z.mul k.left).pos).2 (h θ i)])

theorem Reaches.everywhere (h : Reaches 𝓢 Z B U μ b Λ) (le : b' ≤ b) (m : 0 < μ) (l : 0 ≤ Λ) (θ) (i : θ ∈ Set.Ioc 0 1) :
    b' * μ * 𝓢.w (Z * B).rank ≤ (Z * B).hullAt 𝓢.w θ (Λ * μ) := by
  have := (Z * B).mean_rank_nonneg 𝓢.w; have := i.1
  grw [le, h θ i, Samp.hullAt_eq_hull _ _ θ (Λ * μ), Samp.hullAt_eq_hull _ _ θ (Λ * μ)]
  exact Weight.hull_le_of_le (𝓢.w.restrict_le _) ..

theorem eventually_plain {w : Weight Q.P} (t0 : 0 < t) (d0 : 0 < D) : ∃ ε > 0, ∀ s Z μ, Probes w Z μ t (Q.plain s) D ε →
    (D - t) * μ * w (Z * Q.plain s).rank ≤ ((Z * Q.plain s).map red).hull w (2 * D * μ) := by
  obtain ⟨κ, small, k0, k1⟩ := ((Frames.small (fun κ => (t / D + κ ^ 2) * ((1 + κ) * D) ^ 2 - (1 - κ) * t * (D + t - 4 * κ * D)) 0
    (by field_simp; linarith [mul_pos t0 t0, mul_pos d0 (mul_pos t0 t0)])).and (Ioo_mem_nhdsGT one_pos)).exists
  refine ⟨κ ^ 2, by positivity, fun s Z μ h => ?_⟩
  have := h.pos; have r := h.rank_pos; have := sub_pos.2 k1
  have pos : 0 < w (Z * Q.plain s).rank := by rw [Frames.mean_rank_mul_plain]; positivity
  have k := h.wears.sum_le (v := (1 / 2) ^ s.card) (Λ := t * μ) (p := fun _ : Unit => (((1 + κ) * D * μ) ^ 2)⁻¹) (ν := fun _ => 2 * D * μ) (δ := 2 * κ * D * μ)
    (by simp) k0 k1 (by positivity) (by rwa [← Samp.map_mul, Samp.rank_map]) (le_trans (by rw [Samp.rank_map]; gcongr; nlinarith) h.flat)
    (fun _ => by positivity) (fun _ => by positivity) (by positivity) fun u _ => by
      rw [Fintype.sum_unique, mul_left_comm, inv_mul_le_one₀ (by positivity)]
      obtain ⟨e, -⟩ | ⟨e, -⟩ := min_cases u (2 * D * μ) <;> rw [e]
      exacts [by linarith [sq_nonneg (u - (1 - κ) * D * μ)], by simpa using sq_nonneg _]
  rw [Fintype.sum_unique, ← Samp.map_mul, Samp.rank_map] at k
  refine (le_div_iff₀ pos).1 (le_of_not_ge fun l => small.not_ge ?_)
  grw [← k, l]; apply le_of_eq; field_simp; ring

variable (F : 𝓢.Fits Q) (st : Q.Steady 𝓢.w) (bal : Q.Poised 𝓢.w)
include F bal

theorem IsComplete.exists_counts (h : IsComplete 𝓢 B U t b Λ) (hB : InProduct Q β B) (u : MeasurableSet U) (v : volume.real U < 1) (t0 : 0 < t) (l0 : 0 ≤ Λ)
    (l : b' < b) (z : t + t < ζ) : ∃ c, ∀ d > 0, ∀ n > 0, ∀ Θ : Finset ℝ, (∀ θ ∈ Θ, θ ∈ Set.Ioc 0 1) → ∀ ε > 0,
      Counts 𝓢.w (InProduct Q) 𝓢.plane B U b' Λ ζ c d n Θ ε :=
  have ⟨_, lo, hi⟩ := exists_between l
  ⟨_, fun _ d _ n _ m _ e => counts_inProduct F.generic (fun _ => h.counts F bal hB u v t0 l0 hi d n m (half_pos e)) (hB.even F.generic) m lo z (lt_add_one _) (half_lt_self e)⟩

include st in
theorem hasColumnBlocks_holds : HasColumnBlocks Q 𝓢.w 𝓢.plane := by
  have := seeds_neBot F bal
  refine ⟨fun ω U u ⟨v0, v1⟩ D d0 ζ z0 => ?_, fun ω D d0 ζ z0 => ?_, fun U u ⟨v0, v1⟩ η e0 => ?_⟩
  · have q := sub_pos.2 v1
    obtain ⟨γ, g0, g1⟩ : ∃ γ > 0, 16 * γ = ζ * volume.real U := ⟨ζ * volume.real U / 16, by positivity, by ring⟩
    obtain ⟨t, ⟨t0, t1⟩, t2, t3⟩ := (Eventually.and (Ioc_mem_nhdsGT one_half_pos) <| (Frames.small (fun t => t + t) ζ).and
      (Frames.small (2 * ·) (γ ^ 2 * D) (by simp; positivity))).exists
    obtain ⟨Θ, a, b⟩ := exists_ge_ge (D / (1 - volume.real U)) (D / volume.real U)
    obtain ⟨ε, ⟨e0, e1⟩, e2, e3, e4⟩ := (Eventually.and (Ioc_mem_nhdsGT (pow_pos g0 4)) <| (Frames.small (· * (D + t)) (γ ^ 2 * t) (by simp; positivity)).and <|
      (Frames.small (fun ε => ε + (1 + ε + Θ) * ε) ζ).and (Frames.small (t + t + ·) ζ)).exists
    obtain ⟨ξ, like, x0⟩ := ((eventually_like F.generic (a.trans_lt' (by positivity)) e0).and self_mem_nhdsWithin).exists
    have key {U} (u : MeasurableSet U) (v : 0 < volume.real U) : ∀ᶠ A in atTop, ∀ᶠ x in seeds 𝓢,
        HasSection 𝓢.w (x.frame A t * Q.plain (turned x.ω x.p 0 D)) (𝓢.plane ⁻¹' Uᶜ) (D / volume.real U) ε := by
      obtain ⟨_, h⟩ := (eventually_sinks (framed_mul F t0 d0.le) u (div_pos d0 v).le (by simpa [v.ne']) (half_pos e0)).exists
      refine h.mono fun A h => h.mono fun x ⟨J, j, _⟩ => ?_
      obtain ⟨_, _, p⟩ := x.piece_frame A t
      replace p := p.mul (.plain 𝓢 (turned x.ω x.p 0 D))
      exact Sinks.hasSection (by simpa only [Set.preimage_compl, compl_compl] using j) ((p.isPiece.mono le_sup_left).old F.generic) p.rank_eq (by positivity) e0.le
        (mul_lt_mul_of_pos_right (half_lt_self e0) p.rank_pos)
    obtain ⟨A, one, two, a0⟩ := ((key u.compl (by rwa [probReal_compl_eq_one_sub u])).and ((key u v0).and (eventually_ge_atTop 0))).exists
    rw [probReal_compl_eq_one_sub u, compl_compl] at one
    filter_upwards [exists_seeds F bal (one.and (two.and (eventually_inPiece a0 t0.le x0 t0))) 0 ω, eventually_inProduct (Q := Q) d0.le z0 ω, eventually_uniform_in_frames F t0 t1 d0 e0 ω]
    rintro _ ⟨x, -, -, ⟨rfl, rfl⟩, ⟨one, two, piece⟩, -⟩ deg probes
    obtain ⟨R, r, like⟩ := like piece
    replace like := like.mul (Z := Q.plain (turned x.ω x.p 0 D)) (.of_forall fun _ => Q.rank_plain)
    refine ⟨deg.mono (by linarith), ⟨R, r.mono e4.le, (like.hasSection one ⟨by positivity, a⟩).weaken e3.le, (like.hasSection two ⟨by positivity, b⟩).weaken e3.le⟩,
      IsComplete.exists_counts F bal (b := (volume.real U - 8 * γ) * D) (probes.mono fun A h => h.mono fun y ⟨h, high⟩ => ?_) deg u v1 t0 (by positivity)
        (by nlinarith) t2⟩
    have := h.pos; have even := ((Samp.HasRank.of_forall (w := 𝓢.w) h.rank).even h.rank_pos).mul (deg.even F.generic); have := even.pos
    have k := h.deficit_le (fun _ => Q.rank_plain) (high.trans (by gcongr ?_ * _ * _; linarith)) e2.le e1 t0 d0 e0 g0
    grw [← Samp.deficit_le_of_le _ (𝓢.w.restrict_le (𝓢.plane ⁻¹' U)), Samp.deficit, Samp.rank_map, (even.hasRank.restrict _).mean_eq, Weight.mass_restrict,
      𝓢.prob_plane u] at k
    exact .of_fibre (by rw [one_mul]; linarith) (by positivity)
  · obtain ⟨t, h, t0⟩ := ((eventually_spanned F st (half_pos z0)).and self_mem_nhdsWithin).exists
    obtain ⟨ε, e0, k⟩ := eventually_plain (w := 𝓢.w) t0 d0
    filter_upwards [h ω D d0 ε e0, eventually_inProduct (Q := Q) d0.le t0 ω] with p h deg
    exact spanned_inProduct F.generic (h _ D (2 * D) (by positivity) deg fun Z μ z θ m => have := z.pos
      (k _ Z μ z).trans (Samp.hull_fibre_le_hullAt _ _ θ _ m.1)) (deg.even F.generic) (half_lt_self z0)
  have q := sub_pos.2 v1
  obtain ⟨γ, g, g2⟩ := (Eventually.and (Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 20 by simp)) (Frames.small (10 * ·) η)).exists
  have g0 := g.1
  refine ⟨2 / γ ^ 4, by positivity, fun D d0 ζ z0 => ?_⟩
  obtain ⟨t, spans, ⟨t0, t1⟩, t2⟩ := ((eventually_spanned F st (half_pos z0)).and <|
    Eventually.and (Ioc_mem_nhdsGT one_half_pos) (Frames.small (fun t => t + t) ζ)).exists
  obtain ⟨δ, ⟨c0, c1⟩, c2⟩ := (Eventually.and (Ioc_mem_nhdsGT g0) (Frames.small (10 * · * D * volume.real U) t)).exists
  obtain ⟨Θ, a, b⟩ := exists_ge_ge (D / (1 - volume.real U)) 1
  obtain ⟨ε, ⟨e0, e1⟩, e2, e3, e4, e5⟩ := (Eventually.and (Ioc_mem_nhdsGT (pow_pos c0 2)) <| (Frames.small (3 * ·) t).and <|
    (Frames.small (fun ε => ε + (1 + ε + Θ) * ε) ζ).and <| (Frames.small (fun ε => 10 * δ * D * volume.real U + 2 / δ ^ 4 * D * (2 * ε)) t).and <|
    Frames.small (fun ε => 2 / γ ^ 4 * D * (2 * ε)) ((η - 10 * γ) * D * volume.real U) (by have := sub_pos.2 g2; simp; positivity)).exists
  obtain ⟨ξ, like, x0⟩ := ((eventually_like F.generic (one_pos.trans_le b) e0).and self_mem_nhdsWithin).exists
  obtain ⟨ρ, r0, r1⟩ : ∃ ρ > 0, 8 * ρ = δ ^ 4 / 2 * volume.real U := ⟨δ ^ 4 / 16 * volume.real U, by positivity, by ring⟩
  obtain ⟨E, cell, E0, (E1 : 1 ≤ ρ ^ 2 * E)⟩ := ((eventually_cell F st bal u ⟨v0, v1⟩ d0 e0 0).and <|
    (eventually_gt_atTop 0).and ((tendsto_id.const_mul_atTop (pow_pos r0 2)).eventually_ge_atTop 1)).exists
  obtain ⟨e, ⟨p0, p1⟩, p2⟩ := (Eventually.and (Ioc_mem_nhdsGT (pow_pos r0 4)) (Frames.small (· * (E + t)) (ρ ^ 2 * t) (by simp; positivity))).exists
  obtain ⟨p, ⟨B₀, piece, one, two, cell⟩, spans, probes⟩ := ((cell ξ x0).and ((spans 0 E E0 e p0).and (eventually_uniform_in_frames F t0 t1 E0 p0 0))).exists
  obtain ⟨B, deg, like⟩ := like piece
  have key {γ Z μ} (g : γ ∈ Set.Icc δ (1 / 20)) (h : Probes 𝓢.w Z μ t (Q.plain (turned 0 p 0 E)) E e) :
      Reaches 𝓢 Z B U μ ((1 - 10 * γ) * D * volume.real U - 2 / γ ^ 4 * D * (2 * ε)) (2 / γ ^ 4 * D) := by
    have := h.pos; have := (Z * Q.plain (turned 0 p 0 E)).mean_rank_nonneg 𝓢.w
    refine (cell γ ⟨c0.trans_le g.1, g.2⟩ (by grw [e1, g.1]) Z _ μ h.rank h.rank_pos h.pos ?_).like (like.sameHulls (piece.even F.generic) (deg.even F.generic))
      ((Samp.HasRank.of_forall h.rank).even h.rank_pos) b h.pos (by positivity)
    grw [h.deficit_le (fun _ => Q.rank_plain) (h.high.trans (by gcongr ?_ * _ * _; linarith)) p2.le p1 t0 E0 p0 r0, r1, g.1]
  refine ⟨B, ⟨deg.mono (by linarith), ⟨1, ⟨0, by simpa using z0.le, by simp⟩, ?_⟩, IsComplete.exists_counts F bal
    (probes.mono fun _ h => h.mono fun _ h => key ⟨c1, g.2⟩ h.1) deg u v1 t0 (by positivity) (by linarith) t2⟩,
    spanned_inProduct F.generic (spans B (D * volume.real U) (2 / δ ^ 4 * D) (by positivity) (deg.mono (by linarith)) fun _ _ h =>
      (key ⟨le_rfl, c1.trans g.2⟩ h).everywhere (by linarith) h.pos (by positivity)) (deg.even F.generic) (half_lt_self z0)⟩
  rw [one_mul, zero_div]
  exact ⟨(like.hasSection one ⟨by positivity, a⟩).weaken e3.le, (like.hasSection two ⟨le_rfl, by linarith⟩).weaken e3.le⟩

omit F bal in
theorem _root_.RankTwoForms.Points.Far.IsGood.hasColumnBlocks_of_fits {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {F : Far W}
    {Y : Planes.Coordinate W} {R : S.Realises Y} {f} (h : F.IsGood R f) (k : F.surface.Fits (F.sample R f)) : HasColumnBlocks (F.sample R f) F.w F.plane :=
  Near.hasColumnBlocks_holds k (F.sample_steady R f) h.poised

end RankTwoForms.Leaf.Near
