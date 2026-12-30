import Gln.GaussianModel.RankTwo.Leaf.ColumnBlocks.Frames.AbsorbingFrame
import Gln.GaussianModel.RankTwo.Points.Values.LangtonTheorem

noncomputable section
namespace RankTwoForms.Leaf.Near
open GaussianFoundations GaussianFoundations.Galois Maass ValuedField Filter Topology Points Component Descent MeasureTheory

variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [ValuedField K] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K} {Q : Sample S f}
  {𝓢 : Surface K Q.P} {U : Set Lattices.Lat} {D b s γ ε : ℝ} (F : 𝓢.Fits Q)
include F

theorem framed_mul (b0 : 0 < b) (d0 : 0 ≤ D) (A) (a0 : 0 < A) : Framed 𝓢 (fun x => x.frame A b * Q.plain (turned x.ω x.p 0 D)) A (b + D) := fun _ l => by
  simpa [Seed.frame, turned, pair, pow_add, mul_assoc] using
    (bases (x := id) l).isFrame F ((degrees (x := id) l a0.le b0.le).add (degrees (x := id) l le_rfl d0))

theorem eventually_few_added_sections (u : MeasurableSet U) (v : 0 < volume.real U) (b0 : 0 < b) (s0 : 0 ≤ s) (e : 0 < ε) : ∀ᶠ D in atTop, ∀ᶠ A in atTop,
    ∀ᶠ x in seeds 𝓢, ∀ B r η, letI w := 𝓢.w.restrict (𝓢.plane ⁻¹' U); letI V := turned x.ω x.p 0 D; IsSublatticeOfExponent w (x.frame A b) B r s η →
      ((B * Q.plain V).map red).hull w (4 * (D * (A * x.κ))) ≤ (1 + ε) * (D * (A * x.κ)) * (volume.real U * (r * (1 / 2) ^ V.card)) := by
  have large {a : ℝ} (l : a < 1 + ε) (c : ℝ) : ∀ᶠ x : ℝ in atTop, a * (c / x + 1) < 1 + ε ∧ 0 < x :=
    ((((tendsto_id.const_div_atTop c).add_const 1).const_mul a).eventually_lt_const (by simpa)).and (eventually_gt_atTop 0)
  obtain ⟨Θ, l, t0⟩ := (large (lt_add_of_pos_right 1 e) s).exists
  filter_upwards [large l (s + Θ + b)] with D ⟨l, d0⟩
  filter_upwards [large l (s + Θ + 1)] with A ⟨l, a0⟩
  refine (framed_mul F b0 d0.le A a0).eventually fun 𝒰 _ h => (eventually_hullAt_le (θ := s + Θ) (Λ := 4 * D * A)
    (ε := (s + Θ + (b + D)) * volume.real U) u h (by positivity) (by positivity) (by positivity)).mono fun x h B r η sunk => ?_
  have := x.pos
  have mean : 𝓢.w (x.frame A b).rank = r := by simp [funext sunk.1]
  have r0 := mean ▸ x.rank_pos A b
  rw [Frames.mean_rank_mul_plain, mean] at h
  grw [Samp.hull_fibre_le_hullAt _ _ Θ _, (sunk.mul (.refl fun _ => Q.rank_plain) r0.le (by positivity)).hullAt_le_mul (by positivity) t0 (by positivity),
    add_zero, ← mul_assoc 4, ← mul_assoc (4 * D), h, ← l]
  apply le_of_eq; field_simp; ring

theorem eventually_cell (st : Q.Steady 𝓢.w) (bal : Q.Poised 𝓢.w) (u : MeasurableSet U) (v : volume.real U ∈ Set.Ioo 0 1) (d0 : 0 < D) (e : 0 < ε) (ω) :
    ∀ᶠ E in atTop, ∀ ξ > 0, ∀ᶠ p in late, ∃ B, InPiece Q 𝓢.w ξ (D * volume.real U + ε + ε) B ∧
      HasSection 𝓢.w B (𝓢.plane ⁻¹' U) (D / (1 - volume.real U)) ε ∧ HasSection 𝓢.w B (𝓢.plane ⁻¹' Uᶜ) 0 ε ∧
      ∀ γ ∈ Set.Ioc (0 : ℝ) (1 / 20), ε ≤ γ ^ 2 → ∀ Z y μ, (∀ z, Z.rank z = y) → 0 < y → 0 < μ → letI V := Q.plain (turned ω p 0 E)
        ((Z * V).map red).deficit 𝓢.w (E * μ) ≤ γ ^ 4 / 2 * volume.real U * (E * μ) * 𝓢.w (Z * V).rank →
          Reaches 𝓢 Z B U μ ((1 - 10 * γ) * D * volume.real U) (2 / γ ^ 4 * D) := by
  obtain ⟨v0, v1⟩ := v
  have q := sub_pos.2 v1; have b0 : 0 < D * volume.real U + ε := by positivity
  obtain ⟨η, ⟨e0, e1⟩, -, e2⟩ := (Eventually.and (Ioo_mem_nhdsGT (show 0 < ε / 4 by positivity)) (Ioc_mem_nhdsGT (mul_pos e (mul_pos d0 v0)))).exists
  obtain ⟨θ, one, ⟨t0, t1⟩, -, t2⟩ := ((eventually_sinks (framed F b0) u d0.le (by linarith) e0).and
    (inter_mem (Ioc_mem_nhdsGT e0) (Ioc_mem_nhdsGT (div_pos (mul_pos d0 v0) q)))).exists
  obtain ⟨_, two⟩ := (eventually_sinks (framed F b0) u.compl (sub_nonneg.2 t2)
    (by rw [probReal_compl_eq_one_sub u, sub_mul, div_mul_cancel₀ _ q.ne']; nlinarith) e0).exists
  filter_upwards [eventually_few_added_sections F u v0 b0 (add_pos d0 t0).le e, eventually_gt_atTop 0] with E few E0 ξ x0
  obtain ⟨A, one, two, few, a0⟩ := (one.and (two.and (few.and (eventually_gt_atTop 0)))).exists
  filter_upwards [exists_seeds F bal (one.and (two.and (few.and (eventually_inPiece a0.le b0.le x0 e)))) 0 ω]
  rintro _ ⟨x, -, -, ⟨rfl, rfl⟩, ⟨⟨J₀, j, low⟩, ⟨Y, y, -⟩, few, piece⟩, -⟩
  have := x.pos; have := j.le; have r := x.rank_pos A (D * volume.real U + ε)
  obtain ⟨J, hi, lo, flat, -⟩ := (𝓢.w.restrict (𝓢.plane ⁻¹' U)).exists_flat θ (D * (A * x.κ)) J₀ (x.frame A (D * volume.real U + ε)).kernel
  replace j := j.shrink (.of_forall (x.rank_frame _ _)) hi lo t0.le
  obtain ⟨B, i, form⟩ := exists_form _ j.le j.ge
  obtain ⟨_, k⟩ := (j.pair y).form form
  rw [show D + θ + (D * volume.real U / (1 - volume.real U) - θ) = D / (1 - volume.real U) by field_simp; ring] at k
  have rank (z) := (congrFun i.rank_eq z).symm.trans (x.rank_frame _ _ z)
  refine ⟨B, piece.iso i le_rfl, k.hasSection (x.old F i) rank (by positivity) e.le (by nlinarith),
    Sinks.zero.hasSection (x.old F i) rank le_rfl e.le (mul_pos e r), fun γ ⟨g0, g1⟩ l Z y μ ry y0 m0 deficit => ?_⟩
  have steady : B.Steady 𝓢.w := by
    obtain ⟨_, _, h⟩ := x.piece_frame A (D * volume.real U + ε)
    obtain ⟨_, a⟩ := (B.sampled_source_kernel.symm ▸ (h.isPiece.mono le_sup_left).iso i).exists_values
    simpa [Samp.Steady] using st.allSteady a
  replace low := (steady.restrict _).le_hull_fibre fun s p => low.trans ((flat s p).trans (form.hullAt ..).ge)
  replace few := few B _ (η + θ) ⟨x.rank_frame _ _, J, form, j.le, j.ge, by linarith [j.inside]⟩
  have key := le_hull_mul (w := 𝓢.w.restrict (𝓢.plane ⁻¹' U)) (X := B.map red) (Z := Z.map red) (V := (Q.plain (turned x.ω x.p 0 E)).map red) (ν := E * μ)
    (ν' := E * (A * x.κ)) (d := D / E) (v := (1 / 2) ^ (turned x.ω x.p 0 E).card) (by simpa only [Samp.rank_map] using rank) (by simpa using ry) (by simp) (by simp) r y0
    (by positivity) (by simpa [𝓢.prob_plane u]) (by positivity) (by positivity) (by positivity) g0 g1
  simp only [← Samp.map_mul, Weight.mass_restrict, 𝓢.prob_plane u, show D / E * (E * (A * x.κ)) = D * (A * x.κ) by field_simp] at key
  rw [Frames.mean_rank_mul_plain] at deficit
  refine .of_fibre ?_ (by positivity)
  convert key (le_trans (by grw [← l, e2]; linarith) low) (by grw [few, l])
    ((Samp.deficit_le_of_le _ (𝓢.w.restrict_le _)).trans (deficit.trans_eq (by simp [funext ry]; ring))) using 1
  · simp [Samp.rank_mul', ry, rank]; field_simp
  · congr 1; field_simp

end RankTwoForms.Leaf.Near
