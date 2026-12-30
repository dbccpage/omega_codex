import Gln.GaussianModel.RankTwo.Heights.Frames.Exact.Filters.BalancedLattices

noncomputable section
namespace RankTwoForms.Heights.ExactFrameFilter
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Points Component ValuedField

variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [ValuedField K] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K} {Q : Sample S f}
  {𝓢 : Surface K Q.P} {X Y T : Samp K Q.P} {a b : Fin 2 → ℝ}

theorem Ready.mul_block (R : Ready 𝓢) {α : Type*} {l : Filter α} {V : α → Samp K Q.P} (p : ∀ i, 0 ≤ a i) (q : ∀ i, 0 < b i) (v : Tendsto V l (under 𝓢 a))
    (h : ∀ σ > 0, ∃ (D : α → _) (κ : α → ℝ), Tendsto D l (under 𝓢 fun _ => σ) ∧ Tendsto (fun n => (V n * D n, κ n)) l (flats 𝓢 (a · + σ))) :
    Tendsto (fun p => (V p.1 * p.2.1, p.2.2)) (l.curry (late 𝓢 b)) (late 𝓢 (a + b)) := by
  refine tendsto_limitFilter_iff.2 ⟨fun s m => v.eventually ((eventually_curry_iff.1 ((tendsto_mul_pads (q · |>.le)).eventually_mem m)).mono fun _ h => frameFilter_le_pads h),
    ((tendsto_mul_under (q · |>.le)).comp (v.prodMap tendsto_fst_under)).mono_left curry_le_prod, fun θ t ε e => eventually_curry_iff.2 ?_⟩
  obtain ⟨τ, z, rfl⟩ : ∃ τ > 0, 4 * τ + τ = ε := ⟨ε / 5, by positivity, by ring⟩
  have := p 0; have := p 1; have := q 0; have := q 1
  refine of_small ?_
  filter_upwards [small id 1 one_pos, small (· * (b 0 * b 1 + (a 0 + b 0) * (a 1 + b 1))) (τ ^ 2 * (b 0 * b 1)) (by rw [zero_mul]; positivity)] with η (o : η < 1) le n
  refine of_small ?_
  filter_upwards [small (fun σ => η * (b 0 * b 1 + (a 0 + σ + b 0) * (a 1 + σ + b 1))) (τ ^ 2 * (b 0 * b 1)),
    eventually_all.2 fun i => small ((1 + η / 6) * b i + ·) ((1 + η / 3) * b i) (by simp [q]; linarith)] with σ le lt s
  obtain ⟨D, κ, d, h⟩ := h σ s
  obtain ⟨𝒴, m, k⟩ := R.le_hull_mul (a := (a · + σ)) (fun i => by linarith [p i]) q (2 * τ) z
  filter_upwards [h.eventually k, v.eventually eventually_isAlg, d.eventually eventually_isAlg,
    d.eventually (R.tendsto_under 0 (η / 6) (η / 3) (b 0) (b 1) _ _ (fun _ => s.le) (lt 0) (lt 1))] with i k v d adds
  have below := (adds.mono_left (flats_le_pads.trans (pads_le_box 0 q (by positivity)))).eventually (eventually_below η)
  filter_upwards [R.exists_flat q ((eventually_isFlat 0 (pow_pos z 2)).and (below.and m)) t z] with X ⟨Y, ⟨⟨y, (_ : 0 < X.2), flat⟩, below, m⟩, up⟩
  have := y.pos; have := v.pos; have := d.pos
  have pos : 0 ≤ (a 0 + σ + b 0) * (a 1 + σ + b 1) * X.2 := by positivity
  obtain ⟨F, sub, c, tame⟩ := exists_tame (X := Y.map red) (μ := b 0 * b 1 * X.2) ((d.hasRank 𝓢.w).map red)
    (flat.trans (Samp.hull_mono _ _ (show b 0 * b 1 * X.2 ≤ (a 0 + σ + b 0) * (a 1 + σ + b 1) * X.2 by gcongr <;> linarith))) (by
      grw [← Samp.map_mul, Samp.hull_map_le, mul_comm Y, below _ pos, d.mean_mul]
      linear_combination X.2 * (𝓢.w (D i).rank * 𝓢.w Y.rank) * le.le) z d.pos pos
  replace k := k _ m F sub (by simpa using c)
  have : IsFlat 𝓢 (4 * τ) ((a 0 + σ + b 0) * (a 1 + σ + b 1) * X.2) (Y * V i) := by
    dsimp only at k
    grw [mul_comm _ F, Samp.map_mul, ← mul_assoc F, tame, (sub.mul (.refl ((V i).map red))).hull_le, v.mean_mul] at k
    rw [IsFlat, Samp.map_mul, y.mean_mul]
    refine le_of_mul_le_mul_left (le_trans ?_ k) (by positivity)
    linarith [show 0 ≤ τ ^ 2 * ((a 0 + σ + b 0) * (a 1 + σ + b 1) * X.2) * (𝓢.w (V i).rank * 𝓢.w (D i).rank * 𝓢.w Y.rank) by positivity]
  dsimp
  exact (mul_comm X.1 _ ▸ up (this.balancedAt (half_pos t)) (by positivity) pos).of_le (by gcongr <;> linarith)

end RankTwoForms.Heights.ExactFrameFilter
