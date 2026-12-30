import Gln.GaussianModel.RankTwo.Leaf.ColumnBlocks.Spans.LatticeRelations
import Gln.GaussianModel.RankTwo.Leaf.ColumnBlocks.Frames.Basic
import Gln.GaussianModel.RankTwo.Points.Values.LangtonTheorem

namespace RankTwoForms.Leaf.Near
open GaussianFoundations GaussianFoundations.Galois Maass ValuedField Points Component Descent Filter Topology
variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [ValuedField K] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K} {Q : Sample S f}
  {𝓢 : Surface K Q.P} {ζ : ℝ}

theorem eventually_spanned [(seeds 𝓢).NeBot] (fits : 𝓢.Fits Q) (steady : Q.Steady 𝓢.w) (z0 : 0 < ζ) :
    ∀ᶠ t in 𝓝[>] 0, ∀ ω, ∀ D > 0, ∀ ε > 0, ∀ᶠ p in late, ∀ B b, ∀ Λ ≥ 0, InProduct Q (b + t) B →
      (∀ F μ, Probes 𝓢.w F μ t (Q.plain (turned ω p 0 D)) D ε → ∀ θ ∈ Set.Ioc 0 1, (b - t) * μ * 𝓢.w (F * B).rank ≤ (F * B).hullAt 𝓢.w θ (Λ * μ)) →
        ∀ ξ > 0, Spanned 𝓢.w (InPiece Q 𝓢.w ξ) B ζ := by
  obtain ⟨T, T0, T1, lt⟩ := ((eventually_lt_nhds one_pos).and (eventually_lt_nhds z0)).exists_gt
  filter_upwards [Ioo_mem_nhdsGT T0, Ioo_mem_nhdsGT (show 0 < ζ * T / (4 + ζ) by positivity)] with t ⟨t0, small⟩ ⟨_, gap⟩ ω D D0 ε ε0
  rw [lt_div_iff₀ (by positivity)] at gap
  obtain ⟨Θ, Θ0, thin⟩ := exists_between (mul_pos ε0 D0)
  have k : Tendsto (fun η => (Θ + t) * Θ / (Θ - 2 * η) / (D - η)) (𝓝 0) (𝓝 _) := ContinuousAt.tendsto (by fun_prop (disch := simp [Θ0.ne', D0.ne']))
  have k' : Tendsto (fun η => η / (D - η)) (𝓝 0) (𝓝 _) := ContinuousAt.tendsto (by fun_prop (disch := simp [D0.ne']))
  obtain ⟨η, η0, half, short, wear, fine⟩ := ((eventually_lt_nhds (half_pos Θ0)).and <| (eventually_lt_nhds D0).and <|
    (k.eventually_lt_const (u := t / D + ε) (by simp only [mul_zero, sub_zero]; field_simp; linarith)).and (k'.eventually_le_const (u := ε) (by simpa))).exists_gt
  rw [late, eventually_curry_iff]
  filter_upwards [eventually_bind.1 (fits.fillsRow_turn D η η0), self_mem_nhdsWithin, (tendsto_floor_mul D0.le).eventually_const_le (sub_lt_self D η0)]
    with δ h (d0 : 0 < δ) near
  filter_upwards [h.curry.self_of_nhds, eventually_gt_atTop 0] with r fill r0 B b Λ Λ0 ⟨s, deg, iso⟩ complete ξ ξ0 h depth
  have le := (le_div_iff₀ d0).1 (Nat.floor_le (div_pos D0 d0).le)
  have block : turned ω (δ, r) 0 D = .replicate ⌊D / δ⌋₊ ((skew δ r).mirror.turn ω) := by simp [turned]
  obtain ⟨L, price, dear⟩ := ((eventually_gt_atTop Λ).and (eventually_ge_atTop ((T + b + 2 * t) / ζ))).exists
  obtain ⟨A, A0, high, rel⟩ := ((eventually_gt_atTop 0).and <| (absorbs (𝓢 := 𝓢) (L := 2 * D) (turned ω (δ, r) 0 D) T0 (by positivity) (sub_pos.2 T1)).and <|
    absorbs (𝓢 := 𝓢) s T0 (Λ0.trans price.le) t0).exists
  obtain ⟨𝒰, u⟩ := exists_ultrafilter_le (seeds 𝓢)
  have := unbounded (x := id) u
  have frame := isFrame (x := id) u fits A0 T0
  have := sub_pos.2 short; have := sub_pos.2 small; have : 0 < Θ - 2 * η := by linarith
  have := eventually_spans (R := fun x : Seed 𝓢 => x.frame A T) (u := T - t) (v := (1 / 2) ^ s.card) (Θ := Θ) (τ := 2 * η) (η := η) (a := ⌊D / δ⌋₊ * δ)
    (by rwa [sub_add_cancel]) (fun x => ?_) (by simpa [block, Sample.plain] using (fill ω _ le).2) (by simp) (by simp [← iso.size_eq])
    (by simp [← iso.rank_eq]) (by linarith) (lt_of_le_of_lt (by gcongr) wear) (le_trans (by gcongr) fine) price ((div_le_iff₀' z0).1 dear) (by linarith) depth
    ((high.filter_mono u).mono fun x h => h.trans ?_) ((rel.filter_mono u).mono fun x h => ?_) complete (a0 := by linarith)
  · obtain ⟨x, h, i⟩ := (this.and (u (eventually_inPiece A0.le T0.le ξ0 (sub_pos.2 lt)))).exists
    exact ⟨_, by simpa using i, h⟩
  · obtain ⟨s, σ, m⟩ := x.piece_frame A T
    obtain ⟨V, v⟩ := ((x.frame A T).sampled_source_kernel ▸ m.isPiece.mono le_sup_left).exists_values
    exact steady.allSteady (by simpa only [inf_of_le_right (Samp.kernel_le ..)] using v)
  · have := x.pos; have := Samp.mean_rank_nonneg (x.frame A T * Q.plain (turned ω (δ, r) 0 D)) 𝓢.w
    gcongr ?_ * _ * _
    simp [block, Member.degree, d0, r0]; linarith
  · have := x.pos; have := Λ0.trans_lt price; have := Samp.mean_rank_nonneg (x.frame A T * Q.plain s) 𝓢.w
    have i := (Samp.Iso.refl (x.frame A T)).mul iso
    rw [← i.hull_eq (Λ := L * (A * x.κ)) 𝓢.w, ← i.rank_eq]
    exact h.trans (by gcongr ?_ * _ * _; linarith)

end RankTwoForms.Leaf.Near
