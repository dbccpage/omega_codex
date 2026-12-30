import Gln.GaussianModel.RankTwo.Congruence.Fibre.GaussFibre.Roots.YomdinIterated
import Gln.GaussianModel.RankTwo.Congruence.Fibre.GaussFibre.Roots.FlatGaussFibre

namespace RankTwoForms.Congruence.Fibre
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Component Heights Heights.Complete Filter Topology
variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {𝓢 : Surface K P} [Heights.Complete.Counted 𝓢] {𝓕 : Frames 𝓢}

theorem cubes (r : Rules 𝓕) (two : TwoStep 𝓕) : Cubes 𝓕 := by
  intro k k0
  obtain ⟨γ, γ0, Λ, Λ0, roots⟩ := Roots.out k0 (e := 1 / k) (by positivity)
  obtain ⟨δ, δ0, δ₁, δ₂, δ₄⟩ : ∃ δ > 0, δ ≤ γ / 2 ∧ δ ≤ (γ / 8) ^ 2 / 2 ∧ δ ≤ (γ / 8) ^ 4 := by
    simp only [← le_min_iff]; exact ⟨_, by positivity, le_rfl⟩
  obtain ⟨ζ, two, ζ0 : 0 < ζ⟩ := ((two _ (half_pos γ0)).and self_mem_nhdsWithin).exists
  obtain ⟨C, first⟩ := r.first γ0
  obtain ⟨C', second⟩ := r.second δ0 (Λ := Λ + 2) (by positivity)
  refine ⟨ζ, ζ0, C, fun n hn a b m a0 b1 skew hm => ?_⟩
  have b0 : 0 < b := by linarith
  have n0 : 0 < n := by linarith [hn.1]
  obtain ⟨B, B0, Bb, Bζ⟩ := ((eventually_gt_atTop 0).and ((eventually_ge_atTop (C' * b)).and (eventually_ge_atTop (C' * ζ)))).exists
  obtain ⟨W, v', hW, second⟩ := second ζ0 B0
  obtain ⟨A, aA, big, -, absorb⟩ := ((eventually_ge_atTop a).and (((tendsto_id.const_mul_atTop (half_pos γ0)).eventually_ge_atTop ((1 + δ) * a)).and
    ((tendsto_atTop_add_const_left _ a tendsto_id).eventually second))).exists
  have A0 := a0.trans_le aA
  obtain ⟨D, D0, two, worn, high⟩ := ((eventually_gt_atTop 0).and ((two n hn (a + A) b m (by positivity) b0 hm).and second)).exists
  obtain ⟨η, η0, two⟩ := two (Λ * n) (by positivity)
  obtain ⟨V, v, hV, first⟩ := first b1 skew a0 aA _ ((eventually_copies.1 two).and ((r.steady (by positivity) b0).and (absorb b b0 Bb)))
  refine ⟨η, η0, ?_⟩
  filter_upwards [eventually_valid, tendsto_pair.eventually first] with X x ⟨⟨two, steady, top⟩, wears⟩ M between
  obtain ⟨c, Y, bij, iso, fibre, -⟩ := exists_free_chart x (sup_le (between 0).le (between 1).le) (by within [(between 0).within])
  refine ⟨c, fun J far => ?_⟩
  have le (Z) : c.leads Z ≤ red c.E := (fib.mono inf_le_left).trans_eq (fib_lat _)
  have j := far.trans (le _)
  obtain ⟨S₁, c₁, oM⟩ := exists_lies_family M
  obtain ⟨⟨S₂, c₂, oφ⟩, ⟨S₃, c₃, oE⟩, S₄, c₄, oJ, oR⟩ := And.intro (exists_on c.φ.graph) (And.intro (exists_on c.E) (Sys.exists_sites J (c.leads (M 1))))
  obtain ⟨V, valid, d, rfl, rfl⟩ := Space.exists_off hV.rank hV.pos (x.countable.union (c₁.union (c₂.union (c₃.union c₄))))
  have whole : V.source = ⊤ := by have := valid.hasLim; exact eq_of_le_of_rk_le le_top (by simpa [Space.toSample₂] using hV.size.ge)
  simp only [Set.disjoint_union_right, disjoint_comm (b := V.sites)] at d
  obtain ⟨d, d₁, d₂, d₃, d₄⟩ := d
  have mul : (V • X).toSample₂ = X.toSample₂ * V.toSample₂ := (Space.toSample_mul valid x.toValid d).trans (mul_comm ..)
  specialize two (V • X) (Prod.ext mul rfl) (x.smul valid d) (mul ▸ steady) M (fun i => (between i).block x valid whole d (Lies.compl (oM i) d₁)) c J far
  have := 𝓕.neBot_frames D0 ζ0
  obtain ⟨N, hN, two, ⟨L, i, i', e, Z, iso', eq, flat⟩, worn, high⟩ :=
    (eventually_valid.and (two.and ((exists_flat_chart r D0 ζ0 δ0).and (tendsto_pair.eventually (worn.and (high ζ ζ0 Bζ)))))).exists
  specialize two L i i' e
  have block {J Z} := c.samp_kernel_smul_sup_eq_mul (J := J) (Z := Z) bij x valid whole d (On.compl oφ d₂) (On.compl oE d₃)
  have e₁ := block (On.compl oJ d₄) (Class.bot _) j bot_le
  simp only [sup_bot_eq] at e₁
  rw [e₁, block (On.compl oR d₄) (On.compl oJ d₄) (le _) j, eq, mul_assoc Λ] at two
  have := x.hasLim; have := x.κ_pos; have := x.rank_pos; have := hN.κ_pos; have := hN.rank_pos; have := hV.pos; have := hW.pos
  have : HasLim (c.kernel X.kernel) := by unfold Chart.kernel; infer_instance
  have rank : (Z.map red).rank = fun _ => N.rank := by rw [Samp.rank_map, ← iso'.rank_eq, hN.rank_toSample]
  have knife {V : Samp K P} {v} (h : IsCuttingBlock V v) : IsCuttingBlock (V.map red) v := ⟨by simpa using h.size, h.pos, by simpa using h.rank⟩
  have down {X Y : Samp K P} {s t} (h : X.Iso Y) (l : s ≤ t) (p : 0 ≤ s) : (Y.map red).hull 𝓢.g s ≤ X.hull 𝓢.g t :=
    (Y.hull_map_le _ _ p).trans ((h.hull_eq _ p).ge.trans (X.hull_mono _ l))
  simp only [Frame.pair, id, Samp.rank_mul', x.rank_toSample, valid.rank_toSample, hN.rank_toSample, Weight.const, Weight.IsMean.mass_eq, one_mul] at top high big
  refine roots 𝓢.g (α := A / a) (B := B / n) (ν := n * (D * N.κ)) j (le _) (fun z => ?_) (knife hV) (knife hW) (congrFun rank) x.rank_pos hN.rank_pos
    (by positivity) (by positivity) (by positivity) (by positivity) ?_ ?_ ?_ (two.trans ?_)
  · rw [← Samp.rank_sampledSystem, ← fibre, Samp.rank_map, ← iso.rank_eq, x.rank_toSample]
  · rw [← fibre, div_div_eq_mul_div]; exact wears Y iso
  · rw [← fibre, ← Samp.map_mul, ← Samp.map_mul, show n * a * X.κ * (A / a) * (B / n) = X.κ * A * B by field_simp]
    refine ((down ((iso.mul_right _).mul_right _) (by gcongr <;> linarith) (by positivity)).trans top).trans ?_
    linear_combination X.κ * B * (X.rank * V.rank * v') * (big + A * δ₁)
  · rw [show n * (D * N.κ) * (B / n) = N.κ * D * B by field_simp]
    have mean : 𝓢.g (Z.map red * W.map red).rank = N.rank * v' := by simp [-Samp.rank_map, Samp.rank_mul', rank, (knife hW).rank]
    refine le_of_eq_of_le (by rw [mean]; ring) (((worn Z iso').mono le_rfl δ₄).yomdin (knife hW).rank (ν := N.κ * D * B) ?_ ?_)
    · rw [show (1 + δ) * ζ / B * (N.κ * D * B) = (1 + δ) * (D * ζ * N.κ) by field_simp, rank, Weight.const, Weight.IsMean.mass_eq]
      refine le_trans ?_ (flat.trans (Samp.hull_mono _ _ (le_mul_of_one_le_left (by positivity) (by linarith))))
      linear_combination D * ζ * N.κ * N.rank * (2 * δ₂ + (γ / 8) ^ 2 * δ0.le)
    · rw [mean, ← Samp.map_mul]
      exact ((down (iso'.mul_right _) (by gcongr; linarith) (by positivity)).trans high).trans (by gcongr; linarith)
  · rw [show (V • X).rank = V.rank * X.rank from rfl]
    linear_combination γ * (D * N.κ) * (X.rank * V.rank * N.rank) * hn.1

end RankTwoForms.Congruence.Fibre
