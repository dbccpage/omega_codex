import Gln.GaussianModel.RankTwo.Descent.Sides.AuxiliarySystems.FlatFrames
import Gln.GaussianModel.RankTwo.Descent.Sides.AuxiliarySystems.SmallDepths
import Gln.GaussianModel.RankTwo.Descent.Sides.AuxiliarySystems.FlatLatticeTransfer
import Gln.GaussianModel.RankTwo.Points.Values.LangtonTheorem

noncomputable section
namespace RankTwoForms.Points.Quadrics
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology ValuedField Descent Pads
variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [ValuedField K] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K} (Q : Quadrics S f) {ε τ : ℝ}

theorem exists_flat (R : ℝ) (t : 0 < τ) (e : 0 < ε) : ∀ᶠ p in late, ∀ᶠ q in S.variety.pads τ, ∃ T, Q.IsFlat q T p R ε := by
  classical
  obtain ⟨η, η0, η1⟩ := Degree.exists_small (fun η => max (η - 1 / 4) (4 * η * (R * R) - ε / 2)) (b := 0) (by simpa)
  simp only [max_lt_iff, sub_neg] at η1
  obtain ⟨δ, d0, C, C1, transfer⟩ := exists_transfer (K := K.Res) Q.w η0 η1.1.le
  obtain ⟨a, a0, aR, big⟩ := ((eventually_gt_atTop 0).and ((eventually_ge_atTop R).and
    ((((tendsto_id.const_div_atTop τ).add_const 1).pow 2).eventually_le_const (u := 1 + δ / 6) (by simpa)))).exists
  rw [id, div_add_one a0.ne', div_pow, div_le_iff₀ (by positivity)] at big
  obtain ⟨ζ, z0, z1⟩ := exists_between (show 0 < min (ε / 2) (min (δ * τ ^ 2) (δ / 6 * a ^ 2)) by positivity)
  simp only [lt_min_iff] at z1
  have pos : 0 < δ * a ^ 2 := by positivity
  obtain ⟨θ, θ0, frames⟩ := exists_frames Q (add_pos t a0) (Λ := 2 * a ^ 2) (by positivity) z0
  obtain ⟨θ', θ1, wide⟩ := exists_hull_le S a0 t (Λ := C * a ^ 2) (by positivity) z0
  obtain ⟨ξ, x0, x1⟩ := exists_between (show 0 < min 1 (min θ θ') by positivity)
  simp only [lt_min_iff] at x1
  filter_upwards [frames, eventually_exists_isBox_prod_blocksOf S a0 (div_pos x0 four_pos)] with p frames ⟨b, ⟨b0, b1⟩, box⟩
  have ow := S.over_prod (blocksOf p a a)
  have wide : S.hull (S.prod (blocksOf p a a)) (fun _ => τ) (C * a ^ 2) < (1 + δ) * a ^ 2 := by
    have := wide b ⟨b0, b1⟩ _ 0 (box_mono box (by linarith)) (by simp [θ1.le])
    grw [S.prod_zero, mul_one, b1] at this; linarith
  filter_upwards [S.variety.pads_isPad ∅ τ (div_pos x0 four_pos), (S.variety.tendsto_pads τ ow (by positivity)).eventually_le_const wide,
    (S.variety.tendsto_pads_one t (sq_nonneg τ)).eventually_const_le (u := (1 - δ / 6) * τ ^ 2) (by rw [min_self]; linarith)] with ⟨T, κ⟩ ⟨pad, k0, _⟩ hi lo
  simp only [GenericSurface.variety_const] at k0 hi lo
  have pad : Descent.IsBox S τ (ξ / 4) T := pad
  have o := box_over pad
  have r0 := o.pos
  have v0 := ow.pos
  obtain ⟨L, lat, rank, depth⟩ := Q.generic.exists_flat (over_sysOver S f o) (ε := δ / 6 * (τ ^ 2 * κ * T.rank)) (by positivity)
  obtain ⟨Y, κ', B, oy, k1, flat, up⟩ := frames {T, T * S.prod (blocksOf p a a)}
  have y0 := oy.pos
  have lw := lat.mul (Q.isLattice_plain Q.w (blocksOf p a a))
  have rl := lat.fibreRank
  have rb := flat.lattice.fibreRank
  rw [← sysOver_mul] at lw
  rw [rank_sysOver] at rank rl rb
  have full {u v} (m : u ∈ Set.Icc 0 a) (n : v ∈ Set.Icc 0 a) := flat.full u ⟨m.1, by linarith [m.2]⟩ v ⟨n.1, by linarith [n.2]⟩
  simp only [Full, Q.above_univ] at full
  have top := full ⟨a0.le, le_rfl⟩ ⟨a0.le, le_rfl⟩
  have unit (x) : κ' / κ * (κ * x) = κ' * x := by field_simp
  have fibre : (1 - δ) * (τ ^ 2 * κ * T.rank) ≤ (L.map red).hull Q.w (τ ^ 2 * κ) := by
    have h := le_hull_fibre Q.w (B := B * Q.plain (blocksOf p a a)) (m := κ' * (a * a)) rank ((rb.mul (Q.hasRank_blockFibre _ p a a)).congr (by ext; simp))
      r0.le (by positivity) (by positivity) (by positivity) (depth (τ ^ 2 * κ) (by positivity)).1
    have up := up _ (by simp) _ ⟨by positivity, by linarith⟩ (box_mono (box_mul ⟨x0.le, x1.1.le⟩ pad box) x1.2.1.le) _ lw
    grw [Sys.rank_mul, mul_right_comm L, mul_assoc L, b1, show 2 * a ^ 2 * κ' = 2 * (κ' * (a * a)) by ring] at up
    grw [lat.hull_sysOver Q.generic o, ← (le_div_iff₀ k0).1 lo, up, Samp.map_mul, top] at h
    refine le_of_mul_le_mul_left (a := κ' * a ^ 2 * (Y.rank * (S.prod (blocksOf p a a)).rank)) ?_ (by positivity)
    linear_combination h + τ ^ 2 * κ * κ' * T.rank * Y.rank * (S.prod (blocksOf p a a)).rank * (big + 3 * z1.2.2.le)
  refine ⟨L, lat, fun u ⟨u0, u1⟩ v ⟨v0, v1⟩ => ?_⟩
  have n0 := (S.over_prod (blocksOf p u v)).pos
  rw [Full, Q.above_univ]
  refine (transfer (s := κ' / κ) (ν := κ * (a * a)) rl rb (Q.hasRank_blockFibre _ p a a) r0 y0 ow.pos (by positivity) (by positivity) (by positivity) fibre ?_ ?_ ?_
    (Q.hasRank_blockFibre _ p u v) n0.le ⟨by positivity, by gcongr <;> linarith⟩).trans ?_
  · grw [unit, top, show ζ ≤ δ * a ^ 2 by linarith]; exact le_of_eq (by ring)
  · grw [unit, ← Samp.map_mul, Samp.hull_map_le, Samp.hull_mono _ _ (show _ ≤ 2 * a ^ 2 * κ' by linear_combination (by positivity : 0 ≤ a ^ 2 * κ')),
      up T (by simp) τ ⟨t.le, by linarith⟩ (box_mono pad (by linarith)) L lat, z1.2.1]
    exact le_of_eq (by field_simp)
  · grw [blockFibre, ← Samp.map_mul, Samp.hull_map_le, lw.hull_sysOver Q.generic (o.mul ow), Sys.rank_mul, show C * (κ * (a * a)) = C * a ^ 2 * κ by ring, (div_le_iff₀ k0).1 hi]
    exact le_of_eq (by ring)
  · have : 4 * η * (u * v) + ζ ≤ ε := by grw [mul_le_mul u1 v1 v0 (u0.trans u1)]; linarith
    dsimp only
    grw [unit, full ⟨u0, u1.trans aR⟩ ⟨v0, v1.trans aR⟩, ← this]; exact le_of_eq (by field_simp)

end RankTwoForms.Points.Quadrics
