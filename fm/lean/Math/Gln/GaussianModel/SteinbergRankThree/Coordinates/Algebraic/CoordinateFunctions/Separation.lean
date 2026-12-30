import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.CoordinateFunctions.Defs
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Separation.Main

namespace SteinbergRankThree.Coordinates.Pattern.ReadBy
open Filter Topology GaussianFoundations GaussianFoundations.Galois Maass Half

variable [Datum] {σ : Scale} {K M : Lin} [Tensor K] [Complete K] [IsRich K] [Tensor M] {p : Pattern M} {Q : Set (Reader M)} {g g' : Addrˣ}

theorem tendsto [AdicAction σ K] (r : p.ReadBy Q) (j : SitedFieldEmbedding M K) {l : Filter Hs}
    (h : ∀ q ∈ Q, Tendsto (fun z => dist ((q.map j).coord g z) ((q.map j).coord g' z)) l (𝓝 0)) (u) :
    Tendsto (fun z => dist (((p.map j).pull 1 u).coord g z) (((p.map j).pull 1 u).coord g' z)) l (𝓝 0) := Metric.tendsto_nhds.2 fun ε e => by
  obtain ⟨n, _, q, m, k⟩ := r u (Set.toFinite {g, g'}).isCompact (ε / 3) (by positivity)
  filter_upwards [(tendsto_finsetSum .univ fun k _ => h _ (m k)).eventually_lt_const (u := ε / 3) (by simpa)] with z s
  have a := k j 1 (one_mem _) g (by simp) z
  have b := k j 1 (one_mem _) g' (by simp) z
  rw [one_mul] at a b; rw [dist_comm] at a
  rw [Real.dist_0_eq_abs, abs_dist]
  exact (dist_triangle4 ..).trans_lt ((add_le_add (add_le_add a ((p.map j).dist_mix_le_sum ..)) b).trans_lt (by linarith))

theorem exists_coord [RankTwoForms.ValuedField K] [AdicField σ K] (r : p.ReadBy Q) {j : SitedFieldEmbedding M K} (b : (p.map j).Basic)
    (n : ∀ e : E, g'.1 ≠ addr (algebraMap E D e) * g) (l : Filter Hs := generic Hs) [l.NeBot] (le : l ≤ generic Hs := by exact le_rfl) : ∃ q ∈ Q, ∃ h,
      ¬Tendsto (fun z => dist (((q.map j).translate h).coord g z) (((q.map j).translate h).coord g' z)) l (𝓝 0) := by
  obtain ⟨h, u, ρ, pos, t⟩ := b.exists_coord n
  by_contra! k
  simp only [← coord_mul, ← Reader.coord_mul] at k t
  exact pos.ne' (tendsto_nhds_unique (t.mono_left le) (r.tendsto j (fun q m => k q m h) u))

end SteinbergRankThree.Coordinates.Pattern.ReadBy
