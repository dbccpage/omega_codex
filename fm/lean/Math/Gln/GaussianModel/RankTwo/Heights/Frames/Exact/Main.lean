import Gln.GaussianModel.RankTwo.Heights.Frames.Exact.LatticeBases
import Gln.GaussianModel.RankTwo.Heights.Frames.ProductExistence
import Gln.GaussianModel.RankTwo.Heights.Frames.PolynomialRates

noncomputable section
namespace RankTwoForms.Heights
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Points Component ValuedField Set Exact

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E} {a b ζ : ℝ}

theorem Huge.Fits.exists_blocks {ℋ : Huge S j} {𝓢} (F : ℋ.Fits 𝓢) (c : ℝ) (p : 0 < a) (q : 0 < b) (z : 0 < ζ) :
    ∃ V V', Plain ζ ζ ![b, 0] V ∧ Plain ζ ζ ![0, a] V' ∧ ∃ᶠ p in Heights.bases S j ζ, ∀ u, ‖u‖ ≤ c → ∃ M, ℋ.Holds u p.1 M ∧ ∀ θ > 0,
      (M.toSample₂ * ℋ.plain u (V + V')).BalancedAt ℋ.Q.w θ ζ (a * b * p.2) ∧
        (M.toSample₂ * ℋ.plain u (V + V')).BalancedAt ℋ.γ θ (ζ + ((b + ζ) * c.exp + ζ) / θ) (a * b * p.2) := by
  obtain ⟨δ, h, d, l⟩ := ((frequently_bases j (eventually_valid.and (F.eventually_balanced c (a + b + ζ) (lt_min p q) z)) z).and (small (half_pos z))).exists
  obtain ⟨m, m0, m1⟩ := exists_mul_mem (b := b + ζ / 2) d q.le (by simpa)
  obtain ⟨k, k0, k1⟩ := exists_mul_mem (b := a + ζ / 2) d p.le (by simpa)
  have t (n : ℝ) : ∀ᶠ r : ℝ in atTop, n * ((1 + r.log) / r) ≤ ζ / 2 := by
    simpa [add_div] using ((tendsto_inv_atTop_zero.add Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).const_mul n).eventually_le_const
      (show _ < ζ / 2 by simpa)
  obtain ⟨r, ⟨h, o⟩, t, t'⟩ := ((h.and (eventually_ge_atTop 1)).and ((t (m * δ)).and (t (k * δ)))).exists
  refine ⟨_, _, ((Heights.plain_blocks d o m 0).near ?_).mono le_rfl (by linarith), ((Heights.plain_blocks d o 0 k).near ?_).mono le_rfl (by linarith), h.mono ?_⟩
  · simp [Fin.forall_fin_two, abs_of_nonneg (sub_nonneg.2 m0)]; constructor <;> linarith
  · simp [Fin.forall_fin_two, abs_of_nonneg (sub_nonneg.2 k0)]; constructor <;> linarith
  rintro _ ⟨x, ⟨v, H⟩, rfl, rfl, rfl⟩ u le
  obtain ⟨M, s, -⟩ := F.exists_isSeed v u countable_empty
  refine ⟨M, s.toHolds, fun θ t => ?_⟩
  have := v.κ
  have ⟨h, g⟩ := H u M le s m k ⟨min_le_of_right_le m0, by linarith⟩ ⟨min_le_of_left_le k0, by linarith⟩ θ t
  rw [show blocks x.δ x.r m 0 + blocks x.δ x.r 0 k = blocks x.δ x.r m k by simp [blocks]]
  exact ⟨h.of_le (by gcongr), (g.of_le (by gcongr)).mono le_rfl (by grw [← mul_assoc, m1, (MainLog.bounds le).2, half_le_self z.le])⟩

namespace Legs
variable {𝓛 : Legs S j} {𝓢 : Surface 𝓛.K 𝓛.Q.P} (F : 𝓛.Fits 𝓢)
include F

theorem hasBlocks : 𝓛.HasBlocks := fun A p ζ z => by
  obtain ⟨V, V', v, v', h⟩ := F.exists_blocks (max |𝓛.lo| |𝓛.hi|) p p z
  refine ⟨![V, V'], Fin.forall_fin_two.2 ⟨v.near (by simp [Fin.forall_fin_two]), v'.near (by simp [Fin.forall_fin_two])⟩, h.mono fun p h u m => ?_⟩
  obtain ⟨M, l, h⟩ := h u (norm_le_of_legBox m)
  exact ⟨_, l.lattice, sq A ▸ (h ζ z).1⟩

theorem seesPoints : 𝓛.SeesPoints := by
  set c := max |𝓛.lo| |𝓛.hi|
  refine (moderate_le (4 * 28 ^ 3 * c.exp) 3).mono fun η ζ e0 e1 _ _ le u m a X N deg n θ t a0 Y y => ?_
  obtain ⟨η, rfl⟩ : ∃ ξ, 28 * ξ = η := ⟨η / 28, by ring⟩
  replace e0 : 0 < η := by linarith
  obtain ⟨b, b0, rfl⟩ : ∃ b > 0, 4 * b * c.exp / η = θ := ⟨η * θ / (4 * c.exp), by positivity, by field_simp⟩
  replace a0 : a 0 ≤ η ^ 2 * b := a0.trans (by field_simp; linarith)
  obtain ⟨A, A0, a1⟩ := ((eventually_gt_atTop 0).and ((tendsto_id.const_mul_atTop (pow_pos e0 2)).eventually_ge_atTop (a 1))).exists
  obtain ⟨z, ⟨⟨z0, z1⟩, -, z2⟩, ⟨-, z3⟩, z4⟩ := (((small (c := η ^ 2 * b / 3)).and (small (c := η ^ 2 * A / 3))).and <| (small (c := η ^ 2 / 3)).and <|
    Balance.eventually_small (f := fun z => z + ((b + z) * c.exp + z) / (4 * b * c.exp / η)) (c := 2 * η) (by field_simp; nlinarith [mul_pos b0 c.exp_pos])).exists
  generalize 4 * b * c.exp / η = θ at *
  obtain ⟨V, V', v, v', h⟩ := F.exists_blocks c A0 b0 z0
  obtain ⟨⟨O, κ⟩, h, late⟩ := (h.and_eventually (eventually_isUpperBaseAt {prod S j (V + V') * X})).exists
  obtain ⟨M₀, m₀, h⟩ := h u (norm_le_of_legBox m)
  obtain ⟨T, count, lies⟩ := exists_lies Y
  obtain ⟨M, m, d, -, eq⟩ := Space.exists_off (X := M₀.toSample₂ * 𝓛.plain u (V + V')) (r := M₀.rank * (1 / 2) ^ (V + V').card) (by simp [m₀.valid.rank_toSample, pow_add])
    (mul_pos m₀.valid.rank_pos (by positivity)) (count.union n.valid.countable)
  have k0 : 0 < κ := late.pos
  have ⟨w, g⟩ := eq ▸ h θ t
  rw [disjoint_union_left] at d
  have x := n.mul ⟨m, eq ▸ m₀.lattice.mul (𝓛.isLattice_plain u _)⟩ d.2
  dsimp only [id] at *
  rw [mul_comm X, mul_assoc] at x
  have pos := x.valid.rank_pos
  have full := (n.lattice.balancedAt w).raise (μ' := (1 + 2 * η ^ 2) ^ 2 * (A * b) * κ) (τ := 4 * η ^ 2)
    (by linarith [show 0 ≤ (12 * η ^ 4 + 16 * η ^ 6) * (A * b * κ) by positivity])
  rw [mul_comm M.toSample₂, ← Space.toSample_mul n.valid m d.2, Samp.BalancedAt, x.lattice.mean_rank 𝓛.w_mem] at full
  have hull := late.hull (Λ := A * b / η) (Finset.mem_singleton_self _) ((v.add v').degrees.mul deg) ?_ (le_of_mul_le_mul_right ((mul_assoc ..).trans_le <|
    full.trans <| (Samp.hullAt_le_hull ..).trans (x.lattice.hull_le 𝓛.w_mem (x.rank_eq ▸ pos))) (x.rank_eq ▸ pos)) (by positivity)
  swap
  · have := deg.nonneg 1
    refine (mul_le_mul (b := (1 + 2 * η ^ 2) * b) (d := (1 + 2 * η ^ 2) * A) ?_ ?_ ?_ (by positivity)).trans_eq (by ring) <;> simp <;> linarith
  replace hull : _ ≤ (1 + 8 * η) * (A * b * κ) := hull.trans (by grw [z3]; field_simp; nlinarith [pow_le_pow_of_le_one e0.le (by linarith) (show 2 ≤ 4 by simp)])
  obtain ⟨R, i, -, rel⟩ := x.exists_relations (A * b / η * κ)
  have rel (v m) := (rel v m).trans (mul_le_mul_of_nonneg_right hull pos.le)
  have corank := (le_add_of_nonneg_right (mul_nonneg (by positivity) (Weight.share_nonneg ..))).trans (rel _ 𝓛.w_mem)
  have share (v) (m : v ∈ 𝓛.means) : v.share (N * M).kernel R ≤ 8 * η * (N * M).rank := le_of_mul_le_mul_left (a := A * b / η * κ)
    (((le_add_of_nonneg_left (exc_nonneg ..)).trans (rel v m)).trans (by field_simp; linarith)) (by positivity)
  have w := w.mono (η' := 2 * η) le_rfl (by nlinarith)
  have g := g.mono le_rfl z4
  have lies : Lies M.sitesᶜ Y := by sites [d.1]
  have := n.valid.share_le_of_balanced m d.2 w g i corank share y lies t (by positivity)
  have := n.valid.share_le_of_balanced m d.2 g w i corank (pair_comm 𝓛.Q.w _ ▸ share) y lies t (by positivity)
  rw [abs_le]; constructor <;> linarith

end Legs
end RankTwoForms.Heights
