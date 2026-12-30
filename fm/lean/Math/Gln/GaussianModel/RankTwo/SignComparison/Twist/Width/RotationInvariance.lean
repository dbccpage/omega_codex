import Gln.GaussianModel.RankTwo.Heights.Frames.Exact.Filters.Generic.CuttingBlocks
import Gln.GaussianModel.RankTwo.Heights.CompleteSystems.NearLegRotation

namespace RankTwoForms.Heights.ExactFrameFilter
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Points Component ValuedField

variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [ValuedField K] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K} {Q : Sample S f}
  {𝓢 : Surface K Q.P} {c ε : ℝ} {i : Fin 2} (u : LegTurn)

theorem edge_turn (i) {δ r} (d : 0 < δ) (p : 0 < r) : letI m := edge i δ r * nearTurn u; m.g = 1 ∧ m.scale i = δ ∧ m.scale i.rev = δ / r := by
  simpa using edge_spec i d p

variable (F : 𝓢.Fits Q)
include F

theorem eventually_hasWideGeneratingCuts_turn (ruled : Q.Ruled 𝓢.w) (p : 0 < c) (e : 0 < ε) : ∀ᶠ x in shapes, HasWideGeneratingCuts 𝓢 i (knife (Q.turn u) i x, x.1) c ε := by
  have big : ∀ᶠ m : ℕ in atTop, 0 < m ∧ (1 : ℝ) / m ≤ ε ∧ 2 * c / m ≤ ε / 2 := (eventually_gt_atTop 0).and
    (((tendsto_const_div_atTop_nhds_zero_nat _).eventually_le_const e).and ((tendsto_const_div_atTop_nhds_zero_nat _).eventually_le_const (half_pos e)))
  simp only [eventually_curry_iff]
  filter_upwards [(tendsto_nat_floor_atTop.comp (tendsto_atTop_add_const_right _ (-1) (tendsto_id.atTop_div_const p))).eventually big, eventually_ge_atTop c]
    with A big le
  have a0 := p.trans_le le
  obtain ⟨m, ⟨m0, e₁, e₂⟩, lo, hi⟩ : ∃ m : ℕ, (0 < m ∧ (1 : ℝ) / m ≤ ε ∧ 2 * c / m ≤ ε / 2) ∧ (m + 1) * c ≤ A ∧ A ≤ (m + 2) * c :=
    ⟨⌊A / c + -1⌋₊, big, (le_div_iff₀ p).1 (by linarith [Nat.floor_le (a := A / c + -1) (by linarith [(one_le_div p).2 le])]),
      (div_le_iff₀ p).1 (by linarith [Nat.lt_floor_add_one (A / c + -1)])⟩
  filter_upwards [ruled i m m0, generic_ruled F.generic i m m0, eventually_gt_atTop 0] with n ⟨R, d, deg, small, r₀, h⟩ generic n0
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop r₀] with r r0 r1
  obtain ⟨g, x, y⟩ := edge_turn u i (δ := A / n) (by positivity) r0
  obtain ⟨M, l, cut⟩ := h _ g (by grw [x, y, r1, mul_div_cancel₀ _ r0.ne'])
  obtain ⟨R', d', M', deg', small', l', cut'⟩ := generic (edge i (A / n) r * nearTurn u)
  have width : n / m * (edge i (A / n) r * nearTurn u).scale i ≤ c + ε / 2 := by grw [x, ← e₂]; field_simp; linarith
  have time : c / (𝓢.w (knife (Q.turn u) i (A, n, r)).rank * A) ≤ 2 ^ n / (m + 1) := by rw [rank_knife (Q := Q.turn u)]; field_simp; linarith
  obtain ⟨a, e₃⟩ := isRuler F (deg.act _) l ((mul_le_mul_of_nonneg_right small (Member.pos ..).le).trans width) e
  obtain ⟨b, e₄⟩ := isRuler F deg' l' (small'.trans width) e
  rw [SitedFieldEmbedding.rank_sysMap] at e₃
  exact ⟨⟨_, b, e₄ ▸ cut'.mono time e₁⟩, _, a, e₃ ▸ cut.mono time e₁⟩

theorem isCuttingBlock_turn (F' : 𝓢.Fits (Q.turn u)) (e : 0 < ε) : ∀ᶠ x in shapes, IsCuttingBlock 𝓢 i ε (knife (Q.turn u) i x) x.1 ∧ AddsAll 𝓢 (fun k => (Pi.single i x.1 : _ → ℝ) k + ε) ε (knife (Q.turn u) i x) := by
  simp only [eventually_curry_iff]
  filter_upwards [eventually_ge_atTop ε⁻¹, eventually_ge_atTop 1] with A large a1
  have a0 : 0 < A := by positivity
  have t : Tendsto (fun n : ℕ => A / n) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_const_div_atTop_nhds_zero_nat A, (eventually_gt_atTop 0).mono fun _ _ => Set.mem_Ioi.2 (by positivity)⟩
  obtain ⟨δ, (d : 0 < δ), raise⟩ := (eventually_mem_nhdsWithin.and (raises_pow S i a0 e)).exists
  filter_upwards [t.eventually (Cuts.small d), t.eventually (eventually_skewParameterFilter (F'.fillsRow A (ε / A / 2) (by positivity)) 0),
    ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).const_div_atTop A).eventually_le_const e, eventually_gt_atTop 0] with n ⟨d0, d1⟩ fills fine n0
  have eq : n * (A / n) = A := by field_simp
  filter_upwards [fills, eventually_gt_atTop 0, tendsto_inv_atTop_zero.eventually_le_const d, (tendsto_id.const_div_atTop A).eventually_le_const e] with r fills r0 r1 r2
  obtain ⟨-, x, y⟩ := edge_turn u i d0 r0
  refine ⟨⟨by simpa using! isAlg_plain 𝓢 (.replicate n (edge i (A / n) r * nearTurn u)), by simp, ⟨.replicate n _, Q.plain_replicate, by simpa [y, ← mul_div_assoc _ _ r, eq] using r2⟩,
    large, by rwa [rank_knife (Q := Q.turn u), inv_mul_eq_div], 2 * (ε / A / 2), by linarith, ε / A / 2, by linarith [div_le_self e.le a1], ?_⟩,
    (raise _ n (x.trans_le d1) (by rw [x, y]; linear_combination A / n * r1) (by rw [x, eq])).member_pow F⟩
  replace fills := (fills 0 (by simp)).1 n
  simp only [Prod.fst_zero, Real.exp_zero, mul_one, eq] at fills
  fin_cases i; exacts [(fills le_rfl).1, (fills le_rfl).2]

end RankTwoForms.Heights.ExactFrameFilter
