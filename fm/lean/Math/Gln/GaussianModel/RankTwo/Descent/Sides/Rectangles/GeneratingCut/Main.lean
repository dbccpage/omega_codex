import Gln.GaussianModel.RankTwo.Descent.Sides.AuxiliarySystems.Basic
import Gln.GaussianModel.RankTwo.Points.Ruled.Twist
import Gln.GaussianModel.RankTwo.Foundations.Cuts.Basic

noncomputable section
namespace RankTwoForms.Points.Quadrics
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology ValuedField Descent
variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [ValuedField K] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K} (Q : Quadrics S f) {t ε : ℝ}

theorem exists_ruler (i : Fin 2) (t0 : 0 < t) (e : 0 < ε) : ∀ᶠ a in atTop, ∀ᶠ p in late, ∃ X M, (S.surf.map f).Fixed X ∧ Q.IsLattice Q.w X M ∧
    (S.surf.map f).degrees X i ≤ t + ε ∧ (S.surf.map f).degrees X i.rev ≤ 1 ∧
    (M.map red).HasCut Q.w (![Q.blockFibre p a 0, Q.blockFibre p 0 a] i) (t / a * 2 ^ ⌊a / p.1⌋₊) X.rank ε := by
  have big : ∀ᶠ m : ℕ in atTop, 0 < m ∧ (1 : ℝ) / m ≤ ε ∧ 2 * t / m ≤ ε := (eventually_gt_atTop 0).and
    (((tendsto_const_div_atTop_nhds_zero_nat _).eventually_le_const e).and ((tendsto_const_div_atTop_nhds_zero_nat _).eventually_le_const e))
  filter_upwards [(tendsto_nat_floor_atTop.comp (tendsto_atTop_add_const_right _ (-1) (tendsto_id.atTop_div_const t0))).eventually big, eventually_ge_atTop t]
    with a big le
  have a0 := t0.trans_le le
  obtain ⟨m, ⟨m0, e₁, e₂⟩, lo, hi⟩ : ∃ m : ℕ, (0 < m ∧ (1 : ℝ) / m ≤ ε ∧ 2 * t / m ≤ ε) ∧ (m + 1) * t ≤ a ∧ a ≤ (m + 2) * t :=
    ⟨⌊a / t + -1⌋₊, big, (le_div_iff₀ t0).1 (by linarith [Nat.floor_le (a := a / t + -1) (by linarith [(one_le_div t0).2 le])]),
      (div_le_iff₀ t0).1 (by linarith [Nat.lt_floor_add_one (a / t + -1)])⟩
  rw [eventually_iff_nhdsGT_zero_atTop]
  filter_upwards [(tendsto_nat_floor_atTop.comp (tendsto_inv_nhdsGT_zero.const_mul_atTop a0)).eventually (Q.ruled i m m0), self_mem_nhdsWithin]
    with δ ⟨R, d, deg, small, r₀, h⟩ (d0 : 0 < δ)
  simp only [Function.comp, ← div_eq_mul_inv] at small h
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop r₀, eventually_ge_atTop (d i.rev * δ)] with r r0 r1 r2
  obtain ⟨u, g, x, y, eq⟩ : ∃ u : Member, u.g = 1 ∧ u.scale i = δ ∧ u.scale i.rev = δ / r ∧
      ![Q.blockFibre (δ, r) a 0, Q.blockFibre (δ, r) 0 a] i = (Q.member u ^ ⌊a / δ⌋₊).map red :=
    ⟨![skew δ r, (skew δ r).mirror] i, by fin_cases i <;> simp [blockFibre, blocksOf, blocks, d0, r0]⟩
  obtain ⟨M, l, c⟩ := h u g (by grw [x, y, r1, mul_div_cancel₀ _ r0.ne'])
  have ⟨fixed, bound⟩ := fixed_sysOver f (deg.act u).isOver (deg.tilt u)
  refine ⟨_, M, fixed, l, (bound _).trans ?_, (bound _).trans (by rwa [y, ← mul_div_assoc, div_le_one r0]), ?_⟩
  · grw [x, small, Nat.floor_le (by positivity), hi, ← e₂]; field_simp; rfl
  · rw [eq, rank_sysOver, SitedFieldEmbedding.rank_sysMap]
    exact c.mono (by rw [div_mul_eq_mul_div, div_le_div_iff₀ a0 (by positivity)]; linear_combination (2 : ℝ) ^ ⌊a / δ⌋₊ * lo) e₁

end RankTwoForms.Points.Quadrics
