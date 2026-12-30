import Gln.GaussianModel.RankTwo.Congruence.Fibre.GaussFibre.HullPreservation.Defs
import Gln.GaussianModel.RankTwo.Congruence.Fibre.GaussFibre.HullPreservation.CountableDensity
import Gln.GaussianModel.RankTwo.Congruence.Fibre.GaussFibre.HullPreservation.FarDimensions
import Gln.GaussianModel.RankTwo.Congruence.Fibre.GaussFibre.HullPreservation.Multiples
import Gln.GaussianModel.RankTwo.Descent.Module

namespace RankTwoForms.Congruence.Fibre.Keeps
open GaussianFoundations GaussianFoundations.Galois Maass ValuedField Filter Topology MeasureTheory Points Heights.Complete
open Descent (blocksOf)
variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [ValuedField K] {r C n d a η Λ : ℝ} {φ : Component.Level}

section
variable {P : Type} {𝓢 : Component.Surface K P} (𝓕 : Frames 𝓢)

def FibreHullBound (τ : Kind) (σ : ℝ) (V : Samp K.Res P) (Λ c : ℝ) : Prop := ∀ᶠ y in (𝓝[>] 0).curry (𝓕.frames τ.a τ.b), ∀ M N (e : Fibre.Chart N),
  Fibre.Between 𝓢 y.2 τ.m τ.k 0 y.1 M → M ≤ N → N ≤ y.2.lat → (e.fibre y.2.kernel M * V).hull 𝓢.g (Λ * (σ * y.2.κ)) ≤ c * (σ * y.2.κ * y.2.rank)

theorem IsFar.late [Counted 𝓢] (h : IsFar r C n φ) (d0 : 0 < d) (d1 : d ≤ 1) (large : 32 * C ≤ r * d) (l : 0 ≤ Λ) :
    FibreHullBound 𝓕 (.far r C n φ) (r ^ 2) 1 Λ (n ^ 2 + d) := by
  have lt : 𝓕.dim (.far r C n φ) (d / 8) < (n ^ 2 + d) * r ^ 2 := (h.counts 𝓕 d0 d1 large).2.trans_le (by
    linear_combination d * r ^ 2 * pow_le_one₀ (n := 2) (one_half_pos.le.trans h.n_mem.1) h.n_mem.2)
  have v := h.valid
  generalize Kind.far r C n φ = τ at *
  obtain ⟨k, k0, small⟩ := exists_pos_mul_lt (mul_pos (by positivity : 0 < d / 8) (sub_pos.2 lt)) (2 + Λ * r ^ 2)
  obtain ⟨η, η0, near⟩ := 𝓕.len_le v k0
  refine eventually_curry_iff.2 ?_
  filter_upwards [Ioo_mem_nhdsGT η0, Ioo_mem_nhdsGT k0] with ℓ ⟨_, l1⟩ ⟨_, l2⟩
  filter_upwards [𝓕.eventually_exists v (near.and ((𝓕.hull_le_dim v (θ := d / 8) (Λ := Λ * r ^ 2) (by positivity) (by positivity) k0).and
    (𝓕.eventually_holds τ k0)))] with X ⟨Y, _, near, up, x, y⟩ M N c m i j
  have := x.hasLim; have := x.κ_pos; have := x.rank_pos
  rw [mul_one, Chart.fibre, Samp.hull_sampled .., ← mul_assoc]
  refine le_of_mul_le_mul_left (a := d / 8) ?_ (by positivity)
  linear_combination hull_leads_le 𝓢 x c i j m.within τ.k (d / 8) (Λ * r ^ 2) + X.κ * X.rank * (up + small + near M m.le (m.defect.trans l1.le) +
    hull_le_add 𝓢 x m.le y.le y.within (τ.k + d / 8) (Λ * r ^ 2) + Λ * r ^ 2 * (m.excess_twist_le x + l2.le))

end

theorem eventually_block (a1 : 2 ≤ a) {T : Set (ℝ × ℕ)} (h : T ∈ 𝓝[>] 0 ×ˢ atTop) : ∀ᶠ p in Descent.late, ∃ q ∈ T, ∃ A ∈ Set.Icc (a / 2) a,
    ∀ σ > 0, (Member.block 1 1 q.1 q.2).map (· * .of 1 (A * σ)) = (blocksOf p 0 a).map (· * .of 1 σ) := by
  have t : Tendsto (fun δ => ⌊a / δ⌋₊) (𝓝[>] 0) atTop := tendsto_nat_floor_atTop.comp (tendsto_inv_nhdsGT_zero.const_mul_atTop (by positivity))
  refine eventually_curry_iff.2 ?_
  filter_upwards [t.eventually (tendsto_prod_swap.eventually h).curry, t.eventually_gt_atTop 0, Ioo_mem_nhdsGT one_pos] with δ h j0 ⟨d0, d1⟩
  have lo := (div_lt_iff₀ d0).1 (Nat.lt_floor_add_one (a / δ)); have hi := (le_div_iff₀ d0).1 (Nat.floor_le (by positivity : 0 ≤ a / δ))
  simp only [blocksOf]
  generalize ⌊a / δ⌋₊ = j at *
  filter_upwards [(tendsto_inv_atTop_nhdsGT_zero.comp (tendsto_id.atTop_div_const (by positivity : 0 < j * δ))).eventually h, eventually_gt_atTop 0] with r h r0
  refine ⟨(j * δ / r, j), by simpa using! h, j * δ, ⟨by linarith, hi⟩, fun σ (σ0 : 0 < σ) => ?_⟩
  simp only [Member.block, blocks, zero_div, Nat.floor_zero, Multiset.replicate_zero, zero_add, Multiset.map_replicate, Member.mirror_of]
  congr 1; ext : 1 <;> simp [funext_iff, Member.axis, j0, d0, r0, σ0]
  simp (disch := positivity) only [← Leg.real_mul]
  constructor <;> field_simp

variable {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K} {Q : Sample S f} {𝓢 : Component.Surface K Q.P} {𝓕 : Frames 𝓢}

theorem eventually_frame_upper_bound_blocksOf (h : Padded Q 𝓕) (η0 : 0 < η) (l : 0 ≤ Λ) : ∀ᶠ γ in 𝓝[>] 0, ∀ a ≥ γ⁻¹, ∀ b ≥ γ⁻¹, ∀ᶠ p in Descent.late, ∀ s, Member.degree s 0 ≤ b →
    Member.degree s 1 ≤ γ * a → ∃ y > 0, ∀ᶠ r in atTop, ∀ C n φ, IsFar r C n φ → C ≤ r * y → ∀ L ∈ Set.Icc 0 (Λ * (a * b)),
      FibreHullBound 𝓕 (.far r C n φ) (r ^ 2) (pad Q (r ^ 2) (blocksOf p 0 a + s)) L ((1 + η) * (a * b) / 2 ^ (blocksOf p 0 a + s).card) := by
  obtain ⟨ε, e0, e1, e2, e3⟩ : ∃ ε > 0, ε < 1 / 3 ∧ Λ * ε < 1 ∧ (1 + 9 * ε) * (1 + ε) ^ 2 < 1 + η := by
    refine Eventually.exists_gt (.and ?_ (.and ?_ ?_)) <;> exact ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simp [η0])
  obtain ⟨ξ, x0, h⟩ := h ε ⟨e0, e1.le⟩
  filter_upwards [Ioo_mem_nhdsGT (half_pos x0), Ioo_mem_nhdsGT (by positivity : 0 < ε / 4)] with γ ⟨g0, g1⟩ ⟨_, g2⟩ a ga b gb
  have a0 := (inv_pos.2 g0).trans_le ga; have b0 := (inv_pos.2 g0).trans_le gb
  rw [ge_iff_le, inv_le_iff_one_le_mul₀ g0] at ga gb
  replace ga : 4 ≤ ε * a := by nlinarith
  replace gb : 4 ≤ ε * b := by nlinarith
  obtain ⟨y, y0, h⟩ := h (1 / (2 * a)) (by positivity)
  filter_upwards [eventually_block (a := a) (by nlinarith) h] with p ⟨q, H, A, ⟨lo, hi⟩, eq⟩ s s0 s1
  have A0 : 0 < A := by linarith
  refine ⟨y * A, by positivity, ?_⟩
  filter_upwards [((tendsto_pow_atTop two_ne_zero).const_mul_atTop A0).eventually (H b b0.le)] with r H C n φ far slow L ⟨L0, L1⟩
  have r2 := far.two_le; have ⟨n0, n1⟩ := far.n_mem
  have ⟨m0, m1⟩ := abs_le.1 (far.abs_mean.trans (one_div_le_one_div_of_le two_pos r2))
  obtain ⟨t, t0, H⟩ := H (s.map (· * .of 1 (r ^ 2))) (by simpa) (by rw [Member.degree_mul, Member.of_one (by positivity), ← mul_assoc]; gcongr; nlinarith)
    _ far.valid rfl (by grw [hi, Kind.far_a, ← n0]; field_simp; rfl) (by rw [Kind.far_b]; linear_combination r * slow)
    (by rw [IsFar.integral_m, Kind.far_b]; linarith) ((1 + ε) * a * r ^ 2 * ((1 + ε) * b))
    (by rw [IsFar.integral_m, Kind.far_a, Kind.far_b, ← add_mul]; gcongr ?_ * _ * ?_ <;> linarith)
  obtain ⟨t', t0', small⟩ := exists_pos_mul_lt (sub_pos.2 e3) ((1 + ε) ^ 2 / ε)
  refine eventually_curry_iff.2 ?_
  filter_upwards [Ioo_mem_nhdsGT t0, Ioo_mem_nhdsGT t0'] with ℓ ⟨_, l1⟩ ⟨_, l2⟩
  filter_upwards [H, eventually_valid] with X H x M N c m i j
  have := x.κ_pos; have := x.rank_pos
  generalize hu : blocksOf p 0 a + s = u
  have split : (Q.plain (s.map (· * .of 1 (r ^ 2))) * (Q.near (A * r ^ 2)).plain (box 1 q.1 q.2)).map red =
      pad Q (A * r ^ 2) (Member.block 0 1 q.1 q.2) * pad Q (r ^ 2) u := by
    rw [Samp.map_mul, ← pad_eq, ← pad, ← hu, pad_add, pad_add, pad_eq Q (Member.block 1 ..), eq _ (by positivity), ← pad_eq, mul_rotate']
  have up := (m.deeper x le_rfl l2.le).hull_mul_le x c i j (v := (1 / 2) ^ q.2 * (1 / 2) ^ u.card)
    (fun z => by rw [← Samp.rank_map _ red, split]; simp [Member.block]) (by positivity) zero_le_one (by positivity) fun V v e d o =>
      H V M v e d m.le o (m.defect.trans l1.le)
  rw [split, one_mul, mul_left_comm (c.fibre ..)] at up
  replace up := (Samp.RankGE.mul_hull_le (y := (1 / 2) ^ q.2) (Samp.HasRank.of_forall (by simp [Member.block])).ge _ (by positivity)).trans up
  refine (Samp.hull_mono _ _ ?_).trans (le_of_mul_le_mul_left (up.trans ?_) (by positivity))
  · grw [L1]; field_simp; nlinarith
  rw [one_div_pow 2 u.card]
  linear_combination (1 / 2) ^ q.2 / 2 ^ u.card * (a * b * r ^ 2 * X.κ * X.rank) * small

end RankTwoForms.Congruence.Fibre.Keeps
