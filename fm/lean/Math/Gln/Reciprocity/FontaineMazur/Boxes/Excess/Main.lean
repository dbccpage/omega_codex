import Gln.Reciprocity.FontaineMazur.Boxes.Excess.Readings
import Gln.Reciprocity.FontaineMazur.Boxes.Excess.Tower

noncomputable section

open Finset Real FontaineMazurTheory.Traces CatZeroCone EuclideanCone
open scoped NNReal RealInnerProductSpace BigOperators

namespace FontaineMazurTheory.Boxes.AdicRep

open Excess

variable {Γ : Type} [Group Γ] {B : Base} {W : FrobeniusSetting Γ} {L : AdicRep Γ B}

variable (L) in
theorem high_pair (M : Model) {q : ℕ} (v : M.Place q) (δ : ℝ) (k : ℕ) {n : ℕ} (y : M.Point (L.Reg n)) :
    (M.atDepth v δ).pair (L.high M.toPoints k n) y =
      (M.atDepth v δ).pair (L.low M.toPoints k n) y + M.mass y := by
  rw [← low_coneAdd_whole, Points.Pairing.coneAdd_whole_pair]

namespace Reader.IsIntegral

variable {R : L.Reader} (h : R.IsIntegral W)
include h

theorem high_pair_le (A : ℕ) : ∃ C : ℕ, ∀ (S : W.Stage) {t k N : ℕ}, S.level ≤ L.kernel N →
    t + C * log (k + 2) ≤ k → k ≤ N → ∀ {q : ℕ}, q.Prime → q ∉ W.bad → ∀ {b X δ : ℝ}, 0 < b →
    q * ((N : ℝ) + 2) ^ C ≤ X → b * q ^ 2 * ((N : ℝ) + 2) ^ C ≤ δ → ∀ γ : S.Place q → Γ,
    𝔼 v, (S.atDepth v δ).pair (L.high S.toPoints k N) (R.box S t N b X (γ v)) ≤ ((k : ℝ) ^ A)⁻¹ := by
  obtain ⟨C₀, tower⟩ := h.isTower
  obtain ⟨C, hC⟩ := IsTower.excess_le W L.coarse C₀ A
  refine ⟨C, fun S t k N level gap le q hq good b X δ hb hX hδ γ => ?_⟩
  simpa only [L.high_pair S.toModel, box, low_self, Points.neg_inner, sub_neg_eq_add] using
    hC (tower S t level) gap le hq good hb hX hδ γ

theorem high_size_pair_le : ∃ C : ℕ, ∀ (S : W.Stage) {t N : ℕ}, S.level ≤ L.kernel N → 1 ≤ t → t ≤ N →
    ∀ {q : ℕ}, q.Prime → q ∉ W.bad → ∀ {b X δ : ℝ}, 0 < b →
    q * ((N : ℝ) + 2) ^ C ≤ X → b * q ^ 2 * ((N : ℝ) + 2) ^ C ≤ δ → ∀ γ : S.Place q → Γ,
    𝔼 v, (S.atDepth v δ).pair (L.high S.toPoints t N) (R.box S t N b X (γ v)) ≤
      C * (t : ℝ) ^ (3 / 4 : ℝ) := by
  obtain ⟨C₀, tower⟩ := h.isTower
  obtain ⟨C, hC⟩ := IsTower.excess_size_le W L.coarse C₀
  refine ⟨C, fun S t N level one le q hq good b X δ hb hX hδ γ => ?_⟩
  simpa only [L.high_pair S.toModel, box, low_self, Points.neg_inner, sub_neg_eq_add] using
    hC (tower S t level) one le hq good hb hX hδ γ

theorem low_pair_le : ∃ C : ℕ, ∀ (S : W.Stage) {t N : ℕ}, S.level ≤ L.kernel N → 1 ≤ t → t ≤ N →
    ∀ {q : ℕ}, q.Prime → q ∉ W.bad → ∀ {b X δ : ℝ}, 0 < b →
    q * ((N : ℝ) + 2) ^ C ≤ X → b * q ^ 2 * ((N : ℝ) + 2) ^ C ≤ δ → ∀ γ : S.Place q → Γ,
    𝔼 v, (S.atDepth v δ).pair (L.low S.toPoints t N) (R.box S t N b X (γ v)) ≤
      -(R.total * (t * B.unit)) + C * (t : ℝ) ^ (3 / 4 : ℝ) := by
  obtain ⟨C, hC⟩ := h.high_size_pair_le
  obtain ⟨c, hc⟩ := R.abs_mass_box_sub_le W
  refine ⟨C + c, fun S t N level one le q hq good b X δ hb hX hδ γ => ?_⟩
  have mono := pow_mono N (Nat.le_add_right C c)
  have high := hC S level one le hq good (X := X) (δ := δ) hb (by grw [mono, hX]) (by grw [mono, hδ]) γ
  have far : ((t : ℝ) + 2) ^ c ≤ X := by
    grw [le, pow_mono N (Nat.le_add_left c C), ← hX]
    exact le_mul_of_one_le_left (by positivity) (mod_cast hq.pos)
  have mass : R.total * (t * B.unit) - c ≤ 𝔼 v, S.mass (R.box S t N b X (γ v)) := le_expect univ_nonempty
    fun v _ => by linarith [(abs_le.1 (hc S (level.trans (L.kernel_le_coarse N)) le hb far (γ v))).1]
  simp only [L.high_pair S.toModel, expect_add_distrib] at high
  have : 1 ≤ (t : ℝ) ^ (3 / 4 : ℝ) := one_le_rpow (mod_cast one) (by norm_num)
  push_cast
  linarith [mul_le_mul_of_nonneg_left this c.cast_nonneg]

theorem low_inner_le : ∃ C : ℕ, ∀ (S : W.Stage) {t N : ℕ}, S.level ≤ L.kernel N → 1 ≤ t → t ≤ N →
    ∀ {b X : ℝ}, 0 < b → ((N : ℝ) + 2) ^ C ≤ X → ∀ γ : Γ,
    ⟪L.low S.toPoints t N, R.box S t N b X γ⟫ ≤
      -(R.total * (t * B.unit)) + C * (t : ℝ) ^ (3 / 4 : ℝ) := by
  obtain ⟨C, hC⟩ := h.low_pair_le
  obtain ⟨q, prime, good⟩ := Nat.infinite_setOf_prime.exists_notMem_finset W.bad
  refine ⟨q + C, fun S t N level one tN b X hb hX γ => ?_⟩
  exact le_trans (le_expect univ_nonempty fun v _ => Points.Pairing.inner_le_pair ..)
    ((hC S level one tN prime good hb (by grw [le_pow N q, ← pow_add, hX]) le_rfl fun _ => γ).trans
      (by gcongr; omega))

theorem le_norm_box_sq : ∃ C : ℕ, ∀ (S : W.Stage) {t N : ℕ}, S.level ≤ L.kernel N → 1 ≤ t → t ≤ N →
    ∀ {b X : ℝ}, 0 < b → ((N : ℝ) + 2) ^ C ≤ X → ∀ γ : Γ,
    R.total ^ 2 / L.rank * (t * B.unit) - C * (t : ℝ) ^ (3 / 4 : ℝ) ≤ ‖R.box S t N b X γ‖ ^ 2 := by
  obtain ⟨C, hC⟩ := h.low_inner_le
  have pos : (0 : ℝ) < L.rank := mod_cast R.rank_pos
  obtain ⟨a, ha⟩ : ∃ a : ℝ≥0, R.total = a * L.rank :=
    ⟨⟨_, div_nonneg R.total_nonneg pos.le⟩, (div_mul_cancel₀ _ pos.ne').symm⟩
  obtain ⟨c, hc⟩ := exists_nat_ge (2 * a * C : ℝ)
  refine ⟨C + c, fun S t N level one tN b X hb hX γ => ?_⟩
  have low := hC S level one tN hb ((pow_mono N (by omega)).trans hX) γ
  have sq := sq_nonneg ‖a • L.low S.toPoints t N ∔ R.box S t N b X γ‖
  rw [norm_coneAdd_sq, EuclideanCone.norm_smul, mul_pow, L.norm_low_sq _ tN, CatZeroCone.inner_smul_left] at sq
  grw [low, ha] at sq
  have t0 : 0 ≤ (t : ℝ) ^ (3 / 4 : ℝ) := by positivity
  rw [show R.total ^ 2 / L.rank = (a : ℝ) ^ 2 * L.rank by rw [ha]; field_simp]
  push_cast
  linarith [mul_le_mul_of_nonneg_right hc t0, mul_nonneg C.cast_nonneg t0]

end Reader.IsIntegral

end FontaineMazurTheory.Boxes.AdicRep
