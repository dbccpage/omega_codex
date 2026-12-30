import Gln.Motives.AbelianVarieties.Shtukas.Positivity.Cover.Sheaves.FibresAndSections
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ShtukaTheory.Positive.Cover.Sheaves
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory Set Filter
open AbelianMotives (Z kappa logPrime QGroup)

variable {𝒲 : HeightedPlaceSystem} {X : Colours 𝒲} {k : ℕ} {p : Nat.Primes} {N : OpenNormalSubgroup GalQ} {S : Stage X k p N}
  {Ω : Type} [Finite Ω] [Nonempty Ω]

structure Cores (m : Measure (Z S.L.G)) (J : Set ℝ) (r r' δ : ℝ) {n : ℕ} (A : Fin n → Set (Z S.L.G)) : Prop where
  eq : ∀ i, ∃ (A' : Set (ℝ × X.G)) (σ : GalQ ⧸ N.toSubgroup), MeasurableSet A' ∧ (∀ y ∈ A', y.1 ∈ J) ∧
    A i = {z | (z.t, S.L.φ z.g) ∈ A' ∧ S.L.κ z.g = σ}
  small : ∀ i, MeasurableSet (A i) ∧ m (A i) ≠ 0 ∧ ∀ z ∈ A i, z.t ∈ J ∧ ∀ y ∈ A i, S.L.Near r y z
  apart : ∀ i j, i ≠ j → Disjoint (S.L.thick r' (A i)) (S.L.thick r' (A j))
  rest : m.real ({z | z.t ∈ J} \ ⋃ i, A i) ≤ δ * m.real {z | z.t ∈ J}

def cell (A : Set (Z S.L.G)) (t : ℝ) (γ : X.G) (σ : GalQ ⧸ N.toSubgroup) : Prop := ∃ g, S.L.φ g = γ ∧ S.L.κ g = σ ∧ ⟨t, g⟩ ∈ A

namespace Cores
variable {m : Measure (Z S.L.G)} {J : Set ℝ} {r r' δ t : ℝ} {n : ℕ} {A : Fin n → Set (Z S.L.G)} (h : Cores m J r r' δ A)
include h

theorem mem {i z} (m : z ∈ A i) : z.t ∈ J := ((h.small i).2.2 z m).1

theorem cell_iff {i g} : cell (A i) t (S.L.φ g) (S.L.κ g) ↔ ⟨t, g⟩ ∈ A i := by
  obtain ⟨A', σ, -, -, e⟩ := h.eq i
  exact ⟨fun ⟨g', a, b, c⟩ => by simpa [e, a, b] using c, fun m => ⟨g, rfl, rfl, m⟩⟩

theorem measurable (i t σ) : MeasurableSet {γ | cell (A i) t γ σ} := by
  obtain ⟨A', τ, m, -, e⟩ := h.eq i
  have c : IsClosed {g | S.L.κ g = σ} := (IsLocallyConstant.iff_isOpen_fiber.2 (isOpen_colour S.L)).isClosed_fiber σ
  convert (c.isCompact.image S.L.continuous).measurableSet.inter ((measurable_prodMk_left (x := t) m).inter (.const (σ = τ))) using 1
  rw [e]
  ext γ
  constructor
  · rintro ⟨g, rfl, rfl, a⟩; exact ⟨⟨g, rfl, rfl⟩, a⟩
  · rintro ⟨⟨g, rfl, rfl⟩, a⟩; exact ⟨g, rfl, rfl, a⟩

theorem unique (r0 : 0 < r') {i j γ σ} (a : cell (A i) t γ σ) (b : cell (A j) t γ σ) : i = j := by
  obtain ⟨g, rfl, rfl, a⟩ := a
  exact by_contra fun n => Set.disjoint_left.1 (h.apart i j n) (subset_thick r0 a) (subset_thick r0 (h.cell_iff.1 b))

theorem sum_le {V} (fin : m V ≠ ⊤) (sub : ∀ i, S.L.thick r' (A i) ⊆ V) : ∑ i, m.real (S.L.thick r' (A i)) ≤ m.real V := by
  rw [← measureReal_iUnion_fintype h.apart (fun _ => (isOpen_thick ..).measurableSet) fun i => measure_ne_top_of_subset (sub i) fin]
  exact measureReal_mono (iUnion_subset sub) fin

theorem le_sum (fin : m {z | z.t ∈ J} ≠ ⊤) : (1 - δ) * m.real {z | z.t ∈ J} ≤ ∑ i, m.real (A i) := by
  have := h.rest
  rw [measureReal_sdiff (s₁ := {z : Z S.L.G | z.t ∈ J}) (iUnion_subset fun i z => h.mem) (.iUnion fun i => (h.small i).1) fin] at this
  linarith [measureReal_iUnion_fintype_le (μ := m) A]

end Cores

theorem exp_le_three {a : ℝ} (h : a ≤ 1) : Real.exp a ≤ 3 := (Real.exp_le_exp.2 h).trans Real.exp_one_lt_three.le

theorem abs_exp_sub {a b R : ℝ} (ha : a ≤ 1) (hb : b ≤ 1) (h : |a - b| < R⁻¹ / 3) : |Real.exp a - Real.exp b| ≤ R⁻¹ := by
  have r := (abs_nonneg _).trans h.le
  have key {a b : ℝ} (ha : a ≤ 1) (h : a - b < R⁻¹ / 3) : Real.exp a - Real.exp b ≤ R⁻¹ := by
    have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (b - a)) (Real.exp_pos a).le
    rw [← Real.exp_add, add_sub_cancel] at this
    nlinarith [exp_le_three ha, Real.exp_pos a]
  rw [abs_sub_lt_iff] at h
  exact abs_sub_le_iff.2 ⟨key ha h.1, key hb h.2⟩

theorem depth_le {u δ a ρ : ℝ} (t : ℝ) (u0 : 0 < u) (u1 : u + δ ≤ 1) (ha : a ≤ δ / 2) (ρ0 : 0 < ρ) (hρ : 8 * ρ ≤ δ) :
    Real.exp t * u ≤ (u + δ - a) * Real.exp (t - 2 * ρ) := by
  have : u ≤ (u + δ - a) * Real.exp (-(2 * ρ)) :=
    le_trans (by nlinarith) (mul_le_mul (by linarith : u + δ / 2 ≤ _) (Real.add_one_le_exp _) (by linarith) (by linarith))
  rw [sub_eq_add_neg t, Real.exp_add, mul_left_comm]
  gcongr

theorem over_of_near {V : Set (Z S.L.G)} {z ρ} (m : MeasurableSet V) (h : ∀ y ∈ V, S.L.Near (2 * ρ) y z) (l : 8 * ρ ≤ 1) :
    S.L.Over (z.t - 2 * ρ) (z.t - 2 * ρ + 1 / 2) V :=
  ⟨m, fun y k => by have := abs_lt.1 (h y k).1; constructor <;> linarith⟩

theorem curve_mono {M : StageLattice S Ω} {K μ μ' H} (h : M.Curve K μ H) (l : μ ≤ μ') : M.Curve K μ' H :=
  ⟨h.left, h.anti, fun u k => le_trans (by gcongr) (h.rank u k), h.ht⟩

structure Large (X : Colours 𝒲) (p : Nat.Primes) (δ c R : ℝ) : Prop where
  δ0 : 0 < δ
  δ1 : 100 * δ ≤ 1
  c0 : 0 < c
  c1 : c ≤ 1
  one : 100 ≤ R
  le_δ : 100 ≤ δ * R
  le_c : 100 ≤ c * R
  window : ∀ x ≥ R, X.q₀ < x ∧ p.val < x ∧ |∑ q ∈ win x, wt q - 1 / 2| ≤ δ / 2
  period : ∀ a ≥ Real.log R, ∀ s : Finset Nat.Primes, (∀ q, logPrime q ∈ Ioo a (a + logPrime p) → q ∈ s) →
    (1 - δ) * logPrime p ≤ ∑ q ∈ s, wt q

theorem eventually_large (X : Colours 𝒲) (p) {δ c : ℝ} (δ0 : 0 < δ) (δ1 : 100 * δ ≤ 1)
    (hc : c ∈ Ioc 0 1) : ∀ᶠ R in atTop, Large X p δ c R := by
  filter_upwards [eventually_ge_atTop 100, (tendsto_id.const_mul_atTop δ0).eventually_ge_atTop 100,
    (tendsto_id.const_mul_atTop hc.1).eventually_ge_atTop 100,
    eventually_forall_ge_atTop.2 ((eventually_gt_atTop (X.q₀ : ℝ)).and ((eventually_gt_atTop (p.val : ℝ)).and (eventually_sum_window_sub_half_le (half_pos δ0)))),
    Real.tendsto_log_atTop.eventually (eventually_forall_ge_atTop.2 (long_sum δ0 (log_pos p)))] with R a b d e f
  exact ⟨δ0, δ1, hc.1, hc.2, a, b, d, e, f⟩

theorem Large.bounds {δ c R : ℝ} (h : Large X p δ c R) : 0 < R ∧ 0 < R⁻¹ ^ 3 ∧ 100 * R⁻¹ ≤ δ ∧ R⁻¹ ^ 3 ≤ R⁻¹ ∧
    5 * R⁻¹ ^ 3 ≤ c * (R⁻¹ / 3) ∧ c * (R⁻¹ / 3) ≤ R⁻¹ ∧ (R⁻¹ ^ 3) ^ 2 * R ^ 3 = R⁻¹ ^ 3 ∧ R ≤ R ^ 3 := by
  have R0 : 0 < R := by linarith [h.one]
  have i := inv_pos.2 R0
  have a := (mul_inv_le_iff₀ R0).2 h.le_δ
  have b := (mul_inv_le_iff₀ R0).2 h.le_c
  have l : R⁻¹ ≤ 1 := by linarith [h.c1]
  exact ⟨R0, by positivity, a, pow_le_of_le_one i.le l (by simp), by nlinarith [pow_le_pow_of_le_one i.le l (by simp : 2 ≤ 3)],
    by nlinarith [h.c1], by field_simp, le_self_pow₀ (by linarith [h.one]) (by simp)⟩

variable (S) in
def frobeniusLogPair (q : Nat.Primes) (y : S.Pl q) : Z S.L.G := ⟨logPrime q, S.g q y⟩

theorem measurable_frobeniusLogPair (q) : Measurable (frobeniusLogPair S q) := AbelianMotives.Z.measurable_mk measurable_const (S.measurable q)

end ShtukaTheory.Positive.Cover.Sheaves
