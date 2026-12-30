import Gln.Reciprocity.FontaineMazur.Heights.Basic
import Gln.Reciprocity.FontaineMazur.Heights.TameFunctions

open Finset Filter Topology NumberField Discrete CatZeroCone EuclideanCone ModP FiltrationCone
open scoped NNReal RealInnerProductSpace Matrix
noncomputable section
namespace FontaineMazurTheory.Heights

variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F} {ι κ Γ Δ : Type} [Fintype ι]
  [Fintype κ] [Finite Γ] [Nonempty Γ] [Finite Δ] [Nonempty Δ]

open MeasureTheory

def orbitBase (p : ℕ) (t μ : ℝ) : ℝ := μ / p ^ periodIndex p t μ

def contactAt (p : ℕ) (t : ℝ) (a b : ℝ → ℝ) : ℝ := deg fun μ => b μ * (orbitBase p t μ * a (orbitBase p t μ))

@[fun_prop] theorem measurable_periodIndex (p : ℕ) (t : ℝ) : Measurable (periodIndex p t) := by
  unfold periodIndex; fun_prop

@[fun_prop] theorem measurable_orbitBase (p : ℕ) (t : ℝ) : Measurable (orbitBase p t) := by
  unfold orbitBase; fun_prop

variable {p i : ℕ} {t μ C : ℝ} {a b : ℝ → ℝ} (hp : 1 < p) (ht : 0 < t)
include hp ht

theorem mem_period : μ ∈ period p t i ↔ t < μ ∧ periodIndex p t μ = i :=
  Frobenius.mem_period_iff (σ := Unit) ⟨1, hp⟩ ht

theorem orbitBase_eq (mem : μ ∈ period p t i) : orbitBase p t μ = μ / p ^ i := by
  rw [orbitBase, ((mem_period hp ht).1 mem).2]

theorem orbitBase_mem (lt : t < μ) : orbitBase p t μ ∈ Set.Ioc t (p * t) := by
  obtain ⟨h₁, h₂⟩ := (mem_period hp ht).2 ⟨lt, rfl⟩
  exact ⟨(lt_div_iff₀' (by positivity)).2 h₁, (div_le_iff₀' (by positivity)).2 (by linarith)⟩

variable (ha : IsDivisor C a) (hb : IsDivisor C b) (above : ∀ μ, b μ ≠ 0 → t < μ)
include ha hb above

private theorem contact_bound {x y : ℝ} (pos : 0 < μ) (hx : x ∈ Set.Icc 0 (a (orbitBase p t μ)))
    (hy : y ∈ Set.Icc 0 (b μ)) : ‖y * (orbitBase p t μ * x) / μ‖ ≤ b μ / μ * (p * t * C ^ 2) := by
  obtain ⟨x₀, x₁⟩ := hx
  obtain ⟨y₀, y₁⟩ := hy
  by_cases zero : b μ = 0
  · simp [zero, le_antisymm (y₁.trans zero.le) y₀]
  obtain ⟨h₁, h₂⟩ := orbitBase_mem hp ht (above μ zero)
  have := ht.trans h₁
  have := hb.nonneg μ
  rw [Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div]
  gcongr
  exact x₁.trans (ha.le_sq _)

theorem contactAt_eq : contactAt p t a b = ∫ μ in Set.Ioc t (p * t), a μ * ∑' i : ℕ, b (p ^ i * μ) := by
  have one : (1 : ℝ) < p := mod_cast hp
  have := ha.measurable
  have := hb.measurable
  obtain ⟨w, far⟩ := pow_unbounded_of_one_lt (C / t) one
  rw [div_lt_iff₀ ht] at far
  let g (μ) := b μ * (orbitBase p t μ * a (orbitBase p t μ)) / μ
  have int : IntegrableOn g (Set.Ioi 0) := (hb.tame.integrable_div.mul_const _).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) (ae_restrict_of_forall_mem measurableSet_Ioi fun μ pos =>
      contact_bound hp ht ha hb above pos ⟨ha.nonneg _, le_rfl⟩ ⟨hb.nonneg _, le_rfl⟩)
  calc contactAt p t a b = ∫ μ in p ^ 0 * t..p ^ w * t, g μ := by
        rw [pow_zero, one_mul, intervalIntegral.integral_of_le (le_mul_of_one_le_left ht.le (one_le_pow₀ one.le))]
        refine setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_Ioi (fun μ h => ht.trans h.1)
          fun μ h => ?_
        simp [show b μ = 0 from by_contra fun ne => h.2 ⟨above μ ne, (hb.support μ ne).2.trans far.le⟩]
    _ = ∑ i ∈ range w, ∫ μ in p ^ i * t..p ^ (i + 1) * t, g μ :=
        (intervalIntegral.sum_integral_adjacent_intervals (a := fun i => p ^ i * t) fun i _ =>
          (int.mono_set fun μ h => lt_of_lt_of_le (by positivity : (0 : ℝ) < _ ⊓ _) h.1).intervalIntegrable).symm
    _ = ∑ i ∈ range w, ∫ μ in Set.Ioc t (p * t), a μ * b (p ^ i * μ) := sum_congr rfl fun i _ => by
        rw [pow_succ, mul_assoc, ← intervalIntegral.mul_integral_comp_mul_left,
          intervalIntegral.integral_of_le (le_mul_of_one_le_left ht.le one.le), ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioc fun μ ⟨h₁, h₂⟩ => ?_
        have := ht.trans h₁
        have base : orbitBase p t (p ^ i * μ) = μ := by
          rw [orbitBase_eq hp ht (i := i) ⟨by gcongr, by rw [mul_left_comm]; gcongr⟩]; field_simp
        simp only [g, base]
        field_simp
    _ = _ := by
        rw [← integral_finset_sum]
        · refine setIntegral_congr_fun measurableSet_Ioc fun μ h => ?_
          rw [← mul_sum, tsum_eq_sum fun i out => hb.eq_zero_above _ (far.trans_le ?_)]
          exact mul_le_mul (pow_le_pow_right₀ one.le (by simpa using out)) h.1.le ht.le (by positivity)
        · exact fun i _ => (ha.tame.integrable.mono_set fun μ h => ht.trans h.1).mul_bdd (c := C ^ 2)
            (Measurable.aestronglyMeasurable (by fun_prop))
            (.of_forall fun μ => (Real.norm_of_nonneg (hb.nonneg _)).trans_le (hb.le_sq _))

theorem tendsto_contactAt {L : ℕ} (low : Real.exp (-L) ≤ t) :
    Tendsto (fun N : ℕ => contactAt p t (read L N a ·) (read L N b ·) / N ^ 2) atTop (𝓝 (contactAt p t a b)) := by
  have := ha.measurable
  have := hb.measurable
  have eq (N : ℕ) : contactAt p t (read L N a ·) (read L N b ·) / N ^ 2 =
      contactAt p t (⌊a · * N⌋₊ / N) (⌊b · * N⌋₊ / N) := by
    rw [contactAt, div_eq_inv_mul, ← Tame.deg_mul]
    refine congrArg deg (funext fun μ => ?_)
    by_cases zero : b μ = 0
    · simp [read, zero]
    simp only [read, if_pos (low.trans_lt (above μ zero)),
      if_pos (low.trans_lt (orbitBase_mem hp ht (above μ zero)).1)]
    ring_nf
  have mem (N : ℕ) {x : ℝ} (h : 0 ≤ x) : (⌊x * N⌋₊ / N : ℝ) ∈ Set.Icc 0 x :=
    ⟨by positivity, div_le_of_le_mul₀ N.cast_nonneg h (Nat.floor_le (by positivity))⟩
  have lim {x : ℝ} (h : 0 ≤ x) : Tendsto (fun N : ℕ => (⌊x * N⌋₊ / N : ℝ)) atTop (𝓝 x) :=
    (tendsto_nat_floor_mul_div_atTop h).comp tendsto_natCast_atTop_atTop
  simp only [eq]
  exact tendsto_integral_of_dominated_convergence _ (fun N => Measurable.aestronglyMeasurable (by fun_prop))
    (hb.tame.integrable_div.mul_const _)
    (fun N => ae_restrict_of_forall_mem measurableSet_Ioi fun μ pos =>
      contact_bound hp ht ha hb above pos (mem N (ha.nonneg _)) (mem N (hb.nonneg _)))
    (.of_forall fun μ => ((lim (hb.nonneg _)).mul ((lim (ha.nonneg _)).const_mul _)).div_const _)

end FontaineMazurTheory.Heights
