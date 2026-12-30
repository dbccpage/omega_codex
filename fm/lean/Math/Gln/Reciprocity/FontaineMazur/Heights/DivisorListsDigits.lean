import Gln.Reciprocity.FontaineMazur.Heights.Profiles
import Gln.Reciprocity.FontaineMazur.Heights.TameFunctions
import Gln.Reciprocity.FontaineMazur.Heights.UnequalSteps

open Finset Filter Topology NumberField Discrete CatZeroCone EuclideanCone ModP FiltrationCone
open scoped NNReal RealInnerProductSpace Matrix
noncomputable section
namespace FontaineMazurTheory.Heights

variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F} {ι κ Γ Δ : Type} [Fintype ι]
  [Fintype κ] [Finite Γ] [Nonempty Γ] [Finite Δ] [Nonempty Δ]

abbrev Count (C : ℝ) (L N : ℕ) (a : ℝ → ℕ) : Prop := IsCount (C * N) (Real.exp (-L)) C a

structure IsList (C : ℝ) (L N : ℕ) (a : ι → ℝ → ℕ) : Prop where
  count : ∀ i, Count C L N (a i)
  mean : ∀ μ > 0, ∑ i, (a i μ : ℝ) ≤ Fintype.card ι * (C * N) * μ

def trunc (L : ℕ) (a : ℝ → ℕ) (μ : ℝ) : ℕ := if Real.exp (-L) < μ then a μ else 0

def apart (a b : ℝ → ℕ) : ℝ := deg fun μ => |(a μ : ℝ) - b μ|

variable (X) in
def listExcess (L N : ℕ) (a : ι → ℝ → ℕ) : ℝ := excess X (Real.exp (L / 2) * N) a fun _ => L ^ 2 * N

variable {C C' : ℝ} {L L' N n : ℕ} {a : ℝ → ℕ} {u : ι → ℝ → ℕ} {f : ℝ → ℝ}

theorem apart_nonneg (a b : ℝ → ℕ) : 0 ≤ apart a b := Tame.deg_nonneg fun _ => abs_nonneg _

theorem trunc_le (L : ℕ) (a : ℝ → ℕ) (μ : ℝ) : trunc L a μ ≤ a μ := by unfold trunc; split_ifs <;> simp

theorem exp_neg_le (hC : 1 ≤ C) (L : ℕ) : Real.exp (-L) ≤ C := le_trans (by simp) hC

theorem exp_neg_anti (le : L ≤ L') : Real.exp (-L') ≤ Real.exp (-L) := by gcongr

theorem Count.tame (h : Count C L N a) : Tame (a ·) := IsCount.tame h (Real.exp_pos _)

theorem Count.deeper (h : Count C L N a) (le : L ≤ L') : Count C L' N a :=
  h.weaken le_rfl (exp_neg_anti le) le_rfl

protected theorem Count.trunc (h : Count C L' N a) (L : ℕ) : Count C L N (trunc L a) := by
  have h' := h.below (b := trunc L a) (.ite measurableSet_Ioi h.measurable measurable_const) (trunc_le L a)
  exact ⟨h'.1, h'.2, fun μ ne => ⟨(ite_ne_right_iff.1 ne).1, (h'.3 μ ne).2⟩⟩

protected theorem IsList.trunc (h : IsList C L' N u) (L : ℕ) : IsList C L N fun i => trunc L (u i) :=
  ⟨fun i => (h.count i).trunc L,
    fun μ pos => (sum_le_sum fun _ _ => Nat.cast_le.2 (trunc_le ..)).trans (h.mean μ pos)⟩

theorem IsList.weaken (h : IsList C L N u) (le : C ≤ C') : IsList C' L N u :=
  ⟨fun i => (h.count i).weaken (by gcongr) le_rfl le, fun μ pos => (h.mean μ pos).trans (by gcongr)⟩

theorem IsList.of_le (count : ∀ i, Count C L N (u i)) (le : ∀ i, ∀ μ > 0, (u i μ : ℝ) ≤ C * N * μ) :
    IsList C L N u :=
  ⟨count, fun μ pos => (sum_le_sum fun i _ => le i μ pos).trans (by simp [mul_assoc])⟩

theorem IsList.sum_apart_le (h : IsList C L' N u) (L : ℕ) :
    ∑ i, apart (u i) (trunc L (u i)) ≤ Real.exp (-L) * (Fintype.card ι * (C * N)) := by
  have tame (i) := ((h.count i).tame.sub ((h.count i).trunc L).tame).abs
  unfold apart
  rw [← Tame.deg_sum tame]
  refine (Tame.sum tame).deg_le_mul (Real.exp_pos _)
    (fun μ pos => (sum_le_sum fun i _ => ?_).trans (h.mean μ pos)) fun μ lt => by simp [trunc, lt]
  unfold trunc; split_ifs <;> simp

theorem eventually_trunc (C : ℝ) : ∀ᶠ L : ℕ in atTop, ∀ (L' N : ℕ) (ι : Type) [Fintype ι] (u : ι → ℝ → ℕ),
    IsList C L' N u →
    3 * Real.exp (L / 2) * N * ∑ i, apart (u i) (trunc L (u i)) ≤ Fintype.card ι * N ^ 2 / L / 4 := by
  filter_upwards [eventually_mul_pow_le_exp (12 * C) 1 two_pos, eventually_gt_atTop 0] with L big pos L' N ι _ u h
  have e : Real.exp (L / 2) * Real.exp (-L) = (Real.exp (L / 2))⁻¹ := by
    rw [← Real.exp_add, ← Real.exp_neg]; ring_nf
  have : 12 * C / Real.exp (L / 2) ≤ 1 / L := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; simpa using big
  linear_combination 3 * Real.exp (L / 2) * N * h.sum_apart_le L + 3 * C * Fintype.card ι * N ^ 2 * e +
    (Fintype.card ι * N ^ 2 / 4 : ℝ) * this

theorem log_ratio_le (hC : 1 ≤ C) (big : 22 * C ≤ L) : Real.log (C / Real.exp (-(10 * L : ℕ))) ≤ 11 * L := by
  rw [Real.log_div (by positivity) (by positivity), Real.log_exp]
  push_cast
  linarith [Real.log_le_self (zero_le_one.trans hC)]

theorem fits_of_large (hC : 1 ≤ C) (big : 22 * C ≤ L) (le : L ^ 2 * N ≤ n) (α : DigitProfile)
    (h : α.IsSupportedIn ⌊C * N⌋₊ (Real.exp (-(10 * L : ℕ))) C) : Fits n α := by
  refine fits_of_isSupportedIn (w := 22 * L) (Real.exp_pos _) h ?_ (le_trans ?_ le)
  · rw [← div_le_iff₀ (Real.exp_pos _), ← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow]
    refine (log_ratio_le hC big).trans ?_
    push_cast; nlinarith [Real.log_two_gt_d9]
  · have : (⌊C * N⌋₊ : ℝ) ≤ C * N := Nat.floor_le (by positivity)
    rw [← Nat.cast_le (α := ℝ)]; push_cast
    linear_combination 22 * (L : ℝ) * this + (L * N : ℝ) * big

theorem Count.deg_le (h : Count C (10 * L) N a) (hC : 1 ≤ C) (big : 22 * C ≤ L) :
    deg (a ·) ≤ L ^ 2 * N * Real.log 2 := by
  have two : 1 / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  linear_combination (h.deg_mem (Real.exp_pos _) (exp_neg_le hC _)).2 + C * N * log_ratio_le hC big +
    (L * N / 2 : ℝ) * big + (L ^ 2 * N : ℝ) * two

theorem trunc_read (le : L ≤ L') : trunc L (read L' N f) = read L N f :=
  funext fun _ => ite_congr rfl (fun h => if_pos ((exp_neg_anti le).trans_lt h)) fun _ => rfl

namespace IsDivisor

theorem read_le (h : IsDivisor C f) (L N : ℕ) (μ : ℝ) : (read L N f μ : ℝ) ≤ N * f μ :=
  (Nat.cast_le.2 (trunc_le L (⌊N * f ·⌋₊) μ)).trans (Nat.floor_le (mul_nonneg N.cast_nonneg (h.nonneg μ)))

theorem read_le_mul (h : IsDivisor C f) (L N : ℕ) (μ : ℝ) (pos : 0 < μ) : (read L N f μ : ℝ) ≤ C * N * μ := by
  linear_combination h.read_le L N μ + (N : ℝ) * h.le μ pos

theorem abs_sub_read_le (h : IsDivisor C f) (N : ℕ) {μ : ℝ} (lt : Real.exp (-L) < μ) :
    |read L N f μ - N * f μ| ≤ 1 := by
  rw [read, if_pos lt]; exact Nat.abs_floor_sub_le (mul_nonneg N.cast_nonneg (h.nonneg μ))

theorem count_read (h : IsDivisor C f) (le : ∀ μ, f μ ≤ C) (L N : ℕ) : Count C L N (read L N f) :=
  ⟨.ite measurableSet_Ioi (h.measurable.const_mul _).nat_floor measurable_const,
    fun μ => by linear_combination h.read_le L N μ + (N : ℝ) * le μ,
    fun μ ne => ⟨(ite_ne_right_iff.1 ne).1, (h.support μ fun z => ne (by simp [read, z])).2⟩⟩

theorem isList_read (h : IsDivisor C f) (le : ∀ μ, f μ ≤ C) (L N : ℕ) : IsList C L N fun _ : ι => read L N f :=
  .of_le (fun _ => h.count_read le L N) fun _ => h.read_le_mul L N

theorem tame_read (h : IsDivisor C f) (L N : ℕ) : Tame (read L N f ·) :=
  have ⟨_, h, le⟩ := h.eventually.exists
  (h.count_read le L N).tame

theorem eventually_read (h : IsDivisor C f) {ε : ℝ} (pos : 0 < ε) : ∀ᶠ L : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
    Real.exp (L / 2) * deg (fun μ => |read L N f μ - N * f μ|) ≤ ε * N := by
  obtain ⟨C, ⟨h, -⟩, hC⟩ := (h.eventually.and (eventually_ge_atTop 1)).exists
  filter_upwards [eventually_mul_pow_le_exp (C / (ε / 2)) 0 two_pos] with L big
  filter_upwards [eventually_le_cast (Real.exp (L / 2) * Real.log (C / Real.exp (-L)) / (ε / 2))] with N large
  rw [pow_zero, mul_one, div_le_comm₀ (by positivity) (by positivity)] at big
  rw [div_le_iff₀ (by positivity)] at large
  have e : Real.exp (L / 2) * Real.exp (-L) = (Real.exp (L / 2))⁻¹ := by
    rw [← Real.exp_add, ← Real.exp_neg]; ring_nf
  have := ((h.tame_read L N).sub (h.tame.mul N)).abs.deg_le (A := N * C) (Real.exp_pos _) (exp_neg_le hC L)
    (fun μ pos lt => by
      simpa [read, lt.not_gt, abs_of_nonneg (h.nonneg μ), mul_assoc] using
        mul_le_mul_of_nonneg_left (h.le μ pos) N.cast_nonneg)
    (fun μ => h.abs_sub_read_le N) fun μ lt => by simp [read, h.eq_zero_above μ lt]
  linear_combination Real.exp (L / 2) * this + N * C * e + (N : ℝ) * big + large

theorem eventually_read' (h : IsDivisor C f) {ε : ℝ} (pos : 0 < ε) : ∀ᶠ L : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
    deg (fun μ => |read L N f μ - N * f μ|) ≤ ε * N :=
  (h.eventually_read pos).mono fun _ h => h.mono fun _ =>
    (le_mul_of_one_le_left (Tame.deg_nonneg fun _ => abs_nonneg _) (Real.one_le_exp (by positivity))).trans

end IsDivisor

end FontaineMazurTheory.Heights
