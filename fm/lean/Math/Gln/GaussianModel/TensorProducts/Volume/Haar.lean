import Mathlib

noncomputable section
namespace GaussianTensorProducts.Volume
open Set Filter Topology MeasureTheory

def shorts (ρ : ℝ) : Submodule ℝ (ℝ → ℝ) where
  carrier := {a | (∀ σ, ρ < |σ| → a σ = 0) ∧ ∃ K, LipschitzWith K a}
  zero_mem' := ⟨fun _ _ => rfl, _, .const 0⟩
  add_mem' := fun ⟨a, _, b⟩ ⟨c, _, d⟩ => ⟨fun σ h => by simp [a σ h, c σ h], _, b.add d⟩
  smul_mem' c _ := fun ⟨a, _, b⟩ => ⟨fun σ h => by simp [a σ h], _, (lipschitzWith_smul c).comp b⟩

variable {ρ ρ' h t σ : ℝ} {a : ℝ → ℝ}

theorem shorts_mono (l : ρ ≤ ρ') : shorts ρ ≤ shorts ρ' := fun _ m => ⟨fun σ h => m.1 σ (l.trans_lt h), m.2⟩

theorem integrable_of_short (m : a ∈ shorts ρ) : Integrable a :=
  m.2.choose_spec.continuous.integrable_of_hasCompactSupport (.intro (isCompact_closedBall 0 ρ) fun σ h => m.1 σ (by simpa using h))

def profileTentFunction (h σ : ℝ) : ℝ := max (h - |σ|) 0

theorem profileTentFunction_nonneg : 0 ≤ profileTentFunction h := fun _ => le_max_right ..

theorem profileTentFunction_eq_zero (l : h ≤ |σ|) : profileTentFunction h σ = 0 := max_eq_right (sub_nonpos.2 l)

theorem profileTentFunction_sub_mem_shorts (l : |t| + h ≤ ρ) : (fun σ => profileTentFunction h (σ - t)) ∈ shorts ρ :=
  ⟨fun σ k => profileTentFunction_eq_zero (by linarith [abs_sub_abs_le_abs_sub σ t]), _, ((LipschitzWith.const h).sub (LipschitzWith.dist_left t)).max_const 0⟩

theorem integral_profileTentFunction_pos (z : 0 < h) : 0 < ∫ σ, profileTentFunction h σ :=
  Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 0) (by unfold profileTentFunction; fun_prop)
    (.intro (isCompact_closedBall 0 h) fun σ k => profileTentFunction_eq_zero (le_of_lt (by simpa using k))) profileTentFunction_nonneg (by simpa [profileTentFunction])

theorem hasSum_profileTentFunction (z : 0 < h) (σ) : HasSum (fun k : ℤ => profileTentFunction h (σ - k * h)) h := by
  obtain ⟨j, ⟨a, b⟩, -⟩ := existsUnique_zsmul_near_of_pos z σ
  simp only [zsmul_eq_mul, Int.cast_add, Int.cast_one] at a b
  convert hasSum_sum_of_ne_finset_zero (L := .unconditional ℤ) (s := {j, j + 1}) (f := fun k : ℤ => profileTentFunction h (σ - k * h)) fun k m => profileTentFunction_eq_zero ?_
  · rw [Finset.sum_pair (by simp)]; unfold profileTentFunction; push_cast; grind
  obtain l | l : k + 1 ≤ j ∨ j + 2 ≤ k := by simp at m; omega
  all_goals rify at l
  exacts [le_abs.2 (.inl (by nlinarith)), le_abs.2 (.inr (by nlinarith))]

theorem exists_tents {K} (short : ∀ σ, ρ < |σ| → a σ = 0) (lip : LipschitzWith K a) (r : 0 ≤ ρ) (z : 0 < h) : ∃ s : Finset ℤ, (∀ k ∈ s, |k * h| ≤ ρ + h) ∧
    ∀ σ, |h * a σ - ∑ k ∈ s, a (k * h) * profileTentFunction h (σ - k * h)| ≤ K * h * h := by
  have mem (k : ℤ) : k ∈ Finset.Icc (-⌊(ρ + h) / h⌋) ⌊(ρ + h) / h⌋ ↔ |k * h| ≤ ρ + h := by
    rw [Finset.mem_Icc, ← abs_le, Int.le_floor, le_div_iff₀ z, abs_mul, abs_of_pos z, Int.cast_abs]
  refine ⟨_, fun k => (mem k).1, fun σ => ?_⟩
  refine (((hasSum_profileTentFunction z σ).mul_right (a σ)).sub (hasSum_sum_of_ne_finset_zero fun k m => ?_)).norm_le_of_bounded ((hasSum_profileTentFunction z σ).mul_left (K * h)) fun k => ?_
  · rw [short _ (by linarith [not_le.1 (mt (mem k).2 m)]), zero_mul]
  obtain l | l := le_total h |σ - k * h|; · simp [profileTentFunction_eq_zero l]
  rw [mul_comm, ← sub_mul, norm_mul, Real.norm_of_nonneg (profileTentFunction_nonneg _)]
  exact mul_le_mul_of_nonneg_right (lip.dist_le_mul_of_le l) (profileTentFunction_nonneg _)

structure IsHaar (ρ : ℝ) (L : (ℝ → ℝ) → ℝ) : Prop where
  add {a b : ℝ → ℝ} : a ∈ shorts ρ → b ∈ shorts ρ → L (a + b) = L a + L b
  smul {a : ℝ → ℝ} (c : ℝ) : a ∈ shorts ρ → L (c • a) = c * L a
  nonneg {a : ℝ → ℝ} : a ∈ shorts ρ → 0 ≤ a → 0 ≤ L a
  move {a : ℝ → ℝ} (t : ℝ) : a ∈ shorts ρ → (fun σ => a (σ - t)) ∈ shorts ρ → L (fun σ => a (σ - t)) = L a

theorem isHaar_integral : IsHaar ρ fun a => ∫ σ, a σ :=
  ⟨fun a b => integral_add (integrable_of_short a) (integrable_of_short b), fun c _ => integral_const_mul c _, fun _ => integral_nonneg,
    fun t _ _ => integral_sub_right_eq_self _ t⟩

namespace IsHaar
variable {L : (ℝ → ℝ) → ℝ} (l : IsHaar ρ L) {b : ℝ → ℝ}
include l

theorem abs_le (m : a ∈ shorts ρ) (k : b ∈ shorts ρ) (le : ∀ σ, |a σ| ≤ b σ) : |L a| ≤ L b := by
  have key (c : ℝ) (h : |c| = 1) : 0 ≤ L b + c * L a := by
    rw [← l.smul c m, ← l.add k (Submodule.smul_mem _ c m)]
    exact l.nonneg (add_mem k (Submodule.smul_mem _ c m)) fun σ => neg_le_iff_add_nonneg.1 ((neg_le_abs _).trans (by simpa [h] using le σ))
  exact _root_.abs_le.2 ⟨by linarith [key 1 abs_one], by linarith [key (-1) (by simp)]⟩

theorem tents {s : Finset ℤ} {c : ℤ → ℝ} (m : a ∈ shorts ρ) (k : b ∈ shorts ρ) (near : ∀ j ∈ s, |j * h| + h ≤ ρ)
    (le : ∀ σ, |a σ - ∑ j ∈ s, c j * profileTentFunction h (σ - j * h)| ≤ b σ) : |L a - (∑ j ∈ s, c j) * L (profileTentFunction h)| ≤ L b := by
  induction s using Finset.cons_induction generalizing a with
  | empty => simpa using l.abs_le m k (by simpa using le)
  | cons j s _ ih =>
    rw [Finset.forall_mem_cons] at near
    have t := profileTentFunction_sub_mem_shorts near.1
    have := ih (add_mem m (Submodule.smul_mem _ (-c j) t)) near.2 fun σ => by simpa [← sub_eq_add_neg, sub_sub, -Finset.cons_eq_insert] using le σ
    rw [l.add m (Submodule.smul_mem _ _ t), l.smul _ t, l.move _ (by simpa using profileTentFunction_sub_mem_shorts (t := 0) (h := h) (ρ := ρ) (by simp; linarith [abs_nonneg (j * h), near.1])) t] at this
    rw [Finset.sum_cons]; convert this using 2; ring

theorem exists_eq (r : 0 < ρ') (lt : ρ' < ρ) : ∃ v, ∀ a ∈ shorts ρ', L a = v * ∫ σ, a σ := by
  have big : profileTentFunction ρ ∈ shorts ρ := by simpa using profileTentFunction_sub_mem_shorts (t := 0) (h := ρ) (ρ := ρ) (by simp)
  have key {a} (m : a ∈ shorts ρ') : ∃ S : ℝ → ℝ, ∀ {L}, IsHaar ρ L → Tendsto (fun h => S h * L (profileTentFunction h)) (𝓝[>] 0) (𝓝 (L a)) := by
    have ⟨short, K, lip⟩ := m
    choose! s near le using fun h => exists_tents (h := h) short lip r.le
    obtain ⟨d, z, rfl⟩ : ∃ d > 0, ρ' + 3 * d = ρ := ⟨(ρ - ρ') / 3, by linarith, by ring⟩
    refine ⟨fun h => (∑ k ∈ s h, a (k * h)) / h, fun {L} l => tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero' (g := fun h => K * h / d * L (profileTentFunction (ρ' + 3 * d)))
      (.of_forall fun _ => dist_nonneg) ?_ (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp)))⟩
    filter_upwards [Ioo_mem_nhdsGT z] with h ⟨pos, small⟩
    have := l.tents (s := s h) (c := fun k => a (k * h)) (h := h) (Submodule.smul_mem _ h (shorts_mono lt.le m)) (Submodule.smul_mem _ (K * h * h / d) big)
      (fun k m => by linarith [near h pos k m]) fun σ => by
        obtain far | far := le_or_gt |σ| (ρ' + 2 * d)
        · refine (le h pos σ).trans (((div_mul_cancel₀ _ z.ne').ge).trans (mul_le_mul_of_nonneg_left (le_max_of_le_left (by linarith)) (by positivity)))
        rw [Finset.sum_eq_zero fun k m => mul_eq_zero_of_right _ (profileTentFunction_eq_zero (by linarith [near h pos k m, abs_sub_abs_le_abs_sub σ (k * h)]))]
        simpa [short σ (by linarith)] using mul_nonneg (by positivity : 0 ≤ K * h * h / d) (profileTentFunction_nonneg σ)
    rw [l.smul _ (shorts_mono lt.le m), l.smul _ big] at this
    refine le_of_mul_le_mul_left ?_ pos
    convert this using 1
    · rw [dist_comm, Real.dist_eq, ← abs_of_pos pos, ← abs_mul, abs_of_pos pos]; congr 1; field_simp
    · ring
  have one : profileTentFunction ρ' ∈ shorts ρ' := by simpa using profileTentFunction_sub_mem_shorts (t := 0) (h := ρ') (ρ := ρ') (by simp)
  refine ⟨L (profileTentFunction ρ') / ∫ σ, profileTentFunction ρ' σ, fun a m => ?_⟩
  obtain ⟨S, s⟩ := key m
  obtain ⟨T, t⟩ := key one
  rw [div_mul_eq_mul_div, eq_div_iff (integral_profileTentFunction_pos r).ne']
  exact tendsto_nhds_unique ((s l).mul (t isHaar_integral)) (((t l).mul (s isHaar_integral)).congr fun _ => by ring)

end IsHaar
end GaussianTensorProducts.Volume
