import Gln.GaussianModel.SteinbergRankThree.Line.Addresses

noncomputable section
namespace SteinbergRankThree.Line
open GaussianFoundations.Ideles Filter Topology WithZero
variable {K : Type} [Field K] [NumberField K] {v : Place K} {r R j : ℤ} {a b c : K}

theorem disc_mono : Monotone (disc v) := fun _ _ l _ h => le_trans h (exp_le_exp.2 l)

theorem mem_disc_iff_norm : a ∈ disc v r ↔ ‖algebraMap K (v.adicCompletion K) a‖ ≤ (pnorm v : ℝ) ^ r := by
  rw [norm_le_zpow_iff, valued_algebraMap]; rfl

variable (v) in
theorem exists_valuation (h : a ≠ 0) : ∃ j, v.valuation K a = exp j := ⟨_, (exp_log (by simpa)).symm⟩

theorem mem_disc_of_valuation (h : v.valuation K a = exp j) : a ∈ disc v r ↔ j ≤ r := by rw [mem_disc, h, exp_le_exp]

theorem eventually_mem_disc (a) : ∀ᶠ r in atTop, a ∈ disc v r :=
  (eventually_ge_atTop (log (v.valuation K a))).mono fun _ l => disc_mono l le_exp_log

theorem mul_mem_disc (h : v.valuation K b = exp j) : b * a ∈ disc v (r + j) ↔ a ∈ disc v r := by
  rw [mem_disc, map_mul, h, add_comm, exp_add]; exact mul_le_mul_iff_right₀ exp_pos

theorem disc_mul (h : a ∈ disc v r) (k : b ∈ disc v R) : a * b ∈ disc v (r + R) := by
  rw [mem_disc, map_mul, exp_add]; exact mul_le_mul' h k

variable (v) in
@[simp] theorem valuation_uniformiser : v.valuation K (uniformiser v : K) = exp (-1) :=
  (v.valuation_of_algebraMap _).trans (intValuation_uniformiser v)

theorem zpow_smul_mem_disc (j : ℤ) : (uniformiser v : K) ^ j * a ∈ disc v r ↔ a ∈ disc v (r + j) := by
  rw [← mul_mem_disc (b := (uniformiser v : K) ^ j) (j := -j) (r := r + j) (by rw [map_zpow₀, valuation_uniformiser, ← exp_zsmul]; simp), add_neg_cancel_right]

theorem intCast_mem_disc (n : NumberField.RingOfIntegers K) : (n : K) ∈ disc v 0 := v.valuation_le_one n
theorem addr_injective : Function.Injective (addr v) := RingHom.injective _

variable (v) in
def principal : Kˣ →* (Away v)ˣ := Units.map (addr v).toMonoidHom

@[simp] theorem coe_principal (γ : Kˣ) : (principal v γ).1 = addr v γ := rfl
theorem addr_mulVec (γ : Kˣ) (a) : addr v (γ * a) = principal v γ • addr v a := map_mul ..

namespace Embedding
variable {E : Type} [NormedField E] (F : Embedding v E)

theorem base_pos : 0 < F.base := one_pos.trans F.one_lt
theorem norm_prime : ‖F.pos (uniformiser v)‖ = F.base⁻¹ := (F.norm_eq (valuation_uniformiser v)).trans (zpow_neg_one _)
theorem pos_eq_zero : F.pos a = 0 ↔ a = 0 := map_eq_zero _
theorem pos_injective : Function.Injective F.pos := RingHom.injective _

theorem norm_pos_le : ‖F.pos a‖ ≤ F.base ^ r ↔ a ∈ disc v r := by
  obtain rfl | z := eq_or_ne a 0; · simpa using (zpow_pos F.base_pos r).le
  obtain ⟨j, e⟩ := exists_valuation v z
  rw [F.norm_eq e, mem_disc_of_valuation e, zpow_le_zpow_iff_right₀ F.one_lt]

theorem norm_pos_sub_le : ‖F.pos a - F.pos b‖ ≤ F.base ^ r ↔ a - b ∈ disc v r := by rw [← map_sub, norm_pos_le]
theorem exists_norm_pos (h : a ≠ 0) : ∃ r : ℤ, ‖F.pos a‖ = F.base ^ r := (exists_valuation v h).imp fun _ => F.norm_eq

theorem le_norm_pos : F.base ^ (r + 1) ≤ ‖F.pos a‖ ↔ a ∉ disc v r := by
  obtain rfl | z := eq_or_ne a 0; · simpa using zpow_pos F.base_pos _
  obtain ⟨j, e⟩ := exists_valuation v z
  rw [F.norm_eq e, mem_disc_of_valuation e, zpow_le_zpow_iff_right₀ F.one_lt]; omega

end Embedding
end SteinbergRankThree.Line
