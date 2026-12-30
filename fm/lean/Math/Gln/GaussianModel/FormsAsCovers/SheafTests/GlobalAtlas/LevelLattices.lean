import Gln.GaussianModel.FormsAsCovers.SheafTests.GlobalAtlas.MatrixNet
import Mathlib.GroupTheory.Coset.Basic

noncomputable section
namespace FormsAsCovers.Tests.Global
open scoped Matrix.Norms.Operator
variable {n N : ℕ}

abbrev Marked (n N : ℕ) := GL (Fin n) ℝ × GL (Fin n) (ZMod N)

abbrev Lattices (n N : ℕ) := Marked n N ⧸ ((intCastGL (n := n) ℝ).prod (intCastGL (ZMod N))).range

variable {h x y : Marked n N} {z : Lattices n N} {δ : ℝ}

theorem lattice_eq : (x : Lattices n N) = y ↔ ∃ γ, y.1 = x.1 * intCastGL ℝ γ ∧ y.2 = x.2 * intCastGL _ γ := by
  simp [QuotientGroup.eq, Prod.ext_iff, eq_inv_mul_iff_mul_eq, eq_comm (a := y.1), eq_comm (a := y.2)]

def bump (δ : ℝ) (h : Marked n N) (z : Lattices n N) : ℝ :=
  ⨆ g : {g // (((h.1 * g, h.2) : Marked n N) : Lattices n N) = z}, max 0 (min 1 (2 - ‖g.1.1 - 1‖ / δ))

theorem bump_mem : bump δ h z ∈ Set.Icc 0 1 := ⟨Real.iSup_nonneg (by simp), Real.iSup_le (by simp) zero_le_one⟩

theorem le_bump {g} (e : (((h.1 * g, h.2) : Marked n N) : Lattices n N) = z) : min 1 (2 - ‖g.1 - 1‖ / δ) ≤ bump δ h z :=
  le_ciSup_of_le ⟨1, Set.forall_mem_range.2 (by simp)⟩ ⟨g, e⟩ (le_max_right ..)

theorem bump_eq (p : 0 < δ) (e : h.2 = x.2) (l : ‖(h.1⁻¹ * x.1).1 - 1‖ ≤ δ) : bump δ h x = 1 :=
  bump_mem.2.antisymm (le_trans (le_min le_rfl (by linarith [(div_le_one p).2 l])) (le_bump (g := h.1⁻¹ * x.1) (by simp [e])))

theorem bump_ne (p : 0 < δ) (ne : bump δ h z ≠ 0) : ∃ g, (((h.1 * g, h.2) : Marked n N) : Lattices n N) = z ∧ ‖g.1 - 1‖ ≤ 2 * δ := by
  contrapose! ne
  exact bump_mem.1.antisymm' (Real.iSup_le (fun g => by simp [le_div_iff₀ p, (ne g g.2).le]) le_rfl)

theorem bump_lipschitz [NeZero n] (p : 0 < δ) (h x : Marked n N) : ∃ C, ∀ g g' : GL (Fin n) ℝ, ‖g.1 - 1‖ ≤ 2⁻¹ →
    bump δ h ((x.1 * g, x.2) : Marked n N) ≤ bump δ h ((x.1 * g', x.2) : Marked n N) + C * ‖g.1 - g'.1‖ := by
  set k := h.1⁻¹ * x.1 with hk
  refine ⟨‖k.1‖ * (2 * ‖k⁻¹.1‖ * (2 * δ + 1)) / δ, fun g g' l => ?_⟩
  have z : 0 ≤ bump δ h ((x.1 * g', x.2) : Marked n N) + ‖k.1‖ * (2 * ‖k⁻¹.1‖ * (2 * δ + 1)) / δ * ‖g.1 - g'.1‖ := add_nonneg bump_mem.1 (by positivity)
  refine Real.iSup_le (fun ⟨a, e⟩ => max_le z ?_) z
  obtain c | c := le_total (2 * δ) ‖a.1 - 1‖
  · exact le_trans (by simp [le_div_iff₀ p, c]) z
  obtain ⟨γ, e₁, e₂⟩ := lattice_eq.1 e.symm
  replace e₁ : a = k * g * intCastGL ℝ γ := by simpa [hk, mul_assoc, eq_inv_mul_iff_mul_eq] using e₁
  have b : ‖(intCastGL ℝ γ).1‖ ≤ 2 * ‖k⁻¹.1‖ * (2 * δ + 1) := by
    rw [show intCastGL ℝ γ = g⁻¹ * k⁻¹ * a by simp [e₁, mul_assoc]]
    exact norm_mul_le_of_le (norm_mul_le_of_le ((le_max_right ..).trans (size_le l)) le_rfl) (by simpa using norm_add_le_of_le c norm_one.le)
  have d : ‖(k * g' * intCastGL ℝ γ).1 - 1‖ ≤ ‖a.1 - 1‖ + ‖k.1‖ * ‖g.1 - g'.1‖ * (2 * ‖k⁻¹.1‖ * (2 * δ + 1)) := by
    rw [show (k * g' * intCastGL ℝ γ).1 - 1 = a.1 - 1 - k.1 * (g.1 - g'.1) * intCastGL ℝ γ by simp [e₁, mul_sub, sub_mul]]
    exact norm_sub_le_of_le le_rfl (norm_mul_le_of_le (norm_mul_le ..) b)
  have le := le_bump (δ := δ) (h := h) (z := ((x.1 * g', x.2) : Marked n N)) (g := k * g' * intCastGL ℝ γ) (Eq.symm (lattice_eq.2 ⟨γ, by simp [hk, mul_assoc], e₂⟩))
  dsimp only
  grw [← le, ← min_add_add_right, d]
  exact min_le_min (le_add_of_nonneg_right (by positivity)) (le_of_eq (by ring))

end FormsAsCovers.Tests.Global
