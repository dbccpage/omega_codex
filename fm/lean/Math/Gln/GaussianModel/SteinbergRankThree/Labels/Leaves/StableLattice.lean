import Gln.GaussianModel.SteinbergRankThree.Adic.Lattice.SmithNormalForm
import Gln.GaussianModel.SteinbergRankThree.Adic.Ordinary

namespace SteinbergRankThree
open Maass Half Half.Coef Filter Matrix

variable [Datum] {𝕜 : Coef} {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]

theorem exists_stable_basis (O : Submonoid (Matrix n n Cl)) {s : Matrix n m Cl} {q : Matrix m n Cl} (k : ℕ)
    (hO : ∀ x ∈ O, ∀ u v, x u v ∈ 𝕜 ∧ ‖x u v‖ ≤ ℓ ^ k) (hs : ∀ u v, s u v ∈ 𝕜 ∧ ‖s u v‖ ≤ ℓ ^ k) (hq : ∀ u v, q u v ∈ 𝕜 ∧ ‖q u v‖ ≤ ℓ ^ k)
    (h : ∀ x ∈ O, ∀ u v, ‖(q * x * s) u v‖ ≤ 1) : ∃ g g' : Matrix n n Cl, Entries 𝕜 g ∧ Entries 𝕜 g' ∧ g * g' = 1 ∧
      (∀ u v, ‖g u v‖ ≤ ℓ ^ (2 * k) ∧ ‖g' u v‖ ≤ ℓ ^ (2 * k)) ∧ (∀ x ∈ O, ∀ u v, ‖(g' * x * g) u v‖ ≤ 1) ∧ (∀ u v, ‖(g' * s) u v‖ ≤ 1) ∧
      ∀ u v, ‖(q * g) u v‖ ≤ 1 := by
  have p : (1 : ℝ) < ℓ := one_lt_ell
  obtain ⟨δ, d, z, e⟩ : ∃ δ ∈ 𝕜, δ ≠ 0 ∧ ‖δ⁻¹‖ = ℓ ^ (2 * k) := ⟨ℓ ^ (2 * k), pow_mem (natCast_mem ..) _, by simp [(Fact.out : ℓ.Prime).ne_zero], by simp⟩
  have mul {α β : Type} {a : Matrix α n Cl} {b : Matrix n β Cl} (x : ∀ u v, a u v ∈ 𝕜 ∧ ‖a u v‖ ≤ ℓ ^ k) (y : ∀ u v, b u v ∈ 𝕜 ∧ ‖b u v‖ ≤ ℓ ^ k) :
      𝕜.columns (a * b) ≤ 𝕜.cube α δ⁻¹ := columns_le_cube.2 fun u v => ⟨sum_mem fun _ _ => mul_mem (x ..).1 (y ..).1, by
    rw [e, two_mul, pow_add]; exact Adic.norm_dotProduct_le (by positivity) (by positivity) (fun _ => (x ..).2) fun _ => (y ..).2⟩
  let Y := ⨆ x ∈ O, 𝕜.columns (x * s) ⊔ 𝕜.columns (δ • x)
  have le {x} (o : x ∈ O) : 𝕜.columns (x * s) ⊔ 𝕜.columns (δ • x) ≤ Y := le_iSup₂_of_le x o le_rfl
  have b : Y ≤ 𝕜.cube n δ⁻¹ := iSup₂_le fun x o => sup_le (mul (hO x o) hs) <| columns_le_cube.2 fun u v => ⟨mul_mem d (hO x o u v).1, by
    grw [Matrix.smul_apply, smul_eq_mul, norm_mul, (hO x o u v).2, ← inv_inv ‖δ‖, ← norm_inv, e, inv_le_one_of_one_le₀ (one_le_pow₀ p.le), one_mul]
    exact pow_le_pow_right₀ p.le (by omega)⟩
  obtain ⟨g, c⟩ := exists_columns b (inv_mem d)
  obtain ⟨g', b', i⟩ := exists_inverse (a := g) (by rw [c, ← columns_smul_one d]; exact le_sup_right.trans (le O.one_mem)) d z
  rw [← c] at b; rw [columns_le_cube] at b b'
  have map {α : Type} (a : Matrix α n Cl) : 𝕜.columns (a * g) = ⨆ x ∈ O, 𝕜.columns (a * x * s) ⊔ 𝕜.columns (δ • (a * x)) := by
    rw [← map_columns, c]; simp only [Y, Submodule.map_iSup, Submodule.map_sup, map_columns, Matrix.mul_assoc, Matrix.mul_smul]
  refine ⟨g, g', fun u v => (b u v).1, fun u v => (b' u v).1, i, fun u v => e ▸ ⟨(b u v).2, (b' u v).2⟩, fun x o => ?_, ?_, fun u v => ?_⟩
  · rw [mul_assoc]; exact (entries_inverse_mul i (by rw [map, c]; exact iSup₂_le fun y k => le (O.mul_mem o k))).norm_le
  · exact (entries_inverse_mul (𝕜 := 𝕜) i (by simpa [c] using le_sup_left.trans (le O.one_mem))).norm_le
  · refine ((columns_le_cube (𝕜 := 𝕜)).1 ?_ u v).2.trans norm_one.le
    refine (map q).trans_le (iSup₂_le fun x o => ?_)
    have y := columns_le_cube.1 (mul hq (hO x o))
    refine sup_le (columns_le_cube.2 fun u v => ⟨sum_mem fun _ _ => mul_mem (y ..).1 (hs ..).1, by simpa using h x o u v⟩)
      (columns_le_cube.2 fun u v => ⟨mul_mem d (y u v).1, ?_⟩)
    grw [Matrix.smul_apply, smul_eq_mul, norm_mul, (y u v).2, ← norm_mul, mul_inv_cancel₀ z]

end SteinbergRankThree
