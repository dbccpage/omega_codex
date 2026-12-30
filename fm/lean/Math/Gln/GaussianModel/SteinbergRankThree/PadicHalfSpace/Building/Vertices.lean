import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Building.Peaks
import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Building.MaximumPrinciple

noncomputable section
namespace SteinbergRankThree.Half
open scoped NNReal MatrixGroups Matrix
open Function Set Filter

variable [Datum] {x y z : Hs} {γ : GL (Fin 3) ℚ_[ℓ]} {δ : SL(3, ℚ_[ℓ])}

open Hs

theorem spread_eq_one_of_mem (h : y ∈ region Hs 0) : spread z y = 1 ↔ z ∈ region Hs 0 := by
  simp only [spread_eq_one, mem_region_zero, mem_region_zero.1 h]

theorem exists_finset_vertices (R) : ∃ s : Finset (GL (Fin 3) ℚ_[ℓ]), ∀ z ∈ region Hs R, z.IsVertex → ∃ γ ∈ s, γ • z ∈ region Hs 0 := by
  refine (finitelyManyUpToPow_slash_bump (b := 1) (c := 1) (by simp) R).exists_le.imp fun s h z r ⟨γ, m⟩ => (h γ z r).imp fun δ => And.imp_right fun l => ?_
  grw [mem_region_iff_height, pow_zero, ← decayingWeightFunction_pow_mul_height (δ • z), ← nnnorm_slash_div, decayingWeightFunction_eq, ← l]
  simp [← decayingWeightFunction_eq, nnnorm_slash_div, nnnorm_spike m, canon_of_mem_region m]

namespace Hs

theorem isVertex_of_mem (h : z ∈ region Hs 0) : z.IsVertex := ⟨1, by simpa⟩
@[simp] theorem isVertex_smul : (γ • z).IsVertex ↔ z.IsVertex := ⟨fun h => by simpa using h.smul γ⁻¹, (·.smul γ)⟩
@[simp] theorem isVertex_sl_smul : (δ • z).IsVertex ↔ z.IsVertex := isVertex_smul

theorem exists_nnnorm_eq (a : Fin 3 → ℚ_[ℓ]) : ∃ i, ‖a‖₊ = ‖a i‖₊ := (Finset.exists_mem_eq_sup _ Finset.univ_nonempty (‖a ·‖₊)).imp fun _ h => h.2

theorem IsVertex.exists_nnnorm (h : z.IsVertex) (a) : ∃ c : ℚ_[ℓ], ‖z.form a‖₊ = ‖c‖₊ := by
  obtain ⟨γ, m⟩ := h
  choose i e using exists_nnnorm_eq
  rw [← inv_smul_smul γ z, nnnorm_form_smul, factor, mem_region_zero.1 m, mem_region_zero.1 m, e, e]
  exact ⟨_, (nnnorm_div ..).symm⟩

theorem IsVertex.mem_region_of_lt (h : z.IsVertex) {R} (l : height z < ℓ ^ (R + 1)) : z ∈ region Hs R := by
  choose c e using h.exists_nnnorm
  have k {a b : ℚ_[ℓ]} (h : ‖a‖₊ ≤ height z * ‖b‖₊) : ‖a‖₊ ≤ ℓ ^ R * ‖b‖₊ := by
    obtain rfl | n := eq_or_ne b 0
    · simpa using h
    have e : ℓ ^ R * ‖b‖₊ = ‖b / ℓ ^ R‖₊ := by simp [nnnorm_ell_padic, mul_comm]
    refine not_lt.1 fun k => l.not_ge (le_of_mul_le_mul_right ?_ (nnnorm_pos.2 n))
    grw [← h, ← mul_ell_le (e ▸ k), ← e, pow_succ, mul_right_comm]
  refine mem_region_iff_height.2 (height_le_iff.2 ⟨fun i => ?_, fun a => ?_⟩)
  · simpa [← e, vec_le_height] using @k (c (Pi.single i 1)) 1
  · obtain ⟨i, f⟩ := exists_nnnorm_eq a
    simpa [← e, ← f, le_height_mul_form] using @k (a i) (c a)

theorem IsVertex.ell_le_height (h : z.IsVertex) (n : z ∉ region Hs 0) : ℓ ≤ height z := not_lt.1 fun l => n (h.mem_region_of_lt (by simpa))

theorem IsVertex.spread_eq_one (p : y.IsVertex) (q : z.IsVertex) (l : spread y z < ℓ) : spread y z = 1 := by
  choose c e using p.exists_nnnorm
  choose d f using q.exists_nnnorm
  refine (spread_le_iff.2 fun a b => not_lt.1 fun k => ?_).antisymm (one_le_spread ..)
  have h := spread_le_iff.1 (le_refl (spread y z)) a b
  simp only [e, f, ← nnnorm_mul, one_mul] at h k
  exact l.not_ge (le_of_mul_le_mul_left (((mul_ell_le k).trans h).trans_eq (mul_comm ..)) (pos_of_mul_pos_right (k.pos.trans_le h) zero_le))

theorem Orth.spread_sl_smul_eq_one (p : z.Orth) : spread (δ • z) z = 1 ↔ ∀ i j, ‖δ i j‖₊ * ‖z.vec j‖₊ ≤ ‖z.vec i‖₊ := by
  rw [sl_smul, p.spread_smul_eq_one]; simp [eq_comm (a := (1 : ℝ≥0)), pow_eq_one_iff_of_nonneg]

end Hs

theorem smul_mem_region_zero (h : z ∈ region Hs 0) : γ • z ∈ region Hs 0 ↔ ∃ c, ‖γ.1.det‖₊ = c ^ 3 ∧ ∀ i j, ‖γ i j‖₊ ≤ c := by
  simp only [← spread_eq_one_of_mem h, (orth_of_mem (region_zero_subset h)).spread_smul_eq_one, nnnorm_vec_eq_one h, mul_one]

theorem sl_smul_mem_region_zero (h : z ∈ region Hs 0) : δ • z ∈ region Hs 0 ↔ ∀ i j, ‖δ i j‖₊ ≤ 1 := by
  simp only [← spread_eq_one_of_mem h, (orth_of_mem (region_zero_subset h)).spread_sl_smul_eq_one, nnnorm_vec_eq_one h, mul_one]

theorem Hs.rot_pow_injective (p : y ∈ region Hs 0) {j k : Fin 3} (h : spread (δ • rot ^ j.1 • y) (rot ^ k.1 • y) = 1) : j = k := by
  rw [← spread_smul (rot ^ k.1)⁻¹, inv_smul_smul, sl_smul, smul_smul, smul_smul] at h
  generalize e : (rot ^ k.1)⁻¹ * δ.toGL * rot ^ j.1 = γ at h
  have d : ‖y.factor γ‖₊ ^ 3 = ‖γ.1.det‖₊ := eq_of_div_eq_one (by simpa [canon_smul] using canon_congr h)
  obtain ⟨c, n⟩ := (isVertex_of_mem p).exists_nnnorm (γ 2)
  rw [mul_assoc, inv_mul_eq_iff_eq_mul] at e
  replace e := congrArg (‖·.1.det‖₊) e
  simp only [Units.val_mul, Matrix.det_mul, nnnorm_mul, ← d, factor, n] at e
  have l : (1 : ℝ) < ℓ := mod_cast one_lt_ell
  have : -(j : ℤ) = -k + -c.valuation * 3 := zpow_right_injective₀ (one_pos.trans l) l.ne' <| by
    simpa [Padic.norm_eq_zpow_neg_valuation (nnnorm_pos.1 (n ▸ row_pos γ y 2)), zpow_add₀ (one_pos.trans l).ne', zpow_mul] using congrArg NNReal.toReal e
  omega

theorem Hs.IsVertex.existsUnique_rot (h : z.IsVertex) : ∃! k : Fin 3, ∃ δ : SL(3, ℚ_[ℓ]), ∃ y ∈ region Hs 0, δ • rot ^ k.1 • y = z := by
  refine existsUnique_of_exists_of_unique ?_ fun j k ⟨δ, x, p, a⟩ ⟨ε, y, q, b⟩ => rot_pow_injective (δ := ε⁻¹ * δ) p ?_
  · obtain ⟨γ, m⟩ := h
    obtain ⟨δ, k, e⟩ := exists_sl_of_mem_chamber (region_zero_subset m)
    rw [← spread_smul (rot ^ k.1)⁻¹, inv_smul_smul, spread_eq_one_of_mem m] at e
    exact ⟨k, δ⁻¹, _, e, by simp⟩
  · rwa [mul_smul, a, ← b, inv_smul_smul, spread_smul, spread_eq_one_of_mem p]

theorem Hs.IsVertex.exists_rot (h : z.IsVertex) (m : z ∈ chamber) (p : y ∈ region Hs 0) : ∃ k : Fin 3, spread z (rot ^ k.1 • y) = 1 := by
  have v (i) : ‖z.vec i‖₊ = 1 ∨ ‖z.vec i‖₊ = (ℓ : ℝ≥0)⁻¹ := by
    obtain ⟨c, e⟩ := h.exists_nnnorm (Pi.single i 1)
    refine (show ‖z.vec i‖₊ ≤ 1 by simpa using vec_mono m i.le_last).eq_or_lt.imp_right fun l => le_antisymm ?_ (m.2.1.trans (vec_mono m i.zero_le))
    rw [NNReal.le_inv_iff_mul_le ell_pos.ne']; simpa [← e, l] using @mul_ell_le _ c 1
  have e (k : Fin 3) (a : ‖(rot ^ k.1 • y).vec 0‖₊ = ‖z.vec 0‖₊ ∧ ‖(rot ^ k.1 • y).vec 1‖₊ = ‖z.vec 1‖₊) : spread z (rot ^ k.1 • y) = 1 :=
    have a (i) : ‖(rot ^ k.1 • y).vec i‖₊ = ‖z.vec i‖₊ := by fin_cases i <;> simp [a]
    ((orth_of_mem m).spread_le (orth_of_mem (rot_pow_smul_mem_chamber.2 (region_zero_subset p))) (by simp [a])).antisymm (one_le_spread ..)
  obtain ⟨a | a, b | b⟩ := And.intro (v 0) (v 1)
  · exact ⟨0, e _ (by simp [a, b, nnnorm_vec_eq_one p])⟩
  · exact ((inv_lt_one_of_one_lt₀ one_lt_ell).not_ge (a ▸ b ▸ m.2.2.1)).elim
  · exact ⟨1, e _ (by simp [a, b, nnnorm_vec_eq_one p])⟩
  · exact ⟨2, e _ (by simp [a, b, sq, mul_smul, nnnorm_vec_eq_one p])⟩

theorem spread_eq_one_of_iwahori (h : ∀ i j, ‖δ i j‖₊ ≤ 1 ∧ (i < j → ‖δ i j‖₊ < 1)) (m : z ∈ chamber) : spread (δ • z) z = 1 := by
  refine (orth_of_mem m).spread_sl_smul_eq_one.2 fun i j => ?_
  obtain l | l := lt_or_ge i j
  · grw [vec_le_ell_mul m j i, ← mul_assoc, mul_ell_le (b := 1) (((h i j).2 l).trans_eq nnnorm_one.symm), nnnorm_one, one_mul]
  · exact mul_le_of_le_one_of_le (h i j).1 (vec_mono m l)

theorem mapsTo_chamber_iff : MapsTo (δ • ·) chamber chamber ↔ ∀ i j, ‖δ i j‖₊ ≤ 1 ∧ (i < j → ‖δ i j‖₊ < 1) := by
  refine ⟨fun h i j => ?_, fun h z m => (mem_chamber_congr (spread_eq_one_of_iwahori h m)).2 m⟩
  obtain ⟨y, p⟩ := exists_vertex
  have e (k : Fin 3) : ‖δ i j‖₊ * ‖(rot ^ k.1 • y).vec j‖₊ ≤ ‖(rot ^ k.1 • y).vec i‖₊ := by
    have m := (rot_pow_smul_mem_chamber (k := k)).2 (region_zero_subset p)
    obtain ⟨n, e⟩ := IsVertex.exists_rot (by simpa using isVertex_of_mem p) (h m) p
    obtain rfl := rot_pow_injective p e
    exact (orth_of_mem m).spread_sl_smul_eq_one.1 e i j
  refine ⟨by simpa [nnnorm_vec_eq_one p] using e 0, fun l => lt_of_le_of_lt ?_ (inv_lt_one_of_one_lt₀ one_lt_ell)⟩
  specialize e j
  obtain ⟨rfl, rfl⟩ | ⟨rfl | rfl, rfl⟩ : i = 0 ∧ j = 1 ∨ (i = 0 ∨ i = 1) ∧ j = 2 := by omega
  all_goals simpa [sq, mul_smul, nnnorm_vec_eq_one p] using e

end SteinbergRankThree.Half
