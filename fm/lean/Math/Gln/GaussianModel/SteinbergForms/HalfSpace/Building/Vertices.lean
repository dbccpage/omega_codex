import Gln.GaussianModel.SteinbergForms.HalfSpace.Building.Peaks
import Gln.GaussianModel.SteinbergForms.HalfSpace.Building.MaximumPrinciple

noncomputable section
namespace SteinbergForms.Lam
open SteinbergRankThree.Half SteinbergForms.Hs
open scoped NNReal MatrixGroups Matrix
open Function Set Filter

variable [SteinbergRankThree.Datum] {m : ℕ} {x y z : Hs m} {γ : GL (Fin (m + 1)) ℚ_[ℓ]} {δ : SL(m + 1, ℚ_[ℓ])}


theorem spread_eq_one_of_mem (h : y ∈ region (Hs m) 0) : spread z y = 1 ↔ z ∈ region (Hs m) 0 := by
  simp only [spread_eq_one, mem_region_zero, mem_region_zero.1 h]

theorem exists_finset_vertices (R) : ∃ s : Finset (GL (Fin (m + 1)) ℚ_[ℓ]), ∀ z ∈ region (Hs m) R, IsVertex z → ∃ γ ∈ s, γ • z ∈ region (Hs m) 0 := by
  refine (finiteUpToPowers_slash_bump (m := m) 1 R).exists_le.imp fun s h z r ⟨γ, M⟩ => (h γ z r).imp fun δ => And.imp_right fun l => ?_
  rw [← standardVertexPeak] at l
  grw [mem_region_iff_height, pow_zero, ← spike_mul_height (δ • z), ← nnnorm_slash_div, ← l]
  simp [nnnorm_slash_div, nnnorm_spike M, canon_of_mem_region M]

theorem _root_.SteinbergForms.Hs.isVertex_of_mem (h : z ∈ region (Hs m) 0) : IsVertex z := ⟨1, by simpa⟩
@[simp] theorem _root_.SteinbergForms.Hs.isVertex_smul : IsVertex (γ • z) ↔ IsVertex z := ⟨fun h => by simpa using h.smul γ⁻¹, (·.smul γ)⟩
@[simp] theorem _root_.SteinbergForms.Hs.isVertex_sl_smul : IsVertex (δ • z) ↔ IsVertex z := isVertex_smul

theorem _root_.SteinbergForms.Hs.exists_nnnorm_eq (a : Fin (m + 1) → ℚ_[ℓ]) : ∃ i, ‖a‖₊ = ‖a i‖₊ := (Finset.exists_mem_eq_sup _ Finset.univ_nonempty (‖a ·‖₊)).imp fun _ h => h.2

theorem IsVertex.exists_nnnorm (h : IsVertex z) (a) : ∃ c : ℚ_[ℓ], ‖z.form a‖₊ = ‖c‖₊ := by
  obtain ⟨γ, M⟩ := h
  choose i e using exists_nnnorm_eq
  rw [← inv_smul_smul γ z, nnnorm_form_smul, factor, mem_region_zero.1 M, mem_region_zero.1 M, e, e]
  exact ⟨_, (nnnorm_div ..).symm⟩

theorem IsVertex.mem_region_of_lt (h : IsVertex z) {R} (l : height z < ℓ ^ (R + 1)) : z ∈ region (Hs m) R := by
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

theorem IsVertex.ell_le_height (h : IsVertex z) (n : z ∉ region (Hs m) 0) : ℓ ≤ height z := not_lt.1 fun l => n (h.mem_region_of_lt (by simpa))

theorem IsVertex.spread_eq_one (p : IsVertex y) (q : IsVertex z) (l : spread y z < ℓ) : spread y z = 1 := by
  choose c e using p.exists_nnnorm
  choose d f using q.exists_nnnorm
  refine (spread_le_iff.2 fun a b => not_lt.1 fun k => ?_).antisymm (one_le_spread ..)
  have h := spread_le_iff.1 (le_refl (spread y z)) a b
  simp only [e, f, ← nnnorm_mul, one_mul] at h k
  exact l.not_ge (le_of_mul_le_mul_left (((mul_ell_le k).trans h).trans_eq (mul_comm ..)) (pos_of_mul_pos_right (k.pos.trans_le h) zero_le))

theorem _root_.SteinbergForms.Hs.Orth.spread_sl_smul_eq_one (p : z.Orth) : spread (δ • z) z = 1 ↔ ∀ i j, ‖δ i j‖₊ * ‖z.vec j‖₊ ≤ ‖z.vec i‖₊ := by
  rw [sl_smul, p.spread_smul_eq_one]; simp [eq_comm (a := (1 : ℝ≥0)), pow_eq_one_iff_of_nonneg]


theorem smul_mem_region_zero (h : z ∈ region (Hs m) 0) : γ • z ∈ region (Hs m) 0 ↔ ∃ c, ‖γ.1.det‖₊ = c ^ (m + 1) ∧ ∀ i j, ‖γ i j‖₊ ≤ c := by
  simp only [← spread_eq_one_of_mem h, (orth_of_mem (region_zero_subset h)).spread_smul_eq_one, nnnorm_vec_eq_one h, mul_one]

theorem sl_smul_mem_region_zero (h : z ∈ region (Hs m) 0) : δ • z ∈ region (Hs m) 0 ↔ ∀ i j, ‖δ i j‖₊ ≤ 1 := by
  simp only [← spread_eq_one_of_mem h, (orth_of_mem (region_zero_subset h)).spread_sl_smul_eq_one, nnnorm_vec_eq_one h, mul_one]

theorem spread_eq_one_of_iwahori (h : ∀ i j, ‖δ i j‖₊ ≤ 1 ∧ (i < j → ‖δ i j‖₊ < 1)) (M : z ∈ chamber) : spread (δ • z) z = 1 := by
  refine (orth_of_mem M).spread_sl_smul_eq_one.2 fun i j => ?_
  obtain l | l := lt_or_ge i j
  · grw [vec_le_ell_mul M j i, ← mul_assoc, mul_ell_le (b := 1) (((h i j).2 l).trans_eq nnnorm_one.symm), nnnorm_one, one_mul]
  · exact mul_le_of_le_one_of_le (h i j).1 (vec_mono M l)

end SteinbergForms.Lam
