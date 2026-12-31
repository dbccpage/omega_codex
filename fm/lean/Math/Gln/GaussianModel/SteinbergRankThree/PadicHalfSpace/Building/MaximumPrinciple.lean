import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Building.Chamber

noncomputable section
namespace SteinbergRankThree.Half
open scoped NNReal MatrixGroups Matrix
open Function Set Filter

variable [Datum] {𝕜 : Coef} {z : Hs} {f : Hs → Cl} {ρ σ : Hs → ℝ≥0}

open Hs Polynomial

theorem Hs.IsVertex.smul (h : z.IsVertex) (γ : GL (Fin 3) ℚ_[ℓ]) : (γ • z).IsVertex := let ⟨δ, m⟩ := h; ⟨δ * γ⁻¹, by simpa [mul_smul]⟩

theorem Hs.Orth.isVertex (h : z.Orth) {r s : ℚ_[ℓ]} (a : ‖z.vec 0‖₊ = ‖r‖₊) (b : ‖z.vec 1‖₊ = ‖s‖₊) : z.IsVertex := by
  have m := nnnorm_pos.1 (a ▸ z.vec_pos 0); have n := nnnorm_pos.1 (b ▸ z.vec_pos 1)
  obtain ⟨δ, e, k⟩ := exists_rows 1 1 (c := ![r⁻¹, s⁻¹, 1]) fun i => by fin_cases i <;> simp [m, n]
  exact ⟨δ, mem_region_zero_iff_orth.2 ⟨by rwa [orth_smul, k, ← orth_iff], by simp [nnnorm_vec_smul, Hs.factor, e, nnnorm_smul, a, b, m, n]⟩⟩

def Hs.Monomial (ρ : Hs → ℝ≥0) : Prop := ∃ (C : ℝ≥0) (a b : ℝ), ∀ z ∈ chamber, ρ z = C * (‖z.vec 0‖₊ ^ a * ‖z.vec 1‖₊ ^ b)

namespace Hs.Monomial

theorem const (C) : Monomial fun _ => C := ⟨C, 0, 0, by simp⟩
theorem canon : Monomial canon := ⟨1, -1, -1, fun z m => by simp [canon_of_mem_chamber m, NNReal.rpow_neg_one, mul_comm]⟩

theorem form (a) : Monomial (‖·.form a‖₊) := by
  obtain ⟨i, h⟩ := exists_form_eq_term a
  exact ⟨‖a i‖₊, ![1, 0, 0] i, ![0, 1, 0] i, by fin_cases i <;> simpa using h⟩

theorem mul : Monomial ρ → Monomial σ → Monomial fun z => ρ z * σ z := fun ⟨C, a, b, h⟩ ⟨D, c, d, k⟩ =>
  ⟨C * D, a + c, b + d, fun z m => by simp only [h z m, k z m, NNReal.rpow_add (z.vec_pos _).ne']; ring⟩

theorem rpow (n : ℝ) : Monomial ρ → Monomial fun z => ρ z ^ n := fun ⟨C, a, b, h⟩ =>
  ⟨C ^ n, a * n, b * n, fun z m => by simp only [h z m, NNReal.mul_rpow, NNReal.rpow_mul]⟩

theorem vec (i) (n : ℕ) : Monomial (‖·.vec i‖₊ ^ n) := by simpa using (form (Pi.single i 1)).rpow n

theorem exists_corner (h : Monomial ρ) (m : z ∈ chamber) : ∃ r s : ℚ_[ℓ], ((ℓ : ℝ≥0)⁻¹ ≤ ‖r‖₊ ∧ ‖r‖₊ ≤ ‖s‖₊ ∧ ‖s‖₊ ≤ 1) ∧
    ∀ y ∈ chamber, ‖y.vec 0‖₊ = ‖r‖₊ → ‖y.vec 1‖₊ = ‖s‖₊ → ρ z ≤ ρ y := by
  obtain ⟨C, a, b, h⟩ := h
  have e : ‖(ℓ : ℚ_[ℓ])‖₊ = (ℓ : ℝ≥0)⁻¹ := NNReal.eq (by simp)
  have o := inv_le_one_of_one_le₀ one_lt_ell.le
  have k (b : ℝ) : ∃ s : ℚ_[ℓ], ((ℓ : ℝ≥0)⁻¹ ≤ ‖s‖₊ ∧ ‖s‖₊ ≤ 1) ∧ ‖z.vec 1‖₊ ^ b ≤ ‖s‖₊ ^ b := by
    obtain l | l := le_total 0 b
    · exact ⟨1, by simpa, NNReal.rpow_le_rpow (by simpa using m.2.2.2) l⟩
    · exact ⟨ℓ, by simpa [e], e ▸ NNReal.rpow_le_rpow_of_nonpos (inv_pos.2 ell_pos) (m.2.1.trans m.2.2.1) l⟩
  obtain l | l := le_total 0 a
  · obtain ⟨s, ⟨u, v⟩, k⟩ := k (a + b)
    refine ⟨s, s, ⟨u, le_rfl, v⟩, fun y n p q => ?_⟩
    rw [NNReal.rpow_add (z.vec_pos 1).ne', NNReal.rpow_add (p ▸ y.vec_pos 0).ne'] at k
    grw [h z m, h y n, p, q, ← k, NNReal.rpow_le_rpow m.2.2.1 l]
  · obtain ⟨s, u, k⟩ := k b
    refine ⟨ℓ, s, ⟨e.ge, e ▸ u⟩, fun y n p q => ?_⟩
    grw [h z m, h y n, p, q, k, e, NNReal.rpow_le_rpow_of_nonpos (inv_pos.2 ell_pos) m.2.1 l]

end Hs.Monomial

theorem IsFn.exists_evalEval (h : IsFn 𝕜 f) : ∃ p q : Cl[X][X], (Monomial fun z => ‖q.evalEval (z.vec 0) (z.vec 1)‖₊) ∧
    ∀ z : Hs, q.evalEval (z.vec 0) (z.vec 1) ≠ 0 ∧ f z = p.evalEval (z.vec 0) (z.vec 1) / q.evalEval (z.vec 0) (z.vec 1) := by
  have o : Monomial fun z => ‖evalEval (z.vec 0) (z.vec 1) 1‖₊ := by simpa using .const 1
  induction h using IsFn.induction with
  | const c => exact ⟨C (C c), 1, o, by simp [evalEval]⟩
  | coord i => exact ⟨![C X, X] i, 1, o, by fin_cases i <;> simp [evalEval, coord_eq]⟩
  | wall a m =>
    obtain ⟨a, n, rfl⟩ := m
    obtain ⟨q, e⟩ : ∃ q : Cl[X][X], ∀ z : Hs, q.evalEval (z.vec 0) (z.vec 1) = z.form a :=
      ⟨∑ i, a i • ![C X, X, 1] i, by simp [evalEval, form_apply, Fin.sum_univ_three]⟩
    exact ⟨1, q, by simpa only [e] using .form a, by simp [e, show a ≠ 0 by rintro rfl; simp at n]⟩
  | add f g _ _ a b =>
    obtain ⟨⟨p, q, m, a⟩, r, s, n, b⟩ := And.intro a b
    exact ⟨p * s + q * r, q * s, by simpa [evalEval_mul] using m.mul n, fun z => by simp [evalEval_mul, a z, b z, div_add_div]⟩
  | mul f g _ _ a b =>
    obtain ⟨⟨p, q, m, a⟩, r, s, n, b⟩ := And.intro a b
    exact ⟨p * r, q * s, by simpa [evalEval_mul] using m.mul n, fun z => by simp [evalEval_mul, a z, b z, div_mul_div_comm]⟩

theorem IsFn.exists_corner (h : IsFn 𝕜 f) (k : Monomial ρ) (m : z ∈ chamber) : ∃ y ∈ chamber, y.IsVertex ∧ ‖f z‖₊ / ρ z ≤ ‖f y‖₊ / ρ y := by
  obtain ⟨p, q, n, e⟩ := h.exists_evalEval
  obtain ⟨i, j, l⟩ := exists_evalEval_le_term p (z.vec 0) (z.vec 1)
  obtain ⟨r, s, c, w⟩ := ((((Monomial.const ‖(p.coeff j).coeff i‖₊).mul (.vec 0 i)).mul (.vec 1 j)).mul ((n.mul k).rpow (-1))).exists_corner m
  have u := (inv_pos.2 ell_pos).trans_le c.1
  obtain ⟨y, o, a, b, g⟩ := exists_orth p (r := algebraMap _ _ r) (s := algebraMap _ _ s) (by simpa using u) (by simpa using u.trans_le c.2.1)
  simp only [nnnorm_algebraMap'] at a b g
  have m : y ∈ chamber := mem_chamber.2 ⟨o, by rwa [a, b]⟩
  refine ⟨y, m, o.isVertex a b, ?_⟩
  grw [(e z).2, (e y).2, nnnorm_div, nnnorm_div, div_div, div_div, l, ← g i j]
  simpa only [NNReal.rpow_neg_one, div_eq_mul_inv, a, b] using w y m a b

theorem IsFn.exists_isVertex (h : IsFn 𝕜 f) (n : ℝ) (z : Hs) :
    ∃ y : Hs, y.IsVertex ∧ spread z y ≤ ℓ ∧ ‖f z‖₊ / canon z ^ n ≤ ‖f y‖₊ / canon y ^ n := by
  obtain ⟨γ, z, m, rfl⟩ : ∃ γ : GL (Fin 3) ℚ_[ℓ], ∃ y ∈ chamber, γ • y = z :=
    let ⟨γ, m⟩ := exists_smul_mem_chamber z; ⟨_, _, m, inv_smul_smul γ.toGL z⟩
  have k : Monomial fun z => canon (γ • z) := by
    simpa [canon_smul, div_eq_mul_inv, Hs.factor] using (((Monomial.form (γ 2)).rpow 3).mul (.const ‖γ.1.det‖₊⁻¹)).mul .canon
  obtain ⟨y, c, v, l⟩ := (h.comp (isFn_smul isFn_id γ)).exists_corner (k.rpow n) m
  exact ⟨γ • y, v.smul γ, by simpa using spread_le_of_mem_chamber m c, l⟩

end SteinbergRankThree.Half
