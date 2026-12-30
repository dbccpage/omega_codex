import Mathlib

open Polynomial Filter

namespace FontaineMazurTheory.Boxes.Mean

variable {E : Type} [Field E]

theorem eventually_not_isSquare [NumberField E] : ∀ᶠ q : ℕ in atTop, q.Prime → ¬IsSquare (q : E) := by
  by_contra! often
  obtain ⟨q, mono, hq⟩ := extraction_of_frequently_atTop often
  choose prime y hy using hq
  have sign (i) (σ : E →ₐ[ℚ] ℂ) : σ (y i) = (√(q i) : ℝ) ∨ σ (y i) = -(√(q i) : ℝ) := by
    rw [← mul_self_eq_mul_self_iff, ← map_mul, ← hy, ← Complex.ofReal_mul]
    simp
  obtain ⟨i, j, ne, e⟩ := Finite.exists_ne_map_eq_of_infinite
    fun (i : ℕ) (σ : E →ₐ[ℚ] ℂ) => σ (y i) = (√(q i) : ℝ)
  have same (σ : E →ₐ[ℚ] ℂ) : σ (y i * y j) = (√(q i * q j : ℕ) : ℝ) := by
    have iff := (congrFun e σ).to_iff
    by_cases h : σ (y i) = (√(q i) : ℝ)
    · simp [h, iff.1 h]
    · simp [(sign i σ).resolve_left h, (sign j σ).resolve_left (mt iff.2 h)]
  have irr : Irrational √(q i * q j : ℕ) := irrational_sqrt_natCast_iff.2 fun ⟨r, hr⟩ => by
    have free := (Nat.squarefree_mul ((Nat.coprime_primes (prime i) (prime j)).2 (mono.injective.ne ne))).2
      ⟨(prime i).squarefree, (prime j).squarefree⟩
    obtain rfl := Nat.isUnit_iff.1 (free r hr.symm.dvd)
    exact (prime i).ne_one (Nat.eq_one_of_mul_eq_one_right hr)
  have trace := trace_eq_sum_embeddings (K := ℚ) ℂ (x := y i * y j)
  simp only [same, Finset.sum_const, Finset.card_univ, AlgHom.card, nsmul_eq_mul, eq_ratCast] at trace
  exact irr.natCast_mul (Module.finrank_pos (R := ℚ) (M := E)).ne'
    ⟨Algebra.trace ℚ E (y i * y j), by exact_mod_cast trace⟩

theorem isRoot_neg (σ : E →+* ℂ) {d : E} (no : ¬IsSquare d) {z : ℂ} (sq : z ^ 2 = σ d) {P : E[X]}
    (root : (P.map σ).IsRoot z) : (P.map σ).IsRoot (-z) := by
  obtain ⟨a, b, e⟩ : ∃ a b, ∀ z : ℂ, z ^ 2 = σ d → (P.map σ).eval z = σ a * z + σ b := by
    clear root
    induction P using Polynomial.induction_on with
    | C a => exact ⟨0, a, by simp⟩
    | add P Q hP hQ =>
      obtain ⟨a, b, e⟩ := hP
      obtain ⟨a', b', e'⟩ := hQ
      exact ⟨a + a', b + b', fun z h => by simp only [Polynomial.map_add, eval_add, e z h, e' z h, map_add]; ring⟩
    | monomial n c ih =>
      obtain ⟨a, b, e⟩ := ih
      exact ⟨b, a * d, fun z h => by
        rw [pow_succ, ← mul_assoc, Polynomial.map_mul, eval_mul, e z h, map_X, eval_X, map_mul, ← h]; ring⟩
  rw [IsRoot, e z sq] at root
  obtain rfl : a = 0 := by_contra fun ne => no ⟨b / a, σ.injective <| by
    have : σ a ≠ 0 := by simpa using ne
    rw [← sq, map_mul, map_div₀, eq_neg_of_add_eq_zero_right root]
    field_simp⟩
  rw [IsRoot, e _ (by rw [neg_sq, sq])]
  simpa using root

end FontaineMazurTheory.Boxes.Mean
