import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalThetaHeight.ThetaGroup

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.CanonicalThetaHeight
open ShtukaTheory.Abelian Matrix Complex LatticeAveraging
open AppellHumbert₂ (E Period lat Theta Principal)
open scoped Real

namespace LatticeAveraging
variable {g : ℕ}

theorem exists_action {Ω : Period g} (hΩ : Principal Ω) : ∃ Q : (HomologyBasisIndex g → ℤ) → ℤ, Q 0 = 0 ∧ ∀ a b φ,
    en 2 (Q a) • sh 1 (lat Ω a) (en 2 (Q b) • sh 1 (lat Ω b) φ) = en 2 (Q (a + b)) • sh 1 (lat Ω (a + b)) φ := by
  obtain ⟨ψ, -, -, -, hψ⟩ := form hΩ
  have hs : ∀ s t, ψ t s = -ψ s t := by
    intro s t
    have h := B_swap (lat Ω (Pi.single s 1)) (lat Ω (Pi.single t 1))
    rw [hψ, hψ] at h
    simp only [single_dotProduct, mulVec_single_one, one_mul, Matrix.col_apply] at h
    exact_mod_cast h
  let e := Fintype.equivFin (HomologyBasisIndex g)
  let P : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ := Matrix.of fun s t => if e s < e t then ψ s t else 0
  have hP : ψ = P - Pᵀ := by
    ext s t
    simp only [P, Matrix.sub_apply, transpose_apply, of_apply]
    rcases lt_trichotomy (e s) (e t) with h | h | h
    · rw [if_pos h, if_neg h.not_gt, sub_zero]
    · obtain rfl := e.injective h
      have := hs s s
      omega
    · rw [if_pos h, if_neg h.not_gt, zero_sub, hs]
  refine ⟨fun a => a ⬝ᵥ P *ᵥ a, zero_dotProduct _, fun a b φ => ?_⟩
  have h : a ⬝ᵥ P *ᵥ a + b ⬝ᵥ P *ᵥ b + a ⬝ᵥ ψ *ᵥ b = (a + b) ⬝ᵥ P *ᵥ (a + b) + (2 : ℕ) * -(b ⬝ᵥ P *ᵥ a) := by
    have h1 : a ⬝ᵥ Pᵀ *ᵥ b = b ⬝ᵥ P *ᵥ a := by rw [mulVec_transpose, dotProduct_comm, dotProduct_mulVec]
    have h2 : a ⬝ᵥ ψ *ᵥ b = a ⬝ᵥ (P - Pᵀ) *ᵥ b := by rw [← hP]
    rw [h2, sub_mulVec, dotProduct_sub, h1, mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add]
    push_cast; ring
  rw [map_smul, sh_sh, hψ, Nat.cast_one, one_mul, ← en_two_eq_ee, smul_smul, smul_smul, ← intExpChar_add, ← intExpChar_add, h, intExpChar_add,
    en_self_mul_eq_one two_pos, mul_one, lat_add]

end LatticeAveraging

theorem lAvg : LatticeQuotientAveraging := by
  intro g N Ω η ψ hΩ hN ⟨r, hr, hη⟩ hd h
  by_cases h0 : ψ = 0
  · refine ⟨fun _ _ => 1, fun _ _ => 0, fun m => ⟨⟨1, one_pos, fun _ => one_pow _⟩, fun _ => .inl rfl, ?_⟩, by simp [h0]⟩
    simp only [zero_smul, Finset.sum_const_zero]
    exact ⟨differentiable_const _, fun a v => by simp⟩
  obtain ⟨Q, hQ0, hQ⟩ := exists_action hΩ
  let S : (HomologyBasisIndex g → ℤ) → (E g → ℂ) →ₗ[ℂ] (E g → ℂ) := fun a => en 2 (Q a) • sh 1 (lat Ω a)
  have hS : ∀ a b φ, S (a + b) φ = S a (S b φ) := fun a b φ => (hQ a b φ).symm
  have h1 : ∀ a, S (N • a) ψ = (en 2 (Q (N • a)) * η a) • ψ := fun a => by
    rw [mul_smul, ← h]; rfl
  have hR : 0 < 2 * r := by omega
  obtain ⟨n, hn⟩ := char_eq hR (fun a => en 2 (Q (N • a)) * η a) (fun a b => by
    refine smul_left_injective ℂ h0 ?_
    have h2 := hS (N • a) (N • b) ψ
    rwa [← smul_add, h1, h1, map_smul, h1, smul_smul, mul_comm (_ * η b)] at h2) (fun a => by
    rw [mul_pow, pow_mul, en_pow_eq_one two_pos, pow_mul', hη]; simp)
  simp only [hn] at h1
  generalize 2 * r = R at hR h1
  have hRN := mul_pos hR hN
  let ξ : (HomologyBasisIndex g → Fin N) → (HomologyBasisIndex g → ℤ) → ℂ := fun m a => en (R * N) (-(a ⬝ᵥ n)) * en N (up m ⬝ᵥ a)
  have ξadd : ∀ m a b, ξ m (a + b) = ξ m a * ξ m b := fun m a b => by
    simp only [ξ, add_dotProduct, dotProduct_add, neg_add, intExpChar_add]; ring
  have ξne : ∀ m a, ξ m a * en 2 (Q a) ≠ 0 := fun m a => mul_ne_zero (mul_ne_zero (en_ne_zero _ _) (en_ne_zero _ _)) (en_ne_zero _ _)
  have ξpow : ∀ m a, (ξ m a * en 2 (Q a)) ^ (R * N * 2) = 1 := fun m a => by
    rw [mul_pow, pow_mul' (en 2 _), en_pow_eq_one two_pos, pow_mul, mul_pow, en_pow_eq_one hRN, pow_mul', en_pow_eq_one hN]; simp
  have per : ∀ m a b, ξ m (a + N • b) • S (a + N • b) ψ = ξ m a • S a ψ := fun m a b => by
    have h2 : ξ m (N • b) * en R (b ⬝ᵥ n) = 1 := by
      simp only [ξ]
      rw [smul_dotProduct, dotProduct_smul, nsmul_eq_mul, nsmul_eq_mul, en_self_mul_eq_one hN, ← mul_neg, intExpChar_mul _ hN, mul_one, ← intExpChar_add,
        neg_add_cancel, intExpChar_zero]
    rw [hS, h1, map_smul, ξadd, smul_smul, mul_assoc, h2, mul_one]
  have hF : ∀ m (a : HomologyBasisIndex g → Fin N), (ξ m (up a) * en 2 (Q (up a))) • shift 1 (lat Ω fun i => (a i : ℕ)) ψ = ξ m (up a) • S (up a) ψ :=
    fun m a => mul_smul _ _ _
  refine ⟨fun m a => (ξ m a * en 2 (Q a))⁻¹, fun m a => ξ m (up a) * en 2 (Q (up a)), fun m =>
    ⟨⟨R * N * 2, by omega, fun a => by rw [inv_pow, ξpow, inv_one]⟩, fun a => .inr ⟨R * N * 2, by omega, ξpow _ _⟩, ?_⟩, ?_⟩
  · rw [theta_one, theta_iff]
    refine ⟨Differentiable.sum fun a _ => (sh_diff 1 _ hd).const_smul _, fun b => ?_⟩
    simp only [hF]
    rw [eq_inv_smul_iff₀ (ξne m b), mul_smul]
    refine Eq.trans ?_ (sum_shift hN (fun a => ξ m a • S a ψ) (per m) b)
    change ξ m b • S b _ = _
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hS, ξadd, map_smul, smul_smul]
  · haveI : NeZero N := ⟨hN.ne'⟩
    have h2 : up (0 : HomologyBasisIndex g → Fin N) = 0 := by funext i; simp [up]
    have h3 := fun a => orth hN a (0 : HomologyBasisIndex g → Fin N)
    simp only [h2, sub_zero] at h3
    simp only [hF]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, ξ, ← Finset.mul_sum, h3, mul_ite, mul_zero, ite_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, h2, S, hQ0, lat_zero, zero_dotProduct, neg_zero, intExpChar_zero, one_mul, one_smul, sh_zero]
    congr 2
    simp [two_mul]

end AbelianMotives.ClassicalResults₂.CanonicalThetaHeight
