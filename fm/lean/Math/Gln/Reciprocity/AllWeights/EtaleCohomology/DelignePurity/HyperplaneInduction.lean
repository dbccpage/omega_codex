import Gln.Reciprocity.AllWeights.EtaleCohomology.DelignePurity.ParityZetaMultiplicities
import Gln.Reciprocity.AllWeights.EtaleCohomology.DelignePurity.SignedMultisets

noncomputable section

open AlgebraicGeometry CategoryTheory Finset Filter

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.HyperplaneSectionBound

local notation "Qb" => AlgebraicClosure ℚ

variable {ℓ : ℕ} {R K : Type} [CommRing R] [Field K] {φ : R →+* Qb} {res : R →+* K} {g : Gal(Qb/ℚ)}

variable (𝓣 : Theory ℓ) {X : Scheme.{0}} {f : X ⟶ Spec (.of R)} {d : ℕ}

theorem finite (δ : IsDatum ℓ φ res g) : Finite K := by
  obtain ⟨_, _, δ⟩ := δ
  exact δ.finite

theorem fixes (δ : IsDatum ℓ φ res g) (r : R) : g (φ r) = φ r := by
  obtain ⟨_, _, δ⟩ := δ
  exact δ.fixes r

theorem one_lt_sqrt (K : Type) [Field K] [Finite K] : 1 < √(Nat.card K) := by
  have : 1 < Nat.card K := Finite.one_lt_card
  rw [Real.lt_sqrt zero_le_one, one_pow]
  exact_mod_cast this

theorem alternating_zero {E E' : ℕ → Multiset ℂ} (eq : ∀ i, (E i).card = (E' i).card) : alternating d E 0 = alternating d E' 0 := by
  simp [alternating, eq]

theorem card_points (zeta : ZetaRiemann) (h : IsVariety d f) (δ : IsDatum ℓ φ res g) :
    alternating d (𝓣.E f φ g) 1 = Nat.card (Points f res) := by
  haveI := finite δ
  obtain ⟨A, weil⟩ := zeta.exists_weilNumbers h res
  rw [𝓣.alternating_eq h δ weil, ← weil.counts 1 K (RingHom.id K) (pow_one _).symm, RingHom.id_comp]

theorem euler (zeta : ZetaRiemann) (h : IsVariety d f) {φ' : R →+* Qb} (δ : IsDatum ℓ φ res g) (δ' : IsDatum ℓ φ' res g)
    (g₁ g₂ : Gal(Qb/ℚ)) : alternating d (𝓣.E f φ g₁) 0 = alternating d (𝓣.E f φ' g₂) 0 := by
  haveI := finite δ
  obtain ⟨A, weil⟩ := zeta.exists_weilNumbers h res
  rw [alternating_zero (𝓣.card_eq f φ g₁ g), alternating_zero (𝓣.card_eq f φ' g₂ g), 𝓣.alternating_eq h δ weil,
    𝓣.alternating_eq h δ' weil]

theorem le_of_frequently {x y C : ℝ} (hy : 0 < y) (h : ∃ᶠ n : ℕ in atTop, x ^ n ≤ C * y ^ n) : x ≤ y := by
  by_contra lt
  have one : 1 < x / y := (one_lt_div hy).2 (not_le.1 lt)
  obtain ⟨n, le, gt⟩ := (h.and_eventually ((tendsto_pow_atTop_atTop_of_one_lt one).eventually_gt_atTop C)).exists
  rw [div_pow, lt_div_iff₀ (pow_pos hy n)] at gt
  exact absurd le (not_le.2 gt)

theorem dim_zero (zeta : ZetaRiemann) (h : IsVariety 0 f) (δ : IsDatum ℓ φ res g) (i : ℕ) :
    ∀ α ∈ 𝓣.E f φ g i, ‖α‖ ≤ √(Nat.card K) ^ (i + 1) := by
  classical
  haveI := finite δ
  intro α mem
  rcases Nat.eq_zero_or_pos i with rfl | pos
  · obtain ⟨A, weil⟩ := zeta.exists_weilNumbers h res
    have eq := 𝓣.count_eq h δ weil α
    simp only [mul_zero, zero_add, range_one, sum_singleton, pow_zero, one_mul, Nat.cast_inj] at eq
    have mem' : α ∈ A 0 := by
      by_contra no
      rw [Multiset.count_eq_zero_of_notMem no, Multiset.count_eq_zero] at eq
      exact eq mem
    rw [weil.norm 0 α mem', pow_zero, zero_add, pow_one]
    exact (one_lt_sqrt K).le
  · rw [𝓣.above h φ g i (by omega)] at mem
    exact absurd mem (Multiset.notMem_zero _)

theorem one_section (zeta : ZetaRiemann) {Y : Scheme.{0}} {c : Y ⟶ X} (h : IsVariety (d + 1) f) (h' : IsVariety d (c ≫ f))
    (ample : IsAmpleSection c) (δ : IsDatum ℓ φ res g)
    (bound : ∀ i, ∀ β ∈ 𝓣.E (c ≫ f) φ g i, ‖β‖ ≤ √(Nat.card K) ^ (i + 1))
    (real : ∀ i, ∀ γ ∈ 𝓣.E f φ g i, ‖γ‖ ≤ 2 * γ.re) {C : ℝ} (hC : 0 ≤ C)
    (few : (Nat.card (Points f res) : ℝ) ≤ C * (Nat.card K : ℝ) ^ (d + 1))
    (near : ((Nat.card (Points f res) : ℝ) - Nat.card K * Nat.card (Points (c ≫ f) res)) ^ 2 ≤
      2 * Nat.card (Points f res) * Nat.card K) (i : ℕ) : ∀ γ ∈ 𝓣.E f φ g i,
      ‖γ‖ ≤ (1 + 2 * (√(2 * C) + 3 * (∑ i ∈ range (2 * (d + 1) + 1), ((𝓣.E f φ g i).card : ℝ)) +
        ‖alternating d (𝓣.E (c ≫ f) φ g) 0‖)) * √(Nat.card K) ^ (i + 1) := by
  haveI := finite δ
  have hs := one_lt_sqrt K
  have q0 : (0 : ℝ) ≤ Nat.card K := Nat.cast_nonneg _
  have sq : √(Nat.card K) ^ 2 = (Nat.card K : ℝ) := Real.sq_sqrt q0
  have sq' : ((√(Nat.card K) : ℝ) : ℂ) ^ 2 = (Nat.card K : ℂ) := by
    rw [← Complex.ofReal_pow, sq, Complex.ofReal_natCast]
  obtain ⟨A, weil⟩ := zeta.exists_weilNumbers h' res
  obtain ⟨low, middle⟩ := 𝓣.lefschetz h h' ample (fixes δ)
  have near' : ‖alternating (d + 1) (𝓣.E f φ g) 1 - ((√(Nat.card K) : ℝ) : ℂ) ^ 2 * alternating d (𝓣.E (c ≫ f) φ g) 1‖ ≤
      √(2 * C) * √(Nat.card K) ^ (d + 2) := by
    rw [card_points 𝓣 zeta h δ, card_points 𝓣 zeta h' δ, sq']
    have cast : (Nat.card (Points f res) : ℂ) - (Nat.card K : ℂ) * (Nat.card (Points (c ≫ f) res) : ℂ) =
        (((Nat.card (Points f res) : ℝ) - Nat.card K * Nat.card (Points (c ≫ f) res) : ℝ) : ℂ) := by push_cast; rfl
    rw [cast, Complex.norm_real, Real.norm_eq_abs]
    refine abs_le_of_sq_le_sq' (near.trans ?_) (by positivity) |> abs_le.2
    rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm (d + 2) 2, pow_mul, sq, pow_succ _ (d + 1)]
    nlinarith [mul_le_mul_of_nonneg_right few q0]
  obtain ⟨off, on⟩ := norm_le_of_section hs (𝓣.zero_notMem f φ g) (𝓣.zero_notMem (c ≫ f) φ g) low middle
    (by rw [sq']; exact 𝓣.dual h δ) (by rw [sq']; exact 𝓣.dual h' δ) bound
    (fun β mem alone => 𝓣.parity h' δ weil mem alone) real near'
  intro γ mem
  have pos : 0 ≤ √(Nat.card K) ^ (i + 1) := by positivity
  have pos' : 0 ≤ 2 * (√(2 * C) + 3 * (∑ i ∈ range (2 * (d + 1) + 1), ((𝓣.E f φ g i).card : ℝ)) +
      ‖alternating d (𝓣.E (c ≫ f) φ g) 0‖) := by positivity
  rw [add_mul, one_mul]
  by_cases eq : i = d + 1
  · subst eq
    exact (on γ mem).trans (le_add_of_nonneg_left pos)
  · by_cases le : i ≤ 2 * (d + 1)
    · exact (off i le eq γ mem).trans (le_add_of_nonneg_right (mul_nonneg pos' pos))
    · rw [𝓣.above h φ g i (not_le.1 le)] at mem
      exact absurd mem (Multiset.notMem_zero _)

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.HyperplaneSectionBound
