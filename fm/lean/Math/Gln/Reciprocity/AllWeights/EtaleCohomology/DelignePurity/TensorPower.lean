import Gln.Reciprocity.AllWeights.EtaleCohomology.DelignePurity.WeightBound
import Gln.Reciprocity.AllWeights.Schemes.Bertini.SegreEmbedding

noncomputable section

open AlgebraicGeometry

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties

local notation "Qb" => AlgebraicClosure ℚ

variable {ℓ : ℕ} {R K : Type} [CommRing R] [Field K] {φ : R →+* Qb} {res : R →+* K} {g : Gal(Qb/ℚ)}

variable (𝓣 : Theory ℓ) {X : Scheme.{0}} {f : X ⟶ Spec (.of R)} {d : ℕ} {A : ℕ → Multiset ℂ}


namespace TensorPowerTrick

theorem pow_le (zeta : ZetaRiemann) (δ : IsDatum ℓ φ res g) (k : ℕ) : ∀ {X : Scheme.{0}} {f : X ⟶ Spec (.of R)} {d : ℕ}, IsVariety d f →
    ∀ i, ∀ α ∈ 𝓣.E f φ g i, ‖α‖ ^ 2 ^ k ≤ (√(Nat.card K) ^ i) ^ 2 ^ k * √(Nat.card K) := by
  induction k with
  | zero =>
    intro X f d h i α mem
    simpa only [pow_zero, pow_one, pow_succ, one_mul] using 𝓣.norm_le zeta h δ i α mem
  | succ k ih =>
    intro X f d h i α mem
    have fixes : ∀ r, g (φ r) = φ r := by
      obtain ⟨P, j, δ⟩ := δ
      exact δ.fixes
    have := ih h.square (2 * i) _ (𝓣.kunneth h h.square fixes i α mem)
    rw [norm_pow, mul_comm 2 i, pow_mul, ← pow_mul _ 2, ← pow_mul _ 2] at this
    rwa [pow_succ' 2 k]

theorem le_of_pow_le {x y c : ℝ} (hy : 0 < y) (H : ∀ k : ℕ, x ^ 2 ^ k ≤ y ^ 2 ^ k * c) : x ≤ y := by
  by_contra lt
  have one : 1 < x / y := (one_lt_div hy).2 (not_le.1 lt)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt c one
  have h₁ : (x / y) ^ k ≤ (x / y) ^ 2 ^ k := pow_le_pow_right₀ one.le Nat.lt_two_pow_self.le
  have h₂ : (x / y) ^ 2 ^ k ≤ c := by
    rw [div_pow, div_le_iff₀' (pow_pos hy _)]
    exact H k
  linarith

end TensorPowerTrick

theorem Theory.eq_weilNumbers (zeta : ZetaRiemann) (h : IsVariety d f) (δ : IsDatum ℓ φ res g) (weil : AreWeilNumbers d f res A) (i : ℕ) :
    𝓣.E f φ g i = A i := by
  have : Finite K := by
    obtain ⟨P, j, δ⟩ := δ
    exact δ.finite
  have q : (0 : ℝ) < Nat.card K := Nat.cast_pos.2 Nat.card_pos
  have s : (0 : ℝ) < √(Nat.card K) := Real.sqrt_pos.2 q
  have le : ∀ i, ∀ z ∈ 𝓣.E f φ g i, ‖z‖ ≤ √(Nat.card K) ^ i := fun i z mem =>
    TensorPowerTrick.le_of_pow_le (pow_pos s i) fun k => TensorPowerTrick.pow_le 𝓣 zeta δ k h i z mem
  refine 𝓣.eq_of_norm h δ weil (fun i z mem => le_antisymm (le i z mem) ?_) i
  have hi : i ≤ 2 * d := by
    by_contra lt
    rw [𝓣.above h φ g i (not_le.1 lt)] at mem
    exact Multiset.notMem_zero z mem
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hi
  have hz : 0 < ‖z‖ := norm_pos_iff.2 fun zero => 𝓣.zero_notMem f φ g i (zero ▸ mem)
  have dual := le j ((Nat.card K : ℂ) ^ d / z) (by
    rw [𝓣.dual h δ i j hj.symm]
    exact Multiset.mem_map_of_mem _ mem)
  have sq : (Nat.card K : ℝ) ^ d = √(Nat.card K) ^ j * √(Nat.card K) ^ i := by
    rw [← pow_add, add_comm, ← hj, pow_mul, Real.sq_sqrt q.le]
  rw [norm_div, norm_pow, Complex.norm_natCast, div_le_iff₀ hz, sq] at dual
  exact le_of_mul_le_mul_left dual (pow_pos s j)

end ReciprocityAllWeights.EtaleCohomologyOfVarieties
