import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.Analysis.Complex.Basic

noncomputable section
namespace RamanujanBound.Arith

theorem injective_of_algebraic {R S : Type} [CommRing R] [IsDomain R] [Algebra.IsAlgebraic ℤ R] [CommRing S] [CharZero S] (f : R →+* S) :
    Function.Injective f := (injective_iff_map_eq_zero f).2 fun x z => by_contra fun ne =>
  Ideal.under_ne_bot_of_algebraic_mem (I := RingHom.ker f) ne z (Algebra.IsAlgebraic.isAlgebraic (R := ℤ) x) (by ext; simp)

structure CMFieldOrder (p : ℕ) (O K : Type) [CommRing O] [Field K] [Algebra O K] where
  Λ : Type
  [ring : CommRing Λ] [domain : IsDomain Λ] [starRing : StarRing Λ] [quot : Ring.HasFiniteQuotients Λ] [alg : Algebra.IsAlgebraic ℤ Λ]
  d : ℕ
  [pos : NeZero d]
  ι : Λ →+* K
  σ : Fin d → Λ →+* ℂ
  σ_star (i x) : σ i (star x) = starRingEnd ℂ (σ i x)
  isUnit : IsUnit (p : Λ)
  finite (C : ℝ) : {x | ι x ∈ (algebraMap O K).range ∧ ι (star x) ∈ (algebraMap O K).range ∧ ∀ i, ‖σ i x‖ ≤ C}.Finite
  b : Fin d × Fin 2 → Λ
  indep : LinearIndependent ℤ b
  b_mem (i) : ι (b i) ∈ (algebraMap O K).range ∧ ι (star (b i)) ∈ (algebraMap O K).range
  not_isUnit : ¬IsUnit (p : O)
  card_le : Nat.card (O ⧸ Ideal.span {(p : O)}) ≤ p ^ d

namespace CMFieldOrder
attribute [instance] ring domain starRing quot alg pos
attribute [simp] σ_star
variable {p : ℕ} {O K : Type} [CommRing O] [Field K] [Algebra O K] (E : CMFieldOrder p O K)

def R : Subring E.Λ := (algebraMap O K).range.comap E.ι ⊓ (algebraMap O K).range.comap (E.ι.comp (starRingEnd _))

theorem finite_R (C : ℝ) : {x ∈ E.R | ∀ i, ‖E.σ i x‖ ≤ C}.Finite := (E.finite C).subset fun _ h => ⟨h.1.1, h.1.2, h.2⟩

variable {E}

theorem eq_zero_of_small {x : E.Λ} (m : x ∈ E.R) (h : ∀ i, ‖E.σ i x‖ < 1) : x = 0 := by
  obtain ⟨a, b, l, e⟩ := (E.finite_R 1).exists_lt_map_eq_of_forall_mem (f := fun k : ℕ => x ^ k) fun k =>
    And.intro (pow_mem m k) fun i => by simpa using pow_le_one₀ (norm_nonneg _) (h i).le
  by_contra ne
  exact (pow_lt_pow_right_of_lt_one₀ (norm_pos_iff.2 ((map_ne_zero_iff _ (injective_of_algebraic _)).2 ne)) (h 0) l).ne'
    (by simpa using congr(‖E.σ 0 $e‖))

theorem σ_sum {J : Type} [Fintype J] (x : J → E.Λ) (i) : E.σ i (∑ j, star (x j) * x j) = (∑ j, ‖E.σ i (x j)‖ ^ 2 : ℝ) := by
  simp [Complex.conj_mul']

theorem eq_zero_of_short {J : Type} [Fintype J] {x : J → E.Λ} (c : E.Λ) (ne : c ≠ 0) (m : c * ∑ j, star (x j) * x j ∈ E.R) {ε : ℝ}
    (h : ∀ i j, ‖E.σ i (x j)‖ ≤ ε) (l : ∀ i, ‖E.σ i c‖ * (Fintype.card J * ε ^ 2) < 1) : x = 0 := by
  have z := (mul_eq_zero_iff_left ne).1 <| eq_zero_of_small m fun i => lt_of_le_of_lt (by
    rw [map_mul, norm_mul, σ_sum, Complex.norm_of_nonneg (by positivity), ← nsmul_eq_mul]
    gcongr
    exact Finset.sum_le_card_nsmul _ _ _ fun j _ => by grw [h]) (l i)
  have := σ_sum x 0
  rw [z, map_zero, eq_comm, Complex.ofReal_eq_zero, Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity] at this
  exact funext fun j => injective_of_algebraic (E.σ 0) (by simpa using this j)

end CMFieldOrder
end RamanujanBound.Arith
