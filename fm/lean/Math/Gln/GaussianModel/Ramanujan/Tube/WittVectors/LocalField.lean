import Mathlib
import Gln.GaussianModel.Ramanujan.Automorphic.Lattice.Basic

noncomputable section
namespace RamanujanBound
open IsLocalRing

structure Local where
  p : ℕ
  O : Type
  K : Type
  [prime : Fact p.Prime]
  [ring : CommRing O]
  [domain : IsDomain O]
  [isDiscreteValuationRing₁₀ : IsDiscreteValuationRing O]
  [finite : Finite (ResidueField O)]
  [charZero : CharZero O]
  [padic : Algebra ℤ_[p] O]
  [moduleFinite : Module.Finite ℤ_[p] O]
  [field : Field K]
  [algebra : Algebra O K]
  [fraction : IsFractionRing O K]

namespace Local
attribute [instance] prime ring domain isDiscreteValuationRing₁₀ finite charZero padic moduleFinite field algebra fraction
variable (F : Local)

abbrev 𝔽 : Type := ResidueField F.O
abbrev ϖ : F.O := unif F.O
abbrev q : ℕ := residues F.O
def f : ℕ := Nat.log F.p F.q

theorem p_prime : F.p.Prime := Fact.out
theorem p_pos : 0 < F.p := F.p_prime.pos
@[simp] theorem p_ne_zero : F.p ≠ 0 := F.p_prime.ne_zero

theorem residue_eq_zero {c : F.O} : residue F.O c = 0 ↔ F.ϖ ∣ c := by
  rw [residue_eq_zero_iff, (irreducible_unif F.O).maximalIdeal_eq, Ideal.mem_span_singleton]

@[simp] theorem residue_ϖ : residue F.O F.ϖ = 0 := F.residue_eq_zero.2 dvd_rfl

instance : CharP F.𝔽 F.p := by
  refine (CharP.charP_iff_prime_eq_zero F.p_prime).2 ?_
  rw [← map_natCast (residue F.O), residue_eq_zero_iff, ← map_natCast (algebraMap ℤ_[F.p] F.O), ← Ideal.mem_comap,
    eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (algebraMap ℤ_[F.p] F.O) Algebra.IsIntegral.isIntegral (maximalIdeal F.O))]
  exact PadicInt.p_nonunit

theorem ϖ_dvd_p : F.ϖ ∣ F.p := F.residue_eq_zero.1 (by simp)

theorem q_eq : F.q = F.p ^ F.f := by
  have := Fintype.ofFinite F.𝔽
  obtain ⟨n, -, h⟩ := FiniteField.card F.𝔽 F.p
  have h : F.q = F.p ^ (n : ℕ) := Nat.card_eq_fintype_card.trans h
  rw [f, h, Nat.log_pow F.p_prime.one_lt]

theorem one_lt_q : 1 < F.q := Finite.one_lt_card

theorem f_pos : 0 < F.f := Nat.pos_of_ne_zero fun h => by simpa [q_eq, h] using F.one_lt_q

@[simp] theorem pow_q (c : F.𝔽) : c ^ F.q = c := by
  have := Fintype.ofFinite F.𝔽
  simpa only [Fintype.card_eq_nat_card, residues] using FiniteField.pow_card c

theorem pow_p_pow {e : ℕ} (h : F.f ∣ e) (c : F.𝔽) : c ^ F.p ^ e = c := by
  obtain ⟨n, rfl⟩ := h
  rw [pow_mul, ← q_eq]
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_mul, ih, pow_q]

end Local
end RamanujanBound
