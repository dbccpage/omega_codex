import Gln.Reciprocity.RegularWeight.RepresentationTheory.InvariantForms.TruncatedExponential
import Mathlib.GroupTheory.PGroup

open Matrix DeRhamReciprocity.MonodromyResidualImage.PermutationMatrixRepresentation

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.PermutationTensorCharpoly

theorem exists_pow_acts_freely_of_isPGroup_stabilizer {G Ω : Type*} [Group G] [Finite G] [MulAction G Ω] (p : ℕ) [hp : Fact p.Prime] (γ : G)
    (hst : ∀ ω : Ω, IsPGroup p (MulAction.stabilizer G ω)) :
    ∃ k : ℕ, ∀ x ∈ Subgroup.zpowers (γ ^ (p ^ k)), ∀ ω : Ω, x • ω = ω → x = 1 := by
  have hn : orderOf γ ≠ 0 := (orderOf_pos γ).ne'
  obtain ⟨e, n', hpn, hn'⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.out.ne_one
  refine ⟨e, fun x hx ω hxω => ?_⟩
  obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
  have h1 : ((γ ^ (p ^ e)) ^ z) ^ n' = 1 := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ← pow_mul, ← hn',
      pow_orderOf_eq_one, one_zpow]
  obtain ⟨j, hj⟩ := hst ω ⟨_, hxω⟩
  have h2 : ((γ ^ (p ^ e)) ^ z) ^ (p ^ j) = 1 := by
    have := congrArg Subtype.val hj
    simpa using this
  have hc : Nat.gcd (p ^ j) n' = 1 :=
    Nat.Coprime.pow_left j ((Nat.Prime.coprime_iff_not_dvd hp.out).2 hpn)
  have := pow_gcd_eq_one.2 ⟨h2, h1⟩
  rwa [hc, pow_one] at this

theorem charpoly_kronecker_permMatrix_eq_pow {G Ω K : Type*} [Group G] [Finite G] [MulAction G Ω] [Fintype Ω] [DecidableEq Ω]
    [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (m : ℕ) (σ : G →* GL (Fin m) K) (γ : G)
    (hst : ∀ ω : Ω, IsPGroup p (MulAction.stabilizer G ω)) :
    (Matrix.kronecker (σ γ).val (pm K γ : Matrix Ω Ω K)).charpoly =
      (pm K γ : Matrix Ω Ω K).charpoly ^ m := by
  obtain ⟨k, hk⟩ := exists_pow_acts_freely_of_isPGroup_stabilizer p γ hst
  have := CharpolyKroneckerPower.charpoly_kron_of_pow p k (σ γ).val (pm K γ : Matrix Ω Ω K) ?_
  · simpa using this
  rw [← Units.val_pow_eq_pow_val, ← map_pow, ← permMatrix_pow]
  exact FreeActionCharpoly.charpoly_free σ (γ ^ p ^ k) hk

end DeRhamReciprocity.MonodromyResidualImage.PermutationTensorCharpoly
