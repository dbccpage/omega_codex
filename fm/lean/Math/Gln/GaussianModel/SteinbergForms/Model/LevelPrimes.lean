import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.CyclicAlgebras

noncomputable section

namespace SteinbergForms
open NumberField GaussianFoundations.Ideles

variable [Base]

def DetectsPowers (q : ℕ) : Prop := ∀ p ∈ n.primeFactors, ∀ b : F, (∀ v : Place F, (ℓ : 𝓞 F) ∉ v.asIdeal → ∃ x : v.adicCompletion F, ‖x ^ p‖ = ‖algebraMap F (v.adicCompletion F) b‖) →
  (∀ v : Place F, (q : 𝓞 F) ∈ v.asIdeal → ∃ x : v.adicCompletion F, x ^ p = algebraMap F _ b) → ∃ c, c ^ p = b

theorem exists_addrLevel : ∃ q, 1 < q ∧ q.Coprime ℓ ∧ ((∃ q, 1 < q ∧ q.Coprime ℓ ∧ DetectsPowers q) → DetectsPowers q) := by
  by_cases h : ∃ q, 1 < q ∧ q.Coprime ℓ ∧ DetectsPowers q
  · exact h.imp fun _ k => ⟨k.1, k.2.1, fun _ => k.2.2⟩
  · exact ⟨ℓ + 1, Nat.succ_lt_succ (Fact.out : ℓ.Prime).pos, by simp, fun k => (h k).elim⟩

@[irreducible] def addrLevel : ℕ := exists_addrLevel.choose

theorem one_lt_addrLevel : 1 < addrLevel := by unfold addrLevel; exact exists_addrLevel.choose_spec.1
theorem coprime_addrLevel : addrLevel.Coprime ℓ := by unfold addrLevel; exact exists_addrLevel.choose_spec.2.1

theorem ell_notMem_of_addrLevel {v : Place F} (h : (addrLevel : 𝓞 F) ∈ v.asIdeal) : (ℓ : 𝓞 F) ∉ v.asIdeal :=
  v.isPrime.notMem_of_isCoprime_of_mem coprime_addrLevel.cast h

theorem exists_addrPlace : ∃ v : Place F, (addrLevel : 𝓞 F) ∈ v.asIdeal := by
  obtain ⟨I, m, l⟩ := exists_max_ideal_of_mem_nonunits (a := (addrLevel : 𝓞 F)) fun u => one_lt_addrLevel.ne' <| by
    have := u.map (Algebra.norm ℤ)
    rw [← map_natCast (algebraMap ℤ _), Algebra.norm_algebraMap, isUnit_pow_iff Module.finrank_pos.ne', Int.ofNat_isUnit] at this
    exact Nat.isUnit_iff.1 this
  exact ⟨⟨I, m.isPrime, fun e => by have := one_lt_addrLevel; simp [e] at l; omega⟩, l⟩

end SteinbergForms
