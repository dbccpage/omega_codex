import Gln.Reciprocity.FontaineMazur.Automorphy.Parameters.GodementJacquet
import Gln.Reciprocity.FontaineMazur.Automorphy.Parameters.EpsilonExponent
import Gln.Reciprocity.FontaineMazur.Local.Parameters.Product

open Filter Topology FontaineMazurTheory.Local.Parameters

namespace FontaineMazurTheory.Automorphy.Parameters

variable [Correspondence]

theorem standard : ∀ S : Finset Nat.Primes, ∀ U ∈ 𝓝 (1 : Gal(CharactersWithLocalConditions.Qb/ℚ)), ∃ C : ℕ, ∀ P ∈ cuspidal, (∀ p ∉ S, P.IsUnramified p) →
    (∀ p ∈ S, ∀ a ∈ P.finite p, ∀ φ, HasDegree 0 φ → φ.val ∈ U → a.rep φ = 1) → ∃ N ≤ C ^ P.rank, P.HasEquation N := by
  intro S U hU
  choose C bound using fun p => Exponent.exists_conductorLE p hU
  refine ⟨∏ p ∈ S, C p, fun P mem unr one => ?_⟩
  have rank := (isBounded_of_mem mem).rank_eq
  obtain ⟨π, tempered, h⟩ := mem
  obtain ⟨N, pos, le, c, eq⟩ := Exponent.ConductorLE.prod S fun p hp => bound p _ _ (h.finite p) (one p hp)
  refine ⟨N, by simpa only [rank, Finset.prod_pow] using le, hasEquation_of_eps tempered h pos (c := c) fun s => ?_⟩
  rw [← eq, ← finprod_comp placeAt placeAt_bijective]
  exact finprod_eq_prod_of_mulSupport_subset _ fun p ne =>
    by_contra fun out => ne (Exponent.epsilon_eq_one_of_unramified (h.isUnramified_iff.1 (unr p out)) s)

theorem exists_hasEquation {P : Parameter chosen} (mem : P ∈ AddSubmonoid.closure cuspidal) : ∃ N, P.HasEquation N := by
  suffices P.IsBounded (1 / 2) ∧ ∃ N, P.HasEquation N from this.2
  induction mem using AddSubmonoid.closure_induction with
  | mem P mem =>
    have fin := eventually_cofinite.1 (isBounded_of_mem mem).unramified
    obtain ⟨U, hU, one⟩ := P.exists_nhds fin.toFinset
    obtain ⟨C, h⟩ := standard fin.toFinset U hU
    exact ⟨isBounded_of_mem mem, (h P mem (by simp) fun p hp a ha φ _ => one p hp a ha φ).imp fun _ => And.right⟩
  | zero => exact ⟨Parameter.isBounded_zero _, 1, Parameter.hasEquation_zero⟩
  | add P Q _ _ a b => exact ⟨a.1.add b.1, _, a.2.choose_spec.add b.2.choose_spec a.1 b.1⟩

end FontaineMazurTheory.Automorphy.Parameters
