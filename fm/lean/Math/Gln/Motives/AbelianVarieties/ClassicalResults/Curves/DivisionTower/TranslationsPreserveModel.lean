import Gln.Motives.AbelianVarieties.ClassicalResults.Curves.DivisionTower.Defs
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Curves.Radius.GaussNorm

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Curves
open ShtukaTheory.Abelian ShtukaTheory.Abelian.Radius ShtukaTheory.Abelian.Tower Polynomial

variable (ℓ : ℕ) [Fact ℓ.Prime] (g r : ℕ)

theorem lDeckMem : LDeckMem ℓ g r := by
  rintro T d δ G v j u span ⟨n, e, he⟩ a f hf
  have o : Ok v 1 := ⟨u, one_pos⟩
  have bd (i : Fin n) : ∃ M : ℝ, ∀ m, nm v 1 (T.taylor (T.deck a (e i))) m ≤ M := by
    obtain ⟨c, ne, mem⟩ := span _ (G.deck_mem a ((mem_model u).1 (e i).2).1)
    refine ⟨(v c)⁻¹, fun m => ?_⟩
    have := ((mem_model u).1 mem).2 m
    rw [map_smul, map_smul, smul_eq_mul, map_mul] at this
    rw [nm, one_pow, mul_one, ← one_div, le_div_iff₀ (v.pos ne), mul_comm]
    exact this
  choose M hM using bd
  obtain ⟨M₀, le⟩ := Finite.exists_le M
  have all (h) (hh : h ∈ T.model v j) (m) : nm v 1 (T.taylor (T.deck a h)) m ≤ max M₀ 0 := by
    obtain ⟨P, rfl⟩ := he h hh
    rw [map_sum, map_sum]
    refine o.sum (le_max_right _ _) fun i _ => ?_
    rw [← aeval_map_algebraMap Qbar, map_mul, G.deck_aeval, map_mul, G.taylor_aeval]
    refine o.mul fun k l _ => (mul_le_of_le_one_left (o.nonneg _ _) ?_).trans ((hM i l).trans (le_max_of_le_left (le i)))
    rw [nm, one_pow, mul_one, coeff_coe, coeff_map]
    exact (mem_integers u).1 ((P i).coeff k).2
  let F : o.bounded := ⟨T.taylor (T.deck a f), _, all f hf⟩
  have one : o.gauss F ≤ 1 := by
    by_contra! lt
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (max M₀ 0) lt
    refine hk.not_ge ?_
    rw [← map_pow]
    refine o.gauss_le fun m => ?_
    have := all _ (pow_mem hf k) m
    rwa [map_pow, map_pow] at this
  refine (mem_model u).2 ⟨G.deck_mem a ((mem_model u).1 hf).1, fun m => ?_⟩
  have := (o.le_gauss F m).trans one
  rwa [nm, one_pow, mul_one] at this

end AbelianMotives.ClassicalResults₂.Curves
