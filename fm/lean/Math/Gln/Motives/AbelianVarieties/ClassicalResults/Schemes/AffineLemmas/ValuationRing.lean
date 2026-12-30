import Gln.Motives.AbelianVarieties.ClassicalResults.Curves.InAbelianSchemes.Statements

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Cv
open ShtukaTheory.Abelian Polynomial

theorem isAlgClosed_residueField (O K : Type) [CommRing O] [IsDomain O] [IsLocalRing O] [IsIntegrallyClosed O] [Field K]
    [IsAlgClosed K] [Algebra O K] [IsFractionRing O K] : IsAlgClosed (IsLocalRing.ResidueField O) := by
  refine IsAlgClosed.of_exists_root _ fun P hP hi => ?_
  obtain ⟨Q, rfl, hd, hQ⟩ := lifts_and_natDegree_eq_and_monic
    (f := IsLocalRing.residue O) ((mem_lifts P).2 (map_surjective _ IsLocalRing.residue_surjective P)) hP
  have h0 : Q.degree ≠ 0 := by
    have := hi.natDegree_pos
    rw [← hd] at this
    exact (natDegree_pos_iff_degree_pos.1 this).ne'
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_aeval_eq_zero_of_injective K (IsFractionRing.injective O K) Q h0
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (R := O) (x := x) ⟨Q, hQ, hx⟩
  refine ⟨IsLocalRing.residue O y, ?_⟩
  have : Q.eval y = 0 := IsFractionRing.injective O K (by rw [map_zero, ← hx, aeval_algebraMap_apply, coe_aeval_eq_eval])
  rw [eval_map, eval₂_at_apply, this, map_zero]

theorem isUnit_integers_iff {v : AbsoluteValue Qbar ℝ} (u : IsNonarchimedean v) (a : integers v) : IsUnit a ↔ ¬ v a < 1 := by
  constructor
  · intro hu h
    obtain ⟨b, hb⟩ := hu.exists_right_inv
    have h1 : v a * v b = 1 := by
      rw [← map_mul]
      have : (a : Qbar) * b = 1 := congrArg Subtype.val hb
      rw [this, map_one]
    have h2 : v b ≤ 1 := (mem_integers u).1 b.2
    have h3 := v.nonneg (a : Qbar)
    nlinarith
  · intro hc
    have h1 : 1 ≤ v a := not_lt.1 hc
    have h0 : (a : Qbar) ≠ 0 := by
      intro h0
      rw [h0, map_zero] at h1
      exact absurd h1 (by norm_num)
    have hi : (a : Qbar)⁻¹ ∈ integers v := by
      rw [mem_integers u, map_inv₀]
      exact inv_le_one_of_one_le₀ h1
    exact IsUnit.of_mul_eq_one ⟨_, hi⟩ (Subtype.ext (mul_inv_cancel₀ h0))

theorem lValuation_of : LValuation := by
  intro p v hp
  have u := hp.ultra
  let O : ValuationSubring Qbar := ⟨integers v, fun a => by
    rcases le_total (v a) 1 with h | h
    · exact Or.inl ((mem_integers u).2 h)
    · refine Or.inr ((mem_integers u).2 ?_)
      rw [map_inv₀]
      exact inv_le_one_of_one_le₀ h⟩
  have h1 : ValuationRing (integers v) := inferInstanceAs (ValuationRing O)
  have h2 : IsFractionRing (integers v) Qbar := inferInstanceAs (IsFractionRing O Qbar)
  have hm (a : integers v) : IsLocalRing.residue _ a = 0 ↔ v a < 1 := by
    rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_integers_iff u, not_not]
  refine ⟨h1, h2, fun N hN => ?_, _, _, isAlgClosed_residueField (integers v) Qbar, IsLocalRing.residue _,
    IsLocalRing.residue_surjective, inferInstance, hm⟩
  have : CharP (IsLocalRing.ResidueField (integers v)) p := by
    rw [CharP.charP_iff_prime_eq_zero hp.prime, ← map_natCast (IsLocalRing.residue (integers v)), hm]
    have : ((p : integers v) : Qbar) = p := map_natCast (integers v).subtype p
    rw [this, hp.apply_eq]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.prime.one_lt)
  rw [isUnit_integers_iff u, ← hm, map_natCast, CharP.cast_eq_zero_iff _ p]
  exact hN

end AbelianMotives.ClassicalResults₂.Cv
