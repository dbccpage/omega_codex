import Gln.Motives.AbelianVarieties.ClassicalResults.Curves.InAbelianSchemes.Statements
import Gln.Motives.AbelianVarieties.ClassicalResults.Schemes.AffineLemmas.EmbeddingSumsRing
import Gln.Motives.AbelianVarieties.ClassicalResults.Schemes.AffineLemmas.FormalFunctionsAlongLine

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Cv
open MvPolynomial
open scoped LaurentSeries

theorem lConn_of : LinePreimageConnected := by
  intro K A L _ _ _ _ _ x D b hfin hD hb e he
  classical
  let : Algebra (MvPolynomial (Option L) K) A := (aeval (R := K) x).toRingHom.toAlgebra
  have hA (p : MvPolynomial (Option L) K) : algebraMap _ A p = aeval x p := rfl
  have : Module.Finite (MvPolynomial (Option L) K) A := hfin
  let : Algebra (MvPolynomial (Option L) K) (MvPowerSeries L K⸨X⸩) := (atInfinity K L).toAlgebra
  have hW (p : MvPolynomial (Option L) K) : algebraMap _ (MvPowerSeries L K⸨X⸩) p = atInfinity K L p := rfl
  have hcomm (i) : (b i).comp (aeval (R := K) x).toRingHom = atInfinity K L := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) fun o => ?_
    · rw [atInfinity_C, ← hb.const i]
      exact congrArg (b i) (aeval_C x c)
    · refine (congrArg (b i) (aeval_X (R := K) x o)).trans ?_
      cases o with
      | none => rw [atInfinity_none, hb.t]
      | some l => rw [atInfinity_some, hb.u]
  have hc (i p) : b i (aeval x p) = atInfinity K L p := RingHom.congr_fun (hcomm i) p
  have : IsDomain (MvPowerSeries L K⸨X⸩) := NoZeroDivisors.to_isDomain _
  have : FaithfulSMul (MvPolynomial (Option L) K) (MvPowerSeries L K⸨X⸩) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 atInfinity_injective
  have : FaithfulSMul (MvPolynomial (Option L) K) A :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 fun p q h => atInfinity_injective (by
      rw [← hc ⟨0, hD⟩, ← hc ⟨0, hD⟩, ← hA, ← hA, h])
  let β (i) : A →ₐ[MvPolynomial (Option L) K] MvPowerSeries L K⸨X⸩ := ⟨b i, hc i⟩
  have hrank : Module.finrank (MvPolynomial (Option L) K) A ≤ D := by
    by_contra h
    obtain ⟨u, hu⟩ := exists_linearIndependent_of_le_finrank (Nat.succ_le_of_lt (not_le.1 h))
    obtain ⟨P, hP, h0⟩ := hb.rank u
    exact hP (funext (Fintype.linearIndependent_iff.1 hu P h0))
  have hfull := fullSystem β (fun i j h => hb.inj (RingHom.ext (AlgHom.congr_fun h))) hrank
  have hβ (i a) : β i a = b i a := rfl
  set J := Ideal.span (Set.range (x ∘ some)) with hJ
  have hunit (a : A) (ha : ∀ i, MvPowerSeries.constantCoeff (b i a) = 1) (y : A) (hy : a * y ∈ J) : y ∈ J := by
    obtain ⟨p, hp, c, hpc⟩ := hfull.dvd a (Submonoid.comap (MvPowerSeries.constantCoeff (σ := L) (R := K⸨X⸩)) ⊥)
      fun i => Submonoid.mem_bot.2 (ha i)
    have hp1 : MvPowerSeries.constantCoeff (atInfinity K L p) = 1 := Submonoid.mem_bot.1 hp
    have h1 := mem_span_of_constantCoeff (p - 1) (by rw [map_sub, map_sub, hp1, map_one, map_one, sub_self])
    have h2 : aeval x (p - 1) ∈ J := by
      refine (Ideal.span_le.2 ?_ : _ ≤ J.comap (aeval (R := K) x)) h1
      rintro _ ⟨_, ⟨l, rfl⟩, rfl⟩
      exact Ideal.mem_comap.2 (Ideal.subset_span ⟨l, (aeval_X (R := K) x (some l)).symm⟩)
    rw [map_sub, map_one, ← hA, hpc] at h2
    have : y = c * (a * y) - y * (a * c - 1) := by ring
    rw [this]
    exact J.sub_mem (J.mul_mem_left _ hy) (J.mul_mem_left _ h2)
  have h01 (i) (h : MvPowerSeries.constantCoeff (b i e) ≠ 1) : MvPowerSeries.constantCoeff (b i e) = 0 := by
    have : J ≤ RingHom.ker (MvPowerSeries.constantCoeff.comp (b i)) := Ideal.span_le.2 (by
      rintro _ ⟨l, rfl⟩
      change MvPowerSeries.constantCoeff (b i (x (some l))) = 0
      rw [hb.u, map_mul, MvPowerSeries.constantCoeff_X, mul_zero])
    have h3 : MvPowerSeries.constantCoeff (b i (e * e - e)) = 0 := this he
    rw [map_sub, map_mul, map_sub, map_mul, ← mul_sub_one, mul_eq_zero, sub_eq_zero] at h3
    exact h3.resolve_right h
  have hpart := hfull.part (Finset.univ.filter fun i => MvPowerSeries.constantCoeff (b i e) = 1) fun f => by
    choose k hk using fun i => hb.bounded i f
    obtain ⟨k₀, hk₀⟩ := (Set.finite_range k).bddBelow
    refine exists_atInfinity_eq _ k₀ (fun m j hj => ?_) fun m => ?_
    · rw [map_sum, HahnSeries.coeff_sum]
      exact Finset.sum_eq_zero fun i _ => hk i m j (hj.trans_le (hk₀ ⟨i, rfl⟩))
    · obtain ⟨p, hp⟩ := hfull.sum ((1 - (1 - e ^ (m.degree + 1)) ^ (m.degree + 1)) * f)
      refine ⟨p, ?_⟩
      rw [← hW, hp, Finset.sum_filter, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hβ, map_mul, map_sub, map_one, map_pow]
      split_ifs with h
      · rw [sub_mul, one_mul, map_sub, sub_eq_self]
        exact coeff_eq_zero_of_pow_dvd (by rw [map_sub, map_one, map_pow, h, one_pow, sub_self]) m (dvd_mul_right _ _)
      · rw [map_zero]
        refine coeff_eq_zero_of_pow_dvd (h01 i h) m (Dvd.dvd.mul_right ?_ _)
        simpa using one_sub_dvd_one_sub_pow (1 - b i e ^ (m.degree + 1)) (m.degree + 1)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hpart
  refine hpart.imp (fun h => hunit (1 - e) (fun i => ?_) e ?_) fun h => hunit e h _ ?_
  · rw [map_sub, map_one, map_sub, map_one, h01 i (h i), sub_zero]
  · have : (1 - e) * e = -(e * e - e) := by ring
    rw [this]
    exact J.neg_mem he
  · rwa [mul_sub_one]

end AbelianMotives.ClassicalResults₂.Cv
