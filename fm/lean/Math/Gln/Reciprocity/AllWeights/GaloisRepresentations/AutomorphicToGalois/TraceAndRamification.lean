import Mathlib

open Polynomial NumberField IsDedekindDomain

namespace ReciprocityAllWeights.GaloisAwayFromEll

theorem exists_trace_eq {E k : Type} [Field E] [Field k] (j : E →+* k) {r : ℕ} (pos : 0 < r) {M : Matrix (Fin r) (Fin r) k} {P : E[X]}
    (char : M.charpoly = P.map j) (integral : ∀ n, IsIntegral ℤ (P.coeff n)) {c : ℝ} (pure : ∀ e : E →+* ℂ, ∀ α ∈ (P.map e).roots, ‖α‖ = c) :
    ∃ a : E, IsIntegral ℤ a ∧ M.trace = j a ∧ ∀ e : E →+* ℂ, ‖e a‖ ≤ r * c := by
  have : Nonempty (Fin r) := ⟨⟨0, pos⟩⟩
  have monic : P.Monic := monic_of_injective j.injective (char ▸ M.charpoly_monic)
  have degree : P.natDegree = r := by rw [← natDegree_map j, ← char, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  refine ⟨-P.coeff (r - 1), (integral _).neg, by rw [Matrix.trace_eq_neg_charpoly_coeff, char, coeff_map, map_neg, Fintype.card_fin], fun e => ?_⟩
  have splits := IsAlgClosed.splits (P.map e)
  have sum := splits.nextCoeff_eq_neg_sum_roots_of_monic (monic.map e)
  rw [nextCoeff_of_natDegree_pos (by rw [natDegree_map, degree]; exact pos), natDegree_map, degree, coeff_map] at sum
  rw [map_neg, sum, neg_neg]
  refine (norm_multiset_sum_le _).trans_eq ?_
  rw [Multiset.map_congr rfl (pure e), Multiset.map_const', Multiset.sum_replicate, ← splits.natDegree_eq_card_roots, natDegree_map, degree,
    nsmul_eq_mul]

theorem finite_of_notMem {F : Type} [Field F] [NumberField F] {S : Finset (HeightOneSpectrum (𝓞 F))} {Q : Ideal (𝓞 (AlgebraicClosure F)) → Prop}
    (h : ∀ 𝔭 ∉ S, ∀ 𝔓 : Ideal (𝓞 (AlgebraicClosure F)), 𝔓.IsMaximal → 𝔓.LiesOver 𝔭.asIdeal → ¬Q 𝔓) :
    {𝔭 : Ideal (𝓞 F) | ∃ 𝔓 : Ideal (𝓞 (AlgebraicClosure F)), 𝔓.IsMaximal ∧ 𝔓.LiesOver 𝔭 ∧ Q 𝔓}.Finite := by
  refine ((S.finite_toSet.image HeightOneSpectrum.asIdeal).insert ⊥).subset ?_
  rintro 𝔭 ⟨𝔓, max, lies, k⟩
  refine or_iff_not_imp_left.2 fun ne => ⟨⟨𝔭, lies.over ▸ Ideal.comap_isPrime _ 𝔓, ne⟩, by_contra fun no => h _ no 𝔓 max lies k, rfl⟩

end ReciprocityAllWeights.GaloisAwayFromEll
