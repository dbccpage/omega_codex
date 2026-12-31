import Gln.Results.AllFields.ProperMotives.SubquotientCharpoly
import Gln.Results.Clauses.PadicHodgeTheory.HodgeNumbers.Main
import Gln.Results.Clauses.Motives.Projectors.PureFrobeniusSystem

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField AlgebraicGeometry Filter Polynomial ReciprocityAllWeights.EtaleCohomologyOfVarieties
open ReciprocityAllWeights.LocalGlobalCompatibility (HasWeights)

namespace MainClauses.ArithmeticGeometry.FiniteType.HodgeTate

theorem roots_dual {P : ℤ[X]} {q j : ℕ} (ne : q ≠ 0) (d : ℕ) (pure : ∀ α ∈ P.aroots ℂ, ‖α‖ = (q : ℝ) ^ ((j : ℝ) / 2)) :
    (P.aroots ℂ).map ((q : ℂ) ^ (d - j : ℤ) * ·) = (P.aroots ℂ).map ((q : ℂ) ^ d / ·) := by
  have real : (P.aroots ℂ).map (starRingEnd ℂ) = P.aroots ℂ := by
    rw [aroots_def, ← (IsAlgClosed.splits _).roots_map, Polynomial.map_map, RingHom.ext_int ((starRingEnd ℂ).comp _) (algebraMap ℤ ℂ)]
  have ne' : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 ne
  refine (congrArg _ real.symm).trans ((Multiset.map_map ..).trans (Multiset.map_congr rfl fun α mem => ?_))
  have sq : α * starRingEnd ℂ α = (q : ℂ) ^ j := by
    rw [Complex.mul_conj', pure α mem, ← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul q.cast_nonneg]
    simp
  rw [Function.comp_apply, eq_div_iff (left_ne_zero_of_mul (sq.trans_ne (pow_ne_zero _ ne'))), mul_assoc, mul_comm _ α, sq, zpow_sub₀ ne', zpow_natCast, zpow_natCast,
    div_mul_cancel₀ _ (pow_ne_zero _ ne')]

variable {k : CharactersWithLocalConditions.Fld} [NumberField k] {X : Scheme.{0}} {f : X ⟶ Spec (.of k)} {d ℓ r s i j : ℕ} [prime : Fact ℓ.Prime]
  {R : PureGeometricRepresentations.Rep k ℓ r} {S : PureGeometricRepresentations.Rep k ℓ s} {e : CharactersWithLocalConditions.Qb →+* PadicAlgCl ℓ} {a b : Multiset ℤ}

theorem range (var : IsVariety d f) (coh : IsCohomology f i R) (e) : ∃ a, HasWeights R e a ∧ ∀ p ∈ a, 0 ≤ p ∧ p ≤ i := by
  obtain ⟨⟨N, u, closed, eq⟩, all⟩ := hodgeTate.2 k X f d var
  refine ⟨_, ((((all N u closed eq i).2 ℓ).2.2.2 r R coh).weights e (Classical.arbitrary _) _).2 rfl, fun p mem => ?_⟩
  obtain ⟨n, lt, mem⟩ := Multiset.mem_sum.1 mem
  have := Finset.mem_range.1 lt
  have := Multiset.eq_of_mem_replicate mem
  omega

theorem weights_dual (var : IsVariety d f) (sum : j + i = 2 * d) (x : IsCohomology f i R) (y : IsCohomology f j S) (ha : HasWeights R e a) (hb : HasWeights S e b) :
    a = b.map (· + (d - j : ℤ)) := by
  obtain ⟨c⟩ := Etale.nonempty_equiv k
  obtain ⟨σ⟩ := Etale.nonempty_ringEquiv ℓ
  obtain ⟨_, P, weil⟩ := Etale.weilConjectures k X f d var
  have etale := pureMotives.2.2.2.2.1 k c X f d var ℓ σ
  obtain ⟨A, -, sat, exact, -⟩ := ((etale i).2 r R x).2.1.form
  obtain ⟨⟨T, tw⟩, sub⟩ := ((etale j).2 s S y).2.2 (d - j)
  obtain ⟨B, -, -, exact', one⟩ := (sub T tw s T Complete.Sub.refl).2.form
  obtain ⟨unr, pol⟩ := (Projector.matches_iff c).1 sat
  obtain rfl : A = B := one A (.inl ((Projector.matches_iff c).2 ⟨unr, by
    filter_upwards [pol, weil.good, GoodReductionPurity.eventually_away k prime.out.ne_zero] with v pol good away g frob
    rw [← pol g frob]
    obtain ⟨𝔓, max, lies, acts⟩ := frob
    have ne : Ideal.absNorm v.asIdeal ≠ 0 := mt Ideal.absNorm_eq_zero_iff.1 v.ne_bot
    refine ((IsAlgClosed.splits _).eq_prod_roots_of_monic ((Matrix.charpoly_monic _).map _)).trans
      (.trans ?_ ((IsAlgClosed.splits _).eq_prod_roots_of_monic ((Matrix.charpoly_monic _).map _)).symm)
    rw [tw, PureGeometricRepresentations.kappa_frobenius away max lies acts, ReciprocityAllWeights.GaloisConjugates.roots_charpoly_smul _ _ (zpow_ne_zero _ (Nat.cast_ne_zero.2 ne)),
      ((weil.independent ℓ i r R x).2.2 v good away 𝔓 max lies).2 g acts, ((weil.independent ℓ j s S y).2.2 v good away 𝔓 max lies).2 g acts,
      Etale.roots_map, Etale.roots_map, map_zpow₀, map_natCast, weil.dual j i v good sum, roots_dual ne d (weil.pure j v good)]⟩))
  exact Multiset.map_injective (neg_injective.comp Int.cast_injective) ((Hodge.inf_eq exact ha).symm.trans (Hodge.inf_eq exact' (tw.hasWeights hb)))

theorem sharp_range (var : IsVariety d f) (coh : IsCohomology f i R) (e) : ∃ a, HasWeights R e a ∧ ∀ p ∈ a, max 0 (i - d : ℤ) ≤ p ∧ p ≤ min (i : ℤ) d := by
  obtain ⟨a, ha, le⟩ := range var coh e
  refine ⟨a, ha, fun p mem => ?_⟩
  obtain ⟨n, P, weil⟩ := Etale.weilConjectures k X f d var
  rcases le_or_gt i (2 * d) with hi | hi
  · obtain ⟨S, y⟩ := weil.cohomology ℓ (2 * d - i)
    obtain ⟨b, hb, le'⟩ := range var y e
    have := le p mem
    rw [weights_dual var (Nat.sub_add_cancel hi) coh y ha hb] at mem
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 mem
    have := le' q hq
    omega
  · obtain rfl := Multiset.card_eq_zero.1 ((Hodge.card_weights ha).trans ((weil.independent ℓ i r R coh).1.trans (weil.above i hi)))
    exact absurd mem (Multiset.notMem_zero p)

end MainClauses.ArithmeticGeometry.FiniteType.HodgeTate
