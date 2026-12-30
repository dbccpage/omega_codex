import Gln.Reciprocity.AllWeights.EtaleCohomology.DelignePurity.WeightDecomposition
import Gln.Motives.WeilConjectures.Dwork.FrobeniusEigenvalues
import Gln.Motives.WeilConjectures.ExponentialSums.Weights
import Gln.Motives.WeilConjectures.Geometry.Jouanolou
import Gln.Motives.WeilConjectures.Geometry.Devissage
import Gln.Motives.WeilConjectures.Cohomology.WeilNumbers

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties

theorem zetaRiemann : ZetaRiemann := by
  intro K _ _ X f d _ _
  have : IsProper (Over.mk f).hom := ‹_›
  have : SmoothOfRelativeDimension d (Over.mk f).hom := ‹_›
  obtain ⟨𝓗, 𝓗', h𝓗⟩ := Weil.exists_frobenius K
  obtain ⟨𝓜⟩ := Weil.nonempty_model (Over.mk f) d
  obtain ⟨M, -, pure, dual, trace⟩ := 𝓜.counts h𝓗 fun _ => h𝓗.weights 0 _
  have size (x) (hx : x ∈ M) : ‖(x.2 : ℂ)‖ = √((Nat.card K : ℝ) ^ x.1.toAdd) := eq_of_div_eq_one (congrFun (pure x hx) (RingHom.id ℂ))
  have int (x) (hx : x ∈ M) : IsIntegral ℤ (x.2 : ℂ) := by
    choose E _ hE using Weil.exists_finrank_eq K
    refine Weil.isIntegral_of_pure pure (n := fun r => (Nat.card (Weil.Points (Over.mk f) (E r)) : ℤ)) (fun r => ?_) hx
    rw [← hE r, trace]
    simp
  have lo (x) (hx : x ∈ M) : 0 ≤ x.1.toAdd := ZetaWeightSorting.weight_nonneg (int x hx) Finite.one_lt_card (size x hx)
  have hi (x) (hx : x ∈ M) : x.1.toAdd ≤ 2 * d := by
    have : x.1.toAdd ≤ d * 2 := by simpa using lo _ (Multiset.mem_of_le dual.ge (Multiset.mem_map_of_mem _ hx))
    omega
  refine ⟨ZetaWeightSorting.part M, fun i a h => ?_, fun i a h => ?_, fun i lt => Multiset.eq_zero_of_forall_notMem fun a h => ?_,
    fun n E _ e card => ?_⟩
  · obtain ⟨x, hx, deg, rfl⟩ := ZetaWeightSorting.mem_part h
    rw [size x hx, deg, zpow_natCast, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← mul_pow,
      Real.mul_self_sqrt (by positivity)]
  · obtain ⟨x, hx, -, rfl⟩ := ZetaWeightSorting.mem_part h
    exact int x hx
  · obtain ⟨x, hx, deg, -⟩ := ZetaWeightSorting.mem_part h
    have := hi x hx
    omega
  · let _ := e.toAlgebra
    have : Finite E := Nat.finite_of_card_ne_zero (card ▸ pow_ne_zero _ Nat.card_pos.ne')
    have rank : Module.finrank K E = n :=
      Nat.pow_right_injective (Finite.one_lt_card (α := K)) (Module.natCard_eq_pow_finrank.symm.trans card)
    have same : Nat.card (Points f (e.comp (RingHom.id K))) = Nat.card (Weil.Points (Over.mk f) E) :=
      Nat.card_congr ⟨fun x => Over.homMk x.1 x.2, fun x => ⟨x.left, Over.w x⟩, fun _ => rfl, fun _ => rfl⟩
    rw [same, ← trace E, rank, ZetaWeightSorting.alternating_part fun x hx => ⟨lo x hx, hi x hx⟩]
    rfl

end ReciprocityAllWeights.EtaleCohomologyOfVarieties
