import Gln.Motives.WeilConjectures.Classical.LangWeil
import Gln.Motives.WeilConjectures.Cohomology.Multiplicity
import Gln.Motives.WeilConjectures.Basic

open AlgebraicGeometry Asymptotics CategoryTheory Filter Multiset

universe u
namespace Weil

variable {M : Multiset (Multiplicative ℤ × ℂˣ)} {F : Type u} [Field F] [Finite F] {d : ℕ}
  (pure : ∀ x ∈ M, relativeSize F x = 1)
include pure

section
variable {n : ℕ → ℤ} (eq : ∀ r, tr M (r + 1) = n r)
include eq

theorem isIntegral_of_pure {x} (hx : x ∈ M) : IsIntegral ℤ x.2.1 := by
  classical
  obtain ⟨P, hP⟩ := exists_pow_eq_sum (tr_eq_sum_count subset_rfl) (injOn_of_pure pure)
    (mem_toFinset.2 hx) (by simp [hx, zpow_ne_zero]) (by simp)
  suffices le : (Algebra.adjoin ℤ {x.2.1}).toSubmodule ≤ .span ℤ (P.support.image P.coeff) from
    isIntegral_of_submodule_noetherian _ (isNoetherian_of_le le) _
      (Algebra.self_mem_adjoin_singleton ℤ _)
  rw [Algebra.adjoin_eq_span, Submodule.span_le, ← Submonoid.powers_eq_closure, Finset.coe_image]
  rintro _ ⟨r, rfl⟩
  exact (Submodule.mem_span_image_finset_iff_exists_fun' ℤ).2
    ⟨(n <| r + ·), by simp [hP r, eq, mul_comm (P.coeff _)]⟩

theorem eq_map_conjugate (φ : ℂ →+* ℂ) : M = M.map (.map id (Units.map φ)) := by
  refine eq_of_pure pure (forall_mem_map_iff.2 fun x hx ↦ funext fun ι ↦
    congrFun (pure x hx) (ι.comp φ)) fun r ↦ ?_
  rw [eq, ← map_intCast φ, ← eq]
  simp [tr, map_multiset_sum, Function.comp_def]

end

theorem numbers {X : Over (Spec (.of F))} [SmoothOfRelativeDimension d X.hom]
    [GeometricallyIrreducible X.hom] [QuasiCompact X.hom]
    (trace : ∀ (E : Type u) [Field E] [Algebra F E] [Finite E],
      tr M (Module.finrank F E) = Nat.card (Points X E))
    (self_dual : M = M.map (lefschetz ℂ F ^ d / ·)) :
    Numbers X d fun i ↦ (M.filter (deg(·) = i)).map fun x ↦ x.2 := by
  choose E _ hE using exists_finrank_eq F
  have points (r : ℕ) : tr M (r + 1) = Nat.card (Points X (E r)) := hE r ▸ trace _
  have card (r : ℕ) : Fintype.card (E r) = Nat.card F ^ (r + 1) := by
    simp [← hE r, ← Module.natCard_eq_pow_finrank]
  have langWeil := isEquivalent_card_points d (funext hE ▸ tendsto_add_atTop_nat 1) X
  have main : (tr M - tr {lefschetz ℂ F ^ d}) =o[atTop] (√(Nat.card F ^ (2 * d : ℤ)) ^ ·) := by
    rw [← map_add_atTop_eq_nat 1]
    simpa [← points, tr, card, zpow_mul', pow_right_comm] using!
      Complex.isLittleO_ofReal_left.2 langWeil
  have top : M.filter (2 * d ≤ deg(·)) = {lefschetz ℂ F ^ d} := ext' fun x ↦ by
    rw [count_filter]
    split_ifs with le
    ·
      refine count_eq_of_pure pure (by simp)
        (main.trans_isBigO (isBigO_pow_pow_of_le_left (by simp) ?_))
      grw [le]
      simp [Nat.succ_le_iff]
    ·
      exact (count_eq_zero.2 fun mem ↦ le (by simp [mem_singleton.1 mem, mul_comm])).symm
  have le (x) (hx : x ∈ M) : deg(x) ≤ 2 * d := le_of_not_gt fun lt ↦ by
    simp [mem_singleton.1 (top ▸ mem_filter_of_mem hx lt.le), mul_comm] at lt
  refine ⟨?_, fun i hi ↦ ⟨?_, fun φ ↦ ?_, forall_mem_map_iff.2 fun x hx ↦ ?_⟩, fun E _ _ _ ↦ ?_⟩
  ·
    rw [filter_congr fun x hx ↦ (le x hx).ge_iff_eq'] at top
    rw [self_dual]
    simp [filter_map, mul_comm (d : ℤ), sub_eq_zero, top, -toAdd_eq_zero]
  ·
    conv_lhs => rw [self_dual]
    simp [filter_map, mul_comm (d : ℤ), Function.comp_def, hi]
  ·
    conv_rhs => rw [eq_map_conjugate pure points φ]
    simp [filter_map, Function.comp_def]
  ·
    rw [Multiset.mem_filter] at hx
    exact ⟨isIntegral_of_pure pure points hx.1, by simpa [hx] using norm_eq_of_pure (pure x hx.1)⟩
  ·
    have : Finite E := Module.finite_of_finite F
    simp only [← trace, tr, AddMonoidHom.mk'_apply, Multiset.map_map, Finset.sum_multiset_map_count,
      toFinset_filter, Finset.sum_filter, Finset.mul_sum]
    rw [Finset.sum_comm]
    congr! with x hx
    rw [mem_toFinset] at hx
    have nonneg : 0 ≤ deg(x) := by
      simpa [mul_comm] using le _ (mem_of_le self_dual.ge (mem_map_of_mem _ hx))
    lift deg(x) to ℕ using nonneg with i eq
    simp [← eq, mul_left_comm, (by grind : i ≤ 2 * d)]

end Weil
