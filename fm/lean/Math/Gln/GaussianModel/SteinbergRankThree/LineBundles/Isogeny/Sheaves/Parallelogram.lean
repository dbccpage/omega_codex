import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Sheaves.DoubleCounting.SurfaceSections
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Sheaves.DoubleCounting.Splitting
namespace SteinbergRankThree.Isogeny.Sheaf
open GaussianFoundations Lin.Sub Filter
open scoped UpperHalfPlane
variable {K : Lin} [Ranked K] [Scalars K] [Complete K] {ν ι : Type} [Fintype ν] [Fintype ι] {τ : Bool → ℍ} {V : ι → Twist τ ν} {U : Subsheaf K ν ι}

theorem Square.sides_le (h : Algebraic V U) (f s t) :
    2 * degree V U f s + 2 * degree V U f t ≤ degree V U f (s + t) + degree V U f (s - t) := by
  refine le_of_forall_pos_le_add fun ε pos => ?_
  have third : 0 < ε / 3 := by positivity
  have big (a : ι → ℤ) : ∀ᶠ k : ℕ in atTop, ∀ i, a i < k := eventually_all.2 fun i => tendsto_natCast_atTop_atTop.eventually_gt_atTop _
  have four : Tendsto (fun k : ℕ => (4 * k : ℤ)) atTop atTop := tendsto_atTop_mono (by omega) tendsto_natCast_atTop_atTop
  have costs (e : ℤ) := four.eventually (eventually_exists_sectionDimBoundCost h f (s + e • t) third)
  obtain ⟨k, ⟨m, Y, up⟩, ⟨m', Y', down⟩, hs, ht, hk⟩ := ((costs 1).and <| (costs (-1)).and <| (big fun i => -(V i).deg f s).and <|
    (big fun i => -(V i).deg f t).and (big fun i => (V i).deg f (s + (1 : ℤ) • t))).exists
  obtain ⟨C, low⟩ := lower h (fun i => neg_lt_iff_pos_add'.1 (hs i)) (fun i => neg_lt_iff_pos_add'.1 (ht i)) (Fin m ⊕ Fin m')
  obtain ⟨p, low, large⟩ := (low.and ((tendsto_natCast_atTop_atTop.atTop_mul_const third).eventually_gt_atTop
    (2 * k * (4 * k * rk U + degree V U f (s - t) + ε / 3) - C))).exists
  obtain ⟨y, z, ap, up⟩ := upper hk (up.mono fun _ c => SectionDimBoundCost.of_comp (Y := Sum.elim Y Y') Sum.inl c)
    (down.mono fun _ c => SectionDimBoundCost.of_comp (Y := Sum.elim Y Y') Sum.inr c) p
  obtain ⟨x, up, S, hS, on, grid, d⟩ := (up.and (low (Sum.elim (Sum.elim Y Y') y) z ap)).exists
  have := up S hS on grid
  simp only [one_smul, neg_smul, ← sub_eq_add_neg] at this; push_cast at this
  exact (lt_of_mul_lt_mul_left (by linarith) p.cast_nonneg).le

theorem Algebraic.parallelogram (h : Algebraic V U) (f s t) :
    degree V U f (s + t) + degree V U f (s - t) = 2 * degree V U f s + 2 * degree V U f t := by
  have twice (s : ν → ℤ) := Square.degree_smul_le h f s two_ne_zero
  have := Square.sides_le h f (s + t) (s - t)
  simp only [Nat.cast_ofNat, two_smul, add_add_sub_cancel, add_sub_sub_cancel] at twice this
  linarith [Square.sides_le h f s t, twice s, twice t]
