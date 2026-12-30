import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.TestIdeals.LatticeSaturation
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.TestIdeals.Numbers.Positivity

noncomputable section
namespace SteinbergRankThree.Bundles
open GaussianFoundations Maass RankTwoForms Half Lam Finset
open scoped Pointwise FinsetFamily Classical

variable [Datum] [TatePeriod] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {T₀ : Framing K} {I : Finset (Curve T₀.source.sites)}
  (f : RealForm) (τ : Twist K) [τ.Sound]

@[irreducible] def testNumber (I : Finset (Curve T₀.source.sites)) : K.Sub Unit → ℝ :=
  Function.extend (fun x : Σ D : Grove T₀ I, Finset (Finset D.κ) => x.1.test x.2) (fun x => x.1.number f τ x.2) 0

theorem Grove.testNumber_eq (D : Grove T₀ I) (𝔉) : testNumber f τ I (D.test 𝔉) = D.number f τ 𝔉 := by
  rw [testNumber]
  refine Function.FactorsThrough.extend_apply (f := fun x : Σ D : Grove T₀ I, Finset (Finset D.κ) => x.1.test x.2) (fun ⟨D, 𝔉⟩ ⟨E, 𝔊⟩ e => ?_) _ ⟨D, 𝔉⟩
  obtain ⟨Z, d⟩ := τ.exists_stage I (D.T.source.countable.union E.T.source.countable)
  rw [Set.disjoint_union_right] at d
  rw [D.number_eq f d.1, E.number_eq f d.2]; exact Grove.rank_eq d.1 d.2 e _

variable (T₀) {τ}

@[reducible] def curveTestSystem (deg : τ.HasDegree) : Tests K where
  B := T₀.source.sites
  countable := T₀.source.countable
  nonempty := T₀.sites_nonempty
  V := Curve.space
  V_smul := Curve.space_smul
  Pair := IsPair T₀
  ν := testNumber f τ
  apart := fun ⟨D, _⟩ => D.apart
  le := by rintro I _ ⟨D, 𝔉, -, rfl, -⟩; exact (D.woods.test_le ..).trans_eq D.space_eq
  parts := by
    rintro I _ _ ⟨D, 𝔉, 𝔊, rfl, rfl⟩
    have h (𝔉) : IsPair T₀ I (D.test 𝔉) (D.test 𝔉) := ⟨D, _, _, rfl, rfl⟩
    simp [← D.wide.test_sups, ← ThickGraphForest.test_union, h]
  frames h := ⟨.bare h, _, _, Grove.test_top _, Grove.test_top _⟩
  pos h := by rw [← (Grove.bare h).test_top, Grove.testNumber_eq]; exact Grove.number_bare_pos f deg h
  copy := by
    rintro I _ _ g ⟨D, 𝔉, 𝔊, rfl, rfl⟩
    simp only [← D.test_copy g rfl]
    exact ⟨⟨_, _, _, rfl, rfl⟩, by rw [Grove.testNumber_eq, Grove.testNumber_eq, D.number_copy]⟩
  mul := by
    rintro I J _ _ _ S ⟨D₀, _, _, rfl, rfl⟩ ⟨E₀, _, -, rfl, -⟩ i j p q x
    obtain ⟨D, E, d, h, k⟩ := D₀.exists_apart E₀ i j
    obtain ⟨⟨𝔉, p⟩, ⟨𝔊, q⟩, 𝔛, x⟩ := And.intro (h _ p) (And.intro (h _ q) (k _ x))
    rw [inf_comm _ (I.inf _)]
    simp only [← p, ← q, ← x, ← D.test_top, ← E.test_top, ← D.test_union E d]
    exact ⟨⟨_, _, _, rfl, rfl⟩, ⟨_, _, _, rfl, rfl⟩, by rw [Grove.testNumber_eq, Grove.testNumber_eq, Grove.testNumber_eq, D.number_union]⟩

end SteinbergRankThree.Bundles
