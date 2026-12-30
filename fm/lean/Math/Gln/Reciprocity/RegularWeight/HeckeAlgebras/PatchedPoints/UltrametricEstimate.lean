import Gln.Reciprocity.RegularWeight.HeckeAlgebras.PatchedPoints.PointValues
section

open Filter
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)

noncomputable section
namespace Classicality
namespace IntegerRingBallCover

theorem ultrametric_estimate_add_mul {l : ℕ} [Fact l.Prime] {T : Type} [CommRing T] (K : ℕ) (xn : T → Ql l) (h : ApH K xn)
    (u v w : T) (a s t : Ql l) (hu : ‖xn u - a‖ ≤ ‖(l : Ql l)‖ ^ K) (hv : ‖xn v - s‖ ≤ ‖(l : Ql l)‖ ^ K)
    (hs : ‖s‖ ≤ ‖(l : Ql l)‖ ^ K) (ht : ‖t‖ ≤ 1) :
    ‖xn (u + v * w) - (a + s * t)‖ ≤ ‖(l : Ql l)‖ ^ K := by
  obtain ⟨h1, -, h3⟩ := h
  have hε : (0 : ℝ) ≤ ‖(l : Ql l)‖ ^ K := by positivity
  have e : xn (u + v * w) - (a + s * t) = (xn (u + v * w) - (xn u + xn (v * w))) + (xn u - a)
      + (xn (v * w) - xn v * xn w) + (xn v - s) * xn w + s * (xn w - t) := by ring
  have hw : ‖xn w - t‖ ≤ 1 := by
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h1 w) (by rwa [norm_neg]))
  have q1 := (h3 u (v * w)).1
  have q3 := (h3 v w).2
  have q4 : ‖(xn v - s) * xn w‖ ≤ ‖(l : Ql l)‖ ^ K := by
    rw [norm_mul]; nlinarith [h1 w, norm_nonneg (xn v - s), norm_nonneg (xn w)]
  have q5 : ‖s * (xn w - t)‖ ≤ ‖(l : Ql l)‖ ^ K := by
    rw [norm_mul]; nlinarith [norm_nonneg s, norm_nonneg (xn w - t)]
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ q5)
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ q4)
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ q3)
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le q1 hu)

theorem mem_integers_iff_mem_and_norm_le_one₂ {l : ℕ} [Fact l.Prime] (E : Cf l) (z : Ql l) : z ∈ OE E ↔ z ∈ E ∧ ‖z‖ ≤ 1 := by
  show z ∈ E.toSubring ⊓ (Ol l).toSubring ↔ _
  rw [Subring.mem_inf]
  apply and_congr Iff.rfl
  show z ∈ (Valued.v : Valuation (Ql l) NNReal).valuationSubring ↔ _
  rw [Valuation.mem_valuationSubring_iff, PadicAlgCl.valuation_def]
  exact ⟨fun h => by exact_mod_cast h, fun h => by exact_mod_cast h⟩

theorem exists_finite_ball_cover_integers {l : ℕ} [Fact l.Prime] (E : Cf l) (hE : FiniteDimensional ℚ_[l] E) (K : ℕ) :
    ∃ S : Set (Ql l), S.Finite ∧ S ⊆ OE E ∧ ∀ c ∈ OE E, ∃ a ∈ S, ‖c - a‖ ≤ ‖(l : Ql l)‖ ^ K := by
  let M : Submodule ℚ_[l] (Ql l) := E.toSubalgebra.toSubmodule
  have : FiniteDimensional ℚ_[l] M := hE
  have : ProperSpace M := FiniteDimensional.proper ℚ_[l] M
  have hε : 0 < ‖(l : Ql l)‖ ^ K :=
    pow_pos (norm_pos_iff.2 (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)) K
  obtain ⟨t, hts, htf, hcov⟩ := finite_cover_balls_of_compact (isCompact_closedBall (0 : M) 1) hε
  refine ⟨Subtype.val '' t, htf.image _, ?_, ?_⟩
  · rintro _ ⟨m, hm, rfl⟩
    rw [SetLike.mem_coe, mem_integers_iff_mem_and_norm_le_one₂]
    have := hts hm
    rw [mem_closedBall_zero_iff] at this
    exact ⟨m.2, this⟩
  · intro c hc
    rw [mem_integers_iff_mem_and_norm_le_one₂] at hc
    have hcM : (⟨c, hc.1⟩ : M) ∈ Metric.closedBall (0 : M) 1 := by
      rw [mem_closedBall_zero_iff]; exact hc.2
    obtain ⟨m, hm, hcm⟩ := Set.mem_iUnion₂.1 (hcov hcM)
    refine ⟨m, ⟨m, hm, rfl⟩, ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hcm
    exact hcm.le

theorem exists_eq_add_pow_mul_of_norm_sub_le {l : ℕ} [Fact l.Prime] (E : Cf l) (K : ℕ) {c a : Ql l} (hc : c ∈ OE E) (ha : a ∈ OE E)
    (h : ‖c - a‖ ≤ ‖(l : Ql l)‖ ^ K) : ∃ t ∈ OE E, c = a + (l : Ql l) ^ K * t := by
  have hl : (l : Ql l) ^ K ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)
  have hε : 0 < ‖(l : Ql l)‖ ^ K := by rw [← norm_pow]; exact norm_pos_iff.2 hl
  rw [mem_integers_iff_mem_and_norm_le_one₂] at hc ha
  refine ⟨(c - a) / (l : Ql l) ^ K, ?_, ?_⟩
  · rw [mem_integers_iff_mem_and_norm_le_one₂]
    refine ⟨div_mem (sub_mem hc.1 ha.1) (pow_mem (natCast_mem E l) K), ?_⟩
    rw [norm_div, norm_pow]
    exact (div_le_one hε).2 h
  · field_simp
    ring

end IntegerRingBallCover
end Classicality
end
end
section

open Filter
open AutomorphyLiftingStatement (Ql)
open LocalLiftingRing (Cf OE)

noncomputable section
namespace Classicality
namespace CoefficientApproximation

theorem uniformApproximationOnConstants_holds : UniformApproximationOnConstants := by
  intro l _ E R _ U f y x K hE hy hA hb
  obtain ⟨S, hSf, hSO, hcov⟩ := IntegerRingBallCover.exists_finite_ball_cover_integers E hE K
  have hS : ∀ᶠ n in (U : Filter ℕ), ∀ a ∈ S, ∀ ha : a ∈ OE E,
      ‖x n (f ⟨a, ha⟩ n) - a‖ ≤ ‖(l : Ql l)‖ ^ K := by
    rw [eventually_all_finite hSf]
    intro a haS
    filter_upwards [hb (f ⟨a, hSO haS⟩)] with n hn ha
    rw [hy] at hn
    exact hn
  filter_upwards [hS, hA, hb (f ((l : OE E) ^ K))] with n hSn hAn hln
  intro c
  obtain ⟨a, haS, hca⟩ := hcov c c.2
  obtain ⟨t, ht, hct⟩ := IntegerRingBallCover.exists_eq_add_pow_mul_of_norm_sub_le E K c.2 (hSO haS) hca
  have hc : c = ⟨a, hSO haS⟩ + (l : OE E) ^ K * ⟨t, ht⟩ := Subtype.ext (by simpa using hct)
  have e2 : ((⟨a, hSO haS⟩ + (l : OE E) ^ K * ⟨t, ht⟩ : OE E) : Ql l) = a + (l : Ql l) ^ K * t := by
    simp
  rw [hc, map_add, map_mul, Pi.add_apply, Pi.mul_apply, e2]
  rw [hy] at hln
  have hln' : ‖x n (f ((l : OE E) ^ K) n) - (l : Ql l) ^ K‖ ≤ ‖(l : Ql l)‖ ^ K := by simpa using hln
  exact IntegerRingBallCover.ultrametric_estimate_add_mul K (x n) hAn _ _ (f ⟨t, ht⟩ n) a ((l : Ql l) ^ K) t (hSn a haS _) hln'
    (by rw [norm_pow]) ((IntegerRingBallCover.mem_integers_iff_mem_and_norm_le_one₂ E t).1 ht).2

end CoefficientApproximation
end Classicality

end
end
