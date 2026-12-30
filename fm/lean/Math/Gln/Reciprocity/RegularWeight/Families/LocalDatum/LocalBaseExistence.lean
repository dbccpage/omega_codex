import Gln.Reciprocity.RegularWeight.Families.LocalDatum.Uniformizer
import Gln.Reciprocity.RegularWeight.Families.AnalyticFunctions.CoordinateChangeMatrices
import Gln.Reciprocity.RegularWeight.Families.AnalyticFunctions.IwahoriAction
import Gln.Reciprocity.RegularWeight.Families.DistributionModules.IwahoriULDecomposition
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.LocalFamily
import Gln.Reciprocity.RegularWeight.Families.LocalDatum.MatrixGroupComparison
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.LocalBase
import Gln.Reciprocity.RegularWeight.Analysis.BinomialWeights.BinomialSeries
section

noncomputable section
open IsLocalRing

namespace ChangeOfWeight.LoLb

section
set_option linter.unusedSectionVars false
variable {p : ℕ} [hp : Fact p.Prime] {O E : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field E]
  [Algebra O E] [Algebra ℚ_[p] E] (LC : Classicality.LocalDataAtPrime p O E) (m : ℕ) (hi : Function.Injective (algebraMap O E))
  {ϖ : O} (hϖ : Irreducible ϖ)

theorem finite_cos_locB (s : ℕ) : Finite (ChangeOfWeight.UnipotentCoordinates.Cos (localBaseOfDatum LC m) s) := by
  choose T hT r hr using fun v =>
    res_pi (LC.Ov v) (LC.bs v) (LC.int v) (LC.ϖ v) (LC.mem v) (LC.fac v) (s * m)
  refine cos_fin (localBaseOfDatum LC m) s (s * m) (fun i => ?_) (T := ∀ v, T v) (fun x v => r v (x v))
    (fun x y hxy => ?_)
  · simp only [ChangeOfWeight.GoodLowerTriangular.scaledReverseExponent]
    exact Nat.mul_le_mul_left _ (by omega)
  · choose c hc using fun v => hr v (x v) (y v) (congrFun hxy v)
    exact ⟨c, funext fun v => hc v⟩

include hi hϖ in
theorem locOk_locB [IsLocalRing (imageSubring O E)] [IsAdicComplete (maximalIdeal O) O] (s : ℕ) (hs : 1 ≤ s) :
    LocalHypotheses₂ (localBaseOfDatum LC m) s (equivRangeRing hi ϖ) := by
  have hH := locH_B LC m hi hϖ
  have : IsAdicComplete (Ideal.span {equivRangeRing hi ϖ}) (imageSubring O E) := isAdicComplete_span_uniformizer (equivRangeRing hi) hϖ
  exact { hyp := ⟨hH.jacP, hH.uniformizer_mem_nonZeroDivisors, hH.tauNe, hH.tauNu, hH.isAdicComplete_emb, hs, finite_cos_locB LC m s⟩
          low := fun S => ChangeOfWeight.LoFn.lowUp_of ChangeOfWeight.claimMatHolds hH hs S
          loc := hH
          pid := pid_of (equivRangeRing hi)
          dvr := fun x hx => dvd_pow (equivRangeRing hi) hϖ x hx
          ne := ne_zero' (equivRangeRing hi) hϖ
          cpl := isAdicComplete_span_uniformizer (equivRangeRing hi) hϖ }

include hi in
theorem coprime_unit (hpm : (p : O) ∈ maximalIdeal O) (n : ℕ) (hn : ¬ p ∣ n) :
    IsUnit ((n : ℕ) : imageSubring O E) := by
  have hc : Nat.Coprime n p := ((Nat.Prime.coprime_iff_not_dvd hp.out).2 hn).symm
  have hc2 : IsCoprime ((n : ℤ) : O) ((p : ℤ) : O) := (Nat.isCoprime_iff_coprime.2 hc).intCast
  simp only [Int.cast_natCast] at hc2
  obtain ⟨a, b, hab⟩ := hc2
  have hO : IsUnit (n : O) := by
    by_contra hu
    have h1 : a * n + b * p ∈ maximalIdeal O :=
      Ideal.add_mem _ (Ideal.mul_mem_left _ _ ((mem_maximalIdeal _).2 hu)) (Ideal.mul_mem_left _ _ hpm)
    rw [hab] at h1
    exact (maximalIdeal.isMaximal O).ne_top ((Ideal.eq_top_iff_one _).2 h1)
  have := hO.map (equivRangeRing hi)
  rwa [map_natCast] at this

include hi hϖ in
theorem exists_natCast_eq_uniformizer_pow_mul_unit (hpm : (p : O) ∈ maximalIdeal O) :
    ∃ (e : ℕ) (w : (imageSubring O E)ˣ), 0 < e ∧ ((p : ℕ) : imageSubring O E) = equivRangeRing hi ϖ ^ e * w := by
  have hp0 : ((p : ℕ) : imageSubring O E) ≠ 0 := by
    intro h
    have h1 := congrArg (fun z : imageSubring O E => (z : E)) h
    simp only [Subring.coe_natCast, Subring.coe_zero] at h1
    have h2 : algebraMap ℚ_[p] E (p : ℚ_[p]) ≠ 0 :=
      (map_ne_zero _).2 (by exact_mod_cast hp.out.ne_zero)
    rw [map_natCast] at h2
    exact h2 h1
  have hpu : ¬ IsUnit ((p : ℕ) : imageSubring O E) := by
    intro h
    rw [← map_natCast (equivRangeRing hi), isUnit_map_iff] at h
    exact (mem_maximalIdeal _).1 hpm h
  obtain ⟨k, u, hk, hu⟩ := fac_pos (equivRangeRing hi) hϖ _ hp0 hpu
  exact ⟨k, u, hk, by rw [hu, mul_comm]⟩
end

end ChangeOfWeight.LoLb
end
end
section

noncomputable section
namespace ChangeOfWeight

theorem locBExHolds : ChangeOfWeight.T.LocBEx := by
  intro p _ O E _ _ _ _ _ _ _ ϖ LC m hO
  have hi : Function.Injective (algebraMap O E) := by
    have := hO.frac
    exact IsFractionRing.injective O E
  have : IsAdicComplete (IsLocalRing.maximalIdeal O) O := hO.cpl
  let hL : IsLocalRing (LoLb.imageSubring O E) := (LoLb.equivRangeRing hi).isLocalRing
  obtain ⟨e, w, he, hw⟩ := LoLb.exists_natCast_eq_uniformizer_pow_mul_unit hi hO.irr hO.pm
  have hc : IsAdicComplete (Ideal.span {LoLb.equivRangeRing hi ϖ}) (LoLb.imageSubring O E) := LoLb.isAdicComplete_span_uniformizer (LoLb.equivRangeRing hi) hO.irr
  exact ⟨LoLb.imageSubring O E, hL, LoLb.localBaseOfDatum LC m, LoLb.localBaseDictionary LC hi m, rfl,
    fun s hs => LoLb.locOk_locB LC m hi hO.irr s hs, fun n hn => LoLb.coprime_unit hi hO.pm n hn, e, w, he, hw,
    ⟨Fact.out, hw, w.isUnit, fun n hn => LoLb.coprime_unit hi hO.pm n hn, BinomialWeightLine.adicCompl_of_isAdicComplete (LoLb.equivRangeRing hi ϖ)⟩⟩

end ChangeOfWeight

end
end
