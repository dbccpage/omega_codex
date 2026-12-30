import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.Polynomial.Basic
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.Defs
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Valuations.Henselian.AlgebraicallyClosedField
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Valuations.ValuationExtensions.ResidueFieldAlgebraicallyClosed
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Modifications.HenselianLifting
import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycles.Defs
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Correspondences.StrictlyHenselianDomains
import Gln.Functoriality.SmallRank.EtaleCohomology.BlowupTowers.Main
import Gln.Functoriality.SmallRank.EtaleCohomology.Duality.AffineSpaceOverLine
import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycles.PairingsBaseChange
import Gln.Functoriality.SmallRank.EtaleCohomology.Duality.Main
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Modifications.BlowUpClosure
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Specialisation.ExtremeCell
import Gln.Functoriality.SmallRank.EtaleCohomology.Duality.QuasiFiniteGenericSplitting
import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycles.CupProductBaseChange
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Modifications.Statements
import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycles.ProjectiveSpaceCharts
import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycles.Constructibility
import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycles.Duality
import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycles.TraitValuationRing
import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycles.CartesianLocalisations
section
open Polynomial IsLocalRing
noncomputable section
namespace NearbyCycles
namespace ValuationContentRankOne

section Content
variable {O : Type} [CommRing O] [IsDomain O] [PreValuationRing O]

theorem dvd_tot (a b : O) : a ∣ b ∨ b ∣ a := by
  obtain ⟨c, h | h⟩ := PreValuationRing.cond' a b
  · exact Or.inl ⟨c, h.symm⟩
  · exact Or.inr ⟨c, h.symm⟩

theorem exists_min_dvd (f : ℕ → O) (s : Finset ℕ) (hs : s.Nonempty) :
    ∃ i ∈ s, ∀ j ∈ s, f i ∣ f j := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs (by simp)
  | insert k s hk ih =>
    rcases s.eq_empty_or_nonempty with h | h
    · refine ⟨k, by simp, fun j hj => ?_⟩
      simp [h] at hj
      rw [hj]
    obtain ⟨i, hi, hdiv⟩ := ih h
    rcases dvd_tot (f i) (f k) with h1 | h1
    · refine ⟨i, Finset.mem_insert_of_mem hi, fun j hj => ?_⟩
      rcases Finset.mem_insert.1 hj with rfl | hj
      · exact h1
      · exact hdiv j hj
    · refine ⟨k, Finset.mem_insert_self _ _, fun j hj => ?_⟩
      rcases Finset.mem_insert.1 hj with rfl | hj
      · exact dvd_rfl
      · exact h1.trans (hdiv j hj)

theorem content (f : O[X]) (hf : f ≠ 0) :
    ∃ (a : O) (g : O[X]), a ≠ 0 ∧ f = C a * g ∧ g ∉ (maximalIdeal O).map C := by
  obtain ⟨i, hi, hdiv⟩ := exists_min_dvd f.coeff f.support (Finset.nonempty_of_ne_empty (by simpa using hf))
  have ha : f.coeff i ≠ 0 := mem_support_iff.1 hi
  have hC : C (f.coeff i) ∣ f := (C_dvd_iff_dvd_coeff _ _).2 fun j => by
    by_cases hj : j ∈ f.support
    · exact hdiv j hj
    · have : f.coeff j = 0 := by simpa using hj
      rw [this]; exact dvd_zero _
  obtain ⟨g, hg⟩ := hC
  refine ⟨f.coeff i, g, ha, hg, fun hm => ?_⟩
  have h1 : g.coeff i = 1 := by
    have := congrArg (fun p => p.coeff i) hg
    simp only [coeff_C_mul] at this
    exact mul_left_cancel₀ ha (this.symm.trans (mul_one _).symm)
  have := (Ideal.mem_map_C_iff.1 hm) i
  rw [h1] at this
  exact (maximalIdeal.isMaximal O).ne_top ((Ideal.eq_top_iff_one _).2 this)

theorem rad_dvd (htwo : ∀ 𝔭 : Ideal O, 𝔭.IsPrime → 𝔭 = ⊥ ∨ 𝔭 = maximalIdeal O) {c c' : O} (hc : c ≠ 0)
    (hc' : c' ∈ maximalIdeal O) : ∃ N, c ∣ c' ^ N := by
  have : c' ∈ (Ideal.span {c}).radical := by
    rw [Ideal.radical_eq_sInf]
    refine Submodule.mem_sInf.2 fun J ⟨hJ, hJp⟩ => ?_
    rcases htwo J hJp with h | h
    · rw [h] at hJ
      exact absurd (hJ (Ideal.mem_span_singleton_self c)) (by simpa using hc)
    · rw [h]; exact hc'
  obtain ⟨N, hN⟩ := this
  exact ⟨N, Ideal.mem_span_singleton.1 hN⟩

theorem C_mem_iff (a : O) : C a ∈ (maximalIdeal O).map C ↔ a ∈ maximalIdeal O := by
  refine ⟨fun h => by simpa using (Ideal.mem_map_C_iff.1 h) 0, fun h => Ideal.mem_map_C_iff.2 fun n => ?_⟩
  rw [coeff_C]
  split_ifs
  · exact h
  · exact Ideal.zero_mem _
end Content


section Rank
variable {O K' : Type} [CommRing O] [IsDomain O] [PreValuationRing O] [Field K']

structure GaussDom (B : ValuationSubring K') (ι : O[X] →+* K') : Prop where
  inj_map : Function.Injective ι
  mem_B : ∀ f, ι f ∈ B
  val_one : ∀ f, f ∉ (maximalIdeal O).map C → B.valuation (ι f) = 1
  val_lt : ∀ f, f ∈ (maximalIdeal O).map C → B.valuation (ι f) < 1

variable {B : ValuationSubring K'} {ι : O[X] →+* K'} (hD : GaussDom B ι)
include hD

theorem le_one (f : O[X]) : B.valuation (ι f) ≤ 1 := (B.valuation_le_one_iff _).2 (hD.mem_B f)

theorem ne_zero' {f : O[X]} (hf : f ≠ 0) : B.valuation (ι f) ≠ 0 := by
  rw [Ne, Valuation.zero_iff]; exact fun h => hf (hD.inj_map (by rw [h, map_zero]))

theorem val_poly {f : O[X]} (hf : f ≠ 0) : ∃ a : O, a ≠ 0 ∧ B.valuation (ι f) = B.valuation (ι (C a)) := by
  obtain ⟨a, g, ha, rfl, hg⟩ := content f hf
  exact ⟨a, ha, by rw [map_mul, Valuation.map_mul, hD.val_one g hg, mul_one]⟩

theorem lt_iff (a : O) : B.valuation (ι (C a)) < 1 ↔ a ∈ maximalIdeal O := by
  refine ⟨fun h => ?_, fun h => hD.val_lt _ ((C_mem_iff a).2 h)⟩
  by_contra h'
  exact h.ne (hD.val_one _ (fun h2 => h' ((C_mem_iff a).1 h2)))

theorem pow_rel {y : K'} (hy : y ≠ 0) {q : O[X][X]} (hq : q ≠ 0) (hqy : q.eval₂ ι y = 0) :
    ∃ (k : ℕ) (a b : O), 0 < k ∧ a ≠ 0 ∧ b ≠ 0 ∧
      B.valuation y ^ k * B.valuation (ι (C b)) = B.valuation (ι (C a)) := by
  classical
  set v := B.valuation
  set t : ℕ → K' := fun i => ι (q.coeff i) * y ^ i with ht
  have hS : q.support.Nonempty := Finset.nonempty_of_ne_empty (by simpa using hq)
  obtain ⟨i0, hi0, hmax⟩ := Finset.exists_max_image q.support (fun i => v (t i)) hS
  have hsum : ∑ i ∈ q.support, t i = 0 := by rw [← hqy, eval₂_eq_sum, sum_def]
  have hvy : v y ≠ 0 := by simpa using hy
  have hne : ∀ i ∈ q.support, v (t i) ≠ 0 := fun i hi => by
    simp only [ht, Valuation.map_mul, Valuation.map_pow]
    exact mul_ne_zero (ne_zero' hD (mem_support_iff.1 hi)) (pow_ne_zero _ hvy)
  have hj : ∃ j ∈ q.support, j ≠ i0 ∧ v (t j) = v (t i0) := by
    by_contra hc
    push Not at hc
    have hlt : v (∑ i ∈ q.support.erase i0, t i) < v (t i0) :=
      v.map_sum_lt (hne i0 hi0) fun j hj =>
        lt_of_le_of_ne (hmax j (Finset.mem_of_mem_erase hj))
          (hc j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj))
    have := v.map_add_eq_of_lt_left hlt
    rw [Finset.add_sum_erase _ _ hi0, hsum, Valuation.map_zero] at this
    exact hne i0 hi0 this.symm
  obtain ⟨j, hj, hji, hv⟩ := hj
  obtain ⟨a, ha, hva⟩ := val_poly hD (mem_support_iff.1 hi0)
  obtain ⟨b, hb, hvb⟩ := val_poly hD (mem_support_iff.1 hj)
  have e0 : v (t i0) = v (ι (C a)) * v y ^ i0 := by simp only [ht, Valuation.map_mul, Valuation.map_pow]; exact congrArg (· * v y ^ i0) hva
  have e1 : v (t j) = v (ι (C b)) * v y ^ j := by simp only [ht, Valuation.map_mul, Valuation.map_pow]; exact congrArg (· * v y ^ j) hvb
  rcases lt_or_gt_of_ne hji with h | h
  · refine ⟨i0 - j, b, a, Nat.sub_pos_of_lt h, hb, ha, ?_⟩
    apply mul_left_cancel₀ (pow_ne_zero j hvy)
    calc v y ^ j * (v y ^ (i0 - j) * v (ι (C a))) = v (ι (C a)) * v y ^ i0 := by
          rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' h.le, mul_comm]
      _ = v y ^ j * v (ι (C b)) := by rw [← e0, ← hv, e1, mul_comm]
  · refine ⟨j - i0, a, b, Nat.sub_pos_of_lt h, ha, hb, ?_⟩
    apply mul_left_cancel₀ (pow_ne_zero i0 hvy)
    calc v y ^ i0 * (v y ^ (j - i0) * v (ι (C b))) = v (ι (C b)) * v y ^ j := by
          rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' h.le, mul_comm]
      _ = v y ^ i0 * v (ι (C a)) := by rw [← e1, hv, e0, mul_comm]

theorem pow_c {y : K'} (hy : y ≠ 0) (hy1 : B.valuation y < 1)
    (halg : ∃ q : O[X][X], q ≠ 0 ∧ q.eval₂ ι y = 0) :
    ∃ (k : ℕ) (c : O), 0 < k ∧ c ≠ 0 ∧ c ∈ maximalIdeal O ∧ B.valuation y ^ k = B.valuation (ι (C c)) := by
  obtain ⟨q, hq, hqy⟩ := halg
  obtain ⟨k, a, b, hk, ha, hb, h⟩ := pow_rel hD hy hq hqy
  set v := B.valuation
  have hCb : v (ι (C b)) ≠ 0 := ne_zero' hD (C_ne_zero.2 hb)
  have hyk : v y ^ k < 1 := pow_lt_one₀ zero_le hy1 hk.ne'
  rcases dvd_tot a b with ⟨c, rfl⟩ | ⟨c, rfl⟩
  · exfalso
    have h1 : v (ι (C (a * c))) ≤ v (ι (C a)) := by
      rw [C_mul, map_mul, Valuation.map_mul]; exact mul_le_of_le_one_right' (le_one hD _)
    have h2 : v y ^ k * v (ι (C (a * c))) < v (ι (C (a * c))) :=
      mul_lt_of_lt_one_left (zero_lt_iff.2 hCb) hyk
    exact lt_irrefl _ ((h ▸ h2).trans_le h1)
  · have hc : c ≠ 0 := right_ne_zero_of_mul ha
    have e : v y ^ k = v (ι (C c)) := by
      apply mul_right_cancel₀ hCb
      rw [h, C_mul, map_mul, Valuation.map_mul, mul_comm (v (ι (C c)))]
    refine ⟨k, c, hk, hc, (lt_iff hD c).1 ?_, e⟩
    rw [← e]; exact hyk
end Rank

section Rank2
variable {O K' : Type} [CommRing O] [IsDomain O] [PreValuationRing O] [Field K']
variable {B : ValuationSubring K'} {ι : O[X] →+* K'} (hD : GaussDom B ι)
  (htwo : ∀ 𝔭 : Ideal O, 𝔭.IsPrime → 𝔭 = ⊥ ∨ 𝔭 = maximalIdeal O)
  (halg : ∀ y : K', ∃ q : O[X][X], q ≠ 0 ∧ q.eval₂ ι y = 0)
include hD htwo halg

theorem rank {y z : K'} (hy : y ≠ 0) (hy1 : B.valuation y < 1) (hz1 : B.valuation z < 1) :
    ∃ e : ℕ, B.valuation z ^ e ≤ B.valuation y := by
  set v := B.valuation
  by_cases hz : z = 0
  · exact ⟨1, by rw [hz, pow_one, Valuation.map_zero]; exact zero_le⟩
  obtain ⟨k, c, hk, hc, hcm, ec⟩ := pow_c hD hy hy1 (halg y)
  obtain ⟨m, c', -, -, hcm', ec'⟩ := pow_c hD hz hz1 (halg z)
  obtain ⟨N, d, hd⟩ := rad_dvd htwo hc hcm'
  refine ⟨m * N, ?_⟩
  calc v z ^ (m * N) = v (ι (C c')) ^ N := by rw [pow_mul, ec']
    _ = v (ι (C c)) * v (ι (C d)) := by
        rw [← Valuation.map_pow, ← map_pow, ← C_pow, hd, C_mul, map_mul, Valuation.map_mul]
    _ ≤ v (ι (C c)) := mul_le_of_le_one_right' (le_one hD _)
    _ = v y ^ k := ec.symm
    _ ≤ v y ^ 1 := pow_le_pow_right_of_le_one' hy1.le hk
    _ = v y := pow_one _

theorem two_primes (Q : Ideal B) (hQ : Q.IsPrime) : Q = ⊥ ∨ Q = maximalIdeal B := by
  by_cases hb : Q = ⊥
  · exact Or.inl hb
  right
  obtain ⟨y, hyQ, hy⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
  have hym : y ∈ maximalIdeal B := IsLocalRing.le_maximalIdeal hQ.ne_top hyQ
  refine le_antisymm (IsLocalRing.le_maximalIdeal hQ.ne_top) fun z hz => ?_
  have hy' : (y : K') ≠ 0 := fun h => hy (Subtype.ext h)
  obtain ⟨e, he⟩ := rank hD htwo halg hy' ((B.valuation_lt_one_iff y).1 hym) ((B.valuation_lt_one_iff z).1 hz)
  have hpos : 0 < B.valuation (y : K') := zero_lt_iff.2 (by simpa using hy')
  have hw : (z : K') ^ e / y ∈ B := by
    apply B.mem_of_valuation_le_one
    rw [Valuation.map_div, Valuation.map_pow, div_le_one₀ hpos]
    exact he
  have : z ^ e = y * ⟨_, hw⟩ := Subtype.ext (by push_cast; field_simp)
  exact hQ.mem_of_pow_mem e (this ▸ Q.mul_mem_right _ hyQ)

theorem away {a : O} (ha : a ≠ 0) (ham : a ∈ maximalIdeal O) :
    IsLocalization.Away (⟨ι (C a), hD.mem_B _⟩ : B) K' := by
  have hinj : Function.Injective (algebraMap B K') := Subtype.val_injective
  have hT : ι (C a) ≠ 0 := fun h => ha (C_injective (hD.inj_map (by simp [h])))
  refine (isLocalization_iff _ _).2 ⟨fun y => ?_, fun z => ?_, fun {u w} h => ⟨1, by rw [hinj h]⟩⟩
  · obtain ⟨n, hn⟩ := y.2
    refine Ne.isUnit ?_
    rw [← hn, map_pow]
    exact pow_ne_zero n hT
  · by_cases hz : z ∈ B
    · exact ⟨(⟨z, hz⟩, 1), by simp⟩
    have h0 : z ≠ 0 := fun h => hz (h ▸ B.zero_mem)
    have hv1 : 1 < B.valuation z := not_le.1 fun h => hz (B.mem_of_valuation_le_one _ h)
    have hvz : B.valuation z ≠ 0 := by simpa using h0
    have hinv : B.valuation z⁻¹ < 1 := by
      rw [Valuation.map_inv]; exact inv_lt_one_of_one_lt₀ hv1
    obtain ⟨e, he⟩ := rank hD htwo halg (inv_ne_zero h0) hinv ((lt_iff hD a).2 ham)
    have hw : ι (C a) ^ e * z ∈ B := by
      apply B.mem_of_valuation_le_one
      rw [Valuation.map_mul, Valuation.map_pow]
      calc B.valuation (ι (C a)) ^ e * B.valuation z ≤ B.valuation z⁻¹ * B.valuation z := by gcongr
        _ = 1 := by rw [Valuation.map_inv, inv_mul_cancel₀ hvz]
    refine ⟨(⟨_, hw⟩, ⟨⟨ι (C a), hD.mem_B _⟩ ^ e, e, rfl⟩), ?_⟩
    change z * ((ι (C a)) ^ e) = ι (C a) ^ e * z
    exact mul_comm _ _
end Rank2

end ValuationContentRankOne
end NearbyCycles
end
end
section
open Polynomial IsLocalRing
noncomputable section
namespace NearbyCycles
namespace TraitOverAlgebraicClosure

variable (O : Type) [CommRing O] [IsDomain O] [PreValuationRing O]

abbrev Kbar : Type := AlgebraicClosure (FractionRing O[X])

theorem injective_algebraMap_polynomial_algClosure : Function.Injective (algebraMap O[X] (Kbar O)) := by
  rw [IsScalarTower.algebraMap_eq O[X] (FractionRing O[X]) (Kbar O)]
  exact (algebraMap (FractionRing O[X]) (Kbar O)).injective.comp (IsFractionRing.injective _ _)

theorem exists_polynomial_root_algClosure (y : Kbar O) : ∃ q : O[X][X], q ≠ 0 ∧ q.eval₂ (algebraMap O[X] (Kbar O)) y = 0 := by
  have h : IsAlgebraic (FractionRing O[X]) y := Algebra.IsAlgebraic.isAlgebraic y
  obtain ⟨q, hq, hqy⟩ := (IsFractionRing.isAlgebraic_iff O[X] (FractionRing O[X]) (Kbar O)).2 h
  exact ⟨q, hq, hqy⟩

theorem exists_dom : ∃ B : ValuationSubring (Kbar O), ValuationContentRankOne.GaussDom B (algebraMap O[X] (Kbar O)) := by
  set ι := algebraMap O[X] (Kbar O)
  let e : O[X] ≃+* ι.range := RingEquiv.ofBijective ι.rangeRestrict ⟨fun a b h => injective_algebraMap_polynomial_algClosure O (congrArg Subtype.val h),
    ι.rangeRestrict_surjective⟩
  let M : Ideal ι.range := Ideal.comap e.symm ((maximalIdeal O).map C)
  have hM : M.IsPrime := Ideal.comap_isPrime _ _
  obtain ⟨B, hB⟩ := (LocalSubring.ofPrime ι.range M).exists_le_valuationSubring
  obtain ⟨hle, hloc⟩ := hB
  have hmem : ∀ f : O[X], e f ∈ M ↔ f ∈ (maximalIdeal O).map C := fun f => by
    simp only [M, Ideal.mem_comap, RingEquiv.symm_apply_apply]
  let V := (LocalSubring.ofPrime ι.range M).toSubring
  let g : ι.range →+* B := (Subring.inclusion hle).comp (algebraMap ι.range V)
  have hg : ∀ f : O[X], ((g (e f) : B) : Kbar O) = ι f := fun f => rfl
  refine ⟨B, ⟨injective_algebraMap_polynomial_algClosure O, fun f => hg f ▸ (g (e f)).2, fun f hf => ?_, fun f hf => ?_⟩⟩
  · have hu : IsUnit (algebraMap ι.range V (e f)) :=
      (IsLocalization.AtPrime.isUnit_to_map_iff V M (e f)).2 (fun h => hf ((hmem f).1 h))
    have := (B.valuation_eq_one_iff (g (e f))).1 (hu.map (Subring.inclusion hle))
    rwa [hg] at this
  · have hn : algebraMap ι.range V (e f) ∈ maximalIdeal V :=
      (IsLocalization.AtPrime.to_map_mem_maximal_iff V M (e f)).2 ((hmem f).2 hf)
    have hn' : g (e f) ∈ maximalIdeal B := fun hu => hn (isUnit_of_map_unit (Subring.inclusion hle) _ hu)
    have := (B.valuation_lt_one_iff (g (e f))).1 hn'
    rwa [hg] at this


theorem exists_trait (K : Type) [Field K] [CharZero K] [Algebra O K] [EtaleCohomologyTheory.Trait O K] (hO : ¬ IsField O) :
    CharZero (Kbar O) ∧ ∃ B : ValuationSubring (Kbar O), ValuationContentRankOne.GaussDom B (algebraMap O[X] (Kbar O)) ∧
      EtaleCohomologyTheory.Trait B (Kbar O) ∧ ¬ IsField B := by
  have : CharZero O := (algebraMap O K).charZero
  obtain ⟨B, hD⟩ := exists_dom O
  have htwo := EtaleCohomologyTheory.Trait.two (O := O) (K := K)
  have halg := exists_polynomial_root_algClosure O
  obtain ⟨a, ham, ha⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (fun h => hO (IsLocalRing.isField_iff_maximalIdeal_eq.2 h))
  have := ValuationContentRankOne.away hD htwo halg ha ham
  have hcl : IsAlgClosed (ResidueField B) := ValuationSubring.isAlgClosed_residueField B
  refine ⟨charZero_of_injective_algebraMap (injective_algebraMap_polynomial_algClosure O), B, hD,
    { toHenselianLocalRing := ValuationSubring.henselianLocalRing_of_isAlgClosed B
      sep := inferInstance
      dom := inferInstance
      fr := inferInstance
      icl := inferInstance
      cl := inferInstance
      cl' := hcl
      two := ValuationContentRankOne.two_primes hD htwo halg
      op := AlgebraicGeometry.IsOpenImmersion.of_isLocalization (R := B) (⟨algebraMap O[X] (Kbar O) (C a), hD.mem_B _⟩ : B) }, fun hB => ?_⟩
  have hm : (⟨algebraMap O[X] (Kbar O) (C a), hD.mem_B _⟩ : B) ∈ maximalIdeal B :=
    (B.valuation_lt_one_iff _).2 ((ValuationContentRankOne.lt_iff hD a).2 ham)
  rw [IsLocalRing.isField_iff_maximalIdeal_eq.1 hB, Ideal.mem_bot] at hm
  exact ha (C_injective (injective_algebraMap_polynomial_algClosure O (by simpa using congrArg Subtype.val hm)))

end TraitOverAlgebraicClosure
end NearbyCycles
end
end
section
open Polynomial IsLocalRing CategoryTheory AlgebraicGeometry
noncomputable section
namespace NearbyCycles
namespace HenselianExtensionRing

variable {O : Type} [CommRing O] [IsDomain O] [PreValuationRing O] {B : ValuationSubring (TraitOverAlgebraicClosure.Kbar O)}
  (hD : ValuationContentRankOne.GaussDom B (algebraMap O[X] (TraitOverAlgebraicClosure.Kbar O)))

instance hensB (B : ValuationSubring (TraitOverAlgebraicClosure.Kbar O)) : HenselianLocalRing B :=
  ValuationSubring.henselianLocalRing_of_isAlgClosed B

def polynomialCodRestrict : O[X] →+* B := (algebraMap O[X] (TraitOverAlgebraicClosure.Kbar O)).codRestrict B hD.mem_B

abbrev algB : Algebra O[X] B := (polynomialCodRestrict hD).toAlgebra

theorem polynomialCodRestrict_injective : Function.Injective (polynomialCodRestrict hD) := fun x y h => hD.inj_map (congrArg Subtype.val h)

theorem shStrict : letI := algB hD; EtaleCohomologyTheory.SH (EtaleCohomologyTheory.SL.A O[X] (ResidueField B)) := by
  letI := algB hD
  haveI : IsAlgClosed (ResidueField B) := ValuationSubring.isAlgClosed_residueField B
  infer_instance

theorem proEt : letI := algB hD; EtaleCohomologyTheory.IsProEt (EtaleCohomologyTheory.specMapOfRingHom₂ (EtaleCohomologyTheory.SL.toA O[X] (ResidueField B))) := by
  letI := algB hD
  have := EtaleCohomologyTheory.SL.isProEt_toA (R := O[X]) (Ω := ResidueField B) (𝟙 (EtaleCohomologyTheory.Sp O[X]))
  simpa using this

theorem s_inj : letI := algB hD; Function.Injective (EtaleCohomologyTheory.SL.toA O[X] (ResidueField B)) := by
  letI := algB hD
  intro x y h
  apply polynomialCodRestrict_injective hD
  have := congrArg (StrictHenselisationLifts.colimitLiftHom O[X] B) h
  rwa [StrictHenselisationLifts.nn_toA, StrictHenselisationLifts.nn_toA] at this

theorem comap_s : letI := algB hD;
    (maximalIdeal (EtaleCohomologyTheory.SL.A O[X] (ResidueField B))).comap (EtaleCohomologyTheory.SL.toA O[X] (ResidueField B)) =
      (maximalIdeal O).map C := by
  letI := algB hD
  ext x
  rw [Ideal.mem_comap, ← StrictHenselisationLifts.comap_max, Ideal.mem_comap, StrictHenselisationLifts.nn_toA]
  change polynomialCodRestrict hD x ∈ maximalIdeal B ↔ _
  rw [B.valuation_lt_one_iff]
  change B.valuation (algebraMap O[X] (TraitOverAlgebraicClosure.Kbar O) x) < 1 ↔ _
  refine ⟨fun h => ?_, hD.val_lt x⟩
  by_contra h'
  exact h.ne (hD.val_one x h')

theorem nn_s (x : O[X]) : letI := algB hD;
    algebraMap B (TraitOverAlgebraicClosure.Kbar O) (StrictHenselisationLifts.colimitLiftHom O[X] B (EtaleCohomologyTheory.SL.toA O[X] (ResidueField B) x)) =
      algebraMap O[X] (TraitOverAlgebraicClosure.Kbar O) x := by
  letI := algB hD
  rw [StrictHenselisationLifts.nn_toA]
  rfl

end HenselianExtensionRing
end NearbyCycles
end
end
section
open Polynomial IsLocalRing CategoryTheory AlgebraicGeometry
noncomputable section
namespace NearbyCycles
namespace GaussExtensionGeneratedField

abbrev ImageGeneratedSubfield {O : Type} [CommRing O] [IsDomain O] [PreValuationRing O] {B : ValuationSubring (TraitOverAlgebraicClosure.Kbar O)}
    (hD : ValuationContentRankOne.GaussDom B (algebraMap O[X] (TraitOverAlgebraicClosure.Kbar O))) : Subfield (TraitOverAlgebraicClosure.Kbar O) :=
  letI := HenselianExtensionRing.algB hD
  Subfield.closure (Set.range ((algebraMap B (TraitOverAlgebraicClosure.Kbar O)).comp (StrictHenselisationLifts.colimitLiftHom O[X] B)))

def Rest (l : ℕ) : Prop := l.Prime → ∀ (O K : Type) [CommRing O] [IsDomain O] [PreValuationRing O] [Field K]
  [CharZero K] [Algebra O K] [EtaleCohomologyTheory.Trait O K], IsUnit (l : O) → ¬ IsField O → ∀ (B : ValuationSubring (TraitOverAlgebraicClosure.Kbar O))
  (hD : ValuationContentRankOne.GaussDom B (algebraMap O[X] (TraitOverAlgebraicClosure.Kbar O))), EtaleCohomologyTheory.Trait B (TraitOverAlgebraicClosure.Kbar O) →
  letI := HenselianExtensionRing.algB hD
  Function.Injective (StrictHenselisationLifts.colimitLiftHom O[X] B) ∧ (StrictHenselisationLifts.colimitLiftHom O[X] B).IsIntegral ∧
  (∀ a : O, a ≠ 0 → a ∈ maximalIdeal O → ∀ r : EtaleCohomologyTheory.SL.A O[X] (ResidueField B), r ≠ 0 →
    ∃ k : ℕ, r ∣ EtaleCohomologyTheory.SL.toA O[X] (ResidueField B) (C a) ^ k) ∧
  ∀ M : IntermediateField (ImageGeneratedSubfield hD) (TraitOverAlgebraicClosure.Kbar O), FiniteDimensional (ImageGeneratedSubfield hD) M → ¬ l ∣ Module.finrank (ImageGeneratedSubfield hD) M


section Asm
variable {O : Type} [CommRing O] [IsDomain O] [PreValuationRing O] {B : ValuationSubring (TraitOverAlgebraicClosure.Kbar O)}
  (hD : ValuationContentRankOne.GaussDom B (algebraMap O[X] (TraitOverAlgebraicClosure.Kbar O)))

theorem f_ne {a : O} (ha : a ≠ 0) :
    letI := HenselianExtensionRing.algB hD
    algebraMap B (TraitOverAlgebraicClosure.Kbar O) (StrictHenselisationLifts.colimitLiftHom O[X] B (EtaleCohomologyTheory.SL.toA O[X] (ResidueField B) (C a))) ≠ 0 := by
  letI := HenselianExtensionRing.algB hD
  rw [HenselianExtensionRing.nn_s]
  exact fun h => ha (C_injective (hD.inj_map (by simpa using h)))

theorem mem_auxiliaryExtension (hinj : letI := HenselianExtensionRing.algB hD; Function.Injective (StrictHenselisationLifts.colimitLiftHom O[X] B)) {a : O} (ha : a ≠ 0)
    (hdiv : letI := HenselianExtensionRing.algB hD; ∀ r : EtaleCohomologyTheory.SL.A O[X] (ResidueField B), r ≠ 0 →
      ∃ k : ℕ, r ∣ EtaleCohomologyTheory.SL.toA O[X] (ResidueField B) (C a) ^ k) (x : TraitOverAlgebraicClosure.Kbar O) :
    letI := HenselianExtensionRing.algB hD
    x ∈ ImageGeneratedSubfield hD ↔ ∃ (r : EtaleCohomologyTheory.SL.A O[X] (ResidueField B)) (m : ℕ), x * algebraMap B (TraitOverAlgebraicClosure.Kbar O)
      (StrictHenselisationLifts.colimitLiftHom O[X] B (EtaleCohomologyTheory.SL.toA O[X] (ResidueField B) (C a))) ^ m = algebraMap B (TraitOverAlgebraicClosure.Kbar O) (StrictHenselisationLifts.colimitLiftHom O[X] B r) := by
  letI := HenselianExtensionRing.algB hD
  set f := (algebraMap B (TraitOverAlgebraicClosure.Kbar O)).comp (StrictHenselisationLifts.colimitLiftHom O[X] B) with hf
  have finj : Function.Injective f := fun u v h => hinj (Subtype.ext h)
  change x ∈ Subfield.closure (Set.range f) ↔ ∃ r m, x * f _ ^ m = f r
  constructor
  · intro hx
    rw [Subfield.mem_closure_iff] at hx
    obtain ⟨y, hy, z, hz, rfl⟩ := hx
    have hcl : Subring.closure (Set.range f) = f.range := by
      rw [← RingHom.coe_range, Subring.closure_eq]
    rw [hcl] at hy hz
    obtain ⟨r1, rfl⟩ := hy
    obtain ⟨r2, rfl⟩ := hz
    by_cases h2 : r2 = 0
    · exact ⟨0, 0, by simp [h2]⟩
    obtain ⟨k, c, hc⟩ := hdiv r2 h2
    refine ⟨r1 * c, k, ?_⟩
    have hf2 : f r2 ≠ 0 := fun h => h2 (finj (by rw [h, map_zero]))
    rw [← map_pow, hc, map_mul, map_mul]
    field_simp
  · rintro ⟨r, m, h⟩
    have hne : f (EtaleCohomologyTheory.SL.toA O[X] (ResidueField B) (C a)) ≠ 0 := f_ne hD ha
    have : x = f r / f (EtaleCohomologyTheory.SL.toA O[X] (ResidueField B) (C a)) ^ m := by
      rw [← h]; field_simp
    rw [this]
    exact Subfield.div_mem _ (Subfield.subset_closure (Set.mem_range_self r))
      (Subfield.pow_mem _ (Subfield.subset_closure (Set.mem_range_self _)) _)

theorem isAlgebraic_auxiliaryExtension : letI := HenselianExtensionRing.algB hD; Algebra.IsAlgebraic (ImageGeneratedSubfield hD) (TraitOverAlgebraicClosure.Kbar O) := by
  letI := HenselianExtensionRing.algB hD
  set f := (algebraMap B (TraitOverAlgebraicClosure.Kbar O)).comp (StrictHenselisationLifts.colimitLiftHom O[X] B)
  let g : O[X] →+* ImageGeneratedSubfield hD := (f.comp (EtaleCohomologyTheory.SL.toA O[X] (ResidueField B))).codRestrict (ImageGeneratedSubfield hD)
    (fun y => Subfield.subset_closure ⟨_, rfl⟩)
  have hg : ∀ y, ((g y : ImageGeneratedSubfield hD) : TraitOverAlgebraicClosure.Kbar O) = algebraMap O[X] (TraitOverAlgebraicClosure.Kbar O) y := fun y => HenselianExtensionRing.nn_s hD y
  have ginj : Function.Injective g := fun y z h => hD.inj_map (by rw [← hg, ← hg, h])
  refine ⟨fun x => ?_⟩
  obtain ⟨q, hq, hqx⟩ := TraitOverAlgebraicClosure.exists_polynomial_root_algClosure O x
  refine ⟨q.map g, (Polynomial.map_ne_zero_iff ginj).2 hq, ?_⟩
  rw [aeval_def, eval₂_map]
  have : (algebraMap (ImageGeneratedSubfield hD) (TraitOverAlgebraicClosure.Kbar O)).comp g = algebraMap O[X] (TraitOverAlgebraicClosure.Kbar O) := RingHom.ext hg
  rw [this]
  exact hqx

end Asm

theorem gaussAlg_of (l : ℕ) (h : Rest l) : GaussAlg l := by
  intro hl O K _ _ _ _ _ hunit hval hO
  haveI : IsDomain O := EtaleCohomologyTheory.Trait.dom (O := O) (K := K)
  obtain ⟨hcz, B, hD, htr, hnf⟩ := TraitOverAlgebraicClosure.exists_trait O K hO
  letI := HenselianExtensionRing.algB hD
  obtain ⟨hinj, hint, hdiv, hdeg⟩ := h hl O K hunit hO B hD htr
  haveI : IsDomain (EtaleCohomologyTheory.SL.A O[X] (ResidueField B)) := hinj.isDomain _
  refine ⟨EtaleCohomologyTheory.SL.A O[X] (ResidueField B), B, TraitOverAlgebraicClosure.Kbar O, inferInstance, inferInstance, HenselianExtensionRing.shStrict hD,
    inferInstance, inferInstance, hcz, inferInstance, htr, EtaleCohomologyTheory.SL.toA O[X] (ResidueField B), StrictHenselisationLifts.colimitLiftHom O[X] B,
    ImageGeneratedSubfield hD, inferInstance, hnf, HenselianExtensionRing.proEt hD, HenselianExtensionRing.comap_s hD, HenselianExtensionRing.s_inj hD, hinj, hint,
    fun a ha ham x => mem_auxiliaryExtension hD hinj ha (hdiv a ha ham) x, StrictHenselisationLifts.comap_max, fun x => ?_, isAlgebraic_auxiliaryExtension hD, hdeg⟩
  obtain ⟨q, hq, hqx⟩ := TraitOverAlgebraicClosure.exists_polynomial_root_algClosure O x
  refine ⟨q, hq, ?_⟩
  have : (algebraMap B (TraitOverAlgebraicClosure.Kbar O)).comp ((StrictHenselisationLifts.colimitLiftHom O[X] B).comp (EtaleCohomologyTheory.SL.toA O[X] (ResidueField B))) =
      algebraMap O[X] (TraitOverAlgebraicClosure.Kbar O) := RingHom.ext fun y => HenselianExtensionRing.nn_s hD y
  rw [this]
  exact hqx

end GaussExtensionGeneratedField
end NearbyCycles
end
end
section
open Polynomial IsLocalRing
noncomputable section
namespace NearbyCycles
namespace GaussAlgebraicReduction

def Core (l : ℕ) : Prop := l.Prime → ∀ (O K : Type) [CommRing O] [IsDomain O] [PreValuationRing O] [Field K]
  [CharZero K] [Algebra O K] [EtaleCohomologyTheory.Trait O K], IsUnit (l : O) → ¬ IsField O → ∀ (B : ValuationSubring (TraitOverAlgebraicClosure.Kbar O))
  (hD : ValuationContentRankOne.GaussDom B (algebraMap O[X] (TraitOverAlgebraicClosure.Kbar O))), EtaleCohomologyTheory.Trait B (TraitOverAlgebraicClosure.Kbar O) →
  letI := HenselianExtensionRing.algB hD
  Function.Injective (StrictHenselisationLifts.colimitLiftHom O[X] B) ∧
  (∀ x : B, (x : TraitOverAlgebraicClosure.Kbar O) ∈ GaussExtensionGeneratedField.ImageGeneratedSubfield hD → x ∈ (StrictHenselisationLifts.colimitLiftHom O[X] B).range) ∧
  (StrictHenselisationLifts.colimitLiftHom O[X] B).IsIntegral ∧
  ∀ M : IntermediateField (GaussExtensionGeneratedField.ImageGeneratedSubfield hD) (TraitOverAlgebraicClosure.Kbar O), FiniteDimensional (GaussExtensionGeneratedField.ImageGeneratedSubfield hD) M →
    ¬ l ∣ Module.finrank (GaussExtensionGeneratedField.ImageGeneratedSubfield hD) M

section Div
variable {O K : Type} [CommRing O] [IsDomain O] [PreValuationRing O] [Field K] [Algebra O K] [EtaleCohomologyTheory.Trait O K]
  {B : ValuationSubring (TraitOverAlgebraicClosure.Kbar O)} (hD : ValuationContentRankOne.GaussDom B (algebraMap O[X] (TraitOverAlgebraicClosure.Kbar O)))

include K in
theorem div_of (hinj : letI := HenselianExtensionRing.algB hD; Function.Injective (StrictHenselisationLifts.colimitLiftHom O[X] B))
    (hL : letI := HenselianExtensionRing.algB hD; ∀ x : B, (x : TraitOverAlgebraicClosure.Kbar O) ∈ GaussExtensionGeneratedField.ImageGeneratedSubfield hD → x ∈ (StrictHenselisationLifts.colimitLiftHom O[X] B).range)
    {a : O} (ha : a ≠ 0) (ham : a ∈ maximalIdeal O) :
    letI := HenselianExtensionRing.algB hD
    ∀ r : EtaleCohomologyTheory.SL.A O[X] (ResidueField B), r ≠ 0 → ∃ k : ℕ, r ∣ EtaleCohomologyTheory.SL.toA O[X] (ResidueField B) (C a) ^ k := by
  letI := HenselianExtensionRing.algB hD
  intro r hr
  set n := StrictHenselisationLifts.colimitLiftHom O[X] B
  set s := EtaleCohomologyTheory.SL.toA O[X] (ResidueField B)
  set v := B.valuation
  have hy : ((n r : B) : TraitOverAlgebraicClosure.Kbar O) ≠ 0 := fun h => hr (hinj (by rw [map_zero]; exact Subtype.ext h))
  have hvy : 0 < v (n r) := zero_lt_iff.2 (by simpa using hy)
  have hs : ((n (s (C a)) : B) : TraitOverAlgebraicClosure.Kbar O) = algebraMap O[X] (TraitOverAlgebraicClosure.Kbar O) (C a) := HenselianExtensionRing.nn_s hD (C a)
  have hvlt : v (algebraMap O[X] (TraitOverAlgebraicClosure.Kbar O) (C a)) < 1 := (ValuationContentRankOne.lt_iff hD a).2 ham
  obtain ⟨e, he⟩ : ∃ e : ℕ, v (algebraMap O[X] (TraitOverAlgebraicClosure.Kbar O) (C a)) ^ e ≤ v (n r) := by
    rcases (B.valuation_le_one (n r)).lt_or_eq with h1 | h1
    · exact ValuationContentRankOne.rank hD (EtaleCohomologyTheory.Trait.two (O := O) (K := K)) (TraitOverAlgebraicClosure.exists_polynomial_root_algClosure O) hy h1 hvlt
    · exact ⟨0, by rw [pow_zero, h1]⟩
  have hw : (algebraMap O[X] (TraitOverAlgebraicClosure.Kbar O) (C a)) ^ e / (n r : TraitOverAlgebraicClosure.Kbar O) ∈ B := by
    apply B.mem_of_valuation_le_one
    rw [Valuation.map_div, Valuation.map_pow, div_le_one₀ hvy]
    exact he
  have hwL : ((⟨_, hw⟩ : B) : TraitOverAlgebraicClosure.Kbar O) ∈ GaussExtensionGeneratedField.ImageGeneratedSubfield hD := by
    change _ / _ ∈ GaussExtensionGeneratedField.ImageGeneratedSubfield hD
    rw [← hs]
    exact Subfield.div_mem _ (Subfield.pow_mem _ (Subfield.subset_closure (Set.mem_range_self _)) _)
      (Subfield.subset_closure (Set.mem_range_self _))
  obtain ⟨w, hw'⟩ := hL _ hwL
  refine ⟨e, w, hinj ?_⟩
  apply Subtype.ext
  rw [map_pow, map_mul, hw']
  push_cast
  rw [hs]
  field_simp
end Div

theorem rest_of_core (l : ℕ) (h : Core l) : GaussExtensionGeneratedField.Rest l := by
  intro hl O K _ _ _ _ _ _ _ hunit hO B hD htr
  letI := HenselianExtensionRing.algB hD
  obtain ⟨hinj, hL, hint, hdeg⟩ := h hl O K hunit hO B hD htr
  exact ⟨hinj, hint, fun a ha ham => div_of (K := K) hD hinj hL ha ham, hdeg⟩

theorem gaussAlg_of_core (l : ℕ) (h : Core l) : GaussAlg l := GaussExtensionGeneratedField.gaussAlg_of l (rest_of_core l h)

end GaussAlgebraicReduction
end NearbyCycles
end
end
section
open Polynomial IsLocalRing
noncomputable section
namespace NearbyCycles
namespace PolynomialContentUnit

section Cont
variable {O : Type} [CommRing O] [IsDomain O] [PreValuationRing O]

theorem content2 (q0 : O[X][X]) (hq : q0 ≠ 0) :
    ∃ (a : O) (h : O[X][X]) (j : ℕ), a ≠ 0 ∧ q0 = C (C a) * h ∧ h.coeff j ∉ (maximalIdeal O).map C := by
  classical
  let f : ℕ → O := fun n => (q0.coeff n.unpair.1).coeff n.unpair.2
  let s : Finset ℕ := q0.support.biUnion fun j => (q0.coeff j).support.image (Nat.pair j)
  have hf : ∀ j k, f (Nat.pair j k) = (q0.coeff j).coeff k := fun j k => by simp [f, Nat.unpair_pair]
  have hs : ∀ j k, (q0.coeff j).coeff k ≠ 0 → Nat.pair j k ∈ s := fun j k h => by
    refine Finset.mem_biUnion.2 ⟨j, mem_support_iff.2 (fun h0 => h (by rw [h0, coeff_zero])), ?_⟩
    exact Finset.mem_image.2 ⟨k, mem_support_iff.2 h, rfl⟩
  have hne : s.Nonempty := by
    obtain ⟨j, hj⟩ := Finset.nonempty_of_ne_empty (by simpa using hq : q0.support ≠ ∅)
    obtain ⟨k, hk⟩ := Finset.nonempty_of_ne_empty (by simpa using mem_support_iff.1 hj : (q0.coeff j).support ≠ ∅)
    exact ⟨_, hs j k (mem_support_iff.1 hk)⟩
  have hnz : ∀ n ∈ s, f n ≠ 0 := fun n hn => by
    obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.1 hn
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hj
    rw [hf]; exact mem_support_iff.1 hk
  obtain ⟨i0, hi0, hdiv⟩ := ValuationContentRankOne.exists_min_dvd f s hne
  set a := f i0
  have ha : a ≠ 0 := hnz i0 hi0
  have hall : ∀ j k, a ∣ (q0.coeff j).coeff k := fun j k => by
    by_cases h : (q0.coeff j).coeff k = 0
    · rw [h]; exact dvd_zero _
    · rw [← hf]; exact hdiv _ (hs j k h)
  have hC : C (C a) ∣ q0 := (C_dvd_iff_dvd_coeff _ _).2 fun j => (C_dvd_iff_dvd_coeff _ _).2 fun k => hall j k
  obtain ⟨h, hh⟩ := hC
  refine ⟨a, h, i0.unpair.1, ha, hh, fun hm => ?_⟩
  have h1 : (h.coeff i0.unpair.1).coeff i0.unpair.2 = 1 := by
    have := congrArg (fun p : O[X][X] => (p.coeff i0.unpair.1).coeff i0.unpair.2) hh
    simp only [coeff_C_mul] at this
    exact mul_left_cancel₀ ha (this.symm.trans (mul_one _).symm)
  have := (Ideal.mem_map_C_iff.1 hm) i0.unpair.2
  rw [h1] at this
  exact (maximalIdeal.isMaximal O).ne_top ((Ideal.eq_top_iff_one _).2 this)
end Cont


section Unit
variable {O : Type} [CommRing O] [IsDomain O] [PreValuationRing O] {B : ValuationSubring (TraitOverAlgebraicClosure.Kbar O)}
  (hD : ValuationContentRankOne.GaussDom B (algebraMap O[X] (TraitOverAlgebraicClosure.Kbar O)))

theorem unit_poly (y : TraitOverAlgebraicClosure.Kbar O) : letI := HenselianExtensionRing.algB hD;
    ∃ q : (EtaleCohomologyTheory.SL.A O[X] (ResidueField B))[X], (∃ i, IsUnit (q.coeff i)) ∧
      q.eval₂ (B.subtype.comp (StrictHenselisationLifts.colimitLiftHom O[X] B)) y = 0 := by
  letI := HenselianExtensionRing.algB hD
  obtain ⟨q0, hq0, hq0y⟩ := TraitOverAlgebraicClosure.exists_polynomial_root_algClosure O y
  obtain ⟨a, h, j, ha, hh, hj⟩ := content2 q0 hq0
  set s := EtaleCohomologyTheory.SL.toA O[X] (ResidueField B)
  refine ⟨h.map s, ⟨j, ?_⟩, ?_⟩
  · rw [coeff_map]
    by_contra hu
    have hm : s (h.coeff j) ∈ maximalIdeal (EtaleCohomologyTheory.SL.A O[X] (ResidueField B)) := (IsLocalRing.mem_maximalIdeal _).2 hu
    have : h.coeff j ∈ (maximalIdeal (EtaleCohomologyTheory.SL.A O[X] (ResidueField B))).comap s := hm
    rw [HenselianExtensionRing.comap_s hD] at this
    exact hj this
  · have hcomp : (B.subtype.comp (StrictHenselisationLifts.colimitLiftHom O[X] B)).comp s = algebraMap O[X] (TraitOverAlgebraicClosure.Kbar O) :=
      RingHom.ext fun x => HenselianExtensionRing.nn_s hD x
    rw [eval₂_map, hcomp]
    have := hq0y
    rw [hh, eval₂_mul, eval₂_C] at this
    have hne : algebraMap O[X] (TraitOverAlgebraicClosure.Kbar O) (C a) ≠ 0 := fun h0 =>
      ha (C_injective (TraitOverAlgebraicClosure.injective_algebraMap_polynomial_algClosure O (by simpa using h0)))
    exact (mul_eq_zero.1 this).resolve_left hne
end Unit

end PolynomialContentUnit
end NearbyCycles
end
end
section
open Polynomial IsLocalRing
noncomputable section
namespace NearbyCycles
namespace GaussAlgebraicAbsolute

section Val
variable {O K : Type} [CommRing O] [IsDomain O] [PreValuationRing O] [Field K] [IsAlgClosed K] [Algebra O K]
  [IsFractionRing O K] {B : ValuationSubring (TraitOverAlgebraicClosure.Kbar O)} (hD : ValuationContentRankOne.GaussDom B (algebraMap O[X] (TraitOverAlgebraicClosure.Kbar O)))

include K hD in
theorem val_in (x : TraitOverAlgebraicClosure.Kbar O) (hx : x ≠ 0) : ∃ d1 d2 : O, d2 ≠ 0 ∧
    B.valuation x * B.valuation (algebraMap O[X] (TraitOverAlgebraicClosure.Kbar O) (C d2)) =
      B.valuation (algebraMap O[X] (TraitOverAlgebraicClosure.Kbar O) (C d1)) := by
  obtain ⟨q0, hq0, hq0x⟩ := TraitOverAlgebraicClosure.exists_polynomial_root_algClosure O x
  obtain ⟨k, a, b, hk, ha, hb, h⟩ := ValuationContentRankOne.pow_rel hD hx hq0 hq0x
  have hbK : algebraMap O K b ≠ 0 := fun h0 => hb (IsFractionRing.injective O K (by rw [h0, map_zero]))
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap O K a / algebraMap O K b) hk
  obtain ⟨d1, d2, hd2, rfl⟩ := IsFractionRing.div_surjective (A := O) d
  have hd2' : algebraMap O K d2 ≠ 0 := fun h0 =>
    nonZeroDivisors.ne_zero hd2 (IsFractionRing.injective O K (by rw [h0, map_zero]))
  have hO : d1 ^ k * b = d2 ^ k * a := by
    apply IsFractionRing.injective O K
    rw [map_mul, map_mul, map_pow, map_pow]
    rw [div_pow, div_eq_div_iff (pow_ne_zero _ hd2') hbK] at hd
    rw [hd]; ring
  set v := B.valuation
  set ι := algebraMap O[X] (TraitOverAlgebraicClosure.Kbar O)
  have hvb : v (ι (C b)) ≠ 0 := ValuationContentRankOne.ne_zero' hD (C_ne_zero.2 hb)
  have e1 : v (ι (C d1)) ^ k * v (ι (C b)) = (v x * v (ι (C d2))) ^ k * v (ι (C b)) := by
    have : v (ι (C (d1 ^ k * b))) = v (ι (C (d2 ^ k * a))) := by rw [hO]
    simp only [C_mul, C_pow, map_mul, map_pow, Valuation.map_mul, Valuation.map_pow] at this
    rw [this, ← h, mul_pow]; ac_rfl
  have e2 := mul_right_cancel₀ hvb e1
  refine ⟨d1, d2, nonZeroDivisors.ne_zero hd2, ?_⟩
  rcases lt_trichotomy (v x * v (ι (C d2))) (v (ι (C d1))) with hl | hl | hl
  · exact absurd e2 (ne_of_gt (pow_lt_pow_left₀ hl zero_le hk.ne'))
  · exact hl
  · exact absurd e2 (ne_of_lt (pow_lt_pow_left₀ hl zero_le hk.ne'))
end Val

theorem core_of (l : ℕ) (hI : AbsInt) (hDg : AbsDeg l) : GaussAlgebraicReduction.Core l := by
  intro hl O K _ _ _ _ _ _ _ hunit hO B hD htr
  letI := HenselianExtensionRing.algB hD
  haveI : IsIntegrallyClosed O := EtaleCohomologyTheory.Trait.icl (O := O) (K := K)
  haveI : IsFractionRing O K := EtaleCohomologyTheory.Trait.fr (O := O) (K := K)
  haveI : IsAlgClosed K := EtaleCohomologyTheory.Trait.cl (O := O) (K := K)
  haveI := HenselianExtensionRing.shStrict hD
  haveI hcz : CharZero (TraitOverAlgebraicClosure.Kbar O) := by
    have : CharZero O := (algebraMap O K).charZero
    exact charZero_of_injective_algebraMap (TraitOverAlgebraicClosure.injective_algebraMap_polynomial_algClosure O)
  have hinj : Function.Injective (StrictHenselisationLifts.colimitLiftHom O[X] B) := StrictHenselisationInjective.nn_inj (HenselianExtensionRing.polynomialCodRestrict_injective hD)
  have hmax := StrictHenselisationLifts.comap_max (R := O[X]) (B := B)
  have hint : (StrictHenselisationLifts.colimitLiftHom O[X] B).IsIntegral :=
    hI (TraitOverAlgebraicClosure.Kbar O) (EtaleCohomologyTheory.SL.A O[X] (ResidueField B)) B (StrictHenselisationLifts.colimitLiftHom O[X] B) hinj hmax (PolynomialContentUnit.unit_poly hD)
  have hinL : ∀ y : O, algebraMap O[X] (TraitOverAlgebraicClosure.Kbar O) (C y) ∈ GaussExtensionGeneratedField.ImageGeneratedSubfield hD := fun y => by
    rw [← HenselianExtensionRing.nn_s hD]
    exact Subfield.subset_closure ⟨_, rfl⟩
  refine ⟨hinj, fun x hx => ?_, hint, ?_⟩
  · obtain ⟨p, hp, hpx⟩ := hint x
    have hpx' : p.eval₂ (B.subtype.comp (StrictHenselisationLifts.colimitLiftHom O[X] B)) (x : TraitOverAlgebraicClosure.Kbar O) = 0 := by
      have := congrArg B.subtype hpx
      rwa [Polynomial.hom_eval₂, map_zero] at this
    obtain ⟨r, hr⟩ := StrictHenselisationNormal.nn_normal (R0 := O[X]) (B := B) (K' := TraitOverAlgebraicClosure.Kbar O) B.subtype (fun r => rfl) (TraitOverAlgebraicClosure.injective_algebraMap_polynomial_algClosure O)
      (Subtype.val_injective.comp hinj) _ hx p hp hpx'
    exact ⟨r, Subtype.ext hr⟩
  · have hl' : IsUnit ((l : ℕ) : EtaleCohomologyTheory.SL.A O[X] (ResidueField B)) := by
      have := (hunit.map (C : O →+* O[X])).map (EtaleCohomologyTheory.SL.toA O[X] (ResidueField B))
      simpa using this
    have hζ : ∃ ζ ∈ GaussExtensionGeneratedField.ImageGeneratedSubfield hD, IsPrimitiveRoot ζ l := by
      haveI : NeZero (l : K) := ⟨by exact_mod_cast hl.ne_zero⟩
      obtain ⟨ζK, hζK⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K l
      have hint' : IsIntegral O ζK := (hζK.isIntegral hl.pos).tower_top
      obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint'
      have hyp : IsPrimitiveRoot y l :=
        IsPrimitiveRoot.of_map_of_injective (f := algebraMap O K) (by rw [hy]; exact hζK)
          (IsFractionRing.injective O K)
      refine ⟨_, hinL y, hyp.map_of_injective (f := (algebraMap O[X] (TraitOverAlgebraicClosure.Kbar O)).comp C) ?_⟩
      exact (TraitOverAlgebraicClosure.injective_algebraMap_polynomial_algClosure O).comp C_injective
    have hval : ∀ x : TraitOverAlgebraicClosure.Kbar O, x ≠ 0 → ∃ c ∈ GaussExtensionGeneratedField.ImageGeneratedSubfield hD, B.valuation x = B.valuation c := by
      intro x hx
      obtain ⟨d1, d2, hd2, h⟩ := val_in (K := K) hD x hx
      have hne : algebraMap O[X] (TraitOverAlgebraicClosure.Kbar O) (C d2) ≠ 0 := fun h0 =>
        hd2 (C_injective (TraitOverAlgebraicClosure.injective_algebraMap_polynomial_algClosure O (by simpa using h0)))
      have hv : B.valuation (algebraMap O[X] (TraitOverAlgebraicClosure.Kbar O) (C d2)) ≠ 0 := by simpa using hne
      refine ⟨algebraMap O[X] (TraitOverAlgebraicClosure.Kbar O) (C d1) / algebraMap O[X] (TraitOverAlgebraicClosure.Kbar O) (C d2),
        Subfield.div_mem _ (hinL d1) (hinL d2), ?_⟩
      rw [Valuation.map_div, ← h, mul_div_assoc, div_self hv, mul_one]
    exact hDg hl (TraitOverAlgebraicClosure.Kbar O) (EtaleCohomologyTheory.SL.A O[X] (ResidueField B)) B (StrictHenselisationLifts.colimitLiftHom O[X] B) (GaussExtensionGeneratedField.ImageGeneratedSubfield hD) hmax hint
      (fun r => Subfield.subset_closure ⟨r, rfl⟩) hl' hζ hval (GaussExtensionGeneratedField.isAlgebraic_auxiliaryExtension hD)

theorem gaussAlg_abs (l : ℕ) (hI : AbsInt) (hDg : AbsDeg l) : GaussAlg l :=
  GaussAlgebraicReduction.gaussAlg_of_core l (core_of l hI hDg)

end GaussAlgebraicAbsolute
end NearbyCycles
end
end
section
namespace NearbyCycles

theorem gaussAlg (l : ℕ) : GaussAlg l := GaussAlgebraicAbsolute.gaussAlg_abs l absInt (absDeg l)

end NearbyCycles
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality
noncomputable section
namespace NearbyCycles
namespace BidualityProjectiveAffine

variable {Λ : Type} [Field Λ]

theorem biduality_projSpace (l : ℕ) [Coef Λ l 1] (T : DerivedTensorData Λ) : BidualityProjectiveSpace T l :=
  stBidP T (fm1 T) (fm2 T (fm1 T)) (cd Λ) stGeo (stProEt T (fm1 T) (limHom Λ))
    (stBidOpen T (fm1 T) (fm2 T (fm1 T)) (cd Λ))
    (stGlob5 T (fm1 T) (cd Λ) (closedPointSupportedSheaves_holds Λ) (stGlob4 T (fm1 T) (cd Λ) (basic Λ) (cover Λ) (closedPointSupportedSheaves_holds Λ) (noe Λ) (noetherianObject_local Λ)))
    (fin Λ l)

theorem biduality_affineSpace_shift_constant (l : ℕ) [Coef Λ l 1] (T : DerivedTensorData Λ) {κ : Type} [Field κ] [IsAlgClosed κ] (hl : (l : κ) ≠ 0)
    {B : SmallScheme₂} {b : B ⟶ Sp κ} {N : ℕ} {s : Fin N → Γ(B, ⊤)} (h : IsAff b s) {ω : D Λ B} (hω : Sft ω) : T.Bid ω := by
  obtain ⟨j, hj, -⟩ := (stGeo κ N).1 b s h
  obtain ⟨ω₁, hS, hB, x, hx⟩ := ProjectiveSpaceDualityPieces.exists_shiftedUnit_extension j hω
  have := ProjectiveSpaceDualityPieces.quasiSeparated_pp κ N
  have := ProjectiveSpaceDualityPieces.isNoetherian_projectiveSpace κ N
  exact stBidOpen T (fm1 T) (fm2 T (fm1 T)) (cd Λ) j x hx hB (biduality_projSpace l T N κ hl ω₁ hS)

theorem biduality_upperShriek_of_isFinite (T : DerivedTensorData Λ) {X Y : SmallScheme₂} [IsQuasiCompactSeparated Y] [IsNoetherian Y] (ν : X ⟶ Y) [IsFinite ν] {ω' : D Λ X} {P ω : D Λ Y}
    {φ : DerivedArrowOver ν 0 ω' P} {τ : DerivedArrowOver (𝟙 Y) 0 ω P} (hU : IsUp φ τ) (hB' : Bdd ω') (hP : T.Bid ω) : T.Bid ω' := by
  have h3 := fm3 T (fm1 T)
  intro E B π hπ hB
  obtain ⟨E₁, e, he, -, -⟩ := exists_push_integral ν E
  obtain ⟨B₁, b, hb, -, -⟩ := exists_push_integral ν B
  obtain ⟨π₁, hd⟩ := h3.dn_ex φ τ π e b hU.1
  have d1 := (h3.dn_dual φ τ π π₁ e b hU hB' he hb hd).1 hπ
  obtain ⟨c2, d2⟩ := hP π₁ d1 (((pushFin Λ ν).2 b hb).1 hB)
  exact ⟨((pushFin Λ ν).2 e he).2 c2, (h3.dn_dual φ τ _ _ b e hU hB' hb he (h3.dn_flip φ τ π π₁ e b hd)).2 d2⟩

end BidualityProjectiveAffine
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality
noncomputable section
namespace NearbyCycles
namespace DualPairingTransport

variable {Λ : Type} [Field Λ]

theorem dn_up (T : DerivedTensorData Λ) {S SA : SmallScheme₂} (νs : S ⟶ SA) [IsClosedImmersion νs] {oA eA bA : D Λ SA}
    (πA : DerivedArrowOver (𝟙 SA) 0 oA (T.ten eA bA)) {E B : D Λ S} (ρe : DerivedArrowOver νs 0 E eA) (ρb : DerivedArrowOver νs 0 B bA) (he : ρe.IsPush)
    (hb : ρb.IsPush) {ω : D Λ S} {P : D Λ SA} {φ : DerivedArrowOver νs 0 ω P} {τ : DerivedArrowOver (𝟙 SA) 0 oA P} (hU : IsUp φ τ) (hω : Bdd ω) :
    ∃ π : DerivedArrowOver (𝟙 S) 0 ω (T.ten E B), T.IsDirectImagePairing φ τ π πA ρe ρb ∧ (T.IsDual π ↔ T.IsDual πA) := by
  have hp : (T.tn ρe ρb).IsPush := T.fin νs ρe ρb he.isCartesianOfDegree_closed hb
  obtain ⟨v, ⟨u, hu1, hu2⟩, -⟩ := hU.2 (T.tn ρe ρb) hp 0 πA
  have hD : T.IsDirectImagePairing φ τ v πA ρe ρb := ⟨u, hu1, hu2⟩
  exact ⟨v, hD, (fm3 T (fm1 T)).dn_dual φ τ v πA ρe ρb hU hω he hb hD⟩

theorem dn_tr (T : DerivedTensorData Λ) {S SA : SmallScheme₂} (νs : S ⟶ SA) [IsFinite νs] {oA eA bA : D Λ SA}
    {πA : DerivedArrowOver (𝟙 SA) 0 oA (T.ten eA bA)} {o E B : D Λ S} {π₀ : DerivedArrowOver (𝟙 S) 0 o (T.ten E B)} {Ro : D Λ SA}
    {ρo : DerivedArrowOver νs 0 o Ro} (hρo : ρo.IsPush) {τ₀ : DerivedArrowOver (𝟙 SA) 0 oA Ro} {ρe : DerivedArrowOver νs 0 E eA} {ρb : DerivedArrowOver νs 0 B bA}
    (he : ρe.IsPush) (hb : ρb.IsPush) (hD : T.IsDirectImagePairing ρo τ₀ π₀ πA ρe ρb) {ω : D Λ S} {P : D Λ SA} {φ : DerivedArrowOver νs 0 ω P}
    {τ : DerivedArrowOver (𝟙 SA) 0 oA P} (hU : IsUp φ τ) (hω : Bdd ω) :
    ∃ tr : DerivedArrowOver (𝟙 S) 0 ω o, (T.IsDual (tr.comp π₀ (𝟙 S) 0) ↔ T.IsDual πA) := by
  obtain ⟨v, ⟨u, hu1, hu2⟩, -⟩ := hU.2 ρo hρo 0 τ₀
  obtain ⟨u₀, h1, h2⟩ := hD
  have hD' : T.IsDirectImagePairing φ τ (v.comp π₀ (𝟙 S) 0) πA ρe ρb := by
    refine ⟨u.comp u₀ (𝟙 SA) 0, ?_, ?_⟩
    · rw [← NearbyPushforwardPairingOver.comp_assoc_degree_zero₂ φ u u₀ νs (𝟙 SA) νs (by simp) (by simp) (by simp), hu1,
        NearbyPushforwardPairingOver.comp_assoc_degree_zero₂ v ρo u₀ νs νs νs (by simp) (by simp) (by simp), h1,
        ← NearbyPushforwardPairingOver.comp_assoc_degree_zero₂ v π₀ (T.tn ρe ρb) (𝟙 S) νs νs (by simp) (by simp) (by simp)]
    · rw [h2, hu2, NearbyPushforwardPairingOver.comp_assoc_degree_zero₂ τ u u₀ (𝟙 SA) (𝟙 SA) (𝟙 SA) (by simp) (by simp) (by simp)]
  exact ⟨v, (fm3 T (fm1 T)).dn_dual φ τ _ πA ρe ρb hU hω he hb hD'⟩

end DualPairingTransport
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality
noncomputable section
namespace NearbyCycles
namespace PullbackSquareImage
theorem sq_image {X A P : SmallScheme₂} (ν : X ⟶ A) [IsClosedImmersion ν] (j : A ⟶ P) [IsOpenImmersion j] [QuasiCompact (ν ≫ j)] :
    IsPullback (ν ≫ j).toImage ν (ν ≫ j).imageι j := by
  let c : X ⟶ pullback (ν ≫ j).imageι j := pullback.lift (ν ≫ j).toImage ν (Scheme.Hom.toImage_imageι _)
  have e1 : c ≫ pullback.fst _ _ = (ν ≫ j).toImage := pullback.lift_fst _ _ _
  have e2 : c ≫ pullback.snd _ _ = ν := pullback.lift_snd _ _ _
  have : IsOpenImmersion (c ≫ pullback.fst _ _) := by rw [e1]; infer_instance
  have : IsOpenImmersion c := IsOpenImmersion.of_comp c (pullback.fst _ _)
  have : IsClosedImmersion (c ≫ pullback.snd _ _) := by rw [e2]; infer_instance
  have : IsClosedImmersion c := IsClosedImmersion.of_comp c (pullback.snd _ _)
  have hd : Dense (Set.range c) := by
    have d := (ν ≫ j).toImage.denseRange.preimage (pullback.fst (ν ≫ j).imageι j).isOpenEmbedding.isOpenMap
    refine d.mono ?_
    rintro x ⟨y, hy⟩
    exact ⟨y, (pullback.fst (ν ≫ j).imageι j).isOpenEmbedding.injective (by rw [← Scheme.Hom.comp_apply, e1, hy])⟩
  have : Surjective c := ⟨Set.range_eq_univ.1 (by rw [← c.isClosedEmbedding.isClosed_range.closure_eq, hd.closure_eq])⟩
  have : IsIso c := (isIso_iff_isOpenImmersion_and_surjective c).2 ⟨inferInstance, inferInstance⟩
  exact IsPullback.of_iso_pullback ⟨Scheme.Hom.toImage_imageι _⟩ (asIso c) e1 e2
end PullbackSquareImage
open PullbackSquareImage ProjectiveSpaceDualityPieces in
theorem purity_of_bounded (Λ : Type) [Field Λ] (l : ℕ) [Coef Λ l 1] {κ : Type} [Field κ] [IsAlgClosed κ] (hl : (l : κ) ≠ 0) {X A : SmallScheme₂}
    (fA : A ⟶ Sp κ) {N : ℕ} (t : Fin N → Γ(A, ⊤)) (hA : IsAff fA t) (ν : X ⟶ A) [IsClosedImmersion ν] (n : ℕ)
    [SmoothOfRelativeDimension n (ν ≫ fA)] [CompactSpace X] {ω' : D Λ X} {P : D Λ A} (φ : DerivedArrowOver ν 0 ω' P)
    (τ : DerivedArrowOver (𝟙 A) 0 (done Λ A) P) (hU : IsUp φ τ) (hB : Bdd ω') : Sft ω' := by
  obtain ⟨T⟩ := tensorDataExists_holds Λ
  have h1 := fm1 T
  have h3 := fm3 T h1
  obtain ⟨j, hj, wj⟩ := (stGeo κ N).1 fA t hA
  have := quasiSeparated_pp κ N
  have := isNoetherian_projectiveSpace κ N
  have : QuasiCompact (ν ≫ j) := quasiCompact_of_compactSpace _
  have sq := sq_image ν j
  have hg := good_projectiveSpace (Λ := Λ) (k := 1) hl N
  obtain ⟨ω, w, hw⟩ := exists_shift (Λ := Λ) (PP κ N) (2 * N)
  obtain ⟨t₀, ht₀, -⟩ := poincare (Λ := Λ) hl N
  obtain ⟨t₁, ht₁⟩ := perf_shift (e := 0) hw (ht₀ _ hg) (by simp)
  obtain ⟨ωb, Pb, φb, τb, hUb, hBb⟩ := stUp Λ (ν ≫ j).imageι ω (bdd_of_shiftedUnit hw)
  have hbid : T.Bid ωb := BidualityProjectiveAffine.biduality_upperShriek_of_isFinite T _ hUb hBb (BidualityProjectiveAffine.biduality_projSpace l T N κ hl ω ⟨_, w, hw⟩)
  have : CompactSpace (ν ≫ j).image := QuasiCompact.compactSpace_of_compactSpace (ν ≫ j).imageι
  obtain ⟨t', ht'⟩ := perf_up hUb ht₁
  let z : DualizingObject T (ν ≫ j).image := ⟨ωb, t', ht', (hbid (T.un ωb) (h1.isDualUnitMap ωb) ((cd Λ).done _)).1, hbid⟩
  have : SmoothOfRelativeDimension n ((ν ≫ j).toImage ≫ (ν ≫ j).imageι ≫ ProjSpace.π κ N) := by
    rw [← Category.assoc, Scheme.Hom.toImage_imageι, Category.assoc, wj]
    infer_instance
  obtain ⟨w', hw'⟩ := stPure Λ l 1 T κ hl ((ν ≫ j).imageι ≫ ProjSpace.π κ N) ⟨N, _, inferInstance, rfl⟩ z (ν ≫ j).toImage n
  obtain ⟨Bb, bb, hbb, -, -⟩ := exists_push_integral (ν ≫ j).imageι (done Λ _)
  obtain ⟨πb, db⟩ := h3.dn_ex φb τb (T.un ωb) φb bb hUb.1
  have Db := (h3.dn_dual φb τb _ πb φb bb hUb hBb hUb.1 hbb db).1 (h1.isDualUnitMap ωb)
  obtain ⟨b, hbc⟩ := exists_isBC sq bb (DerivedArrowOver.u _) (DerivedArrowOver.cartesianArrow j Bb) (DerivedArrowOver.cst_isCartesianOfDegree _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have hb : b.IsPush := baseChangeAlong_etale _ _ b bb _ _ hbc (bounded_single₂ _) hbb
  obtain ⟨πA, dA⟩ := h3.dn_ex φ τ (T.un ω') φ b hU.1
  have DA := (h3.dn_dual φ τ _ πA φ b hU hB hU.1 hb dA).1 (h1.isDualUnitMap ω')
  obtain ⟨π₁, o₁, -⟩ := h1.overExists πb (DerivedArrowOver.cartesianArrow j ω) (DerivedArrowOver.cartesianArrow j Pb) (DerivedArrowOver.cartesianArrow j Bb) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have D₁ := T.et j π₁ πb _ _ _ (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _) o₁ Db
  obtain ⟨k, c, hc⟩ := shiftedUnit_pullback j (ω := ω) ⟨_, w, hw⟩
  obtain ⟨e, he⟩ := (DA ((derivedEtalePullback Λ j).obj Pb) k).2 (c.comp π₁ (𝟙 A) k)
  have ec : e.IsCartesianOfDegree := (DerivedArrowOver.isPush_iff_isCartesianOfDegree e).1 fun m k' hk M => by
    have hLc := TensorShiftDuality.lcomp_bij hc m k' hk (T.ten M ((derivedEtalePullback Λ j).obj Bb))
    have hcomm : (fun a : DerivedArrowOver (𝟙 A) k' P M => πA.comp (T.tn a (DerivedArrowOver.id _)) (𝟙 A) k') ∘
        (fun a : DerivedArrowOver (𝟙 A) m ((derivedEtalePullback Λ j).obj Pb) M => e.comp a (𝟙 A) k' (by simp) hk) =
        (fun y => c.comp y (𝟙 A) k' (by simp) hk) ∘ fun a => π₁.comp (T.tn a (DerivedArrowOver.id _)) (𝟙 A) m := by
      funext a
      exact TensorShiftDuality.tensor_shift_pairing_eq T.toTD₀ π₁ c e πA he m k' hk a
    exact (Function.Bijective.of_comp_iff' (DA M k') _).1 (hcomm ▸ hLc.comp (D₁ M m))
  have c1 : ((φ.comp e ν k).comp (DerivedArrowOver.cartesianArrow j Pb) (ν ≫ j) k).IsCartesianOfDegree :=
    (hU.1.isCartesianOfDegree_closed.comp ec _ _).comp (DerivedArrowOver.cart_isCartesianOfDegree _ _) _ _
  have c2 : (w'.comp φb (ν ≫ j) (2 * n) (Scheme.Hom.toImage_imageι _)).IsCartesianOfDegree := hw'.comp hUb.1.isCartesianOfDegree_closed _ _
  obtain ⟨a, ha⟩ := (c1.bij (𝟙 X) (ν ≫ j) (Category.id_comp _) (2 * n - k) (2 * n) (by ring) (done Λ X)).2
    (w'.comp φb (ν ≫ j) (2 * n) (Scheme.Hom.toImage_imageι _))
  exact ⟨_, a, DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ (ha ▸ c2) c1⟩
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality
noncomputable section
namespace NearbyCycles
namespace UnshiftUnitNonzero
open EmbeddingExistence₂ AffineClosedFibres NearbyConstantConstructible TensorShiftDuality BidualityProjectiveAffine DualPairingTransport NearbyPairingDirectImage NearbyCycleArrowCartesian NearbyCycleShift ShiftInvariance SmoothNearbyCyclesShift

variable {Λ : Type} [Field Λ] {l : ℕ} [Coef Λ l 1]

theorem exists_unshift {X : SmallScheme₂} (K : D Λ X) (m : ℤ) : ∃ (K₂ : D Λ X) (c : DerivedArrowOver (𝟙 X) m K₂ K), c.IsCartesianOfDegree := by
  have hw : (DerivedArrowOver.ofD (n := -m) (𝟙 ((shiftFunctor (D Λ X) (-m)).obj K)) : DerivedArrowOver (𝟙 X) (-m) K _).IsCartesianOfDegree :=
    DerivedArrowOver.ofD_isCartesianOfDegree_of_isIso _ inferInstance
  obtain ⟨d, hd, -⟩ := hw.exists_inv m (by ring)
  exact ⟨_, d, hd⟩

theorem unit_ne {O K : Type} [CommRing O] [Field K] [Algebra O K] {l : ℕ} (hl : IsUnit (l : O)) : (l : K) ≠ 0 := by
  have := hl.map (algebraMap O K)
  rw [map_natCast] at this
  exact this.ne_zero

theorem unit_ne' {O : Type} [CommRing O] [IsLocalRing O] {l : ℕ} (hl : IsUnit (l : O)) :
    (l : IsLocalRing.ResidueField O) ≠ 0 := by
  have := hl.map (IsLocalRing.residue O)
  rw [map_natCast] at this
  exact this.ne_zero

end UnshiftUnitNonzero
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality
noncomputable section
namespace NearbyCycles
namespace SelfDualityOnModel
open EmbeddingExistence₂ AffineClosedFibres NearbyConstantConstructible TensorShiftDuality BidualityProjectiveAffine DualPairingTransport NearbyPairingDirectImage NearbyCycleArrowCartesian NearbyCycleShift ShiftInvariance SmoothNearbyCyclesShift UnshiftUnitNonzero NearbyPushforwardPairingOver

variable {Λ : Type} [Field Λ] {l : ℕ} [Coef Λ l 1]

theorem dual_part (hL : SmoothLocalAcyclicity Λ l) (hD : NearbyCyclesCommuteDuality Λ l) (T : DerivedTensorData Λ) {O K : Type} [CommRing O] [Field K] [CharZero K]
    [Algebra O K] [Trait O K] (hl : IsUnit (l : O)) (hv : PreValuationRing O) (hnf : ¬ IsField O) {X : SmallScheme₂}
    [IsAffine X] (f : X ⟶ Sp O) [LocallyOfFiniteType f] (Φ : Fib O K f) (n : ℕ) [SmoothOfRelativeDimension n Φ.fG]
    (x : NP T Φ.g Φ.i (T.un (done Λ Φ.G))) :
    ∃ (ω : D Λ Φ.S) (tr : DerivedArrowOver (𝟙 Φ.S) 0 ω x.o.B₀), Bdd ω ∧ T.Bid ω ∧ T.IsDual (tr.comp x.π₀ (𝟙 Φ.S) 0) := by
  have h1 := fm1 T
  have h3 := fm3 T h1
  have hK : IsAlgClosed K := Trait.cl (O := O)
  have hk : IsAlgClosed (IsLocalRing.ResidueField O) := Trait.cl' (K := K)
  obtain ⟨N, ν, hν, hνf⟩ := exists_emb f
  have hAff := isAff_spec O (Fin N)
  let ΦA : Fib O K (specMapOfRingHom₂ (algebraMap O (MvPolynomial (Fin N) O))) := fibOf _
  have := closedK Φ ν hνf
  have := closedS Φ ν hνf
  have hAK := hAff.bc ΦA.sqG
  have hAS := hAff.bc ΦA.sqS
  obtain ⟨hnS, hqS⟩ := noeth_of_isAff hAS
  obtain ⟨hnG, hqG⟩ := noeth_of_isAff hAK
  have := affine_G Φ
  have hsm : SmoothOfRelativeDimension n (nuK Φ ν hνf ≫ ΦA.fG) := by
    rw [show nuK Φ ν hνf ≫ ΦA.fG = Φ.fG from pullback.lift_snd _ _ _]
    infer_instance
  have : Smooth (specMapOfRingHom₂ (algebraMap O (MvPolynomial (Fin N) O))) := by
    have := hAff.smooth
    exact SmoothOfRelativeDimension.smooth N _
  obtain ⟨ω', P', φ', τ, hU, hBω'⟩ := stUp Λ (nuK Φ ν hνf) (done Λ ΦA.G) (bounded_single₂ _)
  obtain ⟨m, w, hw⟩ := purity_of_bounded Λ l (unit_ne (K := K) hl) ΦA.fG _ hAK (nuK Φ ν hνf) n φ' τ hU hBω'
  have hBd : Bdd (done Λ Φ.G) := bounded_single₂ _
  obtain ⟨d, hd, -⟩ := hw.exists_inv (-m) (by ring)
  have hCω' : IsConstructibleComplex ω' := (cd Λ).cart (𝟙 _) d hd (cons_done Φ)
  obtain ⟨Pb, φb, hφb, -, -⟩ := exists_push_integral (nuK Φ ν hνf) (done Λ Φ.G)
  obtain ⟨πA, hDnA⟩ := h3.dn_ex φ' τ (T.un ω') φ' φb hU.1
  have hdA : T.IsDual πA := (h3.dn_dual φ' τ _ πA φ' φb hU hBω' hU.1 hφb hDnA).1 (h1.isDualUnitMap ω')
  have hCP' : IsConstructibleComplex P' := ((pushFin Λ _).2 φ' hU.1).1 hCω'
  have hCPb : IsConstructibleComplex Pb := ((pushFin Λ _).2 φb hφb).1 (cons_done Φ)
  obtain ⟨o'⟩ := NearbyCyclesData.nonempty Φ.g Φ.i hBω'
  obtain ⟨π₁', h₁'⟩ := (o'.hφ 0 0 (by norm_num) (T.ten o'.B₁ x.b.B₁)).2
    ((T.un ω').comp (T.tn o'.φ x.b.φ) Φ.g 0)
  obtain ⟨π₀', h₀'⟩ := ((T.tensor_isCartesian o'.χ x.b.χ o'.hχ x.b.hχ).bij (𝟙 _) Φ.i (by simp) 0 0 (by norm_num) o'.B₀).2
    (o'.χ.comp π₁' Φ.i 0)
  let x' : NP T Φ.g Φ.i (T.un ω') := ⟨o', o', x.b, π₁', h₁'.symm, π₀', h₀'⟩
  obtain ⟨y, R, ρo, τ₀, ρe, ρb, hρo, hρe, hρb, hDnS⟩ :=
    exists_nearbyPairing_pushforward T (wK Φ ν hνf) (sqS Φ ν hνf) x' hBω' hBω' hBd hU.1 hU.1 hφb (bounded_single₂ _) hDnA
  have hdy : T.IsDual y.π₀ := hD T N O K hl hv hnf _ _ hAff ΦA πA y hCP' hCPb hdA
  have hSy : Sft y.o.B₀ := sft_nearbyCycles_of_smooth hL hl hv hnf _ ΦA y.o
  obtain ⟨n0, wA, hwA⟩ := hSy
  obtain ⟨ωS, PS, φs, τs, hUs, hBωS⟩ := stUp Λ (nuS Φ ν hνf) y.o.B₀ (ProjectiveSpaceDualityPieces.bdd_of_shiftedUnit hwA)
  obtain ⟨tr', htr'⟩ := dn_tr T (nuS Φ ν hνf) hρo hρe hρb hDnS hUs hBωS
  have hd' : T.IsDual (tr'.comp x'.π₀ (𝟙 _) 0) := htr'.2 hdy
  obtain ⟨oA2, cY, hcY⟩ := exists_unshift y.o.B₀ m
  obtain ⟨ci, hci, -⟩ := hcY.exists_inv (-m) (by ring)
  have hw2 : (wA.comp ci (𝟙 _) (n0 + -m)).IsCartesianOfDegree := hwA.comp hci _ _
  obtain ⟨ω, P2, φ2, τ2, hU2, hBω⟩ := stUp Λ (nuS Φ ν hνf) oA2 (ProjectiveSpaceDualityPieces.bdd_of_shiftedUnit hw2)
  obtain ⟨v, hv⟩ := up_shift hU2 hUs hcY
  have hBid : T.Bid ω := biduality_upperShriek_of_isFinite T (nuS Φ ν hνf) hU2 hBω (biduality_affineSpace_shift_constant l T (unit_ne' hl) hAS ⟨_, _, hw2⟩)
  obtain ⟨c₁, c₀, hc₁, hc₀⟩ := exists_nearbyCycles_induced_arrows x.o x'.o w
  obtain ⟨e₁, e₀, he₁, he₀⟩ := exists_nearbyCycles_induced_arrows x.e x'.e w
  have hc₀' := (nearbyCycles_induced_isCartesian x.o x'.o hw hc₁ hc₀).2
  have he₀' := (nearbyCycles_induced_isCartesian x.e x'.e hw he₁ he₀).2
  have hrel : (T.un (done Λ Φ.G)).comp (T.tn w (DerivedArrowOver.id (done Λ Φ.G))) (𝟙 _) m (by simp) (by simp) =
      w.comp (T.un ω') (𝟙 _) m (by simp) (by simp) := by
    have e : (DerivedArrowOver.u (𝟙 Φ.G) : DerivedArrowOver (𝟙 Φ.G) 0 (done Λ Φ.G) (done Λ Φ.G)) = DerivedArrowOver.id _ := DerivedArrowOver.cst_id _
    have := T.unitMapNaturality w
    rw [e] at this
    exact this
  have hW := shift_w T hrel x'.ov₁ x.ov₁ hc₁ he₁
  have hS := shift_s T hW x'.ov₀ x.ov₀ hc₀ he₀
  obtain ⟨tr, htr⟩ := (hc₀'.bij (𝟙 Φ.S) (𝟙 Φ.S) (by simp) 0 m (zero_add m) ω).2 (v.comp tr' (𝟙 _) m)
  have htr2 : tr.comp c₀ (𝟙 _) m (by simp) (by simp) = v.comp tr' (𝟙 _) m (by simp) (by simp) := htr
  refine ⟨ω, tr, hBω, hBid, (isDual_pairing_iff_shift T.toTD₀ (tr'.comp x'.π₀ (𝟙 _) 0) hv he₀' (tr.comp x.π₀ (𝟙 _) 0) ?_).1 hd'⟩
  rw [DerivedArrowOver.comp_assoc tr x.π₀ (T.tn e₀ (DerivedArrowOver.id x.b.B₀)) (ef := 𝟙 _) (fg := 𝟙 _) (efg := 𝟙 _) (a := 0) (b := m) (c := m)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hS,
    ← DerivedArrowOver.comp_assoc tr c₀ x'.π₀ (ef := 𝟙 _) (fg := 𝟙 _) (efg := 𝟙 _) (a := m) (b := m) (c := m)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), htr2,
    DerivedArrowOver.comp_assoc v tr' x'.π₀ (ef := 𝟙 _) (fg := 𝟙 _) (efg := 𝟙 _) (a := m) (b := 0) (c := m)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]

end SelfDualityOnModel
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality
noncomputable section
namespace NearbyCycles

theorem ncMod (Λ : Type) [Field Λ] (l : ℕ) [Coef Λ l 1] (hL : SmoothLocalAcyclicity Λ l) (hC : NearbyCyclesConstructible Λ l) (hD : NearbyCyclesCommuteDuality Λ l) :
    NearbyCyclesSelfDualOnModel Λ l := by
  intro T O K _ _ _ _ _ hl hv hnf X _ f _ Φ n _ x
  obtain ⟨h1, h2⟩ := NearbyConstantConstructible.cons_two hC T hl hv hnf f Φ x
  exact ⟨h1, h2, SelfDualityOnModel.dual_part hL hD T hl hv hnf f Φ n x⟩

end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace TraitClosedPoint
open EtaleDuality EtaleDuality.FunctionPullbackUnits EtaleDuality.ProjStandardCharts BlowupChartEquation BlowupAffineChart
variable {O : Type} [CommRing O] [IsDomain O] [IsLocalRing O]

abbrev specClosedPoint : Sp O := IsLocalRing.closedPoint O

theorem allTop (V : (Sp O).Opens) (hV : specClosedPoint ∈ V) (x : Sp O) : x ∈ V := by
  have hs : (x : PrimeSpectrum O) ⤳ IsLocalRing.closedPoint O :=
    (PrimeSpectrum.le_iff_specializes x _).1 (IsLocalRing.le_maximalIdeal (_root_.Ideal.IsPrime.ne_top x.2))
  exact hs.mem_open V.2 hV

theorem exists_factor_of_closedPoint_mem_range {W A : SmallScheme₂} (j : A ⟶ W) [IsOpenImmersion j] (z : Sp O ⟶ W)
    (hz : z specClosedPoint ∈ Set.range j) : ∃ z' : Sp O ⟶ A, z' ≫ j = z := by
  have hr : Set.range z ⊆ Set.range j := by
    rintro _ ⟨x, rfl⟩
    have h1 : IsLocalRing.closedPoint O ∈ z ⁻¹ᵁ j.opensRange := by
      show z _ ∈ (j.opensRange : Set W); rw [Scheme.Hom.coe_opensRange]; exact hz
    have h2 := allTop _ h1 x
    show z x ∈ _
    have : z x ∈ (j.opensRange : Set W) := h2
    rwa [Scheme.Hom.coe_opensRange] at this
  exact ⟨_root_.AlgebraicGeometry.IsOpenImmersion.lift j z hr, IsOpenImmersion.lift_fac j z hr⟩

abbrev eO : Γ(Sp O, ⊤) ≃+* O := (Scheme.ΓSpecIso (.of O)).commRingCatIsoToRingEquiv

theorem eO_gf_eq (a : O) : _root_.NearbyCycles.TraitClosedPoint.eO (gf a) = a := (Scheme.ΓSpecIso (.of O)).inv_hom_id_apply a

variable {S : SmallScheme₂} [IsAffine S] (h : S ⟶ Sp O) (σ : Γ(S, ⊤)) (t : O)

theorem ptC {W : SmallScheme₂} {p : W ⟶ S} {C' : Ch W 2 0 0}
    (hC' : letI := _root_.NearbyCycles.BlowupAffineChart.alg h; C'.IsUniversalBlowup (p ≫ S.isoSpec.hom) (sectionConstPair σ t) Fin.elim0) (z : Sp O ⟶ W) (hz : z ≫ p ≫ h = 𝟙 _)
    (hs : fn (z ≫ p) σ ≠ 0) :
    z specClosedPoint ∈ Set.range (C'.j 0) ↔ fn (z ≫ p) σ ∣ gf t := by
  letI := _root_.NearbyCycles.BlowupAffineChart.alg h
  have et : fn (z ≫ p) (globalConstant h t) = gf t := by
    show fn (z ≫ p) (fn h (gf t)) = _
    rw [← _root_.EtaleDuality.FunctionPullbackUnits.fn_comp, Category.assoc, hz, _root_.EtaleDuality.FunctionPullbackUnits.fn_id]
  have ef : ∀ (A : SmallScheme₂) (z' : Sp O ⟶ A) (j : A ⟶ W) (_ : z' ≫ j = z) (y : Γ(S, ⊤)),
      fn z' (fn (j ≫ p ≫ S.isoSpec.hom) (gf y)) = fn (z ≫ p) y := by
    intro A z' j hj y
    rw [show j ≫ p ≫ S.isoSpec.hom = (j ≫ p) ≫ S.isoSpec.hom by simp, _root_.EtaleDuality.FunctionPullbackUnits.fn_comp (j ≫ p), fn_hom, ← _root_.EtaleDuality.FunctionPullbackUnits.fn_comp, ← hj,
      Category.assoc]
  constructor
  · intro hm
    obtain ⟨z', hz'⟩ := exists_factor_of_closedPoint_mem_range (C'.j 0) z hm
    have e := congrArg (fn z') ((hC'.1 0).2.1 1)
    rw [_root_.EtaleDuality.FunctionPullbackUnits.fn_mul] at e
    change fn z' (C'.c 0 1) * fn z' (fn (C'.j 0 ≫ p ≫ S.isoSpec.hom) (gf σ)) =
      fn z' (fn (C'.j 0 ≫ p ≫ S.isoSpec.hom) (gf (globalConstant h t))) at e
    rw [ef _ z' _ hz', ef _ z' _ hz', et] at e
    exact ⟨fn z' (C'.c 0 1), by rw [← e, _root_.mul_comm]⟩
  · rintro ⟨d, hd⟩
    obtain ⟨i, y, hy⟩ := C'.cov (z specClosedPoint)
    fin_cases i
    · exact ⟨y, hy⟩
    · obtain ⟨z', hz'⟩ := exists_factor_of_closedPoint_mem_range (C'.j 1) z ⟨y, hy⟩
      have e := congrArg (fn z') ((hC'.1 1).2.1 0)
      rw [_root_.EtaleDuality.FunctionPullbackUnits.fn_mul] at e
      change fn z' (C'.c 1 0) * fn z' (fn (C'.j 1 ≫ p ≫ S.isoSpec.hom) (gf (globalConstant h t))) =
        fn z' (fn (C'.j 1 ≫ p ≫ S.isoSpec.hom) (gf σ)) at e
      rw [ef _ z' _ hz', ef _ z' _ hz', et, hd] at e
      have hdom : IsDomain Γ(Sp O, ⊤) := _root_.NearbyCycles.TraitClosedPoint.eO.symm.toMulEquiv.isDomain _
      have hu : IsUnit (fn z' (C'.c 1 0)) := by
        refine isUnit_iff_exists_inv.2 ⟨d, ?_⟩
        have e2 : fn (z ≫ p) σ * (fn z' (C'.c 1 0) * d) = fn (z ≫ p) σ * 1 := by
          rw [mul_one]; nth_rw 2 [← e]; ring
        exact mul_left_cancel₀ hs e2
      have hb := (isUnit_fn z' _).1 hu specClosedPoint
      have hz1 : C'.j 1 (z' specClosedPoint) = z specClosedPoint := by
        rw [← Scheme.Hom.comp_apply, hz']
      rw [← hz1]
      exact (C'.ov 1 0 _).2 hb
end TraitClosedPoint
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace ResidueFieldClosedPointMap
open EtaleDuality EtaleDuality.FunctionPullbackUnits BlowupChartEquation BlowupAffineChart TraitClosedPoint

theorem appLE_top {X Y : SmallScheme₂} (f : X ⟶ Y) (h : ⊤ ≤ f ⁻¹ᵁ ⊤) (s : Γ(Y, ⊤)) : (f.appLE ⊤ ⊤ h) s = f.appTop s := by
  show (f.appLE ⊤ (f ⁻¹ᵁ ⊤) le_rfl) s = _
  rw [Scheme.Hom.appLE_eq_app]; rfl

abbrev cpK (O : Type) [CommRing O] [IsLocalRing O] : Sp (IsLocalRing.ResidueField O) :=
  IsLocalRing.closedPoint (IsLocalRing.ResidueField O)

theorem spm_residue_closedPoint {O : Type} [CommRing O] [IsLocalRing O] : specMapOfRingHom₂ (IsLocalRing.residue O) (cpK O) = (specClosedPoint : Sp O) :=
  IsLocalRing.comap_closedPoint (IsLocalRing.residue O)
end ResidueFieldClosedPointMap
open ChartDivisibilityExistence FlatTorsionFree TraitGenericPointRange BlowupGenericClosure BlowupModification BlowupFlatness BlowupUniversalProperty BlowupClosureDivisibility BlowupChartEquation BlowupAffineChart TraitClosedPoint ResidueFieldClosedPointMap EtaleDuality EtaleDuality.FunctionPullbackUnits

theorem blLoc (Λ : Type) [CommRing Λ] (l : ℕ) {k : ℕ} [Coef Λ l k] : AffineBlowupFlatPart Λ l := by
  intro O K _ _ _ _ _ hl _ ν U _ σ t t₀ ht ht₀ hσ
  have : IsDomain O := Trait.dom (K := K)
  obtain ⟨π, hπ, hπu, hv⟩ := piE ν
  have hn : IsUnit ((l ^ k : ℕ) : Γ(U.M, ⊤)) := by
    have h1 := hl.map (U.f.appTop.hom.comp (Scheme.ΓSpecIso (.of O)).inv.hom)
    rw [map_natCast] at h1
    rw [Nat.cast_pow]
    exact h1.pow k
  obtain ⟨W, p, C, hC, hPr, hpbc, hqc, hsep, hloft, hiso⟩ := exW Λ hn ![σ, globalConstant U.f t]
  let Zc : U.M.Opens := U.M.basicOpen σ ⊔ U.M.basicOpen (globalConstant U.f t)
  have hZ : (Zc : Set U.M) = (Zer ![σ, globalConstant U.f t])ᶜ := by
    ext x
    simp only [Zc, TopologicalSpace.Opens.coe_sup, Set.mem_union, SetLike.mem_coe, Set.mem_compl_iff, Zer,
      Set.mem_setOf_eq, not_forall, not_not, Fin.exists_fin_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one]
  have : IsIso (p ∣_ Zc) := hiso Zc hZ
  have hDσ : ∀ z, U.f z ∈ (Sp O).basicOpen (gf π) → z ∈ U.M.basicOpen σ := by
    intro z hz
    have h1 : U.f z ∈ (Sp O).basicOpen (gf t₀) := dPi ν hπ hv t₀ ht₀ hz
    have h2 : z ∈ U.M.basicOpen (fn U.f (gf t₀)) := by rw [basicOpen_fn]; exact h1
    obtain ⟨c, hc⟩ := hσ
    change z ∈ U.M.basicOpen (globalConstant U.f t₀) at h2
    rw [hc, Scheme.basicOpen_mul] at h2
    exact h2.1
  have hZπ : ∀ z, U.f z ∈ (Sp O).basicOpen (gf π) → z ∈ Zc := fun z hz ↦ Or.inl (hDσ z hz)
  have hZ' : ∀ w, U.g w ∈ Zc := fun w ↦ hZπ _ (by
    have e : U.f (U.g w) = specMapOfRingHom₂ (algebraMap O K) (U.fG w) := by
      rw [← Scheme.Hom.comp_apply, U.sq.w]; rfl
    rw [e]; exact genericPoint_mem_basicOpen π hπ _)
  refine ⟨blowUpClosureModification U p Zc hZ' hpbc hπ hπu, locallyComparable_blowUpClosure U p σ t C hC π, fun T q hf hD ↦ ?_, flatB U p ν hπ hv, ?_⟩
  · have : Flat (q ≫ U.f) := hf
    exact existsUnique_lift_blowUpClosure U p Zc hπ hZπ σ t C hC q hD
  obtain ⟨C', hC'⟩ := chT U.f σ t hC
  obtain ⟨m, hm, hmw⟩ := chartB U.f σ t hC' (bι U p π)
  refine ⟨bι U p π ⁻¹ᵁ (C'.j 0).opensRange, m, ?_, hm, ?_, fun y ↦ ?_⟩
  · intro x hx
    rw [_root_.NearbyCycles.IntegralModel₂.sp, compl_compl] at hx
    obtain ⟨b, rfl⟩ := hx
    show bι U p π _ ∈ ((C'.j 0).opensRange : Set W)
    rw [Scheme.Hom.coe_opensRange]
    refine mem_chart_zero_of_isUnit U.f σ t hC' _ (hDσ _ ?_)
    have e : U.f (p (bι U p π (pullback.fst (bf U p π) (specMapOfRingHom₂ (algebraMap O K)) b))) =
        specMapOfRingHom₂ (algebraMap O K) (pullback.snd (bf U p π) (specMapOfRingHom₂ (algebraMap O K)) b) := by
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply,
        ← pullback.condition]
    rw [e]; exact genericPoint_mem_basicOpen π hπ _
  · rw [hmw]; simp only [Category.assoc]
  · obtain ⟨y1, hy⟩ := y
    replace hy : y1 ≫ bι U p π ≫ p ≫ U.f = 𝟙 _ := hy
    set z := y1 ≫ bι U p π with hzdef
    have hz : z ≫ p ≫ U.f = 𝟙 _ := by rw [hzdef, Category.assoc]; exact hy
    have ht0 : fn (z ≫ p) (globalConstant U.f t₀) = gf t₀ := by
      show fn (z ≫ p) (fn U.f (gf t₀)) = _
      rw [← _root_.EtaleDuality.FunctionPullbackUnits.fn_comp, Category.assoc, hz, _root_.EtaleDuality.FunctionPullbackUnits.fn_id]
    have hs : fn (z ≫ p) σ ≠ 0 := by
      intro h0
      obtain ⟨c, hc⟩ := hσ
      have h1 := congrArg (fn (z ≫ p)) hc
      rw [ht0, _root_.EtaleDuality.FunctionPullbackUnits.fn_mul, h0, zero_mul] at h1
      apply ht₀
      have h2 := congrArg _root_.NearbyCycles.TraitClosedPoint.eO h1
      rwa [eO_gf_eq, map_zero] at h2
    have hp : (specMapOfRingHom₂ (IsLocalRing.residue O) ≫ y1) (cpK O) = y1 specClosedPoint := by
      rw [Scheme.Hom.comp_apply, spm_residue_closedPoint]
    have hmem : bι U p π ((specMapOfRingHom₂ (IsLocalRing.residue O) ≫ y1) (cpK O)) ∈
        ((C'.j 0).opensRange : Set W) ↔ z specClosedPoint ∈ Set.range (C'.j 0) := by
      rw [hp, Scheme.Hom.coe_opensRange]; rfl
    have hev : ∀ hh, (Scheme.ΓSpecIso (.of O)).hom ((y1 ≫ bι U p π ≫ p).appLE ⊤ ⊤ hh σ) = _root_.NearbyCycles.TraitClosedPoint.eO (fn (z ≫ p) σ) := by
      intro hh; rw [appLE_top]; rfl
    refine (hmem.trans (ptC U.f σ t hC' z hz hs)).trans ?_
    have hs' : _root_.NearbyCycles.TraitClosedPoint.eO (fn (z ≫ p) σ) ≠ 0 := (map_ne_zero_iff _ _root_.NearbyCycles.TraitClosedPoint.eO.injective).2 hs
    have key : fn (z ≫ p) σ ∣ gf t ↔ ν.v (_root_.NearbyCycles.TraitClosedPoint.eO (fn (z ≫ p) σ)) ≤ ν.v t := by
      rw [← ν.dvd _ _ hs' ht]
      conv_rhs => rw [← eO_gf_eq t]
      exact (map_dvd_iff (_root_.NearbyCycles.TraitClosedPoint.eO (O := O))).symm
    convert key using 3
    exact hev _
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality MiddleDegreeVanishing
noncomputable section
namespace NearbyCycles
namespace NearbyCycleModelAssembly
variable {Λ : Type} [Field Λ]
theorem hook {G X S B Bs : SmallScheme₂} (g : G ⟶ X) (i : S ⟶ X) (π : B ⟶ X) (g' : G ⟶ B) (hg : g' ≫ π = g) (q : Bs ⟶ B)
    (p : Bs ⟶ S) (sq : IsPullback q p π i) {K' : D Λ B} (φ : DerivedArrowOver g' 0 (done Λ G) K') (hφ : φ.IsPush)
    (xb : NearbyCyclesData g i (done Λ G)) (ψb : DerivedArrowOver p 0 ((derivedEtalePullback Λ q).obj K') xb.B₀)
    (hκ : ∀ κB : DerivedArrowOver π 0 K' xb.B₁, φ.comp κB g 0 hg = xb.φ →
      ψb.comp xb.χ (q ≫ π) 0 sq.w.symm = (DerivedArrowOver.cartesianArrow q K').comp κB (q ≫ π) 0)
    (U : B.Opens) (hgU : Set.range g' ⊆ U) {E : D Λ S} (a : DerivedArrowOver (𝟙 S) 0 xb.B₀ E)
    (H : ∀ ⦃Us : SmallScheme₂⦄ (gU : G ⟶ U) (hgu : gU ≫ U.ι ≫ π = g) (iU : Us ⟶ U) (us : Us ⟶ S) (hs : us ≫ i = iU ≫ U.ι ≫ π)
      (y : NearbyCyclesData gU iU (done Λ G)) (κ₁ : DerivedArrowOver (U.ι ≫ π) 0 y.B₁ xb.B₁) (κ : DerivedArrowOver us 0 y.B₀ xb.B₀),
      y.φ.comp κ₁ g 0 hgu = xb.φ → κ.comp xb.χ (iU ≫ U.ι ≫ π) 0 hs = y.χ.comp κ₁ (iU ≫ U.ι ≫ π) 0 →
      κ.comp a us 0 = 0) :
    ((DerivedArrowOver.cartesianArrow (q ⁻¹ᵁ U).ι ((derivedEtalePullback Λ q).obj K')).comp ψb ((q ⁻¹ᵁ U).ι ≫ p) 0).comp a ((q ⁻¹ᵁ U).ι ≫ p) 0 = 0 := by
  have hr1 : Set.range g' ⊆ Set.range U.ι := by rw [Scheme.Opens.range_ι]; exact hgU
  let gU : G ⟶ U := IsOpenImmersion.lift U.ι g' hr1
  have hgU' : gU ≫ U.ι = g' := IsOpenImmersion.lift_fac _ _ _
  have hr2 : Set.range ((q ⁻¹ᵁ U).ι ≫ q) ⊆ Set.range U.ι := by
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Opens.range_ι, Scheme.Hom.comp_apply]
    exact z.2
  let iU : (q ⁻¹ᵁ U : SmallScheme₂) ⟶ U := IsOpenImmersion.lift U.ι ((q ⁻¹ᵁ U).ι ≫ q) hr2
  have hiU : iU ≫ U.ι = (q ⁻¹ᵁ U).ι ≫ q := IsOpenImmersion.lift_fac _ _ _
  have hgu : gU ≫ U.ι ≫ π = g := by rw [← Category.assoc, hgU', hg]
  have hs : ((q ⁻¹ᵁ U).ι ≫ p) ≫ i = iU ≫ U.ι ≫ π := by
    rw [Category.assoc, ← sq.w, ← Category.assoc, ← hiU, Category.assoc]
  have hK : Bdd (done Λ G) := bounded_single₂ _
  obtain ⟨Y1, φy, hφy⟩ := NearbyPushforwardPairingOver.push_ex gU hK
  obtain ⟨ξ, hξ⟩ := (hφy.bij U.ι g' hgU' 0 0 (add_zero 0) K').2 φ
  simp only at hξ
  have hξp : ξ.IsPush := by
    rw [← hξ] at hφ
    exact DerivedArrowOver.IsPush.of_comp hgU' (add_zero 0) hφ hφy
  have hξc : ξ.IsCartesianOfDegree := hξp.isCartesianOfDegree_open (hφy.bdd hK)
  obtain ⟨χ, hχ⟩ := (hξc.bij iU ((q ⁻¹ᵁ U).ι ≫ q) hiU 0 0 (add_zero 0)
    ((derivedEtalePullback Λ (q ⁻¹ᵁ U).ι).obj ((derivedEtalePullback Λ q).obj K'))).2
    ((DerivedArrowOver.cartesianArrow (q ⁻¹ᵁ U).ι ((derivedEtalePullback Λ q).obj K')).comp (DerivedArrowOver.cartesianArrow q K') ((q ⁻¹ᵁ U).ι ≫ q) 0)
  simp only at hχ
  have hχc : χ.IsCartesianOfDegree := by
    have h1 : ((DerivedArrowOver.cartesianArrow (q ⁻¹ᵁ U).ι ((derivedEtalePullback Λ q).obj K')).comp (DerivedArrowOver.cartesianArrow q K') ((q ⁻¹ᵁ U).ι ≫ q) 0).IsCartesianOfDegree :=
      DerivedArrowOver.IsCartesianOfDegree.comp (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _) rfl (by norm_num)
    rw [← hχ] at h1
    exact DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ h1 hξc
  obtain ⟨κB, hκB⟩ := (hφ.bij π g hg 0 0 (add_zero 0) xb.B₁).2 xb.φ
  simp only at hκB
  let y : NearbyCyclesData gU iU (done Λ G) := ⟨Y1, φy, hφy, _, χ, hχc⟩
  refine H gU hgu iU _ hs y (ξ.comp κB (U.ι ≫ π) 0) _ ?_ ?_
  · show φy.comp (ξ.comp κB (U.ι ≫ π) 0) g 0 hgu = xb.φ
    rw [← NearbyPushforwardPairingOver.comp_assoc_degree_zero₂ φy ξ κB g' (U.ι ≫ π) g hgU' rfl hg, hξ, hκB]
  · show ((DerivedArrowOver.cartesianArrow (q ⁻¹ᵁ U).ι ((derivedEtalePullback Λ q).obj K')).comp ψb ((q ⁻¹ᵁ U).ι ≫ p) 0).comp xb.χ (iU ≫ U.ι ≫ π) 0 hs =
      χ.comp (ξ.comp κB (U.ι ≫ π) 0) (iU ≫ U.ι ≫ π) 0
    have e1 : (q ⁻¹ᵁ U).ι ≫ q ≫ π = iU ≫ U.ι ≫ π := by rw [← Category.assoc, ← hiU, Category.assoc]
    rw [NearbyPushforwardPairingOver.comp_assoc_degree_zero₂ (DerivedArrowOver.cartesianArrow (q ⁻¹ᵁ U).ι ((derivedEtalePullback Λ q).obj K')) ψb xb.χ ((q ⁻¹ᵁ U).ι ≫ p) (q ≫ π) (iU ≫ U.ι ≫ π) rfl
      sq.w.symm hs, hκ κB hκB,
      ← NearbyPushforwardPairingOver.comp_assoc_degree_zero₂ (DerivedArrowOver.cartesianArrow (q ⁻¹ᵁ U).ι ((derivedEtalePullback Λ q).obj K')) (DerivedArrowOver.cartesianArrow q K') κB ((q ⁻¹ᵁ U).ι ≫ q) (q ≫ π)
        (iU ≫ U.ι ≫ π) rfl rfl (by rw [Category.assoc]; exact e1), ← hχ,
      NearbyPushforwardPairingOver.comp_assoc_degree_zero₂ χ ξ κB ((q ⁻¹ᵁ U).ι ≫ q) (U.ι ≫ π) (iU ≫ U.ι ≫ π) hiU rfl (by rw [Category.assoc]; exact e1)]
end NearbyCycleModelAssembly
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality MiddleDegreeVanishing IsLocalRing
noncomputable section
namespace NearbyCycles
variable (Λ : Type) [Field Λ] (l : ℕ) [Coef Λ l 1]
theorem affineGlobalFunctionCase_of_zerosInSpecialFibre (hFib : AffineSpecialFibreProperties l) (hBC : NearbyCupProductBaseChange Λ) (hPV : PushforwardVanishesOn Λ) (hPC : PushforwardCartesianAt Λ) (hSI : SupportedTargetArrowInjective Λ)
    (hGeo : ZerosInSpecialFibre l) (hM : NearbyCyclesSelfDualOnModel Λ l) (hV : ArrowToNearbyCyclesLocalVanishing l Λ) : AffineGlobalFunctionCase Λ l (ModuleCat.of Λ Λ) := by
  intro O K _ _ _ _ _ hl hLift hVR hNF X _ f _ Φ n _ σ t₀ ht₀ hσ
  obtain ⟨hQS, hNoe, hLFT, hl0⟩ := hFib O K hl hLift f Φ
  haveI := hQS
  haveI := hNoe
  haveI := hLFT
  haveI : IsAlgClosed (ResidueField O) := Trait.cl' (K := K)
  haveI : IsQuasiCompactSeparated X := ⟨inferInstance, inferInstance⟩
  let T : DerivedTensorData Λ := Classical.choice (tensorDataExists_holds Λ)
  obtain ⟨x⟩ := NP.nonempty T Φ.g Φ.i (T.un (done Λ Φ.G)) (bounded_single₂ _) (bounded_single₂ _) (bounded_single₂ _)
  obtain ⟨hcb, -, ω, tr, hω, hBid, hdual⟩ := hM T O K hl hVR hNF f Φ n x
  haveI : QuasiCompact (Φ.S.basicOpen (fn Φ.i σ)).ι := inferInstance
  have hF : ∀ ⦃K₀ : D Λ (Φ.S.basicOpen (fn Φ.i σ))⦄ ⦃L : D Λ Φ.S⦄ (φ : DerivedArrowOver (Φ.S.basicOpen (fn Φ.i σ)).ι 0 K₀ L),
      φ.IsPush → IsConstructibleComplex K₀ → IsConstructibleComplex L :=
    fun K₀ L φ hφ hK => mainF6 Λ l (ResidueField O) hl0 Φ.fS (Φ.S.basicOpen (fn Φ.i σ)).ι φ hφ hK
  obtain ⟨E, a, P, ρ, μ, hEc, hEv, hρ, hμ, hμe⟩ :=
    LocalLiftFirstReduction.stepOne T (cd Λ) (Φ.S.basicOpen (fn Φ.i σ)).ι hF tr x.π₀ hω hBid hdual hcb
  obtain ⟨t, ht, htm, hLoc⟩ := hV O K hl hLift hVR hNF f Φ σ t₀ ht₀ hσ x.b a hEc
    (UnitFibreVanishing.res_zero (Φ.S.basicOpen (fn Φ.i σ)).ι hEv a)
  refine ⟨t, ht, htm, ?_⟩
  intro B _ π g' hπ hpb U τ _ hgU hτ K' φ hφ
  have hg : g' ≫ π = Φ.g := by simpa using hpb.w
  have hK : Bdd K' := hφ.bdd (bounded_single₂ _)
  obtain ⟨Bs, q, p, sq, π', ψo, ψe, ψb, hψo, hψe, -, hov, hκ⟩ := hBC T Φ.g Φ.i π g' hπ hg x φ hφ
  have hci : IsClosedImmersion Φ.i :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsClosedImmersion) Φ.sqS.flip
      (IsClosedImmersion.spec_of_surjective _ residue_surjective)
  haveI : IsClosedImmersion q :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsClosedImmersion) sq.flip hci
  obtain ⟨JB, PB, RB, hsubB, -, -, -⟩ := exists_res_tri (T := (U : Set B)ᶜ) U.isOpen.isClosed_compl K'
  have hloc := NearbyCycleModelAssembly.hook Φ.g Φ.i π g' hg q p sq φ hφ x.b ψb hκ U hgU a
    (fun Us gU hgu iU us hs y κ₁ κ h1 h2 => hLoc (U.ι ≫ π) τ gU hgu iU us hs
      (by rw [Category.assoc]; exact hτ) y κ₁ κ h1 h2)
  have hWq : ∀ b : B, π b ∈ SectionZeroSet σ → b ∈ Set.range q := by
    intro b hb
    obtain ⟨s, hs⟩ := hGeo O K hl hLift f Φ σ t₀ ht₀ hσ hb
    obtain ⟨z, hz1, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := π) (g := Φ.i) b s hs.symm
    refine ⟨sq.isoPullback.inv z, ?_⟩
    rw [← Scheme.Hom.comp_apply, IsPullback.isoPullback_inv_fst, hz1]
  have hVW : ∀ z : Bs, p z ∈ Set.range (Φ.S.basicOpen (fn Φ.i σ)).ι → π (q z) ∉ SectionZeroSet σ := by
    intro z hz
    rw [Scheme.Opens.range_ι] at hz
    have e : π (q z) = Φ.i (p z) := by rw [← Scheme.Hom.comp_apply, sq.w, Scheme.Hom.comp_apply]
    rw [e]
    intro hZ
    apply hZ
    have hz' : p z ∈ Φ.i ⁻¹ᵁ X.basicOpen σ := by rw [Scheme.preimage_basicOpen]; exact hz
    exact hz'
  have hVc : IsClosed (Set.range (Φ.S.basicOpen (fn Φ.i σ)).ι)ᶜ :=
    (Φ.S.basicOpen (fn Φ.i σ)).ι.isOpenEmbedding.isOpen_range.isClosed_compl
  have hH := DualVanishing.stepThree T hPV π Φ.i q p sq hπ hK (SectionZeroSet σ) hWq _ hVW U RB.a hsubB tr x.π₀ a ρ hρ hVc μ hμ hμe
    π' ψo hψo ψe hψe ψb hov hloc
  exact CartesianChainBoundedness.stepFour hPV hPC hSI π hπ hK (SectionZeroSet σ) (X.basicOpen σ).isOpen.isClosed_compl U RB.a hsubB hH
end NearbyCycles
end
end
section
open EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
theorem affineGlobalFunctionCase_of_selfDual (Λ : Type) [Field Λ] (l : ℕ) [Coef Λ l 1] (hM : NearbyCyclesSelfDualOnModel Λ l) (hV : ArrowToNearbyCyclesLocalVanishing l Λ) :
    AffineGlobalFunctionCase Λ l (ModuleCat.of Λ Λ) :=
  affineGlobalFunctionCase_of_zerosInSpecialFibre Λ l (czFib l) (nearbyCupProductBaseChange_holds Λ) (czPushVan Λ) (czPushCart Λ) (czSuppInj Λ) (czGeo l) hM hV
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality IsLocalRing
noncomputable section
namespace NearbyCycles
theorem ncMod_of (Λ : Type) [Field Λ] (l : ℕ) [h : Coef Λ l 1] (hB : ConstructibleLimitFiniteLevel Λ l) : NearbyCyclesConstructible Λ l ∧ NearbyCyclesCommuteDuality Λ l ∧ NearbyCyclesSelfDualOnModel Λ l := by
  have hG := projectiveChartGeometry_of_gauss l (gaussAlg l) h.pr
  have hT := towerDescentConstructibleDual_of_twA_twB Λ l (primeToEllCoveringRetraction Λ l) hB
  have hC := ncCons Λ l hG (glC_holds Λ l) (integralMapPullbackInvariance₂ Λ) hT
  have hD := ncDual Λ l hG (glD_holds Λ l) (integralMapPullbackInvariance₂ Λ) hT (smoothLocalAcyclicity₂ Λ l) hC
  exact ⟨hC, hD, ncMod Λ l (smoothLocalAcyclicity₂ Λ l) hC hD⟩
theorem coef_zmod (l : ℕ) [h : Fact l.Prime] : Coef (ZMod l) l 1 :=
  { pr := h.out, pos := one_pos, iso := ⟨by rw [pow_one]⟩ }
theorem pzV_of_rest (Λ : Type) [CommRing Λ] (l k : ℕ) [hΛ : Coef Λ l k] [Fact l.Prime] (hP : PieceCalculus Λ) (hA : ModelProperties Λ l)
    (hM : ModEx Λ l) (hB : ConstructibleLimitFiniteLevel (ZMod l) l) (hV : ArrowToNearbyCyclesLocalVanishing l (ZMod l)) (hR : CoefficientChangeAlongSurjection Λ) : PzV Λ l :=
  have := coef_zmod l
  pzV_from Λ l k hA hM (dieApi Λ) (dieFin Λ hP) hR (affineGlobalFunctionCase_of_selfDual (ZMod l) l (ncMod_of (ZMod l) l hB).2.2 hV) fun N hC =>
    PushforwardComparisonArrow.stepZ_of l N (dieApi Λ) hA (flatZ_of_modelProperties Λ l hA) hM (stepAf Λ l N (dieApi Λ) hC (flatZ_of_modelProperties Λ l hA) (blLoc Λ l) hA) (resMd Λ l N hA)
end NearbyCycles
end
end
