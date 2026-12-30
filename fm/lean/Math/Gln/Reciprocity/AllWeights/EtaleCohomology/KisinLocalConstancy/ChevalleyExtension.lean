import Mathlib
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section

open Function

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties

variable {M Ω : Type} [Field M] [Field Ω] [Algebra M Ω]

namespace Valuation

open Polynomial

theorem mem_nonunits_comap {K L : Type} [Field K] [Field L] (O : ValuationSubring L) (f : K →+* L) (x : K) :
    x ∈ (O.comap f).nonunits ↔ f x ∈ O.nonunits := by
  simp [ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_comap]

theorem mul_mem_nonunits {O : ValuationSubring Ω} {a x : Ω} (ha : a ∈ O.nonunits) (hx : x ∈ O) :
    a * x ∈ O.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff] at ha ⊢
  rw [map_mul]
  exact (mul_le_of_le_one_right' ((O.valuation_le_one_iff x).mpr hx)).trans_lt ha

theorem mem_of_isIntegral {V : ValuationSubring M} {O : ValuationSubring Ω}
    (h : O.comap (algebraMap M Ω) = V) {x : Ω} (hx : IsIntegral V x) : x ∈ O := by
  let f : V →+* O := (algebraMap V Ω).codRestrict O fun a => by
    have : (a : M) ∈ O.comap (algebraMap M Ω) := h ▸ a.2
    exact this
  have hx' : IsIntegral O x := hx.map_of_comp_eq f (RingHom.id Ω) (by ext; rfl)
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hx'
  exact y.2

theorem exists_denominator_aux {R : Type} [CommRing R] [Algebra R Ω] {O : ValuationSubring Ω} {x : Ω} (hx : x ∈ O)
    (n : ℕ) : ∀ p : (integralClosure R Ω)[X], p.natDegree ≤ n → aeval x p = 0 →
      (∃ i, (p.coeff i : Ω) ∉ O.nonunits) →
      ∃ s : integralClosure R Ω, (s : Ω) ∉ O.nonunits ∧ IsIntegral R ((s : Ω) * x) := by
  induction n with
  | zero =>
    rintro p hp h0 ⟨i, hi⟩
    exfalso
    rw [eq_C_of_natDegree_le_zero hp] at h0 hi
    rw [aeval_C] at h0
    have h1 : p.coeff 0 = 0 := Subtype.ext h0
    rw [h1] at hi
    simp at hi
  | succ n ih =>
    rintro p hp h0 ⟨i, hi⟩
    by_cases hn : p.natDegree ≤ n
    · exact ih p hn h0 ⟨i, hi⟩
    have hd : p.natDegree = n + 1 := by omega
    have hint : IsIntegral R ((p.leadingCoeff : Ω) * x) :=
      isIntegral_trans (A := integralClosure R Ω) _ (isIntegral_leadingCoeff_smul p x h0)
    by_cases ha : (p.leadingCoeff : Ω) ∈ O.nonunits
    swap
    · exact ⟨_, ha, hint⟩
    refine ih (p.eraseLead + monomial n ⟨_, hint⟩) ?_ ?_ ⟨i, ?_⟩
    · refine (natDegree_add_le _ _).trans (max_le ?_ (natDegree_monomial_le _))
      have := eraseLead_natDegree_le p
      omega
    · rw [← eraseLead_add_monomial_natDegree_leadingCoeff p, map_add, aeval_monomial, hd] at h0
      rw [map_add, aeval_monomial, ← h0]
      change _ + (p.leadingCoeff : Ω) * x * x ^ n = _ + (p.leadingCoeff : Ω) * x ^ (n + 1)
      ring
    · have hne : i ≠ p.natDegree := by
        rintro rfl
        exact hi ha
      rw [coeff_add, eraseLead_coeff_of_ne _ hne, coeff_monomial]
      intro hmem
      apply hi
      split_ifs at hmem
      · have := sub_mem hmem (mul_mem_nonunits ha hx)
        simpa using this
      · simpa using hmem

theorem exists_denominator [Algebra.IsAlgebraic M Ω] (V : ValuationSubring M) {O : ValuationSubring Ω}
    {x : Ω} (hx : x ∈ O) :
    ∃ s : integralClosure V Ω, (s : Ω) ∉ O.nonunits ∧ IsIntegral V ((s : Ω) * x) := by
  obtain ⟨m, hm0, hm⟩ := Algebra.IsAlgebraic.isAlgebraic (R := M) x
  obtain ⟨i, hi, hmax⟩ := m.support.exists_max_image (fun j => V.valuation (m.coeff j))
    (support_nonempty.mpr hm0)
  have hc : m.coeff i ≠ 0 := mem_support_iff.mp hi
  have hV : ∀ j, (m.coeff i)⁻¹ * m.coeff j ∈ V := by
    intro j
    by_cases hj : j ∈ m.support
    · obtain ⟨a, ha⟩ := (V.valuation_le_iff _ _).mp (hmax j hj)
      rw [← ha, mul_comm (a : M), inv_mul_cancel_left₀ hc]
      exact a.2
    · rw [notMem_support_iff.mp hj, mul_zero]
      exact V.zero_mem
  have hl : (C (m.coeff i)⁻¹ * m).map (algebraMap M Ω) ∈ lifts (algebraMap (integralClosure V Ω) Ω) := by
    rw [lifts_iff_coeff_lifts]
    intro j
    rw [coeff_map, coeff_C_mul]
    exact ⟨algebraMap V _ ⟨_, hV j⟩, rfl⟩
  obtain ⟨p, hp⟩ := (mem_lifts _).mp hl
  refine exists_denominator_aux hx _ p le_rfl ?_ ⟨i, ?_⟩
  · rw [← eval_map_algebraMap, hp, eval_map_algebraMap, map_mul, hm, mul_zero]
  · have h1 : (p.coeff i : Ω) = 1 := by
      have := congrArg (fun q => q.coeff i) hp
      simp only [coeff_map, coeff_C_mul, inv_mul_cancel₀ hc, map_one] at this
      exact this
    rw [h1, ValuationSubring.mem_nonunits_iff]
    simp

theorem le_of_centre [Algebra.IsAlgebraic M Ω] {V : ValuationSubring M} {O O' : ValuationSubring Ω}
    (h' : O'.comap (algebraMap M Ω) = V)
    (hc : ∀ b : integralClosure V Ω, (b : Ω) ∈ O'.nonunits → (b : Ω) ∈ O.nonunits) {x : Ω} (hx : x ∈ O) :
    x ∈ O' := by
  obtain ⟨s, hs, hsx⟩ := exists_denominator V hx
  have hs' : (s : Ω) ∉ O'.nonunits := fun h => hs (hc s h)
  rw [ValuationSubring.mem_nonunits_iff_or, not_or, not_not] at hs'
  have := O'.mul_mem _ _ hs'.2 (mem_of_isIntegral h' hsx)
  rwa [inv_mul_cancel_left₀ hs'.1] at this

theorem exists_centre {V : ValuationSubring M} {O : ValuationSubring Ω} (h : O.comap (algebraMap M Ω) = V) :
    ∃ P : Ideal (integralClosure V Ω), P.IsPrime ∧ P.under V = IsLocalRing.maximalIdeal V ∧
      ∀ b, b ∈ P ↔ (b : Ω) ∈ O.nonunits := by
  let f : integralClosure V Ω →+* O :=
    (algebraMap (integralClosure V Ω) Ω).codRestrict O fun b => mem_of_isIntegral h b.2
  have key : ∀ b, b ∈ (IsLocalRing.maximalIdeal O).comap f ↔ (b : Ω) ∈ O.nonunits := fun b => by
    rw [Ideal.mem_comap, ← ValuationSubring.coe_mem_nonunits_iff]
    rfl
  refine ⟨(IsLocalRing.maximalIdeal O).comap f, inferInstance, ?_, key⟩
  ext a
  rw [Ideal.under_def, Ideal.mem_comap, key, ← ValuationSubring.coe_mem_nonunits_iff]
  have := mem_nonunits_comap O (algebraMap M Ω) a
  rw [h] at this
  exact this.symm

open scoped Pointwise in
theorem exists_smul_prime [IsGalois M Ω] (V : ValuationSubring M) (P Q : Ideal (integralClosure V Ω))
    [P.IsPrime] [Q.IsPrime] (h : P.under V = Q.under V) : ∃ g : Gal(Ω/M), Q = g • P := by
  letI : TopologicalSpace (integralClosure V Ω) := ⊥
  haveI : DiscreteTopology (integralClosure V Ω) := ⟨rfl⟩
  haveI : ContinuousSMul Gal(Ω/M) (integralClosure V Ω) := by
    rw [continuousSMul_iff_stabilizer_isOpen]
    intro b
    convert stabilizer_isOpen_of_isIntegral (K := M) (b : Ω) using 2
    ext g
    rw [MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff, Subtype.ext_iff]
    rfl
  haveI : Algebra.IsInvariant V (integralClosure V Ω) Gal(Ω/M) := by
    constructor
    intro b hb
    obtain ⟨a, ha⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := M) (b : Ω)).mpr
      fun g => congrArg Subtype.val (hb g)
    have hi : IsIntegral V a := by
      rw [← CompatibilityTheory.isIntegral_algebraMap_iff (algebraMap M Ω).injective, ha]
      exact b.2
    obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
    exact ⟨y, Subtype.ext ha⟩
  exact Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite P Q h

end Valuation

variable (Ω) in
theorem exists_valuationSubring_over (V : ValuationSubring M) : ∃ O : ValuationSubring Ω, O.comap (algebraMap M Ω) = V := by
  obtain ⟨O, h, hloc⟩ := IsLocalRing.exists_factor_valuationRing (algebraMap V Ω)
  refine ⟨O, ?_⟩
  ext x
  refine ⟨fun hx => ?_, fun hx => h ⟨x, hx⟩⟩
  by_contra hxV
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hxV V.zero_mem
  have hi : x⁻¹ ∈ V := (V.mem_or_inv_mem x).resolve_left hxV
  have hu : IsUnit (⟨x⁻¹, hi⟩ : V) := by
    refine hloc.1 _ (isUnit_iff_exists_inv.mpr ⟨⟨algebraMap M Ω x, hx⟩, Subtype.ext ?_⟩)
    change algebraMap M Ω x⁻¹ * algebraMap M Ω x = 1
    rw [← map_mul, inv_mul_cancel₀ hx0, map_one]
  exact ValuationSubring.coe_mem_nonunits_iff.mp (V.inv_mem_nonunits_iff.mpr (Or.inr hxV)) hu

theorem exists_conj_valuationSubring [IsGalois M Ω] {O O' : ValuationSubring Ω}
    (same : O.comap (algebraMap M Ω) = O'.comap (algebraMap M Ω)) : ∃ η : Gal(Ω/M), ∀ x, η x ∈ O ↔ x ∈ O' := by
  obtain ⟨V, h⟩ : ∃ V, O.comap (algebraMap M Ω) = V := ⟨_, rfl⟩
  have h' : O'.comap (algebraMap M Ω) = V := same ▸ h
  obtain ⟨P, _, hP, memP⟩ := Valuation.exists_centre h
  obtain ⟨P', _, hP', memP'⟩ := Valuation.exists_centre h'
  obtain ⟨g, hg⟩ := Valuation.exists_smul_prime V P' P (hP'.trans hP.symm)
  have h'' : (O.comap (g : Ω →+* Ω)).comap (algebraMap M Ω) = V := by
    rw [← h]
    ext a
    simp [ValuationSubring.mem_comap]
  have key : ∀ b : integralClosure V Ω,
      (b : Ω) ∈ (O.comap (g : Ω →+* Ω)).nonunits ↔ (b : Ω) ∈ O'.nonunits := fun b => by
    rw [Valuation.mem_nonunits_comap, ← memP', ← Ideal.smul_mem_pointwise_smul_iff (a := g), ← hg, memP]
    rfl
  exact ⟨g, fun x => ⟨fun hx => Valuation.le_of_centre (O := O.comap (g : Ω →+* Ω)) h' (fun b => (key b).mpr) hx,
    fun hx => Valuation.le_of_centre h'' (fun b => (key b).mp) hx⟩⟩

end ReciprocityAllWeights.EtaleCohomologyOfVarieties
