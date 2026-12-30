import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.ShimuraVariety
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryComparison.FiniteLevels
import Mathlib
import Gln.Reciprocity.RegularWeight.Adeles.UnitaryGroup.Rank
import Mathlib.LinearAlgebra.Determinant
import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.AbelianSchemes
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.BaseChangeLemmas
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.Defs
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.Rigidity
section
set_option linter.unusedSectionVars false
open scoped NumberField TensorProduct Matrix Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
noncomputable section
namespace IwahoriModel.IwahoriModelAssembly

section mat
variable {F : Type*} [Field F] {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ)

def valuationMaximalIdeal : Ideal v.integer where
  carrier := {x | v (x : F) < 1}
  add_mem' := fun {a b} ha hb => by
    show v ((a : F) + b) < 1
    exact lt_of_le_of_lt (v.map_add _ _) (max_lt ha hb)
  zero_mem' := by show v ((0 : v.integer) : F) < 1; simp
  smul_mem' := fun c x hx => by
    show v ((c : F) * x) < 1
    rw [v.map_mul]
    have hc : v (c : F) ≤ 1 := (v.mem_integer_iff _).1 c.2
    calc v (c : F) * v x ≤ 1 * v x := by gcongr
      _ = v x := one_mul _
      _ < 1 := hx

def toIntM {N : ℕ} (A : Matrix (Fin N) (Fin N) F) (hA : ∀ i j, v (A i j) ≤ 1) :
    Matrix (Fin N) (Fin N) v.integer := fun i j => ⟨A i j, (v.mem_integer_iff _).2 (hA i j)⟩

theorem toIntM_map {N : ℕ} (A : Matrix (Fin N) (Fin N) F) (hA : ∀ i j, v (A i j) ≤ 1) :
    (toIntM v A hA).map v.integer.subtype = A := by
  ext i j; rfl

theorem blockTriangular_reduction_iff {N : ℕ} (A : Matrix (Fin N) (Fin N) F) (hA : ∀ i j, v (A i j) ≤ 1) :
    ((toIntM v A hA).map (Ideal.Quotient.mk (valuationMaximalIdeal v))).BlockTriangular id ↔
      ∀ i j : Fin N, j < i → v (A i j) < 1 := by
  refine ⟨fun h i j hij => ?_, fun h i j hij => ?_⟩
  · have := h hij
    simp only [Matrix.map_apply] at this
    exact (Ideal.Quotient.eq_zero_iff_mem.1 this : _)
  · simp only [Matrix.map_apply]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (h i j hij)

theorem low_mul {N : ℕ} (A B : Matrix (Fin N) (Fin N) F) (hA : ∀ i j, v (A i j) ≤ 1)
    (hB : ∀ i j, v (B i j) ≤ 1) (hlA : ∀ i j : Fin N, j < i → v (A i j) < 1)
    (hlB : ∀ i j : Fin N, j < i → v (B i j) < 1) : ∀ i j : Fin N, j < i → v ((A * B) i j) < 1 := by
  rw [← blockTriangular_reduction_iff v A hA] at hlA
  rw [← blockTriangular_reduction_iff v B hB] at hlB
  have hm : (toIntM v A hA * toIntM v B hB).map v.integer.subtype = A * B := by
    rw [Matrix.map_mul, toIntM_map, toIntM_map]
  intro i j hij
  have h := (hlA.mul hlB) hij
  rw [← Matrix.map_mul] at h
  simp only [Matrix.map_apply] at h
  have h2 : v (((toIntM v A hA * toIntM v B hB) i j : v.integer) : F) < 1 := Ideal.Quotient.eq_zero_iff_mem.1 h
  have e : (((toIntM v A hA * toIntM v B hB) i j : v.integer) : F) = (A * B) i j := congrFun (congrFun hm i) j
  rw [← e]; exact h2

theorem low_inv {N : ℕ} (A B : Matrix (Fin N) (Fin N) F) (hA : ∀ i j, v (A i j) ≤ 1)
    (hB : ∀ i j, v (B i j) ≤ 1) (hBA : B * A = 1) (hlA : ∀ i j : Fin N, j < i → v (A i j) < 1) :
    ∀ i j : Fin N, j < i → v (B i j) < 1 := by
  rw [← blockTriangular_reduction_iff v B hB]
  rw [← blockTriangular_reduction_iff v A hA] at hlA
  have h0 : toIntM v B hB * toIntM v A hA = 1 := Matrix.map_injective (f := v.integer.subtype) Subtype.val_injective (by
    simp only
    rw [Matrix.map_mul, toIntM_map, toIntM_map, hBA, Matrix.map_one _ (map_zero _) (map_one _)])
  have h1 : (toIntM v B hB).map (Ideal.Quotient.mk (valuationMaximalIdeal v)) * (toIntM v A hA).map (Ideal.Quotient.mk (valuationMaximalIdeal v)) = 1 := by
    rw [← Matrix.map_mul, h0, Matrix.map_one _ (map_zero _) (map_one _)]
  have _i : Invertible ((toIntM v A hA).map (Ideal.Quotient.mk (valuationMaximalIdeal v))) := invertibleOfLeftInverse _ _ h1
  rw [← Matrix.inv_eq_left_inv h1]
  exact Matrix.blockTriangular_inv_of_blockTriangular hlA

end mat

section glob
open UnitarySimilitudeShimura UnitarySimilitudeShimura.B1
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} {C : AdConj k} {w : Pl k} (ψ : Spl B N w)

theorem continuous_localComponent : Continuous fun δ : UnitarySimilitudeGroupType B C => cw ψ δ := by
  have : IsModuleTopology (Ew k w) (LocalAlgebraAt B w) := ⟨rfl⟩
  have : IsModuleTopology (Ew k w) (Matrix (Fin N) (Fin N) (Ew k w)) :=
    inferInstanceAs (IsModuleTopology (Ew k w) (Fin N → Fin N → Ew k w))
  have hc : Continuous (cwG (C := C) ψ) :=
    (Units.continuous_map (IsModuleTopology.continuous_of_linearMap ψ.toLinearMap)).comp
      ((UnitaryTraceComparison.AdelicTopologyLemmas.unitsProj_continuous w).comp continuous_subtype_val)
  exact Units.continuous_val.comp hc

theorem isOpen_valuation_lt_one {E : Type} [Field E] [NumberField E] (u : Pl E) : IsOpen {x : Ew E u | Valued.v x < 1} := by
  simpa only [Valuation.restrict_lt_one_iff] using Valued.isOpen_ball (Ew E u) 1

theorem isClosed_valuation_lt_one {E : Type} [Field E] [NumberField E] (u : Pl E) : IsClosed {x : Ew E u | Valued.v x < 1} := by
  simpa only [Valuation.restrict_lt_one_iff] using Valued.isClosed_ball (Ew E u) 1

def lowS : Set (UnitarySimilitudeGroupType B C) := ⋂ i : Fin N, ⋂ j : Fin N, {δ | j < i → Valued.v (cw ψ δ i j) < 1}

theorem mem_smallBelowDiagonalSet {δ : UnitarySimilitudeGroupType B C} : δ ∈ lowS ψ ↔ ∀ i j : Fin N, j < i → Valued.v (cw ψ δ i j) < 1 := by
  simp only [lowS, Set.mem_iInter, Set.mem_ofPred_eq]

theorem smallBelowDiagonalSet_isOpen_and_isClosed : IsOpen (lowS (C := C) ψ) ∧ IsClosed (lowS (C := C) ψ) := by
  have h : ∀ i j : Fin N, IsOpen {δ : UnitarySimilitudeGroupType B C | j < i → Valued.v (cw ψ δ i j) < 1} ∧
      IsClosed {δ : UnitarySimilitudeGroupType B C | j < i → Valued.v (cw ψ δ i j) < 1} := fun i j => by
    by_cases hij : j < i
    · simp only [hij, true_implies]
      exact ⟨(isOpen_valuation_lt_one w).preimage ((continuous_localComponent ψ).matrix_elem i j),
        (isClosed_valuation_lt_one w).preimage ((continuous_localComponent ψ).matrix_elem i j)⟩
    · simp only [hij, false_implies, Set.ofPred_true]
      exact ⟨isOpen_univ, isClosed_univ⟩
  exact ⟨isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => (h i j).1,
    isClosed_iInter fun i => isClosed_iInter fun j => (h i j).2⟩

def iwG (K : Subgroup (UnitarySimilitudeGroupType B C)) (hK : ∀ δ ∈ K, IsIntegralLocalMatrix₂ (cw ψ δ)) : Subgroup (UnitarySimilitudeGroupType B C) where
  carrier := {δ | δ ∈ K ∧ ∀ i j : Fin N, j < i → Valued.v (cw ψ δ i j) < 1}
  one_mem' := ⟨K.one_mem, fun i j h => by rw [splitComponent_one, Matrix.one_apply_ne (ne_of_lt h).symm]; simp⟩
  mul_mem' := fun {a b} ha hb => ⟨K.mul_mem ha.1 hb.1, by
    rw [splitComponent_mul]; exact low_mul _ _ _ (hK a ha.1) (hK b hb.1) ha.2 hb.2⟩
  inv_mem' := fun {a} ha => ⟨K.inv_mem ha.1,
    low_inv _ _ _ (hK a ha.1) (hK _ (K.inv_mem ha.1)) (splitComponent_inv_mul ψ a) ha.2⟩

theorem mem_iwahoriSubgroup {K : Subgroup (UnitarySimilitudeGroupType B C)} {hK : ∀ δ ∈ K, IsIntegralLocalMatrix₂ (cw ψ δ)} {δ : UnitarySimilitudeGroupType B C} :
    δ ∈ iwG ψ K hK ↔ δ ∈ K ∧ ∀ i j : Fin N, j < i → Valued.v (cw ψ δ i j) < 1 := Iff.rfl

theorem coe_iwahoriSubgroup (K : Subgroup (UnitarySimilitudeGroupType B C)) (hK : ∀ δ ∈ K, IsIntegralLocalMatrix₂ (cw ψ δ)) :
    (iwG ψ K hK : Set (UnitarySimilitudeGroupType B C)) = (K : Set (UnitarySimilitudeGroupType B C)) ∩ lowS ψ := by
  ext δ; exact (mem_iwahoriSubgroup ψ).trans (and_congr Iff.rfl (mem_smallBelowDiagonalSet ψ).symm)

theorem isOpen_iwahoriSubgroup₂ (K : Subgroup (UnitarySimilitudeGroupType B C)) (hK : ∀ δ ∈ K, IsIntegralLocalMatrix₂ (cw ψ δ)) (ho : IsOpen (K : Set (UnitarySimilitudeGroupType B C))) :
    IsOpen (iwG ψ K hK : Set (UnitarySimilitudeGroupType B C)) := by
  rw [coe_iwahoriSubgroup]; exact ho.inter (smallBelowDiagonalSet_isOpen_and_isClosed ψ).1

theorem isCompact_iwahoriSubgroup₂ (K : Subgroup (UnitarySimilitudeGroupType B C)) (hK : ∀ δ ∈ K, IsIntegralLocalMatrix₂ (cw ψ δ)) (hc : IsCompact (K : Set (UnitarySimilitudeGroupType B C))) :
    IsCompact (iwG ψ K hK : Set (UnitarySimilitudeGroupType B C)) := by
  rw [coe_iwahoriSubgroup]; exact hc.inter_right (smallBelowDiagonalSet_isOpen_and_isClosed ψ).2

theorem localComponent_eq_one_of_isCentralScalar {E₀ : Fld} {a : ℚ} {c : UnitarySimilitudeGroupType B C} (h : IsOppositeCentral E₀ w a c) : cw ψ c = 1 := by
  have hn : ¬ Opp E₀ w w := fun h => by obtain ⟨x, hx, -, hx'⟩ := h.2; exact hx' hx
  obtain ⟨z, e, hz⟩ := h
  rw [UnitarySimilitudeShimura.cw, e, localComponent_tmul, hz, if_neg hn, ← Algebra.TensorProduct.one_def, map_one]

end glob
end IwahoriModel.IwahoriModelAssembly
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
noncomputable section
open scoped Classical
namespace IwahoriModel.IwahoriDoubleCosetMatrices
variable {G : Type*} [Group G] (H : Subgroup G)

def BiInv (S : Set G) : Prop := ∀ x, ∀ h ∈ H, (h * x ∈ S ↔ x ∈ S) ∧ (x * h ∈ S ↔ x ∈ S)

theorem out_mk (x : G) : ∃ h ∈ H, (QuotientGroup.mk x : G ⧸ H).out = x * h := by
  obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul H x
  exact ⟨h, h.2, e⟩

theorem mk_mul_mem (x h : G) (hh : h ∈ H) : (QuotientGroup.mk (x * h) : G ⧸ H) = QuotientGroup.mk x :=
  (QuotientGroup.eq.mpr (by simpa using inv_mem hh)).symm

def cosetTranslateCount (A : Finset (G ⧸ H)) (T : Set G) (x : G) : ℕ := (A.filter fun y => y.out⁻¹ * x ∈ T).card

section
variable {H} {S T : Set G} (hS : BiInv H S) (hT : BiInv H T) (A : Finset (G ⧸ H)) (hA : ∀ y, y ∈ A ↔ y.out ∈ S)
include hS hT hA

theorem cnt_right (x h : G) (hh : h ∈ H) : cosetTranslateCount H A T (x * h) = cosetTranslateCount H A T x := by
  unfold cosetTranslateCount; congr 1; apply Finset.filter_congr; intro y _
  rw [← mul_assoc]; exact (hT _ h hh).2

theorem cnt_left (x h : G) (hh : h ∈ H) : cosetTranslateCount H A T (h * x) = cosetTranslateCount H A T x := by
  unfold cosetTranslateCount
  refine Finset.card_nbij' (fun y => (QuotientGroup.mk (h⁻¹ * y.out) : G ⧸ H))
    (fun y => (QuotientGroup.mk (h * y.out) : G ⧸ H)) ?_ ?_ ?_ ?_
  · intro y hy
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hy ⊢
    obtain ⟨h0, h0m, e⟩ := out_mk H (h⁻¹ * y.out)
    refine ⟨(hA _).2 ?_, ?_⟩ <;> rw [e]
    · rw [(hS _ h0 h0m).2, (hS _ _ (inv_mem hh)).1]; exact (hA _).1 hy.1
    · have : (h⁻¹ * y.out * h0)⁻¹ * x = h0⁻¹ * (y.out⁻¹ * (h * x)) := by group
      rw [this, (hT _ _ (inv_mem h0m)).1]; exact hy.2
  · intro y hy
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hy ⊢
    obtain ⟨h0, h0m, e⟩ := out_mk H (h * y.out)
    refine ⟨(hA _).2 ?_, ?_⟩ <;> rw [e]
    · rw [(hS _ h0 h0m).2, (hS _ _ hh).1]; exact (hA _).1 hy.1
    · have : (h * y.out * h0)⁻¹ * (h * x) = h0⁻¹ * (y.out⁻¹ * x) := by group
      rw [this, (hT _ _ (inv_mem h0m)).1]; exact hy.2
  · intro y _
    obtain ⟨h0, h0m, e⟩ := out_mk H (h⁻¹ * y.out)
    simp only [e, ← mul_assoc, mul_inv_cancel, one_mul, mk_mul_mem H _ _ h0m, QuotientGroup.out_eq']
  · intro y _
    obtain ⟨h0, h0m, e⟩ := out_mk H (h * y.out)
    simp only [e, ← mul_assoc, inv_mul_cancel, one_mul, mk_mul_mem H _ _ h0m, QuotientGroup.out_eq']
end

section
variable {H} {S T P : Set G} (hS : BiInv H S) (hT : BiInv H T)
  (A B : Finset (G ⧸ H)) (hA : ∀ y, y ∈ A ↔ y.out ∈ S) (hB : ∀ y, y ∈ B ↔ y.out ∈ T)

include hT hB in
theorem mem_img (y x : G ⧸ H) :
    x ∈ B.image (fun z => (QuotientGroup.mk (y.out * z.out) : G ⧸ H)) ↔ y.out⁻¹ * x.out ∈ T := by
  constructor
  · intro hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨h0, h0m, e⟩ := out_mk H (y.out * z.out)
    rw [e, ← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul, (hT _ _ h0m).2]
    exact (hB _).1 hz
  · intro hx
    obtain ⟨h0, h0m, e⟩ := out_mk H (y.out⁻¹ * x.out)
    refine Finset.mem_image.2 ⟨QuotientGroup.mk (y.out⁻¹ * x.out), (hB _).2 ?_, ?_⟩
    · rw [e, (hT _ _ h0m).2]; exact hx
    · rw [e, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul, mk_mul_mem H _ _ h0m, QuotientGroup.out_eq']

theorem sum_img {M : Type*} [AddCommMonoid M] (f : G → M) (hf : ∀ x, ∀ h ∈ H, f (x * h) = f x) (y : G ⧸ H) :
    ∑ z ∈ B, f (y.out * z.out) = ∑ x ∈ B.image (fun z => (QuotientGroup.mk (y.out * z.out) : G ⧸ H)), f x.out := by
  rw [Finset.sum_image]
  · refine Finset.sum_congr rfl fun z _ => ?_
    obtain ⟨h0, h0m, e⟩ := out_mk H (y.out * z.out)
    rw [e, hf _ _ h0m]
  · intro z _ z' _ e
    have e2 : (QuotientGroup.mk z.out : G ⧸ H) = QuotientGroup.mk z'.out :=
      QuotientGroup.eq.2 (by simpa [mul_assoc] using QuotientGroup.eq.1 e)
    simpa only [QuotientGroup.out_eq'] using e2

include hS hT hA hB in
theorem conv_main (s t : G) (hs : s ∈ S) (ht : t ∈ T) (hST : ∀ a ∈ S, ∀ b ∈ T, a * b ∈ P)
    (hPc : ∀ x ∈ P, ∃ h1 ∈ H, ∃ h2 ∈ H, x = h1 * (s * t) * h2) :
    ∃ D : Finset (G ⧸ H), (∀ x, x ∈ D ↔ x.out ∈ P) ∧ ∀ (M : Type) [AddCommMonoid M] (f : G → M),
      (∀ x, ∀ h ∈ H, f (x * h) = f x) →
      ∑ y ∈ A, ∑ z ∈ B, f (y.out * z.out) = cosetTranslateCount H A T (s * t) • ∑ x ∈ D, f x.out := by
  set C := fun y : G ⧸ H => B.image (fun z => (QuotientGroup.mk (y.out * z.out) : G ⧸ H)) with hC
  have hc1 : 0 < cosetTranslateCount H A T (s * t) := by
    obtain ⟨h0, h0m, e⟩ := out_mk H s
    refine Finset.card_pos.2 ⟨QuotientGroup.mk s, Finset.mem_filter.2 ⟨(hA _).2 ?_, ?_⟩⟩
    · rw [e, (hS _ _ h0m).2]; exact hs
    · rw [e, mul_inv_rev, mul_assoc, inv_mul_cancel_left, (hT _ _ (inv_mem h0m)).1]; exact ht
  have hcx : ∀ x ∈ P, cosetTranslateCount H A T x = cosetTranslateCount H A T (s * t) := by
    intro x hx
    obtain ⟨h1, h1m, h2, h2m, rfl⟩ := hPc x hx
    rw [cnt_right hS hT A hA _ _ h2m, cnt_left hS hT A hA _ _ h1m]
  refine ⟨A.biUnion C, fun x => ?_, fun M _ f hf => ?_⟩
  · rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨y, hy, hx⟩
      rw [hC, mem_img hT B hB] at hx
      have := hST _ ((hA _).1 hy) _ hx
      rwa [mul_inv_cancel_left] at this
    · intro hx
      have h := hcx _ hx
      have hp : 0 < cosetTranslateCount H A T x.out := h ▸ hc1
      obtain ⟨y, hy⟩ := Finset.card_pos.1 hp
      rw [Finset.mem_filter] at hy
      exact ⟨y, hy.1, by rw [hC, mem_img hT B hB]; exact hy.2⟩
  · have hCf : ∀ y ∈ A, C y = (A.biUnion C).filter fun x => y.out⁻¹ * x.out ∈ T := by
      intro y hy; ext x
      rw [Finset.mem_filter, Finset.mem_biUnion, hC, mem_img hT B hB]
      exact ⟨fun h => ⟨⟨y, hy, by rw [mem_img hT B hB]; exact h⟩, h⟩, fun h => h.2⟩
    calc ∑ y ∈ A, ∑ z ∈ B, f (y.out * z.out)
        = ∑ y ∈ A, ∑ x ∈ A.biUnion C, if y.out⁻¹ * x.out ∈ T then f x.out else 0 := by
          refine Finset.sum_congr rfl fun y hy => ?_
          rw [sum_img B f hf y, ← Finset.sum_filter, ← hCf y hy]
      _ = ∑ x ∈ A.biUnion C, cosetTranslateCount H A T x.out • f x.out := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const]; rfl
      _ = ∑ x ∈ A.biUnion C, cosetTranslateCount H A T (s * t) • f x.out := by
          refine Finset.sum_congr rfl fun x hx => ?_
          rw [hcx]
          obtain ⟨y, hy, hx'⟩ := Finset.mem_biUnion.1 hx
          rw [hC, mem_img hT B hB] at hx'
          have := hST _ ((hA _).1 hy) _ hx'
          rwa [mul_inv_cancel_left] at this
      _ = _ := by rw [Finset.smul_sum]
end

theorem conv_comm {S T P : Set G} (hS : BiInv H S) (hT : BiInv H T) (A B : Finset (G ⧸ H))
    (hA : ∀ y, y ∈ A ↔ y.out ∈ S) (hB : ∀ y, y ∈ B ↔ y.out ∈ T) (s t : G) (hs : s ∈ S) (ht : t ∈ T)
    (hST : ∀ a ∈ S, ∀ b ∈ T, a * b ∈ P) (hTS : ∀ a ∈ T, ∀ b ∈ S, a * b ∈ P)
    (hPc : ∀ x ∈ P, ∃ h1 ∈ H, ∃ h2 ∈ H, x = h1 * (s * t) * h2)
    (hPc' : ∀ x ∈ P, ∃ h1 ∈ H, ∃ h2 ∈ H, x = h1 * (t * s) * h2)
    (M : Type) [AddCommMonoid M] (f : G → M) (hf : ∀ x, ∀ h ∈ H, f (x * h) = f x) :
    ∑ y ∈ A, ∑ z ∈ B, f (y.out * z.out) = ∑ y ∈ B, ∑ z ∈ A, f (y.out * z.out) := by
  obtain ⟨D, hD, e1⟩ := conv_main hS hT A B hA hB s t hs ht hST hPc
  obtain ⟨D', hD', e2⟩ := conv_main hT hS B A hB hA t s ht hs hTS hPc'
  have hDD : D' = D := Finset.ext fun x => by rw [hD, hD']
  subst hDD
  have k1 := e1 ℕ (fun _ => 1) (fun _ _ _ => rfl)
  have k2 := e2 ℕ (fun _ => 1) (fun _ _ _ => rfl)
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at k1 k2
  have hD0 : 0 < D'.card := by
    obtain ⟨h0, h0m, e⟩ := out_mk H (s * t)
    refine Finset.card_pos.2 ⟨QuotientGroup.mk (s * t), (hD _).2 ?_⟩
    rw [e, mul_assoc]; exact hST _ hs _ (by rw [(hT _ _ h0m).2]; exact ht)
  have hcc : cosetTranslateCount H A T (s * t) = cosetTranslateCount H B S (t * s) :=
    Nat.eq_of_mul_eq_mul_right hD0 (by rw [← k1, ← k2, mul_comm])
  rw [e1 M f hf, e2 M f hf, hcc]
end IwahoriModel.IwahoriDoubleCosetMatrices
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
noncomputable section
open scoped Classical
namespace IwahoriModel.IwahoriDoubleCosetMatrices
open Matrix WithZero
variable {F : Type*} [Field F] [Valued F ℤᵐ⁰] {N : ℕ}

theorem le_exp_of_lt_one {a : ℤᵐ⁰} (h : a < 1) : a ≤ exp (-1 : ℤ) := by
  rcases eq_or_ne a 0 with rfl | ha
  · exact zero_le'
  rw [← exp_log ha] at h ⊢
  rw [← exp_zero, exp_lt_exp] at h
  rw [exp_le_exp]; omega

theorem exp_neg_lt_one : exp (-1 : ℤ) < (1 : ℤᵐ⁰) := by
  rw [← exp_zero, exp_lt_exp]; omega

theorem mul_apply_le (A B : Matrix (Fin N) (Fin N) F) (x y : Fin N) (c : ℤᵐ⁰)
    (h : ∀ k, Valued.v (A x k) * Valued.v (B k y) ≤ c) : Valued.v ((A * B) x y) ≤ c := by
  rw [Matrix.mul_apply]
  exact Valuation.map_sum_le _ fun k _ => by rw [map_mul]; exact h k

def firstCoordsProj (j : ℕ) : Matrix (Fin N) (Fin N) F := diagonal fun x => if x.val < j then 1 else 0
def lastCoordsProj (j : ℕ) : Matrix (Fin N) (Fin N) F := diagonal fun x => if x.val < j then 0 else 1

theorem firstCoordsProj_add_lastCoordsProj (j : ℕ) : (firstCoordsProj j : Matrix (Fin N) (Fin N) F) + lastCoordsProj j = 1 := by
  ext x y; simp only [firstCoordsProj, lastCoordsProj, diagonal_add, one_apply, diagonal_apply]; split_ifs <;> simp_all
theorem firstCoordsProj_mul_self (j : ℕ) : (firstCoordsProj j : Matrix (Fin N) (Fin N) F) * firstCoordsProj j = firstCoordsProj j := by
  simp only [firstCoordsProj, diagonal_mul_diagonal]; congr 1; funext x; split_ifs <;> simp
theorem lastCoordsProj_mul_self (j : ℕ) : (lastCoordsProj j : Matrix (Fin N) (Fin N) F) * lastCoordsProj j = lastCoordsProj j := by
  simp only [lastCoordsProj, diagonal_mul_diagonal]; congr 1; funext x; split_ifs <;> simp
theorem projUpper_mul_projLower (j : ℕ) : (firstCoordsProj j : Matrix (Fin N) (Fin N) F) * lastCoordsProj j = 0 := by
  simp only [firstCoordsProj, lastCoordsProj, diagonal_mul_diagonal]; rw [← diagonal_zero]; congr 1; funext x; split_ifs <;> simp
theorem projLower_mul_projUpper (j : ℕ) : (lastCoordsProj j : Matrix (Fin N) (Fin N) F) * firstCoordsProj j = 0 := by
  simp only [firstCoordsProj, lastCoordsProj, diagonal_mul_diagonal]; rw [← diagonal_zero]; congr 1; funext x; split_ifs <;> simp

theorem lowerLeftBlock_apply (j : ℕ) (M : Matrix (Fin N) (Fin N) F) (x y : Fin N) :
    (lastCoordsProj j * M * firstCoordsProj j : Matrix (Fin N) (Fin N) F) x y = if y.val < j ∧ ¬ x.val < j then M x y else 0 := by
  simp only [lastCoordsProj, firstCoordsProj, mul_diagonal, diagonal_mul]; split_ifs <;> simp_all

theorem valuation_lowerLeftBlock_le (j : ℕ) (M : Matrix (Fin N) (Fin N) F) (hl : ∀ x y : Fin N, y < x → Valued.v (M x y) < 1)
    (x y : Fin N) : Valued.v ((lastCoordsProj j * M * firstCoordsProj j : Matrix (Fin N) (Fin N) F) x y) ≤ exp (-1 : ℤ) := by
  rw [lowerLeftBlock_apply]; split_ifs with h
  · exact le_exp_of_lt_one (hl _ _ (by rw [Fin.lt_def]; omega))
  · simp

def lowerLeftCorrection (j : ℕ) (M Mi : Matrix (Fin N) (Fin N) F) : Matrix (Fin N) (Fin N) F := lastCoordsProj j * Mi * (lastCoordsProj j * M * firstCoordsProj j)

theorem ex_sq (j : ℕ) (M Mi : Matrix (Fin N) (Fin N) F) : lowerLeftCorrection j M Mi * lowerLeftCorrection j M Mi = 0 := by
  simp only [lowerLeftCorrection, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (firstCoordsProj j) (lastCoordsProj j), projUpper_mul_projLower, Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_zero, Matrix.mul_zero,
    Matrix.mul_zero]

theorem ex_zero (j : ℕ) (M Mi : Matrix (Fin N) (Fin N) F) (x y : Fin N) (h : ¬ y < x) : lowerLeftCorrection j M Mi x y = 0 := by
  have : lowerLeftCorrection j M Mi = lastCoordsProj j * (lastCoordsProj j * Mi * (lastCoordsProj j * M * firstCoordsProj j) * firstCoordsProj j) := by
    simp only [lowerLeftCorrection, ← Matrix.mul_assoc, lastCoordsProj_mul_self]; rw [Matrix.mul_assoc _ (firstCoordsProj j) (firstCoordsProj j), firstCoordsProj_mul_self]
  rw [this]; simp only [lastCoordsProj, firstCoordsProj, diagonal_mul, mul_diagonal]
  by_cases hx : x.val < j
  · simp [hx]
  · by_cases hy : y.val < j
    · exact absurd (by rw [Fin.lt_def]; omega) h
    · simp [hy]

theorem ex_le (j : ℕ) (M Mi : Matrix (Fin N) (Fin N) F) (hMi : ∀ x y, Valued.v (Mi x y) ≤ 1)
    (hl : ∀ x y : Fin N, y < x → Valued.v (M x y) < 1) (x y : Fin N) :
    Valued.v (lowerLeftCorrection j M Mi x y) ≤ exp (-1 : ℤ) := by
  unfold lowerLeftCorrection
  refine mul_apply_le _ _ _ _ _ fun k => ?_
  have h1 : Valued.v ((lastCoordsProj j * Mi : Matrix (Fin N) (Fin N) F) x k) ≤ 1 := by
    simp only [lastCoordsProj, diagonal_mul]; split_ifs
    · simp
    · simpa using hMi x k
  calc Valued.v ((lastCoordsProj j * Mi : Matrix (Fin N) (Fin N) F) x k) * Valued.v ((lastCoordsProj j * M * firstCoordsProj j : Matrix (Fin N) (Fin N) F) k y) ≤ 1 * exp (-1 : ℤ) :=
        mul_le_mul' h1 (valuation_lowerLeftBlock_le j M hl k y)
    _ = _ := one_mul _

def IsIwahoriElementGL (g : GL (Fin N) F) : Prop := (∀ x y, Valued.v (g.val x y) ≤ 1) ∧
  (∀ x y, Valued.v ((g⁻¹ : GL (Fin N) F).val x y) ≤ 1) ∧ ∀ x y : Fin N, y < x → Valued.v (g.val x y) < 1

def unip (E : Matrix (Fin N) (Fin N) F) (h : E * E = 0) : GL (Fin N) F :=
  ⟨1 + E, 1 - E, by rw [add_mul, one_mul, mul_sub, mul_one, h, sub_zero, sub_add_cancel],
    by rw [sub_mul, one_mul, mul_add, mul_one, h, add_zero, add_sub_cancel_right]⟩

def cocharacterDiagEntry (ϖ : F) (j : ℕ) : Fin N → F := fun x => if x.val < j then 1 else ϖ⁻¹

theorem diagonal_cocharacterDiagEntry_mul_inv (ϖ : F) (hϖ : ϖ ≠ 0) (j : ℕ) : diagonal (cocharacterDiagEntry ϖ j) * diagonal (cocharacterDiagEntry ϖ⁻¹ j) = (1 : Matrix (Fin N) (Fin N) F) := by
  rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext x; simp only [cocharacterDiagEntry]; split_ifs <;> simp [hϖ]

def cocharacterGL (ϖ : F) (hϖ : ϖ ≠ 0) (j : ℕ) : GL (Fin N) F :=
  ⟨diagonal (cocharacterDiagEntry ϖ j), diagonal (cocharacterDiagEntry ϖ⁻¹ j), diagonal_cocharacterDiagEntry_mul_inv ϖ hϖ j, by simpa using diagonal_cocharacterDiagEntry_mul_inv ϖ⁻¹ (inv_ne_zero hϖ) j⟩

theorem cocharacterGL_comm (ϖ : F) (hϖ : ϖ ≠ 0) (j j' : ℕ) :
    cocharacterGL (N := N) ϖ hϖ j * cocharacterGL ϖ hϖ j' = cocharacterGL ϖ hϖ j' * cocharacterGL ϖ hϖ j :=
  Units.ext (by simp only [Units.val_mul, cocharacterGL, diagonal_mul_diagonal, mul_comm])

theorem v_inv (ϖ : F) (hv : Valued.v ϖ = exp (-1 : ℤ)) : Valued.v ϖ⁻¹ = exp (1 : ℤ) := by
  rw [map_inv₀, hv, ← WithZero.exp_neg, neg_neg]

theorem exp_mul_exp (a b : ℤ) : exp a * exp b = (exp (a + b) : ℤᵐ⁰) := (exp_add a b).symm

def conjOneAddByCocharacterDiag (ϖ : F) (j : ℕ) (E : Matrix (Fin N) (Fin N) F) : Matrix (Fin N) (Fin N) F :=
  diagonal (cocharacterDiagEntry ϖ⁻¹ j) * (1 + E) * diagonal (cocharacterDiagEntry ϖ j)

theorem valuation_conjUnipotentMatrix_le (ϖ : F) (hv : Valued.v ϖ = exp (-1 : ℤ)) (j : ℕ) (E : Matrix (Fin N) (Fin N) F)
    (hE0 : ∀ x y, ¬ y < x → E x y = 0) (hEs : ∀ x y, Valued.v (E x y) ≤ exp (-1 : ℤ)) (x y : Fin N) :
    conjOneAddByCocharacterDiag ϖ j E x y = 1 ∧ x = y ∨ Valued.v (conjOneAddByCocharacterDiag ϖ j E x y) ≤ exp (-1 : ℤ) ∧ x ≠ y := by
  have hϖ : ϖ ≠ 0 := fun h => by rw [h, map_zero] at hv; exact exp_ne_zero hv.symm
  simp only [conjOneAddByCocharacterDiag, diagonal_mul, mul_diagonal, Matrix.add_apply, one_apply]
  by_cases hxy : x = y
  · subst hxy; left; refine ⟨?_, rfl⟩
    rw [hE0 x x (lt_irrefl _)]; simp only [cocharacterDiagEntry, inv_inv]; split_ifs <;> simp [hϖ]
  right; refine ⟨?_, hxy⟩
  rw [if_neg hxy, zero_add]
  by_cases hl : y < x
  · rw [map_mul, map_mul]
    simp only [cocharacterDiagEntry, inv_inv]
    by_cases hy : y.val < j
    · have h1 : Valued.v (if x.val < j then (1 : F) else ϖ) ≤ 1 := by
        split_ifs
        · simp
        · rw [hv]; exact le_of_lt exp_neg_lt_one
      rw [if_pos hy, map_one, mul_one]
      calc _ ≤ 1 * exp (-1 : ℤ) := mul_le_mul' h1 (hEs x y)
        _ = _ := one_mul _
    · have hx : ¬ x.val < j := by rw [Fin.lt_def] at hl; omega
      rw [if_neg hy, if_neg hx, hv, v_inv ϖ hv]
      calc exp (-1 : ℤ) * Valued.v (E x y) * exp 1 = Valued.v (E x y) := by
            rw [mul_comm, ← mul_assoc, exp_mul_exp]; simp
        _ ≤ _ := hEs x y
  · rw [hE0 x y hl]; simp

theorem isIwahoriElement_conj_unipotent (ϖ : F) (hv : Valued.v ϖ = exp (-1 : ℤ)) (hϖ : ϖ ≠ 0) (j : ℕ) (E : Matrix (Fin N) (Fin N) F)
    (hE2 : E * E = 0) (hE0 : ∀ x y, ¬ y < x → E x y = 0) (hEs : ∀ x y, Valued.v (E x y) ≤ exp (-1 : ℤ)) :
    IsIwahoriElementGL ((cocharacterGL ϖ hϖ j)⁻¹ * unip E hE2 * cocharacterGL ϖ hϖ j) := by
  have hE2' : (-E) * (-E) = 0 := by rw [neg_mul_neg, hE2]
  have hinv : ((cocharacterGL ϖ hϖ j)⁻¹ * unip E hE2 * cocharacterGL ϖ hϖ j)⁻¹ = (cocharacterGL ϖ hϖ j)⁻¹ * unip (-E) hE2' * cocharacterGL ϖ hϖ j := by
    rw [_root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv, ← mul_assoc]; congr 2
    exact Units.ext (by simp [unip, sub_eq_add_neg])
  have hv1 : ∀ (E' : Matrix (Fin N) (Fin N) F) (h : E' * E' = 0), ((cocharacterGL ϖ hϖ j)⁻¹ * unip E' h * cocharacterGL ϖ hϖ j).val =
      conjOneAddByCocharacterDiag ϖ j E' := fun E' h => rfl
  have key := valuation_conjUnipotentMatrix_le ϖ hv j E hE0 hEs
  have key' := valuation_conjUnipotentMatrix_le ϖ hv j (-E) (fun x y h => by simp [hE0 x y h]) (fun x y => by simpa using hEs x y)
  refine ⟨fun x y => ?_, fun x y => ?_, fun x y hxy => ?_⟩
  · rw [hv1]; rcases key x y with ⟨h, -⟩ | ⟨h, -⟩
    · rw [h, map_one]
    · exact h.trans (le_of_lt exp_neg_lt_one)
  · rw [hinv, hv1]; rcases key' x y with ⟨h, -⟩ | ⟨h, -⟩
    · rw [h, map_one]
    · exact h.trans (le_of_lt exp_neg_lt_one)
  · rw [hv1]; rcases key x y with ⟨-, h⟩ | ⟨h, -⟩
    · exact absurd h (ne_of_gt hxy)
    · exact lt_of_le_of_lt h exp_neg_lt_one

def conjByCocharacterDiag (ϖ : F) (j : ℕ) (A : Matrix (Fin N) (Fin N) F) : Matrix (Fin N) (Fin N) F :=
  diagonal (cocharacterDiagEntry ϖ j) * A * diagonal (cocharacterDiagEntry ϖ⁻¹ j)

theorem valuation_conjDiagonalMatrix_le (ϖ : F) (hv : Valued.v ϖ = exp (-1 : ℤ)) (j : ℕ) (A : Matrix (Fin N) (Fin N) F) (x y : Fin N) :
    (j ≤ x.val ∧ y.val < j → Valued.v (conjByCocharacterDiag ϖ j A x y) = exp 1 * Valued.v (A x y)) ∧
    (¬ (j ≤ x.val ∧ y.val < j) → Valued.v (conjByCocharacterDiag ϖ j A x y) ≤ Valued.v (A x y)) := by
  simp only [conjByCocharacterDiag, diagonal_mul, mul_diagonal, cocharacterDiagEntry, inv_inv]
  constructor
  · rintro ⟨hx, hy⟩
    rw [if_neg (by omega), if_pos hy, mul_one, map_mul, v_inv ϖ hv]
  · intro h
    by_cases hx : x.val < j <;> by_cases hy : y.val < j
    · simp [hx, hy]
    · rw [if_pos hx, if_neg hy, one_mul, map_mul, hv]
      calc Valued.v (A x y) * exp (-1 : ℤ) ≤ Valued.v (A x y) * 1 := mul_le_mul' le_rfl (le_of_lt exp_neg_lt_one)
        _ = _ := mul_one _
    · exact absurd ⟨by omega, hy⟩ h
    · rw [if_neg hx, if_neg hy, map_mul, map_mul, v_inv ϖ hv, hv, mul_comm, ← mul_assoc, exp_mul_exp]; simp

theorem cocharacterGL_top (ϖ : F) (hϖ : ϖ ≠ 0) : cocharacterGL (N := N) ϖ hϖ N = 1 :=
  Units.ext (by
    rw [Units.val_one, ← diagonal_one]; show diagonal (cocharacterDiagEntry ϖ N) = _; congr 1; funext x; simp [cocharacterDiagEntry, x.isLt])

theorem isIwahoriElement_unipotent (ϖ : F) (hv : Valued.v ϖ = exp (-1 : ℤ)) (hϖ : ϖ ≠ 0) (E : Matrix (Fin N) (Fin N) F)
    (hE2 : E * E = 0) (hE0 : ∀ x y, ¬ y < x → E x y = 0) (hEs : ∀ x y, Valued.v (E x y) ≤ exp (-1 : ℤ)) :
    IsIwahoriElementGL (unip E hE2) := by
  have := isIwahoriElement_conj_unipotent ϖ hv hϖ N E hE2 hE0 hEs
  rwa [cocharacterGL_top, inv_one, one_mul, mul_one] at this

theorem lowerLeftBlock_mul_one_sub_correction (j : ℕ) (M Mi : Matrix (Fin N) (Fin N) F) (hMMi : M * Mi = 1) :
    lastCoordsProj j * (M * (1 - lowerLeftCorrection j M Mi)) * firstCoordsProj j = (lastCoordsProj j * M * firstCoordsProj j) * Mi * (lastCoordsProj j * M * firstCoordsProj j) := by
  have hQ : (lastCoordsProj j : Matrix (Fin N) (Fin N) F) = 1 - firstCoordsProj j := by rw [← firstCoordsProj_add_lastCoordsProj j, add_sub_cancel_left]
  have e1 : M * lastCoordsProj j * Mi = 1 - M * firstCoordsProj j * Mi := by rw [hQ, mul_sub, sub_mul, mul_one, hMMi]
  calc lastCoordsProj j * (M * (1 - lowerLeftCorrection j M Mi)) * firstCoordsProj j
      = lastCoordsProj j * M * firstCoordsProj j - lastCoordsProj j * (M * lastCoordsProj j * Mi) * lastCoordsProj j * M * (firstCoordsProj j * firstCoordsProj j) := by unfold lowerLeftCorrection; noncomm_ring
    _ = lastCoordsProj j * M * firstCoordsProj j - lastCoordsProj j * (1 - M * firstCoordsProj j * Mi) * lastCoordsProj j * M * firstCoordsProj j := by rw [e1, firstCoordsProj_mul_self]
    _ = lastCoordsProj j * M * firstCoordsProj j - (lastCoordsProj j * lastCoordsProj j * M * firstCoordsProj j - lastCoordsProj j * M * firstCoordsProj j * Mi * (lastCoordsProj j * M * firstCoordsProj j)) := by noncomm_ring
    _ = _ := by rw [lastCoordsProj_mul_self, sub_sub_cancel]

theorem valuation_lowerLeftBlock_mul_mul_le (j : ℕ) (M Mi : Matrix (Fin N) (Fin N) F) (hMi : ∀ x y, Valued.v (Mi x y) ≤ 1)
    (hl : ∀ x y : Fin N, y < x → Valued.v (M x y) < 1) (x y : Fin N) :
    Valued.v (((lastCoordsProj j * M * firstCoordsProj j : Matrix (Fin N) (Fin N) F) * Mi * (lastCoordsProj j * M * firstCoordsProj j) : Matrix (Fin N) (Fin N) F) x y) ≤
      exp (-2 : ℤ) := by
  refine mul_apply_le _ _ x y _ fun l => ?_
  have h1 : Valued.v (((lastCoordsProj j * M * firstCoordsProj j : Matrix (Fin N) (Fin N) F) * Mi) x l) ≤ exp (-1 : ℤ) :=
    mul_apply_le _ _ x l _ fun k => by
      calc _ ≤ exp (-1 : ℤ) * 1 := mul_le_mul' (valuation_lowerLeftBlock_le j M hl x k) (hMi k l)
        _ = _ := mul_one _
  calc _ ≤ exp (-1 : ℤ) * exp (-1 : ℤ) := mul_le_mul' h1 (valuation_lowerLeftBlock_le j M hl l y)
    _ = _ := by rw [exp_mul_exp]; norm_num

theorem pos_mem (H : Subgroup (GL (Fin N) F)) (hH : ∀ g, g ∈ H ↔ IsIwahoriElementGL g) (ϖ : F) (hv : Valued.v ϖ = exp (-1 : ℤ))
    (hϖ : ϖ ≠ 0) (j j' : ℕ) (i : GL (Fin N) F) (hi : i ∈ H) :
    ∃ a ∈ H, ∃ b ∈ H, cocharacterGL ϖ hϖ j * i * cocharacterGL ϖ hϖ j' = a * (cocharacterGL ϖ hϖ j * cocharacterGL ϖ hϖ j') * b := by
  obtain ⟨hM, hMi, hMl⟩ := (hH i).1 hi
  have hE2 := ex_sq j i.val (i⁻¹ : GL (Fin N) F).val
  have hE0 := ex_zero j i.val (i⁻¹ : GL (Fin N) F).val
  have hEs := ex_le j i.val (i⁻¹ : GL (Fin N) F).val hMi hMl
  have hb : unip _ hE2 ∈ H := (hH _).2 (isIwahoriElement_unipotent ϖ hv hϖ _ hE2 hE0 hEs)
  have ha : i * (unip _ hE2)⁻¹ ∈ H := mul_mem hi (inv_mem hb)
  have haI := (hH _).1 ha
  have haiI := (hH _).1 (inv_mem ha)
  have haval : (i * (unip _ hE2)⁻¹).val = i.val * (1 - lowerLeftCorrection j i.val (i⁻¹ : GL (Fin N) F).val) := rfl
  have hsm : ∀ x y : Fin N, j ≤ x.val → y.val < j → Valued.v ((i * (unip _ hE2)⁻¹).val x y) ≤ exp (-2 : ℤ) := by
    intro x y hx hy
    have e := congrFun (congrFun (lowerLeftBlock_mul_one_sub_correction j i.val (i⁻¹ : GL (Fin N) F).val (Units.mul_inv i)) x) y
    rw [lowerLeftBlock_apply, if_pos ⟨hy, by omega⟩] at e
    rw [haval, e]; exact valuation_lowerLeftBlock_mul_mul_le j _ _ hMi hMl x y
  refine ⟨cocharacterGL ϖ hϖ j * (i * (unip _ hE2)⁻¹) * (cocharacterGL ϖ hϖ j)⁻¹, (hH _).2 ?_,
    (cocharacterGL ϖ hϖ j')⁻¹ * unip _ hE2 * cocharacterGL ϖ hϖ j', (hH _).2 (isIwahoriElement_conj_unipotent ϖ hv hϖ j' _ hE2 hE0 hEs), by group⟩
  have hv1 : (cocharacterGL ϖ hϖ j * (i * (unip _ hE2)⁻¹) * (cocharacterGL ϖ hϖ j)⁻¹).val = conjByCocharacterDiag ϖ j (i * (unip _ hE2)⁻¹).val := rfl
  have hv2 : ((cocharacterGL ϖ hϖ j * (i * (unip _ hE2)⁻¹) * (cocharacterGL ϖ hϖ j)⁻¹)⁻¹).val = conjByCocharacterDiag ϖ j (i * (unip _ hE2)⁻¹)⁻¹.val := by
    rw [_root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv, ← mul_assoc]; rfl
  have e21 : exp (1 : ℤ) * exp (-2 : ℤ) = exp (-1 : ℤ) := by rw [exp_mul_exp]; norm_num
  have e11 : exp (1 : ℤ) * exp (-1 : ℤ) = 1 := by rw [exp_mul_exp]; norm_num
  refine ⟨fun x y => ?_, fun x y => ?_, fun x y hxy => ?_⟩
  · rw [hv1]
    by_cases h : j ≤ x.val ∧ y.val < j
    · rw [(valuation_conjDiagonalMatrix_le ϖ hv j _ x y).1 h]
      exact (mul_le_mul' le_rfl (hsm x y h.1 h.2)).trans (e21 ▸ le_of_lt exp_neg_lt_one)
    · exact ((valuation_conjDiagonalMatrix_le ϖ hv j _ x y).2 h).trans (haI.1 x y)
  · rw [hv2]
    by_cases h : j ≤ x.val ∧ y.val < j
    · rw [(valuation_conjDiagonalMatrix_le ϖ hv j _ x y).1 h]
      have hl := le_exp_of_lt_one (haiI.2.2 x y (by rw [Fin.lt_def]; omega))
      exact (mul_le_mul' le_rfl hl).trans e11.le
    · exact ((valuation_conjDiagonalMatrix_le ϖ hv j _ x y).2 h).trans (haiI.1 x y)
  · rw [hv1]
    by_cases h : j ≤ x.val ∧ y.val < j
    · rw [(valuation_conjDiagonalMatrix_le ϖ hv j _ x y).1 h]
      exact lt_of_le_of_lt ((mul_le_mul' le_rfl (hsm x y h.1 h.2)).trans e21.le) exp_neg_lt_one
    · exact lt_of_le_of_lt ((valuation_conjDiagonalMatrix_le ϖ hv j _ x y).2 h) (haI.2.2 x y hxy)
end IwahoriModel.IwahoriDoubleCosetMatrices
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
noncomputable section
open scoped Classical
namespace IwahoriModel.IwahoriDoubleCosetMatrices
open Matrix WithZero
variable {F : Type*} [Field F] [Valued F ℤᵐ⁰] {N : ℕ}

def IwahoriDiagonalDoubleCoset (j : ℕ) : Set (GL (Fin N) F) :=
  {g | ∃ a, IsIwahoriElementGL a ∧ ∃ b, IsIwahoriElementGL b ∧ ∃ ϖ : F, Valued.v ϖ = exp (-1 : ℤ) ∧
    g.val = a.val * diagonal (fun i : Fin N => if i.val < j then 1 else ϖ⁻¹) * b.val}

def diagonalUnit₂ (t : Fin N → F) (ht : ∀ x, t x ≠ 0) : GL (Fin N) F :=
  ⟨diagonal t, diagonal fun x => (t x)⁻¹, by rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext x; simp [ht x],
    by rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext x; simp [ht x]⟩

theorem isIwahoriElement_diagonalUnit (t : Fin N → F) (ht : ∀ x, t x ≠ 0) (hv : ∀ x, Valued.v (t x) = 1) : IsIwahoriElementGL (diagonalUnit₂ t ht) := by
  refine ⟨fun x y => ?_, fun x y => ?_, fun x y hxy => ?_⟩
  · show Valued.v (diagonal t x y) ≤ 1
    rw [diagonal_apply]; split_ifs with h
    · rw [hv]
    · simp
  · show Valued.v (diagonal (fun x => (t x)⁻¹) x y) ≤ 1
    rw [diagonal_apply]; split_ifs with h
    · rw [map_inv₀, hv, inv_one]
    · simp
  · show Valued.v (diagonal t x y) < 1
    rw [diagonal_apply, if_neg (ne_of_gt hxy), map_zero]; exact zero_lt_one

theorem mem_iwahoriDiagonalDoubleCoset_iff (H : Subgroup (GL (Fin N) F)) (hH : ∀ g, g ∈ H ↔ IsIwahoriElementGL g) (ϖ₀ : F)
    (hv : Valued.v ϖ₀ = exp (-1 : ℤ)) (hϖ : ϖ₀ ≠ 0) (j : ℕ) (g : GL (Fin N) F) :
    g ∈ IwahoriDiagonalDoubleCoset j ↔ ∃ h₁ ∈ H, ∃ h₂ ∈ H, g = h₁ * cocharacterGL ϖ₀ hϖ j * h₂ := by
  constructor
  · rintro ⟨a, ha, b, hb, ϖ, hvϖ, e⟩
    have hϖ' : ϖ ≠ 0 := fun h => by rw [h, map_zero] at hvϖ; exact exp_ne_zero hvϖ.symm
    set t : Fin N → F := fun x => if x.val < j then 1 else ϖ₀ * ϖ⁻¹ with ht
    have ht0 : ∀ x, t x ≠ 0 := fun x => by simp only [ht]; split_ifs <;> simp [hϖ, hϖ']
    have htv : ∀ x, Valued.v (t x) = 1 := fun x => by
      simp only [ht]; split_ifs
      · simp
      · rw [map_mul, map_inv₀, hv, hvϖ, mul_inv_cancel₀ (exp_ne_zero)]
    have hd : diagonal (fun i : Fin N => if i.val < j then 1 else ϖ⁻¹) = (cocharacterGL ϖ₀ hϖ j).val * (diagonalUnit₂ t ht0).val := by
      show _ = diagonal (cocharacterDiagEntry ϖ₀ j) * diagonal t
      rw [diagonal_mul_diagonal]; congr 1; funext x; simp only [cocharacterDiagEntry, ht]; split_ifs
      · simp
      · field_simp
    refine ⟨a, (hH a).2 ha, diagonalUnit₂ t ht0 * b, mul_mem ((hH _).2 (isIwahoriElement_diagonalUnit t ht0 htv)) ((hH b).2 hb), Units.ext ?_⟩
    rw [e, hd]; simp only [Units.val_mul, Matrix.mul_assoc]
  · rintro ⟨h₁, h1m, h₂, h2m, rfl⟩
    exact ⟨h₁, (hH _).1 h1m, h₂, (hH _).1 h2m, ϖ₀, hv, rfl⟩

theorem gl_comm (H : Subgroup (GL (Fin N) F)) (hH : ∀ g, g ∈ H ↔ IsIwahoriElementGL g) (j j' : ℕ)
    (A B : Finset (GL (Fin N) F ⧸ H)) (hA : ∀ y, y ∈ A ↔ y.out ∈ IwahoriDiagonalDoubleCoset j) (hB : ∀ y, y ∈ B ↔ y.out ∈ IwahoriDiagonalDoubleCoset j')
    (M : Type) [AddCommMonoid M] (f : GL (Fin N) F → M) (hf : ∀ x, ∀ h ∈ H, f (x * h) = f x) :
    ∑ y ∈ A, ∑ z ∈ B, f (y.out * z.out) = ∑ y ∈ B, ∑ z ∈ A, f (y.out * z.out) := by
  by_cases hex : ∃ ϖ : F, Valued.v ϖ = exp (-1 : ℤ)
  swap
  · have hA0 : A = ∅ := Finset.eq_empty_of_forall_notMem fun y hy => by
      obtain ⟨-, -, -, -, ϖ, hϖ, -⟩ := (hA y).1 hy; exact hex ⟨ϖ, hϖ⟩
    simp [hA0]
  obtain ⟨ϖ, hv⟩ := hex
  have hϖ : ϖ ≠ 0 := fun h => by rw [h, map_zero] at hv; exact exp_ne_zero hv.symm
  have hm := mem_iwahoriDiagonalDoubleCoset_iff H hH ϖ hv hϖ
  have hbi : ∀ i, BiInv H (IwahoriDiagonalDoubleCoset (N := N) (F := F) i) := by
    intro i x h hh
    simp only [hm]
    constructor
    · constructor
      · rintro ⟨h₁, h1m, h₂, h2m, e⟩
        exact ⟨h⁻¹ * h₁, mul_mem (inv_mem hh) h1m, h₂, h2m, by rw [show x = h⁻¹ * (h * x) by group, e]; group⟩
      · rintro ⟨h₁, h1m, h₂, h2m, rfl⟩
        exact ⟨h * h₁, mul_mem hh h1m, h₂, h2m, by group⟩
    · constructor
      · rintro ⟨h₁, h1m, h₂, h2m, e⟩
        exact ⟨h₁, h1m, h₂ * h⁻¹, mul_mem h2m (inv_mem hh), by rw [show x = x * h * h⁻¹ by group, e]; group⟩
      · rintro ⟨h₁, h1m, h₂, h2m, rfl⟩
        exact ⟨h₁, h1m, h₂ * h, mul_mem h2m hh, by group⟩
  have hprod : ∀ i i', ∀ a ∈ IwahoriDiagonalDoubleCoset (N := N) (F := F) i, ∀ b ∈ IwahoriDiagonalDoubleCoset i',
      ∃ h₁ ∈ H, ∃ h₂ ∈ H, a * b = h₁ * (cocharacterGL ϖ hϖ i * cocharacterGL ϖ hϖ i') * h₂ := by
    intro i i' a ha b hb
    obtain ⟨h₁, h1m, h₂, h2m, rfl⟩ := (hm i a).1 ha
    obtain ⟨h₃, h3m, h₄, h4m, rfl⟩ := (hm i' b).1 hb
    obtain ⟨a', ha', b', hb', e⟩ := pos_mem H hH ϖ hv hϖ i i' (h₂ * h₃) (mul_mem h2m h3m)
    refine ⟨h₁ * a', mul_mem h1m ha', b' * h₄, mul_mem hb' h4m, ?_⟩
    calc h₁ * cocharacterGL ϖ hϖ i * h₂ * (h₃ * cocharacterGL ϖ hϖ i' * h₄) = h₁ * (cocharacterGL ϖ hϖ i * (h₂ * h₃) * cocharacterGL ϖ hϖ i') * h₄ := by group
      _ = _ := by rw [e]; group
  refine conv_comm H (hbi j) (hbi j') A B hA hB (cocharacterGL ϖ hϖ j) (cocharacterGL ϖ hϖ j')
    ((hm j _).2 ⟨1, one_mem _, 1, one_mem _, by group⟩) ((hm j' _).2 ⟨1, one_mem _, 1, one_mem _, by group⟩)
    (P := {x | ∃ h₁ ∈ H, ∃ h₂ ∈ H, x = h₁ * (cocharacterGL ϖ hϖ j * cocharacterGL ϖ hϖ j') * h₂})
    (fun a ha b hb => hprod j j' a ha b hb) (fun a ha b hb => by
      obtain ⟨h₁, h1m, h₂, h2m, e⟩ := hprod j' j a ha b hb
      exact ⟨h₁, h1m, h₂, h2m, by rw [e, cocharacterGL_comm]⟩) (fun x hx => hx)
    (fun x hx => by obtain ⟨h₁, h1m, h₂, h2m, e⟩ := hx; exact ⟨h₁, h1m, h₂, h2m, by rw [e, cocharacterGL_comm]⟩) M f hf
end IwahoriModel.IwahoriDoubleCosetMatrices
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
noncomputable section
namespace IwahoriModel.IwahoriLevelModel₂.FrameDeterminantsIsogenyFactors
open Matrix

variable {R : Type*} [CommRing R] {V V' V'' : Type*} [AddCommGroup V] [Module R V] [AddCommGroup V'] [Module R V']
  [AddCommGroup V''] [Module R V''] {ι : Type*} [Fintype ι] [DecidableEq ι]

def detIn {P : Submodule R V} {P' : Submodule R V'} (e : Module.Basis ι R P) (e' : Module.Basis ι R P')
    (f : V →ₗ[R] V') (h : ∀ x ∈ P, f x ∈ P') : R :=
  (LinearMap.toMatrix e e' (f.restrict h)).det

theorem detIn_eq {P : Submodule R V} {P' : Submodule R V'} (e : Module.Basis ι R P) (e' : Module.Basis ι R P')
    (f : V →ₗ[R] V') (h : ∀ x ∈ P, f x ∈ P') :
    detIn e e' f h = (LinearMap.toMatrix e e' (f.restrict h)).det := rfl

theorem detIn_comp {P : Submodule R V} {P' : Submodule R V'} {P'' : Submodule R V''} (e : Module.Basis ι R P)
    (e' : Module.Basis ι R P') (e'' : Module.Basis ι R P'') (f : V →ₗ[R] V') (g : V' →ₗ[R] V'')
    (hf : ∀ x ∈ P, f x ∈ P') (hg : ∀ x ∈ P', g x ∈ P'') :
    detIn e e'' (g ∘ₗ f) (fun x hx => hg _ (hf x hx)) = detIn e' e'' g hg * detIn e e' f hf := by
  have : (g ∘ₗ f).restrict (fun x hx => hg _ (hf x hx)) = g.restrict hg ∘ₗ f.restrict hf := by
    ext x; rfl
  rw [detIn, detIn, detIn, this, LinearMap.toMatrix_comp e e' e'', det_mul]

theorem detIn_smul {P : Submodule R V} (e : Module.Basis ι R P) (c : R) (h : ∀ x ∈ P, (c • LinearMap.id : V →ₗ[R] V) x ∈ P) :
    detIn e e (c • LinearMap.id) h = c ^ Fintype.card ι := by
  have : (c • LinearMap.id : V →ₗ[R] V).restrict h = c • LinearMap.id := by
    ext x; rfl
  rw [detIn, this, map_smul, LinearMap.toMatrix_id, det_smul, det_one, mul_one]

theorem detIn_chg {P : Submodule R V} {P' : Submodule R V'} (e b : Module.Basis ι R P) (e' b' : Module.Basis ι R P')
    (f : V →ₗ[R] V') (h : ∀ x ∈ P, f x ∈ P') :
    detIn b b' f h * (b.toMatrix e).det = (b'.toMatrix e').det * detIn e e' f h := by
  rw [detIn, detIn, ← det_mul, ← det_mul, linearMap_toMatrix_mul_basis_toMatrix,
    basis_toMatrix_mul_linearMap_toMatrix]
end IwahoriModel.IwahoriLevelModel₂.FrameDeterminantsIsogenyFactors
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
noncomputable section
namespace IwahoriModel.IwahoriLevelModel₂.FrameDeterminantsIsogenyFactors
open UnitaryShimuraModels UnitaryShimuraModels.AbS

variable {R : Type} [CommRing R] {g g' g'' : ℕ} {X : AbS R g} {Y : AbS R g'} {Z : AbS R g''}

theorem isDifferential_comp {dX : X.Lie} {dY : Y.Lie} {dZ : Z.Lie} {φ : Hom X Y} {ψ : Hom Y Z} {Dφ : dX.V →ₗ[R] dY.V}
    {Dψ : dY.V →ₗ[R] dZ.V} (h1 : Lie.IsDifferentialOf dX dY φ Dφ) (h2 : Lie.IsDifferentialOf dY dZ ψ Dψ) :
    Lie.IsDifferentialOf dX dZ (Hom.comp ψ φ) (Dψ ∘ₗ Dφ) := by
  intro T _ _ I h a v
  rw [Hom.comp_app, h1, h2]
  rfl

theorem isDifferential_nsmul (n : ℕ) {dX : X.Lie} {dY : Y.Lie} {φ : Hom X Y} {Dφ : dX.V →ₗ[R] dY.V}
    (h : Lie.IsDifferentialOf dX dY φ Dφ) : Lie.IsDifferentialOf dX dY (n • φ) (n • Dφ) := by
  intro T _ _ I hI a v
  rw [Hom.app_nsmul, h, LinearMap.smul_apply, TensorProduct.tmul_smul, map_nsmul]

theorem isDifferential_unique₂ {dX : X.Lie} {dY : Y.Lie} {φ : Hom X Y} {D D' : dX.V →ₗ[R] dY.V}
    (h : Lie.IsDifferentialOf dX dY φ D) (h' : Lie.IsDifferentialOf dX dY φ D') : D = D' :=
  (lieD_holds R g g' X Y dX dY φ).unique h h'

theorem d_comm {O : Type} [Ring O] {i : O →+* End X} {i' : O →+* End Y} {dX : X.Lie} {dY : Y.Lie} {φ : Hom X Y}
    (hφ : IsOrderLinearHom i i' φ) {Dφ : dX.V →ₗ[R] dY.V} (hD : Lie.IsDifferentialOf dX dY φ Dφ) {Dv : O →+* Module.End R dX.V}
    {Dv' : O →+* Module.End R dY.V} (hv : ∀ b, Lie.IsDifferentialOf dX dX (End.h (i b)) (Dv b))
    (hv' : ∀ b, Lie.IsDifferentialOf dY dY (End.h (i' b)) (Dv' b)) (b : O) : Dφ ∘ₗ Dv b = Dv' b ∘ₗ Dφ := by
  have h2 := isDifferential_comp hD (hv' b)
  rw [← hφ b] at h2
  exact isDifferential_unique₂ (isDifferential_comp (hv b) hD) h2

theorem d_plus {O : Type} [Ring O] {i : O →+* End X} {i' : O →+* End Y} {dX : X.Lie} {dY : Y.Lie} {φ : Hom X Y}
    (hφ : IsOrderLinearHom i i' φ) {Dφ : dX.V →ₗ[R] dY.V} (hD : Lie.IsDifferentialOf dX dY φ Dφ) {Dv : O →+* Module.End R dX.V}
    {Dv' : O →+* Module.End R dY.V} (hv : ∀ b, Lie.IsDifferentialOf dX dX (End.h (i b)) (Dv b))
    (hv' : ∀ b, Lie.IsDifferentialOf dY dY (End.h (i' b)) (Dv' b)) (a : O) (c : R) :
    ∀ x ∈ LinearMap.ker (Dv a - c • (1 : Module.End R dX.V)),
      Dφ x ∈ LinearMap.ker (Dv' a - c • (1 : Module.End R dY.V)) := by
  intro x hx
  have e := congrArg (fun f => f x) (d_comm hφ hD hv hv' a)
  simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, sub_eq_zero,
    LinearMap.comp_apply] at hx e ⊢
  rw [← e, hx, map_smul]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {V V' : Type*} [AddCommGroup V] [Module R V] [AddCommGroup V']
  [Module R V']

theorem detIn_congr {P : Submodule R V} {P' : Submodule R V'} (e : Module.Basis ι R P) (e' : Module.Basis ι R P')
    {f f' : V →ₗ[R] V'} (hf : f = f') (h : ∀ x ∈ P, f x ∈ P') (h' : ∀ x ∈ P, f' x ∈ P') :
    detIn e e' f h = detIn e e' f' h' := by
  subst hf; rfl

theorem detIn_nsmul {P : Submodule R V} {P' : Submodule R V'} (e : Module.Basis ι R P) (e' : Module.Basis ι R P')
    (f : V →ₗ[R] V') (n : ℕ) (h : ∀ x ∈ P, f x ∈ P') (h' : ∀ x ∈ P, (n • f) x ∈ P') :
    detIn e e' (n • f) h' = (n : R) ^ Fintype.card ι * detIn e e' f h := by
  have : (n • f).restrict h' = (n : R) • f.restrict h := by
    ext x
    simp [LinearMap.restrict_apply, Nat.cast_smul_eq_nsmul]
  rw [detIn, detIn, this, map_smul, Matrix.det_smul]

theorem det_rel {dX : X.Lie} {dY : Y.Lie} {dZ : Z.Lie} {PX : Submodule R dX.V} {PY : Submodule R dY.V}
    {PZ : Submodule R dZ.V} (eX : Module.Basis ι R PX) (eY : Module.Basis ι R PY) (eZ : Module.Basis ι R PZ)
    {φ : Hom X Y} {ψ : Hom Y Z} {χ : Hom X Z} {Dφ : dX.V →ₗ[R] dY.V} {Dψ : dY.V →ₗ[R] dZ.V} {Dχ : dX.V →ₗ[R] dZ.V}
    (hφ : Lie.IsDifferentialOf dX dY φ Dφ) (hψ : Lie.IsDifferentialOf dY dZ ψ Dψ) (hχ : Lie.IsDifferentialOf dX dZ χ Dχ) (m n : ℕ)
    (hrel : m • Hom.comp ψ φ = n • χ) (h1 : ∀ x ∈ PX, Dφ x ∈ PY) (h2 : ∀ x ∈ PY, Dψ x ∈ PZ)
    (h3 : ∀ x ∈ PX, Dχ x ∈ PZ) :
    (m : R) ^ Fintype.card ι * (detIn eY eZ Dψ h2 * detIn eX eY Dφ h1) =
      (n : R) ^ Fintype.card ι * detIn eX eZ Dχ h3 := by
  have hn := isDifferential_nsmul n hχ
  rw [← hrel] at hn
  have e : m • (Dψ ∘ₗ Dφ) = n • Dχ := isDifferential_unique₂ (isDifferential_nsmul m (isDifferential_comp hφ hψ)) hn
  have h4 : ∀ x ∈ PX, (m • (Dψ ∘ₗ Dφ)) x ∈ PZ := fun x hx => by
    simpa using PZ.nsmul_mem (h2 _ (h1 x hx)) m
  have h5 : ∀ x ∈ PX, (n • Dχ) x ∈ PZ := fun x hx => by
    simpa using PZ.nsmul_mem (h3 x hx) n
  have key := detIn_congr eX eZ e h4 h5
  rw [detIn_nsmul eX eZ _ m (fun x hx => h2 _ (h1 x hx)) h4, detIn_nsmul eX eZ _ n h3 h5,
    detIn_comp eX eY eZ Dφ Dψ h1 h2] at key
  exact key
end IwahoriModel.IwahoriLevelModel₂.FrameDeterminantsIsogenyFactors
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
noncomputable section
namespace IwahoriModel.IwahoriLevelModel₂.FrameDeterminantsIsogenyFactors
open UnitaryShimuraModels UnitaryShimuraModels.AbS NumberField

variable {k : Type} [Field k] [NumberField k] {D : Dat k} {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω]
  {s : 𝓞 k →+* Ω}

theorem rel_comp {p p' p'' : InfiniteLevelPoint₂ D s} (δ δ' : D.G) (m m' m'' : ℕ) (φ : Hom p.X p'.X) (ψ : Hom p'.X p''.X)
    (χ : Hom p.X p''.X) (hφ : ∀ y, Hom.app φ _ (p.μ.η (δ • y)) = p'.μ.η (m • y))
    (hψ : ∀ y, Hom.app ψ _ (p'.μ.η (δ' • y)) = p''.μ.η (m' • y))
    (hχ : ∀ y, Hom.app χ _ (p.μ.η ((δ * δ') • y)) = p''.μ.η (m'' • y)) :
    m'' • Hom.comp ψ φ = (m * m') • χ := by
  rw [← sub_eq_zero]
  refine rigid_holds₂.2.1 Ω D.g D.g p.X p''.X _ 2 Nat.prime_two (by norm_num) ?_
  intro n x hx
  obtain ⟨y, rfl⟩ := p.μ.surj x (2 ^ n) (by positivity) hx
  have hy : y = (δ * δ') • ((δ * δ')⁻¹ • y) := (smul_inv_smul _ _).symm
  set y₀ := (δ * δ')⁻¹ • y
  rw [hy, Hom.app_sub, Hom.app_nsmul, Hom.app_nsmul, Hom.comp_app, hχ, mul_smul, hφ, smul_comm m δ' y₀, hψ,
    ← map_nsmul, ← map_nsmul, ← map_sub, smul_smul, smul_smul, smul_smul]
  rw [show m'' * m' * m = m * m' * m'' by ring, sub_self, map_zero]
end IwahoriModel.IwahoriLevelModel₂.FrameDeterminantsIsogenyFactors
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
noncomputable section
namespace IwahoriModel.IwahoriLevelModel₂.FrameDeterminantsIsogenyFactors
open UnitaryShimuraModels UnitaryShimuraModels.AbS NumberField

variable {k : Type} [Field k] [NumberField k] {D : Dat k} {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω]
  {s : 𝓞 k →+* Ω}

variable (D s) in
structure LieFr {g : ℕ} (X : AbS Ω g) (i : D.O →+* End X) : Type 1 where
  d : X.Lie
  Dv : D.O →+* Module.End Ω d.V
  hD : ∀ b, Lie.IsDifferentialOf d d (End.h (i b)) (Dv b)
  e : Module.Basis (Fin D.N) Ω (LinearMap.ker (Dv (D.a : D.O) - s (D.τ D.a) • (1 : Module.End Ω d.V)))

theorem isDifferential_id {R : Type} [CommRing R] {g : ℕ} {X : AbS R g} (d : X.Lie) : Lie.IsDifferentialOf d d (Hom.id X) LinearMap.id := by
  intro T _ _ I h a v
  rw [Hom.app_id]
  rfl

theorem detIn_id {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Submodule R V} (e : Module.Basis ι R P) (h : ∀ x ∈ P, (LinearMap.id : V →ₗ[R] V) x ∈ P) :
    detIn e e LinearMap.id h = 1 := by
  have : (LinearMap.id : V →ₗ[R] V).restrict h = LinearMap.id := by
    ext x; rfl
  rw [detIn, this, LinearMap.toMatrix_id, Matrix.det_one]

section
variable {g : ℕ} {X : AbS Ω g} {Y : AbS Ω g} {Z : AbS Ω g} {i : D.O →+* End X} {i' : D.O →+* End Y}
  {i'' : D.O →+* End Z}

def dOf (F : LieFr D s X i) (F' : LieFr D s Y i') (φ : Hom X Y) : F.d.V →ₗ[Ω] F'.d.V :=
  (lieD_holds Ω g g X Y F.d F'.d φ).exists.choose

theorem dOf_spec (F : LieFr D s X i) (F' : LieFr D s Y i') (φ : Hom X Y) : Lie.IsDifferentialOf F.d F'.d φ (dOf F F' φ) :=
  (lieD_holds Ω g g X Y F.d F'.d φ).exists.choose_spec

def detF (F : LieFr D s X i) (F' : LieFr D s Y i') (φ : Hom X Y) (hφ : IsOrderLinearHom i i' φ) : Ω :=
  detIn F.e F'.e (dOf F F' φ) (d_plus hφ (dOf_spec F F' φ) F.hD F'.hD (D.a : D.O) _)

theorem orderLinear_id₂ (i : D.O →+* End X) : IsOrderLinearHom i i (Hom.id X) := fun b => by simp

theorem orderLinear_comp₂ {φ : Hom X Y} {ψ : Hom Y Z} (hφ : IsOrderLinearHom i i' φ) (hψ : IsOrderLinearHom i' i'' ψ) :
    IsOrderLinearHom i i'' (Hom.comp ψ φ) := fun b => by
  rw [Hom.comp_assoc, hφ b, ← Hom.comp_assoc, hψ b, Hom.comp_assoc]

theorem oLin_nsmul {ι : Hom X Y} (h : IsOrderLinearHom i i' ι) (n : ℕ) : IsOrderLinearHom i i' (n • ι) := fun b => by
  rw [Hom.nsmul_comp, Hom.comp_nsmul, h b]

theorem frameDet_congr (F : LieFr D s X i) (F' : LieFr D s Y i') {φ φ' : Hom X Y} (e : φ = φ') (h : IsOrderLinearHom i i' φ)
    (h' : IsOrderLinearHom i i' φ') : detF F F' φ h = detF F F' φ' h' := by
  subst e; rfl

theorem frameDet_id (F : LieFr D s X i) : detF F F (Hom.id X) (orderLinear_id₂ i) = 1 := by
  unfold detF
  rw [detIn_congr F.e F.e (isDifferential_unique₂ (dOf_spec F F _) (isDifferential_id F.d)) _ (fun x hx => hx)]
  exact detIn_id _ _

theorem frameDet_comp (F : LieFr D s X i) (F' : LieFr D s Y i') (F'' : LieFr D s Z i'') {φ : Hom X Y} {ψ : Hom Y Z}
    (hφ : IsOrderLinearHom i i' φ) (hψ : IsOrderLinearHom i' i'' ψ) :
    detF F F'' (Hom.comp ψ φ) (orderLinear_comp₂ hφ hψ) = detF F' F'' ψ hψ * detF F F' φ hφ := by
  unfold detF
  have e := isDifferential_unique₂ (dOf_spec F F'' (Hom.comp ψ φ)) (isDifferential_comp (dOf_spec F F' φ) (dOf_spec F' F'' ψ))
  rw [detIn_congr F.e F''.e e _ (fun x hx => d_plus hψ (dOf_spec F' F'' ψ) F'.hD F''.hD (D.a : D.O) _ _
    (d_plus hφ (dOf_spec F F' φ) F.hD F'.hD (D.a : D.O) _ x hx))]
  exact detIn_comp F.e F'.e F''.e _ _ _ _

theorem frameDet_nsmul (F : LieFr D s X i) (F' : LieFr D s Y i') {ι : Hom X Y} (hι : IsOrderLinearHom i i' ι) (n : ℕ) :
    detF F F' (n • ι) (oLin_nsmul hι n) = (n : Ω) ^ D.N * detF F F' ι hι := by
  unfold detF
  have e := isDifferential_unique₂ (dOf_spec F F' (n • ι)) (isDifferential_nsmul n (dOf_spec F F' ι))
  rw [detIn_congr F.e F'.e e _ (fun x hx => by
    simpa using nsmul_mem (d_plus hι (dOf_spec F F' ι) F.hD F'.hD (D.a : D.O) _ x hx) n),
    detIn_nsmul F.e F'.e _ n (d_plus hι (dOf_spec F F' ι) F.hD F'.hD (D.a : D.O) _), Fintype.card_fin]

def frR (F G : LieFr D s X i) : Ω := detF F G (Hom.id X) (orderLinear_id₂ i)

theorem frameRatio_mul (F G H : LieFr D s X i) : frR G H * frR F G = frR F H := by
  have := frameDet_comp F G H (orderLinear_id₂ i) (orderLinear_id₂ i)
  unfold frR
  rw [← this]
  exact frameDet_congr F H (Hom.comp_id _) _ _

theorem frameRatio_self (F : LieFr D s X i) : frR F F = 1 := frameDet_id F

theorem frameRatio_ne_zero (F G : LieFr D s X i) : frR F G ≠ 0 := by
  intro h
  have := frameRatio_mul F G F
  rw [h, mul_zero, frameRatio_self] at this
  exact zero_ne_one this

theorem frameDet_eq_frameRatio_mul_mul (F G : LieFr D s X i) (F' G' : LieFr D s Y i') {φ : Hom X Y} (hφ : IsOrderLinearHom i i' φ) :
    detF G G' φ hφ = frR F' G' * detF F F' φ hφ * frR G F := by
  have h1 := frameDet_comp G F F' (orderLinear_id₂ i) hφ
  have h2 := frameDet_comp G F' G' hφ (orderLinear_id₂ i')
  have h1' : detF G F' φ hφ = detF F F' φ hφ * frR G F := (frameDet_congr G F' (Hom.comp_id φ) _ hφ).symm.trans h1
  have h2' : detF G G' φ hφ = frR F' G' * detF G F' φ hφ := (frameDet_congr G G' (Hom.id_comp φ) _ hφ).symm.trans h2
  rw [h2', h1', mul_assoc]
end

variable {p p' p'' : InfiniteLevelPoint₂ D s}

def RelBy (δ : D.G) (p p' : InfiniteLevelPoint₂ D s) (φ : Hom p.X p'.X) (m : ℕ) : Prop :=
  0 < m ∧ IsOrderLinearHom p.i p'.i φ ∧ ∀ y, Hom.app φ _ (p.μ.η (δ • y)) = p'.μ.η (m • y)

theorem relBy_of {δ : D.G} (h : Rel δ p p') : ∃ φ m, RelBy δ p p' φ m := by
  obtain ⟨m, c, c', φ, hm, -, -, hl, -, hη⟩ := h
  exact ⟨φ, m, hm, hl, hη⟩

open scoped Classical in
def isogenyFactor (F : LieFr D s p.X p.i) (F' : LieFr D s p'.X p'.i) (δ : D.G) : Ω :=
  if h : ∃ φ m, RelBy δ p p' φ m then
    detF F F' h.choose h.choose_spec.choose_spec.2.1 / (h.choose_spec.choose : Ω) ^ D.N
  else 1

theorem relBy_id (p : InfiniteLevelPoint₂ D s) : RelBy 1 p p (Hom.id p.X) 1 :=
  ⟨one_pos, orderLinear_id₂ p.i, fun y => by simp⟩

theorem pow_mul_frameDet_mul_frameDet_eq {δ δ' : D.G} (F : LieFr D s p.X p.i) (F' : LieFr D s p'.X p'.i) (F'' : LieFr D s p''.X p''.i)
    {φ : Hom p.X p'.X} {ψ : Hom p'.X p''.X} {χ : Hom p.X p''.X} {m m' m'' : ℕ} (hφ : RelBy δ p p' φ m)
    (hψ : RelBy δ' p' p'' ψ m') (hχ : RelBy (δ * δ') p p'' χ m'') :
    (m'' : Ω) ^ D.N * (detF F' F'' ψ hψ.2.1 * detF F F' φ hφ.2.1) =
      ((m * m' : ℕ) : Ω) ^ D.N * detF F F'' χ hχ.2.1 := by
  have hr := rel_comp δ δ' m m' m'' φ ψ χ hφ.2.2 hψ.2.2 hχ.2.2
  have := det_rel F.e F'.e F''.e (dOf_spec F F' φ) (dOf_spec F' F'' ψ) (dOf_spec F F'' χ) m'' (m * m') hr
    (d_plus hφ.2.1 (dOf_spec F F' φ) F.hD F'.hD (D.a : D.O) _)
    (d_plus hψ.2.1 (dOf_spec F' F'' ψ) F'.hD F''.hD (D.a : D.O) _)
    (d_plus hχ.2.1 (dOf_spec F F'' χ) F.hD F''.hD (D.a : D.O) _)
  rw [Fintype.card_fin] at this
  exact this

theorem relBy_comp {δ δ' : D.G} {φ : Hom p.X p'.X} {ψ : Hom p'.X p''.X} {m m' : ℕ} (hφ : RelBy δ p p' φ m)
    (hψ : RelBy δ' p' p'' ψ m') : RelBy (δ * δ') p p'' (Hom.comp ψ φ) (m * m') := by
  refine ⟨Nat.mul_pos hφ.1 hψ.1, fun b => ?_, fun y => ?_⟩
  · rw [Hom.comp_assoc, hφ.2.1 b, ← Hom.comp_assoc, hψ.2.1 b, Hom.comp_assoc]
  · rw [Hom.comp_app, mul_smul, hφ.2.2, smul_comm m δ' y, hψ.2.2, smul_smul, mul_comm m' m]

theorem isogenyFactor_eq (F : LieFr D s p.X p.i) (F' : LieFr D s p'.X p'.i) {δ : D.G} {φ : Hom p.X p'.X} {m : ℕ} (h : RelBy δ p p' φ m) :
    isogenyFactor F F' δ = detF F F' φ h.2.1 / (m : Ω) ^ D.N := by
  have hex : ∃ φ m, RelBy δ p p' φ m := ⟨φ, m, h⟩
  unfold isogenyFactor
  rw [dif_pos hex]
  have hc := hex.choose_spec.choose_spec
  have h1 : RelBy (δ * 1) p p' φ m := by rwa [mul_one]
  have key := pow_mul_frameDet_mul_frameDet_eq F F' F' hc (relBy_id p') h1
  rw [frameDet_id, one_mul, mul_one] at key
  have hm : (m : Ω) ≠ 0 := by exact_mod_cast h.1.ne'
  have hm1 : (hex.choose_spec.choose : Ω) ≠ 0 := by exact_mod_cast hc.1.ne'
  rw [div_eq_div_iff (pow_ne_zero _ hm1) (pow_ne_zero _ hm)]
  linear_combination key

theorem isogenyFactor_mul (F : LieFr D s p.X p.i) (F' : LieFr D s p'.X p'.i) (F'' : LieFr D s p''.X p''.i) {δ δ' : D.G} (h : ∃ φ m, RelBy δ p p' φ m)
    (h' : ∃ ψ m', RelBy δ' p' p'' ψ m') : isogenyFactor F F'' (δ * δ') = isogenyFactor F F' δ * isogenyFactor F' F'' δ' := by
  obtain ⟨φ, m, hφ⟩ := h
  obtain ⟨ψ, m', hψ⟩ := h'
  have hχ := relBy_comp hφ hψ
  have key := pow_mul_frameDet_mul_frameDet_eq F F' F'' hφ hψ hχ
  have hm : (m : Ω) ≠ 0 := by exact_mod_cast hφ.1.ne'
  have hm' : (m' : Ω) ≠ 0 := by exact_mod_cast hψ.1.ne'
  rw [isogenyFactor_eq F F'' hχ, isogenyFactor_eq F F' hφ, isogenyFactor_eq F' F'' hψ]
  have hmm : ((m * m' : ℕ) : Ω) ^ D.N ≠ 0 := pow_ne_zero _ (by push_cast; exact mul_ne_zero hm hm')
  rw [← mul_left_cancel₀ hmm key]
  push_cast
  field_simp
  ring

theorem isogenyFactor_ne_zero (F : LieFr D s p.X p.i) (F' : LieFr D s p'.X p'.i) {δ : D.G} (h : ∃ φ m, RelBy δ p p' φ m)
    (h' : ∃ ψ m', RelBy δ⁻¹ p' p ψ m') : isogenyFactor F F' δ ≠ 0 := by
  obtain ⟨φ, m, hφ⟩ := h
  obtain ⟨ψ, m', hψ⟩ := h'
  have hχ : RelBy (δ * δ⁻¹) p p (Hom.id p.X) 1 := by rw [mul_inv_cancel]; exact relBy_id p
  have key := pow_mul_frameDet_mul_frameDet_eq F F' F hφ hψ hχ
  rw [frameDet_id, mul_one, Nat.cast_one, one_pow, one_mul] at key
  have hm : (m : Ω) ≠ 0 := by exact_mod_cast hφ.1.ne'
  have hmm : ((m * m' : ℕ) : Ω) ^ D.N ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Nat.mul_pos hφ.1 hψ.1).ne')
  rw [isogenyFactor_eq F F' hφ]
  refine div_ne_zero (fun h0 => hmm ?_) (pow_ne_zero _ hm)
  rw [← key, h0, mul_zero]

theorem isogenyFactor_eq_one (F : LieFr D s p.X p.i) (F' : LieFr D s p'.X p'.i) {δ : D.G} {ι : Hom p.X p'.X} (hι : IsOrderLinearHom p.i p'.i ι) {m : ℕ}
    (h : RelBy δ p p' (m • ι) m) (h1 : detF F F' ι hι = 1) : isogenyFactor F F' δ = 1 := by
  rw [isogenyFactor_eq F F' h]
  have := frameDet_nsmul F F' hι m
  rw [h1, mul_one] at this
  rw [this, div_self (pow_ne_zero _ (by exact_mod_cast h.1.ne'))]


theorem isogenyFactor_eq_frameRatio_mul_mul (F G : LieFr D s p.X p.i) (F' G' : LieFr D s p'.X p'.i) {δ : D.G} (h : ∃ φ m, RelBy δ p p' φ m) :
    isogenyFactor G G' δ = frR F' G' * isogenyFactor F F' δ * frR G F := by
  obtain ⟨φ, m, hφ⟩ := h
  rw [isogenyFactor_eq G G' hφ, isogenyFactor_eq F F' hφ, frameDet_eq_frameRatio_mul_mul F G F' G' hφ.2.1]
  ring
end IwahoriModel.IwahoriLevelModel₂.FrameDeterminantsIsogenyFactors
end
end
