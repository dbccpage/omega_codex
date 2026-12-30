import Gln.Reciprocity.RegularWeight.Adeles.UnitaryGroup.Rank
import Gln.Reciprocity.RegularWeight.EtaleCohomology.EichlerShimura.Statement
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.LocalField
import Gln.Functoriality.SmallRank.EtaleCohomology.ShimuraTower.SmoothProjectiveBaseChange
import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.ShimuraVariety
import Gln.Functoriality.SmallRank.TraceFormula.OrdinaryFixedPoints.ParabolicSubgroup
import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.ShimuraDatum
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModel.Main
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open scoped NumberField TensorProduct Matrix Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
noncomputable section
namespace IwahoriModel
namespace IwahoriHull
open UnitarySimilitudeShimura UnitarySimilitudeShimura.B1
section mat
variable {k : Fld} [NumberField k] {w : Pl k} {N : ℕ}

def IsSmallBelowDiagonal (g : Matrix (Fin N) (Fin N) (Ew k w)) : Prop := ∀ i j : Fin N, j < i → Valued.v (g i j) < 1

theorem v_mul_lt {x y : Ew k w} (hx : Valued.v x < 1) (hy : Valued.v y ≤ 1) : Valued.v (x * y) < 1 := by
  rw [map_mul]
  calc Valued.v x * Valued.v y ≤ Valued.v x * 1 := by gcongr
    _ < 1 := by rwa [mul_one]

theorem v_mul_lt' {x y : Ew k w} (hx : Valued.v x ≤ 1) (hy : Valued.v y < 1) : Valued.v (x * y) < 1 := by
  rw [mul_comm]; exact v_mul_lt hy hx

theorem isSmallBelowDiagonal_mul {a b : Matrix (Fin N) (Fin N) (Ew k w)} (ha : IsIntegralLocalMatrix₂ a) (hb : IsIntegralLocalMatrix₂ b) (ha' : IsSmallBelowDiagonal a) (hb' : IsSmallBelowDiagonal b) :
    IsSmallBelowDiagonal (a * b) := fun i j hij => by
  rw [Matrix.mul_apply]
  refine Valuation.map_sum_lt _ one_ne_zero fun l _ => ?_
  by_cases hl : l < i
  · exact v_mul_lt (ha' i l hl) (hb l j)
  · exact v_mul_lt' (ha i l) (hb' l j (lt_of_lt_of_le hij (not_lt.1 hl)))

theorem isSmallBelowDiagonal_inv_mul_of_congr {a a' b : Matrix (Fin N) (Fin N) (Ew k w)} (ha' : IsIntegralLocalMatrix₂ a') (e : a' * a = 1)
    (hab : ∀ i j, Valued.v (b i j - a i j) < 1) : IsSmallBelowDiagonal (a' * b) := fun i j hij => by
  have hb : a' * b = 1 + a' * (b - a) := by rw [Matrix.mul_sub, e]; abel
  rw [hb, Matrix.add_apply, Matrix.one_apply_ne (ne_of_gt hij), zero_add, Matrix.mul_apply]
  refine Valuation.map_sum_lt _ one_ne_zero fun l _ => v_mul_lt' (ha' i l) ?_
  rw [Matrix.sub_apply]; exact hab l j

theorem norm_le_one {x : Ew k w} (h : Valued.v x ≤ 1) : ‖x‖ ≤ 1 :=
  (SymplecticTransfer.mem_int_iff x).1 ((HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).2 h)

theorem close_of {R : Finset (Ew k w)} (hR : ∀ x : Ew k w, ‖x‖ ≤ 1 → ∃ r ∈ R, ‖x - r‖ < 1) {x y : Ew k w}
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (e : (hR x hx).choose = (hR y hy).choose) : Valued.v (y - x) < 1 := by
  have h1 := (hR x hx).choose_spec.2
  have h2 := (hR y hy).choose_spec.2
  rw [e] at h1
  rw [norm_lt_one_iff] at h1 h2
  have : y - x = (y - (hR y hy).choose) - (x - (hR y hy).choose) := by ring
  rw [this]
  exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h2 h1)
end mat

section glob
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} {C : AdConj k} {w : Pl k} (ψ : Spl B N w)

def IntegralSubgroupAtPlace : Subgroup (UnitarySimilitudeGroupType B C) where
  carrier := {δ | AtW w δ ∧ IsIntegralLocalMatrix₂ (cw ψ δ) ∧ IsIntegralLocalMatrix₂ (cw ψ δ⁻¹)}
  mul_mem' := by
    intro a b ha hb
    obtain ⟨ha, ha1, ha2⟩ := ha
    obtain ⟨hb, hb1, hb2⟩ := hb
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨g, hg, e⟩ := ha
      obtain ⟨g', hg', e'⟩ := hb
      exact ⟨g * g', mul_mem hg hg', by simp [e, e']⟩
    · rw [splitComponent_mul]; exact isIntegralLocalMatrix_mul ha1 hb1
    · rw [mul_inv_rev, splitComponent_mul]; exact isIntegralLocalMatrix_mul hb2 ha2
  one_mem' := ⟨⟨1, one_mem _, rfl⟩, by rw [splitComponent_one]; exact isIntegralLocalMatrix_one, by rw [inv_one, splitComponent_one]; exact isIntegralLocalMatrix_one⟩
  inv_mem' := by
    intro a ha
    obtain ⟨ha, ha1, ha2⟩ := ha
    refine ⟨?_, ha2, by rwa [inv_inv]⟩
    obtain ⟨g, hg, e⟩ := ha
    exact ⟨g⁻¹, inv_mem hg, by simp [e]⟩

theorem conj_mem {κ h : UnitarySimilitudeGroupType B C} (hk : IsIntegralLocalMatrix₂ (cw ψ κ)) (hk' : IsIntegralLocalMatrix₂ (cw ψ κ⁻¹)) (hh : h ∈ IntegralSubgroupAtPlace ψ) :
    κ * h * κ⁻¹ ∈ IntegralSubgroupAtPlace ψ := by
  obtain ⟨ha, h1, h2⟩ := hh
  refine ⟨?_, ?_, ?_⟩
  · simpa using UnitaryShimuraModels.Tw.atPlace_conj₂ κ⁻¹ h ha
  · rw [splitComponent_mul, splitComponent_mul]; exact isIntegralLocalMatrix_mul (isIntegralLocalMatrix_mul hk h1) hk'
  · rw [show (κ * h * κ⁻¹)⁻¹ = κ * h⁻¹ * κ⁻¹ by group, splitComponent_mul, splitComponent_mul]
    exact isIntegralLocalMatrix_mul (isIntegralLocalMatrix_mul hk h2) hk'

variable [NeZero N] (K₁ : Subgroup (UnitarySimilitudeGroupType B C)) {E₀ : Fld}

def Hull (hI : EichlerShimuraIwahori.V.IsIwahoriLevelAt E₀ K₁ ψ) : Subgroup (UnitarySimilitudeGroupType B C) where
  carrier := {δ | ∃ h ∈ IntegralSubgroupAtPlace ψ, ∃ κ ∈ K₁, h * κ = δ}
  mul_mem' := by
    intro a b ha hb
    obtain ⟨h, hh, κ, hκ, rfl⟩ := ha
    obtain ⟨h', hh', κ', hκ', rfl⟩ := hb
    exact ⟨h * (κ * h' * κ⁻¹), mul_mem hh (conj_mem ψ (hI.1 κ hκ).1 (hI.1 _ (inv_mem hκ)).1 hh'),
      κ * κ', mul_mem hκ hκ', by group⟩
  one_mem' := ⟨1, one_mem _, 1, one_mem _, mul_one 1⟩
  inv_mem' := by
    intro a ha
    obtain ⟨h, hh, κ, hκ, rfl⟩ := ha
    refine ⟨κ⁻¹ * h⁻¹ * κ⁻¹⁻¹, conj_mem ψ (hI.1 _ (inv_mem hκ)).1 (by rw [inv_inv]; exact (hI.1 κ hκ).1)
      (inv_mem hh), κ⁻¹, inv_mem hκ, by group⟩
end glob
end IwahoriHull
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open scoped NumberField TensorProduct Matrix Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
noncomputable section
namespace IwahoriModel
namespace IwahoriHull
open UnitarySimilitudeShimura UnitarySimilitudeShimura.B1
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} {C : AdConj k} {w : Pl k} (ψ : Spl B N w)

def code (R : Finset (Ew k w)) (hR : ∀ x : Ew k w, ‖x‖ ≤ 1 → ∃ r ∈ R, ‖x - r‖ < 1) (h : UnitarySimilitudeGroupType B C) :
    Fin N → Fin N → Option R := fun i j =>
  if hx : ‖cw ψ h i j‖ ≤ 1 then some ⟨(hR _ hx).choose, (hR _ hx).choose_spec.1⟩ else none

theorem code_close {R : Finset (Ew k w)} (hR : ∀ x : Ew k w, ‖x‖ ≤ 1 → ∃ r ∈ R, ‖x - r‖ < 1) {x h : UnitarySimilitudeGroupType B C}
    (hx : IsIntegralLocalMatrix₂ (cw ψ x)) (hh : IsIntegralLocalMatrix₂ (cw ψ h)) (e : code ψ R hR x = code ψ R hR h) (i j : Fin N) :
    Valued.v (cw ψ h i j - cw ψ x i j) < 1 := by
  have e' := congrFun (congrFun e i) j
  have n1 := norm_le_one (hx i j)
  have n2 := norm_le_one (hh i j)
  simp only [code, dif_pos n1, dif_pos n2, Option.some.injEq, Subtype.mk.injEq] at e'
  exact close_of hR n1 n2 e'

variable [NeZero N] (K₁ : Subgroup (UnitarySimilitudeGroupType B C)) {E₀ : Fld}

theorem hull_spec (ho : IsOpen (K₁ : Set (UnitarySimilitudeGroupType B C))) (hc : IsCompact (K₁ : Set (UnitarySimilitudeGroupType B C)))
    (hI : EichlerShimuraIwahori.V.IsIwahoriLevelAt E₀ K₁ ψ) : ∃ K₂ : Subgroup (UnitarySimilitudeGroupType B C), IsOpen (K₂ : Set (UnitarySimilitudeGroupType B C)) ∧
      IsCompact (K₂ : Set (UnitarySimilitudeGroupType B C)) ∧ GoodAt E₀ K₂ ψ ∧
      ∀ δ ∈ K₂, (∀ i j : Fin N, j < i → Valued.v (cw ψ δ i j) < 1) → δ ∈ K₁ := by
  have := UnitarySimilitudeShimura.ShimuraTowerCohomology.isTopologicalGroup_unitarySimilitude (B := B) (C := C)
  have hle : K₁ ≤ Hull ψ K₁ hI := fun κ hκ => ⟨1, one_mem _, κ, hκ, one_mul κ⟩
  have hint : ∀ δ ∈ Hull ψ K₁ hI, IsIntegralLocalMatrix₂ (cw ψ δ) := by
    rintro _ ⟨h, hh, κ, hκ, rfl⟩
    rw [splitComponent_mul]; exact isIntegralLocalMatrix_mul hh.2.1 (hI.1 κ hκ).1
  have hopen : IsOpen (Hull ψ K₁ hI : Set (UnitarySimilitudeGroupType B C)) := Subgroup.isOpen_mono hle ho
  refine ⟨Hull ψ K₁ hI, hopen, ?_, ⟨hint, fun δ h1 h2 h3 => ⟨δ, ⟨h1, h2, h3⟩, 1, one_mem _, mul_one δ⟩,
    fun a δ ha hz => hle (hI.2.2 a δ ha hz)⟩, ?_⟩
  · obtain ⟨R, -, -, -, hR⟩ := SymplecticTransfer.exists_reps w
    let rep : (Fin N → Fin N → Option R) → UnitarySimilitudeGroupType B C := fun c =>
      if hc : ∃ x ∈ IntegralSubgroupAtPlace ψ, code ψ R hR x = c then hc.choose else 1
    have hcl : IsClosed (Hull ψ K₁ hI : Set (UnitarySimilitudeGroupType B C)) := Subgroup.isClosed_of_isOpen _ hopen
    refine IsCompact.of_isClosed_subset (isCompact_iUnion fun c => hc.image (continuous_const_mul (rep c))) hcl ?_
    rintro _ ⟨h, hh, κ, hκ, rfl⟩
    have hex : ∃ x ∈ IntegralSubgroupAtPlace ψ, code ψ R hR x = code ψ R hR h := ⟨h, hh, rfl⟩
    have hrep : rep (code ψ R hR h) = hex.choose := dif_pos hex
    obtain ⟨hxH, hxc⟩ := hex.choose_spec
    set x := hex.choose
    have hxh : x⁻¹ * h ∈ IntegralSubgroupAtPlace ψ := mul_mem (inv_mem hxH) hh
    have hlo : IsSmallBelowDiagonal (cw ψ (x⁻¹ * h)) := by
      rw [splitComponent_mul]
      exact isSmallBelowDiagonal_inv_mul_of_congr hxH.2.2 (splitComponent_inv_mul ψ x) (code_close ψ hR hxH.2.1 hh.2.1 hxc)
    refine Set.mem_iUnion.2 ⟨code ψ R hR h, x⁻¹ * h * κ, mul_mem (hI.2.1 _ hxh.1 hxh.2.1 hxh.2.2 hlo) hκ, ?_⟩
    show rep (code ψ R hR h) * (x⁻¹ * h * κ) = h * κ
    rw [hrep]; group
  · rintro _ ⟨h, hh, κ, hκ, rfl⟩ hlo
    have hk' := hI.1 _ (inv_mem hκ)
    have e : cw ψ h = cw ψ (h * κ) * cw ψ κ⁻¹ := by rw [← splitComponent_mul, mul_inv_cancel_right]
    have hh1 : h ∈ K₁ := hI.2.1 h hh.1 hh.2.1 hh.2.2 (by
      rw [e]; exact isSmallBelowDiagonal_mul (hint _ ⟨h, hh, κ, hκ, rfl⟩) hk'.1 hlo hk'.2)
    exact mul_mem hh1 hκ
end IwahoriHull
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
noncomputable section
namespace IwahoriModel.IwahoriLevelModel₂

theorem hullEx_holds : HullEx := by
  intro k E₀ _ _ B _ _ _ _ _ N _ C w ψ K₁ _ hop hco hiw
  exact IwahoriModel.IwahoriHull.hull_spec ψ K₁ hop hco hiw
end IwahoriModel.IwahoriLevelModel₂
end
end
