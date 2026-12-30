import Gln.Reciprocity.RegularWeight.HeckeAlgebras.OrdinaryCount.CosetCount
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.OrdinaryCount.StandardFlag
import Gln.Reciprocity.RegularWeight.AbelianVarieties.LocalTheory.ReductionSystems
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModels.BaseSchemes
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SiegelParabolic.TransversalCommutation
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.OrdinaryCount.MatchedTerms
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.OrdinaryCount.Degrees
import Gln.Reciprocity.RegularWeight.ModuliSpaces.ParahoricCells.LatticeLemmas
import Gln.Reciprocity.RegularWeight.EtaleCohomology.UnitaryVanishing.ComplexFibre
import Gln.Reciprocity.RegularWeight.EtaleCohomology.UnitaryVanishing.OrdinaryCount
import Gln.Reciprocity.RegularWeight.EtaleCohomology.UnitaryVanishing.RestrictionTheorem
section
set_option linter.unusedSectionVars false
open NumberField
open scoped Matrix
noncomputable section
namespace UnitaryCusps
namespace ParahoricDoubleCosetRepresentatives
open UnitaryVanishing

section abstract
variable {G A : Type} [Group G] [AddCommGroup A]

theorem orb_mk (H : Subgroup G) (p : H) (g : G) : (p • (g : G ⧸ H)) = ((p * g : G) : G ⧸ H) := rfl

theorem doubleCoset_eq_sum_of_cover (H : Subgroup G) (g : G) (f : G → A) (hf : IsRightInvariantUnder H f) {ι : Type} [Fintype ι] (R : ι → G)
    (hmem : ∀ a, ∃ p ∈ H, ∃ q ∈ H, R a = p * g * q) (hinj : ∀ a b, (R a)⁻¹ * R b ∈ H → a = b)
    (hcov : ∀ p ∈ H, ∃ a, (R a)⁻¹ * (p * g) ∈ H) (x : G) :
    doubleCosetOperator₄ H H g f x = ∑ a, f (x * R a) := by
  have horb : MulAction.orbit H (g : G ⧸ H) = Set.range (fun a => (R a : G ⧸ H)) := by
    ext c
    constructor
    · rintro ⟨p, rfl⟩
      obtain ⟨a, ha⟩ := hcov p p.2
      exact ⟨a, (QuotientGroup.eq.2 ha).trans (orb_mk H p g).symm⟩
    · rintro ⟨a, rfl⟩
      obtain ⟨p, hp, q, hq, e⟩ := hmem a
      refine ⟨⟨p, hp⟩, ?_⟩
      show (⟨p, hp⟩ : H) • (g : G ⧸ H) = (R a : G ⧸ H)
      rw [orb_mk, e]
      refine QuotientGroup.eq.2 ?_
      have : (p * g)⁻¹ * (p * g * q) = q := by group
      rw [this]; exact hq
  have hinj' : Function.Injective (fun a => (R a : G ⧸ H)) := fun a b e => hinj a b (QuotientGroup.eq.1 e)
  unfold doubleCosetOperator₄
  rw [horb, finsum_mem_range hinj', finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun a _ => ?_
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul H (R a)
  show f (x * (R a : G ⧸ H).out) = _
  rw [hh, ← mul_assoc, hf _ _ h.2]

open Classical in
theorem cover_of (H : Subgroup G) (g : G) {ι : Type} [Fintype ι] (R : ι → G)
    (hfin : (MulAction.orbit H (g : G ⧸ H)).Finite)
    (hsum : ∀ f : G → ((G ⧸ H) →₀ ℤ), IsRightInvariantUnder H f → doubleCosetOperator₄ H H g f 1 = ∑ a, f (1 * R a)) :
    ∀ k ∈ H, ∃ a, (R a)⁻¹ * (k * g) ∈ H := by
  intro k hk
  let f : G → ((G ⧸ H) →₀ ℤ) := fun x => Finsupp.single (x : G ⧸ H) 1
  have hf : IsRightInvariantUnder H f := fun x h hh => by
    simp only [f]; rw [QuotientGroup.mk_mul_of_mem x hh]
  have e := congrArg (fun F => F ((k * g : G) : G ⧸ H)) (hsum f hf)
  have hin : ((k * g : G) : G ⧸ H) ∈ MulAction.orbit H (g : G ⧸ H) := ⟨⟨k, hk⟩, orb_mk H _ g⟩
  simp only [doubleCosetOperator₄, f, one_mul, QuotientGroup.out_eq'] at e
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin, Finsupp.finsetSum_apply, Finsupp.finsetSum_apply] at e
  simp only [Finsupp.single_apply] at e
  rw [Finset.sum_ite_eq' _ _ (fun _ => (1 : ℤ))] at e
  rw [if_pos (hfin.mem_toFinset.2 hin)] at e
  by_contra hne
  push Not at hne
  have : ∀ a ∈ (Finset.univ : Finset ι), (if ((R a : G) : G ⧸ H) = ((k * g : G) : G ⧸ H) then (1 : ℤ) else 0) = 0 :=
    fun a _ => if_neg fun e' => hne a (QuotientGroup.eq.1 e')
  rw [Finset.sum_eq_zero this] at e
  exact one_ne_zero e
end abstract

end ParahoricDoubleCosetRepresentatives
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField
open scoped Matrix
noncomputable section
namespace UnitaryCusps
namespace ParahoricDoubleCosetRepresentatives
open IwahoriModel (Rank LocalGL₃ KLf DegOne)
open UnitaryVanishing
variable [Rank] {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E} {l : ℕ} {hl : l ≠ 0}

abbrev LocalFieldMatrix (u : AutomorphyLiftingStatement.Pl E) : Type := Matrix Ixh Ixh (DefiniteUnitaryGroup.Ew E u)

def SmallBelowDiagonalExcept (i : ℕ) (M : LocalFieldMatrix u) : Prop :=
  ∀ a b : Ixh, b.val < a.val → ¬ (b.val + 1 = i ∧ a.val = i) → Valued.v (M a b) < 1
def SmallBelowDiagonal (M : LocalFieldMatrix u) : Prop := ∀ a b : Ixh, b.val < a.val → Valued.v (M a b) < 1

theorem mem_parahoric_indicesExcept_iff (h : LevelDoubleCosetDecomposition) (hd : DegOne u l) {i : ℕ} (k : LocalGL₃ u) :
    k ∈ ParahoricSubgroup u l hl (indicesExcept i) ↔ k ∈ KLf u ∧ SmallBelowDiagonalExcept i k.val := by
  rw [(h E u l hl hd (indicesExcept i)).1 k]
  refine and_congr_right fun _ => ⟨fun H a b hab hm => ?_, fun H b hb x y hy hx => ?_⟩
  · have := a.isLt
    by_cases hx : a.val = i
    · exact H (b.val + 1) ⟨by omega, by omega, fun e => hm ⟨e, hx⟩⟩ a b (by omega) (by omega)
    · exact H a.val ⟨by omega, a.isLt, hx⟩ a b hab le_rfl
  · exact H x y (by omega) (fun e => hb.2.2 (by obtain ⟨e1, e2⟩ := e; omega))

theorem memIw (h : LevelDoubleCosetDecomposition) (hd : DegOne u l) (k : LocalGL₃ u) :
    k ∈ ParahoricSubgroup u l hl sAll ↔ k ∈ KLf u ∧ SmallBelowDiagonal k.val := by
  rw [(h E u l hl hd sAll).1 k]
  exact and_congr_right fun _ => ⟨fun H a b hab => H a.val ⟨by omega, a.isLt⟩ a b hab le_rfl,
    fun H b _ x y hy hx => H x y (by omega)⟩

theorem iwahori_le_parahoric_indicesExcept (h : LevelDoubleCosetDecomposition) (hd : DegOne u l) (i : ℕ) : ParahoricSubgroup u l hl sAll ≤ ParahoricSubgroup u l hl (indicesExcept i) := fun k hk => by
  rw [memIw h hd] at hk; rw [mem_parahoric_indicesExcept_iff h hd]; exact ⟨hk.1, fun a b hab _ => hk.2 a b hab⟩

theorem mem_maximalCompact_iff_integral (k : LocalGL₃ u) : k ∈ KLf u ↔ UnitarySimilitudeShimura.IsIntegralLocalMatrix₂ k.val ∧ UnitarySimilitudeShimura.IsIntegralLocalMatrix₂ (k⁻¹).val := UnitarySimilitudeShimura.CC.mem_integralGL_iff

theorem int_add {a b : DefiniteUnitaryGroup.Ew E u} (ha : Valued.v a ≤ 1) (hb : Valued.v b ≤ 1) : Valued.v (a + b) ≤ 1 :=
  (Valuation.map_add _ _ _).trans (max_le ha hb)

theorem int_one (a b : Ixh) : Valued.v ((1 : LocalFieldMatrix u) a b) ≤ 1 := by
  rw [Matrix.one_apply]; split_ifs <;> simp

theorem lam_val (i : ℕ) : (lam u l hl i).val =
    Matrix.diagonal fun a : Ixh => (l : DefiniteUnitaryGroup.Ew E u) ^ (if a.val < i then (1 : ℤ) else 0) := rfl
theorem lam_inv_val (i : ℕ) : ((lam u l hl i)⁻¹).val =
    Matrix.diagonal fun a : Ixh => (l : DefiniteUnitaryGroup.Ew E u) ^ (-(if a.val < i then (1 : ℤ) else 0)) := rfl

theorem lambda_inv_mul_mul_lambda_apply (i : ℕ) (M : LocalGL₃ u) (a b : Ixh) : ((lam u l hl i)⁻¹ * M * lam u l hl i).val a b =
    (if a.val < i then (l : DefiniteUnitaryGroup.Ew E u)⁻¹ else 1) * M.val a b * (if b.val < i then (l : DefiniteUnitaryGroup.Ew E u) else 1) := by
  rw [Units.val_mul, Units.val_mul, lam_val, lam_inv_val, Matrix.mul_diagonal, Matrix.diagonal_mul]
  split_ifs <;> simp

theorem lambda_mul_mul_lambda_inv_apply (i : ℕ) (M : LocalGL₃ u) (a b : Ixh) : (lam u l hl i * M * (lam u l hl i)⁻¹).val a b =
    (if a.val < i then (l : DefiniteUnitaryGroup.Ew E u) else 1) * M.val a b * (if b.val < i then (l : DefiniteUnitaryGroup.Ew E u)⁻¹ else 1) := by
  rw [Units.val_mul, Units.val_mul, lam_val, lam_inv_val, Matrix.mul_diagonal, Matrix.diagonal_mul]
  split_ifs <;> simp

theorem cutMatrix_eq_zero_of_not {j : ℕ} (M : PairAcrossCut j → DefiniteUnitaryGroup.Ew E u) {a b : Ixh} (h : ¬ (a.val < j ∧ j ≤ b.val)) : cutMatrix j M a b = 0 := by
  simp [cutMatrix, h]

theorem cutMatrix_apply_pair {j : ℕ} (M : PairAcrossCut j → DefiniteUnitaryGroup.Ew E u) (x : PairAcrossCut j) : cutMatrix j M x.1.1 x.1.2 = M x := by
  simp [cutMatrix, x.2]

theorem int_cut {j : ℕ} {M : PairAcrossCut j → DefiniteUnitaryGroup.Ew E u} (hM : ∀ x, Valued.v (M x) ≤ 1) (a b : Ixh) :
    Valued.v (cutMatrix j M a b) ≤ 1 := by
  unfold cutMatrix; simp only [Matrix.of_apply]; split_ifs
  · exact hM _
  · simp

theorem upperBlockUnipotent_mem_iwahori (h : LevelDoubleCosetDecomposition) (hd : DegOne u l) {j : ℕ} {M : PairAcrossCut j → DefiniteUnitaryGroup.Ew E u} (hM : ∀ x, Valued.v (M x) ≤ 1) :
    upU j M ∈ ParahoricSubgroup u l hl sAll := by
  rw [memIw h hd, mem_maximalCompact_iff_integral]
  refine ⟨⟨fun a b => ?_, fun a b => ?_⟩, fun a b hab => ?_⟩
  · exact int_add (int_one a b) (int_cut hM a b)
  · show Valued.v ((1 - cutMatrix j M) a b) ≤ 1
    rw [Matrix.sub_apply, sub_eq_add_neg]
    exact int_add (int_one a b) (by rw [Valuation.map_neg]; exact int_cut hM a b)
  · show Valued.v ((1 + cutMatrix j M) a b) < 1
    rw [Matrix.add_apply, Matrix.one_apply_ne (Fin.ne_of_val_ne (by omega)), cutMatrix_eq_zero_of_not M (by omega)]; simp

theorem lowerBlockUnipotent_mem_indicesExcept (h : LevelDoubleCosetDecomposition) (hd : DegOne u l) {i : ℕ} {M : PairAcrossCut i → DefiniteUnitaryGroup.Ew E u} (hM : ∀ x, Valued.v (M x) ≤ 1)
    (hM' : ∀ x, ¬ Mid x → Valued.v (M x) < 1) : lowerBlockUnipotent₂ i M ∈ ParahoricSubgroup u l hl (indicesExcept i) := by
  rw [mem_parahoric_indicesExcept_iff h hd, mem_maximalCompact_iff_integral]
  refine ⟨⟨fun a b => ?_, fun a b => ?_⟩, fun a b hab hm => ?_⟩
  · exact int_add (int_one b a) (int_cut hM b a)
  · show Valued.v ((1 - cutMatrix i M) b a) ≤ 1
    rw [Matrix.sub_apply, sub_eq_add_neg]
    exact int_add (int_one b a) (by rw [Valuation.map_neg]; exact int_cut hM b a)
  · show Valued.v ((1 + cutMatrix i M) b a) < 1
    rw [Matrix.add_apply, Matrix.one_apply_ne (Fin.ne_of_val_ne (by omega))]
    by_cases hc : b.val < i ∧ i ≤ a.val
    · have := cutMatrix_apply_pair M ⟨(b, a), hc⟩
      simp only at this
      rw [zero_add, this]
      exact hM' _ fun e => hm ⟨e.1, by have := e.2; simp at this; omega⟩
    · rw [cutMatrix_eq_zero_of_not M hc]; simp


theorem valued_lt_one_of_sum_lt_one {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → DefiniteUnitaryGroup.Ew E u) (q : ι)
    (hs : Valued.v (∑ c, f c) < 1) (ho : ∀ c, c ≠ q → Valued.v (f c) < 1) : Valued.v (f q) < 1 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q)] at hs
  have hr : Valued.v (∑ c ∈ Finset.univ.erase q, f c) < 1 :=
    ResidueFieldSmallEntries.valued_sum_lt_one fun c hc => ho c (Finset.ne_of_mem_erase hc)
  have := ResidueFieldSmallEntries.valued_sub_lt_one₂ hs hr
  simpa using this

theorem unit_of_sum {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → DefiniteUnitaryGroup.Ew E u) (q : ι)
    (hs : ∑ c, f c = 1) (ho : ∀ c, c ≠ q → Valued.v (f c) < 1) : Valued.v (f q) = 1 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q)] at hs
  have hr : Valued.v (∑ c ∈ Finset.univ.erase q, f c) < 1 :=
    ResidueFieldSmallEntries.valued_sum_lt_one fun c hc => ho c (Finset.ne_of_mem_erase hc)
  have e : f q = 1 - ∑ c ∈ Finset.univ.erase q, f c := by rw [← hs]; ring
  refine le_antisymm ?_ (not_lt.1 fun hlt => ?_)
  · rw [e]; exact (Valuation.map_sub _ _ _).trans (max_le (by simp) hr.le)
  · have := ResidueFieldSmallEntries.valued_add_lt_one₃ hlt hr
    rw [hs] at this; simp at this

theorem unit_of_mul {x y : DefiniteUnitaryGroup.Ew E u} (hx : Valued.v x ≤ 1) (hy : Valued.v y ≤ 1) (h : Valued.v (x * y) = 1) :
    Valued.v y = 1 :=
  le_antisymm hy (not_lt.1 fun hlt => by have := ResidueFieldSmallEntries.valued_mul_lt_one_of_le_of_lt hx hlt; rw [h] at this; exact lt_irrefl _ this)

theorem unit_of_mul' {x y : DefiniteUnitaryGroup.Ew E u} (hx : Valued.v x ≤ 1) (hy : Valued.v y ≤ 1) (h : Valued.v (x * y) = 1) :
    Valued.v x = 1 := unit_of_mul hy hx (by rw [mul_comm]; exact h)

theorem permMatrix_val_apply₂ (σ : Equiv.Perm Ixh) (a b : Ixh) : (localPermutationMatrix₂ u σ).val a b = if σ⁻¹ a = b then 1 else 0 := by
  show (σ⁻¹.permMatrix (DefiniteUnitaryGroup.Ew E u)) a b = _
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]

theorem permMatrix_inv_apply (σ : Equiv.Perm Ixh) (a b : Ixh) : ((localPermutationMatrix₂ u σ)⁻¹).val a b = if σ a = b then 1 else 0 := by
  show (σ.permMatrix (DefiniteUnitaryGroup.Ew E u)) a b = _
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]

theorem permMatrix_mul_apply₃ (σ : Equiv.Perm Ixh) (M : LocalGL₃ u) (a b : Ixh) : (localPermutationMatrix₂ u σ * M).val a b = M.val (σ⁻¹ a) b := by
  rw [Units.val_mul, Matrix.mul_apply]
  simp [permMatrix_val_apply₂]

theorem permMatrix_inv_mul_apply (σ : Equiv.Perm Ixh) (M : LocalGL₃ u) (a b : Ixh) : ((localPermutationMatrix₂ u σ)⁻¹ * M).val a b = M.val (σ a) b := by
  rw [Units.val_mul, Matrix.mul_apply]
  simp [permMatrix_inv_apply]

section fixI
variable {i : ℕ}

def indexOfLt (hi2 : i < 2 * Rank.r) : Ixh := ⟨i, hi2⟩
def idxIm (hi2 : i < 2 * Rank.r) : Ixh := ⟨i - 1, by omega⟩

theorem adjacentTransposition_eq_swap₂ (hi1 : 1 ≤ i) (hi2 : i < 2 * Rank.r) : adjacentTransposition i = Equiv.swap (idxIm hi2) (indexOfLt hi2) := dif_pos ⟨hi1, hi2⟩

theorem adjacentTransposition_inv₂ (i : ℕ) : (adjacentTransposition i)⁻¹ = adjacentTransposition i := by
  unfold adjacentTransposition; split_ifs <;> simp [Equiv.swap_inv]

theorem s_mul (hi1 : 1 ≤ i) (hi2 : i < 2 * Rank.r) (M : LocalGL₃ u) (a b : Ixh) :
    (localPermutationMatrix₂ u (adjacentTransposition i) * M).val a b = M.val (Equiv.swap (idxIm hi2) (indexOfLt hi2) a) b := by
  rw [permMatrix_mul_apply₃, adjacentTransposition_inv₂, adjacentTransposition_eq_swap₂ hi1 hi2]

theorem s_inv_mul (hi1 : 1 ≤ i) (hi2 : i < 2 * Rank.r) (M : LocalGL₃ u) (a b : Ixh) :
    ((localPermutationMatrix₂ u (adjacentTransposition i))⁻¹ * M).val a b = M.val (Equiv.swap (idxIm hi2) (indexOfLt hi2) a) b := by
  rw [permMatrix_inv_mul_apply, adjacentTransposition_eq_swap₂ hi1 hi2]

theorem s_P (h : LevelDoubleCosetDecomposition) (hd : DegOne u l) (hi1 : 1 ≤ i) (hi2 : i < 2 * Rank.r) :
    localPermutationMatrix₂ u (adjacentTransposition i) ∈ ParahoricSubgroup u l hl (indicesExcept i) := by
  rw [mem_parahoric_indicesExcept_iff h hd, mem_maximalCompact_iff_integral]
  refine ⟨⟨fun a b => ?_, fun a b => ?_⟩, fun a b hab hm => ?_⟩
  · rw [permMatrix_val_apply₂]; split_ifs <;> simp
  · rw [permMatrix_inv_apply]; split_ifs <;> simp
  · rw [permMatrix_val_apply₂, adjacentTransposition_inv₂, adjacentTransposition_eq_swap₂ hi1 hi2, if_neg]
    · simp
    intro e
    rw [Equiv.swap_apply_def] at e
    split_ifs at e with h1 h2
    · subst e; subst h1; simp [idxIm, indexOfLt] at hab; omega
    · subst e; subst h2; exact hm ⟨by simp [idxIm]; omega, rfl⟩
    · subst e; omega

theorem index_ne_pred_index (hi1 : 1 ≤ i) (hi2 : i < 2 * Rank.r) : indexOfLt hi2 ≠ idxIm hi2 := Fin.ne_of_val_ne (by simp [indexOfLt, idxIm]; omega)

def subdiagonalTransvection (hi1 : 1 ≤ i) (hi2 : i < 2 * Rank.r) (c : DefiniteUnitaryGroup.Ew E u) : LocalGL₃ u :=
  ⟨Matrix.transvection (indexOfLt hi2) (idxIm hi2) c, Matrix.transvection (indexOfLt hi2) (idxIm hi2) (-c),
    by rw [Matrix.transvection_mul_transvection_same _ _ (index_ne_pred_index hi1 hi2)]; simp,
    by rw [Matrix.transvection_mul_transvection_same _ _ (index_ne_pred_index hi1 hi2)]; simp⟩

theorem transvection_val_apply (hi1 : 1 ≤ i) (hi2 : i < 2 * Rank.r) (c : DefiniteUnitaryGroup.Ew E u) (a b : Ixh) :
    (subdiagonalTransvection hi1 hi2 c).val a b = (1 : LocalFieldMatrix u) a b + if indexOfLt hi2 = a ∧ idxIm hi2 = b then c else 0 := by
  show (Matrix.transvection _ _ c) a b = _
  simp [Matrix.transvection, Matrix.single_apply]

theorem transvection_inv_val_apply (hi1 : 1 ≤ i) (hi2 : i < 2 * Rank.r) (c : DefiniteUnitaryGroup.Ew E u) (a b : Ixh) :
    ((subdiagonalTransvection hi1 hi2 c)⁻¹).val a b = (1 : LocalFieldMatrix u) a b + if indexOfLt hi2 = a ∧ idxIm hi2 = b then -c else 0 := by
  show (Matrix.transvection _ _ (-c)) a b = _
  simp [Matrix.transvection, Matrix.single_apply]

theorem mul_transvection_val_apply (hi1 : 1 ≤ i) (hi2 : i < 2 * Rank.r) (c : DefiniteUnitaryGroup.Ew E u) (M : LocalGL₃ u) (a b : Ixh) :
    (M * subdiagonalTransvection hi1 hi2 c).val a b = M.val a b + if b = idxIm hi2 then M.val a (indexOfLt hi2) * c else 0 := by
  rw [Units.val_mul]
  show (M.val * (Matrix.transvection (indexOfLt hi2) (idxIm hi2) c : LocalFieldMatrix u)) a b = _
  rw [Matrix.transvection, Matrix.mul_add, Matrix.mul_one, Matrix.add_apply]
  congr 1
  by_cases hb : b = idxIm hi2
  · subst hb; rw [if_pos rfl, Matrix.mul_single_apply_same]
  · rw [if_neg hb]; simp [Matrix.mul_apply, Matrix.single_apply, Ne.symm hb]

theorem transvection_mul_val_apply (hi1 : 1 ≤ i) (hi2 : i < 2 * Rank.r) (c : DefiniteUnitaryGroup.Ew E u) (M : LocalGL₃ u) (a b : Ixh) :
    (subdiagonalTransvection hi1 hi2 c * M).val a b = M.val a b + if a = indexOfLt hi2 then c * M.val (idxIm hi2) b else 0 := by
  rw [Units.val_mul]
  show ((Matrix.transvection (indexOfLt hi2) (idxIm hi2) c : LocalFieldMatrix u) * M.val) a b = _
  rw [Matrix.transvection, Matrix.add_mul, Matrix.one_mul, Matrix.add_apply]
  congr 1
  by_cases ha : a = indexOfLt hi2
  · subst ha; rw [if_pos rfl, Matrix.single_mul_apply_same]
  · rw [if_neg ha]; simp [Matrix.mul_apply, Matrix.single_apply, Ne.symm ha]

theorem mem_parahoric_of_subdiagonal_entry_le_one (h : LevelDoubleCosetDecomposition) (hd : DegOne u l) (hi1 : 1 ≤ i) (hi2 : i < 2 * Rank.r) (Y : LocalGL₃ u)
    (hY : ∀ a b, ¬ (indexOfLt hi2 = a ∧ idxIm hi2 = b) → Y.val a b = (1 : LocalFieldMatrix u) a b)
    (hY' : ∀ a b, ¬ (indexOfLt hi2 = a ∧ idxIm hi2 = b) → (Y⁻¹).val a b = (1 : LocalFieldMatrix u) a b)
    (hc : Valued.v (Y.val (indexOfLt hi2) (idxIm hi2)) ≤ 1) (hc' : Valued.v ((Y⁻¹).val (indexOfLt hi2) (idxIm hi2)) ≤ 1) :
    Y ∈ ParahoricSubgroup u l hl (indicesExcept i) := by
  rw [mem_parahoric_indicesExcept_iff h hd, mem_maximalCompact_iff_integral]
  refine ⟨⟨fun a b => ?_, fun a b => ?_⟩, fun a b hab hm => ?_⟩
  · by_cases e : indexOfLt hi2 = a ∧ idxIm hi2 = b
    · obtain ⟨rfl, rfl⟩ := e; exact hc
    · rw [hY a b e]; exact int_one a b
  · by_cases e : indexOfLt hi2 = a ∧ idxIm hi2 = b
    · obtain ⟨rfl, rfl⟩ := e; exact hc'
    · rw [hY' a b e]; exact int_one a b
  · have e : ¬ (indexOfLt hi2 = a ∧ idxIm hi2 = b) := fun ⟨e1, e2⟩ => hm ⟨by subst e2; simp [idxIm]; omega, by subst e1; rfl⟩
    rw [hY a b e, Matrix.one_apply_ne (Fin.ne_of_val_ne (by omega))]; simp

theorem one_conj_lambda_inv_entry (hd : DegOne u l) (a b : Ixh) : (if a.val < i then (l : DefiniteUnitaryGroup.Ew E u)⁻¹ else 1) * (1 : LocalFieldMatrix u) a b *
    (if b.val < i then (l : DefiniteUnitaryGroup.Ew E u) else 1) = (1 : LocalFieldMatrix u) a b := by
  have := IwahoriModel.DegreeOnePlaceValuation.l_ne hd
  by_cases e : a = b
  · subst e; rw [Matrix.one_apply_eq]; split_ifs <;> field_simp
  · rw [Matrix.one_apply_ne e]; simp

theorem one_conj_lambda_entry (hd : DegOne u l) (a b : Ixh) : (if a.val < i then (l : DefiniteUnitaryGroup.Ew E u) else 1) * (1 : LocalFieldMatrix u) a b *
    (if b.val < i then (l : DefiniteUnitaryGroup.Ew E u)⁻¹ else 1) = (1 : LocalFieldMatrix u) a b := by
  have := IwahoriModel.DegreeOnePlaceValuation.l_ne hd
  by_cases e : a = b
  · subst e; rw [Matrix.one_apply_eq]; split_ifs <;> field_simp
  · rw [Matrix.one_apply_ne e]; simp

theorem lam_inv_transvection_lam_mem_parahoric (h : LevelDoubleCosetDecomposition) (hd : DegOne u l) (hi1 : 1 ≤ i) (hi2 : i < 2 * Rank.r) {c : DefiniteUnitaryGroup.Ew E u}
    (hc : Valued.v c ≤ 1) : (lam u l hl i)⁻¹ * subdiagonalTransvection hi1 hi2 c * lam u l hl i ∈ ParahoricSubgroup u l hl (indicesExcept i) := by
  have hinv : ((lam u l hl i)⁻¹ * subdiagonalTransvection hi1 hi2 c * lam u l hl i)⁻¹ =
      (lam u l hl i)⁻¹ * (subdiagonalTransvection hi1 hi2 c)⁻¹ * lam u l hl i := by group
  have hl1 : Valued.v (l : DefiniteUnitaryGroup.Ew E u) ≤ 1 := IwahoriModel.DegreeOnePlaceValuation.v_le_one_nat l
  have key : ∀ (M : LocalGL₃ u) (c' : DefiniteUnitaryGroup.Ew E u), Valued.v c' ≤ 1 →
      (∀ a b, M.val a b = (1 : LocalFieldMatrix u) a b + if indexOfLt hi2 = a ∧ idxIm hi2 = b then c' else 0) →
      (∀ a b, ¬ (indexOfLt hi2 = a ∧ idxIm hi2 = b) → ((lam u l hl i)⁻¹ * M * lam u l hl i).val a b = (1 : LocalFieldMatrix u) a b) ∧
      Valued.v (((lam u l hl i)⁻¹ * M * lam u l hl i).val (indexOfLt hi2) (idxIm hi2)) ≤ 1 := by
    intro M c' hc' hM
    refine ⟨fun a b e => ?_, ?_⟩
    · rw [lambda_inv_mul_mul_lambda_apply, hM, if_neg e, add_zero, one_conj_lambda_inv_entry hd]
    · have e1 : ¬ (indexOfLt hi2).val < i := by simp [indexOfLt]
      have e2 : (idxIm hi2).val < i := by simp [idxIm]; omega
      rw [lambda_inv_mul_mul_lambda_apply, hM, if_pos (show indexOfLt hi2 = indexOfLt hi2 ∧ idxIm hi2 = idxIm hi2 from ⟨rfl, rfl⟩),
        Matrix.one_apply_ne (index_ne_pred_index hi1 hi2), if_neg e1, if_pos e2, zero_add, one_mul]
      exact ResidueFieldSmallEntries.int_mul hc' hl1
  have k1 := key _ c hc (transvection_val_apply hi1 hi2 c)
  have k2 := key _ (-c) (by rwa [Valuation.map_neg]) (transvection_inv_val_apply hi1 hi2 c)
  rw [← hinv] at k2
  exact mem_parahoric_of_subdiagonal_entry_le_one h hd hi1 hi2 _ k1.1 k2.1 k1.2 k2.2

theorem lam_transvection_lam_inv_mem_parahoric (h : LevelDoubleCosetDecomposition) (hd : DegOne u l) (hi1 : 1 ≤ i) (hi2 : i < 2 * Rank.r) {c : DefiniteUnitaryGroup.Ew E u}
    (hc : Valued.v (c * (l : DefiniteUnitaryGroup.Ew E u)⁻¹) ≤ 1) :
    lam u l hl i * subdiagonalTransvection hi1 hi2 c * (lam u l hl i)⁻¹ ∈ ParahoricSubgroup u l hl (indicesExcept i) := by
  have hinv : (lam u l hl i * subdiagonalTransvection hi1 hi2 c * (lam u l hl i)⁻¹)⁻¹ =
      lam u l hl i * (subdiagonalTransvection hi1 hi2 c)⁻¹ * (lam u l hl i)⁻¹ := by group
  have key : ∀ (M : LocalGL₃ u) (c' : DefiniteUnitaryGroup.Ew E u), Valued.v (c' * (l : DefiniteUnitaryGroup.Ew E u)⁻¹) ≤ 1 →
      (∀ a b, M.val a b = (1 : LocalFieldMatrix u) a b + if indexOfLt hi2 = a ∧ idxIm hi2 = b then c' else 0) →
      (∀ a b, ¬ (indexOfLt hi2 = a ∧ idxIm hi2 = b) → (lam u l hl i * M * (lam u l hl i)⁻¹).val a b = (1 : LocalFieldMatrix u) a b) ∧
      Valued.v ((lam u l hl i * M * (lam u l hl i)⁻¹).val (indexOfLt hi2) (idxIm hi2)) ≤ 1 := by
    intro M c' hc' hM
    refine ⟨fun a b e => ?_, ?_⟩
    · rw [lambda_mul_mul_lambda_inv_apply, hM, if_neg e, add_zero, one_conj_lambda_entry hd]
    · have e1 : ¬ (indexOfLt hi2).val < i := by simp [indexOfLt]
      have e2 : (idxIm hi2).val < i := by simp [idxIm]; omega
      rw [lambda_mul_mul_lambda_inv_apply, hM, if_pos (show indexOfLt hi2 = indexOfLt hi2 ∧ idxIm hi2 = idxIm hi2 from ⟨rfl, rfl⟩),
        Matrix.one_apply_ne (index_ne_pred_index hi1 hi2), if_neg e1, if_pos e2, zero_add, one_mul]
      exact hc'
  have k1 := key _ c hc (transvection_val_apply hi1 hi2 c)
  have k2 := key _ (-c) (by rwa [neg_mul, Valuation.map_neg]) (transvection_inv_val_apply hi1 hi2 c)
  rw [← hinv] at k2
  exact mem_parahoric_of_subdiagonal_entry_le_one h hd hi1 hi2 _ k1.1 k2.1 k1.2 k2.2

end fixI
end ParahoricDoubleCosetRepresentatives
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField
open scoped Matrix
noncomputable section
namespace UnitaryCusps
namespace ParahoricDoubleCosetRepresentatives
open IwahoriModel (Rank LocalGL₃ KLf DegOne)
open UnitaryVanishing
variable [Rank] {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E} {l : ℕ} {hl : l ≠ 0} {i : ℕ}

theorem one_sub_mul (C Y : LocalFieldMatrix u) (a b : Ixh) : ((1 - C) * Y) a b = Y a b - ∑ c, C a c * Y c b := by
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, Matrix.mul_apply]

theorem upperRep_inv_mul_mul_lambda_apply (N : PairAcrossCut i → Fin l) (M : LocalGL₃ u) (a b : Ixh) :
    ((upR u l hl i N)⁻¹ * M * lam u l hl i).val a b = (if a.val < i then (l : DefiniteUnitaryGroup.Ew E u)⁻¹ else 1) *
      ((1 - cutMatrix i (fun x => ((N x).val : DefiniteUnitaryGroup.Ew E u))) * M.val) a b * (if b.val < i then (l : DefiniteUnitaryGroup.Ew E u) else 1) := by
  have : (upR u l hl i N)⁻¹ * M * lam u l hl i =
      (lam u l hl i)⁻¹ * ((upU i (fun x => ((N x).val : DefiniteUnitaryGroup.Ew E u)))⁻¹ * M) * lam u l hl i := by
    simp only [upR, mul_inv_rev, mul_assoc]
  rw [this, lambda_inv_mul_mul_lambda_apply, Units.val_mul]; rfl

variable (hi1 : 1 ≤ i) (hi2 : i < 2 * Rank.r)
include hi1 hi2

def xMid : PairAcrossCut i := ⟨(idxIm hi2, indexOfLt hi2), by simp [idxIm, indexOfLt]; omega⟩

theorem mid_eq (x : PairAcrossCut i) (hx : Mid x) : x = xMid hi1 hi2 := by
  obtain ⟨⟨a, b⟩, hab⟩ := x
  simp only [Mid] at hx
  apply Subtype.ext; simp only [xMid, idxIm, indexOfLt, Prod.mk.injEq]
  exact ⟨Fin.ext (by simp; omega), Fin.ext (by simp; omega)⟩

theorem mid_entry (h : LevelDoubleCosetDecomposition) (hd : DegOne u l) (N : PairAcrossCut i → Fin l) (M : LocalGL₃ u)
    (hZ : (upR u l hl i N)⁻¹ * M * lam u l hl i ∈ ParahoricSubgroup u l hl (indicesExcept i)) :
    Valued.v (M.val (idxIm hi2) (indexOfLt hi2) - ∑ c, cutMatrix i (fun x => ((N x).val : DefiniteUnitaryGroup.Ew E u)) (idxIm hi2) c * M.val c (indexOfLt hi2)) < 1 := by
  have hI := (mem_maximalCompact_iff_integral _).1 ((mem_parahoric_indicesExcept_iff h hd _).1 hZ).1 |>.1 (idxIm hi2) (indexOfLt hi2)
  rw [upperRep_inv_mul_mul_lambda_apply, one_sub_mul] at hI
  have e1 : (idxIm hi2).val < i := by simp [idxIm]; omega
  have e2 : ¬ (indexOfLt hi2).val < i := by simp [indexOfLt]
  rw [if_pos e1, if_neg e2, mul_one] at hI
  exact (ResidueFieldSmallEntries.inv_int_iff hd _).1 hI

theorem transvection_mem_parahoric (h : LevelDoubleCosetDecomposition) (hd : DegOne u l) {c : DefiniteUnitaryGroup.Ew E u} (hc : Valued.v c ≤ 1) :
    subdiagonalTransvection hi1 hi2 c ∈ ParahoricSubgroup u l hl (indicesExcept i) := by
  refine mem_parahoric_of_subdiagonal_entry_le_one h hd hi1 hi2 _ (fun a b e => ?_) (fun a b e => ?_) ?_ ?_
  · rw [transvection_val_apply, if_neg e, add_zero]
  · rw [transvection_inv_val_apply, if_neg e, add_zero]
  · rw [transvection_val_apply, if_pos ⟨rfl, rfl⟩, Matrix.one_apply_ne (index_ne_pred_index hi1 hi2), zero_add]; exact hc
  · rw [transvection_inv_val_apply, if_pos ⟨rfl, rfl⟩, Matrix.one_apply_ne (index_ne_pred_index hi1 hi2), zero_add, Valuation.map_neg]; exact hc

theorem vertex_fullLevel : IsLevelVertex sAll i := Or.inr (Or.inr ⟨⟨hi1, hi2⟩, hi2⟩)

theorem exists_upperRep_coset_of_unit (h : LevelDoubleCosetDecomposition) (hd : DegOne u l) (k : LocalGL₃ u) (hk : k ∈ ParahoricSubgroup u l hl (indicesExcept i))
    (hu : Valued.v (k.val (indexOfLt hi2) (indexOfLt hi2)) = 1) :
    ∃ N, (upR u l hl i N)⁻¹ * (k * lam u l hl i) ∈ ParahoricSubgroup u l hl (indicesExcept i) := by
  have hk' := (mem_parahoric_indicesExcept_iff h hd _).1 hk
  have hKi := (mem_maximalCompact_iff_integral _).1 hk'.1
  have h0 : k.val (indexOfLt hi2) (indexOfLt hi2) ≠ 0 := fun e => by rw [e] at hu; simp at hu
  set c := -(k.val (indexOfLt hi2) (idxIm hi2) * (k.val (indexOfLt hi2) (indexOfLt hi2))⁻¹) with hcdef
  have hc : Valued.v c ≤ 1 := by
    rw [hcdef, Valuation.map_neg, map_mul, map_inv₀, hu, inv_one, mul_one]; exact hKi.1 _ _
  have hT := transvection_mem_parahoric hi1 hi2 h hd (hl := hl) hc
  have hk2 : k * subdiagonalTransvection hi1 hi2 c ∈ ParahoricSubgroup u l hl sAll := by
    rw [memIw h hd]
    refine ⟨((mem_parahoric_indicesExcept_iff h hd _).1 (mul_mem hk hT)).1, fun a b hab => ?_⟩
    rw [mul_transvection_val_apply]
    by_cases hb : b = idxIm hi2
    · subst hb
      rw [if_pos rfl]
      by_cases ha : a = indexOfLt hi2
      · subst ha; rw [hcdef]; field_simp; simp
      · have ha' : i < a.val := by
          have : a.val ≠ i := fun e => ha (Fin.ext (by simp [indexOfLt, e]))
          simp [idxIm] at hab; omega
        refine ResidueFieldSmallEntries.valued_add_lt_one₃ (hk'.2 _ _ hab fun e => by omega) (ResidueFieldSmallEntries.valued_mul_lt_one_of_lt_of_le ?_ hc)
        exact hk'.2 _ _ (by simp [indexOfLt]; omega) fun e => by simp [indexOfLt] at e
    · rw [if_neg hb, add_zero]
      exact hk'.2 _ _ hab fun e => hb (Fin.ext (by simp [idxIm]; omega))
  have hfin := (h E u l hl hd sAll).2.1 sAll (lam u l hl i)
  obtain ⟨N, hN⟩ := cover_of (ParahoricSubgroup u l hl sAll) (lam u l hl i) (upR u l hl i) hfin
    (fun f hf => ((h E u l hl hd sAll).2.2 _ f i (vertex_fullLevel hi1 hi2) hf 1).1) _ hk2
  refine ⟨N, ?_⟩
  have e : (upR u l hl i N)⁻¹ * (k * lam u l hl i) = (upR u l hl i N)⁻¹ * (k * subdiagonalTransvection hi1 hi2 c * lam u l hl i) *
      ((lam u l hl i)⁻¹ * subdiagonalTransvection hi1 hi2 c * lam u l hl i)⁻¹ := by group
  rw [e]
  exact mul_mem (iwahori_le_parahoric_indicesExcept h hd i (by simpa [mul_assoc] using hN)) (inv_mem (lam_inv_transvection_lam_mem_parahoric h hd hi1 hi2 hc))



theorem exists_swapped_upperRep_coset (h : LevelDoubleCosetDecomposition) (hd : DegOne u l) (k : LocalGL₃ u) (hk : k ∈ ParahoricSubgroup u l hl (indicesExcept i))
    (hu : Valued.v (k.val (indexOfLt hi2) (indexOfLt hi2)) ≠ 1) :
    ∃ N : {N : PairAcrossCut i → Fin l // NoMid N},
      (localPermutationMatrix₂ u (adjacentTransposition i) * upR u l hl i N.1 * localPermutationMatrix₂ u (adjacentTransposition i))⁻¹ * (k * lam u l hl i) ∈ ParahoricSubgroup u l hl (indicesExcept i) := by
  have hk' := (mem_parahoric_indicesExcept_iff h hd _).1 hk
  have hKi := (mem_maximalCompact_iff_integral _).1 hk'.1
  have hki := (mem_parahoric_indicesExcept_iff h hd _).1 (inv_mem hk)
  have hKi' := (mem_maximalCompact_iff_integral _).1 hki.1
  have hsm : Valued.v (k.val (indexOfLt hi2) (indexOfLt hi2)) < 1 := lt_of_le_of_ne (hKi.1 _ _) hu
  have e1 : ((k⁻¹).val * k.val) (indexOfLt hi2) (indexOfLt hi2) = 1 := by rw [← Units.val_mul, inv_mul_cancel]; simp
  rw [Matrix.mul_apply] at e1
  have hun := unit_of_sum _ (idxIm hi2) e1 fun c hc => by
    by_cases c1 : c = indexOfLt hi2
    · subst c1; exact ResidueFieldSmallEntries.valued_mul_lt_one_of_le_of_lt (hKi'.1 _ _) hsm
    · have c2 : c.val ≠ i := fun e => c1 (Fin.ext (by simp [indexOfLt, e]))
      have c3 : c.val ≠ i - 1 := fun e => hc (Fin.ext (by simp [idxIm, e]))
      rcases lt_or_gt_of_ne c2 with c4 | c4
      · exact ResidueFieldSmallEntries.valued_mul_lt_one_of_lt_of_le (hki.2 _ _ (by simp [indexOfLt]; omega) fun e => by simp [indexOfLt] at e; omega) (hKi.1 _ _)
      · exact ResidueFieldSmallEntries.valued_mul_lt_one_of_le_of_lt (hKi'.1 _ _) (hk'.2 _ _ (by simp [indexOfLt]; omega) fun e => by simp [indexOfLt] at e)
  have hun2 := unit_of_mul (hKi'.1 _ _) (hKi.1 _ _) hun
  have hs := s_P h hd (hl := hl) hi1 hi2
  have hk2 : (localPermutationMatrix₂ u (adjacentTransposition i))⁻¹ * k ∈ ParahoricSubgroup u l hl (indicesExcept i) := mul_mem (inv_mem hs) hk
  have hk2a : ∀ a b, ((localPermutationMatrix₂ u (adjacentTransposition i))⁻¹ * k).val a b = k.val (Equiv.swap (idxIm hi2) (indexOfLt hi2) a) b :=
    s_inv_mul hi1 hi2 k
  obtain ⟨N, hN⟩ := exists_upperRep_coset_of_unit hi1 hi2 h hd _ hk2 (by rw [hk2a, Equiv.swap_apply_right]; exact hun2)
  have hme := mid_entry hi1 hi2 h hd N ((localPermutationMatrix₂ u (adjacentTransposition i))⁻¹ * k) (by rw [mul_assoc]; exact hN)
  rw [hk2a, Equiv.swap_apply_left] at hme
  have hsum := ResidueFieldSmallEntries.valued_sub_lt_one₂ hsm hme
  rw [sub_sub_cancel] at hsum
  have ht := valued_lt_one_of_sum_lt_one _ (indexOfLt hi2) hsum fun c hc => by
    by_cases c1 : c.val < i
    · rw [cutMatrix_eq_zero_of_not _ (fun e => by have := e.2; omega)]; simp
    · have c2 : i < c.val := by
        have : c.val ≠ i := fun e => hc (Fin.ext (by simp [indexOfLt, e]))
        omega
      refine ResidueFieldSmallEntries.valued_mul_lt_one_of_le_of_lt (int_cut (fun x => IwahoriModel.DegreeOnePlaceValuation.v_le_one_nat _) _ _) ?_
      rw [hk2a, Equiv.swap_apply_of_ne_of_ne (fun e => by rw [e] at c2; simp [idxIm] at c2; omega)
        (fun e => by rw [e] at c2; simp [indexOfLt] at c2)]
      exact hk'.2 _ _ (by simp [indexOfLt]; omega) fun e => by simp [indexOfLt] at e
  rw [hk2a, Equiv.swap_apply_right] at ht
  have ht2 : Valued.v (cutMatrix i (fun x => ((N x).val : DefiniteUnitaryGroup.Ew E u)) (idxIm hi2) (indexOfLt hi2)) < 1 := by
    rw [map_mul, hun2, mul_one] at ht; exact ht
  have hx := cutMatrix_apply_pair (fun x => ((N x).val : DefiniteUnitaryGroup.Ew E u)) (xMid hi1 hi2)
  simp only [xMid] at hx
  rw [hx] at ht2
  have h0 := ResidueFieldSmallEntries.nat_small hd (N (xMid hi1 hi2)).2 ht2
  refine ⟨⟨N, fun x hx => by rw [mid_eq hi1 hi2 x hx]; exact h0⟩, ?_⟩
  have e : (localPermutationMatrix₂ u (adjacentTransposition i) * upR u l hl i N * localPermutationMatrix₂ u (adjacentTransposition i))⁻¹ * (k * lam u l hl i) =
      (localPermutationMatrix₂ u (adjacentTransposition i))⁻¹ * ((upR u l hl i N)⁻¹ * ((localPermutationMatrix₂ u (adjacentTransposition i))⁻¹ * k * lam u l hl i)) := by group
  rw [e]
  exact mul_mem (inv_mem hs) hN

theorem upper_representatives_distinct (h : LevelDoubleCosetDecomposition) (hd : DegOne u l) (N N' : PairAcrossCut i → Fin l)
    (hP : (upR u l hl i N)⁻¹ * upR u l hl i N' ∈ ParahoricSubgroup u l hl (indicesExcept i)) : N = N' := by
  have e : (upR u l hl i N)⁻¹ * upR u l hl i N' =
      (upR u l hl i N)⁻¹ * upU i (fun x => ((N' x).val : DefiniteUnitaryGroup.Ew E u)) * lam u l hl i := by
    simp only [upR, mul_assoc]
  rw [e] at hP
  have hI := ((mem_maximalCompact_iff_integral _).1 ((mem_parahoric_indicesExcept_iff h hd _).1 hP).1).1
  have key : (1 - cutMatrix i (fun x => ((N x).val : DefiniteUnitaryGroup.Ew E u))) * (upU i (fun x => ((N' x).val : DefiniteUnitaryGroup.Ew E u))).val =
      1 + cutMatrix i (fun x => ((N' x).val : DefiniteUnitaryGroup.Ew E u)) - cutMatrix i (fun x => ((N x).val : DefiniteUnitaryGroup.Ew E u)) := by
    show _ * (1 + _) = _
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, cutMatrix_mul_cutMatrix]; abel
  funext x
  have hx := hI x.1.1 x.1.2
  have x2 := x.2
  rw [upperRep_inv_mul_mul_lambda_apply, key, if_pos x2.1, if_neg (by omega : ¬ x.1.2.val < i), mul_one, Matrix.sub_apply, Matrix.add_apply,
    Matrix.one_apply_ne (Fin.ne_of_val_ne (by omega)), zero_add, cutMatrix_apply_pair, cutMatrix_apply_pair] at hx
  exact Fin.ext (ResidueFieldSmallEntries.nat_eq hd (N' x).2 (N x).2 ((ResidueFieldSmallEntries.inv_int_iff hd _).1 hx)).symm

theorem distAB (h : LevelDoubleCosetDecomposition) (hd : DegOne u l) (N : PairAcrossCut i → Fin l) (N' : PairAcrossCut i → Fin l) (hN' : NoMid N')
    (hP : (upR u l hl i N)⁻¹ * (localPermutationMatrix₂ u (adjacentTransposition i) * upR u l hl i N' * localPermutationMatrix₂ u (adjacentTransposition i)) ∈ ParahoricSubgroup u l hl (indicesExcept i)) :
    False := by
  have hs := s_P h hd (hl := hl) hi1 hi2
  have e : (upR u l hl i N)⁻¹ * (localPermutationMatrix₂ u (adjacentTransposition i) * upU i (fun x => ((N' x).val : DefiniteUnitaryGroup.Ew E u))) * lam u l hl i =
      (upR u l hl i N)⁻¹ * (localPermutationMatrix₂ u (adjacentTransposition i) * upR u l hl i N' * localPermutationMatrix₂ u (adjacentTransposition i)) * (localPermutationMatrix₂ u (adjacentTransposition i))⁻¹ := by
    simp only [upR]; group
  have hme := mid_entry hi1 hi2 h hd N _ (by rw [e]; exact mul_mem hP (inv_mem hs))
  have hY : ∀ a b, (localPermutationMatrix₂ u (adjacentTransposition i) * upU i (fun x => ((N' x).val : DefiniteUnitaryGroup.Ew E u))).val a b =
      (1 : LocalFieldMatrix u) (Equiv.swap (idxIm hi2) (indexOfLt hi2) a) b +
        cutMatrix i (fun x => ((N' x).val : DefiniteUnitaryGroup.Ew E u)) (Equiv.swap (idxIm hi2) (indexOfLt hi2) a) b :=
    fun a b => by rw [s_mul hi1 hi2]; rfl
  have hz : ∑ c, cutMatrix i (fun x => ((N x).val : DefiniteUnitaryGroup.Ew E u)) (idxIm hi2) c *
      (localPermutationMatrix₂ u (adjacentTransposition i) * upU i (fun x => ((N' x).val : DefiniteUnitaryGroup.Ew E u))).val c (indexOfLt hi2) = 0 := by
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases c1 : c.val < i
    · rw [cutMatrix_eq_zero_of_not _ (fun e => by have := e.2; omega)]; simp
    · rw [hY]
      by_cases c2 : c = indexOfLt hi2
      · subst c2
        rw [Equiv.swap_apply_right, Matrix.one_apply_ne (Ne.symm (index_ne_pred_index hi1 hi2))]
        have hx := cutMatrix_apply_pair (fun x => ((N' x).val : DefiniteUnitaryGroup.Ew E u)) (xMid hi1 hi2)
        simp only [xMid] at hx
        rw [hx, hN' _ ⟨by simp [idxIm]; omega, rfl⟩]; simp
      · have c3 : c ≠ idxIm hi2 := fun e => c1 (by rw [e]; simp [idxIm]; omega)
        rw [Equiv.swap_apply_of_ne_of_ne c3 c2, Matrix.one_apply_ne c2,
          cutMatrix_eq_zero_of_not (fun x => ((N' x).val : DefiniteUnitaryGroup.Ew E u)) (fun e => by have := e.1; omega)]; simp
  rw [hz, hY, Equiv.swap_apply_left, Matrix.one_apply_eq,
    cutMatrix_eq_zero_of_not _ (fun e => by have := e.1; simp [indexOfLt] at this), add_zero, sub_zero] at hme
  simp at hme

open Classical in
theorem parahoric_doubleCoset_lambda_eq (h : LevelDoubleCosetDecomposition) (hd : DegOne u l) {A : Type} [AddCommGroup A] (f : LocalGL₃ u → A)
    (hf : IsRightInvariantUnder (ParahoricSubgroup u l hl (indicesExcept i)) f) (x : LocalGL₃ u) :
    doubleCosetOperator₄ (ParahoricSubgroup u l hl (indicesExcept i)) (ParahoricSubgroup u l hl (indicesExcept i)) (lam u l hl i) f x = stT u l hl (fun _ => 1) i f x := by
  have hs := s_P h hd (hl := hl) hi1 hi2
  have hU : ∀ N : PairAcrossCut i → Fin l, upU i (fun x => ((N x).val : DefiniteUnitaryGroup.Ew E u)) ∈ ParahoricSubgroup u l hl (indicesExcept i) :=
    fun N => iwahori_le_parahoric_indicesExcept h hd i (upperBlockUnipotent_mem_iwahori h hd fun _ => IwahoriModel.DegreeOnePlaceValuation.v_le_one_nat _)
  rw [doubleCoset_eq_sum_of_cover _ _ f hf (Sum.elim (upR u l hl i)
    (fun N : {N : PairAcrossCut i → Fin l // NoMid N} => localPermutationMatrix₂ u (adjacentTransposition i) * upR u l hl i N.1 * localPermutationMatrix₂ u (adjacentTransposition i))) ?_ ?_ ?_ x]
  · rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, stT, stU, stS]
    congr 1
    · rw [Finset.filter_true_of_mem fun N _ y hy => absurd hy (lt_irrefl _)]
    · rw [Finset.sum_subtype (Finset.univ.filter fun N => IsUpperAdmissible ((fun _ => (1 : Fin 3)) ∘ adjacentTransposition i) N ∧ NoMid N)
        (p := fun N => NoMid N) (fun N => by simp [IsUpperAdmissible])]
  · rintro (N | N)
    · exact ⟨_, hU N, 1, one_mem _, by simp [upR]⟩
    · exact ⟨_, mul_mem hs (hU N.1), _, hs, by simp [upR, mul_assoc]⟩
  · rintro (N | N) (N' | N') hP <;> simp only [Sum.elim_inl, Sum.elim_inr] at hP
    · rw [upper_representatives_distinct hi1 hi2 h hd N N' hP]
    · exact (distAB hi1 hi2 h hd N N'.1 N'.2 hP).elim
    · exact (distAB hi1 hi2 h hd N' N.1 N.2 (by have := inv_mem hP; rwa [mul_inv_rev, inv_inv] at this)).elim
    · have : (upR u l hl i N.1)⁻¹ * upR u l hl i N'.1 ∈ ParahoricSubgroup u l hl (indicesExcept i) := by
        have e : (upR u l hl i N.1)⁻¹ * upR u l hl i N'.1 = localPermutationMatrix₂ u (adjacentTransposition i) * ((localPermutationMatrix₂ u (adjacentTransposition i) * upR u l hl i N.1 *
            localPermutationMatrix₂ u (adjacentTransposition i))⁻¹ * (localPermutationMatrix₂ u (adjacentTransposition i) * upR u l hl i N'.1 * localPermutationMatrix₂ u (adjacentTransposition i))) * (localPermutationMatrix₂ u (adjacentTransposition i))⁻¹ := by group
        rw [e]; exact mul_mem (mul_mem hs hP) (inv_mem hs)
      rw [Subtype.ext (upper_representatives_distinct hi1 hi2 h hd _ _ this)]
  · intro p hp
    by_cases hu : Valued.v (p.val (indexOfLt hi2) (indexOfLt hi2)) = 1
    · obtain ⟨N, hN⟩ := exists_upperRep_coset_of_unit hi1 hi2 h hd p hp hu; exact ⟨Sum.inl N, hN⟩
    · obtain ⟨N, hN⟩ := exists_swapped_upperRep_coset hi1 hi2 h hd p hp hu; exact ⟨Sum.inr N, hN⟩

end ParahoricDoubleCosetRepresentatives
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField
open scoped Matrix
noncomputable section
namespace UnitaryCusps
namespace ParahoricDoubleCosetRepresentatives
open IwahoriModel (Rank LocalGL₃ KLf DegOne)
open UnitaryVanishing
variable [Rank] {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E} {l : ℕ} {hl : l ≠ 0} {i : ℕ}

theorem lowerBlockUnipotent_conj_apply (M : PairAcrossCut i → DefiniteUnitaryGroup.Ew E u) (Y : LocalGL₃ u) (a b : Ixh) :
    ((lowerBlockUnipotent₂ i M * (lam u l hl i)⁻¹)⁻¹ * Y * (lam u l hl i)⁻¹).val a b = (if a.val < i then (l : DefiniteUnitaryGroup.Ew E u) else 1) *
      (((1 - cutMatrix i M)ᵀ * Y.val : LocalFieldMatrix u) a b) * (if b.val < i then (l : DefiniteUnitaryGroup.Ew E u)⁻¹ else 1) := by
  have : (lowerBlockUnipotent₂ i M * (lam u l hl i)⁻¹)⁻¹ * Y * (lam u l hl i)⁻¹ =
      lam u l hl i * ((lowerBlockUnipotent₂ i M)⁻¹ * Y) * (lam u l hl i)⁻¹ := by group
  rw [this, lambda_mul_mul_lambda_inv_apply, Units.val_mul]; rfl

theorem cutMatrix_add {j : ℕ} (M M' : PairAcrossCut j → DefiniteUnitaryGroup.Ew E u) : cutMatrix j M + cutMatrix j M' = cutMatrix j (M + M') := by
  ext a b; simp only [cutMatrix, Matrix.add_apply, Matrix.of_apply]; split_ifs <;> simp

theorem cutMatrix_neg {j : ℕ} (M : PairAcrossCut j → DefiniteUnitaryGroup.Ew E u) : -cutMatrix j M = cutMatrix j (-M) := by
  ext a b; simp only [cutMatrix, Matrix.neg_apply, Matrix.of_apply]; split_ifs <;> simp

variable (hi1 : 1 ≤ i) (hi2 : i < 2 * Rank.r)
include hi1 hi2

def xMid' : PairAcrossCut i := ⟨(idxIm hi2, indexOfLt hi2), by simp [idxIm, indexOfLt]; omega⟩

theorem mid_eq' (x : PairAcrossCut i) : Mid x ↔ x = xMid' hi1 hi2 := by
  obtain ⟨⟨a, b⟩, hab⟩ := x
  constructor
  · intro hx
    simp only [Mid] at hx
    apply Subtype.ext; simp only [xMid', idxIm, indexOfLt, Prod.mk.injEq]
    exact ⟨Fin.ext (by simp; omega), Fin.ext (by simp; omega)⟩
  · intro hx; rw [hx]; simp [Mid, xMid', idxIm, indexOfLt]; omega

theorem transvection_eq_transpose_one_add_cutM (c : DefiniteUnitaryGroup.Ew E u) : (subdiagonalTransvection hi1 hi2 c).val =
    (1 + cutMatrix i (fun x => if x = xMid' hi1 hi2 then c else 0))ᵀ := by
  refine Matrix.ext fun a b => ?_
  rw [transvection_val_apply, Matrix.transpose_add, Matrix.transpose_one, Matrix.add_apply, Matrix.transpose_apply]
  unfold cutMatrix
  simp only [Matrix.of_apply]
  by_cases e : indexOfLt hi2 = a ∧ idxIm hi2 = b
  · obtain ⟨rfl, rfl⟩ := e
    rw [if_pos ⟨rfl, rfl⟩, dif_pos (by simp [idxIm, indexOfLt]; omega), add_right_inj]
    exact (if_pos (Subtype.ext rfl)).symm
  · rw [if_neg e, add_right_inj]
    split_ifs with h1 h2
    · exact absurd (by have := congrArg (fun x : PairAcrossCut i => x.1) h2; simp [xMid'] at this; exact ⟨this.2.symm, this.1.symm⟩) e
    · rfl
    · rfl

theorem lo_prod (M M' C : PairAcrossCut i → DefiniteUnitaryGroup.Ew E u) :
    ((lowerBlockUnipotent₂ i M)⁻¹ * subdiagonalTransvection hi1 hi2 (C (xMid' hi1 hi2)) * lowerBlockUnipotent₂ i M').val =
      (1 + cutMatrix i (-M + (fun x => if x = xMid' hi1 hi2 then C (xMid' hi1 hi2) else 0) + M'))ᵀ := by
  rw [Units.val_mul, Units.val_mul, transvection_eq_transpose_one_add_cutM]
  show (1 - cutMatrix i M)ᵀ * _ * (1 + cutMatrix i M')ᵀ = _
  rw [← Matrix.transpose_mul, ← Matrix.transpose_mul]
  congr 1
  rw [← cutMatrix_add, ← cutMatrix_add, ← cutMatrix_neg]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.sub_mul, Matrix.mul_sub,
    cutMatrix_mul_cutMatrix, add_zero, sub_zero, zero_add]
  abel

theorem subdiagonalTransvection_inv (c : DefiniteUnitaryGroup.Ew E u) : (subdiagonalTransvection hi1 hi2 c)⁻¹ = subdiagonalTransvection hi1 hi2 (-c) := Units.ext rfl

open Classical in
theorem exists_lower_coset_of_unit (h : LevelDoubleCosetDecomposition) (hd : DegOne u l) (k : LocalGL₃ u) (hk : k ∈ ParahoricSubgroup u l hl (indicesExcept i))
    (hu : Valued.v (k.val (idxIm hi2) (idxIm hi2)) = 1) (n : Fin l)
    (hn : Valued.v (k.val (indexOfLt hi2) (idxIm hi2) * (k.val (idxIm hi2) (idxIm hi2))⁻¹ - (n.val : DefiniteUnitaryGroup.Ew E u)) < 1) :
    ∃ N' : PairAcrossCut i → Fin l, N' (xMid' hi1 hi2) = n ∧ (loT u l hl i N')⁻¹ * (k * (lam u l hl i)⁻¹) ∈ ParahoricSubgroup u l hl (indicesExcept i) := by
  have hk' := (mem_parahoric_indicesExcept_iff h hd _).1 hk
  have hKi := (mem_maximalCompact_iff_integral _).1 hk'.1
  have h0 : k.val (idxIm hi2) (idxIm hi2) ≠ 0 := fun e => by rw [e] at hu; simp at hu
  set c := k.val (indexOfLt hi2) (idxIm hi2) * (k.val (idxIm hi2) (idxIm hi2))⁻¹ with hcdef
  have hc : Valued.v c ≤ 1 := by
    rw [hcdef, map_mul, map_inv₀, hu, inv_one, mul_one]; exact hKi.1 _ _
  have hT := transvection_mem_parahoric hi1 hi2 h hd (hl := hl) (c := -c) (by rwa [Valuation.map_neg])
  have hk2 : subdiagonalTransvection hi1 hi2 (-c) * k ∈ ParahoricSubgroup u l hl sAll := by
    rw [memIw h hd]
    refine ⟨((mem_parahoric_indicesExcept_iff h hd _).1 (mul_mem hT hk)).1, fun a b hab => ?_⟩
    rw [transvection_mul_val_apply]
    by_cases ha : a = indexOfLt hi2
    · subst ha
      rw [if_pos rfl]
      by_cases hb : b = idxIm hi2
      · subst hb; rw [hcdef]; field_simp; simp
      · have hb' : b.val + 1 < i := by
          have : b.val ≠ i - 1 := fun e => hb (Fin.ext (by simp [idxIm, e]))
          simp [indexOfLt] at hab; omega
        refine ResidueFieldSmallEntries.valued_add_lt_one₃ (hk'.2 _ _ hab fun e => by omega) (ResidueFieldSmallEntries.valued_mul_lt_one_of_le_of_lt (by rwa [Valuation.map_neg]) ?_)
        exact hk'.2 _ _ (by simp [idxIm]; omega) fun e => by simp [idxIm] at e; omega
    · rw [if_neg ha, add_zero]
      exact hk'.2 _ _ hab fun e => ha (Fin.ext (by simp [indexOfLt]; omega))
  have hfin := (h E u l hl hd sAll).2.1 sAll (lam u l hl i)⁻¹
  obtain ⟨N, hN⟩ := cover_of (ParahoricSubgroup u l hl sAll) (lam u l hl i)⁻¹ (loR u l hl i) hfin
    (fun f hf => ((h E u l hl hd sAll).2.2 _ f i (vertex_fullLevel hi1 hi2) hf 1).2) _ hk2
  refine ⟨fun x => if x = xMid' hi1 hi2 then n else N x, if_pos rfl, ?_⟩
  set d := c - (n.val : DefiniteUnitaryGroup.Ew E u) + (l : DefiniteUnitaryGroup.Ew E u) * ((N (xMid' hi1 hi2)).val : DefiniteUnitaryGroup.Ew E u) with hddef
  have hid : (lowerBlockUnipotent₂ i (fun x => (if Mid x then 1 else (l : DefiniteUnitaryGroup.Ew E u)) *
      (((fun x => if x = xMid' hi1 hi2 then n else N x) x).val : DefiniteUnitaryGroup.Ew E u)))⁻¹ * subdiagonalTransvection hi1 hi2 c *
      lowerBlockUnipotent₂ i (fun x => (l : DefiniteUnitaryGroup.Ew E u) * ((N x).val : DefiniteUnitaryGroup.Ew E u)) = subdiagonalTransvection hi1 hi2 d := by
    have e := lo_prod hi1 hi2 (fun x => (if Mid x then 1 else (l : DefiniteUnitaryGroup.Ew E u)) *
      (((fun x => if x = xMid' hi1 hi2 then n else N x) x).val : DefiniteUnitaryGroup.Ew E u))
      (fun x => (l : DefiniteUnitaryGroup.Ew E u) * ((N x).val : DefiniteUnitaryGroup.Ew E u)) (fun _ => c)
    refine Units.ext ?_
    rw [e, transvection_eq_transpose_one_add_cutM]
    congr 3
    funext x
    by_cases hx : x = xMid' hi1 hi2
    · subst hx
      simp only [Pi.add_apply, Pi.neg_apply, if_pos rfl, (mid_eq' hi1 hi2 _).2 rfl, hddef, if_true]; ring
    · have hm : ¬ Mid x := fun m => hx ((mid_eq' hi1 hi2 x).1 m)
      simp only [Pi.add_apply, Pi.neg_apply, if_neg hx, if_neg hm]; ring
  have E' : (loT u l hl i (fun x => if x = xMid' hi1 hi2 then n else N x))⁻¹ * (k * (lam u l hl i)⁻¹) =
      (lam u l hl i * ((lowerBlockUnipotent₂ i (fun x => (if Mid x then 1 else (l : DefiniteUnitaryGroup.Ew E u)) *
      (((fun x => if x = xMid' hi1 hi2 then n else N x) x).val : DefiniteUnitaryGroup.Ew E u)))⁻¹ * subdiagonalTransvection hi1 hi2 c *
      lowerBlockUnipotent₂ i (fun x => (l : DefiniteUnitaryGroup.Ew E u) * ((N x).val : DefiniteUnitaryGroup.Ew E u))) * (lam u l hl i)⁻¹) *
      ((loR u l hl i N)⁻¹ * (subdiagonalTransvection hi1 hi2 (-c) * k * (lam u l hl i)⁻¹)) := by
    rw [← subdiagonalTransvection_inv]; simp only [loT, loR]; group
  rw [E', hid]
  refine mul_mem (lam_transvection_lam_inv_mem_parahoric h hd hi1 hi2 ?_) (iwahori_le_parahoric_indicesExcept h hd i (by simpa [mul_assoc] using hN))
  have hl0 := IwahoriModel.DegreeOnePlaceValuation.l_ne hd
  have e2 : d * (l : DefiniteUnitaryGroup.Ew E u)⁻¹ = (c - (n.val : DefiniteUnitaryGroup.Ew E u)) * (l : DefiniteUnitaryGroup.Ew E u)⁻¹ +
      ((N (xMid' hi1 hi2)).val : DefiniteUnitaryGroup.Ew E u) := by rw [hddef]; field_simp
  rw [e2]
  refine int_add ?_ (IwahoriModel.DegreeOnePlaceValuation.v_le_one_nat _)
  rw [mul_comm]; exact (ResidueFieldSmallEntries.inv_int_iff hd _).2 hn

open Classical in
theorem parahoricLowerRep_eq_lowerRep (N : PairAcrossCut i → Fin l) (hN : NoMid N) : loT u l hl i N = loR u l hl i N := by
  unfold loT loR
  congr 2
  funext x
  by_cases hx : Mid x
  · rw [hN x hx]; simp
  · rw [if_neg hx]

theorem exists_swapped_lowerRep_coset (h : LevelDoubleCosetDecomposition) (hd : DegOne u l) (k : LocalGL₃ u) (hk : k ∈ ParahoricSubgroup u l hl (indicesExcept i))
    (hu : Valued.v (k.val (idxIm hi2) (idxIm hi2)) ≠ 1) :
    ∃ N : {N : PairAcrossCut i → Fin l // NoMid N},
      (localPermutationMatrix₂ u (adjacentTransposition i) * loR u l hl i N.1 * localPermutationMatrix₂ u (adjacentTransposition i))⁻¹ * (k * (lam u l hl i)⁻¹) ∈ ParahoricSubgroup u l hl (indicesExcept i) := by
  have hk' := (mem_parahoric_indicesExcept_iff h hd _).1 hk
  have hKi := (mem_maximalCompact_iff_integral _).1 hk'.1
  have hki := (mem_parahoric_indicesExcept_iff h hd _).1 (inv_mem hk)
  have hKi' := (mem_maximalCompact_iff_integral _).1 hki.1
  have hsm : Valued.v (k.val (idxIm hi2) (idxIm hi2)) < 1 := lt_of_le_of_ne (hKi.1 _ _) hu
  have e1 : ((k⁻¹).val * k.val) (idxIm hi2) (idxIm hi2) = 1 := by rw [← Units.val_mul, inv_mul_cancel]; simp
  rw [Matrix.mul_apply] at e1
  have hun := unit_of_sum _ (indexOfLt hi2) e1 fun c hc => by
    by_cases c1 : c = idxIm hi2
    · subst c1; exact ResidueFieldSmallEntries.valued_mul_lt_one_of_le_of_lt (hKi'.1 _ _) hsm
    · have c2 : c.val ≠ i := fun e => hc (Fin.ext (by simp [indexOfLt, e]))
      have c3 : c.val ≠ i - 1 := fun e => c1 (Fin.ext (by simp [idxIm, e]))
      rcases lt_or_gt_of_ne c2 with c4 | c4
      · exact ResidueFieldSmallEntries.valued_mul_lt_one_of_lt_of_le (hki.2 _ _ (by simp [idxIm]; omega) fun e => by simp [idxIm] at e; omega) (hKi.1 _ _)
      · exact ResidueFieldSmallEntries.valued_mul_lt_one_of_le_of_lt (hKi'.1 _ _) (hk'.2 _ _ (by simp [idxIm]; omega) fun e => by simp [idxIm] at e; omega)
  have hun2 := unit_of_mul (hKi'.1 _ _) (hKi.1 _ _) hun
  have hs := s_P h hd (hl := hl) hi1 hi2
  have hk2 : (localPermutationMatrix₂ u (adjacentTransposition i))⁻¹ * k ∈ ParahoricSubgroup u l hl (indicesExcept i) := mul_mem (inv_mem hs) hk
  have hk2a : ∀ a b, ((localPermutationMatrix₂ u (adjacentTransposition i))⁻¹ * k).val a b = k.val (Equiv.swap (idxIm hi2) (indexOfLt hi2) a) b :=
    s_inv_mul hi1 hi2 k
  obtain ⟨N, hN0, hN⟩ := exists_lower_coset_of_unit hi1 hi2 h hd _ hk2 (by rw [hk2a, Equiv.swap_apply_left]; exact hun2) ⟨0, by
      have := ResidueFieldSmallEntries.l_prime hd; exact this.pos⟩ (by
    rw [hk2a, hk2a, Equiv.swap_apply_left, Equiv.swap_apply_right]
    simp only [Nat.cast_zero, sub_zero, map_mul, map_inv₀, hun2, inv_one, mul_one]; exact hsm)
  have hnm : NoMid N := fun x hx => by rw [(mid_eq' hi1 hi2 x).1 hx, hN0]
  refine ⟨⟨N, hnm⟩, ?_⟩
  have e : (localPermutationMatrix₂ u (adjacentTransposition i) * loR u l hl i N * localPermutationMatrix₂ u (adjacentTransposition i))⁻¹ * (k * (lam u l hl i)⁻¹) =
      (localPermutationMatrix₂ u (adjacentTransposition i))⁻¹ * ((loR u l hl i N)⁻¹ * ((localPermutationMatrix₂ u (adjacentTransposition i))⁻¹ * k * (lam u l hl i)⁻¹)) := by group
  rw [e]
  rw [parahoricLowerRep_eq_lowerRep hi1 hi2 N hnm] at hN
  exact mul_mem (inv_mem hs) (by simpa [mul_assoc] using hN)

end ParahoricDoubleCosetRepresentatives
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField
open scoped Matrix
noncomputable section
namespace UnitaryCusps
namespace ParahoricDoubleCosetRepresentatives
open IwahoriModel (Rank LocalGL₃ KLf DegOne)
open UnitaryVanishing
variable [Rank] {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E} {l : ℕ} {hl : l ≠ 0} {i : ℕ}

theorem valued_sub_mul_inv_of_same_coset (h : LevelDoubleCosetDecomposition) (hd : DegOne u l) (M1 M2 : PairAcrossCut i → DefiniteUnitaryGroup.Ew E u)
    (hP : (lowerBlockUnipotent₂ i M1 * (lam u l hl i)⁻¹)⁻¹ * (lowerBlockUnipotent₂ i M2 * (lam u l hl i)⁻¹) ∈ ParahoricSubgroup u l hl (indicesExcept i)) (x : PairAcrossCut i) :
    Valued.v ((M2 x - M1 x) * (l : DefiniteUnitaryGroup.Ew E u)⁻¹) ≤ 1 ∧ (¬ Mid x → Valued.v ((M2 x - M1 x) * (l : DefiniteUnitaryGroup.Ew E u)⁻¹) < 1) := by
  have hP' := (mem_parahoric_indicesExcept_iff h hd _).1 hP
  have e : (lowerBlockUnipotent₂ i M1 * (lam u l hl i)⁻¹)⁻¹ * (lowerBlockUnipotent₂ i M2 * (lam u l hl i)⁻¹) =
      (lowerBlockUnipotent₂ i M1 * (lam u l hl i)⁻¹)⁻¹ * lowerBlockUnipotent₂ i M2 * (lam u l hl i)⁻¹ := by group
  have key2 : (1 - cutMatrix i M1)ᵀ * (1 + cutMatrix i M2)ᵀ = (1 + cutMatrix i M2 - cutMatrix i M1)ᵀ := by
    rw [← Matrix.transpose_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.add_mul, Matrix.one_mul, cutMatrix_mul_cutMatrix, add_zero]
  have x2 := x.2
  have hv : ((lowerBlockUnipotent₂ i M1 * (lam u l hl i)⁻¹)⁻¹ * (lowerBlockUnipotent₂ i M2 * (lam u l hl i)⁻¹)).val x.1.2 x.1.1 =
      (M2 x - M1 x) * (l : DefiniteUnitaryGroup.Ew E u)⁻¹ := by
    rw [e, lowerBlockUnipotent_conj_apply]
    show (if x.1.2.val < i then (l : DefiniteUnitaryGroup.Ew E u) else 1) * (((1 - cutMatrix i M1)ᵀ * (1 + cutMatrix i M2)ᵀ : LocalFieldMatrix u) x.1.2 x.1.1) *
      (if x.1.1.val < i then (l : DefiniteUnitaryGroup.Ew E u)⁻¹ else 1) = _
    rw [key2, Matrix.transpose_apply, if_neg (by omega), if_pos x2.1, one_mul, Matrix.sub_apply, Matrix.add_apply,
      Matrix.one_apply_ne (Fin.ne_of_val_ne (by omega)), zero_add, cutMatrix_apply_pair, cutMatrix_apply_pair]
  constructor
  · rw [← hv]; exact ((mem_maximalCompact_iff_integral _).1 hP'.1).1 _ _
  · intro hm; rw [← hv]; exact hP'.2 _ _ (by omega) hm

theorem l_cancel (hd : DegOne u l) (a b : DefiniteUnitaryGroup.Ew E u) :
    ((l : DefiniteUnitaryGroup.Ew E u) * a - (l : DefiniteUnitaryGroup.Ew E u) * b) * (l : DefiniteUnitaryGroup.Ew E u)⁻¹ = a - b := by
  have := IwahoriModel.DegreeOnePlaceValuation.l_ne hd; field_simp

theorem fin_eq (hd : DegOne u l) (a b : Fin l) (h : Valued.v ((a.val : DefiniteUnitaryGroup.Ew E u) - (b.val : DefiniteUnitaryGroup.Ew E u)) < 1) : a = b :=
  Fin.ext (ResidueFieldSmallEntries.nat_eq hd a.2 b.2 h)

open Classical in
theorem lower_unipotent_representatives_distinct (h : LevelDoubleCosetDecomposition) (hd : DegOne u l) (N N' : PairAcrossCut i → Fin l)
    (hP : (loT u l hl i N)⁻¹ * loT u l hl i N' ∈ ParahoricSubgroup u l hl (indicesExcept i)) : N = N' := by
  funext x
  have hx := valued_sub_mul_inv_of_same_coset h hd _ _ hP x
  by_cases hm : Mid x
  · have h1 := hx.1
    simp only [if_pos hm, one_mul] at h1
    rw [mul_comm] at h1
    exact (fin_eq hd _ _ ((ResidueFieldSmallEntries.inv_int_iff hd _).1 h1)).symm
  · have h1 := hx.2 hm
    simp only [if_neg hm, l_cancel hd] at h1
    exact (fin_eq hd _ _ h1).symm

theorem lower_representatives_distinct_of_noMid (h : LevelDoubleCosetDecomposition) (hd : DegOne u l) (N N' : PairAcrossCut i → Fin l) (hN : NoMid N) (hN' : NoMid N')
    (hP : (loR u l hl i N)⁻¹ * loR u l hl i N' ∈ ParahoricSubgroup u l hl (indicesExcept i)) : N = N' := by
  funext x
  by_cases hm : Mid x
  · exact Fin.ext (by rw [hN x hm, hN' x hm])
  · have h1 := (valued_sub_mul_inv_of_same_coset h hd _ _ hP x).2 hm
    simp only [l_cancel hd] at h1
    exact (fin_eq hd _ _ h1).symm

variable (hi1 : 1 ≤ i) (hi2 : i < 2 * Rank.r)
include hi1 hi2

open Classical in
theorem distAB' (h : LevelDoubleCosetDecomposition) (hd : DegOne u l) (N : PairAcrossCut i → Fin l) (N' : PairAcrossCut i → Fin l) (hN' : NoMid N')
    (hP : (loT u l hl i N)⁻¹ * (localPermutationMatrix₂ u (adjacentTransposition i) * loR u l hl i N' * localPermutationMatrix₂ u (adjacentTransposition i)) ∈ ParahoricSubgroup u l hl (indicesExcept i)) :
    False := by
  have hs := s_P h hd (hl := hl) hi1 hi2
  set M1 := fun x => (if Mid x then 1 else (l : DefiniteUnitaryGroup.Ew E u)) * ((N x).val : DefiniteUnitaryGroup.Ew E u) with hM1
  set M2 := fun x : PairAcrossCut i => (l : DefiniteUnitaryGroup.Ew E u) * ((N' x).val : DefiniteUnitaryGroup.Ew E u) with hM2
  have e : (lowerBlockUnipotent₂ i M1 * (lam u l hl i)⁻¹)⁻¹ * (localPermutationMatrix₂ u (adjacentTransposition i) * lowerBlockUnipotent₂ i M2) * (lam u l hl i)⁻¹ =
      (loT u l hl i N)⁻¹ * (localPermutationMatrix₂ u (adjacentTransposition i) * loR u l hl i N' * localPermutationMatrix₂ u (adjacentTransposition i)) * (localPermutationMatrix₂ u (adjacentTransposition i))⁻¹ := by
    simp only [loT, loR, hM1, hM2]; group
  have hZ : (lowerBlockUnipotent₂ i M1 * (lam u l hl i)⁻¹)⁻¹ * (localPermutationMatrix₂ u (adjacentTransposition i) * lowerBlockUnipotent₂ i M2) * (lam u l hl i)⁻¹ ∈ ParahoricSubgroup u l hl (indicesExcept i) := by
    rw [e]; exact mul_mem hP (inv_mem hs)
  have hI := ((mem_maximalCompact_iff_integral _).1 ((mem_parahoric_indicesExcept_iff h hd _).1 hZ).1).1 (indexOfLt hi2) (idxIm hi2)
  have e1 : ¬ (indexOfLt hi2).val < i := by simp [indexOfLt]
  have e2 : (idxIm hi2).val < i := by simp [idxIm]; omega
  rw [lowerBlockUnipotent_conj_apply, if_neg e1, if_pos e2, one_mul, mul_comm] at hI
  have hs2 := (ResidueFieldSmallEntries.inv_int_iff hd _).1 hI
  have hY : ∀ a b, (localPermutationMatrix₂ u (adjacentTransposition i) * lowerBlockUnipotent₂ i M2).val a b =
      (1 : LocalFieldMatrix u) b (Equiv.swap (idxIm hi2) (indexOfLt hi2) a) + cutMatrix i M2 b (Equiv.swap (idxIm hi2) (indexOfLt hi2) a) :=
    fun a b => by rw [s_mul hi1 hi2]; rfl
  have hexp : ((1 - cutMatrix i M1)ᵀ * (localPermutationMatrix₂ u (adjacentTransposition i) * lowerBlockUnipotent₂ i M2).val : LocalFieldMatrix u) (indexOfLt hi2) (idxIm hi2) =
      (localPermutationMatrix₂ u (adjacentTransposition i) * lowerBlockUnipotent₂ i M2).val (indexOfLt hi2) (idxIm hi2) -
        ∑ c, cutMatrix i M1 c (indexOfLt hi2) * (localPermutationMatrix₂ u (adjacentTransposition i) * lowerBlockUnipotent₂ i M2).val c (idxIm hi2) := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, Matrix.mul_apply]
    rfl
  have hz : ∑ c, cutMatrix i M1 c (indexOfLt hi2) * (localPermutationMatrix₂ u (adjacentTransposition i) * lowerBlockUnipotent₂ i M2).val c (idxIm hi2) = 0 := by
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases c1 : c.val < i
    · rw [hY]
      by_cases c2 : c = idxIm hi2
      · subst c2
        have hx : cutMatrix i M2 (idxIm hi2) (indexOfLt hi2) = M2 (xMid' hi1 hi2) := cutMatrix_apply_pair M2 (xMid' hi1 hi2)
        have hm2 : cutMatrix i M2 (idxIm hi2) (indexOfLt hi2) = 0 := by
          rw [hx, hM2]
          show (l : DefiniteUnitaryGroup.Ew E u) * ((N' (xMid' hi1 hi2)).val : DefiniteUnitaryGroup.Ew E u) = 0
          rw [hN' _ ((mid_eq' hi1 hi2 _).2 rfl)]; simp
        rw [Equiv.swap_apply_left, Matrix.one_apply_ne (index_ne_pred_index hi1 hi2).symm, hm2]; simp
      · have c3 : c ≠ indexOfLt hi2 := fun e => by rw [e] at c1; simp [indexOfLt] at c1
        rw [Equiv.swap_apply_of_ne_of_ne c2 c3, Matrix.one_apply_ne (Ne.symm c2),
          cutMatrix_eq_zero_of_not M2 (fun e => by have := e.2; omega)]; simp
    · rw [cutMatrix_eq_zero_of_not M1 (fun e => c1 e.1)]; simp
  rw [hexp, hz, sub_zero, hY, Equiv.swap_apply_right, Matrix.one_apply_eq,
    cutMatrix_eq_zero_of_not M2 (fun e => by have := e.2; simp [idxIm] at this; omega), add_zero] at hs2
  simp at hs2

open Classical in
theorem parahoric_doubleCoset_lambda_inv_eq (h : LevelDoubleCosetDecomposition) (hd : DegOne u l) {A : Type} [AddCommGroup A] (f : LocalGL₃ u → A)
    (hf : IsRightInvariantUnder (ParahoricSubgroup u l hl (indicesExcept i)) f) (x : LocalGL₃ u) :
    doubleCosetOperator₄ (ParahoricSubgroup u l hl (indicesExcept i)) (ParahoricSubgroup u l hl (indicesExcept i)) (lam u l hl i)⁻¹ f x = stK u l hl (fun _ => 1) i f x := by
  have hs := s_P h hd (hl := hl) hi1 hi2
  have hU : ∀ M : PairAcrossCut i → DefiniteUnitaryGroup.Ew E u, (∀ x, Valued.v (M x) ≤ 1) → (∀ x, ¬ Mid x → Valued.v (M x) < 1) →
      lowerBlockUnipotent₂ i M ∈ ParahoricSubgroup u l hl (indicesExcept i) := fun M h1 h2 => lowerBlockUnipotent_mem_indicesExcept h hd h1 h2
  have hUT : ∀ N : PairAcrossCut i → Fin l, lowerBlockUnipotent₂ i (fun x => (if Mid x then 1 else (l : DefiniteUnitaryGroup.Ew E u)) * ((N x).val : DefiniteUnitaryGroup.Ew E u))
      ∈ ParahoricSubgroup u l hl (indicesExcept i) := fun N => hU _ (fun x => by
        split_ifs
        · rw [one_mul]; exact IwahoriModel.DegreeOnePlaceValuation.v_le_one_nat _
        · exact ResidueFieldSmallEntries.int_mul (IwahoriModel.DegreeOnePlaceValuation.v_le_one_nat _) (IwahoriModel.DegreeOnePlaceValuation.v_le_one_nat _))
      (fun x hx => by rw [if_neg hx]; exact ResidueFieldSmallEntries.valued_prime_mul_lt_one₂ hd (IwahoriModel.DegreeOnePlaceValuation.v_le_one_nat _))
  have hUR : ∀ N : PairAcrossCut i → Fin l, lowerBlockUnipotent₂ i (fun x => (l : DefiniteUnitaryGroup.Ew E u) * ((N x).val : DefiniteUnitaryGroup.Ew E u))
      ∈ ParahoricSubgroup u l hl (indicesExcept i) := fun N => hU _ (fun x => ResidueFieldSmallEntries.int_mul (IwahoriModel.DegreeOnePlaceValuation.v_le_one_nat _) (IwahoriModel.DegreeOnePlaceValuation.v_le_one_nat _))
      (fun x _ => ResidueFieldSmallEntries.valued_prime_mul_lt_one₂ hd (IwahoriModel.DegreeOnePlaceValuation.v_le_one_nat _))
  rw [doubleCoset_eq_sum_of_cover _ _ f hf (Sum.elim (loT u l hl i)
    (fun N : {N : PairAcrossCut i → Fin l // NoMid N} => localPermutationMatrix₂ u (adjacentTransposition i) * loR u l hl i N.1 * localPermutationMatrix₂ u (adjacentTransposition i))) ?_ ?_ ?_ x]
  · rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, stK]
    congr 1
    · rw [Finset.filter_true_of_mem fun N _ y hy => absurd hy (lt_irrefl _)]
    · rw [Finset.sum_subtype (Finset.univ.filter fun N => IsLowerAdmissible ((fun _ => (1 : Fin 3)) ∘ adjacentTransposition i) N ∧ NoMid N)
        (p := fun N => NoMid N) (fun N => by simp [IsLowerAdmissible])]
  · rintro (N | N)
    · exact ⟨_, hUT N, 1, one_mem _, by simp [loT]⟩
    · exact ⟨_, mul_mem hs (hUR N.1), _, hs, by simp [loR, mul_assoc]⟩
  · rintro (N | N) (N' | N') hP <;> simp only [Sum.elim_inl, Sum.elim_inr] at hP
    · rw [lower_unipotent_representatives_distinct h hd N N' hP]
    · exact (distAB' hi1 hi2 h hd N N'.1 N'.2 hP).elim
    · exact (distAB' hi1 hi2 h hd N' N.1 N.2 (by have := inv_mem hP; rwa [mul_inv_rev, inv_inv] at this)).elim
    · have : (loR u l hl i N.1)⁻¹ * loR u l hl i N'.1 ∈ ParahoricSubgroup u l hl (indicesExcept i) := by
        have e : (loR u l hl i N.1)⁻¹ * loR u l hl i N'.1 = localPermutationMatrix₂ u (adjacentTransposition i) * ((localPermutationMatrix₂ u (adjacentTransposition i) * loR u l hl i N.1 *
            localPermutationMatrix₂ u (adjacentTransposition i))⁻¹ * (localPermutationMatrix₂ u (adjacentTransposition i) * loR u l hl i N'.1 * localPermutationMatrix₂ u (adjacentTransposition i))) * (localPermutationMatrix₂ u (adjacentTransposition i))⁻¹ := by group
        rw [e]; exact mul_mem (mul_mem hs hP) (inv_mem hs)
      rw [Subtype.ext (lower_representatives_distinct_of_noMid h hd _ _ N.2 N'.2 this)]
  · intro p hp
    by_cases hu : Valued.v (p.val (idxIm hi2) (idxIm hi2)) = 1
    · have hc : Valued.v (p.val (indexOfLt hi2) (idxIm hi2) * (p.val (idxIm hi2) (idxIm hi2))⁻¹) ≤ 1 := by
        rw [map_mul, map_inv₀, hu, inv_one, mul_one]
        exact ((mem_maximalCompact_iff_integral _).1 ((mem_parahoric_indicesExcept_iff h hd _).1 hp).1).1 _ _
      obtain ⟨n, hn⟩ := ResidueFieldSmallEntries.rep hd _ hc
      obtain ⟨N, -, hN⟩ := exists_lower_coset_of_unit hi1 hi2 h hd p hp hu n hn
      exact ⟨Sum.inl N, hN⟩
    · obtain ⟨N, hN⟩ := exists_swapped_lowerRep_coset hi1 hi2 h hd p hp hu; exact ⟨Sum.inr N, hN⟩

end ParahoricDoubleCosetRepresentatives
end UnitaryCusps

namespace UnitaryVanishing
open IwahoriModel (Rank)

theorem cosT [Rank] (h : UnitaryVanishing.LevelDoubleCosetDecomposition) : UnitaryVanishing.ParahoricDoubleCosetDecomposition := fun _ _ _ _ _ _ hd _ _ f _ hi1 hi2 hf x =>
  ⟨UnitaryCusps.ParahoricDoubleCosetRepresentatives.parahoric_doubleCoset_lambda_eq hi1 hi2 h hd f hf x, UnitaryCusps.ParahoricDoubleCosetRepresentatives.parahoric_doubleCoset_lambda_inv_eq hi1 hi2 h hd f hf x⟩

end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false
open NumberField IsDedekindDomain IsLocalRing
open scoped Matrix
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank LocalGL₃ KLf VLf DegOne)
variable [Rank]
namespace JumpPatternCount
variable {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E} {l : ℕ}

theorem l_prime (hd : DegOne u l) : l.Prime := by
  haveI := DefiniteUnitaryGroup.res_fin u
  letI := Fintype.ofFinite (ResidueField (u.adicCompletionIntegers E))
  have hc : Nat.card (ResidueField (u.adicCompletionIntegers E)) = l := by
    rw [AutomorphyLiftingStatement.card_res u, ← hd.1, UnitarySimilitudeShimura.qw, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  obtain ⟨n, hp, hn⟩ := FiniteField.card (ResidueField (u.adicCompletionIntegers E))
    (ringChar (ResidueField (u.adicCompletionIntegers E)))
  set p := ringChar (ResidueField (u.adicCompletionIntegers E))
  have hlp : l = p ^ (n : ℕ) := by rw [← hc, Nat.card_eq_fintype_card, hn]
  have hres : residue (u.adicCompletionIntegers E) (p : u.adicCompletionIntegers E) = 0 := by
    rw [map_natCast]; exact ringChar.Nat.cast_ringChar
  have hnu : ¬ IsUnit (p : u.adicCompletionIntegers E) := by
    rw [← mem_nonunits_iff, ← mem_maximalIdeal, ← residue_eq_zero_iff]; exact hres
  have hv1 : Valued.v ((p : u.adicCompletionIntegers E) : DefiniteUnitaryGroup.Ew E u) ≠ 1 := fun h =>
    hnu ((HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one).2 h)
  have hvp : Valued.v (p : DefiniteUnitaryGroup.Ew E u) < 1 := by
    have h1 := IwahoriModel.DegreeOnePlaceValuation.v_le_one_nat (u := u) p
    refine lt_of_le_of_ne h1 ?_
    simpa using hv1
  have hl2 := hd.2
  rw [hlp, Nat.cast_pow, map_pow] at hl2
  have h0 : Valued.v (p : DefiniteUnitaryGroup.Ew E u) ≠ 0 := fun h => by
    rw [h, zero_pow n.ne_zero] at hl2; exact WithZero.exp_ne_zero hl2.symm
  rw [← WithZero.exp_log h0, ← WithZero.exp_nsmul, WithZero.exp_inj] at hl2
  rw [← WithZero.exp_log h0, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hvp
  have hn1 : (n : ℕ) = 1 := by
    have := n.2
    simp only [nsmul_eq_mul] at hl2
    nlinarith
  rw [hlp, hn1, pow_one]; exact hp

theorem v_le (n : ℕ) : Valued.v (n : DefiniteUnitaryGroup.Ew E u) ≤ 1 := IwahoriModel.DegreeOnePlaceValuation.v_le_one_nat n

theorem v_l (hd : DegOne u l) : Valued.v (l : DefiniteUnitaryGroup.Ew E u) < 1 := by
  rw [hd.2, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega

theorem l_ne (hd : DegOne u l) : (l : DefiniteUnitaryGroup.Ew E u) ≠ 0 := IwahoriModel.DegreeOnePlaceValuation.l_ne hd

theorem v_unit (hd : DegOne u l) {n : ℕ} (h0 : n ≠ 0) (hn : n < l) : Valued.v (n : DefiniteUnitaryGroup.Ew E u) = 1 := by
  have hp := l_prime hd
  have hco : Nat.Coprime n l := (Nat.coprime_comm).1 ((Nat.Prime.coprime_iff_not_dvd hp).2
    (fun hd' => by have := Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hd'; omega))
  obtain ⟨m, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime hco hp.one_lt
  have e : n * m = 1 + l * (n * m / l) := by rw [← hm.2, Nat.mod_add_div]
  refine le_antisymm (v_le n) (not_lt.1 fun hlt => ?_)
  have h1 : Valued.v ((n * m : ℕ) : DefiniteUnitaryGroup.Ew E u) < 1 := by
    rw [Nat.cast_mul, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' (v_le m)) hlt
  have h2 : Valued.v ((l * (n * m / l) : ℕ) : DefiniteUnitaryGroup.Ew E u) < 1 := by
    rw [Nat.cast_mul, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' (v_le _)) (v_l hd)
  rw [e, Nat.cast_add, Nat.cast_one] at h1
  have h3 : Valued.v ((1 : DefiniteUnitaryGroup.Ew E u) + ((l * (n * m / l) : ℕ) : DefiniteUnitaryGroup.Ew E u)) = 1 := by
    rw [Valuation.map_add_eq_of_lt_left _ (by rw [map_one]; exact h2), map_one]
  rw [h3] at h1; exact lt_irrefl _ h1

theorem v_fin (hd : DegOne u l) (N : Fin l) : Valued.v ((N.val : ℕ) : DefiniteUnitaryGroup.Ew E u) = 1 ∨ N.val = 0 := by
  by_cases h : N.val = 0
  · exact Or.inr h
  · exact Or.inl (v_unit hd h N.2)


section jumps
variable (W : Subs u)

theorem exists_jump_unit_coord_ge (y : VLf u) (hy : y ∈ W) (hi : ∀ c, Valued.v (y c) ≤ 1) (c0 : Ixh) (h0 : Valued.v (y c0) = 1) :
    ∃ b, Jmp W b ∧ Valued.v (y b) = 1 ∧ c0 ≤ b := by
  classical
  let S := Finset.univ.filter (fun c => Valued.v (y c) = 1)
  have hne : S.Nonempty := ⟨c0, by simp [S, h0]⟩
  have hm : Valued.v (y (S.max' hne)) = 1 := by
    have := S.max'_mem hne; simpa [S] using this
  refine ⟨S.max' hne, ⟨y, hy, hi, hm, ?_⟩, hm, S.le_max' c0 (by simp [S, h0])⟩
  intro c hc
  exact lt_of_le_of_ne (hi c) (fun h => not_le.2 hc (S.le_max' c (by simp [S, h])))

theorem jump_of_single_mem (b : Ixh) (h : (Pi.single b 1 : VLf u) ∈ W) : Jmp W b := by
  refine ⟨_, h, fun c => ?_, by simp, fun c hc => ?_⟩
  · by_cases e : c = b
    · subst e; simp
    · simp [e]
  · simp [ne_of_gt hc]

end jumps

def gEq (g : LocalGL₃ u) : VLf u ≃ₗ[DefiniteUnitaryGroup.Ew E u] VLf u :=
  LinearEquiv.ofLinear g.val.mulVecLin (g⁻¹).val.mulVecLin
    (LinearMap.ext fun y => by simp [Matrix.mulVec_mulVec])
    (LinearMap.ext fun y => by simp [Matrix.mulVec_mulVec])

theorem finrank_subspace_translate (g : LocalGL₃ u) (W : Subs u) : Module.finrank (DefiniteUnitaryGroup.Ew E u) (mvW g W) = Module.finrank (DefiniteUnitaryGroup.Ew E u) W := by
  have : mvW g W = W.comap ((gEq g : VLf u ≃ₗ[DefiniteUnitaryGroup.Ew E u] VLf u) : VLf u →ₗ[DefiniteUnitaryGroup.Ew E u] VLf u) := rfl
  rw [this, Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq]

theorem cnt_false (hJ : JumpNormalFormRotation) (hl : l ≠ 0) (hd : DegOne u l) (g : LocalGL₃ u) (τ : Ixh → Fin 3) (t : Fin 3) (p : Ixh)
    (hp : Jmp (mvW g (coordinateSubspace₃ u τ t)) p) (htp : t < τ p) (hall : ∀ q, τ q ≤ t → Jmp (mvW g (coordinateSubspace₃ u τ t)) q) : False := by
  classical
  obtain ⟨h1, -, -, h4, -⟩ := hJ E u l hl hd
  have e1 := h1 (mvW g (coordinateSubspace₃ u τ t))
  have e2 := h1 (coordinateSubspace₃ u τ t)
  rw [finrank_subspace_translate, ← e2] at e1
  have hs : Finset.univ.filter (fun q => τ q ≤ t) ⊂ Finset.univ.filter (Jmp (mvW g (coordinateSubspace₃ u τ t))) := by
    rw [Finset.ssubset_iff_of_subset (fun q hq => by simp at hq ⊢; exact hall q hq)]
    exact ⟨p, by simpa using hp, by simpa using htp⟩
  have hc := Finset.card_lt_card hs
  have e3 : Finset.univ.filter (Jmp (coordinateSubspace₃ u τ t)) = Finset.univ.filter (fun q => τ q ≤ t) := by
    ext q; simp [h4]
  rw [e1, e3] at hc
  exact lt_irrefl _ hc

theorem jump_iff_type_le_of_hasJumpPatternOn {K : Ixh → Prop} {τ : Ixh → Fin 3} {g : LocalGL₃ u}
    (h : HasJumpPatternOn K τ (mvW g (coordinateSubspace₃ u τ 0)) (mvW g (coordinateSubspace₃ u τ 1))) (t : Fin 3) (ht : t ≠ 2) (q : Ixh) (hq : K q) :
    Jmp (mvW g (coordinateSubspace₃ u τ t)) q ↔ τ q ≤ t := by
  have h3 := (τ q).2
  rcases t with ⟨t, ht3⟩
  have : t = 0 ∨ t = 1 := by
    rcases (show t < 3 from ht3) with _ | _ | _ <;> simp_all [Fin.ext_iff] <;> omega
  rcases this with rfl | rfl
  · refine (h q hq).1.trans ?_; simp only [Fin.ext_iff, Fin.le_def, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_mk]; omega
  · refine (h q hq).2.trans ?_; simp only [Fin.ext_iff, Fin.le_def, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_mk]; omega

end JumpPatternCount
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open NumberField
open scoped Matrix
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank LocalGL₃ KLf VLf DegOne)
variable [Rank]
namespace UpperLowerRepresentativeVectors
variable {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E} {l : ℕ} (hl : l ≠ 0)

theorem upperRep_val_eq_mul_diagonal (j : ℕ) (N : PairAcrossCut j → Fin l) : (upR u l hl j N).val =
    (1 + cutMatrix j (fun x => ((N x).val : DefiniteUnitaryGroup.Ew E u))) *
      Matrix.diagonal (fun i : Ixh => (l : DefiniteUnitaryGroup.Ew E u) ^ (if i.val < j then (1 : ℤ) else 0)) := rfl

theorem lowerBlockUnipotent_mul_lambda_inv_val (j : ℕ) (M : PairAcrossCut j → DefiniteUnitaryGroup.Ew E u) : ((lowerBlockUnipotent₂ j M * (lam u l hl j)⁻¹ : LocalGL₃ u)).val =
    (1 + cutMatrix j M)ᵀ * Matrix.diagonal (fun i : Ixh => (l : DefiniteUnitaryGroup.Ew E u) ^ (-(if i.val < j then (1 : ℤ) else 0))) := rfl

theorem cutMatrix_apply (j : ℕ) (M : PairAcrossCut j → DefiniteUnitaryGroup.Ew E u) (a b : Ixh) :
    cutMatrix j M a b = if h : a.val < j ∧ j ≤ b.val then M ⟨(a, b), h⟩ else 0 := rfl

theorem upperRep_in_parabolic (τ : Ixh → Fin 3) (j : ℕ) (N : PairAcrossCut j → Fin l) (h : IsUpperAdmissible τ N) : InPar τ (upR u l hl j N) := by
  intro a b hab
  have hne : a ≠ b := fun e => by subst e; exact lt_irrefl _ hab
  rw [upperRep_val_eq_mul_diagonal, Matrix.mul_diagonal, Matrix.add_apply, Matrix.one_apply_ne hne, cutMatrix_apply]
  by_cases hc : a.val < j ∧ j ≤ b.val
  · rw [dif_pos hc, h ⟨(a, b), hc⟩ hab]; simp
  · rw [dif_neg hc]; simp

theorem lowerBlockUnipotent_mul_in_parabolic (τ : Ixh → Fin 3) (j : ℕ) (M : PairAcrossCut j → DefiniteUnitaryGroup.Ew E u) (h : ∀ x, τ x.1.1 < τ x.1.2 → M x = 0) :
    InPar τ (lowerBlockUnipotent₂ j M * (lam u l hl j)⁻¹) := by
  intro a b hab
  have hne : b ≠ a := fun e => by subst e; exact lt_irrefl _ hab
  rw [lowerBlockUnipotent_mul_lambda_inv_val, Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.add_apply, Matrix.one_apply_ne hne, cutMatrix_apply]
  by_cases hc : b.val < j ∧ j ≤ a.val
  · rw [dif_pos hc, h ⟨(b, a), hc⟩ hab]; simp
  · rw [dif_neg hc]; simp


def upVec (j : ℕ) (N : PairAcrossCut j → Fin l) (τ : Ixh → Fin 3) (t : Fin 3) (b0 : Ixh) (hb0 : j ≤ b0.val) : VLf u :=
  fun c => if c = b0 then (l : DefiniteUnitaryGroup.Ew E u) else if h : c.val < j ∧ t < τ c then -((N ⟨(c, b0), h.1, hb0⟩).val : DefiniteUnitaryGroup.Ew E u) else 0

theorem diag_mulVec (d y : VLf u) : Matrix.diagonal d *ᵥ y = fun i => d i * y i := funext (Matrix.mulVec_diagonal _ _)

theorem up_vec (j : ℕ) (N : PairAcrossCut j → Fin l) (τ : Ixh → Fin 3) (t : Fin 3) (b0 : Ixh) (hb0 : j ≤ b0.val) (ht : τ b0 ≤ t) :
    upVec j N τ t b0 hb0 ∈ mvW (upR u l hl j N) (coordinateSubspace₃ u τ t) := by
  show ∀ c, t < τ c → ((upR u l hl j N).val *ᵥ upVec j N τ t b0 hb0) c = 0
  intro c hc
  have hcb : c ≠ b0 := fun e => by subst e; exact absurd (lt_of_lt_of_le hc ht) (lt_irrefl _)
  have hb0j : ¬ b0.val < j := by omega
  rw [upperRep_val_eq_mul_diagonal, ← Matrix.mulVec_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply, diag_mulVec]
  by_cases hcj : c.val < j
  · rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single b0]
    · rw [cutMatrix_apply, dif_pos ⟨hcj, hb0⟩]
      simp only [upVec, if_pos rfl, if_neg hcb, dif_pos (show c.val < j ∧ t < τ c from ⟨hcj, hc⟩), if_pos hcj, if_neg hb0j, ite_true, zpow_one, zpow_zero]
      ring
    · intro b _ hb
      rw [cutMatrix_apply]
      by_cases hbj : c.val < j ∧ j ≤ b.val
      · rw [dif_pos hbj]
        have : upVec (u := u) j N τ t b0 hb0 b = 0 := by
          simp only [upVec, if_neg hb, dif_neg (show ¬ (b.val < j ∧ t < τ b) by omega)]
        rw [this]; ring
      · rw [dif_neg hbj]; ring
    · intro h; exact absurd (Finset.mem_univ b0) h
  · have h0 : upVec (u := u) j N τ t b0 hb0 c = 0 := by
      simp only [upVec, if_neg hcb, dif_neg (show ¬ (c.val < j ∧ t < τ c) by tauto)]
    beta_reduce
    rw [h0, mul_zero, zero_add, Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [cutMatrix_apply, dif_neg (by tauto)]; ring

theorem up_single (j : ℕ) (N : PairAcrossCut j → Fin l) (τ : Ixh → Fin 3) (t : Fin 3) (a : Ixh) (ha : a.val < j) (ht : τ a ≤ t) :
    (Pi.single a 1 : VLf u) ∈ mvW (upR u l hl j N) (coordinateSubspace₃ u τ t) := by
  show ∀ c, t < τ c → ((upR u l hl j N).val *ᵥ Pi.single a 1) c = 0
  intro c hc
  have hca : c ≠ a := fun e => by subst e; exact absurd (lt_of_lt_of_le hc ht) (lt_irrefl _)
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single a (fun b _ hb => by simp [Pi.single_apply, hb]) (by simp), Pi.single_eq_same, mul_one,
    upperRep_val_eq_mul_diagonal, Matrix.mul_diagonal, Matrix.add_apply, Matrix.one_apply_ne hca, cutMatrix_apply,
    dif_neg (by omega)]
  ring


def loVec (j : ℕ) (N : PairAcrossCut j → Fin l) (τ : Ixh → Fin 3) (t : Fin 3) (a0 : Ixh) (ha0 : a0.val < j) : VLf u :=
  fun c => if c = a0 then 1 else if h : j ≤ c.val ∧ t < τ c then -((N ⟨(a0, c), ha0, h.1⟩).val : DefiniteUnitaryGroup.Ew E u) else 0

theorem lo_vec (hd : DegOne u l) (j : ℕ) (N : PairAcrossCut j → Fin l) (M : PairAcrossCut j → DefiniteUnitaryGroup.Ew E u) (τ : Ixh → Fin 3) (t : Fin 3)
    (a0 : Ixh) (ha0 : a0.val < j) (ht : τ a0 ≤ t)
    (hM : ∀ c (h : j ≤ c.val), t < τ c → M ⟨(a0, c), ha0, h⟩ = l * (N ⟨(a0, c), ha0, h⟩).val) :
    loVec j N τ t a0 ha0 ∈ mvW (lowerBlockUnipotent₂ j M * (lam u l hl j)⁻¹) (coordinateSubspace₃ u τ t) := by
  show ∀ c, t < τ c → ((lowerBlockUnipotent₂ j M * (lam u l hl j)⁻¹ : LocalGL₃ u).val *ᵥ loVec j N τ t a0 ha0) c = 0
  intro c hc
  have hca : c ≠ a0 := fun e => by subst e; exact absurd (lt_of_lt_of_le hc ht) (lt_irrefl _)
  have hl0 := JumpPatternCount.l_ne hd
  rw [lowerBlockUnipotent_mul_lambda_inv_val, ← Matrix.mulVec_mulVec, Matrix.transpose_add, Matrix.transpose_one, Matrix.add_mulVec,
    Matrix.one_mulVec, Pi.add_apply, diag_mulVec]
  beta_reduce
  by_cases hcj : j ≤ c.val
  · rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single a0]
    · rw [Matrix.transpose_apply, cutMatrix_apply, dif_pos ⟨ha0, hcj⟩, hM c hcj hc]
      simp only [loVec, if_pos rfl, if_neg hca, dif_pos (show j ≤ c.val ∧ t < τ c from ⟨hcj, hc⟩), if_pos ha0,
        if_neg (show ¬ c.val < j by omega), ite_true, zpow_neg, zpow_one, zpow_zero, inv_one]
      field_simp
      ring
    · intro b _ hb
      rw [Matrix.transpose_apply, cutMatrix_apply]
      by_cases hbj : b.val < j ∧ j ≤ c.val
      · rw [dif_pos hbj]
        have : loVec (u := u) j N τ t a0 ha0 b = 0 := by
          simp only [loVec, if_neg hb, dif_neg (show ¬ (j ≤ b.val ∧ t < τ b) by omega)]
        rw [this]; ring
      · rw [dif_neg hbj]; ring
    · intro h; exact absurd (Finset.mem_univ a0) h
  · have h0 : loVec (u := u) j N τ t a0 ha0 c = 0 := by
      simp only [loVec, if_neg hca, dif_neg (show ¬ (j ≤ c.val ∧ t < τ c) by tauto)]
    rw [h0, mul_zero, zero_add, Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [Matrix.transpose_apply, cutMatrix_apply, dif_neg (by tauto)]; ring

end UpperLowerRepresentativeVectors
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open NumberField
open scoped Matrix
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank LocalGL₃ KLf VLf DegOne)
variable [Rank]
namespace UpperLowerJumps
open JumpPatternCount UpperLowerRepresentativeVectors
variable {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E} {l : ℕ} (hl : l ≠ 0)

theorem exists_jump_mvW_upR (hd : DegOne u l) (j : ℕ) (N : PairAcrossCut j → Fin l) (τ : Ixh → Fin 3) (t : Fin 3) (b0 : Ixh)
    (hb0 : j ≤ b0.val) (ht : τ b0 ≤ t) (a : Ixh) (ha : a.val < j) (hta : t < τ a)
    (hN : (N ⟨(a, b0), ha, hb0⟩).val ≠ 0) :
    ∃ p, Jmp (mvW (upR u l hl j N) (coordinateSubspace₃ u τ t)) p ∧ ∃ hp : p.val < j, t < τ p ∧ (N ⟨(p, b0), hp, hb0⟩).val ≠ 0 := by
  have hv : ∀ c, Valued.v (upVec (u := u) j N τ t b0 hb0 c) ≤ 1 := by
    intro c; simp only [upVec]; split_ifs
    · exact (v_l hd).le
    · rw [Valuation.map_neg]; exact v_le _
    · simp
  have hab : a ≠ b0 := fun e => by subst e; omega
  have hya : Valued.v (upVec (u := u) j N τ t b0 hb0 a) = 1 := by
    simp only [upVec, if_neg hab, dif_pos (show a.val < j ∧ t < τ a from ⟨ha, hta⟩), Valuation.map_neg]
    exact v_unit hd hN (N _).2
  obtain ⟨p, hJ, hp1, -⟩ := exists_jump_unit_coord_ge _ _ (up_vec hl j N τ t b0 hb0 ht) hv a hya
  refine ⟨p, hJ, ?_⟩
  simp only [upVec] at hp1
  split_ifs at hp1 with h1 h2
  · exact absurd hp1 (ne_of_lt (v_l hd))
  · refine ⟨h2.1, h2.2, fun h0 => ?_⟩
    simp [h0] at hp1
  · simp at hp1

theorem exists_jump_mvW_lowerUnipotent (hd : DegOne u l) (j : ℕ) (N : PairAcrossCut j → Fin l) (M : PairAcrossCut j → DefiniteUnitaryGroup.Ew E u) (τ : Ixh → Fin 3) (t : Fin 3)
    (a0 : Ixh) (ha0 : a0.val < j) (ht : τ a0 ≤ t)
    (hM : ∀ c (h : j ≤ c.val), t < τ c → M ⟨(a0, c), ha0, h⟩ = l * (N ⟨(a0, c), ha0, h⟩).val)
    (b : Ixh) (hb : j ≤ b.val) (htb : t < τ b) (hN : (N ⟨(a0, b), ha0, hb⟩).val ≠ 0) :
    ∃ p, Jmp (mvW (lowerBlockUnipotent₂ j M * (lam u l hl j)⁻¹) (coordinateSubspace₃ u τ t)) p ∧ j ≤ p.val ∧ t < τ p := by
  have hv : ∀ c, Valued.v (loVec (u := u) j N τ t a0 ha0 c) ≤ 1 := by
    intro c; simp only [loVec]; split_ifs
    · simp
    · rw [Valuation.map_neg]; exact v_le _
    · simp
  have hba : b ≠ a0 := fun e => by subst e; omega
  have hyb : Valued.v (loVec (u := u) j N τ t a0 ha0 b) = 1 := by
    simp only [loVec, if_neg hba, dif_pos (show j ≤ b.val ∧ t < τ b from ⟨hb, htb⟩), Valuation.map_neg]
    exact v_unit hd hN (N _).2
  obtain ⟨p, hJ, hp1, hbp⟩ := exists_jump_unit_coord_ge _ _ (lo_vec hl hd j N M τ t a0 ha0 ht hM) hv b hyb
  refine ⟨p, hJ, ?_⟩
  have hpa : p ≠ a0 := fun e => by subst e; rw [Fin.le_def] at hbp; omega
  simp only [loVec, if_neg hpa] at hp1
  split_ifs at hp1 with h2
  · exact h2
  · simp at hp1

include hl in
theorem not_jump_of_type_gt (hJ : JumpNormalFormRotation) (hd : DegOne u l) (g : LocalGL₃ u) (τ : Ixh → Fin 3) (K : Ixh → Prop)
    (hpat : HasJumpPatternOn K τ (mvW g (coordinateSubspace₃ u τ 0)) (mvW g (coordinateSubspace₃ u τ 1))) (t : Fin 3) (ht2 : t ≠ 2) (p : Ixh)
    (hp : Jmp (mvW g (coordinateSubspace₃ u τ t)) p) (htp : t < τ p)
    (hblk : ¬ K p → ∀ q, ¬ K q → τ q ≤ t → Jmp (mvW g (coordinateSubspace₃ u τ t)) q) : False := by
  by_cases hKp : K p
  · exact absurd htp (not_lt.2 ((jump_iff_type_le_of_hasJumpPatternOn hpat t ht2 p hKp).1 hp))
  · refine cnt_false hJ hl hd g τ t p hp htp fun q hq => ?_
    by_cases hKq : K q
    · exact (jump_iff_type_le_of_hasJumpPatternOn hpat t ht2 q hKq).2 hq
    · exact hblk hKp q hKq hq

end UpperLowerJumps
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open NumberField
open scoped Matrix
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank LocalGL₃ KLf VLf DegOne)
variable [Rank]
namespace RepresentativeBlockAnalysis
open JumpPatternCount UpperLowerRepresentativeVectors UpperLowerJumps
variable {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E} {l : ℕ} (hl : l ≠ 0)

theorem ne_two {s t : Fin 3} (h : s < t) : s ≠ 2 := by
  intro e; subst e; have := t.2; rw [Fin.lt_def] at h; simp at h; omega

theorem type_eq_one_of_not_isOffBlock {τ : Ixh → Fin 3} {i : ℕ} (h : AtB τ i 1 1) {p : Ixh} (hp : ¬ IsOffBlock i p) : τ p = 1 := by
  simp only [IsOffBlock, not_and_or, ne_eq, not_not] at hp
  rcases hp with hp | hp
  · exact (h p).1 hp
  · exact (h p).2 hp

theorem fin_three_not_lt_one_and_one_le {t : Fin 3} (h1 : t < 1) (h2 : 1 ≤ t) : False := absurd h1 (not_lt.2 h2)

theorem col_false (hJ : JumpNormalFormRotation) (hd : DegOne u l) (τ : Ixh → Fin 3) (j : ℕ) (N : PairAcrossCut j → Fin l) (K : Ixh → Prop)
    (hpat : HasJumpPatternOn K τ (mvW (upR u l hl j N) (coordinateSubspace₃ u τ 0)) (mvW (upR u l hl j N) (coordinateSubspace₃ u τ 1)))
    (t : Fin 3) (ht2 : t ≠ 2) (b0 : Ixh) (hb0 : j ≤ b0.val) (ht : τ b0 ≤ t) (a : Ixh) (ha : a.val < j)
    (hta : t < τ a) (hN : (N ⟨(a, b0), ha, hb0⟩).val ≠ 0)
    (hblk : ∀ p (hp : p.val < j), t < τ p → (N ⟨(p, b0), hp, hb0⟩).val ≠ 0 → ¬ K p →
      ∀ q, ¬ K q → τ q ≤ t → Jmp (mvW (upR u l hl j N) (coordinateSubspace₃ u τ t)) q) : False := by
  obtain ⟨p, hp, hpj, htp, hNp⟩ := exists_jump_mvW_upR hl hd j N τ t b0 hb0 ht a ha hta hN
  exact not_jump_of_type_gt hl hJ hd _ τ K hpat t ht2 p hp htp (hblk p hpj htp hNp)

theorem up_true (hJ : JumpNormalFormRotation) (hd : DegOne u l) (τ : Ixh → Fin 3) (j : ℕ) (N : PairAcrossCut j → Fin l)
    (hpat : HasJumpPatternOn (fun _ => True) τ (mvW (upR u l hl j N) (coordinateSubspace₃ u τ 0)) (mvW (upR u l hl j N) (coordinateSubspace₃ u τ 1))) :
    IsUpperAdmissible τ N := by
  intro x hx
  by_contra hN
  rcases x with ⟨⟨a, b⟩, ha, hb⟩
  exact col_false hl hJ hd τ j N _ hpat (τ b) (ne_two hx) b hb le_rfl a ha hx hN
    fun _ _ _ _ hKp => absurd trivial hKp

theorem up_main (hJ : JumpNormalFormRotation) (hd : DegOne u l) (τ : Ixh → Fin 3) (j : ℕ) (N : PairAcrossCut j → Fin l) (i : ℕ)
    (hi2 : i < 2 * Rank.r) (hc : j ≠ i ∨ AtB τ i 0 2 ∨ AtB τ i 1 1 ∨ (AtB τ i 2 0 ∧ NoMid N))
    (hpat : HasJumpPatternOn (IsOffBlock i) τ (mvW (upR u l hl j N) (coordinateSubspace₃ u τ 0)) (mvW (upR u l hl j N) (coordinateSubspace₃ u τ 1))) :
    IsUpperAdmissible τ N := by
  intro x hx
  by_contra hN
  rcases x with ⟨⟨a, b⟩, ha, hb⟩
  have ht2 := ne_two hx
  rcases eq_or_ne j i with rfl | hji
  · rcases hc with h | h | h | ⟨h, hnm⟩
    · exact absurd rfl h
    · refine col_false hl hJ hd τ j N _ hpat (τ b) ht2 b hb le_rfl a ha hx hN fun p hp htp _ hKp => ?_
      exfalso
      simp only [IsOffBlock, not_and_or, ne_eq, not_not] at hKp
      have h0 : τ p = 0 := (h p).1 (by omega)
      rw [h0] at htp; exact absurd htp (by simp)
    · refine col_false hl hJ hd τ j N _ hpat (τ b) ht2 b hb le_rfl a ha hx hN fun p hp htp _ hKp q hKq hqt => ?_
      rw [type_eq_one_of_not_isOffBlock h hKp] at htp; rw [type_eq_one_of_not_isOffBlock h hKq] at hqt
      exact (fin_three_not_lt_one_and_one_le htp hqt).elim
    · set bi : Ixh := ⟨j, hi2⟩ with hbi_def
      have hbi : j ≤ bi.val := le_rfl
      have hτi : τ bi = 0 := (h bi).2 rfl
      by_cases hcl : ∃ c, ∃ hc : c.val < j, 0 < τ c ∧ (N ⟨(c, bi), hc, hbi⟩).val ≠ 0
      · obtain ⟨c, hc, hτc, hNc⟩ := hcl
        refine col_false hl hJ hd τ j N _ hpat 0 (by decide) bi hbi (le_of_eq hτi) c hc hτc hNc
          fun p hp _ hNp hKp => ?_
        exfalso
        simp only [IsOffBlock, not_and_or, ne_eq, not_not] at hKp
        exact hNp (hnm ⟨(p, bi), hp, hbi⟩ ⟨by show p.val + 1 = j; omega, rfl⟩)
      · push Not at hcl
        have hy := up_vec (u := u) hl j N τ (τ b) bi hbi (by rw [hτi]; exact Fin.zero_le _)
        have e : upVec (u := u) j N τ (τ b) bi hbi = (l : DefiniteUnitaryGroup.Ew E u) • Pi.single bi 1 := by
          funext c
          simp only [upVec, Pi.smul_apply, smul_eq_mul]
          by_cases hcb : c = bi
          · subst hcb; simp
          · rw [if_neg hcb, Pi.single_eq_of_ne hcb, mul_zero]
            split_ifs with h'
            · rw [hcl c h'.1 (lt_of_le_of_lt (Fin.zero_le _) h'.2)]; simp
            · rfl
        rw [e] at hy
        have hs := (mvW (upR u l hl j N) (coordinateSubspace₃ u τ (τ b))).smul_mem ((l : DefiniteUnitaryGroup.Ew E u)⁻¹) hy
        rw [smul_smul, inv_mul_cancel₀ (l_ne hd), one_smul] at hs
        refine col_false hl hJ hd τ j N _ hpat (τ b) ht2 b hb le_rfl a ha hx hN fun p hp htp _ hKp q hKq hqt => ?_
        simp only [IsOffBlock, not_and_or, ne_eq, not_not] at hKq
        rcases hKq with hq | hq
        · have h2 : τ q = 2 := (h q).1 hq
          rw [h2] at hqt
          exact absurd (le_antisymm (Fin.le_last _) hqt) (Ne.symm ht2 ∘ Eq.symm)
        · have : q = bi := Fin.ext hq
          subst this
          exact jump_of_single_mem _ _ hs
  · refine col_false hl hJ hd τ j N _ hpat (τ b) ht2 b hb le_rfl a ha hx hN fun p hp htp _ hKp q hKq hqt => ?_
    refine jump_of_single_mem _ q (up_single hl j N τ (τ b) q ?_ hqt)
    simp only [IsOffBlock, not_and_or, ne_eq, not_not] at hKp hKq
    omega

theorem row_false (hJ : JumpNormalFormRotation) (hd : DegOne u l) (τ : Ixh → Fin 3) (j : ℕ) (N : PairAcrossCut j → Fin l) (M : PairAcrossCut j → DefiniteUnitaryGroup.Ew E u)
    (i : ℕ) (hAt : AtB τ i 1 1) (hM : ∀ x : PairAcrossCut j, τ x.1.1 < τ x.1.2 → M x = l * (N x).val)
    (hpat : HasJumpPatternOn (IsOffBlock i) τ (mvW (lowerBlockUnipotent₂ j M * (lam u l hl j)⁻¹) (coordinateSubspace₃ u τ 0)) (mvW (lowerBlockUnipotent₂ j M * (lam u l hl j)⁻¹) (coordinateSubspace₃ u τ 1))) :
    IsLowerAdmissible τ N := by
  intro x hx
  by_contra hN
  rcases x with ⟨⟨a, b⟩, ha, hb⟩
  obtain ⟨p, hp, -, htp⟩ := exists_jump_mvW_lowerUnipotent hl hd j N M τ (τ a) a ha le_rfl (fun c h htc => hM ⟨(a, c), ha, h⟩ htc) b hb hx hN
  refine not_jump_of_type_gt hl hJ hd _ τ (IsOffBlock i) hpat (τ a) (ne_two hx) p hp htp fun hKp q hKq hqt => ?_
  rw [type_eq_one_of_not_isOffBlock hAt hKp] at htp; rw [type_eq_one_of_not_isOffBlock hAt hKq] at hqt
  exact (fin_three_not_lt_one_and_one_le htp hqt).elim

end RepresentativeBlockAnalysis

open UpperLowerRepresentativeVectors RepresentativeBlockAnalysis in
theorem cellRepresentativeInParabolic_of (_h : LevelDoubleCosetDecomposition) (hJ : JumpNormalFormRotation) : CellRepresentativeInParabolic := by
  intro E _ _ u l hl hd τ j N
  refine ⟨upperRep_in_parabolic hl τ j N, fun hA => lowerBlockUnipotent_mul_in_parabolic hl τ j _ (fun x hx => by simp [hA x hx]), up_true hl hJ hd τ j N,
    fun i _ hi2 => ⟨up_main hl hJ hd τ j N i hi2, fun hAt => ⟨row_false hl hJ hd τ j N _ i hAt (fun _ _ => rfl),
      fun hji => ⟨fun hA => lowerBlockUnipotent_mul_in_parabolic hl τ j _ (fun x hx => by simp [hA x hx]), row_false hl hJ hd τ j N _ i hAt ?_⟩⟩⟩⟩
  intro x hx
  have hmid : ¬ Mid x := by
    rintro ⟨h1, h2⟩
    have e1 : τ x.1.1 = 1 := (hAt x.1.1).1 (by omega)
    have e2 : τ x.1.2 = 1 := (hAt x.1.2).2 (by omega)
    rw [e1, e2] at hx; exact lt_irrefl _ hx
  simp [hmid]
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open NumberField
open scoped Matrix Classical
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank LocalGL₃ KLf VLf DegOne SameInv)
variable [Rank]
namespace ParabolicFibreCardinality
variable {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E}

theorem fin3_eq {a b : Fin 3} (h1 : ¬ a < b) (h2 : ¬ b < a) : a = b := le_antisymm (not_lt.1 h2) (not_lt.1 h1)

theorem inPar_mulVec {τ : Ixh → Fin 3} {h : LocalGL₃ u} (hh : InPar τ h) {t : Fin 3} {z : VLf u}
    (hz : z ∈ coordinateSubspace₃ u τ t) : h.val *ᵥ z ∈ coordinateSubspace₃ u τ t := by
  intro b hb
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun c _ => ?_
  by_cases hc : t < τ c
  · rw [hz c hc, mul_zero]
  · rw [hh b c (lt_of_le_of_lt (not_lt.1 hc) hb), zero_mul]

theorem mulVec_eq0 {τ : Ixh → Fin 3} {g g' : LocalGL₃ u} (hg : InPar τ g) (hg' : InPar τ g') (he : LevEq τ g g')
    {z : VLf u} (hz : z ∈ coordinateSubspace₃ u τ 0) : g.val *ᵥ z = g'.val *ᵥ z := by
  funext a
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : (0 : Fin 3) < τ c
  · rw [hz c hc, mul_zero, mul_zero]
  · have hc0 : τ c = 0 := le_antisymm (not_lt.1 hc) (Fin.zero_le _)
    by_cases ha : τ a = 0
    · rw [he.1 a c (by rw [ha, hc0]) (by rw [ha]; decide)]
    · have hlt : τ c < τ a := by rw [hc0]; exact lt_of_le_of_ne (Fin.zero_le _) (Ne.symm ha)
      simp [hg a c hlt, hg' a c hlt]

theorem mkQ_eq {τ : Ixh → Fin 3} {g g' : LocalGL₃ u} (hg : InPar τ g) (hg' : InPar τ g') (he : LevEq τ g g')
    (z : VLf u) : (coordinateSubspace₃ u τ 1).mkQ (g.val *ᵥ z) = (coordinateSubspace₃ u τ 1).mkQ (g'.val *ᵥ z) := by
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
  intro a ha
  simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun c _ => ?_
  by_cases hc : τ c < τ a
  · rw [hg a c hc, hg' a c hc]; ring
  · have h2 : τ a ≠ 1 := ne_of_gt ha
    have hac : τ a = τ c := by
      have := (τ c).isLt; rw [Fin.lt_def] at ha hc; apply Fin.ext
      have h1 : ((1 : Fin 3) : ℕ) = 1 := rfl
      omega
    rw [he.1 a c hac h2, sub_self]

theorem sameInv {τ : Ixh → Fin 3} (hinv : ∀ h : LocalGL₃ u, InPar τ h → InPar τ h⁻¹) {g g' : LocalGL₃ u}
    (hg : InPar τ g) (hg' : InPar τ g') (he : LevEq τ g g') (δ : LocalGL₃ u) :
    SameInv (coordinateSubspace₃ u τ 0) (coordinateSubspace₃ u τ 1) (g * δ) (g' * δ) := by
  have key : ∀ {g g' : LocalGL₃ u}, InPar τ g → InPar τ g' → LevEq τ g g' →
      UnitarySimilitudeShimura.lat u (2 * Rank.r) (g * δ) ∩ (coordinateSubspace₃ u τ 0 : Set (VLf u)) ⊆ UnitarySimilitudeShimura.lat u (2 * Rank.r) (g' * δ) := by
    intro g g' hg hg' he x ⟨⟨y, hy, hx⟩, hx0⟩
    refine ⟨y, hy, ?_⟩
    have hz : δ.val *ᵥ y = (g⁻¹).val *ᵥ x := by
      rw [hx, Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel_left]
    have hz0 : δ.val *ᵥ y ∈ coordinateSubspace₃ u τ 0 := hz ▸ inPar_mulVec (hinv g hg) hx0
    rw [hx, Units.val_mul, Units.val_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, mulVec_eq0 hg hg' he hz0]
  have he' : LevEq τ g' g := ⟨fun a b h1 h2 => (he.1 a b h1 h2).symm, he.2.symm⟩
  refine ⟨?_, ?_, ?_⟩
  · exact Set.Subset.antisymm (fun x hx => ⟨key hg hg' he hx, hx.2⟩) (fun x hx => ⟨key hg' hg he' hx, hx.2⟩)
  · ext q
    constructor
    · rintro ⟨x, ⟨y, hy, rfl⟩, rfl⟩
      refine ⟨_, ⟨y, hy, rfl⟩, ?_⟩
      rw [Units.val_mul, Units.val_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, mkQ_eq hg hg' he]
    · rintro ⟨x, ⟨y, hy, rfl⟩, rfl⟩
      refine ⟨_, ⟨y, hy, rfl⟩, ?_⟩
      rw [Units.val_mul, Units.val_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, mkQ_eq hg hg' he]
  · rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, map_mul, map_mul, he.2]

def BlkEq (τ : Ixh → Fin 3) (X Y : LocalGL₃ u) : Prop := ∀ a b, τ a = τ b → τ a ≠ 1 → X.val a b = Y.val a b

theorem blk_trans {τ : Ixh → Fin 3} {X Y Z : LocalGL₃ u} (h1 : BlkEq τ X Y) (h2 : BlkEq τ Y Z) : BlkEq τ X Z :=
  fun a b h h' => (h1 a b h h').trans (h2 a b h h')

theorem inPar_mul {τ : Ixh → Fin 3} {X Y : LocalGL₃ u} (hX : InPar τ X) (hY : InPar τ Y) : InPar τ (X * Y) := by
  intro a b hab
  simp only [Units.val_mul, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun c _ => ?_
  by_cases hc : τ c < τ a
  · rw [hX a c hc, zero_mul]
  · rw [hY c b (lt_of_lt_of_le hab (not_lt.1 hc)), mul_zero]

theorem blk_mul {τ : Ixh → Fin 3} {X Y X' Y' : LocalGL₃ u} (hX : InPar τ X) (hY : InPar τ Y) (hX' : InPar τ X')
    (hY' : InPar τ Y') (h1 : BlkEq τ X X') (h2 : BlkEq τ Y Y') : BlkEq τ (X * Y) (X' * Y') := by
  intro a b hab ha
  simp only [Units.val_mul, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : τ c < τ a
  · rw [hX a c hc, hX' a c hc, zero_mul, zero_mul]
  · by_cases hc' : τ a < τ c
    · have hcb : τ b < τ c := by rw [← hab]; exact hc'
      rw [hY c b hcb, hY' c b hcb, mul_zero, mul_zero]
    · have hac : τ a = τ c := fin3_eq hc' hc
      rw [h1 a c hac ha, h2 c b (hac.symm.trans hab) (by rw [← hac]; exact ha)]

theorem term_eq {A : Type} {τ : Ixh → Fin 3} {F : LocalGL₃ u → A} (hF : LevInv τ F) {g X₁ X₂ Y₁ Y₂ : LocalGL₃ u}
    (hg : InPar τ g) (hX₁ : InPar τ X₁) (hX₂ : InPar τ X₂) (hY₁ : InPar τ Y₁) (hY₂ : InPar τ Y₂)
    (h₁ : BlkEq τ X₁ Y₁) (h₂ : BlkEq τ X₂ Y₂) (hd : X₁.val.det * X₂.val.det = Y₁.val.det * Y₂.val.det) :
    F (g * X₁ * X₂) = F (g * Y₁ * Y₂) := by
  refine hF _ _ (inPar_mul (inPar_mul hg hX₁) hX₂) (inPar_mul (inPar_mul hg hY₁) hY₂) ⟨?_, ?_⟩
  · exact blk_mul (inPar_mul hg hX₁) hX₂ (inPar_mul hg hY₁) hY₂
      (blk_mul hg hX₁ hg hY₁ (fun _ _ _ _ => rfl) h₁) h₂
  · simp only [Units.val_mul, Matrix.det_mul, mul_assoc, hd]

theorem sum_fib {α β M : Type} [Fintype β] [AddCommMonoid M] (s : Finset α) (p : α → β) (h : β → M) (k : ℕ)
    (hk : ∀ c, (s.filter (fun a => p a = c)).card = k) : ∑ a ∈ s, h (p a) = k • ∑ c, h c := by
  rw [← Finset.sum_fiberwise s p (fun a => h (p a)), Finset.smul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_congr rfl (fun a ha => congrArg h (Finset.mem_filter.1 ha).2), Finset.sum_const, hk]

theorem card_fib {l : ℕ} (hl : l ≠ 0) {ι : Type} [Fintype ι] (Z K : ι → Prop) (c : ι → Fin l)
    (hKZ : ∀ x, K x → ¬ Z x) :
    (Finset.univ.filter (fun N : ι → Fin l => (∀ x, Z x → (N x).val = 0) ∧ ∀ x, K x → N x = c x)).card
      = l ^ (Finset.univ.filter (fun x => ¬ K x ∧ ¬ Z x)).card := by
  let S : ι → Finset (Fin l) := fun x =>
    if K x then {c x} else if Z x then Finset.univ.filter (fun y : Fin l => y.val = 0) else Finset.univ
  have h1 : (Finset.univ.filter (fun y : Fin l => y.val = 0)).card = 1 :=
    Finset.card_eq_one.2 ⟨⟨0, Nat.pos_of_ne_zero hl⟩, by ext y; simp [Fin.ext_iff]⟩
  have hS : Finset.univ.filter (fun N : ι → Fin l => (∀ x, Z x → (N x).val = 0) ∧ ∀ x, K x → N x = c x)
      = Fintype.piFinset S := by
    ext N
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, S]
    constructor
    · rintro ⟨hZ, hK⟩ x
      by_cases hx : K x
      · rw [if_pos hx]; exact Finset.mem_singleton.2 (hK x hx)
      · rw [if_neg hx]; split_ifs with hz
        · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hZ x hz⟩
        · exact Finset.mem_univ _
    · intro h
      refine ⟨fun x hz => ?_, fun x hx => ?_⟩
      · have := h x; rw [if_neg (fun hx => hKZ x hx hz), if_pos hz] at this; exact (Finset.mem_filter.1 this).2
      · have := h x; rw [if_pos hx] at this; exact Finset.mem_singleton.1 this
  rw [hS, Fintype.card_piFinset]
  rw [Finset.prod_congr rfl (g := fun x => if ¬ K x ∧ ¬ Z x then l else 1) (fun x _ => by
    simp only [S]; split_ifs with h₁ h₂ h₃ h₄ <;> simp_all)]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]

theorem det_inv (X : LocalGL₃ u) : (X⁻¹).val.det = (X.val.det)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one])

end ParabolicFibreCardinality

theorem latticeInvariantsDependOnLevi_of (hJ : JumpNormalFormRotation) : LatticeInvariantsDependOnLevi := by
  intro E _ _ u l hl hD τ g g' hg hg' he b
  exact ParabolicFibreCardinality.sameInv (fun h hh => ((hJ E u l hl hD).2.2.2.2.1 τ 0 h hh).2.1) hg hg' he _

end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open NumberField
open scoped Matrix Classical
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank LocalGL₃ KLf VLf DegOne)
variable [Rank]
namespace SwapBlockDeterminant
open ParabolicFibreCardinality
variable {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E}

theorem adjacentTransposition_val₃ {i : ℕ} (h1 : 1 ≤ i) (h2 : i < 2 * Rank.r) (k : Ixh) :
    (adjacentTransposition i k).val = if k.val + 1 = i then i else if k.val = i then i - 1 else k.val := by
  unfold adjacentTransposition; rw [dif_pos ⟨h1, h2⟩]
  by_cases ha : k.val + 1 = i
  · have : k = ⟨i - 1, by omega⟩ := Fin.ext (by simp only [Fin.val_mk]; omega)
    rw [this, Equiv.swap_apply_left]; simp only [Fin.val_mk]; split_ifs <;> omega
  · by_cases hb : k.val = i
    · have : k = ⟨i, h2⟩ := Fin.ext hb
      rw [this, Equiv.swap_apply_right]; simp only [Fin.val_mk]; split_ifs <;> omega
    · rw [Equiv.swap_apply_of_ne_of_ne (fun h => ha (by have := congrArg Fin.val h; simp only [Fin.val_mk] at this; omega))
        (fun h => hb (by rw [h])), if_neg ha, if_neg hb]

theorem type_eq_one_of_mem_block {τ : Ixh → Fin 3} {i : ℕ} (hA : AtB τ i 1 1) {k : Ixh} (hk : k.val + 1 = i ∨ k.val = i) : τ k = 1 :=
  hk.elim (hA k).1 (hA k).2

theorem out_of {τ : Ixh → Fin 3} {i : ℕ} (hA : AtB τ i 1 1) {k : Ixh} (hk : τ k ≠ 1) : k.val + 1 ≠ i ∧ k.val ≠ i :=
  ⟨fun h => hk (type_eq_one_of_mem_block hA (Or.inl h)), fun h => hk (type_eq_one_of_mem_block hA (Or.inr h))⟩

theorem adjacentTransposition_of_off_block {i : ℕ} (h1 : 1 ≤ i) (h2 : i < 2 * Rank.r) {k : Ixh} (hk : k.val + 1 ≠ i ∧ k.val ≠ i) : adjacentTransposition i k = k :=
  Fin.ext (by rw [adjacentTransposition_val₃ h1 h2]; split_ifs <;> omega)

theorem type_adjacentTransposition {τ : Ixh → Fin 3} {i : ℕ} (h1 : 1 ≤ i) (h2 : i < 2 * Rank.r) (hA : AtB τ i 1 1) (k : Ixh) :
    τ (adjacentTransposition i k) = τ k := by
  by_cases hk : k.val + 1 = i ∨ k.val = i
  · rw [type_eq_one_of_mem_block hA hk, type_eq_one_of_mem_block hA (by rw [adjacentTransposition_val₃ h1 h2]; split_ifs <;> omega)]
  · rw [adjacentTransposition_of_off_block h1 h2 (by omega)]

theorem localPermutationMatrix_apply (σ : Equiv.Perm Ixh) (a b : Ixh) : (localPermutationMatrix₂ u σ).val a b = if σ⁻¹ a = b then 1 else 0 := by
  show (σ⁻¹.permMatrix (DefiniteUnitaryGroup.Ew E u)) a b = _
  rw [← Matrix.mul_one (σ⁻¹.permMatrix (DefiniteUnitaryGroup.Ew E u)), Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul]
  simp [Matrix.one_apply]

theorem conj_apply (σ : Equiv.Perm Ixh) (X : LocalGL₃ u) (a b : Ixh) :
    (localPermutationMatrix₂ u σ * X * localPermutationMatrix₂ u σ).val a b = X.val (σ⁻¹ a) (σ b) := by
  show (σ⁻¹.permMatrix (DefiniteUnitaryGroup.Ew E u) * X.val * σ⁻¹.permMatrix (DefiniteUnitaryGroup.Ew E u)) a b = _
  rw [Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  simp only [Matrix.submatrix_apply, id]; rfl

theorem localPermutationMatrix_in_parabolic {τ : Ixh → Fin 3} {σ : Equiv.Perm Ixh} (hσ : ∀ k, τ (σ k) = τ k) : InPar τ (localPermutationMatrix₂ u σ) := by
  intro a b hab
  rw [localPermutationMatrix_apply, if_neg]
  intro h
  have : τ (σ⁻¹ a) = τ a := (hσ (σ⁻¹ a)).symm.trans (congrArg τ (σ.apply_symm_apply a))
  rw [← h, this] at hab; exact lt_irrefl _ hab

theorem det_conj (σ : Equiv.Perm Ixh) (X : LocalGL₃ u) : (localPermutationMatrix₂ u σ * X * localPermutationMatrix₂ u σ).val.det = X.val.det := by
  have h : (localPermutationMatrix₂ u σ).val.det * (localPermutationMatrix₂ u σ).val.det = 1 := by
    show (σ⁻¹.permMatrix (DefiniteUnitaryGroup.Ew E u)).det * (σ⁻¹.permMatrix (DefiniteUnitaryGroup.Ew E u)).det = 1
    rw [Matrix.det_permutation]
    have := Int.units_mul_self (Equiv.Perm.sign σ⁻¹)
    have h2 : ((Equiv.Perm.sign σ⁻¹ : ℤ) : DefiniteUnitaryGroup.Ew E u) * ((Equiv.Perm.sign σ⁻¹ : ℤ) : DefiniteUnitaryGroup.Ew E u) = 1 := by
      rw [← Int.cast_mul, ← Units.val_mul, this]; simp
    exact h2
  simp only [Units.val_mul, Matrix.det_mul]
  linear_combination X.val.det * h

variable (u) (l : ℕ) (hl : l ≠ 0)

theorem upperRep_apply (j : ℕ) (N : PairAcrossCut j → Fin l) (a b : Ixh) : (upR u l hl j N).val a b =
    ((if a = b then 1 else 0) + if h : a.val < j ∧ j ≤ b.val then ((N ⟨(a, b), h⟩).val : DefiniteUnitaryGroup.Ew E u) else 0) *
      (l : DefiniteUnitaryGroup.Ew E u) ^ (if b.val < j then (1 : ℤ) else 0) := by
  show ((1 + cutMatrix j _) * Matrix.diagonal _ : Matrix Ixh Ixh (DefiniteUnitaryGroup.Ew E u)) a b = _
  rw [Matrix.mul_diagonal, Matrix.add_apply, Matrix.one_apply]; rfl

theorem lowerRep_apply (j : ℕ) (N : PairAcrossCut j → Fin l) (a b : Ixh) : (loR u l hl j N).val a b =
    ((if b = a then 1 else 0) + if h : b.val < j ∧ j ≤ a.val then (l : DefiniteUnitaryGroup.Ew E u) * ((N ⟨(b, a), h⟩).val : DefiniteUnitaryGroup.Ew E u) else 0) *
      (l : DefiniteUnitaryGroup.Ew E u) ^ (-(if b.val < j then (1 : ℤ) else 0)) := by
  show ((1 + cutMatrix j _)ᵀ * Matrix.diagonal _ : Matrix Ixh Ixh (DefiniteUnitaryGroup.Ew E u)) a b = _
  rw [Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.add_apply, Matrix.one_apply]; rfl

theorem parahoricLowerRep_apply (j : ℕ) (N : PairAcrossCut j → Fin l) (a b : Ixh) : (loT u l hl j N).val a b =
    ((if b = a then 1 else 0) + if h : b.val < j ∧ j ≤ a.val then
      (if Mid (⟨(b, a), h⟩ : PairAcrossCut j) then 1 else (l : DefiniteUnitaryGroup.Ew E u)) * ((N ⟨(b, a), h⟩).val : DefiniteUnitaryGroup.Ew E u) else 0) *
      (l : DefiniteUnitaryGroup.Ew E u) ^ (-(if b.val < j then (1 : ℤ) else 0)) := by
  show ((1 + cutMatrix j _)ᵀ * Matrix.diagonal _ : Matrix Ixh Ixh (DefiniteUnitaryGroup.Ew E u)) a b = _
  rw [Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.add_apply, Matrix.one_apply]; rfl

variable {u l}

theorem det_upperBlockUnipotent₂ (j : ℕ) (M : PairAcrossCut j → DefiniteUnitaryGroup.Ew E u) : (upU j M).val.det = 1 := by
  show (1 + cutMatrix j M).det = 1
  rw [Matrix.det_of_upperTriangular]
  · refine Finset.prod_eq_one fun a _ => ?_
    rw [Matrix.add_apply, Matrix.one_apply_eq]
    simp only [cutMatrix, Matrix.of_apply]; rw [dif_neg (by omega), add_zero]
  · intro a b hba
    change b < a at hba
    rw [Matrix.add_apply, Matrix.one_apply_ne (ne_of_lt hba).symm, zero_add]
    simp only [cutMatrix, Matrix.of_apply]; rw [dif_neg (fun h => by have := Fin.lt_def.1 hba; omega)]

variable (u l)

theorem det_upperRep (j : ℕ) (N : PairAcrossCut j → Fin l) : (upR u l hl j N).val.det = (lam u l hl j).val.det := by
  rw [upR, Units.val_mul, Matrix.det_mul, det_upperBlockUnipotent₂, one_mul]

theorem det_lowerRep (j : ℕ) (N : PairAcrossCut j → Fin l) : (loR u l hl j N).val.det = ((lam u l hl j)⁻¹).val.det := by
  rw [loR, Units.val_mul, Matrix.det_mul]
  show (upU j _).valᵀ.det * _ = _
  rw [Matrix.det_transpose, det_upperBlockUnipotent₂, one_mul]

theorem det_parahoricLowerRep (j : ℕ) (N : PairAcrossCut j → Fin l) : (loT u l hl j N).val.det = ((lam u l hl j)⁻¹).val.det := by
  rw [loT, Units.val_mul, Matrix.det_mul]
  show (upU j _).valᵀ.det * _ = _
  rw [Matrix.det_transpose, det_upperBlockUnipotent₂, one_mul]

theorem det_lam {i : ℕ} (h1 : 1 ≤ i) (h2 : i < 2 * Rank.r) :
    (lam u l hl (i - 1)).val.det * (lam u l hl (i + 1)).val.det = (lam u l hl i).val.det * (lam u l hl i).val.det := by
  show (Matrix.diagonal _).det * (Matrix.diagonal _).det = (Matrix.diagonal _).det * (Matrix.diagonal _).det
  rw [Matrix.det_diagonal, Matrix.det_diagonal, Matrix.det_diagonal, ← Finset.prod_mul_distrib]
  conv_rhs => arg 2; rw [← Equiv.prod_comp (adjacentTransposition i)]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  beta_reduce
  rw [adjacentTransposition_val₃ h1 h2]
  split_ifs <;> first | omega | simp

theorem det_lam_inv {i : ℕ} (h1 : 1 ≤ i) (h2 : i < 2 * Rank.r) :
    ((lam u l hl (i + 1))⁻¹).val.det * ((lam u l hl (i - 1))⁻¹).val.det
      = ((lam u l hl i)⁻¹).val.det * ((lam u l hl i)⁻¹).val.det := by
  rw [det_inv, det_inv, det_inv, ← mul_inv, ← mul_inv, mul_comm, det_lam u l hl h1 h2]

end SwapBlockDeterminant
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open NumberField
open scoped Matrix Classical
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank LocalGL₃ KLf VLf DegOne)
variable [Rank]
namespace CommonPairsSum
open ParabolicFibreCardinality SwapBlockDeterminant
variable {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E} {l : ℕ}

abbrev CommonPair (τ : Ixh → Fin 3) (i : ℕ) : Type := {x : Ixh × Ixh // x.1.val + 2 ≤ i ∧ i + 1 ≤ x.2.val ∧ τ x.1 = τ x.2}

def restrictCommonPairs (τ : Ixh → Fin 3) {i j : ℕ} (hj1 : i ≤ j + 1) (hj2 : j ≤ i + 1) (N : PairAcrossCut j → Fin l) (x : CommonPair τ i) : Fin l :=
  N ⟨x.1, by have := x.2.1; omega, by have := x.2.2.1; omega⟩

def extC (hl : l ≠ 0) (τ : Ixh → Fin 3) (i : ℕ) (c : CommonPair τ i → Fin l) (x : PairAcrossCut i) : Fin l :=
  if h : x.1.1.val + 2 ≤ i ∧ i + 1 ≤ x.1.2.val ∧ τ x.1.1 = τ x.1.2 then c ⟨x.1, h⟩ else ⟨0, Nat.pos_of_ne_zero hl⟩

variable (hl : l ≠ 0)

theorem isUpperAdmissible_extend (τ : Ixh → Fin 3) (i : ℕ) (c : CommonPair τ i → Fin l) : IsUpperAdmissible τ (extC hl τ i c) := by
  intro x hx; simp only [extC]; split_ifs with h
  · rw [h.2.2] at hx; exact absurd hx (lt_irrefl _)
  · rfl

theorem isLowerAdmissible_extend (τ : Ixh → Fin 3) (i : ℕ) (c : CommonPair τ i → Fin l) : IsLowerAdmissible τ (extC hl τ i c) := by
  intro x hx; simp only [extC]; split_ifs with h
  · rw [h.2.2] at hx; exact absurd hx (lt_irrefl _)
  · rfl

variable {τ : Ixh → Fin 3} {i : ℕ}

theorem blk_up (hA : AtB τ i 1 1) {j : ℕ} (hj1 : i ≤ j + 1) (hj2 : j ≤ i + 1) (N : PairAcrossCut j → Fin l) :
    BlkEq τ (upR u l hl j N) (upR u l hl i (extC hl τ i (restrictCommonPairs τ hj1 hj2 N))) := by
  intro a b hab ha
  have oa := out_of hA ha
  have ob := out_of hA (by rw [← hab]; exact ha)
  rw [upperRep_apply, upperRep_apply]
  have e1 : (b.val < j) ↔ (b.val < i) := by omega
  simp only [e1]
  by_cases hC : a.val + 2 ≤ i ∧ i + 1 ≤ b.val
  · rw [dif_pos ⟨by omega, by omega⟩, dif_pos ⟨by omega, by omega⟩]
    simp only [extC, restrictCommonPairs, dif_pos (⟨hC.1, hC.2, hab⟩ : a.val + 2 ≤ i ∧ i + 1 ≤ b.val ∧ τ a = τ b)]
  · rw [dif_neg (by omega), dif_neg (by omega)]

theorem blk_lo (hA : AtB τ i 1 1) {j : ℕ} (hj1 : i ≤ j + 1) (hj2 : j ≤ i + 1) (N : PairAcrossCut j → Fin l) :
    BlkEq τ (loR u l hl j N) (loR u l hl i (extC hl τ i (restrictCommonPairs τ hj1 hj2 N))) := by
  intro a b hab ha
  have oa := out_of hA ha
  have ob := out_of hA (by rw [← hab]; exact ha)
  rw [lowerRep_apply, lowerRep_apply]
  have e1 : (b.val < j) ↔ (b.val < i) := by omega
  simp only [e1]
  by_cases hC : b.val + 2 ≤ i ∧ i + 1 ≤ a.val
  · rw [dif_pos ⟨by omega, by omega⟩, dif_pos ⟨by omega, by omega⟩]
    simp only [extC, restrictCommonPairs, dif_pos (⟨hC.1, hC.2, hab.symm⟩ : b.val + 2 ≤ i ∧ i + 1 ≤ a.val ∧ τ b = τ a)]
  · rw [dif_neg (by omega), dif_neg (by omega)]

theorem blockEq_parahoricLowerRep_lowerRep (hA : AtB τ i 1 1) (N : PairAcrossCut i → Fin l) :
    BlkEq τ (loT u l hl i N) (loR u l hl i (extC hl τ i (restrictCommonPairs τ (i := i) (j := i) (by omega) (by omega) N))) := by
  intro a b hab ha
  have oa := out_of hA ha
  have ob := out_of hA (by rw [← hab]; exact ha)
  rw [parahoricLowerRep_apply, lowerRep_apply]
  by_cases hC : b.val + 2 ≤ i ∧ i + 1 ≤ a.val
  · have hM : ∀ h, ¬ Mid (⟨(b, a), h⟩ : PairAcrossCut i) := fun h hm => by simp only [Mid] at hm; omega
    rw [dif_pos ⟨by omega, by omega⟩, dif_pos ⟨by omega, by omega⟩]
    simp only [hM, if_false, extC, restrictCommonPairs, dif_pos (⟨hC.1, hC.2, hab.symm⟩ : b.val + 2 ≤ i ∧ i + 1 ≤ a.val ∧ τ b = τ a)]
  · rw [dif_neg (by omega), dif_neg (by omega)]

theorem blk_conj (h1 : 1 ≤ i) (h2 : i < 2 * Rank.r) (hA : AtB τ i 1 1) (X : LocalGL₃ u) :
    BlkEq τ (localPermutationMatrix₂ u (adjacentTransposition i) * X * localPermutationMatrix₂ u (adjacentTransposition i)) X := by
  intro a b hab ha
  rw [conj_apply, adjacentTransposition_of_off_block h1 h2 (out_of hA (by rw [← hab]; exact ha))]
  have : (adjacentTransposition i)⁻¹ a = a := by rw [Equiv.Perm.inv_eq_iff_eq, adjacentTransposition_of_off_block h1 h2 (out_of hA ha)]
  rw [this]

include hl in
theorem fam_sum {A : Type} [AddCommMonoid A] {j : ℕ} (hj1 : i ≤ j + 1) (hj2 : j ≤ i + 1)
    (p : (PairAcrossCut j → Fin l) → Prop) [DecidablePred p] (Z : PairAcrossCut j → Prop) (hp : ∀ N, p N ↔ ∀ x, Z x → (N x).val = 0)
    (hZ : ∀ x : PairAcrossCut j, (x.1.1.val + 2 ≤ i ∧ i + 1 ≤ x.1.2.val ∧ τ x.1.1 = τ x.1.2) → ¬ Z x)
    (P : (PairAcrossCut j → Fin l) → A) (Ψ : (CommonPair τ i → Fin l) → A)
    (hP : ∀ N, p N → P N = Ψ (restrictCommonPairs τ hj1 hj2 N)) :
    ∑ N ∈ Finset.univ.filter p, P N = l ^ (Finset.univ.filter (fun x : PairAcrossCut j =>
      ¬ (x.1.1.val + 2 ≤ i ∧ i + 1 ≤ x.1.2.val ∧ τ x.1.1 = τ x.1.2) ∧ ¬ Z x)).card • ∑ c, Ψ c := by
  rw [Finset.sum_congr rfl (fun N hN => hP N (Finset.mem_filter.1 hN).2)]
  refine sum_fib _ _ _ _ fun c => ?_
  have hc := card_fib hl Z (fun x => x.1.1.val + 2 ≤ i ∧ i + 1 ≤ x.1.2.val ∧ τ x.1.1 = τ x.1.2)
    (fun x => if h : x.1.1.val + 2 ≤ i ∧ i + 1 ≤ x.1.2.val ∧ τ x.1.1 = τ x.1.2 then c ⟨x.1, h⟩
      else ⟨0, Nat.pos_of_ne_zero hl⟩) hZ
  rw [Finset.filter_filter]
  convert hc using 2
  · ext N
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hp N]
    refine and_congr Iff.rfl ⟨fun h x hx => ?_, fun h => funext fun y => ?_⟩
    · rw [dif_pos hx, ← h]; rfl
    · have := h ⟨y.1, by have := y.2.1; omega, by have := y.2.2.1; omega⟩ y.2
      rw [dif_pos y.2] at this; exact this
  · congr 1; ext x; simp only [Finset.mem_filter]

theorem card_cut (j : ℕ) (Q : Ixh × Ixh → Prop) :
    (Finset.univ.filter (fun x : PairAcrossCut j => Q x.1)).card
      = (Finset.univ.filter (fun p : Ixh × Ixh => (p.1.val < j ∧ j ≤ p.2.val) ∧ Q p)).card := by
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  exact Fintype.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (fun p : Ixh × Ixh => p.1.val < j ∧ j ≤ p.2.val) Q)

end CommonPairsSum
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open NumberField
open scoped Matrix Classical
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank LocalGL₃ KLf VLf DegOne)
variable [Rank]
namespace PairCountIdentities
open ParabolicFibreCardinality SwapBlockDeterminant CommonPairsSum

theorem ptInd (i a b sa sb : ℕ) (h1 : 1 ≤ i)
    (hsa : (a + 1 = i ∧ sa = i) ∨ (a = i ∧ sa = i - 1) ∨ (a + 1 ≠ i ∧ a ≠ i ∧ sa = a))
    (hsb : (b + 1 = i ∧ sb = i) ∨ (b = i ∧ sb = i - 1) ∨ (b + 1 ≠ i ∧ b ≠ i ∧ sb = b)) (r t : Prop)
    [Decidable r] [Decidable t] :
    (if (a < i - 1 ∧ i - 1 ≤ b) ∧ ¬ (a + 2 ≤ i ∧ i + 1 ≤ b ∧ t) ∧ ¬ r then 1 else 0) +
      (if (a < i + 1 ∧ i + 1 ≤ b) ∧ ¬ (a + 2 ≤ i ∧ i + 1 ≤ b ∧ t) ∧ ¬ r then 1 else 0) =
    (if (a < i ∧ i ≤ b) ∧ ¬ (a + 2 ≤ i ∧ i + 1 ≤ b ∧ t) ∧ ¬ (r ∨ (a + 1 = i ∧ b = i)) then 1 else 0) +
      (if (sa < i ∧ i ≤ sb) ∧ ¬ (sa + 2 ≤ i ∧ i + 1 ≤ sb ∧ t) ∧ ¬ (r ∨ (sa + 1 = i ∧ sb = i)) then (1 : ℕ) else 0) := by
  by_cases hr : r
  · simp [hr]
  · by_cases ht : t
    · simp only [hr, ht, and_true, false_or, not_false_eq_true]
      rcases hsa with ⟨ha, rfl⟩ | ⟨ha, rfl⟩ | ⟨ha, ha', rfl⟩ <;> rcases hsb with ⟨hb, rfl⟩ | ⟨hb, rfl⟩ | ⟨hb, hb', rfl⟩ <;>
        split_ifs <;> omega
    · simp only [hr, ht, and_false, false_or, not_false_eq_true, and_true, true_and]
      rcases hsa with ⟨ha, rfl⟩ | ⟨ha, rfl⟩ | ⟨ha, ha', rfl⟩ <;> rcases hsb with ⟨hb, rfl⟩ | ⟨hb, rfl⟩ | ⟨hb, hb', rfl⟩ <;>
        split_ifs <;> omega

variable {τ : Ixh → Fin 3} {i : ℕ}

theorem adjacentTransposition_val_cases (h1 : 1 ≤ i) (h2 : i < 2 * Rank.r) (k : Ixh) :
    (k.val + 1 = i ∧ (adjacentTransposition i k).val = i) ∨ (k.val = i ∧ (adjacentTransposition i k).val = i - 1) ∨
      (k.val + 1 ≠ i ∧ k.val ≠ i ∧ (adjacentTransposition i k).val = k.val) := by
  have := adjacentTransposition_val₃ h1 h2 k
  split_ifs at this <;> omega

theorem cnt_two (h1 : 1 ≤ i) (h2 : i < 2 * Rank.r) (hA : AtB τ i 1 1) (R : Fin 3 → Fin 3 → Prop) :
    (Finset.univ.filter (fun p : Ixh × Ixh => (p.1.val < i - 1 ∧ i - 1 ≤ p.2.val) ∧
        ¬ (p.1.val + 2 ≤ i ∧ i + 1 ≤ p.2.val ∧ τ p.1 = τ p.2) ∧ ¬ R (τ p.1) (τ p.2))).card +
      (Finset.univ.filter (fun p : Ixh × Ixh => (p.1.val < i + 1 ∧ i + 1 ≤ p.2.val) ∧
        ¬ (p.1.val + 2 ≤ i ∧ i + 1 ≤ p.2.val ∧ τ p.1 = τ p.2) ∧ ¬ R (τ p.1) (τ p.2))).card =
    (Finset.univ.filter (fun p : Ixh × Ixh => (p.1.val < i ∧ i ≤ p.2.val) ∧
        ¬ (p.1.val + 2 ≤ i ∧ i + 1 ≤ p.2.val ∧ τ p.1 = τ p.2) ∧
        ¬ (R (τ p.1) (τ p.2) ∨ (p.1.val + 1 = i ∧ p.2.val = i)))).card +
    (Finset.univ.filter (fun p : Ixh × Ixh => (p.1.val < i ∧ i ≤ p.2.val) ∧
        ¬ (p.1.val + 2 ≤ i ∧ i + 1 ≤ p.2.val ∧ τ p.1 = τ p.2) ∧
        ¬ (R (τ p.1) (τ p.2) ∨ (p.1.val + 1 = i ∧ p.2.val = i)))).card := by
  simp only [Finset.card_filter]
  rw [← Finset.sum_add_distrib]
  conv_rhs => arg 2; rw [← Equiv.sum_comp (Equiv.prodCongr (adjacentTransposition i) (adjacentTransposition i))]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [Equiv.prodCongr_apply, Prod.map, type_adjacentTransposition h1 h2 hA]
  exact ptInd i p.1.val p.2.val _ _ h1 (adjacentTransposition_val_cases h1 h2 p.1) (adjacentTransposition_val_cases h1 h2 p.2) _ _

theorem cnt_mid (h1 : 1 ≤ i) (h2 : i < 2 * Rank.r) (hA : AtB τ i 1 1) (R : Fin 3 → Fin 3 → Prop) (hR : ¬ R 1 1) :
    (Finset.univ.filter (fun p : Ixh × Ixh => (p.1.val < i ∧ i ≤ p.2.val) ∧
        ¬ (p.1.val + 2 ≤ i ∧ i + 1 ≤ p.2.val ∧ τ p.1 = τ p.2) ∧ ¬ R (τ p.1) (τ p.2))).card =
    (Finset.univ.filter (fun p : Ixh × Ixh => (p.1.val < i ∧ i ≤ p.2.val) ∧
        ¬ (p.1.val + 2 ≤ i ∧ i + 1 ≤ p.2.val ∧ τ p.1 = τ p.2) ∧
        ¬ (R (τ p.1) (τ p.2) ∨ (p.1.val + 1 = i ∧ p.2.val = i)))).card + 1 := by
  have hm : (Finset.univ.filter (fun p : Ixh × Ixh => p.1.val + 1 = i ∧ p.2.val = i)).card = 1 := by
    refine Finset.card_eq_one.2 ⟨(⟨i - 1, by omega⟩, ⟨i, h2⟩), ?_⟩
    ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Prod.ext_iff, Fin.ext_iff]
    omega
  refine Eq.trans ?_ (congrArg _ hm)
  simp only [Finset.card_filter]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hp : p.1.val + 1 = i ∧ p.2.val = i
  · rw [type_eq_one_of_mem_block hA (Or.inl hp.1), type_eq_one_of_mem_block hA (Or.inr hp.2)]
    simp only [hR, hp, or_true, not_true_eq_false, and_false, if_false, not_false_eq_true, and_true, zero_add]
    rw [if_pos ⟨⟨by omega, by omega⟩, by omega⟩]; simp
  · simp only [hp, or_false]; simp

theorem card_filter_pairAcrossCut_eq (j : ℕ) (Q : Ixh × Ixh → Prop) (P : PairAcrossCut j → Prop) (P2 : Ixh × Ixh → Prop)
    [DecidablePred P] [DecidablePred P2] (hP : ∀ x, P x ↔ Q x.1)
    (hP2 : ∀ p, P2 p ↔ (p.1.val < j ∧ j ≤ p.2.val) ∧ Q p) :
    (Finset.univ.filter P).card = (Finset.univ.filter P2).card := by
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  exact Fintype.card_congr ((Equiv.subtypeEquivRight hP).trans
    ((Equiv.subtypeSubtypeEquivSubtypeInter (fun p : Ixh × Ixh => p.1.val < j ∧ j ≤ p.2.val) Q).trans
      (Equiv.subtypeEquivRight fun p => (hP2 p).symm)))

theorem ex_two (h1 : 1 ≤ i) (h2 : i < 2 * Rank.r) (hA : AtB τ i 1 1) (R : Fin 3 → Fin 3 → Prop)
    (P₁ : PairAcrossCut (i - 1) → Prop) (P₂ : PairAcrossCut (i + 1) → Prop) (P₃ : PairAcrossCut i → Prop)
    {d₁ : DecidablePred P₁} {d₂ : DecidablePred P₂} {d₃ : DecidablePred P₃}
    (hP₁ : ∀ x, P₁ x ↔ ¬ (x.1.1.val + 2 ≤ i ∧ i + 1 ≤ x.1.2.val ∧ τ x.1.1 = τ x.1.2) ∧ ¬ R (τ x.1.1) (τ x.1.2))
    (hP₂ : ∀ x, P₂ x ↔ ¬ (x.1.1.val + 2 ≤ i ∧ i + 1 ≤ x.1.2.val ∧ τ x.1.1 = τ x.1.2) ∧ ¬ R (τ x.1.1) (τ x.1.2))
    (hP₃ : ∀ x, P₃ x ↔ ¬ (x.1.1.val + 2 ≤ i ∧ i + 1 ≤ x.1.2.val ∧ τ x.1.1 = τ x.1.2) ∧
      ¬ (R (τ x.1.1) (τ x.1.2) ∨ (x.1.1.val + 1 = i ∧ x.1.2.val = i))) :
    (Finset.univ.filter P₁).card + (Finset.univ.filter P₂).card =
      (Finset.univ.filter P₃).card + (Finset.univ.filter P₃).card := by
  rw [card_filter_pairAcrossCut_eq (i - 1) (fun p => ¬ (p.1.val + 2 ≤ i ∧ i + 1 ≤ p.2.val ∧ τ p.1 = τ p.2) ∧ ¬ R (τ p.1) (τ p.2)) P₁
      (fun p : Ixh × Ixh => (p.1.val < i - 1 ∧ i - 1 ≤ p.2.val) ∧
        ¬ (p.1.val + 2 ≤ i ∧ i + 1 ≤ p.2.val ∧ τ p.1 = τ p.2) ∧ ¬ R (τ p.1) (τ p.2)) hP₁ (fun _ => Iff.rfl),
    card_filter_pairAcrossCut_eq (i + 1) (fun p => ¬ (p.1.val + 2 ≤ i ∧ i + 1 ≤ p.2.val ∧ τ p.1 = τ p.2) ∧ ¬ R (τ p.1) (τ p.2)) P₂
      (fun p : Ixh × Ixh => (p.1.val < i + 1 ∧ i + 1 ≤ p.2.val) ∧
        ¬ (p.1.val + 2 ≤ i ∧ i + 1 ≤ p.2.val ∧ τ p.1 = τ p.2) ∧ ¬ R (τ p.1) (τ p.2)) hP₂ (fun _ => Iff.rfl),
    card_filter_pairAcrossCut_eq i (fun p => ¬ (p.1.val + 2 ≤ i ∧ i + 1 ≤ p.2.val ∧ τ p.1 = τ p.2) ∧
        ¬ (R (τ p.1) (τ p.2) ∨ (p.1.val + 1 = i ∧ p.2.val = i))) P₃
      (fun p : Ixh × Ixh => (p.1.val < i ∧ i ≤ p.2.val) ∧ ¬ (p.1.val + 2 ≤ i ∧ i + 1 ≤ p.2.val ∧ τ p.1 = τ p.2) ∧
        ¬ (R (τ p.1) (τ p.2) ∨ (p.1.val + 1 = i ∧ p.2.val = i))) hP₃ (fun _ => Iff.rfl)]
  exact cnt_two h1 h2 hA R

theorem ex_mid (h1 : 1 ≤ i) (h2 : i < 2 * Rank.r) (hA : AtB τ i 1 1) (R : Fin 3 → Fin 3 → Prop) (hR : ¬ R 1 1)
    (P₁ P₃ : PairAcrossCut i → Prop) {d₁ : DecidablePred P₁} {d₃ : DecidablePred P₃}
    (hP₁ : ∀ x, P₁ x ↔ ¬ (x.1.1.val + 2 ≤ i ∧ i + 1 ≤ x.1.2.val ∧ τ x.1.1 = τ x.1.2) ∧ ¬ R (τ x.1.1) (τ x.1.2))
    (hP₃ : ∀ x, P₃ x ↔ ¬ (x.1.1.val + 2 ≤ i ∧ i + 1 ≤ x.1.2.val ∧ τ x.1.1 = τ x.1.2) ∧
      ¬ (R (τ x.1.1) (τ x.1.2) ∨ (x.1.1.val + 1 = i ∧ x.1.2.val = i))) :
    (Finset.univ.filter P₁).card = (Finset.univ.filter P₃).card + 1 := by
  rw [card_filter_pairAcrossCut_eq i (fun p => ¬ (p.1.val + 2 ≤ i ∧ i + 1 ≤ p.2.val ∧ τ p.1 = τ p.2) ∧ ¬ R (τ p.1) (τ p.2)) P₁
      (fun p : Ixh × Ixh => (p.1.val < i ∧ i ≤ p.2.val) ∧
        ¬ (p.1.val + 2 ≤ i ∧ i + 1 ≤ p.2.val ∧ τ p.1 = τ p.2) ∧ ¬ R (τ p.1) (τ p.2)) hP₁ (fun _ => Iff.rfl),
    card_filter_pairAcrossCut_eq i (fun p => ¬ (p.1.val + 2 ≤ i ∧ i + 1 ≤ p.2.val ∧ τ p.1 = τ p.2) ∧
        ¬ (R (τ p.1) (τ p.2) ∨ (p.1.val + 1 = i ∧ p.2.val = i))) P₃
      (fun p : Ixh × Ixh => (p.1.val < i ∧ i ≤ p.2.val) ∧ ¬ (p.1.val + 2 ≤ i ∧ i + 1 ≤ p.2.val ∧ τ p.1 = τ p.2) ∧
        ¬ (R (τ p.1) (τ p.2) ∨ (p.1.val + 1 = i ∧ p.2.val = i))) hP₃ (fun _ => Iff.rfl)]
  exact cnt_mid h1 h2 hA R hR

theorem arith {A : Type} [AddCommGroup A] (l a b c d : ℕ) (hab : a = b + 1) (hcd : c + d = b + b) (S : A) :
    (l ^ a + l ^ b) • (l ^ a + l ^ b) • S = ((l + 1) ^ 2 : ℕ) • l ^ c • l ^ d • S := by
  rw [smul_smul, smul_smul, smul_smul, mul_assoc ((l + 1) ^ 2), ← pow_add, hcd, hab]
  congr 1; ring

end PairCountIdentities
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open NumberField
open scoped Matrix Classical
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank LocalGL₃ KLf VLf DegOne)
variable [Rank]
namespace InnerCosetSums
open ParabolicFibreCardinality SwapBlockDeterminant CommonPairsSum PairCountIdentities
variable {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E} {l : ℕ}

def exFree (τ : Ixh → Fin 3) (i : ℕ) {j : ℕ} (Z : PairAcrossCut j → Prop) : ℕ :=
  (Finset.univ.filter (fun x : PairAcrossCut j => ¬ (x.1.1.val + 2 ≤ i ∧ i + 1 ≤ x.1.2.val ∧ τ x.1.1 = τ x.1.2) ∧ ¬ Z x)).card

section
variable {A : Type} [AddCommGroup A] (hO : CellRepresentativeInParabolic) (hl : l ≠ 0) (hD : DegOne u l) {τ : Ixh → Fin 3} {i : ℕ}
  (h1 : 1 ≤ i) (h2 : i < 2 * Rank.r) (hA : AtB τ i 1 1) {F : LocalGL₃ u → A} (hF : LevInv τ F) {g : LocalGL₃ u}
  (hg : InPar τ g)
include hO hD h1 h2 hA hF hg

theorem innerU {j : ℕ} (hj1 : i ≤ j + 1) (hj2 : j ≤ i + 1) {X : LocalGL₃ u} {c₁ : CommonPair τ i → Fin l} (hX : InPar τ X)
    (hB : BlkEq τ X (upR u l hl i (extC hl τ i c₁)))
    (hd : X.val.det * (lam u l hl j).val.det = (lam u l hl i).val.det * (lam u l hl i).val.det) :
    stU u l hl τ j F (g * X) = l ^ exFree τ i (fun x : PairAcrossCut j => τ x.1.2 < τ x.1.1) •
      ∑ c₂, F (g * upR u l hl i (extC hl τ i c₁) * upR u l hl i (extC hl τ i c₂)) := by
  have hR : ∀ c, InPar τ (upR u l hl i (extC hl τ i c)) := fun c => (hO E u l hl hD τ i _).1 (isUpperAdmissible_extend hl τ i c)
  exact fam_sum hl hj1 hj2 (IsUpperAdmissible τ) (fun x => τ x.1.2 < τ x.1.1) (fun N => Iff.rfl)
    (fun x hx hz => by rw [hx.2.2] at hz; exact lt_irrefl _ hz) (fun N => F (g * X * upR u l hl j N))
    (fun c₂ => F (g * upR u l hl i (extC hl τ i c₁) * upR u l hl i (extC hl τ i c₂)))
    (fun N hN => term_eq hF hg hX ((hO E u l hl hD τ j N).1 hN) (hR c₁) (hR _) hB (blk_up hl hA hj1 hj2 N)
      (by simp only [det_upperRep]; exact hd))

theorem innerS {X : LocalGL₃ u} {c₁ : CommonPair τ i → Fin l} (hX : InPar τ X)
    (hB : BlkEq τ X (upR u l hl i (extC hl τ i c₁)))
    (hd : X.val.det * (lam u l hl i).val.det = (lam u l hl i).val.det * (lam u l hl i).val.det) :
    stS u l hl τ i F (g * X) = l ^ exFree τ i (fun x : PairAcrossCut i => τ x.1.2 < τ x.1.1 ∨ Mid x) •
      ∑ c₂, F (g * upR u l hl i (extC hl τ i c₁) * upR u l hl i (extC hl τ i c₂)) := by
  have hR : ∀ c, InPar τ (upR u l hl i (extC hl τ i c)) := fun c => (hO E u l hl hD τ i _).1 (isUpperAdmissible_extend hl τ i c)
  have hτs : τ ∘ adjacentTransposition i = τ := funext (type_adjacentTransposition h1 h2 hA)
  have hs : InPar τ (localPermutationMatrix₂ u (adjacentTransposition i)) := localPermutationMatrix_in_parabolic (type_adjacentTransposition h1 h2 hA)
  exact fam_sum hl (j := i) (by omega) (by omega) (fun N => IsUpperAdmissible (τ ∘ adjacentTransposition i) N ∧ NoMid N)
    (fun x => τ x.1.2 < τ x.1.1 ∨ Mid x)
    (fun N => by
      rw [hτs]
      exact ⟨fun h x hx => hx.elim (h.1 x) (h.2 x), fun h => ⟨fun x hx => h x (Or.inl hx), fun x hx => h x (Or.inr hx)⟩⟩)
    (fun x hx hz => hz.elim (fun hz => by rw [hx.2.2] at hz; exact lt_irrefl _ hz)
      (fun hm => by have := hx.1; unfold Mid at hm; omega))
    (fun N => F (g * X * (localPermutationMatrix₂ u (adjacentTransposition i) * upR u l hl i N * localPermutationMatrix₂ u (adjacentTransposition i))))
    (fun c₂ => F (g * upR u l hl i (extC hl τ i c₁) * upR u l hl i (extC hl τ i c₂)))
    (fun N hN => term_eq hF hg hX
      (inPar_mul (inPar_mul hs ((hO E u l hl hD τ i N).1 (by have := hN.1; rwa [hτs] at this))) hs) (hR c₁) (hR _) hB
      (blk_trans (blk_conj h1 h2 hA _) (blk_up hl hA (by omega) (by omega) N))
      (by rw [det_conj]; simp only [det_upperRep]; exact hd))

theorem innerT {X : LocalGL₃ u} {c₁ : CommonPair τ i → Fin l} (hX : InPar τ X)
    (hB : BlkEq τ X (upR u l hl i (extC hl τ i c₁)))
    (hd : X.val.det * (lam u l hl i).val.det = (lam u l hl i).val.det * (lam u l hl i).val.det) :
    stT u l hl τ i F (g * X) = (l ^ exFree τ i (fun x : PairAcrossCut i => τ x.1.2 < τ x.1.1) +
      l ^ exFree τ i (fun x : PairAcrossCut i => τ x.1.2 < τ x.1.1 ∨ Mid x)) •
      ∑ c₂, F (g * upR u l hl i (extC hl τ i c₁) * upR u l hl i (extC hl τ i c₂)) := by
  rw [stT, innerU hO hl hD h1 h2 hA hF hg (by omega) (by omega) hX hB hd,
    innerS hO hl hD h1 h2 hA hF hg hX hB hd, add_smul]

theorem idU : stT u l hl τ i (stT u l hl τ i F) g =
    ((l + 1) ^ 2 : ℕ) • stU u l hl τ (i - 1) (stU u l hl τ (i + 1) F) g := by
  have hτs : τ ∘ adjacentTransposition i = τ := funext (type_adjacentTransposition h1 h2 hA)
  have hs : InPar τ (localPermutationMatrix₂ u (adjacentTransposition i)) := localPermutationMatrix_in_parabolic (type_adjacentTransposition h1 h2 hA)
  have hL1 := fam_sum hl (τ := τ) (i := i) (j := i) (by omega) (by omega) (IsUpperAdmissible τ) (fun x => τ x.1.2 < τ x.1.1) (fun N => Iff.rfl)
    (fun x hx hz => by rw [hx.2.2] at hz; exact lt_irrefl _ hz) (fun N => stT u l hl τ i F (g * upR u l hl i N))
    (fun c₁ => (l ^ exFree τ i (fun x : PairAcrossCut i => τ x.1.2 < τ x.1.1) +
      l ^ exFree τ i (fun x : PairAcrossCut i => τ x.1.2 < τ x.1.1 ∨ Mid x)) •
      ∑ c₂, F (g * upR u l hl i (extC hl τ i c₁) * upR u l hl i (extC hl τ i c₂))) (fun N hN => innerT hO hl hD h1 h2 hA hF hg ((hO E u l hl hD τ i N).1 hN) (blk_up hl hA (by omega) (by omega) N)
      (by simp only [det_upperRep]))
  have hL2 := fam_sum hl (τ := τ) (i := i) (j := i) (by omega) (by omega) (fun N => IsUpperAdmissible (τ ∘ adjacentTransposition i) N ∧ NoMid N)
    (fun x => τ x.1.2 < τ x.1.1 ∨ Mid x)
    (fun N => by
      rw [hτs]
      exact ⟨fun h x hx => hx.elim (h.1 x) (h.2 x), fun h => ⟨fun x hx => h x (Or.inl hx), fun x hx => h x (Or.inr hx)⟩⟩)
    (fun x hx hz => hz.elim (fun hz => by rw [hx.2.2] at hz; exact lt_irrefl _ hz)
      (fun hm => by have := hx.1; unfold Mid at hm; omega))
    (fun N => stT u l hl τ i F (g * (localPermutationMatrix₂ u (adjacentTransposition i) * upR u l hl i N * localPermutationMatrix₂ u (adjacentTransposition i))))
    (fun c₁ => (l ^ exFree τ i (fun x : PairAcrossCut i => τ x.1.2 < τ x.1.1) +
      l ^ exFree τ i (fun x : PairAcrossCut i => τ x.1.2 < τ x.1.1 ∨ Mid x)) •
      ∑ c₂, F (g * upR u l hl i (extC hl τ i c₁) * upR u l hl i (extC hl τ i c₂))) (fun N hN => innerT hO hl hD h1 h2 hA hF hg
      (inPar_mul (inPar_mul hs ((hO E u l hl hD τ i N).1 (by have := hN.1; rwa [hτs] at this))) hs)
      (blk_trans (blk_conj h1 h2 hA _) (blk_up hl hA (by omega) (by omega) N))
      (by rw [det_conj]; simp only [det_upperRep]))
  have hR1 := fam_sum hl (τ := τ) (i := i) (j := i - 1) (by omega) (by omega) (IsUpperAdmissible τ) (fun x => τ x.1.2 < τ x.1.1)
    (fun N => Iff.rfl) (fun x hx hz => by rw [hx.2.2] at hz; exact lt_irrefl _ hz)
    (fun N => stU u l hl τ (i + 1) F (g * upR u l hl (i - 1) N))
    (fun c₁ => l ^ exFree τ i (fun x : PairAcrossCut (i + 1) => τ x.1.2 < τ x.1.1) •
      ∑ c₂, F (g * upR u l hl i (extC hl τ i c₁) * upR u l hl i (extC hl τ i c₂))) (fun N hN => innerU hO hl hD h1 h2 hA hF hg (j := i + 1) (by omega) (by omega)
      ((hO E u l hl hD τ (i - 1) N).1 hN) (blk_up hl hA (by omega) (by omega) N)
      (by simp only [det_upperRep]; exact det_lam u l hl h1 h2))
  show stU u l hl τ i (stT u l hl τ i F) g + stS u l hl τ i (stT u l hl τ i F) g = _
  rw [stU, stS, stU, hL1, hL2, hR1]
  simp only [← Finset.smul_sum]
  rw [← add_smul]
  exact arith l _ _ _ _ (by exact ex_mid h1 h2 hA (fun a b => b < a) (lt_irrefl 1) _ _ (fun x => Iff.rfl) (fun x => Iff.rfl))
    (by exact ex_two h1 h2 hA (fun a b => b < a) _ _ _ (fun x => Iff.rfl) (fun x => Iff.rfl) (fun x => Iff.rfl)) _

theorem innerL {j : ℕ} (hj1 : i ≤ j + 1) (hj2 : j ≤ i + 1) {X : LocalGL₃ u} {c₁ : CommonPair τ i → Fin l} (hX : InPar τ X)
    (hB : BlkEq τ X (loR u l hl i (extC hl τ i c₁)))
    (hd : X.val.det * ((lam u l hl j)⁻¹).val.det = ((lam u l hl i)⁻¹).val.det * ((lam u l hl i)⁻¹).val.det) :
    stL u l hl τ j F (g * X) = l ^ exFree τ i (fun x : PairAcrossCut j => τ x.1.1 < τ x.1.2) • ∑ c₂, F (g * loR u l hl i (extC hl τ i c₁) * loR u l hl i (extC hl τ i c₂)) := by
  have hR : ∀ c, InPar τ (loR u l hl i (extC hl τ i c)) := fun c => (hO E u l hl hD τ i _).2.1 (isLowerAdmissible_extend hl τ i c)
  exact fam_sum hl hj1 hj2 (IsLowerAdmissible τ) (fun x => τ x.1.1 < τ x.1.2) (fun N => Iff.rfl)
    (fun x hx hz => by rw [hx.2.2] at hz; exact lt_irrefl _ hz) (fun N => F (g * X * loR u l hl j N))
    (fun c₂ => F (g * loR u l hl i (extC hl τ i c₁) * loR u l hl i (extC hl τ i c₂)))
    (fun N hN => term_eq hF hg hX ((hO E u l hl hD τ j N).2.1 hN) (hR c₁) (hR _) hB (blk_lo hl hA hj1 hj2 N)
      (by simp only [det_lowerRep]; exact hd))

theorem innerK {X : LocalGL₃ u} {c₁ : CommonPair τ i → Fin l} (hX : InPar τ X)
    (hB : BlkEq τ X (loR u l hl i (extC hl τ i c₁)))
    (hd : X.val.det * ((lam u l hl i)⁻¹).val.det = ((lam u l hl i)⁻¹).val.det * ((lam u l hl i)⁻¹).val.det) :
    stK u l hl τ i F (g * X) = (l ^ exFree τ i (fun x : PairAcrossCut i => τ x.1.1 < τ x.1.2) +
      l ^ exFree τ i (fun x : PairAcrossCut i => τ x.1.1 < τ x.1.2 ∨ Mid x)) • ∑ c₂, F (g * loR u l hl i (extC hl τ i c₁) * loR u l hl i (extC hl τ i c₂)) := by
  have hR : ∀ c, InPar τ (loR u l hl i (extC hl τ i c)) := fun c => (hO E u l hl hD τ i _).2.1 (isLowerAdmissible_extend hl τ i c)
  have hτs : τ ∘ adjacentTransposition i = τ := funext (type_adjacentTransposition h1 h2 hA)
  have hs : InPar τ (localPermutationMatrix₂ u (adjacentTransposition i)) := localPermutationMatrix_in_parabolic (type_adjacentTransposition h1 h2 hA)
  rw [stK, add_smul]
  refine congrArg₂ (· + ·) ?_ ?_
  · exact fam_sum hl (j := i) (by omega) (by omega) (IsLowerAdmissible τ) (fun x => τ x.1.1 < τ x.1.2) (fun N => Iff.rfl)
      (fun x hx hz => by rw [hx.2.2] at hz; exact lt_irrefl _ hz) (fun N => F (g * X * loT u l hl i N))
      (fun c₂ => F (g * loR u l hl i (extC hl τ i c₁) * loR u l hl i (extC hl τ i c₂)))
      (fun N hN => term_eq hF hg hX (((((hO E u l hl hD τ i N).2.2.2 i h1 h2).2 hA).2 rfl).1 hN) (hR c₁) (hR _) hB
        (blockEq_parahoricLowerRep_lowerRep hl hA N) (by simp only [det_parahoricLowerRep, det_lowerRep]; exact hd))
  · exact fam_sum hl (j := i) (by omega) (by omega) (fun N => IsLowerAdmissible (τ ∘ adjacentTransposition i) N ∧ NoMid N)
      (fun x => τ x.1.1 < τ x.1.2 ∨ Mid x)
      (fun N => by
        rw [hτs]
        exact ⟨fun h x hx => hx.elim (h.1 x) (h.2 x), fun h => ⟨fun x hx => h x (Or.inl hx), fun x hx => h x (Or.inr hx)⟩⟩)
      (fun x hx hz => hz.elim (fun hz => by rw [hx.2.2] at hz; exact lt_irrefl _ hz)
        (fun hm => by have := hx.1; unfold Mid at hm; omega))
      (fun N => F (g * X * (localPermutationMatrix₂ u (adjacentTransposition i) * loR u l hl i N * localPermutationMatrix₂ u (adjacentTransposition i))))
      (fun c₂ => F (g * loR u l hl i (extC hl τ i c₁) * loR u l hl i (extC hl τ i c₂)))
      (fun N hN => term_eq hF hg hX
        (inPar_mul (inPar_mul hs ((hO E u l hl hD τ i N).2.1 (by have := hN.1; rwa [hτs] at this))) hs) (hR c₁) (hR _) hB
        (blk_trans (blk_conj h1 h2 hA _) (blk_lo hl hA (by omega) (by omega) N))
        (by rw [det_conj]; simp only [det_lowerRep]; exact hd))

theorem idK : stK u l hl τ i (stK u l hl τ i F) g =
    ((l + 1) ^ 2 : ℕ) • stL u l hl τ (i + 1) (stL u l hl τ (i - 1) F) g := by
  have hτs : τ ∘ adjacentTransposition i = τ := funext (type_adjacentTransposition h1 h2 hA)
  have hs : InPar τ (localPermutationMatrix₂ u (adjacentTransposition i)) := localPermutationMatrix_in_parabolic (type_adjacentTransposition h1 h2 hA)
  have hL1 := fam_sum hl (τ := τ) (i := i) (j := i) (by omega) (by omega) (IsLowerAdmissible τ) (fun x => τ x.1.1 < τ x.1.2)
    (fun N => Iff.rfl) (fun x hx hz => by rw [hx.2.2] at hz; exact lt_irrefl _ hz)
    (fun N => stK u l hl τ i F (g * loT u l hl i N))
    (fun c₁ => (l ^ exFree τ i (fun x : PairAcrossCut i => τ x.1.1 < τ x.1.2) +
      l ^ exFree τ i (fun x : PairAcrossCut i => τ x.1.1 < τ x.1.2 ∨ Mid x)) • ∑ c₂, F (g * loR u l hl i (extC hl τ i c₁) * loR u l hl i (extC hl τ i c₂)))
    (fun N hN => innerK hO hl hD h1 h2 hA hF hg (((((hO E u l hl hD τ i N).2.2.2 i h1 h2).2 hA).2 rfl).1 hN)
      (blockEq_parahoricLowerRep_lowerRep hl hA N) (by simp only [det_parahoricLowerRep]))
  have hL2 := fam_sum hl (τ := τ) (i := i) (j := i) (by omega) (by omega) (fun N => IsLowerAdmissible (τ ∘ adjacentTransposition i) N ∧ NoMid N)
    (fun x => τ x.1.1 < τ x.1.2 ∨ Mid x)
    (fun N => by
      rw [hτs]
      exact ⟨fun h x hx => hx.elim (h.1 x) (h.2 x), fun h => ⟨fun x hx => h x (Or.inl hx), fun x hx => h x (Or.inr hx)⟩⟩)
    (fun x hx hz => hz.elim (fun hz => by rw [hx.2.2] at hz; exact lt_irrefl _ hz)
      (fun hm => by have := hx.1; unfold Mid at hm; omega))
    (fun N => stK u l hl τ i F (g * (localPermutationMatrix₂ u (adjacentTransposition i) * loR u l hl i N * localPermutationMatrix₂ u (adjacentTransposition i))))
    (fun c₁ => (l ^ exFree τ i (fun x : PairAcrossCut i => τ x.1.1 < τ x.1.2) +
      l ^ exFree τ i (fun x : PairAcrossCut i => τ x.1.1 < τ x.1.2 ∨ Mid x)) • ∑ c₂, F (g * loR u l hl i (extC hl τ i c₁) * loR u l hl i (extC hl τ i c₂)))
    (fun N hN => innerK hO hl hD h1 h2 hA hF hg
      (inPar_mul (inPar_mul hs ((hO E u l hl hD τ i N).2.1 (by have := hN.1; rwa [hτs] at this))) hs)
      (blk_trans (blk_conj h1 h2 hA _) (blk_lo hl hA (by omega) (by omega) N))
      (by rw [det_conj]; simp only [det_lowerRep]))
  have hR1 := fam_sum hl (τ := τ) (i := i) (j := i + 1) (by omega) (by omega) (IsLowerAdmissible τ) (fun x => τ x.1.1 < τ x.1.2)
    (fun N => Iff.rfl) (fun x hx hz => by rw [hx.2.2] at hz; exact lt_irrefl _ hz)
    (fun N => stL u l hl τ (i - 1) F (g * loR u l hl (i + 1) N))
    (fun c₁ => l ^ exFree τ i (fun x : PairAcrossCut (i - 1) => τ x.1.1 < τ x.1.2) • ∑ c₂, F (g * loR u l hl i (extC hl τ i c₁) * loR u l hl i (extC hl τ i c₂)))
    (fun N hN => innerL hO hl hD h1 h2 hA hF hg (j := i - 1) (by omega) (by omega)
      ((hO E u l hl hD τ (i + 1) N).2.1 hN) (blk_lo hl hA (by omega) (by omega) N)
      (by simp only [det_lowerRep]; exact det_lam_inv u l hl h1 h2))
  rw [stK, stL, hL1, hL2, hR1]
  simp only [← Finset.smul_sum]
  rw [← add_smul]
  exact arith l _ _ _ _ (by exact ex_mid h1 h2 hA (fun a b => a < b) (lt_irrefl 1) _ _ (fun x => Iff.rfl) (fun x => Iff.rfl))
    (by rw [add_comm]; exact ex_two h1 h2 hA (fun a b => a < b) _ _ _ (fun x => Iff.rfl) (fun x => Iff.rfl) (fun x => Iff.rfl)) _

end
end InnerCosetSums

theorem cntZ (hJ : JumpNormalFormRotation) (hO : CellRepresentativeInParabolic) : SupersingularLocusCount := by
  intro E _ _ u l hl hD τ i h1 h2 hA _ A _ F hF g hg
  exact ⟨InnerCosetSums.idU hO hl hD h1 h2 hA hF hg, InnerCosetSums.idK hO hl hD h1 h2 hA hF hg⟩

end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open scoped Classical
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
namespace SwappableBlockExistence
open CellDegreeInequality
variable [Rank] {ι : Type} [Fintype ι] [DecidableEq ι]
theorem ex_zero (d : InnerVertexIndex ι → ℕ) (a : ι) : extendedDegree d a 0 = 0 := by simp [extendedDegree]
theorem ex_top (d : InnerVertexIndex ι → ℕ) (a : ι) : extendedDegree d a (2 * Rank.r) = Rank.r := by
  have := Rank.pos; simp [extendedDegree]; omega
theorem ex_dMin (a : ι) (k : ℕ) (hk : k ≤ 2 * Rank.r) : extendedDegree (dMin ι) a k = k - Rank.r := by
  have := Rank.pos; unfold extendedDegree dMin; split_ifs <;> simp_all <;> omega
theorem ex_le_add {d : InnerVertexIndex ι → ℕ} (hd : d ∈ cells ι) (a : ι) (k n : ℕ) (h : k + n ≤ 2 * Rank.r) :
    extendedDegree d a k ≤ extendedDegree d a (k + n) ∧ extendedDegree d a (k + n) ≤ extendedDegree d a k + n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := ih (by omega)
    have := steps_of_mem hd a (k + n) (by omega)
    rw [← add_assoc]; omega
theorem ex_bump_other (d : InnerVertexIndex ι → ℕ) (i : InnerVertexIndex ι) (a : ι) (ha : a ≠ i.1) (k : ℕ) : extendedDegree (bump d i) a k = extendedDegree d a k := by
  unfold extendedDegree bump
  split_ifs with h1 h2 <;> try rfl
  exact absurd (congrArg Prod.fst h2) ha
theorem eq_dMin {d : InnerVertexIndex ι → ℕ} (hd : d ∈ cells ι)
    (H : ∀ a, ∀ k, k + 1 < 2 * Rank.r → ¬ (extendedDegree d a (k + 1) = extendedDegree d a k + 1 ∧ extendedDegree d a (k + 2) = extendedDegree d a (k + 1))) :
    d = dMin ι := by
  funext j
  rw [← ex_mid d j, ← ex_mid (dMin ι) j, ex_dMin _ _ (by omega)]
  set a := j.1
  have R : ∀ k, k < 2 * Rank.r → 1 ≤ extendedDegree d a k → extendedDegree d a (k + 1) = extendedDegree d a k + 1 := by
    intro k
    induction k with
    | zero => intro _ h; rw [ex_zero] at h; omega
    | succ k ih =>
      intro hk h1
      have s0 := steps_of_mem hd a k (by omega)
      have e1 : extendedDegree d a (k + 1) = extendedDegree d a k + 1 := by
        by_cases h : 1 ≤ extendedDegree d a k
        · exact ih (by omega) h
        · omega
      have s1 := steps_of_mem hd a (k + 1) hk
      have := H a k hk
      simp only [show k + 1 + 1 = k + 2 by omega] at s1 ⊢
      omega
  have P : ∀ k, 1 ≤ extendedDegree d a k → ∀ n, k + n ≤ 2 * Rank.r → extendedDegree d a (k + n) = extendedDegree d a k + n := by
    intro k hk n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro h
      have := ih (by omega)
      rw [← add_assoc, R (k + n) (by omega) (by omega)]; omega
  have k0 := j.2.isLt
  have lo := ex_le_add hd a (j.2.val + 1) (2 * Rank.r - (j.2.val + 1)) (by omega)
  rw [show j.2.val + 1 + (2 * Rank.r - (j.2.val + 1)) = 2 * Rank.r by omega, ex_top] at lo
  by_cases h1 : 1 ≤ extendedDegree d a (j.2.val + 1)
  · have := P _ h1 (2 * Rank.r - (j.2.val + 1)) (by omega)
    rw [show j.2.val + 1 + (2 * Rank.r - (j.2.val + 1)) = 2 * Rank.r by omega, ex_top] at this
    omega
  · omega
theorem exists_eq_bump_of_ne_min : ∀ d' ∈ cells ι, d' ≠ dMin ι → ∃ d i, Swb d i ∧ d' = bump d i := by
  intro d' hd' hne
  by_contra hc
  apply hne
  refine eq_dMin hd' fun a k hk ⟨e1, e2⟩ => hc ?_
  let i : InnerVertexIndex ι := (a, ⟨k, by omega⟩)
  let d : InnerVertexIndex ι → ℕ := fun j => if j = i then d' j - 1 else d' j
  have hdi : d' i = extendedDegree d' a k + 1 := by rw [← e1, ← ex_mid d' i]
  have hb : d' = bump d i := by
    funext j; unfold bump; by_cases h : j = i
    · subst h; simp [d]; omega
    · simp [d, h]
  refine ⟨d, i, ⟨?_, hb ▸ hd'⟩, hb⟩
  refine mem_of_steps d fun a' k' hk' => ?_
  have st := steps_of_mem hd' a' k' hk'
  by_cases ha : a' = a
  · subst ha
    have q : ∀ k'', k'' ≠ k + 1 → extendedDegree d a' k'' = extendedDegree d' a' k'' := fun k'' h => by
      rw [hb, ex_bump_ne d i k'' h]
    have q1 : extendedDegree d a' (k + 1) + 1 = extendedDegree d' a' (k + 1) := by
      rw [hb, ex_bump_at d i]
    by_cases h1 : k' = k
    · subst h1; rw [q k' (by omega)]; omega
    by_cases h2 : k' = k + 1
    · subst h2; rw [q (k + 1 + 1) (by omega)]; simp only [show k + 1 + 1 = k + 2 by omega] at *; omega
    · rw [q k' h2, q (k' + 1) (by omega)]; exact st
  · rw [hb, ex_bump_other d i a' ha, ex_bump_other d i a' ha] at st; exact st

theorem exists_word_of_swappable : ∀ d i, Swb d i → ∃ I : ι → Finset Ixh, (∀ a, (I a).card = Rank.r) ∧ d = cellDegreeVector I ∧
    AtB (tyW (I i.1)) (i.2.val + 1) 2 0 ∧
    bump d i = cellDegreeVector (Function.update I i.1 ((I i.1).map (adjacentTransposition (i.2.val + 1)).toEmbedding)) ∧
    tyW ((I i.1).map (adjacentTransposition (i.2.val + 1)).toEmbedding) = tyW (I i.1) ∘ adjacentTransposition (i.2.val + 1) := by
  intro d i hs
  obtain ⟨I, hI, rfl⟩ := Finset.mem_image.1 hs.1
  have hI' : ∀ a, (I a).card = Rank.r := by simpa using hI
  have hm : i.2.val + 1 < 2 * Rank.r := by have := i.2.isLt; omega
  set mB : Ixh := ⟨i.2.val, by omega⟩
  set mB1 : Ixh := ⟨i.2.val + 1, hm⟩
  have g := extendedDegree_succ_eq_of_swb hs
  rw [extendedDegree_cellDegreeVector I hI' _ _ (by omega), extendedDegree_cellDegreeVector I hI' _ _ (by omega), extendedDegree_cellDegreeVector I hI' _ _ (by omega)] at g
  have c1 : ((I i.1).filter fun b => b.val < i.2.val + 1).card = ((I i.1).filter fun b => b.val < i.2.val).card + if mB ∈ (I i.1) then 1 else 0 := by
    rw [card_eq_sumBelow, card_eq_sumBelow, sumBelow_succ _ i.2.val (by omega)]
  have c2 : ((I i.1).filter fun b => b.val < i.2.val + 1 + 1).card = ((I i.1).filter fun b => b.val < i.2.val + 1).card + if mB1 ∈ (I i.1) then 1 else 0 := by
    rw [card_eq_sumBelow, card_eq_sumBelow, sumBelow_succ _ (i.2.val + 1) hm]
  simp only [show i.2.val + 1 + 1 = i.2.val + 2 by omega] at c2
  have hmS : mB ∉ (I i.1) := fun h => by rw [if_pos h] at c1; omega
  have hm1S : mB1 ∈ (I i.1) := by by_contra h; rw [if_neg h] at c2; omega
  have hσ : adjacentTransposition (i.2.val + 1) = Equiv.swap mB mB1 := by
    unfold adjacentTransposition; rw [dif_pos ⟨by omega, hm⟩]; congr 1
  have nB : mB ≠ mB1 := by simp [mB, mB1, Fin.ext_iff]
  have sv : ∀ b : Ixh, (Equiv.swap mB mB1 b).val = if b = mB then i.2.val + 1 else if b = mB1 then i.2.val else b.val := by
    intro b; rw [Equiv.swap_apply_def]; split_ifs <;> rfl
  refine ⟨I, hI', rfl, ?_, ?_, ?_⟩
  · intro b
    constructor
    · intro hb
      have : b = mB := Fin.ext (by show b.val = i.2.val; omega)
      rw [this]; simp [tyW, hmS]
    · intro hb
      have : b = mB1 := Fin.ext (by show b.val = i.2.val + 1; omega)
      rw [this]; simp [tyW, hm1S]
  · funext j
    unfold bump cellDegreeVector
    rw [Function.update_apply]
    by_cases hj : j.1 = i.1
    · rw [if_pos hj, Finset.filter_map, Finset.card_map, hσ, hj]
      by_cases hji : j = i
      · rw [if_pos hji]
        have ej : j.2.val = i.2.val := by rw [hji]
        rw [ej]
        have : ((I i.1).filter ((fun b : Ixh => b.val < i.2.val + 1) ∘ (Equiv.swap mB mB1).toEmbedding)) =
            insert mB1 ((I i.1).filter fun b => b.val < i.2.val + 1) := by
          ext b
          simp only [Finset.mem_filter, Finset.mem_insert, Function.comp, Equiv.coe_toEmbedding, sv]
          by_cases h1 : b = mB
          · subst h1; simp [hmS, nB]
          by_cases h2 : b = mB1
          · subst h2; simp [hm1S, nB.symm, mB1]
          simp only [h1, h2, if_false, false_or]
        rw [this, Finset.card_insert_of_notMem (by simp [mB1])]
      · rw [if_neg hji, add_zero]
        have ej : j.2.val ≠ i.2.val := fun e => hji (Prod.ext hj (Fin.ext e))
        congr 1
        refine Finset.filter_congr fun b hb => ?_
        simp only [Function.comp, Equiv.coe_toEmbedding, sv]
        have : b ≠ mB := fun e => hmS (e ▸ hb)
        split_ifs with h1 h2
        · exact absurd h1 this
        · subst h2; simp [mB1]; omega
        · rfl
    · rw [if_neg hj, if_neg (fun e => hj (by rw [e])), add_zero]
  · funext b
    simp only [Function.comp, tyW]
    simp only [hσ, Finset.mem_map_equiv, Equiv.symm_swap]
end SwappableBlockExistence
variable [Rank]
open CellDegreeInequality JumpCountPattern SwappableBlockExistence in
theorem wordF (hJ : JumpNormalFormRotation) : WordsAndTubes := by
  intro E _ _ ι _ _ v l T
  exact ⟨stI_injective, card_cells, sum_cells, dMin_mem, dMax_mem, exists_eq_bump_of_ne_min, exists_word_of_swappable, fun p d H => mem_cells_of_round_dg T p d H,
    fun p j => dMin_le_dg T p j, fun p d i hs => dg_bounds_of_swb T p d i hs,
    fun p I hI => ⟨degree_eq_cell_iff_pattern T p I hI, eq_and_block_of_degree_eq_cell T hJ p I hI, degree_pattern_off_block T hJ p I hI⟩⟩
end UnitaryVanishing
end
end
section
namespace UnitaryVanishing.HDone
open IwahoriModel (Rank)
variable [Rank]
theorem uOperatorsCommute_holds : UOperatorsCommute := UnitaryVanishing.uOperatorsCommute_of_cosets cosU (cosT cosU)
theorem jumpNormalFormRotation_holds : JumpNormalFormRotation := UnitaryVanishing.jumpNormalFormRotation_of_cosets cosU
theorem cellRepresentativeInParabolic_holds : CellRepresentativeInParabolic := UnitaryVanishing.cellRepresentativeInParabolic_of cosU jumpNormalFormRotation_holds
theorem hecke_coset_statements_hold : LocalHeckeResults := ⟨cosU, cosT cosU, uOperatorsCommute_holds, jumpNormalFormRotation_holds, cellRepresentativeInParabolic_holds, latticeInvariantsDependOnLevi_of jumpNormalFormRotation_holds, cntZ jumpNormalFormRotation_holds cellRepresentativeInParabolic_holds, cntO' cosU jumpNormalFormRotation_holds cellRepresentativeInParabolic_holds⟩
theorem liftK : SameFlagsDifferByLevel := UnitaryVanishing.liftK cosU jumpNormalFormRotation_holds
theorem wordF : WordsAndTubes := UnitaryVanishing.wordF jumpNormalFormRotation_holds
theorem restAll : RestAll := restAll_of wordF (reducedCountsExist_of_cosU cosU) (hecke_correspondences_commute cosU uOperatorsCommute_holds) (cellG hecke_coset_statements_hold wordF)
  (countsOnZ_of_hk_wordF_rhoF hecke_coset_statements_hold wordF (reducedCountsExist_of_cosU cosU)) (ordG hecke_coset_statements_hold wordF (reducedCountsExist_of_cosU cosU)) algG
theorem rotationChainOfWords_holds : RotationChainOfWords := rotationChainOfWords_of hecke_coset_statements_hold wordF
end UnitaryVanishing.HDone
end
