import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriLevel.TwistedReductionFrobenius
import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitarySimilitude.SubspaceProjections
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
variable [Rank]
namespace NonPolarizableAndCovers.AbstractCosetCounting
open UnitarySimilitudeShimura IwahoriModel IwahoriModel.IwahoriLevelModel₂ IwahoriModel.IwahoriDoubleCosetMatrices
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I} {K : Subgroup (UnitarySimilitudeGroupType B C)}
  {w : Pl k} {ψ : Spl B N w} {M : Model T E₀ K ψ}

theorem absCt : AbstractCosetCount := by
  intro Γ _ H P s₁ s₀ h hP hh ha hb
  have key : ∀ x ∈ P, ∀ x' ∈ P, ((h * x * s₁ : Γ) : Γ ⧸ H) = ↑(h * x' * s₁) →
      ((h * x * s₀ : Γ) : Γ ⧸ H) = ↑(h * x' * s₀) := by
    intro x hx x' hx' e
    rw [QuotientGroup.eq] at e ⊢
    have e1 : (h * x * s₁)⁻¹ * (h * x' * s₁) = s₁⁻¹ * (x⁻¹ * x') * s₁ := by group
    have e2 : (h * x * s₀)⁻¹ * (h * x' * s₀) = s₀⁻¹ * (x⁻¹ * x') * s₀ := by group
    rw [e2]; rw [e1] at e
    exact hb _ (P.mul_mem (P.inv_mem hx) hx') e
  have mem : ∀ δ : Γ ⧸ H, δ.out ∈ IwahoriDoubleCosetMatrices.doubleCosetSet H s₁ ↔ ∃ x ∈ P, δ = ↑(h * x * s₁) := by
    intro δ
    constructor
    · rintro ⟨h₁, m1, h₂, m2, e⟩
      have hx := ha (h⁻¹ * h₁) (H.mul_mem (H.inv_mem hh) m1)
      obtain ⟨x, hx, hx2⟩ := hx
      refine ⟨x, hx, ?_⟩
      rw [← QuotientGroup.out_eq' δ, QuotientGroup.eq, e]
      have e2 : (h₁ * s₁ * h₂)⁻¹ * (h * x * s₁) = h₂⁻¹ * (s₁⁻¹ * ((h⁻¹ * h₁)⁻¹ * x) * s₁) := by group
      rw [e2]; exact H.mul_mem (H.inv_mem m2) hx2
    · rintro ⟨x, hx, e⟩
      have e1 : ((h * x * s₁ : Γ) : Γ ⧸ H) = ↑δ.out := by rw [QuotientGroup.out_eq', e]
      rw [QuotientGroup.eq] at e1
      exact ⟨h * x, H.mul_mem hh (hP hx), _, e1, by group⟩
  let φ : Γ ⧸ H → Γ ⧸ H := fun δ =>
    if hδ : ∃ x ∈ P, δ = ↑(h * x * s₁) then ((h * hδ.choose * s₀ : Γ) : Γ ⧸ H) else δ
  have hφ : ∀ x ∈ P, φ ↑(h * x * s₁) = ↑(h * x * s₀) := by
    intro x hx
    have hδ : ∃ x' ∈ P, ((h * x * s₁ : Γ) : Γ ⧸ H) = ↑(h * x' * s₁) := ⟨x, hx, rfl⟩
    show dite _ _ _ = _
    rw [dif_pos hδ]
    exact (key x hx _ hδ.choose_spec.1 hδ.choose_spec.2).symm
  refine ⟨φ, fun δ hδ => ?_, fun x₁ hx₁ => ?_⟩
  · have hx := (mem δ).1 hδ
    obtain ⟨x, hx, e⟩ := hx
    exact ⟨x, hx, e, by rw [e, hφ x hx]⟩
  · rw [← Set.ncard_image_of_injective {δ : Γ ⧸ H | ∃ x ∈ P, s₀⁻¹ * x * s₀ ∈ H ∧ δ = ↑(x * s₁)}
      (MulAction.injective (β := Γ ⧸ H) (h * x₁))]
    congr 1
    ext δ
    simp only [Set.mem_setOf_eq, Set.mem_image, mem]
    constructor
    · rintro ⟨⟨x, hx, e⟩, e2⟩
      rw [e, hφ x hx, eq_comm, QuotientGroup.eq] at e2
      refine ⟨↑(x₁⁻¹ * x * s₁), ⟨x₁⁻¹ * x, P.mul_mem (P.inv_mem hx₁) hx, ?_, rfl⟩, ?_⟩
      · have e3 : s₀⁻¹ * (x₁⁻¹ * x) * s₀ = (h * x₁ * s₀)⁻¹ * (h * x * s₀) := by group
        rw [e3]; exact e2
      · rw [e, MulAction.Quotient.smul_coe, smul_eq_mul]; congr 1; group
    · rintro ⟨δ', ⟨x, hx, hx0, e'⟩, e⟩
      have e3 : δ = ↑(h * (x₁ * x) * s₁) := by
        rw [← e, e', MulAction.Quotient.smul_coe, smul_eq_mul]; congr 1; group
      refine ⟨⟨x₁ * x, P.mul_mem hx₁ hx, e3⟩, ?_⟩
      rw [e3, hφ _ (P.mul_mem hx₁ hx), eq_comm, QuotientGroup.eq]
      have e4 : (h * x₁ * s₀)⁻¹ * (h * (x₁ * x) * s₀) = s₀⁻¹ * x * s₀ := by group
      rw [e4]; exact hx0

end NonPolarizableAndCovers.AbstractCosetCounting
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
variable [Rank]
namespace NonPolarizableAndCovers.AbstractCosetCounting
open UnitarySimilitudeShimura IwahoriModel IwahoriModel.IwahoriLevelModel₂ IwahoriModel.IwahoriDoubleCosetMatrices
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I} {K : Subgroup (UnitarySimilitudeGroupType B C)}
  {w : Pl k} {ψ : Spl B N w} {M : Model T E₀ K ψ}
variable {KI : Subgroup (UnitarySimilitudeGroupType B C)}

theorem lt_one_iff (a : Ew k w) : Valued.v a < 1 ↔ Valued.v a ≤ WithZero.exp (-1 : ℤ) := by
  rcases eq_or_ne (Valued.v a) 0 with h | h
  · rw [h]; simp
  · rw [← WithZero.exp_log h, ← WithZero.exp_zero, WithZero.exp_lt_exp, WithZero.exp_le_exp]; omega

theorem div_iff {ϖ : Ew k w} (hv : Valued.v ϖ = WithZero.exp (-1 : ℤ)) (a : Ew k w) :
    Valued.v (a * ϖ⁻¹) ≤ 1 ↔ Valued.v a < 1 := by
  rw [lt_one_iff, map_mul, map_inv₀, hv, mul_inv_le_iff₀ WithZero.exp_pos, one_mul]

theorem uni_ne {ϖ : Ew k w} (hv : Valued.v ϖ = WithZero.exp (-1 : ℤ)) : ϖ ≠ 0 :=
  fun h => by rw [h, map_zero] at hv; exact WithZero.exp_ne_zero hv.symm

theorem cw_inv_eq_of_mul_eq_one {x : UnitarySimilitudeGroupType B C} {Y : Matrix (Fin N) (Fin N) (Ew k w)} (h : cw ψ x * Y = 1) : cw ψ x⁻¹ = Y := by
  calc cw ψ x⁻¹ = cw ψ x⁻¹ * (cw ψ x * Y) := by rw [h, mul_one]
    _ = Y := by rw [← mul_assoc, IntegralBaseValuation.localComponent_inv_mul, one_mul]

def UpperBlockNonunit (j : ℕ) (X : Matrix (Fin N) (Fin N) (Ew k w)) : Prop :=
  ∀ r s : Fin N, r.val < j → j ≤ s.val → Valued.v (X r s) < 1

theorem lam_inv {ϖ : Ew k w} (h0 : ϖ ≠ 0) {j : ℕ} {l : UnitarySimilitudeGroupType B C} (hl : cw ψ l = diagonal (cocharacterDiagEntry ϖ j)) :
    cw ψ l⁻¹ = diagonal (cocharacterDiagEntry ϖ⁻¹ j) := cw_inv_eq_of_mul_eq_one (by rw [hl]; exact diagonal_cocharacterDiagEntry_mul_inv ϖ h0 j)

theorem lamIff (cj : CjK E₀ K ψ) (hK : GoodAt E₀ K ψ) (hI : IsIwahoriSubgroup K KI ψ) {ϖ : Ew k w}
    (hv : Valued.v ϖ = WithZero.exp (-1 : ℤ)) {j : ℕ} {l : UnitarySimilitudeGroupType B C} (hw : AtW w l)
    (hl : cw ψ l = diagonal (cocharacterDiagEntry ϖ j)) {x : UnitarySimilitudeGroupType B C} (hx : x ∈ KI) : l⁻¹ * x * l ∈ KI ↔ UpperBlockNonunit j (cw ψ x) := by
  have h0 := uni_ne hv
  have hx' := (hI x).1 hx
  have xi := hK.1 x hx'.1
  have hv1 : Valued.v ϖ < 1 := by rw [lt_one_iff, hv]
  have ent : ∀ r s, cw ψ (l⁻¹ * x * l) r s = cocharacterDiagEntry ϖ⁻¹ j r * cw ψ x r s * cocharacterDiagEntry ϖ j s := by
    intro r s
    rw [IntegralBaseValuation.localComponent_mul, IntegralBaseValuation.localComponent_mul, lam_inv h0 hl, hl, mul_diagonal, diagonal_mul]
  constructor
  · intro h r s hr hs
    have h1 := hK.1 _ ((hI _).1 h).1 r s
    rw [ent, cocharacterDiagEntry, cocharacterDiagEntry, if_pos hr, if_neg (not_lt.2 hs), one_mul] at h1
    exact (div_iff hv _).1 h1
  · intro hb
    have low : ∀ r s : Fin N, s < r → Valued.v (cw ψ (l⁻¹ * x * l) r s) < 1 := by
      intro r s hsr
      have h2 := hx'.2 r s hsr
      have h3 : s.val < r.val := hsr
      rw [ent, cocharacterDiagEntry, cocharacterDiagEntry]
      split_ifs with a b b
      · simpa using h2
      · omega
      · rw [inv_inv, mul_one, map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' hv1.le) h2
      · rw [mul_right_comm, inv_mul_cancel₀ (inv_ne_zero h0), one_mul]; exact h2
    refine (hI _).2 ⟨cj hK l x hw hx'.1 fun r s => ?_, low⟩
    rw [ent, cocharacterDiagEntry, cocharacterDiagEntry]
    split_ifs with a b b
    · simpa using xi r s
    · rw [one_mul]; exact (div_iff hv _).2 (hb r s a (not_lt.1 b))
    · rw [inv_inv, mul_one, map_mul]; exact mul_le_one' hv1.le (xi r s)
    · rw [mul_right_comm, inv_mul_cancel₀ (inv_ne_zero h0), one_mul]; exact xi r s

theorem one_le' (r s : Fin N) : Valued.v ((1 : Matrix (Fin N) (Fin N) (Ew k w)) r s) ≤ 1 := by
  rw [one_apply]; split_ifs <;> simp

theorem unipEx (hK : GoodAt E₀ K ψ) (hI : IsIwahoriSubgroup K KI ψ) (hC : LocalComponentSurjective C ψ) (E : Matrix (Fin N) (Fin N) (Ew k w))
    (hE : E * E = 0) (ei : ∀ r s, Valued.v (E r s) ≤ 1) (el : ∀ r s : Fin N, s < r → Valued.v (E r s) < 1) :
    ∃ g ∈ KI, cw ψ g = 1 + E ∧ cw ψ g⁻¹ = 1 - E := by
  have e1 : (1 + E) * (1 - E) = 1 := by rw [mul_sub, add_mul, add_mul, hE]; simp
  have e2 : (1 - E) * (1 + E) = 1 := by rw [sub_mul, mul_add, mul_add, hE]; simp
  have h := hC ⟨1 + E, 1 - E, e1, e2⟩
  obtain ⟨g, hw, hg⟩ := h
  have hg' : cw ψ g = 1 + E := hg
  have hi : cw ψ g⁻¹ = 1 - E := cw_inv_eq_of_mul_eq_one (by rw [hg', e1])
  refine ⟨g, (hI g).2 ⟨hK.2.1 g hw (fun r s => ?_) (fun r s => ?_), fun r s hsr => ?_⟩, hg', hi⟩
  · rw [hg', Matrix.add_apply]; exact Valuation.map_add_le _ (one_le' r s) (ei r s)
  · rw [hi, Matrix.sub_apply]; exact Valuation.map_sub_le _ (one_le' r s) (ei r s)
  · rw [hg', Matrix.add_apply, one_apply_ne (ne_of_gt hsr), zero_add]; exact el r s hsr

theorem colEx (hK : GoodAt E₀ K ψ) (hI : IsIwahoriSubgroup K KI ψ) (hC : LocalComponentSurjective C ψ) {i : Fin N} {a : Fin N → Ew k w}
    (hi : ∀ l, Valued.v (a l) ≤ 1) (h1 : a i = 1) (hl : ∀ l : Fin N, i < l → Valued.v (a l) < 1) :
    ∃ g ∈ KI, cw ψ g *ᵥ Pi.single i 1 = a ∧ ∀ r s, r ≠ s → cw ψ g r s = if s = i then a r else 0 := by
  have h := unipEx hK hI hC (Matrix.of fun r s => if s = i ∧ r ≠ i then a r else 0) (by
      refine Matrix.ext fun r s => ?_
      simp only [mul_apply, of_apply, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun m _ => ?_
      by_cases hm : m = i <;> simp [hm])
    (fun r s => by rw [of_apply]; split_ifs; exacts [hi r, by simp])
    (fun r s hsr => by rw [of_apply]; split_ifs with h; exacts [hl r (h.1 ▸ hsr), by simp])
  obtain ⟨g, hg, e, -⟩ := h
  refine ⟨g, hg, ?_, fun r s hrs => ?_⟩
  · funext r
    rw [mulVec_single_one, e]
    by_cases hr : r = i
    · subst hr; simp [h1]
    · simp [hr]
  · rw [e, Matrix.add_apply, one_apply_ne hrs, zero_add, of_apply]
    by_cases hs : s = i
    · subst hs; simp [hrs]
    · simp [hs]

variable (ψ KI) in
def coordinateLineStabilizer (i : Fin N) : Subgroup (UnitarySimilitudeGroupType B C) where
  carrier := {x | x ∈ KI ∧ ∃ s : Ew k w, s ≠ 0 ∧ cw ψ x *ᵥ Pi.single i 1 = s • Pi.single i 1}
  one_mem' := ⟨KI.one_mem, 1, one_ne_zero, by rw [IntegralBaseValuation.localComponent_one, one_mulVec, one_smul]⟩
  mul_mem' := by
    rintro a b ⟨ha, s, hs, e⟩ ⟨hb, t, ht, f⟩
    exact ⟨KI.mul_mem ha hb, t * s, mul_ne_zero ht hs, by
      rw [IntegralBaseValuation.localComponent_mul, ← mulVec_mulVec, f, mulVec_smul, e, smul_smul]⟩
  inv_mem' := by
    rintro a ⟨ha, s, hs, e⟩
    refine ⟨KI.inv_mem ha, s⁻¹, inv_ne_zero hs, ?_⟩
    have h := congrArg (fun z => s⁻¹ • (cw ψ a⁻¹ *ᵥ z)) e
    simp only [mulVec_mulVec, IntegralBaseValuation.localComponent_inv_mul, one_mulVec, mulVec_smul, smul_smul, inv_mul_cancel₀ hs, one_smul] at h
    exact h.symm

theorem par_col {i : Fin N} {x : UnitarySimilitudeGroupType B C} (hx : x ∈ coordinateLineStabilizer ψ KI i) {r : Fin N} (hr : r ≠ i) : cw ψ x r i = 0 := by
  obtain ⟨-, s, -, e⟩ := hx
  have h := congrFun e r
  rw [mulVec_single_one] at h
  simpa [hr] using h

theorem par_diag (hK : GoodAt E₀ K ψ) (hI : IsIwahoriSubgroup K KI ψ) {i : Fin N} {x : UnitarySimilitudeGroupType B C} (hx : x ∈ coordinateLineStabilizer ψ KI i) :
    Valued.v (cw ψ x i i) = 1 := by
  have hx' := (coordinateLineStabilizer ψ KI i).inv_mem hx
  have h := congrFun (congrFun (IntegralBaseValuation.localComponent_inv_mul (ψ := ψ) x) i) i
  rw [mul_apply, Finset.sum_eq_single i (fun m _ hm => by rw [par_col hx hm, mul_zero]) (by simp), one_apply_eq] at h
  have h2 := congrArg Valued.v h
  rw [map_mul, map_one] at h2
  refine le_antisymm (hK.1 x ((hI x).1 hx.1).1 i i) (not_lt.1 fun hlt => ?_)
  have h3 := lt_of_le_of_lt (mul_le_of_le_one_left' (hK.1 _ ((hI _).1 hx'.1).1 i i)) hlt
  rw [h2] at h3; exact lt_irrefl _ h3

theorem adjEx (hK : GoodAt E₀ K ψ) (hI : IsIwahoriSubgroup K KI ψ) (hC : LocalComponentSurjective C ψ) (i : Fin N) {y : UnitarySimilitudeGroupType B C} (hy : y ∈ KI) :
    ∃ g ∈ KI, y * g ∈ coordinateLineStabilizer ψ KI i ∧ ∃ s : Ew k w, s ≠ 0 ∧ (s • (cw ψ y⁻¹ *ᵥ Pi.single i 1)) i = 1 ∧
      ∀ r t, r ≠ t → cw ψ g r t = if t = i then (s • (cw ψ y⁻¹ *ᵥ Pi.single i 1)) r else 0 := by
  have hp : FrobeniusReducedCount.HasLastUnitCoordAt i (Pi.single i (1 : Ew k w)) := by
    refine ⟨1, one_ne_zero, fun l => ?_, by simp, fun l hl => ?_⟩
    · by_cases h : l = i
      · subst h; simp
      · simp [h]
    · simp [ne_of_gt hl]
  have h := FrobeniusReducedCount.hasLastUnitCoordAt_mulVec_of_iwahori hK hI (KI.inv_mem hy) hp
  obtain ⟨s, hs, a1, a2, a3⟩ := h
  have h := colEx hK hI hC a1 a2 a3
  obtain ⟨g, hg, e, f⟩ := h
  refine ⟨g, hg, ⟨KI.mul_mem hy hg, s, hs, ?_⟩, s, hs, a2, f⟩
  rw [IntegralBaseValuation.localComponent_mul, ← mulVec_mulVec, e, mulVec_smul, mulVec_mulVec, DegreeCellExistence.localComponent_mul_inv, one_mulVec]

end NonPolarizableAndCovers.AbstractCosetCounting
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
variable [Rank]
namespace NonPolarizableAndCovers.AbstractCosetCounting
open UnitarySimilitudeShimura IwahoriModel IwahoriModel.IwahoriLevelModel₂ IwahoriModel.IwahoriDoubleCosetMatrices
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I} {K : Subgroup (UnitarySimilitudeGroupType B C)}
  {w : Pl k} {ψ : Spl B N w} {M : Model T E₀ K ψ}
variable {KI : Subgroup (UnitarySimilitudeGroupType B C)}

theorem repEx : ∃ ρ : CC.kw w → Ew k w, (∀ a, Valued.v (ρ a) ≤ 1) ∧
    (∀ z, Valued.v z ≤ 1 → ∃ a, Valued.v (z - ρ a) < 1) ∧ ∀ a b, Valued.v (ρ a - ρ b) < 1 → a = b := by
  choose y hy using fun a : CC.kw w => IsLocalRing.residue_surjective a
  refine ⟨fun a => CC.co w (y a), fun a => CC.int_co _, fun z hz => ?_, fun a b h => ?_⟩
  · refine ⟨IsLocalRing.residue _ (⟨z, CC.mem_adicCompletionIntegers_iff_valuation_le_one.2 hz⟩ : CC.LocalIntegerRing w), ?_⟩
    have h := (CC.res_zero_iff ((⟨z, CC.mem_adicCompletionIntegers_iff_valuation_le_one.2 hz⟩ : CC.LocalIntegerRing w) -
      y (IsLocalRing.residue _ (⟨z, CC.mem_adicCompletionIntegers_iff_valuation_le_one.2 hz⟩ : CC.LocalIntegerRing w)))).1 (by rw [map_sub, hy, sub_self])
    rw [map_sub] at h
    exact h
  · have h2 := (CC.res_zero_iff (y a - y b)).2 (by rw [map_sub]; exact h)
    rwa [map_sub, hy, hy, sub_eq_zero] at h2

def singleRowMatrix (i : Fin N) (e : Fin N → Ew k w) : Matrix (Fin N) (Fin N) (Ew k w) :=
  Matrix.of fun r s => if r = i then e s else 0

theorem mul_one_add_singleRowMatrix_apply (Y : Matrix (Fin N) (Fin N) (Ew k w)) (i : Fin N) (e : Fin N → Ew k w) (r s : Fin N) :
    (Y * (1 + singleRowMatrix i e)) r s = Y r s + Y r i * e s := by
  rw [mul_add, mul_one, Matrix.add_apply, mul_apply]
  congr 1
  rw [Finset.sum_eq_single i (fun m _ hm => by simp [singleRowMatrix, hm]) (by simp)]
  simp [singleRowMatrix]

theorem rowEx (hK : GoodAt E₀ K ψ) (hI : IsIwahoriSubgroup K KI ψ) (hC : LocalComponentSurjective C ψ) (i : Fin N) (e : Fin N → Ew k w)
    (h1 : ∀ s, Valued.v (e s) ≤ 1) (h0 : ∀ s, ¬ i < s → e s = 0) :
    ∃ g ∈ coordinateLineStabilizer ψ KI i, cw ψ g = 1 + singleRowMatrix i e ∧ cw ψ g⁻¹ = 1 - singleRowMatrix i e := by
  have hi : e i = 0 := h0 i (lt_irrefl _)
  have h := unipEx hK hI hC (singleRowMatrix i e) (by
      refine Matrix.ext fun r s => ?_
      simp only [mul_apply, singleRowMatrix, of_apply, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun m _ => ?_
      by_cases hm : m = i
      · subst hm; simp [hi]
      · simp [hm])
    (fun r s => by rw [singleRowMatrix, of_apply]; split_ifs; exacts [h1 s, by simp])
    (fun r s hsr => by
      rw [singleRowMatrix, of_apply]; split_ifs with h
      · rw [h0 s (by rw [← h]; exact not_lt.2 hsr.le)]; simp
      · simp)
  obtain ⟨g, hg, e1, e2⟩ := h
  refine ⟨g, ⟨hg, 1, one_ne_zero, ?_⟩, e1, e2⟩
  funext r
  rw [mulVec_single_one, e1]
  by_cases hr : r = i
  · subst hr; simp [singleRowMatrix, hi]
  · simp [singleRowMatrix, hr]

theorem add_mul_eq_neg_mul_neg_div_sub {F : Type} [Field F] (a d p : F) (h : d ≠ 0) : a + d * p = -(d * (-(a / d) - p)) := by
  field_simp; ring

set_option maxHeartbeats 800000 in
theorem ncard_fibre_iwahori_cosets (cj : CjK E₀ K ψ) (hK : GoodAt E₀ K ψ) (hI : IsIwahoriSubgroup K KI ψ) (hC : LocalComponentSurjective C ψ) {ϖ : Ew k w}
    (hv : Valued.v ϖ = WithZero.exp (-1 : ℤ)) (i : Fin N) {l₁ l₀ : UnitarySimilitudeGroupType B C} (hw₁ : AtW w l₁)
    (hl₁ : cw ψ l₁ = diagonal (cocharacterDiagEntry ϖ (i.val + 1))) (hw₀ : AtW w l₀) (hl₀ : cw ψ l₀ = diagonal (cocharacterDiagEntry ϖ i.val)) :
    {δ : UnitarySimilitudeGroupType B C ⧸ KI | ∃ x ∈ coordinateLineStabilizer ψ KI i, l₀⁻¹ * x * l₀ ∈ KI ∧ δ = ↑(x * l₁)}.ncard = qw w ^ (N - 1 - i.val) := by
  have h := repEx (k := k) (w := w)
  obtain ⟨ρ, r1, r2, r3⟩ := h
  let ε : ({s : Fin N // i < s} → CC.kw w) → Fin N → Ew k w := fun t s => if h : i < s then ρ (t ⟨s, h⟩) else 0
  have ε1 : ∀ t s, Valued.v (ε t s) ≤ 1 := fun t s => by
    show Valued.v (dite _ _ _) ≤ 1
    split_ifs; exacts [r1 _, by simp]
  have ε0 : ∀ t s, ¬ i < s → ε t s = 0 := fun t s h => dif_neg h
  have ε2 : ∀ t s (h : i < s), ε t s = ρ (t ⟨s, h⟩) := fun t s h => dif_pos h
  clear_value ε
  choose m mP m1 m2 using fun t => rowEx hK hI hC i (ε t) (ε1 t) (ε0 t)
  have eqv : ∀ x ∈ KI, ∀ t, ((x * l₁ : UnitarySimilitudeGroupType B C) : UnitarySimilitudeGroupType B C ⧸ KI) = ↑(m t * l₁) ↔
      ∀ r s : Fin N, r.val < i.val + 1 → i.val + 1 ≤ s.val →
        Valued.v (cw ψ x⁻¹ r s + cw ψ x⁻¹ r i * ε t s) < 1 := by
    intro x hx t
    rw [QuotientGroup.eq, show (x * l₁)⁻¹ * (m t * l₁) = l₁⁻¹ * (x⁻¹ * m t) * l₁ by group,
      lamIff cj hK hI hv hw₁ hl₁ (KI.mul_mem (KI.inv_mem hx) (mP t).1), UpperBlockNonunit, IntegralBaseValuation.localComponent_mul, m1]
    simp only [mul_one_add_singleRowMatrix_apply]
  have hset : {δ : UnitarySimilitudeGroupType B C ⧸ KI | ∃ x ∈ coordinateLineStabilizer ψ KI i, l₀⁻¹ * x * l₀ ∈ KI ∧ δ = ↑(x * l₁)} =
      (fun t => ((m t * l₁ : UnitarySimilitudeGroupType B C) : UnitarySimilitudeGroupType B C ⧸ KI)) '' Set.univ := by
    ext δ
    constructor
    · rintro ⟨x, hx, hb, rfl⟩
      have hy := (coordinateLineStabilizer ψ KI i).inv_mem hx
      have hb' : l₀⁻¹ * x⁻¹ * l₀ ∈ KI := by
        have := KI.inv_mem hb
        rwa [show (l₀⁻¹ * x * l₀)⁻¹ = l₀⁻¹ * x⁻¹ * l₀ by group] at this
      rw [lamIff cj hK hI hv hw₀ hl₀ hy.1] at hb'
      have hd := par_diag hK hI hy
      have hd0 : cw ψ x⁻¹ i i ≠ 0 := fun h0 => by rw [h0, map_zero] at hd; exact zero_ne_one hd
      choose t ht using fun s : {s : Fin N // i < s} => r2 (-(cw ψ x⁻¹ i s / cw ψ x⁻¹ i i)) (by
        rw [Valuation.map_neg, map_div₀, hd, div_one]; exact hK.1 _ ((hI _).1 hy.1).1 _ _)
      refine ⟨t, trivial, ((eqv x hx.1 t).2 fun r s hr hs => ?_).symm⟩
      have his : i < s := hs
      by_cases hri : r = i
      · subst hri
        have e : cw ψ x⁻¹ r s + cw ψ x⁻¹ r r * ε t s =
            -(cw ψ x⁻¹ r r * (-(cw ψ x⁻¹ r s / cw ψ x⁻¹ r r) - ρ (t ⟨s, his⟩))) := by
          rw [ε2 t s his]; exact add_mul_eq_neg_mul_neg_div_sub _ _ _ hd0
        rw [e, Valuation.map_neg, map_mul, hd, one_mul]
        exact ht ⟨s, his⟩
      · rw [par_col hy hri, zero_mul, add_zero]
        have : r.val ≠ i.val := fun h => hri (Fin.ext h)
        exact hb' r s (by omega) (by omega)
    · rintro ⟨t, -, rfl⟩
      refine ⟨m t, mP t, (lamIff cj hK hI hv hw₀ hl₀ (mP t).1).2 fun r s hr hs => ?_, rfl⟩
      have h1 : r ≠ s := fun h => by subst h; omega
      have h2 : r ≠ i := fun h => by subst h; omega
      rw [m1]; simp [singleRowMatrix, h1, h2]
  have inj : Function.Injective fun t => ((m t * l₁ : UnitarySimilitudeGroupType B C) : UnitarySimilitudeGroupType B C ⧸ KI) := by
    intro t t' h
    have h2 := (eqv (m t) (mP t).1 t').1 h
    funext s
    have hs : i < s.1 := s.2
    have h3 := h2 i s.1 (by omega) hs
    have e : cw ψ (m t)⁻¹ i s.1 + cw ψ (m t)⁻¹ i i * ε t' s.1 = ρ (t' s) - ρ (t s) := by
      rw [m2, ← ε2 t s.1 hs, ← ε2 t' s.1 hs]
      simp [singleRowMatrix, ε0 t i (lt_irrefl _), ne_of_lt hs]
      ring
    rw [e] at h3
    exact (r3 _ _ h3).symm
  rw [hset, Set.ncard_image_of_injective _ inj, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun,
    CC.card_residueField_eq, Fintype.card_subtype, Finset.filter_lt_eq_Ioi, Fin.card_Ioi]

end NonPolarizableAndCovers.AbstractCosetCounting
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
variable [Rank]
namespace NonPolarizableAndCovers.AbstractCosetCounting
open UnitarySimilitudeShimura IwahoriModel IwahoriModel.IwahoriLevelModel₂ IwahoriModel.IwahoriDoubleCosetMatrices
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I} {K : Subgroup (UnitarySimilitudeGroupType B C)}
  {w : Pl k} {ψ : Spl B N w} {M : Model T E₀ K ψ}
variable {KI : Subgroup (UnitarySimilitudeGroupType B C)}

theorem unitaryCosetCount_of (c : UnitarySimilitudeGroupType B C) (cj : CjK E₀ K ψ) : UnitaryCosetCount E₀ T K ψ KI c := by
  intro hS ϖ u i hv hu h1 hlt
  obtain ⟨⟨-, hK, hI, hLv, hC⟩, hcz⟩ := hS
  have hc1 : cw ψ c = 1 := by
    have hn : ¬ Opp E₀ w w := fun h => by obtain ⟨x, hx, -, hx'⟩ := h.2; exact hx' hx
    obtain ⟨z, e, hz⟩ := hcz
    have hp : ∀ (a : Ad k) (b : B), pr B w (a ⊗ₜ b) = a w ⊗ₜ b := fun _ _ => rfl
    rw [UnitarySimilitudeShimura.cw, e, hp, hz, if_neg hn, ← Algebra.TensorProduct.one_def, map_one]
  have hci : cw ψ c⁻¹ = 1 := cw_inv_eq_of_mul_eq_one (by rw [hc1, mul_one])
  have hc : ∀ h, c * h = h * c := by
    intro h
    obtain ⟨z, hz, -⟩ := hcz
    apply Subtype.ext; apply Units.ext
    show (c.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val * (h.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val = (h.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val * (c.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val
    rw [hz]; exact cen z _
  have h0 := uni_ne hv
  have hUF := uf_eq_indicator_doubleCoset ψ hK hI hC ϖ hv h0 c hc
  have hl : ∀ j, cw ψ (iota ψ hC (cocharacterGL ϖ h0 j)) = diagonal (cocharacterDiagEntry ϖ j) := fun j =>
    congrArg Units.val (localComponentGL_iota ψ hC (cocharacterGL ϖ h0 j))
  have hw : ∀ j, AtW w (iota ψ hC (cocharacterGL ϖ h0 j)) := fun j => concentratedAt_iota ψ hC _
  have U1 : ∀ x, EichlerShimuraIwahori.V.IwahoriHeckeFunction KI ψ c (i.val + 1) false x ≠ 0 ↔ x ∈ doubleCosetSet KI (iota ψ hC (cocharacterGL ϖ h0 (i.val + 1))) := by
    intro x; rw [hUF]; simp
  have U0 : ∀ x, EichlerShimuraIwahori.V.IwahoriHeckeFunction KI ψ c i.val true x ≠ 0 ↔ x ∈ doubleCosetSet KI (iota ψ hC (cocharacterGL ϖ h0 i.val) * c) := by
    intro x; rw [hUF]; simp
  have hl₁ := hl (i.val + 1)
  have hl₀ := hl i.val
  have hw₁ := hw (i.val + 1)
  have hw₀ := hw i.val
  generalize iota ψ hC (cocharacterGL ϖ h0 (i.val + 1)) = l₁ at U1 hl₁ hw₁
  generalize iota ψ hC (cocharacterGL ϖ h0 i.val) = l₀ at U0 hl₀ hw₀
  have cc : ∀ x, (l₀ * c)⁻¹ * x * (l₀ * c) = l₀⁻¹ * x * l₀ := fun x => by
    rw [show (l₀ * c)⁻¹ * x * (l₀ * c) = c⁻¹ * ((l₀⁻¹ * x * l₀) * c) by group, ← hc, inv_mul_cancel_left]
  have h := colEx hK hI hC hu h1 hlt
  obtain ⟨h, hh, hu', -⟩ := h
  have hab := absCt (UnitarySimilitudeGroupType B C) KI (coordinateLineStabilizer ψ KI i) l₁ (l₀ * c) h (fun x hx => hx.1) hh
    (fun y hy => by
      have h := adjEx hK hI hC i hy
      obtain ⟨g, hg, hP, s, -, -, f⟩ := h
      refine ⟨y * g, hP, ?_⟩
      rw [inv_mul_cancel_left, lamIff cj hK hI hv hw₁ hl₁ hg]
      intro r t hr ht
      have e1 : r ≠ t := fun h => by subst h; omega
      have e2 : t ≠ i := fun h => by subst h; omega
      rw [f r t e1, if_neg e2]; simp)
    (fun x hx hb => by
      rw [lamIff cj hK hI hv hw₁ hl₁ hx.1] at hb
      rw [cc, lamIff cj hK hI hv hw₀ hl₀ hx.1]
      intro r t hr ht
      by_cases e : t = i
      · subst e
        rw [par_col hx (fun h => by subst h; omega)]; simp
      · have : t.val ≠ i.val := fun h => e (Fin.ext h)
        exact hb r t (by omega) (by omega))
  obtain ⟨φ, p1, p2⟩ := hab
  refine ⟨l₁⁻¹ * l₀, φ, mul_concentratedAt (inv_concentratedAt hw₁) hw₀, ?_, fun δ hδ => ?_, fun δ₀ hδ hp => ?_⟩
  · rw [IntegralBaseValuation.localComponent_mul, lam_inv h0 hl₁, hl₀, diagonal_mul_diagonal, dOne]
    congr 1; funext l
    simp only [cocharacterDiagEntry]
    rcases lt_trichotomy l i with a | a | a
    · have a' : l.val < i.val := a
      rw [if_pos (by omega), if_pos a', if_neg a.ne, one_mul]
    · subst a; simp
    · have a' : i.val < l.val := a
      rw [if_neg (by omega), if_neg (by omega), if_neg a.ne', inv_mul_cancel₀ (inv_ne_zero h0)]
  · have h := p1 δ ((U1 _).1 hδ)
    obtain ⟨x, hx, e1, e2⟩ := h
    constructor
    · rw [U0]
      have e3 : ((h * x * (l₀ * c) : UnitarySimilitudeGroupType B C) : UnitarySimilitudeGroupType B C ⧸ KI) = ↑(φ δ).out := by rw [QuotientGroup.out_eq', e2]
      rw [QuotientGroup.eq] at e3
      exact ⟨h * x, KI.mul_mem hh hx.1, _, e3, by group⟩
    · have hxi := (coordinateLineStabilizer ψ KI i).inv_mem hx
      obtain ⟨-, s, hs, e⟩ := hxi
      refine ⟨h * x * l₁, s, hs, ?_, e1, by rw [e2]; congr 1; group⟩
      rw [← hu', mulVec_mulVec, ← IntegralBaseValuation.localComponent_mul, show (h * x * l₁)⁻¹ * h = l₁⁻¹ * x⁻¹ by group, IntegralBaseValuation.localComponent_mul,
        ← mulVec_mulVec, e, mulVec_smul, lam_inv h0 hl₁, diagonal_mulVec_single]
      simp [cocharacterDiagEntry]
  · have h := (U0 _).1 hδ
    obtain ⟨h₁, m1, h₂, m2, e⟩ := h
    rw [e, FrobeniusReducedCount.hasLastUnitCoordAt_coset_iff hK hI m2] at hp
    have hy : h⁻¹ * h₁ ∈ KI := KI.mul_mem (KI.inv_mem hh) m1
    have h := adjEx hK hI hC i hy
    obtain ⟨g, hg, hP, s, -, s1, f⟩ := h
    rw [← hu', mulVec_mulVec, ← IntegralBaseValuation.localComponent_mul, show (h₁ * (l₀ * c))⁻¹ * h = c⁻¹ * (l₀⁻¹ * (h⁻¹ * h₁)⁻¹) by group,
      IntegralBaseValuation.localComponent_mul, hci, one_mul, IntegralBaseValuation.localComponent_mul, ← mulVec_mulVec, lam_inv h0 hl₀] at hp
    generalize cw ψ (h⁻¹ * h₁)⁻¹ *ᵥ Pi.single i 1 = a at hp s1 f
    obtain ⟨s', -, q1, q2, -⟩ := hp
    simp only [Pi.smul_apply, smul_eq_mul, mulVec_diagonal, cocharacterDiagEntry, lt_irrefl, if_false, inv_inv] at q1 q2 s1 f
    have es : s = ϖ * s' := by
      calc s = s * (s' * (ϖ * a i)) := by rw [q2, mul_one]
        _ = ϖ * s' * (s * a i) := by ring
        _ = ϖ * s' := by rw [s1, mul_one]
    have hgb : l₀⁻¹ * g * l₀ ∈ KI := by
      rw [lamIff cj hK hI hv hw₀ hl₀ hg]
      intro r t hr ht
      have e1 : r ≠ t := fun h => by subst h; omega
      rw [f r t e1]
      split_ifs
      · have q3 := q1 r
        rw [if_pos hr, one_mul] at q3
        rw [es, mul_assoc, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' q3) ((lt_one_iff _).2 hv.le)
      · simp
    have e0 : δ₀ = ↑(h * (h⁻¹ * h₁ * g) * (l₀ * c)) := by
      rw [← QuotientGroup.out_eq' δ₀, QuotientGroup.eq, e,
        show (h₁ * (l₀ * c) * h₂)⁻¹ * (h * (h⁻¹ * h₁ * g) * (l₀ * c)) = h₂⁻¹ * ((l₀ * c)⁻¹ * g * (l₀ * c)) by group, cc]
      exact KI.mul_mem (KI.inv_mem m2) hgb
    have p3 := p2 _ hP
    simp only [cc] at p3
    rw [ncard_fibre_iwahori_cosets cj hK hI hC hv i hw₁ hl₁ hw₀ hl₀, ← e0] at p3
    simp only [U1]
    exact p3

end NonPolarizableAndCovers.AbstractCosetCounting
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
variable [Rank]
namespace NonPolarizableAndCovers.AbstractCosetCounting
open UnitarySimilitudeShimura IwahoriModel IwahoriModel.IwahoriLevelModel₂ IwahoriModel.IwahoriDoubleCosetMatrices
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I} {K : Subgroup (UnitarySimilitudeGroupType B C)}
  {w : Pl k} {ψ : Spl B N w} {M : Model T E₀ K ψ}
variable {KI : Subgroup (UnitarySimilitudeGroupType B C)}

theorem em2_lt : WithZero.exp (-2 : ℤ) < 1 := by
  rw [← WithZero.exp_zero]; exact WithZero.exp_lt_exp.2 (by omega)

theorem lineJ_holds : ExistsLineFixingTranslate E₀ T K ψ KI := by
  intro hs a ha hy
  have hK := hs.2.1
  have ia := hK.1 a ha
  have iy := hK.1 _ (K.inv_mem ha)
  have hm := DegreeCellExistence.localComponent_mul_inv (ψ := ψ) a
  have hsum : ∀ r, ∑ l, cw ψ a r l * cw ψ a⁻¹ l 0 = (1 : Matrix (Fin N) (Fin N) (Ew k w)) r 0 := fun r => by
    rw [← hm, mul_apply]
  have hu : Valued.v (cw ψ a⁻¹ 0 0) = 1 := by
    refine le_antisymm (iy 0 0) (not_lt.1 fun hlt => ?_)
    have h : Valued.v (∑ l, cw ψ a 0 l * cw ψ a⁻¹ l 0) < 1 := by
      refine Valuation.map_sum_lt _ one_ne_zero fun m _ => ?_
      rw [map_mul]
      refine lt_of_le_of_lt (mul_le_of_le_one_left' (ia 0 m)) ?_
      by_cases h0 : m = 0
      · rw [h0]; exact hlt
      · exact lt_of_le_of_lt (hy m h0) em2_lt
    rw [hsum, one_apply_eq, map_one] at h
    exact lt_irrefl _ h
  have hne : cw ψ a⁻¹ 0 0 ≠ 0 := fun h0 => by rw [h0, map_zero] at hu; exact zero_ne_one hu
  generalize cw ψ a⁻¹ = Y at hy iy hsum hu hne
  have hE : ∀ r s : Fin N, Valued.v ((Matrix.of fun r s : Fin N => if s = 0 ∧ r ≠ 0 then Y r 0 * (Y 0 0)⁻¹ else 0) r s) ≤
      WithZero.exp (-2 : ℤ) := by
    intro r s
    rw [of_apply]
    split_ifs with h
    · rw [map_mul, map_inv₀, hu, inv_one, mul_one]; exact hy r h.2
    · simp
  have h := unipEx hK hs.2.2.1 hs.2.2.2.2 (Matrix.of fun r s : Fin N => if s = 0 ∧ r ≠ 0 then Y r 0 * (Y 0 0)⁻¹ else 0) (by
      refine Matrix.ext fun r s => ?_
      simp only [mul_apply, of_apply, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun m _ => ?_
      by_cases hm : m = 0 <;> simp [hm])
    (fun r s => ((hE r s).trans em2_lt.le)) (fun r s _ => lt_of_le_of_lt (hE r s) em2_lt)
  obtain ⟨g, hg, e, -⟩ := h
  refine ⟨g, ⟨((hs.2.2.1 g).1 hg).1, fun r s => ?_⟩, fun r hr => ?_⟩
  · rw [e, add_sub_cancel_left]; exact hE r s
  · have e2 : ∀ l, cw ψ g l 0 = Y l 0 * (Y 0 0)⁻¹ := fun l => by
      rw [e, Matrix.add_apply, of_apply]
      by_cases hl : l = 0
      · subst hl; rw [one_apply_eq, if_neg (fun h => h.2 rfl), add_zero, mul_inv_cancel₀ hne]
      · rw [one_apply_ne hl, if_pos ⟨rfl, hl⟩, zero_add]
    rw [IntegralBaseValuation.localComponent_mul, mul_apply]
    simp only [e2, ← mul_assoc]
    rw [← Finset.sum_mul, hsum, one_apply_ne hr, zero_mul]

theorem submatrix_swap_mul_mul_submatrix_swap (D D' Y : Matrix (Fin N) (Fin N) (Ew k w)) (i : Fin N) :
    D.submatrix id (Equiv.swap 0 i) * Y * D'.submatrix (Equiv.swap 0 i) id =
      D * Y.submatrix (Equiv.swap 0 i) (Equiv.swap 0 i) * D' := by
  have e : Y = (Y.submatrix (Equiv.swap 0 i) (Equiv.swap 0 i)).submatrix (Equiv.swap 0 i) (Equiv.swap 0 i) :=
    Matrix.ext fun r s => by simp
  conv_lhs => rw [e]
  rw [submatrix_mul_equiv, submatrix_mul_equiv, submatrix_id_id]

theorem parI_of_cjK (cj : CjK E₀ K ψ) : LineStabilizerConjugateMemIwahori E₀ T K ψ KI := by
  intro hs ϖ i t hv hw ht e he hor
  have hK := hs.2.1
  have h0 := uni_ne hv
  have ie := hK.1 e he
  have hv1 : Valued.v ϖ < 1 := by rw [lt_one_iff, hv]
  have H : ∀ r s : Fin N, r ≠ 0 → r ≠ s → Valued.v (cw ψ e r s) ≤ WithZero.exp (-2 : ℤ) := by
    intro r s hr hrs
    rcases hor with ⟨h1, h2⟩ | h
    · by_cases hs0 : s = 0
      · rw [hs0, h1 r hr]; simp
      · have h3 := h2 r s hr hs0
        rwa [Matrix.sub_apply, one_apply_ne hrs, sub_zero] at h3
    · have h3 := h.2 r s
      rwa [Matrix.sub_apply, one_apply_ne hrs, sub_zero] at h3
  have hti : cw ψ t⁻¹ = (IntegralBaseValuation.diagonalUniformizerInverse ϖ N i.val).submatrix (Equiv.swap 0 i) id := cw_inv_eq_of_mul_eq_one (by
    rw [ht, diagInvUniformizerSwap, submatrix_mul_equiv, IntegralBaseValuation.dgMat_mul_diagonalUniformizerInverse ϖ h0, submatrix_id_id])
  have ent : ∀ r s, cw ψ (t * e * t⁻¹) r s = (if r.val < i.val then ϖ⁻¹ else 1) *
      cw ψ e (Equiv.swap 0 i r) (Equiv.swap 0 i s) * (if s.val < i.val then ϖ else 1) := by
    intro r s
    rw [IntegralBaseValuation.localComponent_mul, IntegralBaseValuation.localComponent_mul, hti, ht, diagInvUniformizerSwap, submatrix_swap_mul_mul_submatrix_swap, IntegralBaseValuation.dgMat, IntegralBaseValuation.diagonalUniformizerInverse, mul_diagonal, diagonal_mul,
      submatrix_apply]
  have off : ∀ r s, r ≠ i → r ≠ s → Valued.v (cw ψ (t * e * t⁻¹) r s) < 1 := by
    intro r s hr hrs
    have h1 := H (Equiv.swap 0 i r) (Equiv.swap 0 i s)
      (fun h => hr (by simpa using congrArg (Equiv.swap 0 i) h)) (fun h => hrs ((Equiv.swap 0 i).injective h))
    have h2 : Valued.v (if r.val < i.val then ϖ⁻¹ else 1) ≤ WithZero.exp (1 : ℤ) := by
      split_ifs
      · rw [map_inv₀, hv, ← WithZero.exp_neg, neg_neg]
      · rw [map_one, ← WithZero.exp_zero]; exact WithZero.exp_le_exp.2 (by omega)
    have h3 : Valued.v (if s.val < i.val then ϖ else 1) ≤ 1 := by
      split_ifs
      · exact hv1.le
      · simp
    rw [ent, map_mul, map_mul]
    refine lt_of_le_of_lt ((mul_le_of_le_one_right' h3).trans (mul_le_mul' h2 h1)) ?_
    rw [← WithZero.exp_add, ← WithZero.exp_zero]; exact WithZero.exp_lt_exp.2 (by omega)
  have hint : IsIntegralLocalMatrix₂ (cw ψ (t * e * t⁻¹)) := by
    intro r s
    by_cases hrs : r = s
    · subst hrs
      rw [ent]
      split_ifs
      · rw [mul_right_comm, inv_mul_cancel₀ h0, one_mul]; exact ie _ _
      · rw [one_mul, mul_one]; exact ie _ _
    by_cases hr : r = i
    · subst hr
      rw [ent, if_neg (lt_irrefl _), one_mul, map_mul]
      refine mul_le_one' (ie _ _) ?_
      split_ifs
      · exact hv1.le
      · simp
    · exact (off r s hr hrs).le
  have hk := cj hK t⁻¹ e (inv_concentratedAt hw) he (by rw [inv_inv]; exact hint)
  rw [inv_inv] at hk
  refine (hs.2.2.1 _).2 ⟨hk, fun r s hsr => ?_⟩
  by_cases hr : r = i
  · subst hr
    have hsr' : s.val < r.val := hsr
    rw [ent, if_neg (lt_irrefl _), one_mul, map_mul, if_pos hsr']
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (ie _ _)) hv1
  · exact off r s hr (ne_of_gt hsr)

end NonPolarizableAndCovers.AbstractCosetCounting
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
variable [Rank]
namespace NonPolarizableAndCovers.AbstractCosetCounting
open UnitarySimilitudeShimura IwahoriModel IwahoriModel.IwahoriLevelModel₂ IwahoriModel.IwahoriDoubleCosetMatrices
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I} {K : Subgroup (UnitarySimilitudeGroupType B C)}
  {w : Pl k} {ψ : Spl B N w} {M : Model T E₀ K ψ}
variable {KI : Subgroup (UnitarySimilitudeGroupType B C)}

def DiagonalSwapCosets.swapDiagInv (ϖ : Ew k w) (i : Fin N) : Matrix (Fin N) (Fin N) (Ew k w) :=
  (IntegralBaseValuation.diagonalUniformizerInverse ϖ N i.val).submatrix (Equiv.swap 0 i) id

theorem DiagonalSwapCosets.tSw_mul {ϖ : Ew k w} (h : ϖ ≠ 0) (i : Fin N) : diagInvUniformizerSwap ϖ i * DiagonalSwapCosets.swapDiagInv ϖ i = 1 := by
  rw [diagInvUniformizerSwap, DiagonalSwapCosets.swapDiagInv, ← Matrix.submatrix_mul _ _ _ _ _ (Equiv.swap 0 i).bijective, IntegralBaseValuation.dgMat_mul_diagonalUniformizerInverse ϖ h,
    Matrix.submatrix_id_id]

theorem DiagonalSwapCosets.swapDiagInv_mul {ϖ : Ew k w} (h : ϖ ≠ 0) (i : Fin N) : DiagonalSwapCosets.swapDiagInv ϖ i * diagInvUniformizerSwap ϖ i = 1 := by
  rw [diagInvUniformizerSwap, DiagonalSwapCosets.swapDiagInv, ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, IntegralBaseValuation.diagonalUniformizerInverse_mul_dgMat ϖ h,
    Matrix.submatrix_one_equiv]

theorem DiagonalSwapCosets.tSw_e0 (ϖ : Ew k w) (i : Fin N) : diagInvUniformizerSwap ϖ i *ᵥ Pi.single 0 1 = Pi.single i 1 := by
  funext r
  simp [diagInvUniformizerSwap, IntegralBaseValuation.dgMat, Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.diagonal_apply]
  split_ifs with h <;> simp_all

def DiagonalSwapCosets.dZero (ϖ : Ew k w) : Matrix (Fin N) (Fin N) (Ew k w) := diagonal fun l => if l = 0 then ϖ⁻¹ else 1

theorem DiagonalSwapCosets.dOne_tSw (ϖ : Ew k w) (i : Fin N) : dOne ϖ i * diagInvUniformizerSwap ϖ i = diagInvUniformizerSwap ϖ i * DiagonalSwapCosets.dZero ϖ := by
  ext r s
  simp only [dOne, DiagonalSwapCosets.dZero, diagInvUniformizerSwap, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.submatrix_apply, id,
    IntegralBaseValuation.dgMat, Matrix.diagonal_apply]
  by_cases hr : r = Equiv.swap 0 i s
  · subst hr
    by_cases hs : s = 0
    · subst hs; simp
    · have : Equiv.swap 0 i s ≠ i := fun h => hs (by simpa using congrArg (Equiv.swap 0 i) h)
      simp [hs, this]
  · simp [hr]


def DiagonalSwapCosets.zM (ϖ : Ew k w) (i : Fin N) : Matrix (Fin N) (Fin N) (Ew k w) :=
  (diagonal fun l => if l = i then 1 else ϖ ^ 2).submatrix (Equiv.swap 0 i) id

def DiagonalSwapCosets.swapDiagInvSqUniformizer (ϖ : Ew k w) (i : Fin N) : Matrix (Fin N) (Fin N) (Ew k w) :=
  (diagonal fun l => if l = i then 1 else (ϖ ^ 2)⁻¹).submatrix id (Equiv.swap 0 i)

theorem DiagonalSwapCosets.zM_mul_swapDiagInvSqUniformizer {ϖ : Ew k w} (h : ϖ ≠ 0) (i : Fin N) : DiagonalSwapCosets.zM ϖ i * DiagonalSwapCosets.swapDiagInvSqUniformizer ϖ i = 1 := by
  rw [DiagonalSwapCosets.zM, DiagonalSwapCosets.swapDiagInvSqUniformizer, ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, diagonal_mul_diagonal]
  have : (fun l : Fin N => (if l = i then (1 : Ew k w) else ϖ ^ 2) * (if l = i then 1 else (ϖ ^ 2)⁻¹)) = fun _ => 1 := by
    funext l; split_ifs <;> simp [h]
  rw [this, diagonal_one, Matrix.submatrix_one_equiv]

theorem DiagonalSwapCosets.swapDiagInvSqUniformizer_mul_zM {ϖ : Ew k w} (h : ϖ ≠ 0) (i : Fin N) : DiagonalSwapCosets.swapDiagInvSqUniformizer ϖ i * DiagonalSwapCosets.zM ϖ i = 1 := by
  rw [DiagonalSwapCosets.zM, DiagonalSwapCosets.swapDiagInvSqUniformizer, ← Matrix.submatrix_mul _ _ _ _ _ (Equiv.swap 0 i).bijective, diagonal_mul_diagonal]
  have : (fun l : Fin N => (if l = i then (1 : Ew k w) else (ϖ ^ 2)⁻¹) * (if l = i then 1 else ϖ ^ 2)) = fun _ => 1 := by
    funext l; split_ifs <;> simp [h]
  rw [this, diagonal_one, Matrix.submatrix_id_id]

theorem DiagonalSwapCosets.zM_mulVec_apply (ϖ : Ew k w) (i : Fin N) (x : Fin N → Ew k w) (m : Fin N) :
    (DiagonalSwapCosets.zM ϖ i *ᵥ x) m = (if Equiv.swap 0 i m = i then 1 else ϖ ^ 2) * x (Equiv.swap 0 i m) := by
  simp only [DiagonalSwapCosets.zM, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id, Matrix.diagonal_apply]
  rw [Finset.sum_eq_single (Equiv.swap 0 i m) (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp

theorem DiagonalSwapCosets.zM_conj_apply (ϖ : Ew k w) (i : Fin N) (Y : Matrix (Fin N) (Fin N) (Ew k w)) (r s : Fin N) :
    (DiagonalSwapCosets.swapDiagInvSqUniformizer ϖ i * Y * DiagonalSwapCosets.zM ϖ i) r s = (if r = i then 1 else (ϖ ^ 2)⁻¹) *
      Y (Equiv.swap 0 i r) (Equiv.swap 0 i s) * (if s = i then 1 else ϖ ^ 2) := by
  simp only [DiagonalSwapCosets.zM, DiagonalSwapCosets.swapDiagInvSqUniformizer, Matrix.mul_apply, Matrix.submatrix_apply, id, Matrix.diagonal_apply]
  rw [Finset.sum_eq_single (Equiv.swap 0 i s) (fun b _ hb => by
    have : Equiv.swap 0 i b ≠ s := fun e => hb (by rw [← e, Equiv.swap_apply_self])
    simp [this]) (by simp)]
  simp only [Equiv.swap_apply_self, ↓reduceIte]
  rw [Finset.sum_eq_single (Equiv.swap 0 i r) (fun b _ hb => by
    have : Equiv.swap 0 i b ≠ r := fun e => hb (by rw [← e, Equiv.swap_apply_self])
    simp [Ne.symm this]) (by simp)]
  simp [mul_comm, mul_left_comm]


theorem DiagonalSwapCosets.swapDiagInvSqUniformizer_mulVec (ϖ : Ew k w) (i : Fin N) (x : Fin N → Ew k w) (r : Fin N) :
    (DiagonalSwapCosets.swapDiagInvSqUniformizer ϖ i *ᵥ x) r = (if r = i then 1 else (ϖ ^ 2)⁻¹) * x (Equiv.swap 0 i r) := by
  simp only [DiagonalSwapCosets.swapDiagInvSqUniformizer, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id, Matrix.diagonal_apply]
  rw [Finset.sum_eq_single (Equiv.swap 0 i r) (fun b _ hb => by
    have : r ≠ Equiv.swap 0 i b := fun e => hb (by rw [e, Equiv.swap_apply_self])
    rw [if_neg this, zero_mul]) (by simp)]
  rw [Equiv.swap_apply_self, if_pos rfl]

theorem DiagonalSwapCosets.z_conj (cj : CjK E₀ K ψ) (hK : GoodAt E₀ K ψ) (hI : IsIwahoriSubgroup K KI ψ) {ϖ : Ew k w}
    (hv : Valued.v ϖ = WithZero.exp (-1 : ℤ)) (i : Fin N) {z : UnitarySimilitudeGroupType B C} (hw : AtW w z) (hz : cw ψ z = DiagonalSwapCosets.zM ϖ i)
    {y : UnitarySimilitudeGroupType B C} (hy : y ∈ DegreeCellExistence.kpG hK 3) : z⁻¹ * y * z ∈ KI := by
  have h0 := uni_ne hv
  have hzi : cw ψ z⁻¹ = DiagonalSwapCosets.swapDiagInvSqUniformizer ϖ i := cw_inv_eq_of_mul_eq_one (by rw [hz, DiagonalSwapCosets.zM_mul_swapDiagInvSqUniformizer h0])
  have h2 : Valued.v (ϖ ^ 2) = WithZero.exp (-2 : ℤ) := by
    rw [pow_two, map_mul, hv, ← WithZero.exp_add]; rfl
  have ent := fun r s => DiagonalSwapCosets.zM_conj_apply ϖ i (cw ψ y) r s
  rw [← hz, ← hzi, ← IntegralBaseValuation.localComponent_mul, ← IntegralBaseValuation.localComponent_mul] at ent
  have off : ∀ r s, r ≠ s → Valued.v (cw ψ (z⁻¹ * y * z) r s) < 1 := by
    intro r s hrs
    have h1 := hy.2 (Equiv.swap 0 i r) (Equiv.swap 0 i s)
    rw [Matrix.sub_apply, one_apply_ne (fun h => hrs ((Equiv.swap 0 i).injective h)), sub_zero] at h1
    have h3 : Valued.v (if r = i then 1 else (ϖ ^ 2)⁻¹) ≤ WithZero.exp (2 : ℤ) := by
      split_ifs
      · rw [map_one, ← WithZero.exp_zero]; exact WithZero.exp_le_exp.2 (by omega)
      · rw [map_inv₀, h2, ← WithZero.exp_neg, neg_neg]
    have h4 : Valued.v (if s = i then 1 else ϖ ^ 2) ≤ 1 := by
      split_ifs
      · simp
      · rw [h2]; exact em2_lt.le
    rw [ent, map_mul, map_mul]
    refine lt_of_le_of_lt ((mul_le_of_le_one_right' h4).trans (mul_le_mul' h3 h1)) ?_
    rw [← WithZero.exp_add, ← WithZero.exp_zero]; exact WithZero.exp_lt_exp.2 (by omega)
  refine (hI _).2 ⟨cj hK z y hw hy.1 fun r s => ?_, fun r s h => off r s (ne_of_gt h)⟩
  by_cases hrs : r = s
  · subst hrs
    rw [ent]
    split_ifs
    · rw [one_mul, mul_one]; exact hK.1 y hy.1 _ _
    · rw [mul_right_comm, inv_mul_cancel₀ (pow_ne_zero 2 h0), one_mul]; exact hK.1 y hy.1 _ _
  · exact (off r s hrs).le

theorem DiagonalSwapCosets.valued_le_of_hasLastUnitCoordAt {ϖ : Ew k w} (hv : Valued.v ϖ = WithZero.exp (-1 : ℤ)) (i : Fin N) (y : Fin N → Ew k w)
    (hy : Valued.v (y 0) ≤ 1) (u : Ew k w) (h : FrobeniusReducedCount.HasLastUnitCoordAt i (DiagonalSwapCosets.swapDiagInvSqUniformizer ϖ i *ᵥ (u • y))) (l : Fin N) (hl : l ≠ 0) :
    Valued.v (y l) ≤ WithZero.exp (-2 : ℤ) := by
  have h0 := uni_ne hv
  have h2 : Valued.v (ϖ ^ 2) = WithZero.exp (-2 : ℤ) := by
    rw [pow_two, map_mul, hv, ← WithZero.exp_add]; rfl
  obtain ⟨s, -, q1, q2, -⟩ := h
  have q3 := q1 (Equiv.swap 0 i l)
  have hne : Equiv.swap 0 i l ≠ i := fun h => hl (by simpa using congrArg (Equiv.swap 0 i) h)
  rw [Pi.smul_apply, smul_eq_mul, DiagonalSwapCosets.swapDiagInvSqUniformizer_mulVec, if_neg hne, Equiv.swap_apply_self, Pi.smul_apply, smul_eq_mul] at q3
  rw [Pi.smul_apply, smul_eq_mul, DiagonalSwapCosets.swapDiagInvSqUniformizer_mulVec, if_pos rfl, Equiv.swap_apply_right, Pi.smul_apply, smul_eq_mul] at q2
  have h3 := mul_inv_cancel₀ (pow_ne_zero 2 h0)
  have e : y l = (y 0 * (s * ((ϖ ^ 2)⁻¹ * (u * y l)))) * ϖ ^ 2 := by
    generalize (ϖ ^ 2)⁻¹ = a, ϖ ^ 2 = b at h3 ⊢
    linear_combination (-(y l)) * q2 - (y l * y 0 * s * u) * h3
  rw [e, map_mul, map_mul, h2]
  exact mul_le_of_le_one_left' (mul_le_one' hy q3)

theorem DiagonalSwapCosets.low_mul {b n : UnitarySimilitudeGroupType B C} {m : ℕ} (h1 : InP ψ b) (h2 : IsOneModOnQuotient ψ m b) (hn : ActsTriviallyOnIgusa ψ E₀ n) : IsOneModOnQuotient ψ m (b * n) := by
  intro r s hr hs
  have e : cw ψ (b * n) r s = cw ψ b r s := by
    rw [IntegralBaseValuation.localComponent_mul, mul_apply, Finset.sum_eq_single s (fun l _ hl => ?_) (by simp), hn.2.2.1 s s hs hs, if_pos rfl,
      mul_one]
    by_cases h0 : l = 0
    · rw [h0, h1 r hr, zero_mul]
    · rw [hn.2.2.1 l s h0 hs, if_neg hl, mul_zero]
  have h := h2 r s hr hs
  rw [Matrix.sub_apply] at h ⊢
  rw [e]; exact h

end NonPolarizableAndCovers.AbstractCosetCounting
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
variable [Rank]
namespace NonPolarizableAndCovers.AbstractCosetCounting
open UnitarySimilitudeShimura IwahoriModel IwahoriModel.IwahoriLevelModel₂ IwahoriModel.IwahoriDoubleCosetMatrices
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I} {K : Subgroup (UnitarySimilitudeGroupType B C)}
  {w : Pl k} {ψ : Spl B N w} {M : Model T E₀ K ψ}
variable {Z : ITower M} {KI : Subgroup (UnitarySimilitudeGroupType B C)} {v : Over k w} {c : UnitarySimilitudeGroupType B C}

theorem rd_act_eq_spm_comp (Z : ITower M) {J' J : Subgroup (UnitarySimilitudeGroupType B C)} (h₁ : IsOpenCompactConjugateInto K J') (h₂ : IsOpenCompactConjugateInto K J) (g : UnitarySimilitudeGroupType B C)
    (h₃ : ∀ a ∈ J', g⁻¹ * a * g ∈ J) {p p' : T.Pt} {σ : primeResidueField v.P →+* primeResidueField v.P}
    (h : Z.rd J' v p' = spectrumMap₂ σ ≫ Z.rd J' v p) : Z.rd J v (T.act p' g) = spectrumMap₂ σ ≫ Z.rd J v (T.act p g) := by
  have hτ : ∀ q, Z.rd J' v q ≫ Z.τ g J' J h₁ h₂ h₃ = Z.rd J v (T.act q g) := fun q => by
    simp only [ITower.rd, Category.assoc, Z.pt_τ]
  rw [← hτ, ← hτ, h, Category.assoc]

theorem rd_act_of_mem (Z : ITower M) {J : Subgroup (UnitarySimilitudeGroupType B C)} (h₁ : IsOpenCompactConjugateInto K J) {g : UnitarySimilitudeGroupType B C} (hg : g ∈ J) (p : T.Pt) :
    Z.rd J v (T.act p g) = Z.rd J v p := by
  unfold ITower.rd
  rw [(Z.pt_eq J v p _ h₁).2 ⟨g, hg, rfl⟩]

set_option maxHeartbeats 800000 in
theorem frobA_of_cjK (cjK : CjK E₀ K ψ) : IwahoriLevelFrobenius Z KI v c := by
  have lj : ExistsLineFixingTranslate E₀ T K ψ KI := lineJ_holds
  have pI : LineStabilizerConjugateMemIwahori E₀ T K ψ KI := parI_of_cjK cjK
  intro hs hX σ q i ϖ d hσ hϖ hW hd hcd hpiv
  have := IwahoriDoubleCosetMatrices.fd_of_spl ψ
  have h0 := hs.1
  have hK := h0.2.1
  have hϖ0 : ϖ ≠ 0 := by rintro rfl; rw [map_zero] at hϖ; exact WithZero.exp_ne_zero hϖ.symm
  have hLvI : IsOpenCompactConjugateInto K KI := h0.2.2.2.1.1
  obtain ⟨t, htw, hct⟩ := h0.2.2.2.2 ⟨diagInvUniformizerSwap ϖ i, DiagonalSwapCosets.swapDiagInv ϖ i, DiagonalSwapCosets.tSw_mul hϖ0 i, DiagonalSwapCosets.swapDiagInv_mul hϖ0 i⟩
  have hct' : cw ψ t = diagInvUniformizerSwap ϖ i := hct
  have hte : cw ψ t⁻¹ *ᵥ Pi.single i 1 = Pi.single 0 1 := by
    rw [← DiagonalSwapCosets.tSw_e0 ϖ i, ← hct', Matrix.mulVec_mulVec, IntegralBaseValuation.localComponent_inv_mul, Matrix.one_mulVec]
  set q₀ := T.act q t with hq₀
  have hW0 : M.W v q₀ = Submodule.span (Ew k w) {Pi.single 0 1} := by
    rw [FrobeniusReducedCount.W_act_line v q hW t, hte]
  set d₀ := t⁻¹ * d * t with hd₀
  have hcd₀ : cw ψ d₀ = DiagonalSwapCosets.dZero ϖ := by
    rw [hd₀, IntegralBaseValuation.localComponent_mul, IntegralBaseValuation.localComponent_mul, hcd, hct', Matrix.mul_assoc, DiagonalSwapCosets.dOne_tSw, ← hct', ← Matrix.mul_assoc,
      IntegralBaseValuation.localComponent_inv_mul, Matrix.one_mul]
  have hd1 : ∀ r s, r ≠ s → cw ψ d₀ r s = 0 := fun r s h => by
    rw [hcd₀, DiagonalSwapCosets.dZero, Matrix.diagonal_apply_ne _ h]
  have hd2 : ∀ r, r ≠ 0 → cw ψ d₀ r r = 1 := fun r h => by
    rw [hcd₀, DiagonalSwapCosets.dZero, Matrix.diagonal_apply_eq, if_neg h]
  have hd3 : Valued.v (cw ψ d₀ 0 0) = WithZero.exp ((1 : ℕ) : ℤ) := by
    rw [hcd₀, DiagonalSwapCosets.dZero, Matrix.diagonal_apply_eq, if_pos rfl, map_inv₀, hϖ, ← WithZero.exp_neg, neg_neg]; rfl
  have hAt0 : AtW w d₀ := IntegralBaseValuation.concentratedAt_mul_of_concentratedAt (IntegralBaseValuation.concentratedAt_mul_of_concentratedAt (IntegralBaseValuation.concentratedAt_inv_of_concentratedAt htw) hd) htw
  have hc1 : IsOppositeCentral E₀ w (((qw w : ℚ) ^ 1)⁻¹) c := by simpa using hs.2
  have hIg0 : M.Ig v q₀ q₀ := by
    have := M.ig_N v q₀ 1 hW0 DegreeCellExistence.inN_one'
    rwa [T.act_one] at this
  have hfr := IwahoriLevelReduction.red_act_eq_frobenius_comp_red (M := M) hIg0 hσ hAt0 hd1 hd2 hd3 hc1
  have hJ := FrobeniusReducedCount.frob_lvl h0.1 hK Z 3 hfr
  obtain ⟨a, haK, hJ3⟩ := hJ
  have L3 := DegreeCellExistence.principalSubgroup_isLevel h0.1 hK 3
  have L2 := DegreeCellExistence.principalSubgroup_isLevel h0.1 hK 2
  have hcw : cw ψ c = 1 := by
    have hn : ¬ Opp E₀ w w := fun h => by obtain ⟨x, hx, -, hx'⟩ := h.2; exact hx' hx
    obtain ⟨z, e, hz⟩ := hs.2
    have hp : ∀ (a : Ad k) (b : B), pr B w (a ⊗ₜ b) = a w ⊗ₜ b := fun _ _ => rfl
    rw [UnitarySimilitudeShimura.cw, e, hp, hz, if_neg hn, ← Algebra.TensorProduct.one_def, map_one]
  have hci : cw ψ c⁻¹ = 1 := cw_inv_eq_of_mul_eq_one (by rw [hcw, mul_one])
  have hcc : ∀ h, c * h = h * c := by
    intro h
    obtain ⟨z, hz, -⟩ := hs.2
    apply Subtype.ext; apply Units.ext
    show (c.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val * (h.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val = (h.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val * (c.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val
    rw [hz]; exact cen z _
  have hz := h0.2.2.2.2 ⟨DiagonalSwapCosets.zM ϖ i, DiagonalSwapCosets.swapDiagInvSqUniformizer ϖ i, DiagonalSwapCosets.zM_mul_swapDiagInvSqUniformizer hϖ0 i, DiagonalSwapCosets.swapDiagInvSqUniformizer_mul_zM hϖ0 i⟩
  obtain ⟨z, hzw, hz⟩ := hz
  have hz' : cw ψ z = DiagonalSwapCosets.zM ϖ i := hz
  have hzi : cw ψ z⁻¹ = DiagonalSwapCosets.swapDiagInvSqUniformizer ϖ i := cw_inv_eq_of_mul_eq_one (by rw [hz', DiagonalSwapCosets.zM_mul_swapDiagInvSqUniformizer hϖ0])
  have hP := rd_act_eq_spm_comp Z L3 hLvI z (fun y hy => DiagonalSwapCosets.z_conj cjK hK h0.2.2.1 hϖ i hzw hz' hy) hJ3
  have hde : cw ψ d₀⁻¹ *ᵥ Pi.single 0 1 = ϖ • (Pi.single 0 1 : Fin N → Ew k w) := by
    have h1 : cw ψ d₀ *ᵥ (ϖ • (Pi.single 0 1 : Fin N → Ew k w)) = Pi.single 0 1 := by
      rw [hcd₀, mulVec_smul, DiagonalSwapCosets.dZero, diagonal_mulVec_single, if_pos rfl, mul_one, ← Pi.single_smul, smul_eq_mul,
        mul_inv_cancel₀ hϖ0]
    conv_lhs => rw [← h1]
    rw [mulVec_mulVec, IntegralBaseValuation.localComponent_inv_mul, one_mulVec]
  have hpv := hpiv (t * z) (t * (d₀ * c) * a * z) (by simpa only [T.act_mul, hq₀] using hP) (by
    rw [_root_.mul_inv_rev, IntegralBaseValuation.localComponent_mul, ← mulVec_mulVec, hte, hzi]
    have e : DiagonalSwapCosets.swapDiagInvSqUniformizer ϖ i *ᵥ Pi.single 0 1 = Pi.single i 1 := by
      funext r
      rw [DiagonalSwapCosets.swapDiagInvSqUniformizer_mulVec]
      by_cases hr : r = i
      · subst hr; simp
      · have : Equiv.swap 0 i r ≠ 0 := fun h => hr (by simpa using congrArg (Equiv.swap 0 i) h)
        rw [Pi.single_eq_of_ne this, Pi.single_eq_of_ne hr, mul_zero]
    rw [e]
    refine ⟨1, one_ne_zero, fun l => ?_, by simp, fun l hl => ?_⟩
    · by_cases h : l = i
      · subst h; simp
      · simp [h]
    · simp [ne_of_gt hl])
  rw [show (t * (d₀ * c) * a * z)⁻¹ = z⁻¹ * (a⁻¹ * (c⁻¹ * (d₀⁻¹ * t⁻¹))) by group, IntegralBaseValuation.localComponent_mul, IntegralBaseValuation.localComponent_mul,
    IntegralBaseValuation.localComponent_mul, IntegralBaseValuation.localComponent_mul, hci, one_mul, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hte, hde, hzi,
    mulVec_smul, mulVec_single_one] at hpv
  have hj := lj h0 a haK fun l hl =>
    DiagonalSwapCosets.valued_le_of_hasLastUnitCoordAt hϖ i ((cw ψ a⁻¹).col 0) (hK.1 _ (K.inv_mem haK) 0 0) ϖ hpv l hl
  obtain ⟨j, hj, hPe⟩ := hj
  have h32 : ∀ y ∈ DegreeCellExistence.kpG hK 3, (1 : UnitarySimilitudeGroupType B C)⁻¹ * y * 1 ∈ DegreeCellExistence.kpG hK 2 := fun y hy => by
    rw [inv_one, one_mul, mul_one]
    exact ⟨hy.1, fun r s => (hy.2 r s).trans (WithZero.exp_le_exp.2 (by omega))⟩
  have hJ2 := rd_act_eq_spm_comp Z L3 L2 1 h32 hJ3
  rw [T.act_one, T.act_one, ← rd_act_of_mem Z L2 hj] at hJ2
  have eA : T.act (T.act (T.act q₀ (d₀ * c)) a) j = T.act (T.act q₀ (d₀ * c)) (a * j) := by
    simp only [T.act_mul]
  rw [eA] at hJ2
  have heK : a * j ∈ K := K.mul_mem haK hj.1
  generalize a * j = e at hJ2 hPe heK
  have hPd : InP ψ (d₀ * c) := fun r hr => by rw [IntegralBaseValuation.localComponent_mul, hcw, mul_one]; exact hd1 r 0 hr
  have hIg1 := M.ig_act v _ _ e (M.ig_act v _ _ _ hIg0 hPd) hPe
  have hb := hX Z 2 1 (DegreeCellExistence.kpG hK 2) v q₀ _ d₀ c σ (DegreeCellExistence.coe_principalSubgroup hK 2) hIg0 hIg1 hσ hJ2 hAt0 hd1 hd2 hd3 hc1
  obtain ⟨b, hbK, hbP, hbL, hIg⟩ := hb
  have eB : T.act (T.act q₀ (d₀ * c)) e = T.act (T.act (T.act q₀ (d₀ * c)) b) (b⁻¹ * e) := by
    rw [show T.act (T.act q₀ (d₀ * c)) e = T.act (T.act q₀ (d₀ * c)) (b * (b⁻¹ * e)) by rw [mul_inv_cancel_left]]
    simp only [T.act_mul]
  rw [eB] at hIg
  have hN := M.ig_free v _ _ (K.mul_mem (K.inv_mem hbK) heK) hIg
  have hL := DiagonalSwapCosets.low_mul hbP hbL hN
  rw [mul_inv_cancel_left] at hL
  have hKI := pI h0 ϖ i t hϖ htw hct' e heK (Or.inl ⟨hPe, hL⟩)
  have hF := rd_act_eq_spm_comp Z L2 hLvI t⁻¹ (fun y hy => by
    rw [inv_inv]; exact pI h0 ϖ i t hϖ htw hct' y hy.1 (Or.inr hy)) hJ2
  have e1 : T.act q₀ t⁻¹ = q := by rw [hq₀, ← T.act_mul, mul_inv_cancel, T.act_one]
  have e2 : T.act (T.act (T.act q₀ (d₀ * c)) e) t⁻¹ = T.act (T.act q (d * c)) (t * e * t⁻¹) := by
    rw [hq₀, ← T.act_mul, ← T.act_mul, ← T.act_mul, ← T.act_mul]
    congr 1
    rw [hd₀]
    calc _ = d * (t * c) * e * t⁻¹ := by group
      _ = _ := by rw [← hcc]; group
  rw [e1, e2, rd_act_of_mem Z hLvI hKI] at hF
  exact hF

end NonPolarizableAndCovers.AbstractCosetCounting
end
end
