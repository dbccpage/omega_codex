import Gln.Reciprocity.RegularWeight.HeckeAlgebras.OrdinaryCount.Degrees
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Reciprocity.RegularWeight.AbelianVarieties.IsogenyChains.Defs
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.OrdinaryCount.StandardFlag
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.BaseChange
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing Polynomial
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel
structure IsMono {T : Type} [CommRing T] [IsLocalRing T] {g : ℕ} (Y : AbS T g) (S : PointSubfunctor Y) (l : ℕ) (P : T[X])
    (x₀ : Y.P (AdjoinRoot P)) : Prop where
  monic : P.Monic
  deg : P.natDegree = l
  zero : P.coeff 0 = 0
  low : ∀ i < l, P.coeff i ∈ maximalIdeal T
  rep : ∀ (A : Type) [CommRing A] [Algebra T A] (x : Y.P A), (S A x ↔ ∃ h : AdjoinRoot P →ₐ[T] A, AbS.P.map Y h x₀ = x) ∧
    (∀ h h' : AdjoinRoot P →ₐ[T] A, AbS.P.map Y h x₀ = AbS.P.map Y h' x₀ → h = h') ∧
    ∀ h : AdjoinRoot P →ₐ[T] A, AbS.P.map Y h x₀ = 0 ↔ h (AdjoinRoot.root P) = 0
def StepKernelEtaleOrMonogenic : Prop := ∀ (O : Type) [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] (W : Type) [Fintype W]
  (L : SplitPlaceIdempotents O W) (g : ℕ) (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (𝒪 : ValuationSubring Ω) (T : Type) [CommRing T] [IsDomain T]
  [IsDiscreteValuationRing T] [Algebra T 𝒪] [Algebra T Ω] [IsScalarTower T 𝒪 Ω] [IsLocalHom (algebraMap T 𝒪)] [FaithfulSMul T Ω]
  (E : PlaceEmbeddings L T) (w : W), (L.l : T) ∈ maximalIdeal T →
  ∀ (Y Z : AbelianSchemeWithAction O T g) (ρ : Hom Y.X Z.X), IsLinearQuasiInvertible ρ → L.HasKernelDegreeAtPlace w ρ 1 → L.DividesAtPlace w ρ (L.mul Y 1) ∧
  (((∀ z : Y.X.P 𝒪, L.KernelAtPlace w ρ 𝒪 z → AbS.P.map Y.X (IsScalarTower.toAlgHom T 𝒪 (ResidueField 𝒪)) z = 0 → z = 0) ∧
      (∃ x : Y.X.P (ResidueField 𝒪), L.KernelAtPlace w ρ _ x ∧ x ≠ 0) ∧ ∀ δ, IsDifferentialDetAt E w ρ δ → IsUnit δ) ∨
    ((∀ x : Y.X.P (ResidueField 𝒪), L.KernelAtPlace w ρ _ x → x = 0) ∧ ∃ P x₀, IsMono Y.X (L.KernelAtPlace w ρ) L.l P x₀ ∧
      ∀ δ, IsDifferentialDetAt E w ρ δ → Associated δ (P.coeff 1))) ∧
  ∀ (F : Frm E Y) (F' : Frm E Z),
    Module.finrank (ResidueField 𝒪) (LinearMap.ker ((F.mat F' w ρ).map (algebraMap T (ResidueField 𝒪))).mulVecLin) ≤ 1
end UnitaryVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry NumberField
open scoped Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank LocalGL₃ VLf AbelianSchemeWithAction SplitPlaceIdempotents IsIntegralLocalVector)
variable [Rank]
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS)
open _root_.UnitaryShimuraModels.AbS
namespace ValuationBoundedLatticeFlag
section
variable {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E} {l : ℕ}

def ValuationBoundedVector (e : Fin (2 * Rank.r) → ℤ) (y : VLf u) : Prop := ∀ i, Valued.v (y i) ≤ WithZero.exp (e i)

theorem ValuationBoundedVector.mono {e e' : Fin (2 * Rank.r) → ℤ} {y : VLf u} (h : ValuationBoundedVector e y) (he : ∀ i, e i ≤ e' i) : ValuationBoundedVector e' y :=
  fun i => (h i).trans (WithZero.exp_le_exp.2 (he i))

theorem valuationBoundedVector_congr {e e' : Fin (2 * Rank.r) → ℤ} {y : VLf u} (he : ∀ i, e i = e' i) : ValuationBoundedVector e y ↔ ValuationBoundedVector e' y := by
  rw [show e = e' from funext he]

theorem integral_iff_valuationBoundedVector_zero (y : VLf u) : IsIntegralLocalVector y ↔ ValuationBoundedVector (fun _ => 0) y := by
  simp only [IsIntegralLocalVector, ValuationBoundedVector, WithZero.exp_zero]

theorem v_zpow (hv : Valued.v (l : DefiniteUnitaryGroup.Ew E u) = WithZero.exp (-1 : ℤ)) (k m : ℤ) (x : DefiniteUnitaryGroup.Ew E u) :
    Valued.v ((l : DefiniteUnitaryGroup.Ew E u) ^ k * x) ≤ WithZero.exp m ↔ Valued.v x ≤ WithZero.exp (m + k) := by
  rw [map_mul, map_zpow₀, hv, ← WithZero.exp_zsmul, smul_eq_mul, mul_neg, mul_one, WithZero.exp_neg, WithZero.exp_add,
    inv_mul_le_iff₀ (WithZero.exp_pos), mul_comm]

theorem valuationBoundedVector_dgl_inv_mulVec (hv : Valued.v (l : DefiniteUnitaryGroup.Ew E u) = WithZero.exp (-1 : ℤ)) (hl : l ≠ 0) (k e : Fin (2 * Rank.r) → ℤ)
    (y : VLf u) : ValuationBoundedVector e (((diagonalPrimePowers u l hl k)⁻¹).val *ᵥ y) ↔ ValuationBoundedVector (fun i => e i - k i) y := by
  refine forall_congr' fun i => ?_
  have : (((diagonalPrimePowers u l hl k)⁻¹).val *ᵥ y) i = (l : DefiniteUnitaryGroup.Ew E u) ^ (-k i) * y i := by
    show (Matrix.diagonal (fun i => (l : DefiniteUnitaryGroup.Ew E u) ^ (-k i)) *ᵥ y) i = _
    rw [Matrix.mulVec_diagonal]
  rw [this, v_zpow hv, ← sub_eq_add_neg]

theorem valuationBoundedVector_smul_iff (hv : Valued.v (l : DefiniteUnitaryGroup.Ew E u) = WithZero.exp (-1 : ℤ)) (e : Fin (2 * Rank.r) → ℤ)
    (y : VLf u) : ValuationBoundedVector e ((l : DefiniteUnitaryGroup.Ew E u) • y) ↔ ValuationBoundedVector (fun i => e i + 1) y := by
  refine forall_congr' fun i => ?_
  rw [Pi.smul_apply, smul_eq_mul, ← v_zpow hv, zpow_one]

theorem mem_lat (δ : LocalGL₃ u) (y : VLf u) : y ∈ UnitarySimilitudeShimura.lat u (2 * Rank.r) δ ↔ IsIntegralLocalVector ((δ⁻¹).val *ᵥ y) := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    rwa [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
  · intro h
    refine ⟨_, h, ?_⟩
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]

def eF (b : ℕ) : Fin (2 * Rank.r) → ℤ := fun i => if i.val < b then 1 else 0
def eL (j : ℕ) : Fin (2 * Rank.r) → ℤ := fun i => if i.val < j then 0 else 1

theorem smul_mem_lat_dlt_iff (hv : Valued.v (l : DefiniteUnitaryGroup.Ew E u) = WithZero.exp (-1 : ℤ)) (hl : l ≠ 0) (b : ℕ) (y : VLf u) :
    (l : DefiniteUnitaryGroup.Ew E u) • y ∈ UnitarySimilitudeShimura.lat u (2 * Rank.r) (dlt u l hl b) ↔ ValuationBoundedVector (eF b) y := by
  rw [mem_lat, integral_iff_valuationBoundedVector_zero, dlt, valuationBoundedVector_dgl_inv_mulVec hv, valuationBoundedVector_smul_iff hv]
  refine valuationBoundedVector_congr fun i => ?_
  simp only [eF]; split_ifs <;> simp

theorem valuationBoundedVector_lambda_inv_iff (hv : Valued.v (l : DefiniteUnitaryGroup.Ew E u) = WithZero.exp (-1 : ℤ)) (hl : l ≠ 0) (j : ℕ) (e : Fin (2 * Rank.r) → ℤ)
    (y : VLf u) : ValuationBoundedVector e ((l : DefiniteUnitaryGroup.Ew E u) • (((lam u l hl j)⁻¹).val *ᵥ y)) ↔ ValuationBoundedVector (fun i => e i + eL j i) y := by
  rw [valuationBoundedVector_smul_iff hv, lam, valuationBoundedVector_dgl_inv_mulVec hv]
  refine valuationBoundedVector_congr fun i => ?_
  simp only [eL]; split_ifs <;> simp

end

section
variable {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E}
variable {O : Type} [CommRing O] [StarRing O] {W : Type} [Fintype W] {L : SplitPlaceIdempotents O W} {T : Type} [CommRing T] {g : ℕ}
  {w : W} {t : ℕ} {X X' : AbelianSchemeWithAction O T g} {c : _root_.UnitaryShimuraModels.Cl.Pic X.X.A} {c' : _root_.UnitaryShimuraModels.Cl.Pic X'.X.A}
  {A : Type} [CommRing A] [Algebra T A]

structure Read (C : IsogenyChainAtPlace L w t X c jA) (η : VLf u →+ X.X.P A) : Prop where
  pr : ∀ y, L.IsPrimaryPoint X w (η y)
  sj : ∀ x, L.IsPrimaryPoint X w x → ∃ y, η y = x
  zero : ∀ y, η y = 0 ↔ IsIntegralLocalVector y
  ker : ∀ b ≤ 2 * Rank.r, ∀ y, Hom.app (C.y b).f _ (η y) = 0 ↔ ValuationBoundedVector (eF b) y

theorem isUCorrespondencePoint_of_level_compat (hv : Valued.v (L.l : DefiniteUnitaryGroup.Ew E u) = WithZero.exp (-1 : ℤ)) (hl : L.l ≠ 0) {C : IsogenyChainAtPlace L w t X c jA}
    {C' : IsogenyChainAtPlace L w t X' c' jA} {η : VLf u →+ X.X.P A} {η' : VLf u →+ X'.X.P A} (h : Read C η) (h' : Read C' η')
    (γ : Hom X.X X'.X) (hq : IwahoriModel.IsLinearQuasiInvertible γ) (j : ℕ) (hj : j ≤ 2 * Rank.r)
    (hγ : ∀ y, Hom.app γ _ (η y) = η' ((L.l : DefiniteUnitaryGroup.Ew E u) • (((lam u L.l hl j)⁻¹).val *ᵥ y))) : IsUCorrespondencePoint C C' γ j A := by
  have k0 : ∀ y, Hom.app γ _ (η y) = 0 ↔ ValuationBoundedVector (fun i => 0 + eL j i) y := fun y => by
    rw [hγ, h'.zero, integral_iff_valuationBoundedVector_zero, valuationBoundedVector_lambda_inv_iff hv]
  have k1 : ∀ b ≤ 2 * Rank.r, ∀ y, Hom.app (C'.y b).f _ (Hom.app γ _ (η y)) = 0 ↔ ValuationBoundedVector (fun i => eF b i + eL j i) y :=
    fun b hb y => by rw [hγ, h'.ker b hb, valuationBoundedVector_lambda_inv_iff hv]
  refine ⟨hq, hj, fun x hx h1 h2 => ?_, fun a ha x hx => ⟨fun h1 => ?_, ?_⟩, fun a ha ha' x hx => ?_⟩
  · obtain ⟨y, rfl⟩ := h.sj x hx
    rw [k0] at h1
    rw [h.ker j hj] at h2
    rw [h.zero, integral_iff_valuationBoundedVector_zero]
    intro i
    have a1 := h1 i
    have a2 := h2 i
    simp only [eF, eL] at a1 a2
    split_ifs at a1 a2
    · simpa using a1
    · exact a2
  · obtain ⟨y, rfl⟩ := h.sj x hx
    rw [k1 a (ha.trans hj)] at h1
    refine ⟨η fun i => if i.val < a then y i else 0, η fun i => if i.val < a then 0 else y i, h.pr _, h.pr _, ?_, ?_, ?_⟩
    · rw [← map_add]; congr 1; funext i
      simp only [Pi.add_apply]; split_ifs <;> simp
    · rw [h.ker a (ha.trans hj)]
      intro i
      have a1 := h1 i
      simp only [eF, eL] at a1 ⊢
      by_cases hi : i.val < a
      · rw [if_pos hi, if_pos (by omega : i.val < j)] at a1
        simpa [hi] using a1
      · simp [hi]
    · rw [k0]
      intro i
      have a1 := h1 i
      simp only [eF] at a1 ⊢
      by_cases hi : i.val < a
      · simp [hi]
      · rw [if_neg hi] at a1
        rw [if_neg hi]; exact a1
  · rintro ⟨x₁, x₂, p₁, p₂, rfl, h1, h2⟩
    obtain ⟨y, rfl⟩ := h.sj x₁ p₁
    rw [map_add, h2, add_zero, k1 a (ha.trans hj)]
    rw [h.ker a (ha.trans hj)] at h1
    refine h1.mono fun i => ?_
    simp only [eF, eL]; split_ifs <;> simp
  · obtain ⟨y, rfl⟩ := h.sj x hx
    rw [← map_nsmul η, ← Nat.cast_smul_eq_nsmul (DefiniteUnitaryGroup.Ew E u), k0, k1 a ha', h.ker a ha', valuationBoundedVector_smul_iff hv, valuationBoundedVector_smul_iff hv]
    refine ⟨fun h1 => ⟨h1.mono fun i => ?_, h1.mono fun i => ?_⟩, fun ⟨h1, h2⟩ i => ?_⟩
    · simp only [eF, eL]; split_ifs <;> simp
    · simp only [eF, eL]; split_ifs <;> simp
    · have a1 := h1 i
      have a2 := h2 i
      simp only [eF, eL] at a1 a2 ⊢
      split_ifs at a1 a2 ⊢
      · simpa using a1
      · simpa using a1
      · omega
      · exact a2

theorem same_of {C : IsogenyChainAtPlace L w t X c jA}
    {C' : IsogenyChainAtPlace L w t X' c' jA} {η : VLf u →+ X.X.P A} {η' : VLf u →+ X'.X.P A} (h : Read C η) (h' : Read C' η')
    (γ : Hom X.X X'.X) (hγ : ∀ y, Hom.app γ _ (η y) = η' ((L.l : DefiniteUnitaryGroup.Ew E u) • y)) (x : X.X.P A) (hx : L.IsPrimaryPoint X w x)
    (b : ℕ) (hb : b ∈ jA) :
    Hom.app (C'.y b).f _ (Hom.app γ _ (L.l ^ 0 • x)) = 0 ↔ Hom.app (C.y b).f _ (L.l ^ 1 • x) = 0 := by
  obtain ⟨y, rfl⟩ := h.sj x hx
  have hb' : b ≤ 2 * Rank.r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hb)
  rw [pow_zero, one_smul, pow_one, ← map_nsmul η, ← Nat.cast_smul_eq_nsmul (DefiniteUnitaryGroup.Ew E u), hγ, h'.ker b hb', h.ker b hb']

end
end ValuationBoundedLatticeFlag
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing Polynomial
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel
namespace KernelBaseChangePoints
variable {O : Type} [CommRing O] [StarRing O] {W : Type} [Fintype W] {L : SplitPlaceIdempotents O W} {g : ℕ}
  {R R' : Type} [CommRing R] [CommRing R'] {φ : R →+* R'}

def toP {X : AbS R g} {X' : AbS R' g} {a : X'.A ⟶ X.A} (h : IsBC φ X X' a) {S : SmallScheme₄} {t : S ⟶ Sp R}
    {t' : S ⟶ Sp R'} (ht : t' ≫ spm φ = t) : X'.Pt t' →+ X.Pt t :=
  (Pt.res X (𝟙 S) (by rw [Category.id_comp, ht])).comp (UnitaryAlgebraSetting.toB h t')

theorem baseChangePoint_val {X : AbS R g} {X' : AbS R' g} {a : X'.A ⟶ X.A} (h : IsBC φ X X' a) {S : SmallScheme₄} {t : S ⟶ Sp R}
    {t' : S ⟶ Sp R'} (ht : t' ≫ spm φ = t) (x : X'.Pt t') : (toP h ht x).1 = x.1 ≫ a := by
  simp [toP]

theorem baseChangePoint_injective {X : AbS R g} {X' : AbS R' g} {a : X'.A ⟶ X.A} (h : IsBC φ X X' a) {S : SmallScheme₄} {t : S ⟶ Sp R}
    {t' : S ⟶ Sp R'} (ht : t' ≫ spm φ = t) : Function.Injective (toP h ht) := by
  intro x y hxy
  apply UnitaryAlgebraSetting.pt_ext h
  rw [← baseChangePoint_val h ht, ← baseChangePoint_val h ht, hxy]

theorem baseChangePoint_surjective {X : AbS R g} {X' : AbS R' g} {a : X'.A ⟶ X.A} (h : IsBC φ X X' a) {S : SmallScheme₄} {t : S ⟶ Sp R}
    {t' : S ⟶ Sp R'} (ht : t' ≫ spm φ = t) : Function.Surjective (toP h ht) := by
  intro x
  refine ⟨⟨h.pb.lift x.1 t' (by rw [x.2, ht]), h.pb.lift_snd _ _ _⟩, ?_⟩
  apply Subtype.ext
  exact (baseChangePoint_val h ht _).trans (h.pb.lift_fst _ _ _)

variable {Y Z : AbelianSchemeWithAction O R g} {Y₀ Z₀ : AbelianSchemeWithAction O R' g} {a : Y₀.X.A ⟶ Y.X.A} {b : Z₀.X.A ⟶ Z.X.A}

theorem baseChangePoint_app (ha : IsActionBaseChange φ Y Y₀ a) (hb : IsActionBaseChange φ Z Z₀ b) {ρ : Hom Y.X Z.X} {ρ₀ : Hom Y₀.X Z₀.X}
    (hm : Hom.m ρ₀ ≫ b = a ≫ Hom.m ρ) {S : SmallScheme₄} {t : S ⟶ Sp R} {t' : S ⟶ Sp R'} (ht : t' ≫ spm φ = t)
    (x : Y₀.X.Pt t') : toP hb.bc ht (Hom.app ρ₀ _ x) = Hom.app ρ _ (toP ha.bc ht x) := by
  apply Subtype.ext
  rw [baseChangePoint_val, Hom.app_val, Hom.app_val, baseChangePoint_val, Category.assoc, hm, Category.assoc]

theorem baseChangePoint_act (ha : IsActionBaseChange φ Y Y₀ a) (c : O) {S : SmallScheme₄} {t : S ⟶ Sp R} {t' : S ⟶ Sp R'} (ht : t' ≫ spm φ = t)
    (x : Y₀.X.Pt t') : toP ha.bc ht (orderActionOnPoints Y₀.i c x) = orderActionOnPoints Y.i c (toP ha.bc ht x) := by
  apply Subtype.ext
  rw [baseChangePoint_val, Hom.app_val, Hom.app_val, baseChangePoint_val, Category.assoc, ha.lin, Category.assoc]

theorem kernel_primary_iff_baseChangePoint (ha : IsActionBaseChange φ Y Y₀ a) (hb : IsActionBaseChange φ Z Z₀ b) {ρ : Hom Y.X Z.X} {ρ₀ : Hom Y₀.X Z₀.X}
    (hm : Hom.m ρ₀ ≫ b = a ≫ Hom.m ρ) (w : W) {S : SmallScheme₄} {t : S ⟶ Sp R} {t' : S ⟶ Sp R'} (ht : t' ≫ spm φ = t)
    (x : Y₀.X.Pt t') : (Hom.app ρ₀ _ x = 0 ∧ L.IsPrimaryPoint Y₀ w x) ↔
      (Hom.app ρ _ (toP ha.bc ht x) = 0 ∧ L.IsPrimaryPoint Y w (toP ha.bc ht x)) := by
  have e1 : Hom.app ρ₀ _ x = 0 ↔ Hom.app ρ _ (toP ha.bc ht x) = 0 := by
    rw [← baseChangePoint_app ha hb hm ht, ← map_zero (toP hb.bc ht)]
    exact (baseChangePoint_injective hb.bc ht).eq_iff.symm
  have e2 : L.IsPrimaryPoint Y₀ w x ↔ L.IsPrimaryPoint Y w (toP ha.bc ht x) := by
    unfold SplitPlaceIdempotents.IsPrimaryPoint
    refine exists_congr fun n => and_congr ?_ ?_
    · rw [← map_nsmul, ← map_zero (toP ha.bc ht)]
      exact (baseChangePoint_injective ha.bc ht).eq_iff.symm
    · rw [← baseChangePoint_act ha, ← map_zero (toP ha.bc ht)]
      exact (baseChangePoint_injective ha.bc ht).eq_iff.symm
  exact and_congr e1 e2

end KernelBaseChangePoints
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing Polynomial
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel
namespace EtaleKernelFrobenius
open KernelBaseChangePoints

theorem frob_kill {R' : Type} [CommRing R'] {g : ℕ} {X X' : AbS R' g} {gA : X'.A ⟶ X.A} {q : ℕ} {F : Hom X X'}
    (hF : IsFrob gA q F) (κ : Type) [CommRing κ] [Algebra R' κ] (σ : κ →+* κ) (hσ : ∀ y, σ y = y ^ q)
    (hb : Function.Bijective σ) (x : X.P κ) (h0 : Hom.app F _ x = 0) : x = 0 := by
  have e1 := hF κ σ x hσ
  have e0 := hF κ σ 0 hσ
  rw [h0] at e1
  rw [map_zero] at e0
  have hI : IsIso (CommRingCat.ofHom σ) := by
    have := (RingEquiv.ofBijective σ hb).toCommRingCatIso.isIso_hom
    exact this
  have : IsIso (spm σ) := inferInstance
  apply Subtype.ext
  exact (cancel_epi (spm σ)).1 (e1.symm.trans e0)


theorem res_pow_surj {Ω : Type} [Field Ω] [IsAlgClosed Ω] (𝒪 : ValuationSubring Ω) {n : ℕ} (hn : 0 < n)
    (y : ResidueField 𝒪) : ∃ r, r ^ n = y := by
  obtain ⟨c, rfl⟩ := residue_surjective y
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (c : Ω) hn
  have hr1 : r ∈ 𝒪 := by
    apply 𝒪.mem_of_valuation_le_one
    by_contra hc
    rw [not_le] at hc
    have h2 : 1 < 𝒪.valuation (c : Ω) := by
      rw [← hr, map_pow]
      exact one_lt_pow₀ hc hn.ne'
    exact absurd (𝒪.valuation_le_one c) (not_le.2 h2)
  refine ⟨residue 𝒪 ⟨r, hr1⟩, ?_⟩
  rw [← map_pow]
  congr 1
  exact Subtype.ext (by simpa using hr)

theorem res_l_zero {Ω : Type} [Field Ω] {𝒪 : ValuationSubring Ω} {T : Type} [CommRing T] [IsLocalRing T]
    [Algebra T 𝒪] [IsLocalHom (algebraMap T 𝒪)] {l : ℕ} (hl : (l : T) ∈ maximalIdeal T) :
    (l : ResidueField 𝒪) = 0 := by
  have h1 : (algebraMap T 𝒪 l) ∈ maximalIdeal 𝒪 := by
    rw [mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    exact (mem_maximalIdeal _).1 hl (isUnit_of_map_unit _ _ hu)
  have : (l : ResidueField 𝒪) = residue 𝒪 (algebraMap T 𝒪 l) := by simp
  rw [this]
  exact (residue_eq_zero_iff _).2 h1

section et
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  {L : SplitPlaceIdempotents O W} {g : ℕ} {Ω : Type} [Field Ω] [IsAlgClosed Ω] {𝒪 : ValuationSubring Ω} {T : Type}
  [CommRing T] [IsDomain T] [IsDiscreteValuationRing T] [Algebra T 𝒪] [IsLocalHom (algebraMap T 𝒪)]

def quotientToResidueField (hl : (L.l : T) ∈ maximalIdeal T) : T ⧸ Ideal.span {(L.l : T)} →+* ResidueField 𝒪 :=
  Ideal.Quotient.lift _ (algebraMap T (ResidueField 𝒪)) (fun c hc => by
    obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.1 hc
    rw [map_mul, map_natCast, res_l_zero hl, mul_zero])

theorem quotientToResidueField_comp (hl : (L.l : T) ∈ maximalIdeal T) :
    (quotientToResidueField (𝒪 := 𝒪) hl).comp (Ideal.Quotient.mk _) = algebraMap T (ResidueField 𝒪) :=
  Ideal.Quotient.lift_comp_mk _ _ _

theorem not_dvd_frobenius_of_etale (K : IwahoriModel.LocalIsogenyCalculus) (w : W) (hl : (L.l : T) ∈ maximalIdeal T) {Y Z : AbelianSchemeWithAction O T g} {ρ : Hom Y.X Z.X}
    (hρ : IsLinearQuasiInvertible ρ) (hx : ∃ x : Y.X.P (ResidueField 𝒪), L.KernelAtPlace w ρ _ x ∧ x ≠ 0)
    {Y₀ Z₀ Y₀' : AbelianSchemeWithAction O (T ⧸ Ideal.span {(L.l : T)}) g} {a : Y₀.X.A ⟶ Y.X.A} {b : Z₀.X.A ⟶ Z.X.A} {ρ₀ : Hom Y₀.X Z₀.X}
    (τ : L.FrobeniusTwistData₃ 1 Y₀ Y₀') (ha : IsActionBaseChange (Ideal.Quotient.mk _) Y Y₀ a) (hb : IsActionBaseChange (Ideal.Quotient.mk _) Z Z₀ b)
    (hm : Hom.m ρ₀ ≫ b = a ≫ Hom.m ρ) : ¬ L.DividesAtPlace w ρ₀ τ.F := by
  intro hD
  obtain ⟨x, hxk, hne⟩ := hx
  let _ : Algebra (T ⧸ Ideal.span {(L.l : T)}) (ResidueField 𝒪) := (quotientToResidueField hl).toAlgebra
  have ht : spm (algebraMap (T ⧸ Ideal.span {(L.l : T)}) (ResidueField 𝒪)) ≫ spm (Ideal.Quotient.mk _) =
      spm (algebraMap T (ResidueField 𝒪)) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun f => Spec.map (CommRingCat.ofHom f)) (quotientToResidueField_comp hl)
  obtain ⟨x', rfl⟩ := baseChangePoint_surjective ha.bc ht x
  have hk := (kernel_primary_iff_baseChangePoint (L := L) ha hb hm w ht x').2 hxk
  have hl0 : (L.l : T ⧸ Ideal.span {(L.l : T)}) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {(L.l : T)}))]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
  have hQ0 : IsLinearQuasiInvertible ρ₀ := (((K.bc O W L g T (T ⧸ Ideal.span {(L.l : T)}) (Ideal.Quotient.mk _)).2 Y Z Z Y₀ Z₀ Z₀ a b b
    ha hb hb).2.2 ρ ρ₀ hm).2.1 hρ
  have hF : IsLinearQuasiInvertible τ.F := ((K.tw O W L g (T ⧸ Ideal.span {(L.l : T)}) hl0).2.2 1 Y₀ Y₀' τ).1
  have hle := ((K.dv O W L g (T ⧸ Ideal.span {(L.l : T)})).2.2.2.2.2 w Y₀ Z₀ Y₀' ρ₀ τ.F hQ0 hF.1).1.1 hD
  have hFx := (hle (ResidueField 𝒪) x' hk).1
  have : Fact L.l.Prime := ⟨L.prime⟩
  have : CharP (ResidueField 𝒪) L.l := (CharP.charP_iff_prime_eq_zero L.prime).2 (res_l_zero hl)
  have hbij : Function.Bijective (frobenius (ResidueField 𝒪) L.l) :=
    ⟨(frobenius (ResidueField 𝒪) L.l).injective, fun y => (res_pow_surj 𝒪 L.prime.pos y).imp
      fun r hr => by rw [frobenius_def, hr]⟩
  have h0 := frob_kill τ.frob (ResidueField 𝒪) (frobenius (ResidueField 𝒪) L.l)
    (fun y => by rw [frobenius_def, pow_one]) hbij x' hFx
  exact hne (by rw [h0, map_zero])
end et

end EtaleKernelFrobenius
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel
namespace VerschiebungStepEquivalence
def StepVFwd : Prop := ∀ (O : Type) [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] (W : Type) [Fintype W]
  (L : SplitPlaceIdempotents O W) (g : ℕ) (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (𝒪 : ValuationSubring Ω) (T : Type) [CommRing T] [IsDomain T]
  [IsDiscreteValuationRing T] [Algebra T 𝒪] [Algebra T Ω] [IsScalarTower T 𝒪 Ω] [IsLocalHom (algebraMap T 𝒪)] [FaithfulSMul T Ω]
  (E : PlaceEmbeddings L T) (w : W), (L.l : T) ∈ maximalIdeal T →
  ∀ (Y Z : AbelianSchemeWithAction O T g) (ρ : Hom Y.X Z.X), IsLinearQuasiInvertible ρ → L.HasKernelDegreeAtPlace w ρ 1 →
  ∀ (Y₀ Z₀ Z₀' : AbelianSchemeWithAction O (T ⧸ Ideal.span {(L.l : T)}) g) (a : Y₀.X.A ⟶ Y.X.A) (b : Z₀.X.A ⟶ Z.X.A) (ρ₀ : Hom Y₀.X Z₀.X)
    (τ : L.FrobeniusTwistData₃ 1 Z₀ Z₀'), IsActionBaseChange (Ideal.Quotient.mk _) Y Y₀ a → IsActionBaseChange (Ideal.Quotient.mk _) Z Z₀ b → Hom.m ρ₀ ≫ b = a ≫ Hom.m ρ →
    L.DividesAtPlace w (Hom.comp τ.F ρ₀) (L.mul Y₀ 1) → ∃ x : Y.X.P (ResidueField 𝒪), L.KernelAtPlace w ρ _ x ∧ x ≠ 0
def VerschiebungStepOfEtale : Prop := ∀ (O : Type) [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] (W : Type) [Fintype W]
  (L : SplitPlaceIdempotents O W) (g : ℕ) (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (𝒪 : ValuationSubring Ω) (T : Type) [CommRing T] [IsDomain T]
  [IsDiscreteValuationRing T] [Algebra T 𝒪] [Algebra T Ω] [IsScalarTower T 𝒪 Ω] [IsLocalHom (algebraMap T 𝒪)] [FaithfulSMul T Ω]
  (E : PlaceEmbeddings L T) (w : W), (L.l : T) ∈ maximalIdeal T →
  ∀ (Y Z : AbelianSchemeWithAction O T g) (ρ : Hom Y.X Z.X), IsLinearQuasiInvertible ρ → L.HasKernelDegreeAtPlace w ρ 1 →
  ∀ (Y₀ Z₀ Z₀' : AbelianSchemeWithAction O (T ⧸ Ideal.span {(L.l : T)}) g) (a : Y₀.X.A ⟶ Y.X.A) (b : Z₀.X.A ⟶ Z.X.A) (ρ₀ : Hom Y₀.X Z₀.X)
    (τ : L.FrobeniusTwistData₃ 1 Z₀ Z₀'), IsActionBaseChange (Ideal.Quotient.mk _) Y Y₀ a → IsActionBaseChange (Ideal.Quotient.mk _) Z Z₀ b → Hom.m ρ₀ ≫ b = a ≫ Hom.m ρ →
    (∃ x : Y.X.P (ResidueField 𝒪), L.KernelAtPlace w ρ _ x ∧ x ≠ 0) → L.DividesAtPlace w (Hom.comp τ.F ρ₀) (L.mul Y₀ 1)
theorem verschiebung_step_of_both_directions (h₁ : StepVFwd) (h₂ : VerschiebungStepOfEtale) : StepHasNonzeroResiduePoint := by
  intro O _ _ _ _ _ W _ L g Ω _ _ _ 𝒪 T _ _ _ _ _ _ _ _ E w hl Y Z ρ hq hd Y₀ Z₀ Z₀' a b ρ₀ τ oY oZ hm
  exact ⟨h₁ O W L g Ω 𝒪 T E w hl Y Z ρ hq hd Y₀ Z₀ Z₀' a b ρ₀ τ oY oZ hm,
    h₂ O W L g Ω 𝒪 T E w hl Y Z ρ hq hd Y₀ Z₀ Z₀' a b ρ₀ τ oY oZ hm⟩
end VerschiebungStepEquivalence
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel
namespace VerschiebungTwistedKernel
def FwdCore : Prop := ∀ (O : Type) [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] (W : Type) [Fintype W]
  (L : SplitPlaceIdempotents O W) (g : ℕ) (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (𝒪 : ValuationSubring Ω) (T : Type) [CommRing T] [IsDomain T]
  [IsDiscreteValuationRing T] [Algebra T 𝒪] [Algebra T Ω] [IsScalarTower T 𝒪 Ω] [IsLocalHom (algebraMap T 𝒪)] [FaithfulSMul T Ω]
  (E : PlaceEmbeddings L T) (w : W), (L.l : T) ∈ maximalIdeal T →
  ∀ (Y Z : AbelianSchemeWithAction O T g) (ρ : Hom Y.X Z.X), IsLinearQuasiInvertible ρ → L.HasKernelDegreeAtPlace w ρ 1 →
  ∀ (Y₀ Z₀ Z₀' : AbelianSchemeWithAction O (T ⧸ Ideal.span {(L.l : T)}) g) (a : Y₀.X.A ⟶ Y.X.A) (b : Z₀.X.A ⟶ Z.X.A) (ρ₀ : Hom Y₀.X Z₀.X)
    (τ : L.FrobeniusTwistData₃ 1 Z₀ Z₀'), IsActionBaseChange (Ideal.Quotient.mk _) Y Y₀ a → IsActionBaseChange (Ideal.Quotient.mk _) Z Z₀ b → Hom.m ρ₀ ≫ b = a ≫ Hom.m ρ →
    ∀ (P : Polynomial T) (x₀ : Y.X.P (AdjoinRoot P)), IsMono Y.X (L.KernelAtPlace w ρ) L.l P x₀ →
    (∀ x : Y.X.P (ResidueField 𝒪), L.KernelAtPlace w ρ _ x → x = 0) → ¬ L.DividesAtPlace w (Hom.comp τ.F ρ₀) (L.mul Y₀ 1)
def VerschiebungKillsTwistedKernel : Prop := ∀ (O : Type) [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] (W : Type) [Fintype W]
  (L : SplitPlaceIdempotents O W) (g : ℕ) (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (𝒪 : ValuationSubring Ω) (T : Type) [CommRing T] [IsDomain T]
  [IsDiscreteValuationRing T] [Algebra T 𝒪] [Algebra T Ω] [IsScalarTower T 𝒪 Ω] [IsLocalHom (algebraMap T 𝒪)] [FaithfulSMul T Ω]
  (E : PlaceEmbeddings L T) (w : W), (L.l : T) ∈ maximalIdeal T →
  ∀ (Y Z : AbelianSchemeWithAction O T g) (ρ : Hom Y.X Z.X), IsLinearQuasiInvertible ρ → L.HasKernelDegreeAtPlace w ρ 1 →
  ∀ (Y₀ Z₀ Z₀' : AbelianSchemeWithAction O (T ⧸ Ideal.span {(L.l : T)}) g) (a : Y₀.X.A ⟶ Y.X.A) (b : Z₀.X.A ⟶ Z.X.A) (ρ₀ : Hom Y₀.X Z₀.X)
    (τ : L.FrobeniusTwistData₃ 1 Z₀ Z₀'), IsActionBaseChange (Ideal.Quotient.mk _) Y Y₀ a → IsActionBaseChange (Ideal.Quotient.mk _) Z Z₀ b → Hom.m ρ₀ ≫ b = a ≫ Hom.m ρ →
    ∀ (Y₀' : AbelianSchemeWithAction O (T ⧸ Ideal.span {(L.l : T)}) g) (τY : L.FrobeniusTwistData₃ 1 Y₀ Y₀') (ρ₀' : Hom Y₀'.X Z₀'.X), τY.Map τ ρ₀ ρ₀' →
    (∃ x : Y.X.P (ResidueField 𝒪), L.KernelAtPlace w ρ _ x ∧ x ≠ 0) → L.DividesAtPlace w ρ₀' τY.V
theorem fwd_of (hM : StepKernelEtaleOrMonogenic) (hc : FwdCore) : VerschiebungStepEquivalence.StepVFwd := by
  intro O _ _ _ _ _ W _ L g Ω _ _ _ 𝒪 T _ _ _ _ _ _ _ _ E w hl Y Z ρ hq hd Y₀ Z₀ Z₀' a b ρ₀ τ oY oZ hm hdv
  rcases (hM O W L g Ω 𝒪 T E w hl Y Z ρ hq hd).2.1 with ⟨_, hx, _⟩ | ⟨h0, P, x₀, hP, _⟩
  · exact hx
  · exact (hc O W L g Ω 𝒪 T E w hl Y Z ρ hq hd Y₀ Z₀ Z₀' a b ρ₀ τ oY oZ hm P x₀ hP h0 hdv).elim
theorem abelianScheme_hom_comp_assoc {R : Type} [CommRing R] {g : ℕ} {X₁ X₂ X₃ X₄ : AbS R g} (h : Hom X₃ X₄) (k : Hom X₂ X₃) (f : Hom X₁ X₂) :
    Hom.comp h (Hom.comp k f) = Hom.comp (Hom.comp h k) f := Hom.ext' (by simp [Category.assoc])
theorem verschiebung_step_of_kills_twisted_kernel (K : LocalIsogenyCalculus) (hc : VerschiebungKillsTwistedKernel) : VerschiebungStepEquivalence.VerschiebungStepOfEtale := by
  intro O _ _ _ _ _ W _ L g Ω _ _ _ 𝒪 T _ _ _ _ _ _ _ _ E w hl Y Z ρ hq hd Y₀ Z₀ Z₀' a b ρ₀ τ oY oZ hm hx
  have h0 : (L.l : T ⧸ Ideal.span {(L.l : T)}) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {(L.l : T)}))]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have tw := K.tw O W L g (T ⧸ Ideal.span {(L.l : T)}) h0
  obtain ⟨Y₀', ⟨τY⟩⟩ := tw.1 1 Y₀
  have big := tw.2.2 1 Y₀ Y₀' τY
  have hZ := big.2.2.2.2.2.2.2 Z₀ Z₀' τ
  obtain ⟨ρ₀', hmap⟩ := hZ.1 ρ₀
  have hcm := (hZ.2.2 ρ₀ ρ₀' hmap).1
  obtain ⟨β, ν, hu, hV⟩ := hc O W L g Ω 𝒪 T E w hl Y Z ρ hq hd Y₀ Z₀ Z₀' a b ρ₀ τ oY oZ hm Y₀' τY ρ₀' hmap hx
  refine ⟨β, ν, hu, ?_⟩
  rw [hcm, ← τY.VF, abelianScheme_hom_comp_assoc, ← abelianScheme_hom_comp_assoc τY.V τY.F, big.1.1 β, abelianScheme_hom_comp_assoc, hV]
end VerschiebungTwistedKernel
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing Polynomial
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel
namespace PrimaryInverseAnnihilator

theorem act_comm {O : Type} [CommRing O] {R : Type} [CommRing R] {g : ℕ} (X : AbelianSchemeWithAction O R g) (c d : O) {S : SmallScheme₄}
    {t : S ⟶ Sp R} (z : X.X.Pt t) : orderActionOnPoints X.i c (orderActionOnPoints X.i d z) = orderActionOnPoints X.i d (orderActionOnPoints X.i c z) := by
  show Hom.app (End.h (X.i c)) _ (Hom.app (End.h (X.i d)) _ z) = Hom.app (End.h (X.i d)) _ (Hom.app (End.h (X.i c)) _ z)
  rw [← Hom.comp_app (End.h (X.i c)) (End.h (X.i d)), ← Hom.comp_app (End.h (X.i d)) (End.h (X.i c))]
  show Hom.app (End.h (X.i c * X.i d)) _ z = Hom.app (End.h (X.i d * X.i c)) _ z
  rw [← map_mul, ← map_mul, mul_comm]


theorem injPts {T : Type} [CommRing T] {g : ℕ} (Y : AbS T g) {D D' : Type} [CommRing D] [Algebra T D] [CommRing D']
    [Algebra T D'] (u : D →ₐ[T] D') (hu : Function.Injective u) : Function.Injective (P.map Y u) :=
  FrobeniusAnnihilation.injPts Y u hu

theorem frobKill {O : Type} [CommRing O] [StarRing O] {W : Type} [Fintype W] (L : SplitPlaceIdempotents O W) {g : ℕ} {T : Type}
    [CommRing T] (Y Z : AbelianSchemeWithAction O T g) (ρ : Hom Y.X Z.X) (Y₀ Z₀ Z₀' : AbelianSchemeWithAction O (T ⧸ Ideal.span {(L.l : T)}) g)
    (a : Y₀.X.A ⟶ Y.X.A) (b : Z₀.X.A ⟶ Z.X.A) (ρ₀ : Hom Y₀.X Z₀.X) (τ : L.FrobeniusTwistData₃ 1 Z₀ Z₀')
    (oY : IsActionBaseChange (Ideal.Quotient.mk _) Y Y₀ a) (oZ : IsActionBaseChange (Ideal.Quotient.mk _) Z Z₀ b) (hm : Hom.m ρ₀ ≫ b = a ≫ Hom.m ρ)
    (β : O) (ν : Hom Z₀'.X Y₀.X) (hν : Hom.comp (L.mul Y₀ 1) (End.h (Y₀.i β)) = Hom.comp ν (Hom.comp τ.F ρ₀))
    (D : Type) [CommRing D] [Algebra T D] (hD : (L.l : D) = 0) (y : Y.X.P D) (N : Ideal D)
    (hN : ∀ f ∈ N, f ^ L.l = 0) (hy : P.map Z.X (Ideal.Quotient.mkₐ T N) (Hom.app ρ _ y) = 0) :
    L.l • orderActionOnPoints Y.i β y = 0 :=
  FrobeniusAnnihilation.frobKill L Y Z ρ Y₀ Z₀ Z₀' a b ρ₀ τ oY oZ hm β ν hν D hD y N hN hy

section act
variable {O : Type} [CommRing O] {R : Type} [CommRing R] {g : ℕ} (X : AbelianSchemeWithAction O R g) {S : SmallScheme₄} {t : S ⟶ Sp R}

theorem act_add (x y : O) (z : X.X.Pt t) : orderActionOnPoints X.i (x + y) z = orderActionOnPoints X.i x z + orderActionOnPoints X.i y z := by
  show Hom.app (End.h (X.i (x + y))) _ z = _
  rw [map_add]; exact Hom.add_app _ _ _ z

theorem act_mul (x y : O) (z : X.X.Pt t) : orderActionOnPoints X.i (x * y) z = orderActionOnPoints X.i x (orderActionOnPoints X.i y z) := by
  show Hom.app (End.h (X.i (x * y))) _ z = _
  rw [map_mul]; exact Hom.comp_app (End.h (X.i x)) (End.h (X.i y)) t z

theorem act_zero (z : X.X.Pt t) : orderActionOnPoints X.i 0 z = 0 := by
  show Hom.app (End.h (X.i 0)) _ z = 0
  rw [map_zero]; exact map_zero (Pt.res X.X z.1 z.2)

theorem act_one (z : X.X.Pt t) : orderActionOnPoints X.i 1 z = z := by
  show Hom.app (End.h (X.i 1)) _ z = z
  rw [map_one]; exact Subtype.ext (Category.comp_id _)

theorem act_nat (k : ℕ) (z : X.X.Pt t) : orderActionOnPoints X.i (k : O) z = k • z := by
  induction k with
  | zero => rw [Nat.cast_zero, act_zero, zero_smul]
  | succ k ih => rw [Nat.cast_succ, act_add, ih, act_one, succ_nsmul]

def pointAnnihilator (z : X.X.Pt t) : Ideal O where
  carrier := {o | orderActionOnPoints X.i o z = 0}
  add_mem' := fun {a b} ha hb => by
    show orderActionOnPoints X.i (a + b) z = 0
    rw [act_add, show orderActionOnPoints X.i a z = 0 from ha, show orderActionOnPoints X.i b z = 0 from hb, add_zero]
  zero_mem' := act_zero X z
  smul_mem' := fun c o ho => by
    show orderActionOnPoints X.i (c * o) z = 0
    rw [act_mul, show orderActionOnPoints X.i o z = 0 from ho]; exact map_zero (Hom.app (End.h (X.i c)) _)

end act

theorem primInv {O : Type} [CommRing O] [StarRing O] {W : Type} [Fintype W] (L : SplitPlaceIdempotents O W) {R : Type} [CommRing R]
    {g : ℕ} (X : AbelianSchemeWithAction O R g) (w : W) (b : O) (hb : L.IsUnitAtPlace w b) {S : SmallScheme₄} {t : S ⟶ Sp R} (z : X.X.Pt t)
    (hz : L.IsPrimaryPoint X w z) : ∃ b'', orderActionOnPoints X.i b'' (orderActionOnPoints X.i b z) = z := by
  obtain ⟨n, hn1, hn2⟩ := hz
  obtain ⟨m, b', hm⟩ := L.split w b
  have hml : ¬ (L.l : ℤ) ∣ m := by
    rintro ⟨k, rfl⟩
    exact hb (k * L.e w + b') (by rw [hm]; push_cast; ring)
  have hp : Prime (L.l : ℤ) := Nat.prime_iff_prime_int.mp L.prime
  obtain ⟨u, v, huv⟩ := (Irreducible.coprime_iff_not_dvd hp.irreducible).mpr hml
  set f : O := 1 - L.e w
  set y : O := (v : O) * b' - (u : O) * L.e w
  set tt : O := f + (-((L.l : O) * y))
  have hbc : b * ((v : O) * L.e w) = 1 - tt := by
    have e2 : ((u : O) * L.l + (v : O) * m) = 1 := by exact_mod_cast congrArg (Int.cast (R := O)) huv
    have e3 : b * ((v : O) * L.e w) = (v : O) * (b * L.e w) := by ring
    rw [e3, hm]
    simp only [tt, f, y]
    linear_combination (L.e w) * e2
  have hf : f ^ n ∈ pointAnnihilator X z := hn2
  have hly : (-((L.l : O) * y)) ^ n ∈ pointAnnihilator X z := by
    show orderActionOnPoints X.i _ z = 0
    rw [neg_pow, mul_pow, mul_comm ((L.l : O) ^ n), ← mul_assoc, act_mul, ← Nat.cast_pow, act_nat, hn1]
    exact map_zero (Hom.app (End.h (X.i _)) _)
  have ht : tt ^ (n + n) ∈ pointAnnihilator X z := Ideal.add_pow_mem_of_pow_mem_of_le _ hf hly (by omega)
  refine ⟨(v : O) * L.e w * ∑ i ∈ Finset.range (n + n), tt ^ i, ?_⟩
  have e4 : ((v : O) * L.e w * ∑ i ∈ Finset.range (n + n), tt ^ i) * b + tt ^ (n + n) = 1 := by
    have := mul_neg_geom_sum tt (n + n)
    rw [← hbc] at this
    linear_combination this
  rw [← act_mul]
  have e5 := congrArg (fun o => orderActionOnPoints X.i o z) e4
  rw [act_add, act_one, show orderActionOnPoints X.i (tt ^ (n + n)) z = 0 from ht, add_zero] at e5
  exact e5

end PrimaryInverseAnnihilator
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing Polynomial
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel
namespace VerschiebungForwardImplication
open AugmentedRootAdjunction IdentityChart PrimaryInverseAnnihilator

theorem nsmul_app {R : Type} [CommRing R] {g : ℕ} {X Y : AbS R g} (n : ℕ) (φ : Hom X Y) {S : SmallScheme₄}
    {t : S ⟶ Sp R} (z : X.Pt t) : Hom.app (n • φ) t z = n • Hom.app φ t z := by
  induction n with
  | zero => rw [zero_smul, zero_smul]; exact map_zero (Pt.res Y z.1 z.2)
  | succ k ih => rw [succ_nsmul, succ_nsmul, Hom.add_app, ih]

theorem id_app {R : Type} [CommRing R] {g : ℕ} {X : AbS R g} {S : SmallScheme₄} {t : S ⟶ Sp R} (z : X.Pt t) :
    Hom.app (Hom.id X) t z = z := Subtype.ext (Category.comp_id _)

theorem fwdCore (K : LocalIsogenyCalculus) (hMG : StepKernelEtaleOrMonogenic) : VerschiebungTwistedKernel.FwdCore := by
  intro O _ _ _ _ _ W _ L g Ω _ _ _ 𝒪 T _ _ _ _ _ _ _ _ E w hl Y Z ρ hq hd Y₀ Z₀ Z₀' a b ρ₀ τ oY oZ hm P x₀ hP hres hdv
  obtain ⟨β, ν, hβ, hν⟩ := hdv
  have h0 : P.coeff 0 = 0 := hP.zero
  have hl2 : 2 ≤ L.l := L.prime.two_le
  have hl0 : (L.l : T) ≠ 0 := by
    intro h
    have h' := congrArg (algebraMap T Ω) h
    rw [map_natCast, map_zero] at h'
    exact L.prime.ne_zero (Nat.cast_eq_zero.mp h')
  have hdeg : 2 ≤ P.natDegree := hP.deg ▸ hl2
  have : Module.Finite T (AdjoinRoot P) := (AdjoinRoot.powerBasis' hP.monic).finite
  have : Algebra.IsIntegral T (AdjoinRoot P) := Algebra.IsIntegral.of_finite T _
  obtain ⟨A, _, _, x, hc⟩ := geoEx Y.X
  obtain ⟨ε, hε⟩ := hc.fac T 0 (near_zero Y.X)
  have nx₀ : Near Y.X x₀ := by
    intro M hM
    refine ⟨le_of_eq (IsLocalRing.eq_maximalIdeal
      (CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := T) M)).symm, ?_⟩
    have hj := root_mem_jac P hP.monic (hP.deg ▸ hP.low)
    rw [Ideal.jacobson, Submodule.mem_sInf] at hj
    exact ((hP.rep (AdjoinRoot P ⧸ M) 0).2.2 (Ideal.Quotient.mkₐ T M)).mpr
      (Ideal.Quotient.eq_zero_iff_mem.mpr (hj M ⟨bot_le, hM⟩))
  obtain ⟨π, hπ⟩ := hc.fac _ x₀ nx₀
  have hx₀ : L.KernelAtPlace w ρ _ x₀ := (hP.rep (AdjoinRoot P) x₀).1.mpr ⟨AlgHom.id T (AdjoinRoot P), UnitaryShimuraModels.Lie.map_id x₀⟩
  obtain ⟨β₁, ν₁, hβ₁, hν₁⟩ := (hMG O W L g Ω 𝒪 T E w hl Y Z ρ hq hd).1
  have e1 : L.l • orderActionOnPoints Y.i β₁ x₀ = 0 := by
    have := congrArg (fun φ => Hom.app φ _ x₀) hν₁
    simp only [Hom.comp_app] at this
    rw [hx₀.1, map_zero, nsmul_app, id_app, pow_one] at this
    exact this
  obtain ⟨c₁, hc₁⟩ := primInv L Y w β₁ hβ₁ x₀ hx₀.2
  have lx₀ : L.l • x₀ = 0 := by
    rw [← hc₁, ← map_nsmul, e1, map_zero]
  obtain ⟨c₂, hc₂⟩ := primInv L Y w β hβ x₀ hx₀.2
  have kwAct : ∀ c : O, L.KernelAtPlace w ρ _ (orderActionOnPoints Y.i c x₀) := fun c => by
    refine ⟨?_, ?_⟩
    · show Hom.app ρ _ (Hom.app (End.h (Y.i c)) _ x₀) = 0
      rw [← Hom.comp_app, hq.1 c, Hom.comp_app, hx₀.1, map_zero]
    · obtain ⟨n, hn1, hn2⟩ := hx₀.2
      refine ⟨n, ?_, ?_⟩
      · rw [← map_nsmul, hn1, map_zero]
      · rw [act_comm, hn2]; exact map_zero (Hom.app (End.h (Y.i c)) _)
  obtain ⟨h, hh⟩ := (hP.rep _ (orderActionOnPoints Y.i β x₀)).1.mp (kwAct β)
  obtain ⟨h', hh'⟩ := (hP.rep _ (orderActionOnPoints Y.i c₂ x₀)).1.mp (kwAct c₂)
  obtain ⟨μ, hμ⟩ := hc.fac A (orderActionOnPoints Y.i β x) (near_app Y.X x hc.near (End.h (Y.i β)))
  obtain ⟨μ', hμ'⟩ := hc.fac A (orderActionOnPoints Y.i c₂ x) (near_app Y.X x hc.near (End.h (Y.i c₂)))
  obtain ⟨lam, hlam⟩ := hc.fac A (L.l • orderActionOnPoints Y.i β x) (near_smul Y.X _ (near_app Y.X x hc.near (End.h (Y.i β))) L.l)
  have hεμ : ε.comp μ = ε := hc.mono T _ _ (by rw [← UnitaryShimuraModels.Lie.map_map, hμ, ← UnitaryShimuraModels.Lie.app_map, hε, map_zero])
  have hεμ' : ε.comp μ' = ε := hc.mono T _ _ (by rw [← UnitaryShimuraModels.Lie.map_map, hμ', ← UnitaryShimuraModels.Lie.app_map, hε, map_zero])
  have hεl : ε.comp lam = ε := hc.mono T _ _ (by
    rw [← UnitaryShimuraModels.Lie.map_map, hlam, map_nsmul, ← UnitaryShimuraModels.Lie.app_map, hε, map_zero, smul_zero])
  have hJ : (adjoinRootAugmentation P h0).comp π = ε := hc.mono T _ _ (by
    rw [← UnitaryShimuraModels.Lie.map_map, hπ, hε]; exact ((hP.rep T 0).2.2 (adjoinRootAugmentation P h0)).mpr (adjoinRootAugmentation_root P h0))
  have hhπ : h.comp π = π.comp μ := hc.mono _ _ _ (by
    rw [← UnitaryShimuraModels.Lie.map_map, ← UnitaryShimuraModels.Lie.map_map, hπ, hh, hμ, ← UnitaryShimuraModels.Lie.app_map, hπ])
  have hhπ' : h'.comp π = π.comp μ' := hc.mono _ _ _ (by
    rw [← UnitaryShimuraModels.Lie.map_map, ← UnitaryShimuraModels.Lie.map_map, hπ, hh', hμ', ← UnitaryShimuraModels.Lie.app_map, hπ])
  have hinv : h'.comp h = AlgHom.id T _ := (hP.rep (AdjoinRoot P) x₀).2.1 _ _ (by
    rw [← UnitaryShimuraModels.Lie.map_map, hh, ← UnitaryShimuraModels.Lie.app_map, hh']
    show orderActionOnPoints Y.i β (orderActionOnPoints Y.i c₂ x₀) = _
    rw [act_comm Y β c₂, hc₂, UnitaryShimuraModels.Lie.map_id])
  have hπl : π.comp lam = (Algebra.ofId T _).comp ε := hc.mono _ _ _ (by
    rw [← UnitaryShimuraModels.Lie.map_map, ← UnitaryShimuraModels.Lie.map_map, hlam, hε, map_zero, map_nsmul, ← UnitaryShimuraModels.Lie.app_map, hπ, ← map_nsmul, lx₀,
      map_zero])
  have hlie := LieMultiplicationStep.lieStep Y.X x hc ε hε (End.h (Y.i β)) L.l μ lam hμ hlam
  have tf := torsFree Y.X x hc ε hε L.l hl0
  have hfrob : ∀ c ∈ RingHom.ker ε, ∃ u j, lam c = (L.l : A) * u + j ∧
      j ∈ Ideal.span ((fun f => f ^ L.l) '' (RingHom.ker π : Set A)) := by
    intro c hc0
    let N0 : Ideal A := Ideal.span {(L.l : A)} ⊔ Ideal.span ((fun f => f ^ L.l) '' (RingHom.ker π : Set A))
    let q := Ideal.Quotient.mkₐ T N0
    let N : Ideal (A ⧸ N0) := Ideal.map q (RingHom.ker π)
    have hD : (L.l : A ⧸ N0) = 0 := by
      rw [← map_natCast q]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
    have hN : ∀ f ∈ N, f ^ L.l = 0 := by
      intro f hf
      obtain ⟨j, hj, rfl⟩ := (Ideal.mem_map_iff_of_surjective q (Ideal.Quotient.mkₐ_surjective T N0)).mp hf
      rw [← map_pow]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_right (Ideal.subset_span ⟨j, hj, rfl⟩))
    have hρJ : AbS.P.map Z.X (Ideal.Quotient.mkₐ T (RingHom.ker π)) (Hom.app ρ _ x) = 0 := by
      apply injPts Z.X (Ideal.kerLiftAlg π) (Ideal.kerLiftAlg_injective π)
      rw [UnitaryShimuraModels.Lie.map_map, map_zero]
      have e : (Ideal.kerLiftAlg π).comp (Ideal.Quotient.mkₐ T (RingHom.ker π)) = π := by ext a; rfl
      rw [e, ← UnitaryShimuraModels.Lie.app_map, hπ, hx₀.1]
    let s := Ideal.Quotient.liftₐ (RingHom.ker π) ((Ideal.Quotient.mkₐ T N).comp q) (fun j hj =>
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem q hj))
    have hy : AbS.P.map Z.X (Ideal.Quotient.mkₐ T N) (Hom.app ρ _ (AbS.P.map Y.X q x)) = 0 := by
      rw [UnitaryShimuraModels.Lie.app_map, UnitaryShimuraModels.Lie.map_map]
      have e : (Ideal.Quotient.mkₐ T N).comp q = s.comp (Ideal.Quotient.mkₐ T (RingHom.ker π)) := by ext a; rfl
      rw [e, ← UnitaryShimuraModels.Lie.map_map, hρJ, map_zero]
    have kill := frobKill L Y Z ρ Y₀ Z₀ Z₀' a b ρ₀ τ oY oZ hm β ν hν (A ⧸ N0) hD (AbS.P.map Y.X q x) N hN hy
    have hq : q.comp lam = q.comp ((Algebra.ofId T A).comp ε) := by
      apply hc.mono
      rw [← UnitaryShimuraModels.Lie.map_map, ← UnitaryShimuraModels.Lie.map_map, hlam, map_nsmul, ← UnitaryShimuraModels.Lie.app_map]
      rw [show orderActionOnPoints Y.i β (AbS.P.map Y.X q x) = Hom.app (End.h (Y.i β)) _ (AbS.P.map Y.X q x) from rfl] at kill
      rw [kill, ← UnitaryShimuraModels.Lie.map_map, hε, map_zero, map_zero]
    have hmem : lam c ∈ N0 := by
      have e := congrArg (fun f => f c) hq
      simp only [AlgHom.comp_apply] at e
      rw [RingHom.mem_ker.mp hc0, map_zero, map_zero] at e
      exact Ideal.Quotient.eq_zero_iff_mem.mp e
    obtain ⟨y1, hy1, y2, hy2, hsum⟩ := Submodule.mem_sup.mp hmem
    obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton'.mp hy1
    exact ⟨u, y2, by rw [← hsum, mul_comm], hy2⟩
  have hπl' : ∀ c ∈ RingHom.ker ε, π (lam c) = 0 := fun c hc0 => by
    have e := congrArg (fun f => f c) hπl
    simp only [AlgHom.comp_apply] at e
    rw [e, RingHom.mem_ker.mp hc0, map_zero]
  have hcore := AugmentationIdealImageZero.core L.l hl0 hl2 P hP.monic h0 (hP.deg ▸ hP.low) ε π μ μ' lam h h' tf
    (fun a => congrArg (fun f => f a) hεμ) (fun a => congrArg (fun f => f a) hεμ')
    (fun a => congrArg (fun f => f a) hεl) hlie hfrob hπl' (fun a => congrArg (fun f => f a) hJ)
    (fun a => congrArg (fun f => f a) hhπ) (fun a => congrArg (fun f => f a) hhπ')
    (fun y => congrArg (fun f => f y) hinv)
  have hπε : π = (Algebra.ofId T _).comp ε := by
    ext a
    have hmem : a - algebraMap T A (ε a) ∈ RingHom.ker ε := by
      rw [RingHom.mem_ker, map_sub, AlgHom.commutes]; simp
    have e := hcore _ hmem
    rw [map_sub, AlgHom.commutes, sub_eq_zero] at e
    rw [e]; rfl
  have hx0 : x₀ = 0 := by
    rw [← hπ, hπε, ← UnitaryShimuraModels.Lie.map_map, hε, map_zero]
  have hroot := ((hP.rep (AdjoinRoot P) 0).2.2 (AlgHom.id T (AdjoinRoot P))).mp (by rw [UnitaryShimuraModels.Lie.map_id, hx0])
  exact root_ne_zero P hP.monic hdeg hroot

end VerschiebungForwardImplication
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing Polynomial
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel
namespace FrobeniusTwistCriterion
open KernelBaseChangePoints

def TwistedStructureRing (A : Type) [CommRing A] (_σ : A →+* A) : Type := A
instance (A : Type) [CommRing A] (σ : A →+* A) : CommRing (TwistedStructureRing A σ) := inferInstanceAs (CommRing A)
instance instAlgebraTwA (R A : Type) [CommRing R] [CommRing A] [Algebra R A] (σ : A →+* A) : Algebra R (TwistedStructureRing A σ) :=
  (σ.comp (algebraMap R A)).toAlgebra

def twH {R A B : Type} [CommRing R] [CommRing A] [Algebra R A] [CommRing B] [Algebra R B] (σ : A →+* A)
    (h : B →ₐ[R] A) : B →ₐ[R] TwistedStructureRing A σ where
  toRingHom := σ.comp h.toRingHom
  commutes' c := by
    show σ (h (algebraMap R B c)) = σ (algebraMap R A c)
    rw [h.commutes]

theorem twistedAlgHom_apply {R A B : Type} [CommRing R] [CommRing A] [Algebra R A] [CommRing B] [Algebra R B] (σ : A →+* A)
    (h : B →ₐ[R] A) (y : B) : (twH σ h y : A) = σ (h y) := rfl

theorem zero_iff_val {R : Type} [CommRing R] {g : ℕ} (X : AbS R g) {S : SmallScheme₄} {t₁ t₂ : S ⟶ Sp R} (e : t₁ = t₂)
    (x₁ : X.Pt t₁) (x₂ : X.Pt t₂) (hv : x₁.1 = x₂.1) : x₁ = 0 ↔ x₂ = 0 := by
  subst e
  rw [Subtype.ext hv]

theorem zero_val_eq {R : Type} [CommRing R] {g : ℕ} (X : AbS R g) {S : SmallScheme₄} {t₁ t₂ : S ⟶ Sp R} (e : t₁ = t₂) :
    (0 : X.Pt t₁).1 = (0 : X.Pt t₂).1 := by
  subst e; rfl

theorem pmap_val {R : Type} [CommRing R] {g : ℕ} (X : AbS R g) {B A : Type} [CommRing B] [Algebra R B] [CommRing A]
    [Algebra R A] (h : B →ₐ[R] A) (x : X.P B) : (P.map X h x).1 = spm h.toRingHom ≫ x.1 := rfl

theorem frob_crit {R R' : Type} [CommRing R] [CommRing R'] {φ : R →+* R'} {g : ℕ} {Y : AbS R g} {Y₀ Y₀' : AbS R' g}
    {a : Y₀.A ⟶ Y.A} (ha : IsBC φ Y Y₀ a) {σ₀ : R' →+* R'} {gA : Y₀'.A ⟶ Y₀.A} (hbc : IsBC σ₀ Y₀ Y₀' gA) {q : ℕ}
    {F : Hom Y₀ Y₀'} (hF : IsFrob gA q F) (A : Type) [CommRing A] [Algebra R A] [Algebra R' A]
    (hA : (algebraMap R' A).comp φ = algebraMap R A) (σ : A →+* A) (hσ : ∀ y, σ y = y ^ q)
    {B : Type} [CommRing B] [Algebra R B] (x₀ : Y.P B) (h : B →ₐ[R] A) (x' : Y₀.P A)
    (hx : x'.1 ≫ a = (P.map Y h x₀).1) : Hom.app F _ x' = 0 ↔ P.map Y (twH σ h) x₀ = 0 := by
  have e1 := hF A σ x' hσ
  have e0 := hF A σ 0 hσ
  rw [map_zero] at e0
  have s1 : Hom.app F _ x' = 0 ↔ spm σ ≫ x'.1 = spm σ ≫ (0 : Y₀.P A).1 := by
    constructor
    · intro h0
      rw [h0] at e1
      exact e1.symm.trans e0
    · intro hq
      apply UnitaryAlgebraSetting.pt_ext hbc
      rw [e1, e0, hq]
  have s2 : spm σ ≫ x'.1 = spm σ ≫ (0 : Y₀.P A).1 ↔ spm σ ≫ x'.1 ≫ a = spm σ ≫ (0 : Y₀.P A).1 ≫ a := by
    constructor
    · intro hq
      rw [← Category.assoc, hq, Category.assoc]
    · intro hq
      refine ha.pb.hom_ext (by simpa only [Category.assoc] using hq) ?_
      rw [Category.assoc, Category.assoc, x'.2, (0 : Y₀.P A).2]
  have hb1 : spm (algebraMap R' A) ≫ spm φ = spm (algebraMap R A) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hA]
  have z1 : (0 : Y₀.P A).1 ≫ a = (0 : Y.P A).1 := by
    have := congrArg Subtype.val (map_zero (UnitaryAlgebraSetting.toB ha (spm (algebraMap R' A))))
    rw [UnitaryAlgebraSetting.toB_val] at this
    rw [this]
    exact zero_val_eq Y hb1
  have hb2 : spm σ ≫ spm (algebraMap R A) = spm (algebraMap R (TwistedStructureRing A σ)) := by
    rw [← Spec.map_comp]; rfl
  have z2 : spm σ ≫ (0 : Y.P A).1 = (0 : Y.P (TwistedStructureRing A σ)).1 := by
    have := congrArg Subtype.val (map_zero (Pt.res Y (spm σ) (rfl : spm σ ≫ spm (algebraMap R A) = _)))
    rw [Pt.res_val] at this
    rw [this]
    exact zero_val_eq Y hb2
  have v1 : spm σ ≫ x'.1 ≫ a = (P.map Y (twH σ h) x₀).1 := by
    rw [hx, pmap_val, pmap_val, ← Category.assoc, ← Spec.map_comp]
    rfl
  rw [s1, s2, z1, z2, v1]
  exact Subtype.ext_iff.symm

end FrobeniusTwistCriterion
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing Polynomial
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel
namespace MonogenicKernelFrobenius
open KernelBaseChangePoints FrobeniusTwistCriterion

theorem exists_ringHom_pow_of_cast_eq_zero (A : Type) [CommRing A] {p : ℕ} (hp : p.Prime) (h0 : (p : A) = 0) :
    ∃ σ : A →+* A, ∀ y, σ y = y ^ p := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact ⟨RingHom.id A, fun y => Subsingleton.elim _ _⟩
  · have : Fact p.Prime := ⟨hp⟩
    have : CharP A p := (CharP.charP_iff_prime_eq_zero hp).2 h0
    exact ⟨frobenius A p, fun y => by rw [frobenius_def]⟩

variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  {L : SplitPlaceIdempotents O W} {g : ℕ} {T : Type} [CommRing T] [IsDomain T] [IsDiscreteValuationRing T]

theorem l_zero_quot : (L.l : T ⧸ Ideal.span {(L.l : T)}) = 0 := by
  rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {(L.l : T)}))]
  exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)

theorem mono_pt (w : W) {Y Z : AbelianSchemeWithAction O T g} {ρ : Hom Y.X Z.X} {P : T[X]} {x₀ : Y.X.P (AdjoinRoot P)}
    (hP : IsMono Y.X (L.KernelAtPlace w ρ) L.l P x₀) {Y₀ Y₀' : AbelianSchemeWithAction O (T ⧸ Ideal.span {(L.l : T)}) g} {a : Y₀.X.A ⟶ Y.X.A}
    (τ : L.FrobeniusTwistData₃ 1 Y₀ Y₀') (ha : IsBC (Ideal.Quotient.mk _) Y.X Y₀.X a)
    (A : Type) [CommRing A] [Algebra T A] [Algebra (T ⧸ Ideal.span {(L.l : T)}) A]
    (hA : (algebraMap (T ⧸ Ideal.span {(L.l : T)}) A).comp (Ideal.Quotient.mk _) = algebraMap T A)
    (h : AdjoinRoot P →ₐ[T] A) (x' : Y₀.X.P A) (hx : x'.1 ≫ a = (AbS.P.map Y.X h x₀).1) :
    Hom.app τ.F _ x' = 0 ↔ (h (AdjoinRoot.root P)) ^ L.l = 0 := by
  have h0 : (L.l : A) = 0 := by
    rw [← map_natCast (algebraMap (T ⧸ Ideal.span {(L.l : T)}) A), l_zero_quot, map_zero]
  obtain ⟨σ, hσ⟩ := exists_ringHom_pow_of_cast_eq_zero A L.prime h0
  rw [frob_crit ha τ.bc τ.frob A hA σ (fun y => by rw [hσ, pow_one]) x₀ h x' hx,
    ((hP.rep (TwistedStructureRing A σ) 0).2.2 (twH σ h))]
  show σ (h (AdjoinRoot.root P)) = 0 ↔ _
  rw [hσ]

theorem pow_zero_of {A : Type} [CommRing A] [Algebra T A] {P : T[X]} {l : ℕ} (hm : P.Monic) (hd : P.natDegree = l)
    (r : A) (hr : aeval r P = 0) (h0 : ∀ i < l, algebraMap T A (P.coeff i) = 0) : r ^ l = 0 := by
  rw [hm.as_sum, hd] at hr
  simp only [map_add, map_sum, map_pow, aeval_X, map_mul, aeval_C] at hr
  rw [Finset.sum_eq_zero (fun i hi => by rw [h0 i (Finset.mem_range.1 hi), zero_mul]), add_zero] at hr
  exact hr

theorem dvd_frobenius_iff_dvd_coeff (K : IwahoriModel.LocalIsogenyCalculus) (w : W) (hl : (L.l : T) ∈ maximalIdeal T) {Y Z : AbelianSchemeWithAction O T g} {ρ : Hom Y.X Z.X}
    (hρ : IsLinearQuasiInvertible ρ) {P : T[X]} {x₀ : Y.X.P (AdjoinRoot P)} (hP : IsMono Y.X (L.KernelAtPlace w ρ) L.l P x₀)
    {Y₀ Z₀ Y₀' : AbelianSchemeWithAction O (T ⧸ Ideal.span {(L.l : T)}) g} {a : Y₀.X.A ⟶ Y.X.A} {b : Z₀.X.A ⟶ Z.X.A} {ρ₀ : Hom Y₀.X Z₀.X}
    (τ : L.FrobeniusTwistData₃ 1 Y₀ Y₀') (ha : IsActionBaseChange (Ideal.Quotient.mk _) Y Y₀ a) (hb : IsActionBaseChange (Ideal.Quotient.mk _) Z Z₀ b)
    (hm : Hom.m ρ₀ ≫ b = a ≫ Hom.m ρ) : L.DividesAtPlace w ρ₀ τ.F ↔ ∀ i < L.l, (L.l : T) ∣ P.coeff i := by
  have hQ0 : IsLinearQuasiInvertible ρ₀ := (((K.bc O W L g T (T ⧸ Ideal.span {(L.l : T)}) (Ideal.Quotient.mk _)).2 Y Z Z Y₀ Z₀ Z₀ a b b
    ha hb hb).2.2 ρ ρ₀ hm).2.1 hρ
  have hF : IsLinearQuasiInvertible τ.F := ((K.tw O W L g (T ⧸ Ideal.span {(L.l : T)}) l_zero_quot).2.2 1 Y₀ Y₀' τ).1
  rw [((K.dv O W L g (T ⧸ Ideal.span {(L.l : T)})).2.2.2.2.2 w Y₀ Z₀ Y₀' ρ₀ τ.F hQ0 hF.1).1]
  constructor
  · intro hle i hi
    set Q := P.map (algebraMap T (T ⧸ Ideal.span {(L.l : T)})) with hQdef
    have : Nontrivial (T ⧸ Ideal.span {(L.l : T)}) := Ideal.Quotient.nontrivial_iff.2 (by
      rw [Ne, Ideal.span_singleton_eq_top]; exact (mem_maximalIdeal _).1 hl)
    have hQm : Q.Monic := hP.monic.map _
    have hQd : Q.natDegree = L.l := by rw [hP.monic.natDegree_map, hP.deg]
    let h : AdjoinRoot P →ₐ[T] AdjoinRoot Q := AdjoinRoot.liftAlgHom P (Algebra.ofId T _) (AdjoinRoot.root Q)
      (by change aeval (AdjoinRoot.root Q) P = 0; rw [← aeval_map_algebraMap (T ⧸ Ideal.span {(L.l : T)}), AdjoinRoot.aeval_eq, AdjoinRoot.mk_self])
    have hA : (algebraMap (T ⧸ Ideal.span {(L.l : T)}) (AdjoinRoot Q)).comp (Ideal.Quotient.mk (Ideal.span {(L.l : T)})) = algebraMap T (AdjoinRoot Q) := by
      rw [IsScalarTower.algebraMap_eq T (T ⧸ Ideal.span {(L.l : T)}) (AdjoinRoot Q)]; rfl
    have ht : spm (algebraMap (T ⧸ Ideal.span {(L.l : T)}) (AdjoinRoot Q)) ≫ spm (Ideal.Quotient.mk (Ideal.span {(L.l : T)})) =
        spm (algebraMap T (AdjoinRoot Q)) := by
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hA]
    obtain ⟨x', hx'⟩ := baseChangePoint_surjective ha.bc ht (AbS.P.map Y.X h x₀)
    have hk : L.KernelAtPlace w ρ (AdjoinRoot Q) (AbS.P.map Y.X h x₀) := ((hP.rep _ _).1).2 ⟨h, rfl⟩
    rw [← hx'] at hk
    have hk0 := (kernel_primary_iff_baseChangePoint (L := L) ha hb hm w ht x').2 hk
    have hFx := (hle (AdjoinRoot Q) x' hk0).1
    have hv : x'.1 ≫ a = (AbS.P.map Y.X h x₀).1 := by rw [← hx', baseChangePoint_val]
    have hr := (mono_pt w hP τ ha.bc (AdjoinRoot Q) hA h x' hv).1 hFx
    rw [AdjoinRoot.liftAlgHom_root, ← AdjoinRoot.mk_X, ← map_pow, AdjoinRoot.mk_eq_zero] at hr
    have hXQ : X ^ L.l = Q := eq_of_monic_of_dvd_of_natDegree_le hQm (monic_X_pow _) hr
      (by rw [natDegree_X_pow, hQd])
    have hc : Q.coeff i = 0 := by rw [← hXQ, coeff_X_pow, if_neg hi.ne]
    rw [hQdef, coeff_map, Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_span_singleton] at hc
    exact hc
  · intro hc A _ _ x' hk
    refine ⟨?_, hk.2⟩
    let _ : Algebra T A := ((algebraMap (T ⧸ Ideal.span {(L.l : T)}) A).comp (Ideal.Quotient.mk (Ideal.span {(L.l : T)}))).toAlgebra
    have hA : (algebraMap (T ⧸ Ideal.span {(L.l : T)}) A).comp (Ideal.Quotient.mk (Ideal.span {(L.l : T)})) = algebraMap T A := rfl
    have ht : spm (algebraMap (T ⧸ Ideal.span {(L.l : T)}) A) ≫ spm (Ideal.Quotient.mk (Ideal.span {(L.l : T)})) = spm (algebraMap T A) := by
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hA]
    have hk' := (kernel_primary_iff_baseChangePoint (L := L) ha hb hm w ht x').1 hk
    obtain ⟨h, hh⟩ := ((hP.rep A (toP ha.bc ht x')).1).1 hk'
    have hv : x'.1 ≫ a = (AbS.P.map Y.X h x₀).1 := by rw [hh, baseChangePoint_val]
    rw [mono_pt w hP τ ha.bc A hA h x' hv]
    have h0 : ∀ i < L.l, algebraMap T A (P.coeff i) = 0 := fun i hi => by
      obtain ⟨d, hd⟩ := hc i hi
      rw [hd, map_mul, map_natCast, ← map_natCast (algebraMap (T ⧸ Ideal.span {(L.l : T)}) A), l_zero_quot, map_zero, zero_mul]
    exact pow_zero_of hP.monic hP.deg _ (by rw [aeval_algHom_apply, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self,
      map_zero]) h0

end MonogenicKernelFrobenius
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing Polynomial
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel
namespace RootCoefficientDivisibility
variable {Ω : Type} [Field Ω] {𝒪 : ValuationSubring Ω} {T : Type} [CommRing T] [IsDomain T]
  [IsDiscreteValuationRing T] [Algebra T 𝒪] [Algebra T Ω] [IsScalarTower T 𝒪 Ω] [IsLocalHom (algebraMap T 𝒪)]
  [FaithfulSMul T Ω]

theorem alg_inj : Function.Injective (algebraMap T 𝒪) := by
  intro x y hxy
  apply FaithfulSMul.algebraMap_injective T Ω
  rw [IsScalarTower.algebraMap_apply T 𝒪 Ω x, IsScalarTower.algebraMap_apply T 𝒪 Ω y, hxy]

theorem dvd_desc (l c : T) (h : algebraMap T 𝒪 l ∣ algebraMap T 𝒪 c) : l ∣ c := by
  rcases eq_or_ne c 0 with rfl | hc
  · exact dvd_zero _
  rcases ValuationRing.dvd_total l c with h1 | ⟨s, hs⟩
  · exact h1
  obtain ⟨u, hu⟩ := h
  by_cases hsu : IsUnit s
  · exact ⟨↑hsu.unit⁻¹, by rw [hs, mul_assoc, IsUnit.mul_val_inv, mul_one]⟩
  exfalso
  have hc' : algebraMap T 𝒪 c ≠ 0 := fun h0 => hc (alg_inj (by rw [h0, map_zero]))
  have e : algebraMap T 𝒪 c * (1 - algebraMap T 𝒪 s * u) = 0 := by
    rw [mul_sub, mul_one, ← mul_assoc, ← map_mul, ← hs, ← hu, sub_self]
  rcases mul_eq_zero.1 e with h0 | h0
  · exact hc' h0
  · exact hsu (isUnit_of_map_unit (algebraMap T 𝒪) s (isUnit_iff_exists_inv.2 ⟨u, (sub_eq_zero.1 h0).symm⟩))

theorem coeff_gen {S : Type} [CommRing S] [IsDomain S] {Q : S[X]} {l : ℕ} (hQm : Q.Monic) (hQd : Q.natDegree = l)
    (G' : S[X]) (h1 : Q ∣ X ^ l - C (l : S) * G') : ∀ i < l, (l : S) ∣ Q.coeff i := by
  intro i hi
  have h2 : Q ∣ X ^ l - Q - C (l : S) * (G' %ₘ Q) := by
    have e : X ^ l - Q - C (l : S) * (G' %ₘ Q) = (X ^ l - C (l : S) * G') + Q * (C (l : S) * (G' /ₘ Q) - 1) := by
      rw [eq_sub_of_add_eq (modByMonic_add_div G' Q)]
      ring
    rw [e]
    exact dvd_add h1 (dvd_mul_right _ _)
  have hQdeg : Q.degree = l := by rw [degree_eq_natDegree hQm.ne_zero, hQd]
  have a1 : (X ^ l - Q).degree < Q.degree := by
    have := degree_sub_lt_left (p := X ^ l) (q := Q) (by rw [degree_X_pow, hQdeg]) (monic_X_pow l).ne_zero
      (by rw [leadingCoeff_X_pow, hQm.leadingCoeff])
    rwa [degree_X_pow, ← hQdeg] at this
  have a2 : (C (l : S) * (G' %ₘ Q)).degree < Q.degree :=
    lt_of_le_of_lt ((degree_mul_le _ _).trans (by
      calc (C (l : S)).degree + (G' %ₘ Q).degree ≤ 0 + (G' %ₘ Q).degree := add_le_add_left degree_C_le _
        _ = (G' %ₘ Q).degree := zero_add _)) (degree_modByMonic_lt _ hQm)
  have h3 := eq_zero_of_dvd_of_degree_lt h2 (lt_of_le_of_lt (degree_sub_le _ _) (max_lt a1 a2))
  have h4 := congrArg (fun p => p.coeff i) h3
  simp only [coeff_sub, coeff_X_pow, if_neg hi.ne, coeff_C_mul, coeff_zero] at h4
  exact ⟨-(G' %ₘ Q).coeff i, by linear_combination -h4⟩

theorem coeff_of_root {P : T[X]} {l : ℕ} (hm : P.Monic) (hd : P.natDegree = l)
    (G : AdjoinRoot (P.map (algebraMap T 𝒪)))
    (h : AdjoinRoot.root (P.map (algebraMap T 𝒪)) ^ l = (l : AdjoinRoot (P.map (algebraMap T 𝒪))) * G) :
    ∀ i < l, (l : T) ∣ P.coeff i := by
  intro i hi
  obtain ⟨G', rfl⟩ := AdjoinRoot.mk_surjective G
  have h1 : P.map (algebraMap T 𝒪) ∣ X ^ l - C (l : 𝒪) * G' := by
    rw [← AdjoinRoot.mk_eq_zero, map_sub, map_pow, AdjoinRoot.mk_X, map_mul, AdjoinRoot.mk_C, h, map_natCast, sub_self]
  have h5 := coeff_gen (hm.map _) (by rw [hm.natDegree_map, hd]) G' h1 i hi
  rw [coeff_map] at h5
  apply dvd_desc (𝒪 := 𝒪)
  rwa [map_natCast]

theorem root_pow_of_coord {P : T[X]} {l : ℕ} (t' b : AdjoinRoot (P.map (algebraMap T 𝒪))) (c : 𝒪)
    (hr : AdjoinRoot.root (P.map (algebraMap T 𝒪)) = t' * b)
    (ht : t' ^ l = algebraMap 𝒪 (AdjoinRoot (P.map (algebraMap T 𝒪))) c * t') (hc : (l : 𝒪) ∣ c) :
    ∃ G : AdjoinRoot (P.map (algebraMap T 𝒪)),
      AdjoinRoot.root (P.map (algebraMap T 𝒪)) ^ l = (l : AdjoinRoot (P.map (algebraMap T 𝒪))) * G := by
  obtain ⟨d, rfl⟩ := hc
  refine ⟨algebraMap 𝒪 _ d * t' * b ^ l, ?_⟩
  rw [hr, mul_pow, ht, map_mul, map_natCast]
  ring

end RootCoefficientDivisibility
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open Polynomial IsLocalRing
noncomputable section
namespace UnitaryVanishing
namespace AdjoinRootEvaluation

def adjoinRootEval {R A : Type} [CommRing R] [CommRing A] [Algebra R A] (Q : R[X]) (a : A) (h : aeval a Q = 0) :
    AdjoinRoot Q →ₐ[R] A :=
  AdjoinRoot.liftAlgHom Q (Algebra.ofId R A) a (show eval₂ (algebraMap R A) a Q = 0 by rw [← aeval_def]; exact h)

@[simp] theorem adjoinRootEval_root {R A : Type} [CommRing R] [CommRing A] [Algebra R A] (Q : R[X]) (a : A)
    (h : aeval a Q = 0) : adjoinRootEval Q a h (AdjoinRoot.root Q) = a := AdjoinRoot.liftAlgHom_root _ _ _ _

theorem adjoinRootEval_mk {R A : Type} [CommRing R] [CommRing A] [Algebra R A] (Q : R[X]) (a : A)
    (h : aeval a Q = 0) (p : R[X]) : adjoinRootEval Q a h (AdjoinRoot.mk Q p) = aeval a p := by
  show eval₂ (algebraMap R A) a p = _
  rw [aeval_def]

theorem root_mem {R A : Type} [CommRing R] [CommRing A] [Algebra R A] {Q : R[X]} (hm : Q.Monic)
    (hpos : 0 < Q.natDegree) (I : Ideal A) [I.IsPrime] (hc : ∀ i < Q.natDegree, algebraMap R A (Q.coeff i) ∈ I)
    {a : A} (ha : aeval a Q = 0) : a ∈ I := by
  rw [hm.as_sum] at ha
  simp only [map_add, map_pow, aeval_X, map_sum, map_mul, aeval_C] at ha
  have h1 : a ^ Q.natDegree ∈ I := by
    rw [eq_neg_of_add_eq_zero_left ha]
    refine I.neg_mem_iff.2 (I.sum_mem fun i hi => I.mul_mem_right _ (hc i (Finset.mem_range.1 hi)))
  exact ‹I.IsPrime›.mem_of_pow_mem _ h1

theorem aeval_zero_res {R : Type} [CommRing R] [IsLocalRing R] {Q : R[X]} (h0 : Q.coeff 0 ∈ maximalIdeal R) :
    aeval (0 : ResidueField R) Q = 0 := by
  have : (0 : ResidueField R) = algebraMap R (ResidueField R) 0 := (map_zero _).symm
  rw [this, aeval_algebraMap_apply, ← coeff_zero_eq_aeval_zero]
  exact (residue_eq_zero_iff _).2 h0

theorem integral {R : Type} [CommRing R] {Q : R[X]} (hm : Q.Monic) : Algebra.IsIntegral R (AdjoinRoot Q) := by
  have : Module.Finite R (AdjoinRoot Q) := (AdjoinRoot.powerBasis' hm).finite
  exact Algebra.IsIntegral.of_finite R _

theorem unit_of_res {R : Type} [CommRing R] [IsLocalRing R] {Q : R[X]} (hm : Q.Monic) (hpos : 0 < Q.natDegree)
    (hlow : ∀ i < Q.natDegree, Q.coeff i ∈ maximalIdeal R) (r : AdjoinRoot Q)
    (hr : adjoinRootEval Q (0 : ResidueField R) (aeval_zero_res (hlow 0 hpos)) r ≠ 0) : IsUnit r := by
  by_contra hu
  have hne : Ideal.span {r} ≠ ⊤ := fun h => hu (Ideal.span_singleton_eq_top.1 h)
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
  have hrM : r ∈ M := hle (Ideal.mem_span_singleton_self r)
  have := integral hm
  have hcm : Ideal.comap (algebraMap R (AdjoinRoot Q)) M = maximalIdeal R :=
    IsLocalRing.eq_maximalIdeal (CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal M)
  let j : ResidueField R →+* AdjoinRoot Q ⧸ M := Ideal.Quotient.lift (maximalIdeal R)
    ((Ideal.Quotient.mk M).comp (algebraMap R (AdjoinRoot Q))) (fun a ha => by
      rw [← hcm] at ha
      exact Ideal.Quotient.eq_zero_iff_mem.2 ha)
  let jA : ResidueField R →ₐ[R] AdjoinRoot Q ⧸ M := { j with commutes' := fun a => Ideal.Quotient.lift_mk _ _ _ }
  have hroot : AdjoinRoot.root Q ∈ M := by
    refine root_mem hm hpos M (fun i hi => ?_) ?_
    · rw [← Ideal.mem_comap, hcm]; exact hlow i hi
    · rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  have hext : Ideal.Quotient.mkₐ R M = jA.comp (adjoinRootEval Q (0 : ResidueField R) (aeval_zero_res (hlow 0 hpos))) := by
    apply AdjoinRoot.algHom_ext
    rw [AlgHom.comp_apply, adjoinRootEval_root, map_zero, Ideal.Quotient.mkₐ_eq_mk]
    exact Ideal.Quotient.eq_zero_iff_mem.2 hroot
  have h1 : jA (adjoinRootEval Q (0 : ResidueField R) (aeval_zero_res (hlow 0 hpos)) r) = 0 := by
    rw [← AlgHom.comp_apply, ← hext, Ideal.Quotient.mkₐ_eq_mk]
    exact Ideal.Quotient.eq_zero_iff_mem.2 hrM
  have : Nontrivial (AdjoinRoot Q ⧸ M) := Ideal.Quotient.nontrivial_iff.2 hM.ne_top
  exact hr ((map_eq_zero_iff j j.injective).1 h1)

theorem eq_zero_of_eval {R : Type} [CommRing R] [IsDomain R] {Q : R[X]} (hm : Q.Monic) (hpos : 0 < Q.natDegree)
    (Z : Finset R) (hZ : Z.card = Q.natDegree) (hr : ∀ a ∈ Z, aeval a Q = 0) (x : AdjoinRoot Q)
    (hx : ∀ (a : R) (ha : a ∈ Z), adjoinRootEval Q a (hr a ha) x = 0) : x = 0 := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
  have hq : AdjoinRoot.mk Q (p %ₘ Q) = AdjoinRoot.mk Q p := by
    rw [← AdjoinRoot.modByMonicHom_mk hm]; exact AdjoinRoot.mk_leftInverse hm _
  have hq0 : p %ₘ Q = 0 := by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ Z (fun a ha => ?_) ?_
    · have := hx a ha
      rw [← hq, adjoinRootEval_mk, coe_aeval_eq_eval] at this
      exact this
    · rw [hZ]
      have h1 : Q ≠ 1 := fun h => by rw [h, natDegree_one] at hpos; exact lt_irrefl 0 hpos
      exact natDegree_modByMonic_lt _ hm h1
  rw [← hq, hq0, map_zero]

theorem coeff_one_assoc {R : Type} [CommRing R] [IsDomain R] {Q : R[X]} (hm : Q.Monic) (Z : Finset R)
    (hZ : Z.card = Q.natDegree) (hr : ∀ a ∈ Z, aeval a Q = 0) (h0 : (0 : R) ∈ Z) (z : R)
    (hz : ∀ a ∈ Z, a ≠ 0 → Associated a z) : Associated (Q.coeff 1) (z ^ (Q.natDegree - 1)) := by
  classical
  have hle : Z.val ≤ Q.roots := by
    refine (Multiset.le_iff_subset Z.nodup).2 fun a ha => ?_
    rw [mem_roots hm.ne_zero, IsRoot]
    have := hr a ha
    rwa [coe_aeval_eq_eval] at this
  have heq : Z.val = Q.roots := Multiset.eq_of_le_of_card_le hle (by
    rw [Finset.card_val, hZ]; exact card_roots' Q)
  have hprod : ∏ a ∈ Z, (X - C a) = Q := by
    rw [Finset.prod_eq_multiset_prod, heq]
    exact prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm (by rw [← heq, Finset.card_val, hZ])
  rw [← Finset.insert_erase h0, Finset.prod_insert (Finset.notMem_erase 0 Z), C_0, sub_zero] at hprod
  have hc : (Z.erase 0).card = Q.natDegree - 1 := by rw [Finset.card_erase_of_mem h0, hZ]
  have hQ1 : Q.coeff 1 = ∏ a ∈ Z.erase 0, eval 0 (X - C a) := by
    rw [← hprod, coeff_X_mul, coeff_zero_eq_eval_zero, eval_prod]
  rw [hQ1, ← hc, ← Finset.prod_const]
  refine Associated.prod _ _ _ fun a ha => ?_
  rw [eval_sub, eval_X, eval_C, zero_sub]
  exact (hz a (Finset.mem_of_mem_erase ha) (Finset.ne_of_mem_erase ha)).neg_left

end AdjoinRootEvaluation
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open Polynomial IsLocalRing
noncomputable section
namespace UnitaryVanishing
namespace TeichmullerLift

theorem mu_inj {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R] {n : ℕ} (hn : (n : ResidueField R) ≠ 0)
    {ζ ζ' : R} (h1 : ζ ^ n = 1) (h2 : ζ' ^ n = 1) (he : residue R ζ = residue R ζ') : ζ = ζ' := by
  by_contra hne
  have hs : (∑ i ∈ Finset.range n, ζ ^ i * ζ' ^ (n - 1 - i)) = 0 := by
    have := geom_sum₂_mul ζ ζ' n
    rw [h1, h2, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hne)
  have hr := congrArg (residue R) hs
  simp only [map_sum, map_mul, map_pow, ← he, map_zero] at hr
  rw [geom_sum₂_self] at hr
  have hu : residue R ζ ^ n = 1 := by rw [← map_pow, h1, map_one]
  have hnz : residue R ζ ≠ 0 := fun h => by
    rw [h, zero_pow (by rintro rfl; exact hn (by simp))] at hu; exact zero_ne_one hu
  exact (mul_ne_zero hn (pow_ne_zero _ hnz)) hr

variable {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (𝒪 : ValuationSubring Ω)

theorem teich_ex {n : ℕ} (hn : 0 < n) (hnk : (n : ResidueField 𝒪) ≠ 0) (y : ResidueField 𝒪) (hy : y ^ n = 1) :
    ∃ ζ : 𝒪, ζ ^ n = 1 ∧ residue 𝒪 ζ = y := by
  classical
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω n
  have hi : IsIntegral 𝒪 ζ := ⟨X ^ n - C 1, monic_X_pow_sub_C 1 hn.ne', by simp [hζ.pow_eq_one]⟩
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.1 hi
  have hzp : IsPrimitiveRoot z n := by
    rw [← hz] at hζ
    exact hζ.of_map_of_injective (FaithfulSMul.algebraMap_injective 𝒪 Ω)
  have hcard := hzp.card_nthRootsFinset
  have hinj : Set.InjOn (residue 𝒪) (nthRootsFinset n (1 : 𝒪) : Set 𝒪) := fun a ha b hb he =>
    mu_inj hnk ((mem_nthRootsFinset hn 1).1 ha) ((mem_nthRootsFinset hn 1).1 hb) he
  have hsub : (nthRootsFinset n (1 : 𝒪)).image (residue 𝒪) ⊆ nthRootsFinset n (1 : ResidueField 𝒪) := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
    rw [mem_nthRootsFinset hn] at ha ⊢
    rw [← map_pow, ha, map_one]
  have heq := Finset.eq_of_subset_of_card_le hsub (by
    rw [Finset.card_image_of_injOn hinj, hcard]
    exact (Multiset.toFinset_card_le _).trans (card_nthRoots n 1))
  have hy' : y ∈ nthRootsFinset n (1 : ResidueField 𝒪) := (mem_nthRootsFinset hn 1).2 hy
  rw [← heq] at hy'
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hy'
  exact ⟨a, (mem_nthRootsFinset hn 1).1 ha, rfl⟩

variable {l : ℕ} [Fact l.Prime] [CharP (ResidueField 𝒪) l]

theorem sub_one_ne : ((l - 1 : ℕ) : ResidueField 𝒪) ≠ 0 := by
  rw [Nat.cast_sub (Fact.out : l.Prime).one_lt.le, CharP.cast_eq_zero, Nat.cast_one, zero_sub]
  exact neg_ne_zero.2 one_ne_zero

theorem cast_pow (j : ZMod l) (hj : j ≠ 0) : (ZMod.castHom (dvd_refl l) (ResidueField 𝒪) j) ^ (l - 1) = 1 := by
  rw [← map_pow, ZMod.pow_card_sub_one_eq_one hj, map_one]

def teich (j : ZMod l) : 𝒪 :=
  if hj : j = 0 then 0 else Classical.choose (teich_ex 𝒪 (Nat.sub_pos_of_lt (Fact.out : l.Prime).one_lt)
    (sub_one_ne 𝒪) _ (cast_pow 𝒪 j hj))

theorem teich_spec (j : ZMod l) : residue 𝒪 (teich 𝒪 j) = ZMod.castHom (dvd_refl l) (ResidueField 𝒪) j ∧
    (j ≠ 0 → teich 𝒪 j ^ (l - 1) = 1) := by
  unfold teich
  split_ifs with hj
  · exact ⟨by rw [hj, map_zero, map_zero], fun h => absurd hj h⟩
  · have := Classical.choose_spec (teich_ex 𝒪 (Nat.sub_pos_of_lt (Fact.out : l.Prime).one_lt)
      (sub_one_ne 𝒪) _ (cast_pow 𝒪 j hj))
    exact ⟨this.2, fun _ => this.1⟩

theorem teich_zero : teich 𝒪 (0 : ZMod l) = 0 := by simp [teich]

theorem teich_mul (j k : ZMod l) : teich 𝒪 (j * k) = teich 𝒪 j * teich 𝒪 k := by
  by_cases hj : j = 0
  · rw [hj, zero_mul, teich_zero, zero_mul]
  by_cases hk : k = 0
  · rw [hk, mul_zero, teich_zero, mul_zero]
  have hjk : j * k ≠ 0 := mul_ne_zero hj hk
  refine mu_inj (sub_one_ne 𝒪) ((teich_spec 𝒪 _).2 hjk) ?_ ?_
  · rw [mul_pow, (teich_spec 𝒪 j).2 hj, (teich_spec 𝒪 k).2 hk, one_mul]
  · rw [map_mul, (teich_spec 𝒪 _).1, (teich_spec 𝒪 _).1, (teich_spec 𝒪 _).1, map_mul]

end TeichmullerLift
end UnitaryVanishing
end
end
