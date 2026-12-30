import Gln.Reciprocity.RegularWeight.Families.WeightFlag.MonomialSpan
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Reciprocity.RegularWeight.Families.Classicality.TwistedExponents
section

noncomputable section
namespace PhiModuleTheory.O.UnipotentLeftTranslation
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.GoodLowerTriangular ChangeOfWeight.MinorMonomialLattice Matrix MvPolynomial Finset

variable {F : Type} [Field F] {O : Subring F} {L : LocalDataAtP O} (D : Finset L.Emb)
  (lam : L.Emb → Fin L.m → ℤ)

theorem monomialWeightBlock_finite (ν : D → Fin L.m → ℤ) : Module.Finite O (monomialWeightBlock lam ν) :=
  Module.Finite.iff_fg.2 (Submodule.fg_span (Set.finite_range _))

def weightBlockBasis (hP : IsPrincipalIdealRing O) (ν : D → Fin L.m → ℤ) : Σ n : ℕ, Module.Basis (Fin n) O (monomialWeightBlock lam ν) := by
  haveI := hP; haveI := monomialWeightBlock_finite D lam ν
  exact Module.basisOfFiniteTypeTorsionFree' (R := O) (M := monomialWeightBlock lam ν)

def topMonomialInSpan : spanV D lam O := ⟨classicalMonomialPoly O lam (topMonomialIndex lam), Submodule.subset_span ⟨_, rfl⟩⟩

def weightBlockDecomposition : spanV D lam O →ₗ[O] O × ((ν : wtSet D lam) → monomialWeightBlock lam ν.1) :=
  LinearMap.prod ((lcoeff O 0).comp (spanV D lam O).subtype)
    (LinearMap.pi fun ν => ((comp ν.1).comp (spanV D lam O).subtype).codRestrict (monomialWeightBlock lam ν.1)
      fun Q => comp_mem lam ν.1 Q.2)

def weightBlockSumMap : O × ((ν : wtSet D lam) → monomialWeightBlock lam ν.1) →ₗ[O] spanV D lam O where
  toFun x := ⟨x.1 • classicalMonomialPoly O lam (topMonomialIndex lam) + ∑ ν, (x.2 ν : MvPolynomial (D × UnipotentCoordinates.PositiveRoot L.m) O),
    add_mem (Submodule.smul_mem _ _ (topMonomialInSpan D lam).2)
      (Submodule.sum_mem _ fun ν _ => monomialWeightBlock_le_monomialSpan lam ν.1 (x.2 ν).2)⟩
  map_add' x y := by
    apply Subtype.ext
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Submodule.coe_add, add_smul, Finset.sum_add_distrib]
    abel
  map_smul' a x := by
    apply Subtype.ext
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Submodule.coe_smul, RingHom.id_apply, smul_add,
      Finset.smul_sum, smul_eq_mul, mul_smul]

theorem coe_weightBlockSumMap (x : O × ((ν : wtSet D lam) → monomialWeightBlock lam ν.1)) :
    (weightBlockSumMap D lam x : MvPolynomial (D × UnipotentCoordinates.PositiveRoot L.m) O) = x.1 • classicalMonomialPoly O lam (topMonomialIndex lam) + ∑ ν, (x.2 ν : MvPolynomial (D × UnipotentCoordinates.PositiveRoot L.m) O) := by
  rfl

theorem weightBlockDecomposition_comp_weightBlockSumMap : weightBlockDecomposition D lam ∘ₗ weightBlockSumMap D lam = LinearMap.id := by
  classical
  refine LinearMap.ext fun x => ?_
  have hb := coe_weightBlockSumMap D lam x
  refine Prod.ext ?_ (funext fun ν => Subtype.ext ?_)
  · show lcoeff O 0 (weightBlockSumMap D lam x : MvPolynomial (D × UnipotentCoordinates.PositiveRoot L.m) O) = x.1
    rw [CompatibilityTheory.MvPolynomial.lcoeff_apply, hb, CompatibilityTheory.MvPolynomial.coeff_add, CompatibilityTheory.MvPolynomial.coeff_smul, ← CompatibilityTheory.MvPolynomial.constantCoeff_eq, cc_top, smul_eq_mul, mul_one,
      map_sum, Finset.sum_eq_zero, add_zero]
    intro ν _
    exact cc_hom ((mem_weightedHomogeneousSubmodule _ _ _ _).1 (monomialWeightBlock_le_weightedHomogeneous lam ν.1 (x.2 ν).2)) (mem_erase.1 ν.2).1
  · show comp ν.1 (weightBlockSumMap D lam x : MvPolynomial (D × UnipotentCoordinates.PositiveRoot L.m) O) = (x.2 ν : MvPolynomial (D × UnipotentCoordinates.PositiveRoot L.m) O)
    rw [hb, map_add, map_smul, component_classicalMonomialPoly, if_neg, smul_zero, zero_add, map_sum]
    · simp_rw [component_of_mem_monomialWeightBlock lam ν.1 _ (x.2 _).2]
      rw [Finset.sum_eq_single ν]
      · simp
      · intro b _ hb'
        rw [if_neg (fun h => hb' (Subtype.ext h).symm)]
      · simp
    · rw [classicalMonomialWeight_top]; exact (mem_erase.1 ν.2).1

theorem weightBlockSumMap_comp_weightBlockDecomposition : weightBlockSumMap D lam ∘ₗ weightBlockDecomposition D lam = LinearMap.id := by
  refine LinearMap.ext fun Q => Subtype.ext ?_
  show (weightBlockSumMap D lam (weightBlockDecomposition D lam Q) : MvPolynomial (D × UnipotentCoordinates.PositiveRoot L.m) O) = Q
  rw [coe_weightBlockSumMap]
  conv_rhs => rw [decomp lam Q.2]
  simp only [weightBlockDecomposition, LinearMap.prod_apply, LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
    lcoeff_apply, LinearMap.pi_apply, LinearMap.codRestrict_apply, constantCoeff_eq]
  congr 1
  exact (Finset.sum_coe_sort (wtSet D lam) fun ν => comp ν (Q : MvPolynomial (D × UnipotentCoordinates.PositiveRoot L.m) O))

def wtEq : spanV D lam O ≃ₗ[O] O × ((ν : wtSet D lam) → monomialWeightBlock lam ν.1) :=
  LinearEquiv.ofLinear (weightBlockDecomposition D lam) (weightBlockSumMap D lam) (weightBlockDecomposition_comp_weightBlockSumMap D lam) (weightBlockSumMap_comp_weightBlockDecomposition D lam)

end PhiModuleTheory.O.UnipotentLeftTranslation
end
end
section

noncomputable section
namespace PhiModuleTheory.O.UnipotentLeftTranslation
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.GoodLowerTriangular ChangeOfWeight.MinorMonomialLattice Matrix MvPolynomial Finset

variable {F : Type} [Field F] {O : Subring F} {L : LocalDataAtP O} (D : Finset L.Emb)
  (lam : L.Emb → Fin L.m → ℤ) (hP : IsPrincipalIdealRing O)

abbrev weightBasisIndex : Type := Unit ⊕ (Σ ν : wtSet D lam, Fin (weightBlockBasis D lam hP ν.1).1)

def monomialSpanWeightBasis : Module.Basis (weightBasisIndex D lam hP) O (spanV D lam O) :=
  ((Module.Basis.singleton Unit O).prod (Pi.basis fun ν : wtSet D lam => (weightBlockBasis D lam hP ν.1).2)).map (wtEq D lam).symm

def wtJ : weightBasisIndex D lam hP → D → Fin L.m → ℤ := Sum.elim (fun _ => 0) (fun p => p.1.1)

theorem repr_inl (Q : spanV D lam O) :
    (monomialSpanWeightBasis D lam hP).repr Q (Sum.inl ()) = constantCoeff (Q : MvPolynomial (D × UnipotentCoordinates.PositiveRoot L.m) O) := by
  rw [monomialSpanWeightBasis, Module.Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_symm, Module.Basis.prod_repr_inl,
    Module.Basis.singleton_repr, constantCoeff_eq]
  rfl

theorem repr_inr (Q : spanV D lam O) (ν : wtSet D lam) (i : Fin (weightBlockBasis D lam hP ν.1).1) :
    (monomialSpanWeightBasis D lam hP).repr Q (Sum.inr ⟨ν, i⟩) =
      (weightBlockBasis D lam hP ν.1).2.repr ⟨comp ν.1 (Q : MvPolynomial (D × UnipotentCoordinates.PositiveRoot L.m) O), comp_mem lam ν.1 Q.2⟩ i := by
  rw [monomialSpanWeightBasis, Module.Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_symm, Module.Basis.prod_repr_inr,
    Pi.basis_repr]
  rfl

theorem monomialSpanWeightBasis_inl : (monomialSpanWeightBasis D lam hP (Sum.inl ()) : MvPolynomial (D × UnipotentCoordinates.PositiveRoot L.m) O) = classicalMonomialPoly O lam (topMonomialIndex lam) := by
  rw [monomialSpanWeightBasis, Module.Basis.map_apply, Module.Basis.prod_apply]
  show (weightBlockSumMap D lam _ : MvPolynomial (D × UnipotentCoordinates.PositiveRoot L.m) O) = _
  rw [coe_weightBlockSumMap]
  simp

theorem monomialSpanWeightBasis_inr (ν : wtSet D lam) (i : Fin (weightBlockBasis D lam hP ν.1).1) :
    (monomialSpanWeightBasis D lam hP (Sum.inr ⟨ν, i⟩) : MvPolynomial (D × UnipotentCoordinates.PositiveRoot L.m) O) = ((weightBlockBasis D lam hP ν.1).2 i : MvPolynomial _ O) := by
  classical
  rw [monomialSpanWeightBasis, Module.Basis.map_apply, Module.Basis.prod_apply]
  show (weightBlockSumMap D lam _ : MvPolynomial (D × UnipotentCoordinates.PositiveRoot L.m) O) = _
  rw [coe_weightBlockSumMap]
  simp only [Sum.elim_inr, Function.comp_apply, LinearMap.inr_apply, zero_smul, zero_add, Pi.basis_apply]
  rw [Finset.sum_eq_single ν]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

theorem monomialSpanWeightBasis_mem_weightBlock (j : weightBasisIndex D lam hP) :
    (monomialSpanWeightBasis D lam hP j : MvPolynomial (D × UnipotentCoordinates.PositiveRoot L.m) O) ∈ monomialWeightBlock lam (wtJ D lam hP j) := by
  rcases j with ⟨⟩ | ⟨ν, i⟩
  · rw [monomialSpanWeightBasis_inl]
    exact Submodule.subset_span ⟨⟨topMonomialIndex lam, classicalMonomialWeight_top lam⟩, rfl⟩
  · rw [monomialSpanWeightBasis_inr]
    exact ((weightBlockBasis D lam hP ν.1).2 i).2

theorem tri_coord (d : O) (j j' : weightBasisIndex D lam hP) (R : spanV D lam O)
    (hR : ∀ ν, weightSortKey ν ≤ weightSortKey (wtJ D lam hP j) → comp ν (R : MvPolynomial (D × UnipotentCoordinates.PositiveRoot L.m) O) = 0)
    (hjj : weightSortKey (wtJ D lam hP j') ≤ weightSortKey (wtJ D lam hP j)) :
    (monomialSpanWeightBasis D lam hP).repr (d • monomialSpanWeightBasis D lam hP j + R) j' = if j' = j then d else 0 := by
  classical
  have h0 : (monomialSpanWeightBasis D lam hP).repr R j' = 0 := by
    rcases j' with ⟨⟩ | ⟨ν, i⟩
    · rw [repr_inl, CompatibilityTheory.MvPolynomial.constantCoeff_eq]
      have h1 := hR 0 (by simpa [wtJ] using hjj)
      have h2 := CompatibilityTheory.MvPolynomial.coeff_weightedHomogeneousComponent (w := wVar (ι := D) (m := L.m)) (n := (0 : D → Fin L.m → ℤ))
        (φ := (R : MvPolynomial (D × UnipotentCoordinates.PositiveRoot L.m) O)) 0
      rw [map_zero, if_pos rfl] at h2
      rw [← h2]
      show coeff 0 (comp 0 (R : MvPolynomial (D × UnipotentCoordinates.PositiveRoot L.m) O)) = 0
      rw [h1, CompatibilityTheory.MvPolynomial.coeff_zero]
    · rw [repr_inr]
      have h1 := hR ν.1 hjj
      have : (⟨comp ν.1 (R : MvPolynomial (D × UnipotentCoordinates.PositiveRoot L.m) O), comp_mem lam ν.1 R.2⟩ : monomialWeightBlock lam ν.1) = 0 :=
        Subtype.ext h1
      rw [this, map_zero, Finsupp.zero_apply]
  rw [map_add, map_smul, Module.Basis.repr_self, Finsupp.add_apply, h0, add_zero, Finsupp.smul_apply,
    Finsupp.single_apply, smul_eq_mul]
  split_ifs with h1 h2 h2
  · simp
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · simp

theorem exists_monomialWeight_eq_indexWeight (j : weightBasisIndex D lam hP) : ∃ c : EmbeddingMonomialIndex L D lam, classicalMonomialWeight lam c = wtJ D lam hP j := by
  rcases j with ⟨⟩ | ⟨ν, i⟩
  · exact ⟨topMonomialIndex lam, classicalMonomialWeight_top lam⟩
  · obtain ⟨c, -, hc⟩ := mem_image.1 (mem_erase.1 ν.2).2
    exact ⟨c, hc⟩

theorem weightSortKey_indexWeight_pos (j : weightBasisIndex D lam hP) (hj : j ≠ Sum.inl ()) : 0 < weightSortKey (wtJ D lam hP j) := by
  rcases j with ⟨⟩ | ⟨ν, i⟩
  · exact absurd rfl hj
  · obtain ⟨c, -, hc⟩ := mem_image.1 (mem_erase.1 ν.2).2
    have hne := (mem_erase.1 ν.2).1
    show 0 < weightSortKey ν.1
    rw [← hc]
    rcases lt_or_eq_of_le (keyW_monW_nonneg lam c) with h | h
    · exact h
    · have := eq_topMonomialIndex_of_weightSortKey_eq_zero lam h.symm
      subst this
      exact absurd (by rw [← hc, classicalMonomialWeight_top]) hne

end PhiModuleTheory.O.UnipotentLeftTranslation
end
end
section

noncomputable section
namespace PhiModuleTheory.O.UnipotentLeftTranslation
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.GoodLowerTriangular ChangeOfWeight.MinorMonomialLattice ChangeOfWeight.LoFn Matrix MvPolynomial Finset PhiModuleTheory.D PhiModuleTheory.O.UniformizerExponentSign PhiModuleTheory.O.DiagonalExponent

variable {F : Type} [Field F] {O : Subring F} [IsLocalRing O] {L : LocalDataAtP O} {s : ℕ} {D : Finset L.Emb}

theorem zpow_sum₀ {ι : Type} (t : Finset ι) {a : F} (ha : a ≠ 0) (f : ι → ℤ) :
    a ^ (∑ i ∈ t, f i) = ∏ i ∈ t, a ^ f i := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert j t hj ih => rw [sum_insert hj, prod_insert hj, zpow_add₀ ha, ih]

theorem coe_units_zpow (u : Oˣ) (n : ℤ) : (((u ^ n : Oˣ) : O) : F) = ((u : O) : F) ^ n := by
  have h := Units.val_zpow_eq_zpow_val (Units.map O.subtype.toMonoidHom u) n
  rw [← map_zpow, Units.coe_map, Units.coe_map] at h
  exact h

theorem coe_units_prod {ι : Type} (t : Finset ι) (u : ι → Oˣ) :
    (((∏ i ∈ t, u i : Oˣ) : O) : F) = ∏ i ∈ t, ((u i : O) : F) := by
  rw [Units.coe_prod]
  exact map_prod O.subtype _ _

theorem low_dec (hh : Hyp L s) (hU : LowUp L s D) {γ : L.IntegralMatrix₂} (hγ : γ ∈ L.IwahoriTorusMonoid) (q : Pt L s D) (e : D)
    (i : Fin L.m) : lowB γ q e i i =
      (((lowerDiagonalUnits γ q (e, i) : Oˣ) : O) : F) * ((L.τ e L.ϖp : O) : F) ^ (kDiag γ q e i) := by
  obtain ⟨u, k, h⟩ := hU γ hγ q e i
  show _ = ((upart (L.τ e L.ϖp) (lowB γ q e i i) : O) : F) * _ ^ uniformizerExponent (L.τ e L.ϖp) (lowB γ q e i i)
  rw [h, upart_eq (embedding_uniformizer_ne_zero hh e) (hh.hτu e), uniformizerExponent_eq (embedding_uniformizer_ne_zero hh e) (hh.hτu e)]

theorem diagonalExponent_eq_of_points (hh : Hyp L s) (hU : LowUp L s D) {γ : L.IntegralMatrix₂} (hγ : γ ∈ L.IwahoriTorusMonoid) (q q' : Pt L s D) (e : D)
    (i : Fin L.m) : kDiag γ q e i = kDiag γ q' e i := by
  induction hγ using Submonoid.closure_induction generalizing q q' with
  | mem x hx =>
    rcases hx with hx | ⟨d, n, hd, hn, rfl⟩
    · rw [kDiag_eq_zero_of_mem_iwahori hh hx, kDiag_eq_zero_of_mem_iwahori hh hx]
    · simp only [kDiag, IwahoriMonoidCharacter.tor_low hh.hJ hh.hϖ hh.hτ hh.hτu hd hn]
  | one => rw [kDiag_one hh, kDiag_one hh]
  | mul x y hx hy ihx ihy =>
    rw [kDiag_mul hh hU hx hy, kDiag_mul hh hU hx hy, ihx (ptAct y q) (ptAct y q'), ihy q q']

theorem det_low (hh : Hyp L s) {γ : L.IntegralMatrix₂} (hγ : γ ∈ L.IwahoriTorusMonoid) (q : Pt L s D) (e : D) :
    ∏ i, lowB γ q e i i = (embeddedMatrix γ e).det := by
  obtain ⟨h1, h2⟩ := (monoid_action_lower_cocycle hh.hJ hh.hϖ hh.hτ hh.hτu (S := D)).2.2 γ hγ q e
  have hd : ∀ q' : Pt L s D, (PointMatrix q' e).det = 1 := fun q' => by
    rw [ChangeOfWeight.LoCm.pointMatrix_eq_omap_pointMatrixIntegral, omap, ← RingHom.map_det, ChangeOfWeight.LowerUpperIntegrality.det_uni (ChangeOfWeight.LoCm.pointMatrixIntegral_uni q' e), map_one]
  have := congrArg Matrix.det h1
  rw [det_mul, det_mul, hd, hd, mul_one, one_mul, det_of_isLowerTriangular _ h2.1] at this
  exact this.symm

theorem coe_algebraicWeightCharacter (lam : L.Emb → Fin L.m → ℤ) (u : D × Fin L.m → Oˣ) :
    (((ChangeOfWeight.LoCm.algebraicWeightChar lam D u : Oˣ) : O) : F) = ∏ x : D × Fin L.m, ((u x : O) : F) ^ lam x.1 x.2.rev := by
  show (((∏ x, u x ^ lam x.1 x.2.rev : Oˣ) : O) : F) = _
  rw [coe_units_prod]
  exact Finset.prod_congr rfl fun x _ => coe_units_zpow _ _

end PhiModuleTheory.O.UnipotentLeftTranslation
end
end
section

noncomputable section
namespace PhiModuleTheory.O.UnipotentLeftTranslation
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.GoodLowerTriangular ChangeOfWeight.MinorMonomialLattice Matrix MvPolynomial Finset

variable {F : Type} [Field F] {O : Subring F} {L : LocalDataAtP O} {D : Finset L.Emb}
  (lam : L.Emb → Fin L.m → ℤ)

def minorRowCount (c : EmbeddingMonomialIndex L D lam) (e : D) (i : Fin L.m) : ℕ :=
  ∑ k : Fin L.m, ∑ r : Fin (wMult (lam e) k), ∑ a, if i = sortedEnum (c e k r) a then 1 else 0

theorem prod_enum_pow {R : Type} [CommRing R] {m k : ℕ} (f : Fin m → R) (I : CardSubset m k) :
    ∏ a, f (sortedEnum I a) = ∏ i, f i ^ (∑ a, if i = sortedEnum I a then 1 else 0) := by
  simp_rw [← Finset.prod_pow_eq_pow_sum]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun a _ => ?_
  simp [pow_ite]

theorem cauchyBinetCoeff_self_of_lowerTriangular {R : Type} [CommRing R] {b : D → Matrix (Fin L.m) (Fin L.m) R}
    (hb : ∀ e, (b e).IsLowerTriangular) (c : EmbeddingMonomialIndex L D lam) :
    cauchyBinetCoeff lam b c c = ∏ e, ∏ i, b e i i ^ minorRowCount lam c e i := by
  simp only [cauchyBinetCoeff, minorRowCount]
  refine Finset.prod_congr rfl fun e _ => ?_
  simp_rw [← Finset.prod_pow_eq_pow_sum]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun r _ => ?_
  rw [cmin_self_of_isLowerTriangular (hb e), prod_enum_pow (fun i => b e i i)]
  simp_rw [← Finset.prod_pow_eq_pow_sum]

theorem minorRowCount_top_eq_sum (e : D) (i : Fin L.m) :
    (minorRowCount lam (topMonomialIndex lam) e i : ℤ) = ∑ k : Fin L.m, ∑ _r : Fin (wMult (lam e) k),
      (if L.m - ((k : ℕ) + 1) ≤ (i : ℕ) then 1 else 0 : ℤ) := by
  simp only [minorRowCount, topMonomialIndex, enum_lastIndicesSubset]
  push_cast
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun r _ => ?_
  rw [← sum_last_ind k.isLt i]

theorem monW_eq_minorRowCount_sub (c : EmbeddingMonomialIndex L D lam) (e : D) (i : Fin L.m) :
    classicalMonomialWeight lam c e i = (minorRowCount lam (topMonomialIndex lam) e i : ℤ) - (minorRowCount lam c e i : ℤ) := by
  rw [classicalMonomialWeight_apply, minorRowCount_top_eq_sum, minorRowCount]
  push_cast
  simp only [Finset.sum_sub_distrib]

theorem minorRowCount_top_rev (hlam : ∀ e, Antitone (lam e)) (e : D) (j : Fin L.m) :
    (minorRowCount lam (topMonomialIndex lam) e j.rev : ℤ) = lam e j - wDet (lam e) := by
  rw [minorRowCount_top_eq_sum, ← sum_wMult_eq_sub_wDet (lam e) (hlam e) (L.m - 1 - j) j (by have := j.2; omega), ← sum_ind]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun r _ => ?_
  exact ind_rev j k

end PhiModuleTheory.O.UnipotentLeftTranslation
end
end
section

noncomputable section
namespace PhiModuleTheory.O.UnipotentLeftTranslation
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.GoodLowerTriangular ChangeOfWeight.MinorMonomialLattice ChangeOfWeight.LoFn Matrix MvPolynomial Finset PhiModuleTheory.D PhiModuleTheory.O.UniformizerExponentSign PhiModuleTheory.O.DiagonalExponent

variable {F : Type} [Field F] {O : Subring F} [IsLocalRing O] {L : LocalDataAtP O} {s : ℕ} {D : Finset L.Emb}
  (lam : L.Emb → Fin L.m → ℤ)

def algebraicWeightAtPoint (γ : L.IntegralMatrix₂) (q : Pt L s D) : F := ((ChangeOfWeight.LoCm.algebraicWeightChar lam D (lowerDiagonalUnits γ q) : O) : F)

def dTop (γ : L.IntegralMatrix₂) (q : Pt L s D) : F := cauchyBinetCoeff lam (lowB γ q) (topMonomialIndex lam) (topMonomialIndex lam)

def lowerDiagonalUnitPart (γ : L.IntegralMatrix₂) (q : Pt L s D) (e : D) (i : Fin L.m) : F := (((lowerDiagonalUnits γ q (e, i) : Oˣ) : O) : F)

theorem lowerDiagonalUnitPart_ne_zero (γ : L.IntegralMatrix₂) (q : Pt L s D) (e : D) (i : Fin L.m) : lowerDiagonalUnitPart γ q e i ≠ 0 := fun h =>
  (lowerDiagonalUnits γ q (e, i)).ne_zero (Subtype.ext h)

theorem algebraicWeightAtPoint_eq_prod (γ : L.IntegralMatrix₂) (q : Pt L s D) : algebraicWeightAtPoint lam γ q = ∏ e : D, ∏ i, lowerDiagonalUnitPart γ q e i ^ lam e i.rev := by
  rw [algebraicWeightAtPoint, coe_algebraicWeightCharacter, Fintype.prod_prod_type]
  rfl

theorem low_lower (hh : Hyp L s) {γ : L.IntegralMatrix₂} (hγ : γ ∈ L.IwahoriTorusMonoid) (q : Pt L s D) (e : D) :
    (lowB γ q e).IsLowerTriangular :=
  ((monoid_action_lower_cocycle hh.hJ hh.hϖ hh.hτ hh.hτu (S := D)).2.2 γ hγ q e).2.1

theorem cauchyBinetCoeff_lowerFactor_self (hh : Hyp L s) (hU : LowUp L s D) {γ : L.IntegralMatrix₂} (hγ : γ ∈ L.IwahoriTorusMonoid) (q : Pt L s D)
    (c : EmbeddingMonomialIndex L D lam) : cauchyBinetCoeff lam (lowB γ q) c c =
      ∏ e : D, ∏ i, (lowerDiagonalUnitPart γ q e i * ((L.τ e L.ϖp : O) : F) ^ kDiag γ q e i) ^ minorRowCount lam c e i := by
  rw [cauchyBinetCoeff_self_of_lowerTriangular lam (low_lower hh hγ q) c]
  simp only [low_dec hh hU hγ q]
  rfl

theorem uprod_const (hh : Hyp L s) (hU : LowUp L s D) {γ : L.IntegralMatrix₂} (hγ : γ ∈ L.IwahoriTorusMonoid) (q p : Pt L s D) (e : D) :
    ∏ i, lowerDiagonalUnitPart γ q e i = ∏ i, lowerDiagonalUnitPart γ p e i := by
  have hq := det_low hh hγ q e
  have hp := det_low hh hγ p e
  simp only [low_dec hh hU hγ, Finset.prod_mul_distrib] at hq hp
  rw [← hp] at hq
  have hk : ∏ i, ((L.τ e L.ϖp : O) : F) ^ kDiag γ q e i = ∏ i, ((L.τ e L.ϖp : O) : F) ^ kDiag γ p e i :=
    Finset.prod_congr rfl fun i _ => by rw [diagonalExponent_eq_of_points hh hU hγ q p e i]
  rw [hk] at hq
  exact mul_right_cancel₀ (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (embedding_uniformizer_ne_zero hh e)) hq

theorem ratio_const (hh : Hyp L s) (hU : LowUp L s D) (hlam : ∀ e, Antitone (lam e)) {γ : L.IntegralMatrix₂}
    (hγ : γ ∈ L.IwahoriTorusMonoid) (q p : Pt L s D) : algebraicWeightAtPoint lam γ q * dTop lam γ p = algebraicWeightAtPoint lam γ p * dTop lam γ q := by
  have hL : ∀ e : D, ∀ i : Fin L.m, lam e i.rev = (minorRowCount lam (topMonomialIndex lam) e i : ℤ) + wDet (lam e) := fun e i => by
    have := minorRowCount_top_rev lam hlam e i.rev
    rw [Fin.rev_rev] at this
    linarith
  have hK : ∀ x : Pt L s D, algebraicWeightAtPoint lam γ x =
      (∏ e : D, ∏ i, lowerDiagonalUnitPart γ x e i ^ minorRowCount lam (topMonomialIndex lam) e i) * ∏ e : D, (∏ i, lowerDiagonalUnitPart γ x e i) ^ wDet (lam e) := by
    intro x
    rw [algebraicWeightAtPoint_eq_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun e _ => ?_
    rw [← Finset.prod_zpow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hL, zpow_add₀ (lowerDiagonalUnitPart_ne_zero γ x e i), zpow_natCast]
  have hD : ∀ x : Pt L s D, dTop lam γ x = (∏ e : D, ∏ i, lowerDiagonalUnitPart γ x e i ^ minorRowCount lam (topMonomialIndex lam) e i) *
      ∏ e : D, ∏ i, (((L.τ e L.ϖp : O) : F) ^ kDiag γ x e i) ^ minorRowCount lam (topMonomialIndex lam) e i := by
    intro x
    rw [dTop, cauchyBinetCoeff_lowerFactor_self lam hh hU hγ, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun e _ => ?_
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => mul_pow _ _ _
  have hB : ∏ e : D, (∏ i, lowerDiagonalUnitPart γ q e i) ^ wDet (lam e) = ∏ e : D, (∏ i, lowerDiagonalUnitPart γ p e i) ^ wDet (lam e) :=
    Finset.prod_congr rfl fun e _ => by rw [uprod_const hh hU hγ q p e]
  have hC : ∏ e : D, ∏ i, (((L.τ e L.ϖp : O) : F) ^ kDiag γ q e i) ^ minorRowCount lam (topMonomialIndex lam) e i =
      ∏ e : D, ∏ i, (((L.τ e L.ϖp : O) : F) ^ kDiag γ p e i) ^ minorRowCount lam (topMonomialIndex lam) e i :=
    Finset.prod_congr rfl fun e _ => Finset.prod_congr rfl fun i _ => by rw [diagonalExponent_eq_of_points hh hU hγ q p e i]
  rw [hK, hK, hD, hD, hB, hC]
  ring

end PhiModuleTheory.O.UnipotentLeftTranslation
end
end
section

noncomputable section
namespace PhiModuleTheory.O.UnipotentLeftTranslation
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.GoodLowerTriangular ChangeOfWeight.MinorMonomialLattice ChangeOfWeight.LoFn Matrix MvPolynomial Finset PhiModuleTheory.D PhiModuleTheory.O.UniformizerExponentSign PhiModuleTheory.O.DiagonalExponent

variable {F : Type} [Field F] {O : Subring F} [IsLocalRing O] {L : LocalDataAtP O} {s : ℕ} {D : Finset L.Emb}
  (lam : L.Emb → Fin L.m → ℤ)

theorem kapPow_coe {J : Type} [Fintype J] (μ : J → ℤ) (u : J → Oˣ) :
    (((kapPow (A := O) μ u : Oˣ) : O) : F) = ∏ j, ((u j : O) : F) ^ μ j := by
  show (((∏ j, Units.map (algebraMap O O).toMonoidHom (u j) ^ μ j : Oˣ) : O) : F) = _
  rw [coe_units_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [coe_units_zpow]
  rfl

theorem term_id (u π : F) (hu : u ≠ 0) (hπ : π ≠ 0) (Lx : ℤ) (ot oc k : ℕ) :
    u ^ (Lx - ((ot : ℤ) - oc)) * π ^ (-((ot : ℤ) - oc) * k) * (u * π ^ k) ^ ot = u ^ Lx * (u * π ^ k) ^ oc := by
  rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← zpow_natCast u ot, ← zpow_natCast u oc,
    ← zpow_natCast π (k * ot), ← zpow_natCast π (k * oc)]
  have h1 : u ^ (Lx - ((ot : ℤ) - oc)) * u ^ (ot : ℤ) = u ^ Lx * u ^ (oc : ℤ) := by
    rw [← zpow_add₀ hu, ← zpow_add₀ hu]; congr 1; ring
  have h2 : π ^ (-((ot : ℤ) - oc) * k) * π ^ ((k * ot : ℕ) : ℤ) = π ^ ((k * oc : ℕ) : ℤ) := by
    rw [← zpow_add₀ hπ]; congr 1; push_cast; ring
  calc _ = (u ^ (Lx - ((ot : ℤ) - oc)) * u ^ (ot : ℤ)) * (π ^ (-((ot : ℤ) - oc) * k) * π ^ ((k * ot : ℕ) : ℤ)) := by
        ring
    _ = u ^ Lx * u ^ (oc : ℤ) * π ^ ((k * oc : ℕ) : ℤ) := by rw [h1, h2]
    _ = _ := by ring

theorem shiftedWeight_rev₂ (c : EmbeddingMonomialIndex L D lam) (e : D) (i : Fin L.m) : muC lam c e i.rev = lam e i.rev - classicalMonomialWeight lam c e i := by
  simp [muC, e.2, Fin.rev_rev]

theorem twistedWeight_eq_prod_unitPart (hh : Hyp L s) (hU : LowUp L s D) (hlam : ∀ e, Antitone (lam e)) {γ : L.IntegralMatrix₂} (hγ : γ ∈ L.IwahoriTorusMonoid)
    (p : Pt L s D) (c : EmbeddingMonomialIndex L D lam) :
    ((twW L s D O lam (muC lam c) γ p : O) : F) =
      (∏ e : D, ∏ i, lowerDiagonalUnitPart γ p e i ^ (lam e i.rev - classicalMonomialWeight lam c e i)) *
        ∏ e : D, ∏ i, ((L.τ e L.ϖp : O) : F) ^ (-classicalMonomialWeight lam c e i * kDiag γ p e i) := by
  rw [TwistedExponentWeight.twistedWeight_eq_kappaPow, Subring.coe_mul, kapPow_coe, Fintype.prod_prod_type]
  congr 1
  · refine Finset.prod_congr rfl fun e _ => Finset.prod_congr rfl fun i _ => ?_
    rw [shiftedWeight_rev₂]; rfl
  · push_cast
    refine Finset.prod_congr rfl fun e _ => ?_
    have hT := TwistedExponentWeight.twExp_nonneg lam (muC lam c) hh hU (fun e => domLe_shiftedWeight lam c e) hγ p e
    rw [show algebraMap O O (L.τ ↑e L.ϖp) = L.τ ↑e L.ϖp from rfl]
    rw [← zpow_natCast, Int.toNat_of_nonneg hT, TwistedExponentWeight.twExp, zpow_sum₀ _ (embedding_uniformizer_ne_zero hh e)]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [shiftedWeight_rev₂]
    congr 1
    simp only [kDiag]
    ring

theorem diag_id (hh : Hyp L s) (hU : LowUp L s D) (hlam : ∀ e, Antitone (lam e)) {γ : L.IntegralMatrix₂} (hγ : γ ∈ L.IwahoriTorusMonoid)
    (p : Pt L s D) (c : EmbeddingMonomialIndex L D lam) :
    ((twW L s D O lam (muC lam c) γ p : O) : F) * dTop lam γ p = algebraicWeightAtPoint lam γ p * cauchyBinetCoeff lam (lowB γ p) c c := by
  rw [twistedWeight_eq_prod_unitPart lam hh hU hlam hγ p c, dTop, cauchyBinetCoeff_lowerFactor_self lam hh hU hγ, cauchyBinetCoeff_lowerFactor_self lam hh hU hγ, algebraicWeightAtPoint_eq_prod,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [monW_eq_minorRowCount_sub]
  exact term_id _ _ (lowerDiagonalUnitPart_ne_zero γ p e i) (embedding_uniformizer_ne_zero hh e) _ _ _ _

end PhiModuleTheory.O.UnipotentLeftTranslation
end
end
section

noncomputable section
namespace PhiModuleTheory.O.UnipotentLeftTranslation
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.GoodLowerTriangular ChangeOfWeight.MinorMonomialLattice ChangeOfWeight.LoFn Matrix MvPolynomial Finset PhiModuleTheory.D PhiModuleTheory.O.DiagonalExponent

section gen
variable {R T : Type} [CommRing R] [CommRing T] {ι : Type} {m : ℕ}

theorem map_unipotentLeftTranslation (f : R →+* T) (n : ι → Matrix (Fin m) (Fin m) R) (Q : MvPolynomial (ι × UnipotentCoordinates.PositiveRoot m) R) :
    map f (unipotentTupleLeftTranslation n Q) = unipotentTupleLeftTranslation (fun e => f.mapMatrix (n e)) (map f Q) := by
  have e1 : map f (unipotentTupleLeftTranslation n Q) = bind₁ (fun i => map f ((constR ι m (n i.1) * genericUnitriangular₂ ι R m i.1 :
      Matrix (Fin m) (Fin m) (MvPolynomial (ι × UnipotentCoordinates.PositiveRoot m) R)) i.2.1.1 i.2.1.2)) (map f Q) := map_bind₁ _ _ _
  rw [e1]
  show bind₁ _ _ = bind₁ _ _
  congr 2
  funext v
  have h : (map f : MvPolynomial (ι × UnipotentCoordinates.PositiveRoot m) R →+* _).mapMatrix (constR ι m (n v.1) * genericUnitriangular₂ ι R m v.1) =
      constR ι m (f.mapMatrix (n v.1)) * genericUnitriangular₂ ι T m v.1 := by
    rw [map_mul, map_genericUnitriangular]
    congr 1
    · exact Matrix.ext fun i j => by simp [constR]
    · simp [genericUnitriangular₂]
  exact congrFun (congrFun h v.2.1.1) v.2.1.2

end gen

variable {F : Type} [Field F] {O : Subring F} [IsLocalRing O] {L : LocalDataAtP O} {s : ℕ} {D : Finset L.Emb}
  (lam : L.Emb → Fin L.m → ℤ)

theorem map_classicalMonomialPoly {R T : Type} [CommRing R] [CommRing T] (f : R →+* T) (c : EmbeddingMonomialIndex L D lam) :
    map f (classicalMonomialPoly R lam c) = classicalMonomialPoly T lam c := by
  rw [ringHom_classicalMonomialPoly, classicalMonomialPoly]
  simp only [map_X]
  rfl

theorem eval_classicalMonomialPoly {R : Type} [CommRing R] (y : D × UnipotentCoordinates.PositiveRoot L.m → R) (c : EmbeddingMonomialIndex L D lam) :
    eval y (classicalMonomialPoly R lam c) = ∏ e : D, minorMonomial (wMult (lam e)) (c e) (UnitriangularOfCoords fun r => y (e, r)) := by
  rw [ringHom_classicalMonomialPoly]
  simp only [eval_X]

theorem clAct_apply (hJ : ∀ y, IsUnit (L.ϖp * y + 1)) (hϖ : L.ϖp ∈ nonZeroDivisors L.Op)
    (hτ : ∀ e, L.τ e L.ϖp ≠ 0) (hτu : ∀ e, ¬ IsUnit (L.τ e L.ϖp)) (hlam : ∀ e, Antitone (lam e))
    (hU : LowUp L s D) (γ : L.IwahoriTorusMonoid) (f : ChangeOfWeight.LoCm.classicalSpace lam s D) (q : Pt L s D) :
    ((ChangeOfWeight.LoCm.clAct hJ hϖ hτ hτu lam hlam s D hU γ f : ChangeOfWeight.LoCm.classicalSpace lam s D) : PointFunctionSpace L s D O) q =
      (ChangeOfWeight.LoCm.algebraicWeightChar lam D (lowerDiagonalUnits γ.1 q) : O) * (f : PointFunctionSpace L s D O) (ptAct γ.1 q) := by
  show (wtFac ⊤ (ChangeOfWeight.LoCm.algebraicWeightCharTop lam D) γ.1 q : O) * _ = _
  rw [ChangeOfWeight.LoCm.wtFac_top]
  rfl

theorem topCoeff_eq_prod_character_lowerFactor (hh : Hyp L s) {γ : L.IntegralMatrix₂} (hγ : γ ∈ L.IwahoriTorusMonoid) (q : Pt L s D) :
    dTop lam γ q = ∏ e : D, minorMonomialLowerChar (wMult (lam e)) (lowB γ q e) := by
  rw [dTop, cauchyBinetCoeff]
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [minorMonomialLowerChar]
  refine Finset.prod_congr rfl fun k _ => ?_
  have h : ∀ r, sortedMinor₂ (topMonomialIndex lam e k r) (topMonomialIndex lam e k r) (lowB γ q e) =
      ∏ x, lowB γ q e (lastColumns k.isLt x) (lastColumns k.isLt x) := fun r => by
    rw [topMonomialIndex, cmin_self_of_isLowerTriangular (low_lower hh hγ q e), enum_lastIndicesSubset]
  simp only [h, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem d0_ne (hh : Hyp L s) (hU : LowUp L s D) {γ : L.IntegralMatrix₂} (hγ : γ ∈ L.IwahoriTorusMonoid) (q : Pt L s D) : dTop lam γ q ≠ 0 := by
  rw [dTop, cauchyBinetCoeff_lowerFactor_self lam hh hU hγ]
  exact Finset.prod_ne_zero_iff.2 fun e _ => Finset.prod_ne_zero_iff.2 fun i _ =>
    pow_ne_zero _ (mul_ne_zero (lowerDiagonalUnitPart_ne_zero γ q e i) (pow_ne_zero _ (embedding_uniformizer_ne_zero hh e)))

def pointMatrixIntegralInv (q : Pt L s D) (e : D) : Matrix (Fin L.m) (Fin L.m) O := (ChangeOfWeight.LoCm.pointMatrixIntegral q e)⁻¹

theorem isUni_pinv (q : Pt L s D) (e : D) : ChangeOfWeight.IwahoriLUDecomposition.IsUni (pointMatrixIntegralInv q e) :=
  ChangeOfWeight.LowerUpperIntegrality.uni_inv (ChangeOfWeight.LoCm.pointMatrixIntegral_uni q e)

theorem pointMatrixIntegralInv_mul (q : Pt L s D) (e : D) : pointMatrixIntegralInv q e * ChangeOfWeight.LoCm.pointMatrixIntegral q e = 1 :=
  ChangeOfWeight.LowerUpperIntegrality.uni_inv_mul (ChangeOfWeight.LoCm.pointMatrixIntegral_uni q e)

theorem pointMatrixIntegral_mul_pinv (q : Pt L s D) (e : D) : ChangeOfWeight.LoCm.pointMatrixIntegral q e * pointMatrixIntegralInv q e = 1 :=
  ChangeOfWeight.LowerUpperIntegrality.uni_mul_inv (ChangeOfWeight.LoCm.pointMatrixIntegral_uni q e)

theorem omap_pinv_eq_inv (q : Pt L s D) (e : D) : omap O L.m (pointMatrixIntegralInv q e) = (PointMatrix q e)⁻¹ := by
  symm
  apply Matrix.inv_eq_left_inv
  rw [ChangeOfWeight.LoCm.pointMatrix_eq_omap_pointMatrixIntegral, ← map_mul, pointMatrixIntegralInv_mul, map_one]

end PhiModuleTheory.O.UnipotentLeftTranslation
end
end
section

noncomputable section
namespace PhiModuleTheory.O.UnipotentLeftTranslation
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.GoodLowerTriangular ChangeOfWeight.MinorMonomialLattice ChangeOfWeight.LoFn Matrix MvPolynomial Finset PhiModuleTheory.D PhiModuleTheory.O.DiagonalExponent

variable {F : Type} [Field F] {O : Subring F} [IsLocalRing O] {L : LocalDataAtP O} {s : ℕ} {D : Finset L.Emb}
  (lam : L.Emb → Fin L.m → ℤ)

theorem pointMatrix_isUnitriangular (q : Pt L s D) (e : D) : ChangeOfWeight.IwahoriLUDecomposition.IsUni (PointMatrix q e : Matrix (Fin L.m) (Fin L.m) F) :=
  uni_map' _ (ChangeOfWeight.LoCm.pointMatrixIntegral_uni q e)

theorem pointMatrix_inv_mul_isUnitriangular (p p'' : Pt L s D) (e : D) : ChangeOfWeight.IwahoriLUDecomposition.IsUni ((PointMatrix p e)⁻¹ * PointMatrix p'' e : Matrix (Fin L.m) (Fin L.m) F) :=
  ChangeOfWeight.LowerUpperIntegrality.uni_mul (ChangeOfWeight.LowerUpperIntegrality.uni_inv (pointMatrix_isUnitriangular p e)) (pointMatrix_isUnitriangular p'' e)

theorem eval_map_leftTranslation_pointMatrix (p p'' : Pt L s D) (Q : MvPolynomial (D × UnipotentCoordinates.PositiveRoot L.m) O) :
    eval (fun v => ((PointMatrix p v.1)⁻¹ * PointMatrix p'' v.1 : Matrix (Fin L.m) (Fin L.m) F) v.2.1.1 v.2.1.2)
      (map O.subtype (unipotentTupleLeftTranslation (ChangeOfWeight.LoCm.pointMatrixIntegral p) Q)) = (resPt s Q p'' : F) := by
  rw [map_unipotentLeftTranslation, eval_unipotentLeftTranslation]
  have hG : ∀ e : D, UnitriangularOfCoords (fun r => ((PointMatrix p e)⁻¹ * PointMatrix p'' e : Matrix (Fin L.m) (Fin L.m) F) r.1.1 r.1.2) =
      (PointMatrix p e)⁻¹ * PointMatrix p'' e := fun e => unitriangularOfCoords_upperEntries (pointMatrix_inv_mul_isUnitriangular p p'' e)
  have h2 : ∀ e : D, O.subtype.mapMatrix (ChangeOfWeight.LoCm.pointMatrixIntegral p e) * ((PointMatrix p e)⁻¹ * PointMatrix p'' e) = PointMatrix p'' e := by
    intro e
    rw [← mul_assoc, show O.subtype.mapMatrix (ChangeOfWeight.LoCm.pointMatrixIntegral p e) = PointMatrix p e from rfl,
      ChangeOfWeight.LowerUpperIntegrality.uni_mul_inv (pointMatrix_isUnitriangular p e), one_mul]
  simp only [hG, h2]
  rw [resPt, ← eval_map_sub]
  rfl

theorem restrict_leftTranslation_pointMatrixInv (q q' : Pt L s D) (w : MvPolynomial (D × UnipotentCoordinates.PositiveRoot L.m) O) :
    (resPt s (unipotentTupleLeftTranslation (pointMatrixIntegralInv q) w) q' : F) =
      eval (fun v => ((PointMatrix q v.1)⁻¹ * PointMatrix q' v.1 : Matrix (Fin L.m) (Fin L.m) F) v.2.1.1 v.2.1.2) (map O.subtype w) := by
  rw [resPt, eval_unipotentLeftTranslation]
  have hW : ∀ e : D, UnitriangularOfCoords (fun r => ChangeOfWeight.LoCm.pointMatrixIntegral q' e r.1.1 r.1.2) = ChangeOfWeight.LoCm.pointMatrixIntegral q' e :=
    fun e => unitriangularOfCoords_upperEntries (ChangeOfWeight.LoCm.pointMatrixIntegral_uni q' e)
  simp only [hW]
  rw [← eval_map_sub]
  congr 2
  funext v
  have : O.subtype.mapMatrix (pointMatrixIntegralInv q v.1 * ChangeOfWeight.LoCm.pointMatrixIntegral q' v.1) = (PointMatrix q v.1)⁻¹ * PointMatrix q' v.1 := by
    rw [map_mul, show O.subtype.mapMatrix (pointMatrixIntegralInv q v.1) = omap O L.m (pointMatrixIntegralInv q v.1) from rfl, omap_pinv_eq_inv]; rfl
  rw [← this]; rfl

theorem low_step (hh : Hyp L s) {γ : L.IntegralMatrix₂} (hγ : γ ∈ L.IwahoriTorusMonoid) (p p'' : Pt L s D) (e : D) :
    ((PointMatrix (ptAct γ p) e)⁻¹ * PointMatrix (ptAct γ p'') e : Matrix (Fin L.m) (Fin L.m) F) * lowB γ p'' e =
      lowB γ p e * ((PointMatrix p e)⁻¹ * PointMatrix p'' e) := by
  have h1 := ((monoid_action_lower_cocycle hh.hJ hh.hϖ hh.hτ hh.hτu (S := D)).2.2 γ hγ p e).1
  have h2 := ((monoid_action_lower_cocycle hh.hJ hh.hϖ hh.hτ hh.hτu (S := D)).2.2 γ hγ p'' e).1
  have h3 : embeddedMatrix γ e * PointMatrix p'' e = embeddedMatrix γ e * PointMatrix p e * ((PointMatrix p e)⁻¹ * PointMatrix p'' e) := by
    rw [mul_assoc, ← mul_assoc (PointMatrix p e), ChangeOfWeight.LowerUpperIntegrality.uni_mul_inv (pointMatrix_isUnitriangular p e), one_mul]
  rw [mul_assoc, ← h2, h3, h1]
  simp only [← mul_assoc, ChangeOfWeight.LowerUpperIntegrality.uni_inv_mul (pointMatrix_isUnitriangular (ptAct γ p) e), one_mul]

theorem prod_monomial_mul_eq_sum_cauchyBinetCoeff {R : Type} [CommRing R] (b G : D → Matrix (Fin L.m) (Fin L.m) R) (c : EmbeddingMonomialIndex L D lam) :
    ∏ e : D, minorMonomial (wMult (lam e)) (c e) (b e * G e) =
      ∑ c' : EmbeddingMonomialIndex L D lam, cauchyBinetCoeff lam b c c' * ∏ e : D, minorMonomial (wMult (lam e)) (c' e) (G e) := by
  simp_rw [minorMonomial_mul_cauchyBinet]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun c' _ => ?_
  rw [Finset.prod_mul_distrib, cauchyBinetCoeff]

end PhiModuleTheory.O.UnipotentLeftTranslation
end
end
