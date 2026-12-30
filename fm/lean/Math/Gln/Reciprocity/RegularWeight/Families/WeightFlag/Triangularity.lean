import Gln.Reciprocity.RegularWeight.Families.WeightFlag.ChangeOfFrame
section

noncomputable section
namespace PhiModuleTheory.O.UnipotentLeftTranslation
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.GoodLowerTriangular ChangeOfWeight.MinorMonomialLattice ChangeOfWeight.LoFn Matrix MvPolynomial Finset PhiModuleTheory.D PhiModuleTheory.O.DiagonalExponent

variable {F : Type} [Field F] {O : Subring F} [IsLocalRing O] {L : LocalDataAtP O} {s : ℕ} (D : Finset L.Emb)
  (lam : L.Emb → Fin L.m → ℤ)

def muWt (ν : D → Fin L.m → ℤ) : L.Emb → Fin L.m → ℤ :=
  fun e j => if h : e ∈ D then lam e j - ν ⟨e, h⟩ j.rev else lam e j

theorem shiftedWeight_eq (c : EmbeddingMonomialIndex L D lam) : muC lam c = muWt D lam (classicalMonomialWeight lam c) := rfl

theorem exists_sum_smul_of_mem_weightBlock {ν : D → Fin L.m → ℤ} {q : MvPolynomial (D × UnipotentCoordinates.PositiveRoot L.m) O} (hq : q ∈ monomialWeightBlock lam ν) :
    ∃ x : EmbeddingMonomialIndex L D lam → O, (∀ c, x c ≠ 0 → classicalMonomialWeight lam c = ν) ∧ ∑ c, x c • classicalMonomialPoly O lam c = q := by
  classical
  obtain ⟨z, hz⟩ := (Submodule.mem_span_range_iff_exists_fun O).1 hq
  refine ⟨fun c => if h : classicalMonomialWeight lam c = ν then z ⟨c, h⟩ else 0, fun c hc => ?_, ?_⟩
  · by_contra h; exact hc (dif_neg h)
  · have : ∀ c, (if h : classicalMonomialWeight lam c = ν then z ⟨c, h⟩ else 0) • classicalMonomialPoly O lam c =
        if h : classicalMonomialWeight lam c = ν then z ⟨c, h⟩ • classicalMonomialPoly O lam c else 0 := fun c => by split_ifs <;> simp
    simp only [this]
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun c => classicalMonomialWeight lam c = ν),
      Finset.sum_eq_zero (s := univ.filter (fun c => ¬ classicalMonomialWeight lam c = ν)) (fun c hc => dif_neg (mem_filter.1 hc).2),
      add_zero, Finset.sum_subtype (p := fun c => classicalMonomialWeight lam c = ν) (univ.filter fun c => classicalMonomialWeight lam c = ν) (fun c => by simp)]
    rw [← hz]
    exact Finset.sum_congr rfl fun i _ => dif_pos i.2

theorem tri_K (hh : Hyp L s) (hlam : ∀ e, Antitone (lam e)) (hU : LowUp L s D) (hP : IsPrincipalIdealRing O)
    (γ : L.IwahoriTorusMonoid) (p : Pt L s D) (j j' : weightBasisIndex D lam hP) (hjj : weightSortKey (wtJ D lam hP j') ≤ weightSortKey (wtJ D lam hP j)) :
    (monomialSpanWeightBasis D lam hP).repr (conjugatedClassicalAction lam hh hlam hU γ p (monomialSpanWeightBasis D lam hP j)) j' =
      if j' = j then twW L s D O lam (muWt D lam (wtJ D lam hP j)) γ.1 p else 0 := by
  classical
  obtain ⟨x, hxs, hx⟩ := exists_sum_smul_of_mem_weightBlock D lam (monomialSpanWeightBasis_mem_weightBlock D lam hP j)
  have hw : ∑ c, x c • classicalMonomialPoly O lam c ∈ spanV D lam O := by rw [hx]; exact (monomialSpanWeightBasis D lam hP j).2
  have hbj : monomialSpanWeightBasis D lam hP j = ⟨_, hw⟩ := Subtype.ext hx.symm
  set d := twW L s D O lam (muWt D lam (wtJ D lam hP j)) γ.1 p with hd
  have hsplit : conjugatedClassicalAction lam hh hlam hU γ p (monomialSpanWeightBasis D lam hP j) =
      d • monomialSpanWeightBasis D lam hP j + (conjugatedClassicalAction lam hh hlam hU γ p (monomialSpanWeightBasis D lam hP j) - d • monomialSpanWeightBasis D lam hP j) := by abel
  rw [hsplit]
  refine tri_coord D lam hP d j j' _ (fun ν' hν' => ?_) hjj
  apply MvPolynomial.map_injective O.subtype Subtype.val_injective
  rw [map_zero, map_comp, Submodule.coe_sub, Submodule.coe_smul, map_sub, smul_eq_C_mul, map_mul, map_C,
    hbj, untwisting_identity lam hh hlam hU γ p x hw, map_subtype_sum_smul_monP, ← smul_eq_C_mul, ← smul_eq_C_mul, map_sub, map_smul, map_smul,
    component_untwistedMonomialSum lam hh γ.2 p hν' x hxs, weightedHomogeneousComponent_sum_smul_monP, sub_eq_zero, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hx0 : x c = 0
  · simp [hx0]
  have hc := hxs c hx0
  split_ifs with h1
  · have hdi := diag_id lam hh hU hlam γ.2 p c
    rw [shiftedWeight_eq, hc] at hdi
    have h0 := d0_ne lam hh hU γ.2 p
    simp only [smul_smul]
    congr 1
    simp only [Subring.coe_subtype]
    rw [← hd] at hdi
    field_simp
    linear_combination (↑(x c) : F) * hdi.symm
  · simp

end PhiModuleTheory.O.UnipotentLeftTranslation
end
end
section

noncomputable section
namespace PhiModuleTheory.O.UnipotentLeftTranslation
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.GoodLowerTriangular ChangeOfWeight.MinorMonomialLattice ChangeOfWeight.LoFn Matrix MvPolynomial Finset PhiModuleTheory.D

variable {F : Type} [Field F] {O : Subring F} {L : LocalDataAtP O} {s : ℕ} {D : Finset L.Emb}

theorem cosetPolynomial_coord (e : D) (r : UnipotentCoordinates.PositiveRoot L.m) : IsPolynomialOnCosets L s D (fun p => p.2 e r) :=
  fun _ => ⟨X (e, r), fun p _ => by simp⟩

theorem polyC_umat_apply (e : D) (k j : Fin L.m) :
    IsPolynomialOnCosets L s D (fun p => ScaledUnipotentMatrix (L.τ e L.ϖp) s (p.2 e) k j) := by
  simp only [umat_eq_unitriangularOfCoords, UnitriangularOfCoords, of_apply]
  by_cases h : k < j
  · simp only [dif_pos h]
    exact cosetPolynomial_mul (cosetPolynomial_const _) (cosetPolynomial_coord e _)
  · simp only [dif_neg h]
    split_ifs
    · exact cosetPolynomial_const _
    · exact cosetPolynomial_const _

theorem polyC_pointMatrixIntegral (e : D) (i j : Fin L.m) : IsPolynomialOnCosets L s D (fun p => ChangeOfWeight.LoCm.pointMatrixIntegral p e i j) := by
  simp only [ChangeOfWeight.LoCm.pointMatrixIntegral, mul_apply]
  refine cosetPolynomial_sum _ fun k => cosetPolynomial_mul ?_ (polyC_umat_apply e k j)
  exact cosetPolynomial_cosetFunction L s D (fun c => ((L.τ e).mapMatrix c.rep) i k)

theorem polyC_pinv_apply (e : D) (i j : Fin L.m) : IsPolynomialOnCosets L s D (fun p => pointMatrixIntegralInv p e i j) := by
  have h : ∀ p : Pt L s D, pointMatrixIntegralInv p e = (ChangeOfWeight.LoCm.pointMatrixIntegral p e).adjugate := fun p => by
    rw [pointMatrixIntegralInv, Matrix.inv_def, ChangeOfWeight.LowerUpperIntegrality.det_uni (ChangeOfWeight.LoCm.pointMatrixIntegral_uni p e), Ring.inverse_one, one_smul]
  simp only [h, adjugate_apply]
  refine cosetPolynomial_det fun k l => ?_
  simp only [updateRow_apply]
  by_cases hk : k = j
  · simp only [if_pos hk]; exact cosetPolynomial_const _
  · simp only [if_neg hk]; exact polyC_pointMatrixIntegral e k l

theorem cosetPolynomial_cauchyBinetCoeff (lam : L.Emb → Fin L.m → ℤ) {n : Pt L s D → D → Matrix (Fin L.m) (Fin L.m) O}
    (hn : ∀ e i j, IsPolynomialOnCosets L s D (fun p => n p e i j)) (c c' : EmbeddingMonomialIndex L D lam) :
    IsPolynomialOnCosets L s D (fun p => cauchyBinetCoeff lam (n p) c c') := by
  simp only [cauchyBinetCoeff, sortedMinor₂]
  exact cosetPolynomial_prod _ fun e => cosetPolynomial_prod _ fun k => cosetPolynomial_prod _ fun r =>
    cosetPolynomial_det fun a b => hn e _ _

end PhiModuleTheory.O.UnipotentLeftTranslation
end
end
section

noncomputable section
namespace PhiModuleTheory.O.UnipotentLeftTranslation
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.GoodLowerTriangular ChangeOfWeight.MinorMonomialLattice Matrix MvPolynomial Finset

variable {F : Type} [Field F] {O : Subring F} {L : LocalDataAtP O} (D : Finset L.Emb)
  (lam : L.Emb → Fin L.m → ℤ) (hP : IsPrincipalIdealRing O)

def weightBasisSortKey (j : weightBasisIndex D lam hP) : Lex (ℤ × ℕ) := toLex (weightSortKey (wtJ D lam hP j), (Fintype.equivFin (weightBasisIndex D lam hP) j : ℕ))

theorem weightBasisSortKey_injective : Function.Injective (weightBasisSortKey D lam hP) := fun a b h => by
  have := congrArg (fun x => (ofLex x).2) h
  simp only [weightBasisSortKey, ofLex_toLex] at this
  exact (Fintype.equivFin _).injective (Fin.ext this)

def weightBasisSortKeyImage : Finset (Lex (ℤ × ℕ)) := univ.image (weightBasisSortKey D lam hP)

theorem card_weightBasisSortKeyImage : (weightBasisSortKeyImage D lam hP).card = Fintype.card (weightBasisIndex D lam hP) := by
  rw [weightBasisSortKeyImage, card_image_of_injective _ (weightBasisSortKey_injective D lam hP), card_univ]

def toS : weightBasisIndex D lam hP ≃ weightBasisSortKeyImage D lam hP :=
  Equiv.ofBijective (fun j => ⟨weightBasisSortKey D lam hP j, mem_image_of_mem _ (mem_univ _)⟩)
    ⟨fun a b h => weightBasisSortKey_injective D lam hP (congrArg Subtype.val h), fun x => by
      obtain ⟨j, -, hj⟩ := mem_image.1 x.2
      exact ⟨j, Subtype.ext hj⟩⟩

def sortedWeightBasisEnum : Fin (Fintype.card (weightBasisIndex D lam hP)) ≃ weightBasisIndex D lam hP :=
  ((weightBasisSortKeyImage D lam hP).orderIsoOfFin (card_weightBasisSortKeyImage D lam hP)).toEquiv.trans (toS D lam hP).symm

theorem key_eqv (a : Fin (Fintype.card (weightBasisIndex D lam hP))) :
    weightBasisSortKey D lam hP (sortedWeightBasisEnum D lam hP a) = ((weightBasisSortKeyImage D lam hP).orderIsoOfFin (card_weightBasisSortKeyImage D lam hP) a : Lex (ℤ × ℕ)) := by
  have h := (toS D lam hP).apply_symm_apply ((weightBasisSortKeyImage D lam hP).orderIsoOfFin (card_weightBasisSortKeyImage D lam hP) a)
  exact congrArg Subtype.val h

theorem ord_le {a' a : Fin (Fintype.card (weightBasisIndex D lam hP))} (h : a' < a) :
    weightSortKey (wtJ D lam hP (sortedWeightBasisEnum D lam hP a')) ≤ weightSortKey (wtJ D lam hP (sortedWeightBasisEnum D lam hP a)) ∧ sortedWeightBasisEnum D lam hP a' ≠ sortedWeightBasisEnum D lam hP a := by
  have hlt : weightBasisSortKey D lam hP (sortedWeightBasisEnum D lam hP a') < weightBasisSortKey D lam hP (sortedWeightBasisEnum D lam hP a) := by
    rw [key_eqv, key_eqv]
    exact ((weightBasisSortKeyImage D lam hP).orderIsoOfFin (card_weightBasisSortKeyImage D lam hP)).strictMono h
  refine ⟨?_, fun he => by rw [he] at hlt; exact lt_irrefl _ hlt⟩
  rcases Prod.Lex.lt_iff.1 hlt with h1 | ⟨h1, -⟩
  · simp only [weightBasisSortKey, ofLex_toLex] at h1; exact le_of_lt h1
  · simp only [weightBasisSortKey, ofLex_toLex] at h1; exact le_of_eq h1

def aTop : Fin (Fintype.card (weightBasisIndex D lam hP)) := (sortedWeightBasisEnum D lam hP).symm (Sum.inl ())

theorem a0_le (a : Fin (Fintype.card (weightBasisIndex D lam hP))) : aTop D lam hP ≤ a := by
  by_contra h
  have h' := not_le.1 h
  obtain ⟨hk, hne⟩ := ord_le D lam hP h'
  have he : sortedWeightBasisEnum D lam hP (aTop D lam hP) = Sum.inl () := (sortedWeightBasisEnum D lam hP).apply_symm_apply _
  rw [he] at hk hne
  have := weightSortKey_indexWeight_pos D lam hP _ hne
  have h0 : wtJ D lam hP (Sum.inl ()) = 0 := rfl
  rw [h0, map_zero] at hk
  linarith

end PhiModuleTheory.O.UnipotentLeftTranslation
end
end
section

noncomputable section
namespace PhiModuleTheory.O.UnipotentLeftTranslation
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.GoodLowerTriangular ChangeOfWeight.MinorMonomialLattice ChangeOfWeight.LoFn Matrix MvPolynomial Finset PhiModuleTheory.D

variable {F : Type} [Field F] {O : Subring F} {L : LocalDataAtP O} {s : ℕ} {D : Finset L.Emb}
  (lam : L.Emb → Fin L.m → ℤ)

theorem cosetPolynomial_translationOnMonomialSpan (ℓ : spanV D lam O →ₗ[O] O) (Q : spanV D lam O) {n : Pt L s D → D → Matrix (Fin L.m) (Fin L.m) O}
    (hu : ∀ p e, ChangeOfWeight.IwahoriLUDecomposition.IsUni (n p e)) (hpoly : ∀ e i j, IsPolynomialOnCosets L s D (fun p => n p e i j)) :
    IsPolynomialOnCosets L s D (fun p => ℓ (translationOnMonomialSpan lam (n p) (hu p) Q)) := by
  obtain ⟨z, hz⟩ := (Submodule.mem_span_range_iff_exists_fun O).1 Q.2
  have h : ∀ p, translationOnMonomialSpan lam (n p) (hu p) Q = ∑ c, z c • ∑ c', cauchyBinetCoeff lam (n p) c c' •
      (⟨classicalMonomialPoly O lam c', Submodule.subset_span ⟨c', rfl⟩⟩ : spanV D lam O) := fun p => by
    apply Subtype.ext
    rw [coe_translationOnMonomialSpan, ← hz, map_sum]
    simp only [map_smul, unipotentLeftTranslation_monP_eq_sum lam (n p) (hu p), Submodule.coe_sum, Submodule.coe_smul]
  simp only [h, map_sum, map_smul, smul_eq_mul]
  exact cosetPolynomial_sum _ fun c => cosetPolynomial_mul (cosetPolynomial_const _)
    (cosetPolynomial_sum _ fun c' => cosetPolynomial_mul (cosetPolynomial_cauchyBinetCoeff lam hpoly c c') (cosetPolynomial_const _))

theorem constantCoeff_unipotentLeftTranslation {R : Type} [CommRing R] {ι : Type} {m : ℕ} (n : ι → Matrix (Fin m) (Fin m) R)
    (Q : MvPolynomial (ι × UnipotentCoordinates.PositiveRoot m) R) :
    constantCoeff (unipotentTupleLeftTranslation n Q) = eval (fun v => n v.1 v.2.1.1 v.2.1.2) Q := by
  rw [← MvPolynomial.eval_zero, eval_unipotentLeftTranslation]
  congr 2
  funext v
  simp only [Pi.zero_apply, unitriangularOfCoords_zero, mul_one]

theorem clMat_eq [IsLocalRing O] (hh : Hyp L s) (hlam : ∀ e, Antitone (lam e)) (hU : LowUp L s D) {β₁ : Type}
    [Fintype β₁] [DecidableEq β₁] (bs : Module.Basis β₁ O (ChangeOfWeight.LoCm.classicalSpace lam s D)) {γ : L.IntegralMatrix₂} (hγ : γ ∈ L.IwahoriTorusMonoid) :
    clMat L s hh lam hlam D hU bs O γ =
      LinearMap.toMatrix bs bs (ChangeOfWeight.LoCm.clAct hh.hJ hh.hϖ hh.hτ hh.hτu lam hlam s D hU ⟨γ, hγ⟩) := by
  ext b' b
  simp only [clMat, dif_pos hγ, LinearMap.toMatrix_apply]
  rfl

end PhiModuleTheory.O.UnipotentLeftTranslation
end
end
section

noncomputable section
namespace PhiModuleTheory.O.UnipotentLeftTranslation
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.GoodLowerTriangular ChangeOfWeight.MinorMonomialLattice ChangeOfWeight.LoFn Matrix MvPolynomial Finset PhiModuleTheory.D

variable {F : Type} [Field F] {O : Subring F} [IsLocalRing O] {L : LocalDataAtP O} {s : ℕ} (D : Finset L.Emb)
  (lam : L.Emb → Fin L.m → ℤ) (hh : Hyp L s) {β₁ : Type} [Fintype β₁] [DecidableEq β₁]
  (bs : Module.Basis β₁ O (ChangeOfWeight.LoCm.classicalSpace lam s D)) (hP : IsPrincipalIdealRing O)

def sortedWeightBasis : Module.Basis (Fin (Fintype.card (weightBasisIndex D lam hP))) O (spanV D lam O) :=
  (monomialSpanWeightBasis D lam hP).reindex (sortedWeightBasisEnum D lam hP).symm

theorem bWb_apply (a : Fin (Fintype.card (weightBasisIndex D lam hP))) : sortedWeightBasis D lam hP a = monomialSpanWeightBasis D lam hP (sortedWeightBasisEnum D lam hP a) := by
  rw [sortedWeightBasis, Module.Basis.reindex_apply, Equiv.symm_symm]

theorem bWb_repr (v : spanV D lam O) (a : Fin (Fintype.card (weightBasisIndex D lam hP))) :
    (sortedWeightBasis D lam hP).repr v a = (monomialSpanWeightBasis D lam hP).repr v (sortedWeightBasisEnum D lam hP a) := by
  rw [sortedWeightBasis, Module.Basis.repr_reindex_apply, Equiv.symm_symm]

def trAm (p : Pt L s D) : ChangeOfWeight.LoCm.classicalSpace lam s D →ₗ[O] spanV D lam O :=
  translationOnMonomialSpan lam (ChangeOfWeight.LoCm.pointMatrixIntegral p) (ChangeOfWeight.LoCm.pointMatrixIntegral_uni p) ∘ₗ (monomialSpanEquivClassicalSpace (s := s) (D := D) lam hh.hτ hh.hτu).symm.toLinearMap

def translationByInversePoint (p : Pt L s D) : spanV D lam O →ₗ[O] ChangeOfWeight.LoCm.classicalSpace lam s D :=
  (monomialSpanEquivClassicalSpace (s := s) (D := D) lam hh.hτ hh.hτu).toLinearMap ∘ₗ translationOnMonomialSpan lam (pointMatrixIntegralInv p) (isUni_pinv p)

def gMat (p : Pt L s D) : Matrix (Fin (Fintype.card (weightBasisIndex D lam hP))) β₁ O :=
  LinearMap.toMatrix bs (sortedWeightBasis D lam hP) (trAm D lam hh p)

def gMat' (p : Pt L s D) : Matrix β₁ (Fin (Fintype.card (weightBasisIndex D lam hP))) O :=
  LinearMap.toMatrix (sortedWeightBasis D lam hP) bs (translationByInversePoint D lam hh p)

theorem Gm_poly (x : Fin (Fintype.card (weightBasisIndex D lam hP))) (y : β₁) : IsPolynomialOnCosets L s D (fun p => gMat D lam hh bs hP p x y) := by
  simp only [gMat, LinearMap.toMatrix_apply]
  exact cosetPolynomial_translationOnMonomialSpan lam ((sortedWeightBasis D lam hP).coord x) ((monomialSpanEquivClassicalSpace (s := s) (D := D) lam hh.hτ hh.hτu).symm (bs y))
    (fun p => ChangeOfWeight.LoCm.pointMatrixIntegral_uni p) (fun e i j => polyC_pointMatrixIntegral e i j)

theorem gMat'_poly (x : Fin (Fintype.card (weightBasisIndex D lam hP))) (y : β₁) : IsPolynomialOnCosets L s D (fun p => gMat' D lam hh bs hP p y x) := by
  simp only [gMat', LinearMap.toMatrix_apply]
  exact cosetPolynomial_translationOnMonomialSpan lam ((bs.coord y).comp (monomialSpanEquivClassicalSpace (s := s) (D := D) lam hh.hτ hh.hτu).toLinearMap) (sortedWeightBasis D lam hP x)
    (fun p => isUni_pinv p) (fun e i j => polyC_pinv_apply e i j)

theorem AB_id (p : Pt L s D) : trAm D lam hh p ∘ₗ translationByInversePoint D lam hh p = LinearMap.id := by
  refine LinearMap.ext fun w => Subtype.ext ?_
  simp only [trAm, translationByInversePoint, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, coe_translationOnMonomialSpan,
    LinearMap.id_apply]
  rw [unipotentLeftTranslation_comp _ _ (ChangeOfWeight.LoCm.pointMatrixIntegral_uni p)]
  simp only [pointMatrixIntegralInv_mul]
  exact unipotentLeftTranslation_one _

theorem translationByInversePoint_comp_trAm (p : Pt L s D) : translationByInversePoint D lam hh p ∘ₗ trAm D lam hh p = LinearMap.id := by
  refine LinearMap.ext fun f => ?_
  simp only [trAm, translationByInversePoint, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.id_apply]
  have : translationOnMonomialSpan lam (pointMatrixIntegralInv p) (isUni_pinv p) (translationOnMonomialSpan lam (ChangeOfWeight.LoCm.pointMatrixIntegral p) (ChangeOfWeight.LoCm.pointMatrixIntegral_uni p)
      ((monomialSpanEquivClassicalSpace (s := s) (D := D) lam hh.hτ hh.hτu).symm f)) = (monomialSpanEquivClassicalSpace (s := s) (D := D) lam hh.hτ hh.hτu).symm f := by
    apply Subtype.ext
    rw [coe_translationOnMonomialSpan, coe_translationOnMonomialSpan, unipotentLeftTranslation_comp _ _ (isUni_pinv p)]
    simp only [pointMatrixIntegral_mul_pinv]
    exact unipotentLeftTranslation_one _
  rw [this, LinearEquiv.apply_symm_apply]

theorem Gm_inv (p : Pt L s D) : gMat D lam hh bs hP p * gMat' D lam hh bs hP p = 1 ∧ gMat' D lam hh bs hP p * gMat D lam hh bs hP p = 1 := by
  constructor
  · rw [gMat, gMat', ← LinearMap.toMatrix_comp, AB_id, LinearMap.toMatrix_id]
  · rw [gMat, gMat', ← LinearMap.toMatrix_comp, translationByInversePoint_comp_trAm, LinearMap.toMatrix_id]

theorem Gm_first (p : Pt L s D) (b : β₁) :
    gMat D lam hh bs hP p (aTop D lam hP) b = (bs b : PointFunctionSpace L s D O) p := by
  have he0 : sortedWeightBasisEnum D lam hP (aTop D lam hP) = Sum.inl () := (sortedWeightBasisEnum D lam hP).apply_symm_apply _
  rw [gMat, LinearMap.toMatrix_apply, bWb_repr, he0, repr_inl]
  show constantCoeff (unipotentTupleLeftTranslation (ChangeOfWeight.LoCm.pointMatrixIntegral p) (((monomialSpanEquivClassicalSpace (s := s) (D := D) lam hh.hτ hh.hτu).symm (bs b) :
    spanV D lam O) : MvPolynomial _ O)) = _
  rw [constantCoeff_unipotentLeftTranslation]
  exact congrFun (res_symm lam hh.hτ hh.hτu (bs b)) p

end PhiModuleTheory.O.UnipotentLeftTranslation
end
end
section

noncomputable section
namespace PhiModuleTheory.O.UnipotentLeftTranslation
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.GoodLowerTriangular ChangeOfWeight.MinorMonomialLattice ChangeOfWeight.LoFn Matrix MvPolynomial Finset PhiModuleTheory.D

variable {F : Type} [Field F] {O : Subring F} [IsLocalRing O] {L : LocalDataAtP O} {s : ℕ} (D : Finset L.Emb)
  (lam : L.Emb → Fin L.m → ℤ) (hh : Hyp L s) {β₁ : Type} [Fintype β₁] [DecidableEq β₁]
  (bs : Module.Basis β₁ O (ChangeOfWeight.LoCm.classicalSpace lam s D)) (hP : IsPrincipalIdealRing O)

theorem conj_eq (hlam : ∀ e, Antitone (lam e)) (hU : LowUp L s D) {γ : L.IntegralMatrix₂} (hγ : γ ∈ L.IwahoriTorusMonoid) (p : Pt L s D) :
    gMat D lam hh bs hP p * clMat L s hh lam hlam D hU bs O γ * gMat' D lam hh bs hP (ptAct γ p) =
      LinearMap.toMatrix (sortedWeightBasis D lam hP) (sortedWeightBasis D lam hP) (conjugatedClassicalAction lam hh hlam hU ⟨γ, hγ⟩ p) := by
  rw [gMat, gMat', clMat_eq lam hh hlam hU bs hγ, ← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp]
  congr 1

theorem Gm_tri (hlam : ∀ e, Antitone (lam e)) (hU : LowUp L s D) {γ : L.IntegralMatrix₂} (hγ : γ ∈ L.IwahoriTorusMonoid) (p : Pt L s D)
    (a' a : Fin (Fintype.card (weightBasisIndex D lam hP))) :
    (a' < a → (gMat D lam hh bs hP p * clMat L s hh lam hlam D hU bs O γ * gMat' D lam hh bs hP (ptAct γ p)) a' a = 0) ∧
      (gMat D lam hh bs hP p * clMat L s hh lam hlam D hU bs O γ * gMat' D lam hh bs hP (ptAct γ p)) a a =
        twW L s D O lam (muWt D lam (wtJ D lam hP (sortedWeightBasisEnum D lam hP a))) γ p := by
  rw [conj_eq D lam hh bs hP hlam hU hγ p, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, bWb_apply,
    bWb_repr, bWb_repr]
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨hk, hne⟩ := ord_le D lam hP h
    rw [tri_K D lam hh hlam hU hP ⟨γ, hγ⟩ p _ _ hk, if_neg hne]
  · rw [tri_K D lam hh hlam hU hP ⟨γ, hγ⟩ p _ _ le_rfl, if_pos rfl]

end PhiModuleTheory.O.UnipotentLeftTranslation
end
end
section

noncomputable section
namespace PhiModuleTheory.O
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.GoodLowerTriangular ChangeOfWeight.MinorMonomialLattice ChangeOfWeight.LoFn Matrix MvPolynomial Finset PhiModuleTheory.D PhiModuleTheory.O.UnipotentLeftTranslation

theorem vGauge : VGauge := by
  intro F _ O _ L s D β₁ _ _ lam hh hlam hU bs hP
  have he0 : sortedWeightBasisEnum D lam hP (aTop D lam hP) = Sum.inl () := (sortedWeightBasisEnum D lam hP).apply_symm_apply _
  refine ⟨Fintype.card (weightBasisIndex D lam hP), fun a => muWt D lam (wtJ D lam hP (sortedWeightBasisEnum D lam hP a)),
    gMat D lam hh bs hP, gMat' D lam hh bs hP, aTop D lam hP,
    fun x y => ⟨Gm_poly D lam hh bs hP x y, gMat'_poly D lam hh bs hP x y⟩, Gm_inv D lam hh bs hP,
    fun γ hγ p a' a => Gm_tri D lam hh bs hP hlam hU hγ p a' a, fun a => ?_, a0_le D lam hP, ?_, ?_,
    Gm_first D lam hh bs hP⟩
  · obtain ⟨c, hc⟩ := exists_monomialWeight_eq_indexWeight D lam hP (sortedWeightBasisEnum D lam hP a)
    have hμ : muWt D lam (wtJ D lam hP (sortedWeightBasisEnum D lam hP a)) = muC lam c := by rw [shiftedWeight_eq, hc]
    simp only [hμ]
    exact ⟨pieceWeight_shiftedWeight lam hlam c, fun e k => exists_le_shiftedWeight_le lam hlam c e k⟩
  · show muWt D lam (wtJ D lam hP (sortedWeightBasisEnum D lam hP (aTop D lam hP))) = lam
    rw [he0]
    funext e j
    simp [muWt, wtJ]
  · intro a ha
    have hne : sortedWeightBasisEnum D lam hP a ≠ Sum.inl () := fun h => ha (by rw [aTop, ← h, Equiv.symm_apply_apply])
    obtain ⟨c, hc⟩ := exists_monomialWeight_eq_indexWeight D lam hP (sortedWeightBasisEnum D lam hP a)
    have hpos := weightSortKey_indexWeight_pos D lam hP _ hne
    have hc0 : classicalMonomialWeight lam c ≠ 0 := fun h0 => by
      rw [← hc, h0, map_zero] at hpos
      exact lt_irrefl _ hpos
    have hμ : muWt D lam (wtJ D lam hP (sortedWeightBasisEnum D lam hP a)) = muC lam c := by rw [shiftedWeight_eq, hc]
    simp only [hμ]
    exact exists_shiftedWeight_ne_of_monomialWeight_ne_zero lam hc0

end PhiModuleTheory.O
end
end
