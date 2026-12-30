import Gln.Reciprocity.RegularWeight.Families.WeightFlag.PieceWeights
import Gln.Reciprocity.RegularWeight.Families.Classicality.MixedTwistedModules
import Gln.Reciprocity.RegularWeight.Families.Distributions.ConcretePoints
import Gln.Reciprocity.RegularWeight.Families.Distributions.WeightedDivisibility
import Gln.Reciprocity.RegularWeight.Families.Classicality.AnnihilatorChain
import Gln.Reciprocity.RegularWeight.Families.DeRhamComplex.SplitJacobian
section

noncomputable section
namespace PhiModuleTheory.O.UnipotentLeftTranslation
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.GoodLowerTriangular ChangeOfWeight.MinorMonomialLattice Matrix MvPolynomial

variable {F : Type} [Field F] {O : Subring F} {L : LocalDataAtP O} {s : ℕ} {D : Finset L.Emb}

theorem unitriangularOfCoords_leftTranslation {R : Type} [CommRing R] {ι : Type} {m : ℕ} (n : ι → Matrix (Fin m) (Fin m) R)
    (hn : ∀ e, ChangeOfWeight.IwahoriLUDecomposition.IsUni (n e)) (e : ι) :
    UnitriangularOfCoords (fun r => unipotentTupleLeftTranslation n (X (e, r))) = constR ι m (n e) * genericUnitriangular₂ ι R m e := by
  have h := unitriangularOfCoords_map_leftTranslation (RingHom.id _) n hn e
  simpa only [RingHom.id_apply, RingHom.mapMatrix_id] using h

def cauchyBinetCoeff {R : Type} [CommRing R] (lam : L.Emb → Fin L.m → ℤ) (n : D → Matrix (Fin L.m) (Fin L.m) R)
    (c c' : EmbeddingMonomialIndex L D lam) : R :=
  ∏ e : D, ∏ k : Fin L.m, ∏ r : Fin (wMult (lam e) k), sortedMinor₂ (c e k r) (c' e k r) (n e)

theorem unipotentLeftTranslation_monP_eq_sum {R : Type} [CommRing R] (lam : L.Emb → Fin L.m → ℤ) (n : D → Matrix (Fin L.m) (Fin L.m) R)
    (hn : ∀ e, ChangeOfWeight.IwahoriLUDecomposition.IsUni (n e)) (c : EmbeddingMonomialIndex L D lam) :
    unipotentTupleLeftTranslation n (classicalMonomialPoly R lam c) = ∑ c' : EmbeddingMonomialIndex L D lam, cauchyBinetCoeff lam n c c' • classicalMonomialPoly R lam c' := by
  rw [show unipotentTupleLeftTranslation n (classicalMonomialPoly R lam c) = (unipotentTupleLeftTranslation n : MvPolynomial _ R →ₐ[R] _).toRingHom (classicalMonomialPoly R lam c) from rfl, ringHom_classicalMonomialPoly]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  simp_rw [unitriangularOfCoords_leftTranslation n hn, minorMonomial_mul_cauchyBinet, constR, cmin_mapMatrix₂]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun c' _ => ?_
  rw [smul_eq_C_mul, cauchyBinetCoeff, classicalMonomialPoly, Finset.prod_mul_distrib]
  congr 1
  simp only [map_prod]

variable (lam : L.Emb → Fin L.m → ℤ)

variable (D) in
def spanV (R : Type) [CommRing R] : Submodule R (MvPolynomial (D × UnipotentCoordinates.PositiveRoot L.m) R) :=
  Submodule.span R (Set.range (classicalMonomialPoly R lam))

theorem unipotentLeftTranslation_mem_monomialSpan {R : Type} [CommRing R] (n : D → Matrix (Fin L.m) (Fin L.m) R) (hn : ∀ e, ChangeOfWeight.IwahoriLUDecomposition.IsUni (n e))
    {Q : MvPolynomial (D × UnipotentCoordinates.PositiveRoot L.m) R} (hQ : Q ∈ spanV D lam R) : unipotentTupleLeftTranslation n Q ∈ spanV D lam R := by
  have hle : spanV D lam R ≤ (spanV D lam R).comap (unipotentTupleLeftTranslation n : MvPolynomial _ R →ₐ[R] _).toLinearMap := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨c, rfl⟩
    show unipotentTupleLeftTranslation n (classicalMonomialPoly R lam c) ∈ spanV D lam R
    rw [unipotentLeftTranslation_monP_eq_sum lam n hn]
    exact Submodule.sum_mem _ fun c' _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨c', rfl⟩)
  exact hle hQ

def translationOnMonomialSpan {R : Type} [CommRing R] (n : D → Matrix (Fin L.m) (Fin L.m) R) (hn : ∀ e, ChangeOfWeight.IwahoriLUDecomposition.IsUni (n e)) :
    spanV D lam R →ₗ[R] spanV D lam R :=
  (unipotentTupleLeftTranslation n : MvPolynomial _ R →ₐ[R] _).toLinearMap.restrict fun _ hQ => unipotentLeftTranslation_mem_monomialSpan lam n hn hQ

theorem coe_translationOnMonomialSpan {R : Type} [CommRing R] (n : D → Matrix (Fin L.m) (Fin L.m) R) (hn : ∀ e, ChangeOfWeight.IwahoriLUDecomposition.IsUni (n e))
    (Q : spanV D lam R) : (translationOnMonomialSpan lam n hn Q : MvPolynomial _ R) = unipotentTupleLeftTranslation n Q := rfl

theorem resL_map : (spanV D lam O).map (restrictToPointsLinear L s D) = ChangeOfWeight.LoCm.classicalSpace lam s D := by
  rw [spanV, Submodule.map_span, ← Set.range_comp, ChangeOfWeight.LoCm.classicalSpace]
  congr 2
  funext c
  exact restrict_classicalMonomialPoly lam c

theorem restrictToPointsLinear_injective (hτ : ∀ e, L.τ e L.ϖp ≠ 0) (hτu : ∀ e, ¬ IsUnit (L.τ e L.ϖp)) :
    Function.Injective (restrictToPointsLinear L s D) := fun a b h =>
  sub_eq_zero.1 (res_inj hτ hτu (by
    have : restrictToPointsLinear L s D (a - b) = 0 := by rw [map_sub, h, sub_self]
    exact this))

def monomialSpanEquivClassicalSpace (hτ : ∀ e, L.τ e L.ϖp ≠ 0) (hτu : ∀ e, ¬ IsUnit (L.τ e L.ϖp)) :
    spanV D lam O ≃ₗ[O] ChangeOfWeight.LoCm.classicalSpace lam s D :=
  (Submodule.equivMapOfInjective (restrictToPointsLinear L s D) (restrictToPointsLinear_injective hτ hτu) (spanV D lam O)).trans
    (LinearEquiv.ofEq _ _ (resL_map lam))

theorem phi_apply (hτ : ∀ e, L.τ e L.ϖp ≠ 0) (hτu : ∀ e, ¬ IsUnit (L.τ e L.ϖp)) (Q : spanV D lam O) :
    ((monomialSpanEquivClassicalSpace (s := s) lam hτ hτu Q : ChangeOfWeight.LoCm.classicalSpace lam s D) : ChangeOfWeight.LoFn.PointFunctionSpace L s D O) = resPt s (Q : MvPolynomial _ O) :=
  rfl

end PhiModuleTheory.O.UnipotentLeftTranslation
end
end
section

noncomputable section
namespace PhiModuleTheory.O.UnipotentLeftTranslation
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.GoodLowerTriangular ChangeOfWeight.MinorMonomialLattice Matrix MvPolynomial

section hom
variable {ι : Type} [DecidableEq ι] {m : ℕ} {R : Type} [CommRing R]

def fBas (e : ι) (i : Fin m) : ι → Fin m → ℤ := Pi.single e (Pi.single i 1)

def wVar (v : ι × UnipotentCoordinates.PositiveRoot m) : ι → Fin m → ℤ := fBas v.1 v.2.1.2 - fBas v.1 v.2.1.1

theorem genericUnitriangular_isWeightedHomogeneous (e : ι) (i j : Fin m) :
    IsWeightedHomogeneous wVar (genericUnitriangular₂ ι R m e i j) (fBas e j - fBas e i) := by
  simp only [genericUnitriangular₂, UnitriangularOfCoords, of_apply]
  split_ifs with h h'
  · exact isWeightedHomogeneous_X R wVar (e, ⟨(i, j), h⟩)
  · subst h'; rw [sub_self]; exact isWeightedHomogeneous_one R wVar
  · exact isWeightedHomogeneous_zero R wVar _

theorem det_hom {k : ℕ} {σ : Type} (w : σ → ι → Fin m → ℤ) (M : Matrix (Fin k) (Fin k) (MvPolynomial σ R))
    (g h : Fin k → ι → Fin m → ℤ) (hM : ∀ a b, IsWeightedHomogeneous w (M a b) (g b - h a)) :
    IsWeightedHomogeneous w M.det (∑ b, g b - ∑ a, h a) := by
  rw [det_apply]
  refine IsWeightedHomogeneous.sum _ _ _ fun σ' _ => ?_
  have hp := IsWeightedHomogeneous.prod Finset.univ (fun b => M (σ' b) b) (fun b => g b - h (σ' b))
    (fun b _ => hM (σ' b) b)
  have he : ∑ b, (g b - h (σ' b)) = ∑ b, g b - ∑ a, h a := by
    rw [Finset.sum_sub_distrib, Equiv.sum_comp σ' h]
  rw [he] at hp
  have hs : (Equiv.Perm.sign σ' • ∏ b, M (σ' b) b : MvPolynomial σ R) =
      C ((((Equiv.Perm.sign σ' : ℤˣ) : ℤ) : R)) * ∏ b, M (σ' b) b := by
    rw [Units.smul_def, zsmul_eq_mul, map_intCast]
  rw [hs]
  simpa using hp.C_mul ((((Equiv.Perm.sign σ' : ℤˣ) : ℤ) : R))

def lastColumnsMinorWeight {k : ℕ} (hk : k ≤ m) (e : ι) (I : CardSubset m k) : ι → Fin m → ℤ :=
  ∑ b, fBas e (lastColumns hk b) - ∑ a, fBas e (sortedEnum I a)

theorem isWeightedHomogeneous_dltI_genY {k : ℕ} (hk : k ≤ m) (e : ι) (I : CardSubset m k) :
    IsWeightedHomogeneous wVar (lastColumnsMinor hk I (genericUnitriangular₂ ι R m e)) (lastColumnsMinorWeight hk e I) :=
  det_hom wVar _ (fun b => fBas e (lastColumns hk b)) (fun a => fBas e (sortedEnum I a)) fun a b => genericUnitriangular_isWeightedHomogeneous e _ _

end hom

variable {F : Type} [Field F] {O : Subring F} {L : LocalDataAtP O} {D : Finset L.Emb}
  (lam : L.Emb → Fin L.m → ℤ)

def classicalMonomialWeight (c : EmbeddingMonomialIndex L D lam) : D → Fin L.m → ℤ :=
  ∑ e : D, ∑ k : Fin L.m, ∑ r : Fin (wMult (lam e) k), lastColumnsMinorWeight k.isLt e (c e k r)

theorem classicalMonomialPoly_isWeightedHomogeneous (R : Type) [CommRing R] (c : EmbeddingMonomialIndex L D lam) : IsWeightedHomogeneous wVar (classicalMonomialPoly R lam c) (classicalMonomialWeight lam c) := by
  refine IsWeightedHomogeneous.prod _ _ _ fun e _ => ?_
  refine IsWeightedHomogeneous.prod _ _ _ fun k _ => ?_
  exact IsWeightedHomogeneous.prod _ _ _ fun r _ => isWeightedHomogeneous_dltI_genY k.isLt e (c e k r)

end PhiModuleTheory.O.UnipotentLeftTranslation
end
end
section

noncomputable section
namespace PhiModuleTheory.O.UnipotentLeftTranslation
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.GoodLowerTriangular ChangeOfWeight.MinorMonomialLattice Matrix MvPolynomial Finset

section keyW
variable {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ}

def weightSortKey : (ι → Fin m → ℤ) →+ ℤ where
  toFun ν := ∑ e, ∑ i : Fin m, ((i : ℕ) : ℤ) * ν e i
  map_zero' := by simp
  map_add' a b := by simp [mul_add, Finset.sum_add_distrib]

theorem keyW_fBas (e : ι) (i : Fin m) : weightSortKey (fBas e i) = ((i : ℕ) : ℤ) := by
  show ∑ x, ∑ y : Fin m, ((y : ℕ) : ℤ) * fBas e i x y = _
  rw [Finset.sum_eq_single e (fun b _ hb => by simp [fBas, Pi.single_apply, hb]) (by simp)]
  rw [Finset.sum_eq_single i (fun b _ hb => by simp [fBas, Pi.single_apply, hb]) (by simp)]
  simp [fBas]

theorem keyW_minW {k : ℕ} (hk : k ≤ m) (e : ι) (I : CardSubset m k) :
    weightSortKey (lastColumnsMinorWeight hk e I) = ∑ b, ((lastColumns hk b : ℕ) : ℤ) - ∑ a, ((sortedEnum I a : ℕ) : ℤ) := by
  simp [lastColumnsMinorWeight, map_sub, map_sum, keyW_fBas]

theorem enum_strict {k : ℕ} (I : CardSubset m k) : StrictMono (sortedEnum I) := (I.1.orderEmbOfFin I.2).strictMono

theorem enum_le {k : ℕ} (hk : k ≤ m) (I : CardSubset m k) (a : Fin k) : (sortedEnum I a : ℕ) ≤ lastColumns hk a := by
  have hmono := enum_strict I
  have h1 : ((Finset.Ici a).image (sortedEnum I)).card = k - a := by
    rw [card_image_of_injective _ hmono.injective, Fin.card_Ici]
  have h2 : (Finset.Ici a).image (sortedEnum I) ⊆ Finset.Ici (sortedEnum I a) := by
    intro x hx
    obtain ⟨b, hb, rfl⟩ := mem_image.1 hx
    exact mem_Ici.2 (hmono.monotone (mem_Ici.1 hb))
  have h3 := card_le_card h2
  rw [h1, Fin.card_Ici] at h3
  simp only [lastColumns]
  omega

def RowLe {k : ℕ} (J I : CardSubset m k) : Prop := ∀ a, sortedEnum J a ≤ sortedEnum I a

theorem enum_ext {k : ℕ} {J I : CardSubset m k} (h : sortedEnum J = sortedEnum I) : J = I := by
  apply Subtype.ext
  rw [← image_sortedEnum J, ← image_sortedEnum I, h]

theorem sum_le_of_rowLe {k : ℕ} {J I : CardSubset m k} (h : RowLe J I) :
    ∑ a, ((sortedEnum J a : ℕ) : ℤ) ≤ ∑ a, ((sortedEnum I a : ℕ) : ℤ) ∧
      (∑ a, ((sortedEnum J a : ℕ) : ℤ) = ∑ a, ((sortedEnum I a : ℕ) : ℤ) → J = I) := by
  have hle : ∀ a ∈ (univ : Finset (Fin k)), ((sortedEnum J a : ℕ) : ℤ) ≤ ((sortedEnum I a : ℕ) : ℤ) :=
    fun a _ => by exact_mod_cast (h a)
  refine ⟨sum_le_sum hle, fun he => enum_ext (funext fun a => ?_)⟩
  have := (sum_eq_sum_iff_of_le hle).1 he a (mem_univ a)
  exact Fin.ext (by exact_mod_cast this)

def lastIndicesSubset {k : ℕ} (hk : k ≤ m) : CardSubset m k :=
  ⟨univ.image (lastColumns hk), by rw [card_image_of_injective _ (lastColumns_injective hk)]; simp⟩

theorem enum_lastIndicesSubset {k : ℕ} (hk : k ≤ m) : sortedEnum (lastIndicesSubset hk) = lastColumns hk := by
  symm
  exact Finset.orderEmbOfFin_unique (lastIndicesSubset hk).2 (fun x => mem_image_of_mem _ (mem_univ x))
    (fun a b h => (lastColumns_lt_iff hk a b).2 h)

theorem weightSortKey_minorWeight_nonneg {k : ℕ} (hk : k ≤ m) (e : ι) (I : CardSubset m k) : 0 ≤ weightSortKey (lastColumnsMinorWeight hk e I) := by
  rw [keyW_minW, sub_nonneg]
  exact sum_le_sum fun a _ => by exact_mod_cast enum_le hk I a

theorem eq_lastIndicesSubset_of_weightSortKey_eq_zero {k : ℕ} (hk : k ≤ m) (e : ι) (I : CardSubset m k) (h : weightSortKey (lastColumnsMinorWeight hk e I) = 0) : I = lastIndicesSubset hk := by
  rw [keyW_minW, sub_eq_zero] at h
  have hle : ∀ a ∈ (univ : Finset (Fin k)), ((sortedEnum I a : ℕ) : ℤ) ≤ ((lastColumns hk a : ℕ) : ℤ) :=
    fun a _ => by exact_mod_cast enum_le hk I a
  refine enum_ext (funext fun a => ?_)
  rw [enum_lastIndicesSubset]
  have := (sum_eq_sum_iff_of_le hle).1 h.symm a (mem_univ a)
  exact Fin.ext (by exact_mod_cast this)

theorem minW_topS {k : ℕ} (hk : k ≤ m) (e : ι) : lastColumnsMinorWeight hk e (lastIndicesSubset hk) = 0 := by
  rw [lastColumnsMinorWeight, enum_lastIndicesSubset, sub_self]

end keyW

end PhiModuleTheory.O.UnipotentLeftTranslation
end
end
section

noncomputable section
namespace PhiModuleTheory.O.UnipotentLeftTranslation
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.GoodLowerTriangular ChangeOfWeight.MinorMonomialLattice Matrix MvPolynomial Finset

section ev
variable {ι : Type} [DecidableEq ι] {m : ℕ}

theorem basisWeight_apply₂ (e' e : ι) (x i : Fin m) : fBas e' x e i = if e = e' then (if i = x then 1 else 0) else 0 := by
  simp only [fBas, Pi.single_apply]
  split_ifs with h1 h2 <;> simp_all

theorem sum_last_ind {k : ℕ} (hk : k ≤ m) (i : Fin m) :
    (∑ b, if i = lastColumns hk b then (1 : ℤ) else 0) = if m - k ≤ (i : ℕ) then 1 else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨(i : ℕ) - (m - k), by omega⟩]
    · rw [if_pos]; ext; simp [lastColumns]; omega
    · intro b _ hb
      rw [if_neg]
      intro h'
      apply hb
      ext; simp only [lastColumns, Fin.ext_iff] at h' ⊢; omega
    · simp
  · refine Finset.sum_eq_zero fun b _ => if_neg fun h' => h ?_
    rw [h']; simp [lastColumns]

theorem sum_enum_ind {k : ℕ} (I : CardSubset m k) (i : Fin m) :
    0 ≤ (∑ a, if i = sortedEnum I a then (1 : ℤ) else 0) ∧ (∑ a, if i = sortedEnum I a then (1 : ℤ) else 0) ≤ 1 := by
  refine ⟨Finset.sum_nonneg fun a _ => by split_ifs <;> norm_num, ?_⟩
  rw [Finset.sum_boole]
  have : (univ.filter fun a => i = sortedEnum I a).card ≤ 1 :=
    Finset.card_le_one.2 fun a ha b hb =>
      (enum_strict I).injective ((mem_filter.1 ha).2.symm.trans (mem_filter.1 hb).2)
  exact_mod_cast this

theorem lastColumnsMinorWeight_apply_self [Fintype ι] {k : ℕ} (hk : k ≤ m) (e : ι) (I : CardSubset m k) (i : Fin m) :
    lastColumnsMinorWeight hk e I e i = (if m - k ≤ (i : ℕ) then 1 else 0) - ∑ a, if i = sortedEnum I a then (1 : ℤ) else 0 := by
  simp only [lastColumnsMinorWeight, Pi.sub_apply, Finset.sum_apply, basisWeight_apply₂, if_true]
  rw [sum_last_ind]

theorem lastColumnsMinorWeight_apply_ne {k : ℕ} (hk : k ≤ m) {e' e : ι} (h : e ≠ e') (I : CardSubset m k) : lastColumnsMinorWeight hk e' I e = 0 := by
  funext i
  simp [lastColumnsMinorWeight, Finset.sum_apply, basisWeight_apply₂, h]

theorem sum_basisWeight_self [Fintype ι] (e : ι) (x : Fin m) : ∑ i, fBas e x e i = 1 := by
  simp [basisWeight_apply₂]

end ev

variable {F : Type} [Field F] {O : Subring F} {L : LocalDataAtP O} {D : Finset L.Emb}
  (lam : L.Emb → Fin L.m → ℤ)

theorem classicalMonomialWeight_apply (c : EmbeddingMonomialIndex L D lam) (e : D) (i : Fin L.m) :
    classicalMonomialWeight lam c e i = ∑ k : Fin L.m, ∑ r : Fin (wMult (lam e) k),
      ((if L.m - ((k : ℕ) + 1) ≤ (i : ℕ) then 1 else 0) - ∑ a, if i = sortedEnum (c e k r) a then (1 : ℤ) else 0) := by
  simp only [classicalMonomialWeight, Finset.sum_apply]
  rw [Finset.sum_eq_single e]
  · simp only [lastColumnsMinorWeight_apply_self]
  · intro e' _ he'
    simp [lastColumnsMinorWeight_apply_ne _ (Ne.symm he')]
  · simp

def topMonomialIndex : EmbeddingMonomialIndex L D lam := fun _ k _ => lastIndicesSubset k.isLt

theorem classicalMonomialWeight_top : classicalMonomialWeight lam (topMonomialIndex lam) = (0 : D → Fin L.m → ℤ) := by
  simp [classicalMonomialWeight, topMonomialIndex, minW_topS]

theorem keyW_monW (c : EmbeddingMonomialIndex L D lam) : weightSortKey (classicalMonomialWeight lam c) =
    ∑ e : D, ∑ k : Fin L.m, ∑ r : Fin (wMult (lam e) k), weightSortKey (lastColumnsMinorWeight k.isLt e (c e k r)) := by
  simp [classicalMonomialWeight, map_sum]

theorem keyW_monW_nonneg (c : EmbeddingMonomialIndex L D lam) : 0 ≤ weightSortKey (classicalMonomialWeight lam c) := by
  rw [keyW_monW]
  exact Finset.sum_nonneg fun e _ => Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun r _ => weightSortKey_minorWeight_nonneg _ _ _

theorem eq_topMonomialIndex_of_weightSortKey_eq_zero {c : EmbeddingMonomialIndex L D lam} (h : weightSortKey (classicalMonomialWeight lam c) = 0) : c = topMonomialIndex lam := by
  rw [keyW_monW] at h
  funext e k r
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun e _ => Finset.sum_nonneg fun k _ =>
    Finset.sum_nonneg fun r _ => weightSortKey_minorWeight_nonneg _ _ _).1 h e (mem_univ _)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
    Finset.sum_nonneg fun r _ => weightSortKey_minorWeight_nonneg _ _ _).1 h1 k (mem_univ _)
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun r _ => weightSortKey_minorWeight_nonneg _ _ _).1 h2 r (mem_univ _)
  exact eq_lastIndicesSubset_of_weightSortKey_eq_zero _ _ _ h3

end PhiModuleTheory.O.UnipotentLeftTranslation
end
end
section

noncomputable section
namespace PhiModuleTheory.O.UnipotentLeftTranslation
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.GoodLowerTriangular ChangeOfWeight.MinorMonomialLattice Matrix MvPolynomial Finset

variable {F : Type} [Field F] {O : Subring F} {L : LocalDataAtP O} {D : Finset L.Emb}
  (lam : L.Emb → Fin L.m → ℤ)

theorem unitriangularOfCoords_zero {R : Type} [CommRing R] {m : ℕ} : UnitriangularOfCoords (fun _ : UnipotentCoordinates.PositiveRoot m => (0 : R)) = 1 := by
  ext i j
  simp only [UnitriangularOfCoords, of_apply, one_apply]
  split_ifs with h h' h'' <;> first | rfl | (exact absurd h' (ne_of_lt h))

theorem cc_top (R : Type) [CommRing R] : constantCoeff (classicalMonomialPoly R lam (topMonomialIndex lam) : MvPolynomial (D × UnipotentCoordinates.PositiveRoot L.m) R) = 1 := by
  rw [ringHom_classicalMonomialPoly]
  simp only [constantCoeff_X, unitriangularOfCoords_zero]
  refine Finset.prod_eq_one fun e _ => Finset.prod_eq_one fun k _ => Finset.prod_eq_one fun r _ => ?_
  rw [topMonomialIndex, lastColumnsMinor, enum_lastIndicesSubset, submatrix_one _ (lastColumns_injective _), det_one]

theorem cc_ne (R : Type) [CommRing R] (c : EmbeddingMonomialIndex L D lam) (h : classicalMonomialWeight lam c ≠ 0) :
    constantCoeff (classicalMonomialPoly R lam c : MvPolynomial (D × UnipotentCoordinates.PositiveRoot L.m) R) = 0 := by
  rw [constantCoeff_eq]
  exact (classicalMonomialPoly_isWeightedHomogeneous lam R c).coeff_eq_zero 0 (by rw [map_zero]; exact Ne.symm h)

def muC (c : EmbeddingMonomialIndex L D lam) : L.Emb → Fin L.m → ℤ :=
  fun e j => if h : e ∈ D then lam e j - classicalMonomialWeight lam c ⟨e, h⟩ j.rev else lam e j

theorem shiftedWeight_eq_of_monomialWeight_eq_zero {c : EmbeddingMonomialIndex L D lam} (h : classicalMonomialWeight lam c = 0) : muC lam c = lam := by
  funext e j
  simp only [muC]
  split_ifs <;> simp [h]

theorem exists_shiftedWeight_ne_of_monomialWeight_ne_zero {c : EmbeddingMonomialIndex L D lam} (h : classicalMonomialWeight lam c ≠ 0) : ∃ e ∈ D, muC lam c e ≠ lam e := by
  obtain ⟨e, he⟩ := Function.ne_iff.1 h
  obtain ⟨i, hi⟩ := Function.ne_iff.1 he
  refine ⟨e, e.2, fun h' => hi ?_⟩
  have := congrFun h' i.rev
  simp only [muC, dif_pos e.2, Fin.rev_rev, sub_eq_self] at this
  exact this

theorem sum_basisWeight {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} (e' e : ι) (x : Fin m) :
    ∑ i, fBas e' x e i = if e = e' then 1 else 0 := by
  simp [basisWeight_apply₂]

theorem sum_lastColumnsMinorWeight {ι : Type} [Fintype ι] [DecidableEq ι] {m k : ℕ} (hk : k ≤ m) (e' e : ι) (I : CardSubset m k) :
    ∑ i, lastColumnsMinorWeight hk e' I e i = 0 := by
  simp only [lastColumnsMinorWeight, Pi.sub_apply, Finset.sum_apply, Finset.sum_sub_distrib]
  rw [Finset.sum_comm, Finset.sum_comm (γ := Fin m)]
  simp [sum_basisWeight]

theorem sum_classicalMonomialWeight (c : EmbeddingMonomialIndex L D lam) (e : D) : ∑ i, classicalMonomialWeight lam c e i = 0 := by
  simp only [classicalMonomialWeight, Finset.sum_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun e' _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun r _ => sum_lastColumnsMinorWeight _ _ _ _

end PhiModuleTheory.O.UnipotentLeftTranslation
end
end
section

noncomputable section
namespace PhiModuleTheory.O.UnipotentLeftTranslation
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.GoodLowerTriangular ChangeOfWeight.MinorMonomialLattice Matrix MvPolynomial Finset

section ps
variable {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ}

theorem partialSum_basisWeight_rev (e' e : ι) (x r : Fin m) :
    ∑ j ∈ univ.filter (· ≤ r), fBas e' x e j.rev = if e = e' ∧ x.rev ≤ r then 1 else 0 := by
  have hr : ∀ j : Fin m, (j.rev = x ↔ j = x.rev) :=
    fun j => ⟨fun h => by rw [← h, Fin.rev_rev], fun h => by rw [h, Fin.rev_rev]⟩
  by_cases he : e = e'
  · simp only [basisWeight_apply₂, he, if_true, true_and]
    simp_rw [hr]
    rw [Finset.sum_ite_eq']
    simp [mem_filter]
  · simp [basisWeight_apply₂, he]

theorem partialSum_lastColumnsMinorWeight_nonneg {k : ℕ} (hk : k ≤ m) (e' e : ι) (I : CardSubset m k) (r : Fin m) :
    0 ≤ ∑ j ∈ univ.filter (· ≤ r), lastColumnsMinorWeight hk e' I e j.rev := by
  simp only [lastColumnsMinorWeight, Pi.sub_apply, Finset.sum_apply, Finset.sum_sub_distrib]
  have e2 : (∑ x ∈ univ.filter (· ≤ r), ∑ a, fBas e' (sortedEnum I a) e x.rev) =
      ∑ a, ∑ x ∈ univ.filter (· ≤ r), fBas e' (sortedEnum I a) e x.rev := Finset.sum_comm
  have e1 : (∑ x ∈ univ.filter (· ≤ r), ∑ a, fBas e' (lastColumns hk a) e x.rev) =
      ∑ a, ∑ x ∈ univ.filter (· ≤ r), fBas e' (lastColumns hk a) e x.rev := Finset.sum_comm
  rw [e1, e2]
  simp only [partialSum_basisWeight_rev]
  apply sub_nonneg.2
  apply Finset.sum_le_sum
  intro a _
  have hle : (lastColumns hk a).rev ≤ (sortedEnum I a).rev := Fin.rev_le_rev.2 (enum_le hk I a)
  split_ifs with h1 h2 <;> first | exact absurd ⟨h1.1, le_trans hle h1.2⟩ h2 | norm_num

end ps

variable {F : Type} [Field F] {O : Subring F} {L : LocalDataAtP O} {D : Finset L.Emb}
  (lam : L.Emb → Fin L.m → ℤ)

theorem partialSum_classicalMonomialWeight_nonneg (c : EmbeddingMonomialIndex L D lam) (e : D) (r : Fin L.m) :
    0 ≤ ∑ j ∈ univ.filter (· ≤ r), classicalMonomialWeight lam c e j.rev := by
  simp only [classicalMonomialWeight, Finset.sum_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_nonneg fun e' _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_nonneg fun k _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_nonneg fun q _ => partialSum_lastColumnsMinorWeight_nonneg _ _ _ _ _

theorem domLe_shiftedWeight (c : EmbeddingMonomialIndex L D lam) (e : L.Emb) : DomLe (muC lam c e) (lam e) := by
  by_cases he : e ∈ D
  · have hs : ∑ j : Fin L.m, classicalMonomialWeight lam c ⟨e, he⟩ j.rev = 0 := by
      rw [show (∑ j : Fin L.m, classicalMonomialWeight lam c ⟨e, he⟩ j.rev) = ∑ j, classicalMonomialWeight lam c ⟨e, he⟩ (Fin.revPerm j) from rfl,
        Equiv.sum_comp Fin.revPerm (classicalMonomialWeight lam c ⟨e, he⟩), sum_classicalMonomialWeight]
    refine ⟨?_, fun r => ?_⟩
    · simp only [muC, dif_pos he, Finset.sum_sub_distrib, hs, sub_zero]
    · simp only [muC, dif_pos he, Finset.sum_sub_distrib]
      linarith [partialSum_classicalMonomialWeight_nonneg lam c ⟨e, he⟩ r]
  · refine ⟨?_, fun r => ?_⟩ <;> simp [muC, dif_neg he]

end PhiModuleTheory.O.UnipotentLeftTranslation
end
end
section

noncomputable section
namespace PhiModuleTheory.O.UnipotentLeftTranslation
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.GoodLowerTriangular ChangeOfWeight.MinorMonomialLattice Matrix MvPolynomial Finset

variable {F : Type} [Field F] {O : Subring F} {L : LocalDataAtP O} {D : Finset L.Emb}
  (lam : L.Emb → Fin L.m → ℤ)

theorem ind_rev (j k' : Fin L.m) :
    (if L.m - ((k' : ℕ) + 1) ≤ (j.rev : ℕ) then (1 : ℤ) else 0) = if j ≤ k' then 1 else 0 := by
  have hj := j.2; have hk := k'.2
  simp only [Fin.val_rev, Fin.le_def]
  split_ifs <;> omega

theorem sum_ind (e : D) (j : Fin L.m) :
    (∑ k' : Fin L.m, ∑ _r : Fin (wMult (lam e) k'), if j ≤ k' then (1 : ℤ) else 0) =
      ∑ k' : Fin L.m, if j ≤ k' then (wMult (lam e) k' : ℤ) else 0 := by
  refine Finset.sum_congr rfl fun k' _ => ?_
  rw [Finset.sum_const, card_univ, Fintype.card_fin]
  split_ifs <;> simp

theorem classicalMonomialWeight_rev_le (hlam : ∀ e, Antitone (lam e)) (c : EmbeddingMonomialIndex L D lam) (e : D) (j : Fin L.m) :
    classicalMonomialWeight lam c e j.rev ≤ lam e j - wDet (lam e) := by
  rw [classicalMonomialWeight_apply, ← sum_wMult_eq_sub_wDet (lam e) (hlam e) (L.m - 1 - j) j (by have := j.2; omega), ← sum_ind]
  refine Finset.sum_le_sum fun k' _ => Finset.sum_le_sum fun r _ => ?_
  rw [ind_rev]
  linarith [(sum_enum_ind (c e k' r) j.rev).1]

theorem le_classicalMonomialWeight_rev (hlam : ∀ e, Antitone (lam e)) (c : EmbeddingMonomialIndex L D lam) (e : D) (j : Fin L.m) :
    lam e j - lam e ⟨0, by have := j.2; omega⟩ ≤ classicalMonomialWeight lam c e j.rev := by
  have h0 := sum_wMult_eq_sub_wDet (lam e) (hlam e) (L.m - 1) ⟨0, by have := j.2; omega⟩ (by have := j.2; simp; omega)
  have hj := sum_wMult_eq_sub_wDet (lam e) (hlam e) (L.m - 1 - j) j (by have := j.2; omega)
  have hall : (∑ k' : Fin L.m, if (⟨0, by have := j.2; omega⟩ : Fin L.m) ≤ k' then (wMult (lam e) k' : ℤ) else 0) =
      ∑ k' : Fin L.m, ∑ _r : Fin (wMult (lam e) k'), (1 : ℤ) := by
    refine Finset.sum_congr rfl fun k' _ => ?_
    rw [if_pos (Fin.le_def.2 (Nat.zero_le _)), Finset.sum_const, card_univ, Fintype.card_fin]; simp
  have hlow : (∑ k' : Fin L.m, ∑ r : Fin (wMult (lam e) k'), ((if j ≤ k' then (1 : ℤ) else 0) - 1)) ≤ classicalMonomialWeight lam c e j.rev := by
    rw [classicalMonomialWeight_apply]
    refine Finset.sum_le_sum fun k' _ => Finset.sum_le_sum fun r _ => ?_
    rw [ind_rev]
    linarith [(sum_enum_ind (c e k' r) j.rev).2]
  simp only [Finset.sum_sub_distrib] at hlow
  rw [sum_ind, ← hall, h0, hj] at hlow
  linarith

theorem exists_le_shiftedWeight_le (hlam : ∀ e, Antitone (lam e)) (c : EmbeddingMonomialIndex L D lam) (e : L.Emb) (k : Fin L.m) :
    ∃ x y, lam e x ≤ muC lam c e k ∧ muC lam c e k ≤ lam e y := by
  by_cases he : e ∈ D
  · have hm : 0 < L.m := lt_of_le_of_lt (Nat.zero_le _) k.2
    refine ⟨⟨L.m - 1, by omega⟩, ⟨0, hm⟩, ?_, ?_⟩
    · have := classicalMonomialWeight_rev_le lam hlam c ⟨e, he⟩ k
      rw [wDet, dif_pos hm] at this
      simp only [muC, dif_pos he]
      linarith
    · have := le_classicalMonomialWeight_rev lam hlam c ⟨e, he⟩ k
      simp only [muC, dif_pos he]
      linarith
  · exact ⟨k, k, by simp [muC, he]⟩

theorem pieceWeight_shiftedWeight (hlam : ∀ e, Antitone (lam e)) (c : EmbeddingMonomialIndex L D lam) : PieceW L D lam (muC lam c) := by
  refine ⟨fun e => ⟨domLe_shiftedWeight lam c e, fun k => ?_⟩, fun e he => ?_⟩
  · obtain ⟨x, y, h1, h2⟩ := exists_le_shiftedWeight_le lam hlam c e k
    exact ⟨x, y, by linarith [Int.natCast_nonneg L.m], by linarith [Int.natCast_nonneg L.m]⟩
  · funext j; simp [muC, he]

end PhiModuleTheory.O.UnipotentLeftTranslation
end
end
section

noncomputable section
namespace PhiModuleTheory.O.UnipotentLeftTranslation
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.GoodLowerTriangular ChangeOfWeight.MinorMonomialLattice Matrix MvPolynomial Finset

section low
variable {R : Type} [CommRing R] {m : ℕ}

theorem cmin_eq_zero_of_isLowerTriangular {k : ℕ} {b : Matrix (Fin m) (Fin m) R} (hb : b.IsLowerTriangular) (I J : CardSubset m k)
    (h : ¬ RowLe J I) : sortedMinor₂ I J b = 0 := by
  simp only [RowLe, not_forall, not_le] at h
  obtain ⟨a, ha⟩ := h
  rw [sortedMinor₂, det_apply]
  refine Finset.sum_eq_zero fun σ _ => ?_
  have hex : ∃ y, a ≤ y ∧ σ y ≤ a := by
    by_contra hall
    push Not at hall
    have hsub : (Finset.Ici a).image σ ⊆ Finset.Ioi a := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
      exact mem_Ioi.2 (hall y (mem_Ici.1 hy))
    have hc := card_le_card hsub
    rw [card_image_of_injective _ σ.injective, Fin.card_Ici, Fin.card_Ioi] at hc
    have := a.2
    omega
  obtain ⟨y, hy, hσ⟩ := hex
  refine smul_eq_zero_of_right _ (Finset.prod_eq_zero (mem_univ y) ?_)
  simp only [submatrix_apply]
  apply hb
  show sortedEnum I (σ y) < sortedEnum J y
  calc sortedEnum I (σ y) ≤ sortedEnum I a := (enum_strict I).monotone hσ
    _ < sortedEnum J a := ha
    _ ≤ sortedEnum J y := (enum_strict J).monotone hy

theorem cmin_self_of_isLowerTriangular {k : ℕ} {b : Matrix (Fin m) (Fin m) R} (hb : b.IsLowerTriangular) (I : CardSubset m k) :
    sortedMinor₂ I I b = ∏ a, b (sortedEnum I a) (sortedEnum I a) := by
  rw [sortedMinor₂, det_of_isLowerTriangular]
  · rfl
  · intro i j h
    simp only [submatrix_apply]
    exact hb ((enum_strict I) h)

end low

variable {F : Type} [Field F] {O : Subring F} {L : LocalDataAtP O} {D : Finset L.Emb}
  (lam : L.Emb → Fin L.m → ℤ)

theorem rowLe_of_cauchyBinetCoeff_ne_zero {R : Type} [CommRing R] {b : D → Matrix (Fin L.m) (Fin L.m) R} (hb : ∀ e, (b e).IsLowerTriangular)
    {c c' : EmbeddingMonomialIndex L D lam} (h : cauchyBinetCoeff lam b c c' ≠ 0) : ∀ e k r, RowLe (c' e k r) (c e k r) := by
  intro e k r
  by_contra hn
  apply h
  refine Finset.prod_eq_zero (mem_univ e) (Finset.prod_eq_zero (mem_univ k) (Finset.prod_eq_zero (mem_univ r) ?_))
  exact cmin_eq_zero_of_isLowerTriangular (hb e) _ _ hn

theorem weightSortKey_lt_of_rowLe {c c' : EmbeddingMonomialIndex L D lam} (hle : ∀ e k r, RowLe (c' e k r) (c e k r)) (hne : c' ≠ c) :
    weightSortKey (classicalMonomialWeight lam c) < weightSortKey (classicalMonomialWeight lam c') := by
  rw [keyW_monW, keyW_monW]
  have hne' : ∃ e k r, c' e k r ≠ c e k r := by
    by_contra h
    push Not at h
    exact hne (funext fun e => funext fun k => funext fun r => h e k r)
  obtain ⟨e₀, k₀, r₀, h₀⟩ := hne'
  have untw : ∀ e k r, weightSortKey (lastColumnsMinorWeight k.isLt e (c e k r)) ≤ weightSortKey (lastColumnsMinorWeight k.isLt e (c' e k r)) := fun e k r => by
    rw [keyW_minW, keyW_minW]
    linarith [(sum_le_of_rowLe (hle e k r)).1]
  have untw' : weightSortKey (lastColumnsMinorWeight k₀.isLt e₀ (c e₀ k₀ r₀)) < weightSortKey (lastColumnsMinorWeight k₀.isLt e₀ (c' e₀ k₀ r₀)) := by
    rw [keyW_minW, keyW_minW]
    have h1 := sum_le_of_rowLe (hle e₀ k₀ r₀)
    have h2 : ∑ a, ((sortedEnum (c' e₀ k₀ r₀) a : ℕ) : ℤ) ≠ ∑ a, ((sortedEnum (c e₀ k₀ r₀) a : ℕ) : ℤ) :=
      fun h => h₀ (h1.2 h)
    have := lt_of_le_of_ne h1.1 h2
    linarith
  refine Finset.sum_lt_sum (fun e _ => Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun r _ => untw e k r)
    ⟨e₀, mem_univ _, Finset.sum_lt_sum (fun k _ => Finset.sum_le_sum fun r _ => untw e₀ k r)
      ⟨k₀, mem_univ _, Finset.sum_lt_sum (fun r _ => untw e₀ k₀ r) ⟨r₀, mem_univ _, untw'⟩⟩⟩

end PhiModuleTheory.O.UnipotentLeftTranslation
end
end
section

noncomputable section
namespace PhiModuleTheory.O
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries PhiModuleTheory.D PhiModuleTheory.O.WeightDivisibleRename

namespace ZeroOffCoordinates
variable {F : Type} [Field F] {O : Subring F} {L : LocalDataAtP O} {s : ℕ} {S : Finset L.Emb}

open Classical in
def zeroOff (P : PositiveRootVariables L S → Prop) (p : Pt L s S) : Pt L s S := (p.1, fun e q => if P (e, q) then p.2 e q else 0)

open Classical in
theorem mval_ite_zero {ι B : Type} [CommRing B] (P : ι → Prop) [DecidablePred P] (a : ι → B) (l : ι →₀ ℕ) :
    monomialValue₄ (fun w => if P w then a w else 0) l = if (∀ v, l v ≠ 0 → P v) then monomialValue₄ a l else 0 := by
  unfold monomialValue₄
  split_ifs with h
  · exact Finsupp.prod_congr fun v hv => by dsimp only; rw [if_pos (h v (Finsupp.mem_support_iff.mp hv))]
  · push Not at h
    obtain ⟨v, hv, hP⟩ := h
    refine Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hv) ?_
    show (if P v then a v else 0) ^ l v = 0
    rw [if_neg hP, zero_pow hv]

theorem onlyIn_of_val {B : Type} [CommRing B] [IsDomain B] [Algebra O B] {π : B}
    (hcpl : IsAdicComplete (Ideal.span {π}) B) (hπ0 : π ≠ 0) {ϖO : O} (hϖO : algebraMap O B ϖO = π)
    (P : PositiveRootVariables L S → Prop) {f : MvPowerSeries (PositiveRootVariables L S) B} (hf : IsRes (Ideal.span {π}) f) (c : Cos L s)
    (h : ∀ p : Pt L s S, p.1 = c → evF (Ideal.span {π}) f (fun w => algebraMap O B (p.2 w.1 w.2)) =
      evF (Ideal.span {π}) f (fun w => algebraMap O B ((zeroOff P p).2 w.1 w.2))) : OnlyIn L S P f := by
  classical
  have := hcpl
  let Q : (PositiveRootVariables L S →₀ ℕ) → Prop := fun l => ∀ v, l v ≠ 0 → P v
  let hd : (PositiveRootVariables L S →₀ ℕ) → B := fun l => if Q l then 0 else MvPowerSeries.coeff l f
  let cf : CosetMonomialIndex L s S → B := fun l => if l.1 = c then hd l.2 else 0
  have hinj : Function.Injective (fun l : PositiveRootVariables L S →₀ ℕ => ((c, l) : CosetMonomialIndex L s S)) :=
    fun a b hab => congrArg Prod.snd hab
  have h0 : ∀ x : CosetMonomialIndex L s S, x ∉ Set.range (fun l : PositiveRootVariables L S →₀ ℕ => ((c, l) : CosetMonomialIndex L s S)) → cf x = 0 :=
    fun x hx => by
      by_cases hc : x.1 = c
      · exact absurd ⟨x.2, Prod.ext hc.symm rfl⟩ hx
      · simp only [cf, if_neg hc]
  have hhd : IsNull (Ideal.span {π}) hd := fun k => (hf k).subset fun l hl => by
    by_cases hq : Q l
    · simp only [Set.mem_ofPred_eq, hd, if_pos hq] at hl
      exact absurd (zero_mem _) hl
    · simpa only [Set.mem_ofPred_eq, hd, if_neg hq] using hl
  have hcf : IsNull (Ideal.span {π}) cf :=
    isNull_reindex hhd hinj (fun l => by simp only [cf, if_pos rfl]) h0
  have hval : ∀ p, IsLimSum (Ideal.span {π}) (fun l => cf l * cosetMonomialValue L s S B l p) 0 := fun p => by
    by_cases hp : p.1 = c
    · let a : PositiveRootVariables L S → B := fun w => algebraMap O B (p.2 w.1 w.2)
      have ha0 : (fun w : PositiveRootVariables L S => algebraMap O B ((zeroOff P p).2 w.1 w.2)) = fun w => if P w then a w else 0 :=
        funext fun w => by
          rcases w with ⟨e, q⟩
          simp only [zeroOff, a]
          split_ifs <;> simp
      have hA := isLimSum_nsum (hf.isNull_terms a)
      have hB := isLimSum_nsum (hf.isNull_terms (fun w => algebraMap O B ((zeroOff P p).2 w.1 w.2)))
      have hD := hA.add (hB.mul_left (-1))
      have hz : evF (Ideal.span {π}) f a + -1 * evF (Ideal.span {π}) f
          (fun w => algebraMap O B ((zeroOff P p).2 w.1 w.2)) = 0 := by
        rw [← h p hp]; ring
      unfold evF at hz
      rw [hz] at hD
      refine isLimSum_reindex hD hinj (fun l => ?_) fun x hx => by rw [h0 x hx, zero_mul]
      simp only [Pi.add_apply, cf, if_pos rfl, hd, ha0, mval_ite_zero]
      have he : cosetMonomialValue L s S B (c, l) p = monomialValue₄ a l := by
        simp only [cosetMonomialValue, if_pos hp]; rfl
      rw [he]
      by_cases hq : Q l
      · have hq' : ∀ v, l v ≠ 0 → P v := hq
        simp only [Q]
        rw [if_pos hq', if_pos hq']
        ring
      · have hq' : ¬ ∀ v, l v ≠ 0 → P v := hq
        simp only [Q]
        rw [if_neg hq', if_neg hq']
        ring
    · have hz : ∀ l ∉ (∅ : Finset (CosetMonomialIndex L s S)), cf l * cosetMonomialValue L s S B l p = 0 := fun l _ => by
        by_cases hc : l.1 = c
        · have : cosetMonomialValue L s S B l p = 0 := by
            simp only [cosetMonomialValue]; rw [if_neg (fun h' => hp (h'.trans hc))]
          rw [this, mul_zero]
        · simp only [cf, if_neg hc, zero_mul]
      simpa using isLimSum_of_support (I := Ideal.span {π}) ∅ hz
  have hc0 := PositiveRootVariablesFinite.ident_c L s S hcpl hπ0 hϖO cf hcf hval
  intro l hl v hv
  by_contra hP
  have h1 := congrFun hc0 (c, l)
  simp only [cf, if_pos rfl, hd, Pi.zero_apply] at h1
  have hq : ¬ Q l := fun hq => hP (hq v hv)
  rw [if_neg hq] at h1
  exact hl h1

end ZeroOffCoordinates
end PhiModuleTheory.O

end
end
section

noncomputable section
namespace PhiModuleTheory.O
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries PhiModuleTheory.D PhiModuleTheory.O.ZeroOffCoordinates

namespace TwistedCocycleZeroOff
variable {F : Type} [Field F] {O : Subring F} {L : LocalDataAtP O} {s : ℕ} {S : Finset L.Emb}

theorem pointMatrix_congr {p p' : Pt L s S} {e : S} (h1 : p.1 = p'.1) (h2 : p.2 e = p'.2 e) : PointMatrix p e = PointMatrix p' e := by
  unfold PointMatrix; rw [h1, h2]

open Classical in
def xAux (γ : L.IntegralMatrix₂) (e : S) (c : Cos L s) (M : Matrix (Fin L.m) (Fin L.m) F) : UnipotentCoordinates.PositiveRoot L.m → O :=
  fun q => if h : ((omap O L.m ((L.τ e).mapMatrix (cosAct L s γ c).rep))⁻¹ *
      GoodLowerTriangular.upperUnitriangularFactor (embeddedMatrix γ e * M)) q.1.1 q.1.2 / ((L.τ e L.ϖp : O) : F) ^ (s * q.ht) ∈ O then
    ⟨_, h⟩ else 0

theorem xNew_eq (γ : L.IntegralMatrix₂) (p : Pt L s S) (e : S) : xNew γ p e = xAux γ e p.1 (PointMatrix p e) := rfl

theorem xNew_congr (γ : L.IntegralMatrix₂) {p p' : Pt L s S} {e : S} (h1 : p.1 = p'.1) (h2 : p.2 e = p'.2 e) :
    xNew γ p e = xNew γ p' e := by
  rw [xNew_eq, xNew_eq, pointMatrix_congr h1 h2, h1]

theorem lowerFactor_congr (γ : L.IntegralMatrix₂) {p p' : Pt L s S} {e : S} (h1 : p.1 = p'.1) (h2 : p.2 e = p'.2 e) :
    lowB γ p e = lowB γ p' e := by
  unfold lowB; rw [pointMatrix_congr h1 h2]

theorem upt_congr_of_fst_eq_of_snd_eq (γ : L.IntegralMatrix₂) {p p' : Pt L s S} {e : S} (h1 : p.1 = p'.1) (h2 : p.2 e = p'.2 e) (k : Fin L.m) :
    upt γ p (e, k) = upt γ p' (e, k) := by
  show LoFn.upart _ (lowB γ p e k k) = LoFn.upart _ (lowB γ p' e k k)
  rw [lowerFactor_congr γ h1 h2]

theorem pointAction_zeroOff_coord (γ : L.IntegralMatrix₂) (p : Pt L s S) (v : PositiveRootVariables L S) :
    (ptAct γ (zeroOff (fun w => w.1 = v.1) p)).2 v.1 v.2 = (ptAct γ p).2 v.1 v.2 := by
  show xNew γ _ v.1 v.2 = xNew γ p v.1 v.2
  exact congrFun (xNew_congr γ (p := zeroOff _ p) (p' := p) rfl (funext fun q => by simp [zeroOff])) v.2

theorem weightOffSubset_of_mem {D : Finset L.Emb} {i : L.Emb → Fin L.m → ℤ} {e : L.Emb} (he : e ∈ D) (k : Fin L.m) :
    offD L D i e k = 0 := by
  simp [offD, he]

theorem offD_of_notMem {D : Finset L.Emb} {i : L.Emb → Fin L.m → ℤ} {e : L.Emb} (he : e ∉ D) :
    offD L D i e = i e := by
  simp [offD, he]

theorem twistedWeight_zeroOff {B : Type} [CommRing B] [Algebra O B] (D : Finset L.Emb) (lam i : L.Emb → Fin L.m → ℤ)
    (γ : L.IntegralMatrix₂) (p : Pt L s S) :
    twW L s S B (offD L D lam) (offD L D i) γ (zeroOff (fun w => w.1.1 ∉ D) p) =
      twW L s S B (offD L D lam) (offD L D i) γ p := by
  have hc : ∀ e : S, e.1 ∉ D → (zeroOff (fun w => w.1.1 ∉ D) p).2 e = p.2 e := fun e he =>
    funext fun q => by simp [zeroOff, he]
  unfold twW
  congr 1
  · congr 1
    simp only [kapPow, MonoidHom.coe_mk, OneHom.coe_mk]
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases he : j.1.1 ∈ D
    · simp only [weightOffSubset_of_mem he, zpow_zero]
    · rw [upt_congr_of_fst_eq_of_snd_eq γ (p := zeroOff _ p) (p' := p) rfl (hc j.1 he) j.2]
  · refine Finset.prod_congr rfl fun e _ => ?_
    by_cases he : e.1 ∈ D
    · simp only [weightOffSubset_of_mem he, sub_self, zero_mul]
    · simp only [offD_of_notMem he, lowerFactor_congr γ (p := zeroOff _ p) (p' := p) rfl (hc e he)]

end TwistedCocycleZeroOff
end PhiModuleTheory.O

end
end
section

noncomputable section
namespace PhiModuleTheory.O
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries PhiModuleTheory.D PhiModuleTheory.D.WeightDivisibleSeries PhiModuleTheory.O.TwistedExponentWeight PhiModuleTheory.O.WeightDivisibleRename PhiModuleTheory.O.IwahoriTwistedCocycle PhiModuleTheory.O.ZeroOffCoordinates PhiModuleTheory.O.TwistedCocycleZeroOff

namespace DegreeDominanceOffSubset
variable {F : Type} [Field F] {O : Subring F} {L : LocalDataAtP O} {s : ℕ} {S : Finset L.Emb}

theorem monomialDegree_zero (c : Cos L s) : monomialWeightedDegree₂ L s S (c, 0) = 0 := by simp [monomialWeightedDegree₂, weightedDegree]

theorem domLe_weightOffSubset {D : Finset L.Emb} {lam i : L.Emb → Fin L.m → ℤ} (hi : ∀ e, e ∉ D → DomLe (i e) (lam e))
    (e : L.Emb) : DomLe (offD L D i e) (offD L D lam e) := by
  by_cases he : e ∈ D
  · have h1 : offD L D i e = offD L D lam e := funext fun k => by rw [weightOffSubset_of_mem he, weightOffSubset_of_mem he]
    rw [h1]; exact domLe_refl _
  · rw [offD_of_notMem he, offD_of_notMem he]; exact hi e he

theorem onlyIn_one {B : Type} [CommRing B] (P : PositiveRootVariables L S → Prop) :
    OnlyIn L S P (1 : MvPowerSeries (PositiveRootVariables L S) B) := by
  classical
  intro l hl v hv
  exfalso
  apply hl
  rw [MvPowerSeries.coeff_one, if_neg]
  intro h; exact hv (by simp [h])

theorem weightBounded_one {B : Type} [CommRing B] (π : B) : HasWeightedBound π (wv L S) 0 (1 : MvPowerSeries (PositiveRootVariables L S) B) := by
  classical
  intro j
  rw [MvPowerSeries.coeff_one]
  split_ifs with h
  · subst h; simp [weightedDegree]
  · exact zero_mem _

end DegreeDominanceOffSubset
end PhiModuleTheory.O

end
end
section

noncomputable section
namespace PhiModuleTheory.O
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries PhiModuleTheory.D PhiModuleTheory.D.WeightDivisibleSeries PhiModuleTheory.O.TwistedExponentWeight PhiModuleTheory.O.WeightDivisibleRename PhiModuleTheory.O.IwahoriTwistedCocycle PhiModuleTheory.O.ZeroOffCoordinates PhiModuleTheory.O.TwistedCocycleZeroOff
  PhiModuleTheory.O.DegreeDominanceOffSubset

namespace WeightBoundedSeriesExistence
variable {F : Type} [Field F] {O : Subring F} {L : LocalDataAtP O} {s : ℕ} {S : Finset L.Emb}

theorem gEx [IsLocalRing O] {A : Type} [CommRing A] {ϖ : A} {𝔪 : Ideal A} {B : Type} [CommRing B] [IsDomain B]
    [Algebra A B] [Algebra O B] [hcpl : IsAdicComplete (Ideal.span {algebraMap A B ϖ}) B] (D : Finset L.Emb)
    (lam i : L.Emb → Fin L.m → ℤ) {ϖO : O} (hh : Hyp L s) (hCM : T.ClaimMat)
    (hinj : Function.Injective (algebraMap O B)) (hϖO : algebraMap O B ϖO = algebraMap A B ϖ)
    (hdiv : ∀ e, ϖO ∣ L.τ e L.ϖp) (hmem : ϖ ∈ 𝔪) (hfin : ∀ k, Finite (B ⧸ (𝔪 ^ k).map (algebraMap A B)))
    (hne : algebraMap A B ϖ ≠ 0) (hU : LoFn.LowUp L s S) (hi : ∀ e, e ∉ D → DomLe (i e) (lam e)) :
    ∃ g : L.IntegralMatrix₂ → Cos L s → RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S),
      (∀ γ ∈ L.IwahoriTorusMonoid, ∀ c, OnlyIn L S (fun w => w.1.1 ∉ D) (g γ c : MvPowerSeries (PositiveRootVariables L S) B)) ∧
      (∀ γ ∈ L.IwahoriTorusMonoid, ∀ c, HasWeightedBound (algebraMap A B ϖ) (wv L S) 0 (g γ c : MvPowerSeries (PositiveRootVariables L S) B)) ∧
      (∀ c, g 1 c = 1) ∧
      ∀ γ ∈ L.IwahoriTorusMonoid, ∀ p : Pt L s S, evP L s S ϖ (g γ p.1) p = twW L s S B (offD L D lam) (offD L D i) γ p := by
  classical
  have hfi : Finite (PositiveRootVariables L S) := PositiveRootVariablesFinite.finite_variables L S
  obtain ⟨M, K, ε, hK, -, hRep⟩ := partEx F O L s S A ϖ 𝔪 B Unit (offD L D lam) (offD L D i) (fun _ => 1) ϖO
    hh hCM hϖO hdiv hmem hcpl hfin hne hinj hU rfl (fun _ _ _ _ => (mul_one _).symm)
    (fun e _ => domLe_weightOffSubset hi e)
  let gs : L.IwahoriTorusMonoid → Cos L s → MvPowerSeries (PositiveRootVariables L S) B :=
    fun γ c m => K γ ((cosAct L s γ.1 c, 0), ()) ((c, m), ())
  have hwt : ∀ γ c, HasWeightedBound (algebraMap A B ϖ) (wv L S) 0 (gs γ c) := fun γ c m => by
    have h := hK.wt γ ((cosAct L s γ.1 c, 0), ()) ((c, m), ())
    simp only [monomialDegree_zero] at h
    exact h
  have hres : ∀ γ c, IsRes (Ideal.span {algebraMap A B ϖ}) (gs γ c) := fun γ c =>
    isRestricted_of_isWeightDivisible (Ideal.mem_span_singleton_self _) (PositiveRootVariablesFinite.variableWeight_pos L S) fun m => by
      have h := Ideal.mem_span_singleton.mp (hwt γ c m)
      simpa only [Nat.sub_zero] using h
  have hval : ∀ (γ : L.IwahoriTorusMonoid) (p : Pt L s S), evF (Ideal.span {algebraMap A B ϖ}) (gs γ p.1)
      (fun w => algebraMap O B (p.2 w.1 w.2)) = twW L s S B (offD L D lam) (offD L D i) γ.1 p := by
    intro γ p
    have hA := isLimSum_nsum ((hres γ p.1).isNull_terms (fun w => algebraMap O B (p.2 w.1 w.2)))
    have hZ := isLimSum_reindex hA (ι := fun m : PositiveRootVariables L S →₀ ℕ => ((p.1, m) : CosetMonomialIndex L s S))
      (g := fun l => K γ ((cosAct L s γ.1 p.1, 0), ()) (l, ()) * cosetMonomialValue L s S B l p)
      (fun x y h => congrArg Prod.snd h) (fun m => by simp only [cosetMonomialValue]; rfl)
      (fun x hx => by
        by_cases hc : p.1 = x.1
        · exact absurd ⟨x.2, Prod.ext hc rfl⟩ hx
        · simp only [cosetMonomialValue, if_neg hc, mul_zero])
    have hR := hRep γ p (cosAct L s γ.1 p.1, 0) () ()
    have he : cosetMonomialValue L s S B (cosAct L s γ.1 p.1, 0) (ptAct γ.1 p) = 1 := by simp [cosetMonomialValue, ptAct]
    rw [he, mul_one] at hR
    have h := hZ.unique hR
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h
    exact h
  let g : L.IntegralMatrix₂ → Cos L s → RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S) := fun γ c =>
    if h : γ ∈ L.IwahoriTorusMonoid ∧ γ ≠ 1 then ⟨gs ⟨γ, h.1⟩ c, hres _ c⟩ else 1
  have hg1 : ∀ c, g 1 c = 1 := fun c => dif_neg fun h => h.2 rfl
  have hgs : ∀ γ (hγ : γ ∈ L.IwahoriTorusMonoid), γ ≠ 1 → ∀ c, (g γ c : MvPowerSeries (PositiveRootVariables L S) B) = gs ⟨γ, hγ⟩ c :=
    fun γ hγ h1 c => by simp only [g, dif_pos (And.intro hγ h1)]
  refine ⟨g, fun γ hγ c => ?_, fun γ hγ c => ?_, hg1, fun γ hγ p => ?_⟩
  · by_cases h1 : γ = 1
    · subst h1; rw [hg1]; exact onlyIn_one _
    · rw [hgs γ hγ h1]
      refine onlyIn_of_val hcpl hne hϖO _ (hres _ c) c fun p hp => ?_
      subst hp
      have e1 := hval ⟨γ, hγ⟩ p
      have e2 := hval ⟨γ, hγ⟩ (zeroOff (fun w => w.1.1 ∉ D) p)
      rw [show (zeroOff (fun w : PositiveRootVariables L S => w.1.1 ∉ D) p).1 = p.1 from rfl, twistedWeight_zeroOff] at e2
      rw [e1, e2]
  · by_cases h1 : γ = 1
    · subst h1; rw [hg1]; exact weightBounded_one _
    · rw [hgs γ hγ h1]; exact hwt _ c
  · by_cases h1 : γ = 1
    · subst h1
      simp only [evP, hg1, OneMemClass.coe_one]
      rw [twistedWeight_one _ _ hh, SeriesLiftLimit.restrictedEval_one]
    · simp only [evP]
      rw [hgs γ hγ h1]
      exact hval ⟨γ, hγ⟩ p

end WeightBoundedSeriesExistence
end PhiModuleTheory.O

end
end
section

noncomputable section
namespace PhiModuleTheory.O
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries PhiModuleTheory.D PhiModuleTheory.O.TwistedExponentWeight PhiModuleTheory.O.ZeroOffCoordinates PhiModuleTheory.O.TwistedCocycleZeroOff PhiModuleTheory.O.DegreeDominanceOffSubset

theorem chartD : ChartD := by
  intro F _ O _ L s S D _ _ A _ ϖ 𝔪 B _ _ _ _ _ β _ _ R lam i ϖO hh hCM hinj hϖO hdiv hmem hfin hne hR1 hRm hU hi
  obtain ⟨ch, hF, ht0⟩ := fHypEx F O L s S A ϖ 𝔪 B β R ϖO hh hCM hinj hϖO hdiv hmem hfin hne hR1 hRm
  obtain ⟨g, hpar, hgwt, hg1, hval⟩ := WeightBoundedSeriesExistence.gEx D lam i hh hCM hinj hϖO hdiv hmem hfin hne hU hi
  refine ⟨g, ch, { base := hF, spl := ?_, par := hpar, weight_bound_zero := hgwt, gone := hg1, evalMul₂ := ?_ }, hval, ht0⟩
  · intro γ hγ c v
    refine onlyIn_of_val inferInstance hne hϖO _ (mem_restrictedSeriesSubalgebra.mp ((ch γ c).2 v).2) c fun p hp => ?_
    have h1 := (hF.chart γ hγ c p hp).2 v
    have h2 := (hF.chart γ hγ c (zeroOff (fun w => w.1 = v.1) p) hp).2 v
    rw [← h1, ← h2, pointAction_zeroOff_coord]
  · intro γ hγ γ' hγ' p
    rw [hval _ (L.IwahoriTorusMonoid.mul_mem hγ hγ') p, hval _ hγ' p, hval _ hγ (ptAct γ' p),
      twistedWeight_mul _ _ hh hU (domLe_weightOffSubset hi) hγ hγ' p]

end PhiModuleTheory.O

end
end
section

noncomputable section
namespace PhiModuleTheory.O
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries ChangeOfWeight.NullFamilyForms ChangeOfWeight.RestrictedSeriesDerivative PhiModuleTheory.D

namespace FormReindexChain
section
variable {F : Type} [Field F] {O : Subring F} (L : LocalDataAtP O) (s : ℕ) (S : Finset L.Emb)

theorem restrictPoint_self (p : Pt L s S) : resP L s S (Finset.Subset.refl S) p = p := rfl

theorem reix_symm_apply_fst {β : Type} (k : ℕ) (j : FIx L s S β k) : ((formIndexEquiv L s S β k).symm j).1 = j.1 := rfl

theorem reix_symm_apply_snd_fst {β : Type} (k : ℕ) (j : FIx L s S β k) : ((formIndexEquiv L s S β k).symm j).2.1 = j.2.1 := rfl

theorem piece_of {lam w : L.Emb → Fin L.m → ℤ} (hoff : ∀ e, e ∉ S → w e = lam e)
    (hon : ∀ e ∈ S, DomLe (w e) (lam e) ∧ InBox (w e) (lam e)) : PieceW L S lam w := by
  refine ⟨fun e => ?_, hoff⟩
  by_cases he : e ∈ S
  · exact hon e he
  · rw [hoff e he]
    exact ⟨domLe_refl _, inBox_refl _⟩
end
end FormReindexChain

open FormReindexChain in
theorem passOneOf (hFl : PartialFormsFlag) : PassOne := by
  intro F _ O _ L s S _ _ A _ ϖ 𝔪 B _ _ _ _ _ β β₁ _ _ _ _ lam RA hh hlam hU bs ch M ε P KP εP hCM hinj
    _ hPID hϖ hF hRA1 hRAm hDM hKP hPd hRepr
  obtain ⟨ϖO, hϖO, hτ⟩ := hϖ
  have hD := partialFormHypothesis_one hF S
  have hDM' : ∀ k, IsDistributionModule ϖ 𝔪 (partialFormDegree L s S S k)
      (fun γ => partialFormKernel L s S S ϖ (kron (clMat L s hh lam hlam S hU bs B) RA) (fun _ _ => 1) ch k γ.1) (M k)
      ((ε k).trans (LinearEquiv.funCongrLeft A B (formIndexEquiv L s S (β₁ × β) k))) := fun k =>
    distributionModule_reindex _ (hDM k) (fun _ => rfl) fun δ j l => partialFormKernel_scalar_one_eq_formKernel L s S ϖ _ ch k δ.1 j l
  have hg : ∀ γ ∈ L.IwahoriTorusMonoid, ∀ p : Pt L s S,
      evP L s S ϖ ((fun _ _ => (1 : RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S))) γ p.1) p =
        twW L s S B (offD L S lam) (offD L S lam) γ p := fun γ _ p => by
    rw [twistedWeight_weightOffSubset_eq_one]
    exact evalAtPoint_one p
  have key := fun k => hFl F O L s S S (Finset.Subset.refl S) A ϖ 𝔪 B β β₁ lam lam lam RA hh hlam hU bs
    (fun _ _ => 1) ch ϖO hCM hinj hPID hU hϖO hτ hD hRA1 hRAm (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => domLe_refl _) hg k (M k) _ (hDM' k)
  refine ⟨fun k hk => ?_, ?_⟩
  · refine chainOf_mono (key k).1 ?_
    rintro X ⟨w, hoff, hon, hne, hpart⟩
    exact ⟨w, piece_of L S hoff hon, hne hk, hpart⟩
  · obtain ⟨Q, ι, q, hses, hrows, hQ⟩ := (key 0).2 rfl P KP εP hKP hPd fun γ => by
      rw [show (fun p => twW L s S B lam lam γ.1 p • RA γ.1) = clW B β (fun e : S => lam e) RA γ.1 from
        twistedWeight_self_smul lam RA γ.1]
      exact hRepr γ
    refine ⟨Q, ι, q, hses, fun x j T hT => ?_, chainOf_mono hQ ?_⟩
    · refine hrows x ((formIndexEquiv L s S (β₁ × β) 0).symm j) T ?_
      convert hT using 1
      funext p b
      show (if b = j.2.1.2 then cosetMonomialValue L s S B j.1 p *
          algebraMap O B ((bs j.2.1.1 : ChangeOfWeight.LoFn.PointFunctionSpace L s S O) p) else 0) = _
      by_cases hp : p.1 = j.1.1
      · simp [hp]
      · have h0 : cosetMonomialValue L s S B j.1 p = 0 := by simp [cosetMonomialValue, hp]
        simp [hp, h0]
    · rintro X ⟨w, hoff, hon, hne, hpart⟩
      exact ⟨w, piece_of L S hoff hon, hne, hpart⟩

end PhiModuleTheory.O
end
end
section

noncomputable section
namespace PhiModuleTheory.O
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries ChangeOfWeight.NullFamilyForms ChangeOfWeight.RestrictedSeriesDerivative PhiModuleTheory.D

namespace PointExtensionRestriction

section
variable {F : Type} [Field F] {O : Subring F} (L : LocalDataAtP O) (S : Finset L.Emb) {B : Type} [CommRing B]

theorem onlyIn_mul {P : PositiveRootVariables L S → Prop} {f g : MvPowerSeries (PositiveRootVariables L S) B} (hf : OnlyIn L S P f)
    (hg : OnlyIn L S P g) : OnlyIn L S P (f * g) := by
  classical
  intro l hl v hv
  rw [MvPowerSeries.coeff_mul] at hl
  obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hl
  have h1 : MvPowerSeries.coeff x.1 f ≠ 0 := left_ne_zero_of_mul hne
  have h2 : MvPowerSeries.coeff x.2 g ≠ 0 := right_ne_zero_of_mul hne
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  have : x.1 v + x.2 v ≠ 0 := by rw [← Finsupp.add_apply, hx]; exact hv
  by_cases h : x.1 v = 0
  · exact hg x.2 h2 v (by omega)
  · exact hf x.1 h1 v h

theorem onlyIn_one (P : PositiveRootVariables L S → Prop) : OnlyIn L S P (1 : MvPowerSeries (PositiveRootVariables L S) B) := by
  classical
  intro l hl v hv
  rw [MvPowerSeries.coeff_one] at hl
  split_ifs at hl with h
  · exact absurd (by rw [h]; rfl) hv
  · exact absurd rfl hl

theorem onlyIn_pow {P : PositiveRootVariables L S → Prop} {f : MvPowerSeries (PositiveRootVariables L S) B} (hf : OnlyIn L S P f) (n : ℕ) :
    OnlyIn L S P (f ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact onlyIn_one L S P
  | succ n ih => rw [pow_succ]; exact onlyIn_mul L S ih hf

theorem onlyIn_prod {P : PositiveRootVariables L S → Prop} {X : Type} (T : Finset X) (f : X → MvPowerSeries (PositiveRootVariables L S) B)
    (hf : ∀ x ∈ T, OnlyIn L S P (f x)) : OnlyIn L S P (∏ x ∈ T, f x) := by
  classical
  induction T using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact onlyIn_one L S P
  | insert a T ha ih =>
    rw [Finset.prod_insert ha]
    exact onlyIn_mul L S (hf a (Finset.mem_insert_self a T))
      (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))

theorem onlyIn_mono {P Q : PositiveRootVariables L S → Prop} (hPQ : ∀ v, P v → Q v) {f : MvPowerSeries (PositiveRootVariables L S) B}
    (hf : OnlyIn L S P f) : OnlyIn L S Q f := fun l hl v hv => hPQ v (hf l hl v hv)

end

section
variable {F : Type} [Field F] {O : Subring F} [IsLocalRing O] {L : LocalDataAtP O} {s : ℕ}
  {S D : Finset L.Emb} {A : Type} [CommRing A] {ϖ : A} {𝔪 : Ideal A} {B : Type} [CommRing B]
  [Algebra A B] [Algebra O B] {β : Type} [Fintype β] [DecidableEq β] {R : L.IntegralMatrix₂ → Matrix β β B}
  {g : L.IntegralMatrix₂ → Cos L s → RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S)}
  {ch : L.IntegralMatrix₂ → Cos L s → Cos L s × (PositiveRootVariables L S → RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S))}
  [IsAdicComplete (Ideal.span {algebraMap A B ϖ}) B] [LinearOrder (PositiveRootVariables L S)] [Fintype (PositiveRootVariables L S)]

theorem finsetMinor_empty (a : PositiveRootVariables L S → PositiveRootVariables L S → RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S)) :
    finsetMinor a ∅ ∅ = 1 := by
  unfold finsetMinor
  rw [dif_pos rfl]
  haveI : IsEmpty (Fin (∅ : Finset (PositiveRootVariables L S)).card) := by rw [Finset.card_empty]; infer_instance
  exact Matrix.det_isEmpty

omit [LinearOrder (PositiveRootVariables L S)] [Fintype (PositiveRootVariables L S)] in
theorem substA_bForm_only (h : PartialFormHypotheses L s S D ϖ 𝔪 R g ch) {γ : L.IntegralMatrix₂} (hγ : γ ∈ L.IwahoriTorusMonoid) (c : Cos L s)
    (m : PositiveRootVariables L S →₀ ℕ) (hm : ∀ v : PositiveRootVariables L S, v.1.1 ∈ D → m v = 0) :
    OnlyIn L S (fun w => w.1.1 ∉ D) ((substA (Ideal.span {algebraMap A B ϖ}) (ch γ c).2
      (bForm L S ϖ m ∅ ∅) : RestrictedSeriesSubalgebra _ _) : MvPowerSeries (PositiveRootVariables L S) B) := by
  classical
  unfold bForm
  rw [if_pos rfl]
  show OnlyIn L S _ (substF _ _ ((MvPolynomial.monomial m (1 : B) : MvPolynomial (PositiveRootVariables L S) B) :
    MvPowerSeries (PositiveRootVariables L S) B))
  rw [substF_coe, MvPolynomial.aeval_monomial, map_one, one_mul]
  refine onlyIn_prod L S _ _ fun v hv => onlyIn_pow L S ?_ _
  have hvD : v.1.1 ∉ D := fun hD => (Finsupp.mem_support_iff.1 hv) (hm v hD)
  exact onlyIn_mono L S (fun w hw => by rw [hw]; exact hvD) (h.spl γ hγ c v)

theorem partialFormKernel_degree_zero_triangular (h : PartialFormHypotheses L s S D ϖ 𝔪 R g ch) {γ : L.IntegralMatrix₂} (hγ : γ ∈ L.IwahoriTorusMonoid) (j l : FxD L s S D β 0)
    (hj : ∀ v : PositiveRootVariables L S, v.1.1 ∈ D → j.1.2 v = 0) (hl : ¬ ∀ v : PositiveRootVariables L S, v.1.1 ∈ D → l.1.2 v = 0) :
    partialFormKernel L s S D ϖ R g ch 0 γ j l = 0 := by
  classical
  obtain ⟨v, hv⟩ := not_forall.1 hl
  obtain ⟨hvD, hv⟩ := Classical.not_imp.1 hv
  unfold partialFormKernel
  split_ifs with hc
  · refine mul_eq_zero_of_right _ ?_
    by_contra hne
    have hK : j.2.2.1 = ∅ := Finset.card_eq_zero.1 j.2.2.2.1
    have hK' : l.2.2.1 = ∅ := Finset.card_eq_zero.1 l.2.2.2.1
    rw [OffsetWeightedBounds.pullback_single₂ _ _ j.2.2.1 (OffsetWeightedBounds.bForm_ne _ _) l.2.2.1, hK, hK', finsetMinor_empty, mul_one]
      at hne
    have key := onlyIn_mul L S (h.par γ hγ l.1.1) (substA_bForm_only h hγ l.1.1 j.1.2 hj)
    exact key _ hne v hv hvD
  · rfl

end
end PointExtensionRestriction
end PhiModuleTheory.O
end
end
section

noncomputable section
namespace PhiModuleTheory.O.UnipotentLeftTranslation
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.GoodLowerTriangular ChangeOfWeight.MinorMonomialLattice Matrix MvPolynomial Finset

variable {F : Type} [Field F] {O : Subring F} {L : LocalDataAtP O} {D : Finset L.Emb}
  (lam : L.Emb → Fin L.m → ℤ)

variable (D) in
def wtSet : Finset (D → Fin L.m → ℤ) := (univ.image (classicalMonomialWeight lam)).erase 0

def monomialWeightBlock (ν : D → Fin L.m → ℤ) : Submodule O (MvPolynomial (D × UnipotentCoordinates.PositiveRoot L.m) O) :=
  Submodule.span O (Set.range fun c : {c : EmbeddingMonomialIndex L D lam // classicalMonomialWeight lam c = ν} => classicalMonomialPoly O lam c.1)

abbrev comp (ν : D → Fin L.m → ℤ) :
    MvPolynomial (D × UnipotentCoordinates.PositiveRoot L.m) O →ₗ[O] MvPolynomial (D × UnipotentCoordinates.PositiveRoot L.m) O :=
  weightedHomogeneousComponent wVar ν

theorem classicalMonomialPoly_mem_weightedHomogeneous (c : EmbeddingMonomialIndex L D lam) :
    classicalMonomialPoly O lam c ∈ weightedHomogeneousSubmodule O (wVar (ι := D) (m := L.m)) (classicalMonomialWeight lam c) :=
  (mem_weightedHomogeneousSubmodule _ _ _ _).2 (classicalMonomialPoly_isWeightedHomogeneous lam O c)

theorem monomialWeightBlock_le_weightedHomogeneous (ν : D → Fin L.m → ℤ) : monomialWeightBlock lam ν ≤ weightedHomogeneousSubmodule O wVar ν := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨c, rfl⟩
  have := classicalMonomialPoly_mem_weightedHomogeneous lam c.1
  rw [c.2] at this
  exact this

theorem monomialWeightBlock_le_monomialSpan (ν : D → Fin L.m → ℤ) : monomialWeightBlock lam ν ≤ spanV D lam O :=
  Submodule.span_mono (by rintro _ ⟨c, rfl⟩; exact ⟨c.1, rfl⟩)

theorem component_of_mem_monomialWeightBlock (ν ν' : D → Fin L.m → ℤ) {q : MvPolynomial (D × UnipotentCoordinates.PositiveRoot L.m) O} (hq : q ∈ monomialWeightBlock lam ν') :
    comp ν q = if ν = ν' then q else 0 := by
  classical
  exact weightedHomogeneousComponent_of_mem (monomialWeightBlock_le_weightedHomogeneous lam ν' hq)

theorem component_classicalMonomialPoly (ν : D → Fin L.m → ℤ) (c : EmbeddingMonomialIndex L D lam) :
    comp ν (classicalMonomialPoly O lam c) = if ν = classicalMonomialWeight lam c then classicalMonomialPoly O lam c else 0 := by
  classical
  exact weightedHomogeneousComponent_of_mem (classicalMonomialPoly_mem_weightedHomogeneous lam c)

theorem comp_mem (ν : D → Fin L.m → ℤ) {Q : MvPolynomial (D × UnipotentCoordinates.PositiveRoot L.m) O} (hQ : Q ∈ spanV D lam O) :
    comp ν Q ∈ monomialWeightBlock lam ν := by
  induction hQ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c, rfl⟩ := hx
    rw [component_classicalMonomialPoly]
    split_ifs with h
    · exact Submodule.subset_span ⟨⟨c, h.symm⟩, rfl⟩
    · exact zero_mem _
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

theorem cc_hom {q : MvPolynomial (D × UnipotentCoordinates.PositiveRoot L.m) O} {ν : D → Fin L.m → ℤ}
    (hq : IsWeightedHomogeneous wVar q ν) (hν : ν ≠ 0) : constantCoeff q = 0 := by
  rw [constantCoeff_eq]
  exact hq.coeff_eq_zero 0 (by rw [map_zero]; exact Ne.symm hν)

theorem eq_topMonomialIndex_of_weight_eq_zero {c : EmbeddingMonomialIndex L D lam} (h : classicalMonomialWeight lam c = 0) : c = topMonomialIndex lam :=
  eq_topMonomialIndex_of_weightSortKey_eq_zero lam (by rw [h, map_zero])

theorem mem_Wp {c : EmbeddingMonomialIndex L D lam} (h : classicalMonomialWeight lam c ≠ 0) : classicalMonomialWeight lam c ∈ wtSet D lam :=
  mem_erase.2 ⟨h, mem_image_of_mem _ (mem_univ _)⟩

theorem decomp {Q : MvPolynomial (D × UnipotentCoordinates.PositiveRoot L.m) O} (hQ : Q ∈ spanV D lam O) :
    Q = constantCoeff Q • classicalMonomialPoly O lam (topMonomialIndex lam) + ∑ ν ∈ wtSet D lam, comp ν Q := by
  classical
  induction hQ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c, rfl⟩ := hx
    by_cases h : classicalMonomialWeight lam c = 0
    · have hc := eq_topMonomialIndex_of_weight_eq_zero lam h
      subst hc
      rw [cc_top, one_smul, Finset.sum_eq_zero, add_zero]
      intro ν hν
      rw [component_classicalMonomialPoly, if_neg]
      rw [classicalMonomialWeight_top]; exact (mem_erase.1 hν).1
    · rw [cc_ne lam O c h, zero_smul, zero_add]
      simp_rw [component_classicalMonomialPoly]
      rw [Finset.sum_ite_eq' (wtSet D lam) (classicalMonomialWeight lam c), if_pos (mem_Wp lam h)]
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add, add_smul]
    simp only [map_add, Finset.sum_add_distrib]
    conv_lhs => rw [hx, hy]
    abel
  | smul a x _ hx =>
    have hc : constantCoeff (a • x) = a * constantCoeff x := by
      rw [smul_eq_C_mul, map_mul, constantCoeff_C]
    rw [hc, mul_smul]
    simp only [map_smul, ← Finset.smul_sum]
    conv_lhs => rw [hx]
    rw [smul_add]

end PhiModuleTheory.O.UnipotentLeftTranslation
end
end
