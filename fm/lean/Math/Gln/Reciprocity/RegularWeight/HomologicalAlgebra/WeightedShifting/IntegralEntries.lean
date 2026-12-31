import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.WeightedShifting.TensorLatticeStatements
import Gln.Reciprocity.RegularWeight.NumberFields.CMFields.PlacesUnderEmbeddings
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.LocalField
import Gln.Reciprocity.RegularWeight.AutomorphicForms.IwahoriLevel.TensorDecomposition
import Gln.Functoriality.SmallRank.AutomorphicForms.WeightCongruences.AbstractCongruence
import Gln.Reciprocity.RegularWeight.AutomorphicForms.NonPolarizable.LevelsAndLattices
import Gln.Reciprocity.RegularWeight.AutomorphicForms.NonPolarizable.SatakeHeckeRoots
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.WeightedShifting.Statement
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.WeightedShifting.BocksteinCupProduct
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BoundaryFaces.GeneralLinearFaces
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.WeightedShifting.CoefficientAnnihilator
import Gln.Reciprocity.RegularWeight.Assembly.LocalGlobalCompatibility.GaloisPointsFromVanishing
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.DegreeShifting.CupInjective
import Gln.Reciprocity.RegularWeight.Assembly.Cohomology.LiftsFromVanishing
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.IntegralDuality.PerfectPairingCharacterModule
import Gln.Reciprocity.RegularWeight.AutomorphicForms.IwahoriLevel.SupercuspidalTypeLevel
import Gln.Reciprocity.RegularWeight.RepresentationTheory.HighestWeight.PolynomialDecomposition
import Gln.Reciprocity.RegularWeight.RepresentationTheory.HighestWeight.Factorisation
import Gln.Reciprocity.RegularWeight.NumberFields.CMFields.ChineseRemainderElement
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.WeightedShifting.ProductCochains
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.WeightedShifting.NeatDeepLevel
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.UnipotentStrongApproximation
import Gln.Reciprocity.RegularWeight.AutomorphicForms.TaylorWilesLevel.DeepLevelOperators
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.WeightedShifting.LatticeCoordinates
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.WeightedShifting.AlgebraicLatticeFiltration
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.WeightedShifting.ConnectingMap
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.WeightedShifting.WeightAnnihilation
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DegreeShifting.SkewMatrixMultiple
import Gln.Reciprocity.RegularWeight.LinearAlgebra.Matrices.SkewHermitianDeterminant
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.WeightedShifting.ProductLift
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.WeightedShifting.CoefficientFunctoriality
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.WeightedShifting.UnipotentFiltration
section
open scoped NumberField Classical Matrix
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ql Ol)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
namespace IntegralEntriesEmbeddingNorm
variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime]

theorem lev_le (iw : Prop) (n : ℕ) (a : Pl F) (m : Pl F → ℕ) (w : Pl F) :
    WeightedShifting.IwahoriLevelDatumStatements.mixedCongruenceLevel iw n a m w ≤ SymplecticTransfer.IntegralGLSubgroup w (Fin n) := by
  unfold WeightedShifting.IwahoriLevelDatumStatements.mixedCongruenceLevel WeightedShifting.iwahoriOrHyperspecialLevel₂
  split_ifs
  · exact (Subgroup.closure_le _).2 fun _ hg => hg.1
  · exact le_rfl
  · exact (Subgroup.closure_le _).2 fun _ hg => hg.1

theorem cmp_mem (iw : Prop) {n : ℕ} {S : Finset (Pl F)} {a : Pl F} {m : Pl F → ℕ}
    (hov : UnitaryTraceFormula.ovP F p ⊆ S) {g : ArithmeticGroupCohomology.GLq F n} (hg : g ∈ WeightedShifting.arithmeticGroupOfLevel n S (WeightedShifting.IwahoriLevelDatumStatements.mixedCongruenceLevel iw n a m))
    {w : Pl F} (hw : w ∈ UnitaryTraceFormula.ovP F p) : ArithmeticGroupCohomology.localComponentGL w (ArithmeticGroupCohomology.rationalToAdelicGL₅ F n g) ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin n) := by
  have h1 : ArithmeticGroupCohomology.localComponentGL w (ArithmeticGroupCohomology.rationalToAdelicGL₅ F n g) ∈ WeightedShifting.IwahoriLevelDatumStatements.mixedCongruenceLevel iw n a m w := by
    have := hg
    simp only [WeightedShifting.arithmeticGroupOfLevel, Subgroup.mem_iInf, Subgroup.mem_comap, MonoidHom.coe_comp, Function.comp_apply] at this
    exact this w (hov hw)
  exact lev_le iw n a m w h1

theorem ent_le (iw : Prop) {n : ℕ} {S : Finset (Pl F)} {a : Pl F} {m : Pl F → ℕ}
    (hov : UnitaryTraceFormula.ovP F p ⊆ S) {g : ArithmeticGroupCohomology.GLq F n} (hg : g ∈ WeightedShifting.arithmeticGroupOfLevel n S (WeightedShifting.IwahoriLevelDatumStatements.mixedCongruenceLevel iw n a m))
    {w : Pl F} (hw : w ∈ UnitaryTraceFormula.ovP F p) (i j : Fin n) : ‖AdelicSymplecticBasics.toV w (g.val i j)‖ ≤ 1 :=
  (SymplecticTransfer.mem_integralGLSubgroup.1 (cmp_mem iw hov hg hw)).1 i j

theorem det_norm (iw : Prop) {n : ℕ} {S : Finset (Pl F)} {a : Pl F} {m : Pl F → ℕ}
    (hov : UnitaryTraceFormula.ovP F p ⊆ S) {g : ArithmeticGroupCohomology.GLq F n} (hg : g ∈ WeightedShifting.arithmeticGroupOfLevel n S (WeightedShifting.IwahoriLevelDatumStatements.mixedCongruenceLevel iw n a m))
    {w : Pl F} (hw : w ∈ UnitaryTraceFormula.ovP F p) : ‖AdelicSymplecticBasics.toV w g.val.det‖ = 1 := by
  have h := SymplecticTransfer.norm_det_integralGLSubgroup (cmp_mem iw hov hg hw)
  have e : (ArithmeticGroupCohomology.localComponentGL w (ArithmeticGroupCohomology.rationalToAdelicGL₅ F n g)).val = (AdelicSymplecticBasics.toV w).mapMatrix g.val := rfl
  rw [e, ← RingHom.map_det] at h
  exact h

theorem norm_embedding_eq_one_of_notMem (ι : Ql p ≃+* ℂ) (σ : F →+* ℂ) {d : 𝓞 F} (hd : d ∉ (WeightedShifting.OtherPlaceAboveP.placeUnderEmbedding₃ ι σ).asIdeal) :
    ‖ι.symm (σ (d : F))‖ = 1 := by
  have h1 := WeightedShifting.EmbeddingIdealAboveP.norm_emb_le ι σ d
  have h2 : ¬ ‖ι.symm (σ (d : F))‖ < 1 := fun h => hd ((WeightedShifting.OtherPlaceAboveP.embedding_over_placeUnderEmbedding ι σ d).2 h)
  exact le_antisymm h1 (not_lt.1 h2)

theorem emb_le (ι : Ql p ≃+* ℂ) (σ : F →+* ℂ) (x : F)
    (h : ∀ w ∈ UnitaryTraceFormula.ovP F p, ‖AdelicSymplecticBasics.toV w x‖ ≤ 1) : ‖ι.symm (σ x)‖ ≤ 1 := by
  set w := WeightedShifting.OtherPlaceAboveP.placeUnderEmbedding₃ ι σ with hwdef
  have hw := h w (WeightedShifting.OtherPlaceAboveP.placeUnderEmbedding_mem_placesOver ι σ)
  obtain ⟨n, d, hnd | hnd⟩ := IsDedekindDomain.HeightOneSpectrum.exists_primeCompl_mul_eq_or_mul_eq (K := F) w x
  · have hd := norm_embedding_eq_one_of_notMem ι σ d.2
    have hn := WeightedShifting.EmbeddingIdealAboveP.norm_emb_le ι σ n
    have e : ‖ι.symm (σ x)‖ * ‖ι.symm (σ ((d : 𝓞 F) : F))‖ = ‖ι.symm (σ (n : F))‖ := by
      rw [← norm_mul, ← map_mul, ← map_mul]
      exact congrArg (fun y => ‖ι.symm (σ y)‖) hnd
    rw [hd, mul_one] at e
    rw [e]; exact hn
  · have hd : (d : 𝓞 F) ∉ w.asIdeal := d.2
    have hdv : ‖AdelicSymplecticBasics.toV w ((d : 𝓞 F) : F)‖ = 1 :=
      le_antisymm (SymplecticTransfer.norm_toCompletion_integer_le_one (v := w) d) (not_lt.1 fun h => hd ((SymplecticTransfer.norm_toCompletion_lt_one_iff₂ (v := w) d).1 h))
    have e1 : ‖AdelicSymplecticBasics.toV w x‖ * ‖AdelicSymplecticBasics.toV w (n : F)‖ = 1 := by
      rw [← norm_mul, ← map_mul, ← hdv]
      exact congrArg (fun y => ‖AdelicSymplecticBasics.toV w y‖) hnd
    have hn1 := SymplecticTransfer.norm_toCompletion_integer_le_one (v := w) n
    have hnv : ‖AdelicSymplecticBasics.toV w (n : F)‖ = 1 := by
      nlinarith [norm_nonneg (AdelicSymplecticBasics.toV w x), norm_nonneg (AdelicSymplecticBasics.toV w (n : F))]
    have hn : n ∉ w.asIdeal := fun hm => by
      have := (SymplecticTransfer.norm_toCompletion_lt_one_iff₂ (v := w) n).2 hm
      linarith
    have hσn := norm_embedding_eq_one_of_notMem ι σ hn
    have hσd := norm_embedding_eq_one_of_notMem ι σ hd
    have e : ‖ι.symm (σ x)‖ * ‖ι.symm (σ (n : F))‖ = ‖ι.symm (σ ((d : 𝓞 F) : F))‖ := by
      rw [← norm_mul, ← map_mul, ← map_mul]
      exact congrArg (fun y => ‖ι.symm (σ y)‖) hnd
    rw [hσn, hσd, mul_one] at e
    exact e.le

theorem norm_nrm (ι : Ql p ≃+* ℂ) {x : F} (h : ∀ w ∈ UnitaryTraceFormula.ovP F p, ‖AdelicSymplecticBasics.toV w x‖ = 1) :
    ‖((Algebra.norm ℚ x : ℚ) : Ql p)‖ = 1 := by
  have hx : x ≠ 0 := by
    rintro rfl
    obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
    have := h _ (WeightedShifting.OtherPlaceAboveP.placeUnderEmbedding_mem_placesOver ι σ)
    simp at this
  have e : ((Algebra.norm ℚ x : ℚ) : Ql p) = ∏ σ : F →ₐ[ℚ] ℂ, ι.symm (σ x) := by
    rw [← map_prod, ← Algebra.norm_eq_prod_embeddings ℚ ℂ x]
    simp [map_ratCast]
  rw [e, norm_prod]
  refine Finset.prod_eq_one fun σ _ => ?_
  have a1 := emb_le ι σ.toRingHom x fun w hw => (h w hw).le
  have a2 := emb_le ι σ.toRingHom x⁻¹ fun w hw => by rw [map_inv₀, norm_inv, h w hw, inv_one]
  have e2 : ‖ι.symm (σ x)‖ * ‖ι.symm (σ x⁻¹)‖ = 1 := by
    rw [← norm_mul, ← map_mul, ← map_mul, mul_inv_cancel₀ hx, map_one, map_one, norm_one]
  have b1 : ‖ι.symm (σ x)‖ ≤ 1 := a1
  have b2 : ‖ι.symm (σ x⁻¹)‖ ≤ 1 := a2
  nlinarith [norm_nonneg (ι.symm (σ x)), norm_nonneg (ι.symm (σ x⁻¹))]

end IntegralEntriesEmbeddingNorm
end IntegralDuality
end
end
section
open scoped NumberField Classical Matrix
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ql Ol)
open IwahoriModel (Rank)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
namespace IntegralMatrixHom
variable {p : ℕ} [Fact p.Prime]

theorem matrix_map_algebraMap_injective₂ {n : Type} [Fintype n] [DecidableEq n] :
    Function.Injective (fun M : Matrix n n (Ol p) => M.map (algebraMap (Ol p) (Ql p))) :=
  fun A B h => Matrix.ext fun i j => Subtype.ext (congrFun (congrFun h i) j)

def loMat {n : Type} (M : Matrix n n (Ql p)) (h : ∀ i j, M i j ∈ Ol p) : Matrix n n (Ol p) :=
  fun i j => ⟨M i j, h i j⟩

theorem loMat_map {n : Type} (M : Matrix n n (Ql p)) (h : ∀ i j, M i j ∈ Ol p) :
    (loMat M h).map (algebraMap (Ol p) (Ql p)) = M := Matrix.ext fun _ _ => rfl

def integralMatrixLift {G : Type} [Monoid G] {n : Type} [Fintype n] [DecidableEq n] (f : G →* Matrix n n (Ql p))
    (h : ∀ g i j, f g i j ∈ Ol p) : G →* Matrix n n (Ol p) where
  toFun g := loMat (f g) (h g)
  map_one' := matrix_map_algebraMap_injective₂ (by
    simp only [loMat_map, map_one]
    exact (Matrix.map_one _ (map_zero _) (map_one _)).symm)
  map_mul' g g' := matrix_map_algebraMap_injective₂ (by
    simp only [loMat_map, map_mul]
    rw [Matrix.map_mul, loMat_map, loMat_map])

theorem integralMatrixLift_map {G : Type} [Monoid G] {n : Type} [Fintype n] [DecidableEq n] (f : G →* Matrix n n (Ql p))
    (h : ∀ g i j, f g i j ∈ Ol p) (g : G) : (integralMatrixLift f h g).map (algebraMap (Ol p) (Ql p)) = f g :=
  loMat_map _ _

theorem tprod_mem {N r : ℕ} (X : Fin r → Matrix (Fin N) (Fin N) (Ql p)) (c : Fin r → ℕ)
    (hX : ∀ i k l, X i k l ∈ Ol p) (I J) : WeightedShifting.tprod X c I J ∈ Ol p := by
  unfold WeightedShifting.tprod
  refine prod_mem fun i _ => ?_
  rw [WeightedShifting.ProductMatrixTensor.tens_eq]
  unfold WeightedShifting.ProductMatrixTensor.piMat
  exact prod_mem fun k _ => hX _ _ _

theorem app_mul {R : Type} [CommRing R] {N r : ℕ} (X Y X' Y' : Fin r → Matrix (Fin N) (Fin N) R) :
    Fin.append (fun i => X i * Y i) (fun i => X' i * Y' i) = fun k => Fin.append X X' k * Fin.append Y Y' k := by
  funext k
  induction k using Fin.addCases with
  | left i => simp only [Fin.append_left]
  | right i => simp only [Fin.append_right]

theorem app_one {R : Type} [CommRing R] {N r : ℕ} :
    Fin.append (fun _ : Fin r => (1 : Matrix (Fin N) (Fin N) R)) (fun _ : Fin r => (1 : Matrix (Fin N) (Fin N) R)) =
      fun _ => 1 := by
  funext k
  induction k using Fin.addCases with
  | left i => simp only [Fin.append_left]
  | right i => simp only [Fin.append_right]

theorem sub_mul {R : Type} [CommRing R] {N : ℕ} (A B : Matrix (Fin N) (Fin N) R) :
    (A * B).submatrix Fin.rev Fin.rev = A.submatrix Fin.rev Fin.rev * B.submatrix Fin.rev Fin.rev :=
  (Matrix.submatrix_mul_equiv A B Fin.rev Fin.revPerm Fin.rev).symm

theorem sub_one {R : Type} [CommRing R] {N : ℕ} :
    (1 : Matrix (Fin N) (Fin N) R).submatrix Fin.rev Fin.rev = 1 :=
  Matrix.submatrix_one_equiv Fin.revPerm

section tens
variable [Rank] {F : Fld} [NumberField F] [IsCMField F] (ι : Ql p ≃+* ℂ) {r : ℕ} (τ : Fin r → (F →+* ℂ)) (a b : Fin r → ℕ)

theorem map_embedding_mul (σ : F →+* ℂ) (A B : Matrix (Fin Rank.r) (Fin Rank.r) F) :
    (A * B).map (fun x => ι.symm (σ x)) = A.map (fun x => ι.symm (σ x)) * B.map (fun x => ι.symm (σ x)) :=
  Matrix.map_mul (f := ι.symm.toRingHom.comp σ)

theorem map_embedding_one (σ : F →+* ℂ) :
    (1 : Matrix (Fin Rank.r) (Fin Rank.r) F).map (fun x => ι.symm (σ x)) = 1 :=
  Matrix.map_one (ι.symm.toRingHom.comp σ) (map_zero _) (map_one _)

theorem map_embedding_star_one (σ : F →+* ℂ) :
    (1 : Matrix (Fin Rank.r) (Fin Rank.r) F).map (fun x => ι.symm (σ (star x))) = 1 :=
  Matrix.map_one (ι.symm.toRingHom.comp (σ.comp (starRingEnd F))) (map_zero _) (map_one _)

theorem leviTensorRep_mul (g h : ArithmeticGroupCohomology.GLq F Rank.r) :
    WeightedShifting.AlgebraicLatticeStatements.leviTensorRep ι τ a b (g * h) = WeightedShifting.AlgebraicLatticeStatements.leviTensorRep ι τ a b g * WeightedShifting.AlgebraicLatticeStatements.leviTensorRep ι τ a b h := by
  unfold WeightedShifting.AlgebraicLatticeStatements.leviTensorRep
  have hA : (fun i => (g * h).val.map (fun x => ι.symm (τ i x))) =
      fun i => g.val.map (fun x => ι.symm (τ i x)) * h.val.map (fun x => ι.symm (τ i x)) :=
    funext fun i => by rw [Units.val_mul]; exact map_embedding_mul ι (τ i) _ _
  have hB : (fun i => ((g * h).val.map (fun x => ι.symm (τ i (star x)))).submatrix Fin.rev Fin.rev) =
      fun i => (g.val.map (fun x => ι.symm (τ i (star x)))).submatrix Fin.rev Fin.rev *
        (h.val.map (fun x => ι.symm (τ i (star x)))).submatrix Fin.rev Fin.rev :=
    funext fun i => by
      rw [Units.val_mul, ← sub_mul]
      exact congrArg (fun M => Matrix.submatrix M Fin.rev Fin.rev) (map_embedding_mul ι ((τ i).comp (starRingEnd F)) _ _)
  rw [hA, hB, app_mul, (WeightedShifting.tensorProdMultiplicative_holds (Ql p) Rank.r (r + r) _ _ _).1]

theorem leviTensorRep_one : WeightedShifting.AlgebraicLatticeStatements.leviTensorRep ι τ a b 1 = 1 := by
  unfold WeightedShifting.AlgebraicLatticeStatements.leviTensorRep
  have hA : (fun i => (1 : ArithmeticGroupCohomology.GLq F Rank.r).val.map (fun x => ι.symm (τ i x))) = fun _ => 1 :=
    funext fun i => by rw [Units.val_one]; exact map_embedding_one ι (τ i)
  have hB : (fun i => ((1 : ArithmeticGroupCohomology.GLq F Rank.r).val.map (fun x => ι.symm (τ i (star x)))).submatrix Fin.rev Fin.rev) =
      fun _ => 1 :=
    funext fun i => by rw [Units.val_one, map_embedding_star_one, sub_one]
  rw [hA, hB, app_one, (WeightedShifting.tensorProdMultiplicative_holds (Ql p) Rank.r (r + r) (fun _ => 1) (fun _ => 1) _).2]

theorem leviActionExtremeQuotient_mul (g h : ArithmeticGroupCohomology.GLq F Rank.r) :
    WeightedShifting.leviActionExtremeQuotient ι τ a b (g * h) = WeightedShifting.leviActionExtremeQuotient ι τ a b g * WeightedShifting.leviActionExtremeQuotient ι τ a b h := by
  unfold WeightedShifting.leviActionExtremeQuotient
  have hA : (fun i => (((g * h)⁻¹.val.map (fun x => ι.symm (τ i (star x)))).submatrix Fin.rev Fin.rev)ᵀ) =
      fun i => ((g⁻¹.val.map (fun x => ι.symm (τ i (star x)))).submatrix Fin.rev Fin.rev)ᵀ *
        ((h⁻¹.val.map (fun x => ι.symm (τ i (star x)))).submatrix Fin.rev Fin.rev)ᵀ :=
    funext fun i => by
      rw [mul_inv_rev, Units.val_mul, ← Matrix.transpose_mul, ← sub_mul]
      exact congrArg (fun M => (Matrix.submatrix M Fin.rev Fin.rev)ᵀ) (map_embedding_mul ι ((τ i).comp (starRingEnd F)) _ _)
  have hB : (fun i => ((g * h)⁻¹.val.map (fun x => ι.symm (τ i x)))ᵀ) =
      fun i => (g⁻¹.val.map (fun x => ι.symm (τ i x)))ᵀ * (h⁻¹.val.map (fun x => ι.symm (τ i x)))ᵀ :=
    funext fun i => by
      rw [mul_inv_rev, Units.val_mul, ← Matrix.transpose_mul]
      exact congrArg Matrix.transpose (map_embedding_mul ι (τ i) _ _)
  rw [hA, hB, app_mul, (WeightedShifting.tensorProdMultiplicative_holds (Ql p) Rank.r (r + r) _ _ _).1]

theorem leviActionExtremeQuotient_one : WeightedShifting.leviActionExtremeQuotient ι τ a b (1 : ArithmeticGroupCohomology.GLq F Rank.r) = 1 := by
  unfold WeightedShifting.leviActionExtremeQuotient
  have hA : (fun i => (((1 : ArithmeticGroupCohomology.GLq F Rank.r)⁻¹.val.map (fun x => ι.symm (τ i (star x)))).submatrix Fin.rev Fin.rev)ᵀ) =
      fun _ => 1 :=
    funext fun i => by rw [inv_one, Units.val_one, map_embedding_star_one, sub_one, Matrix.transpose_one]
  have hB : (fun i => ((1 : ArithmeticGroupCohomology.GLq F Rank.r)⁻¹.val.map (fun x => ι.symm (τ i x)))ᵀ) = fun _ => 1 :=
    funext fun i => by rw [inv_one, Units.val_one, map_embedding_one, Matrix.transpose_one]
  rw [hA, hB, app_one, (WeightedShifting.tensorProdMultiplicative_holds (Ql p) Rank.r (r + r) (fun _ => 1) (fun _ => 1) _).2]

theorem nDet_mul (g h : ArithmeticGroupCohomology.GLq F Rank.r) : WeightedShifting.nDet p (g * h) = WeightedShifting.nDet p g * WeightedShifting.nDet p h := by
  unfold WeightedShifting.nDet
  rw [Units.val_mul, Matrix.det_mul, map_mul, Rat.cast_mul]

theorem nDet_one : WeightedShifting.nDet p (1 : ArithmeticGroupCohomology.GLq F Rank.r) = 1 := by
  unfold WeightedShifting.nDet
  rw [Units.val_one, Matrix.det_one, map_one, Rat.cast_one]

end tens

def reindexMonoidHom {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] (e : n ≃ m) :
    Matrix n n (Ql p) →* Matrix m m (Ql p) where
  toFun M := M.reindex e e
  map_one' := by rw [Matrix.reindex_apply, Matrix.submatrix_one_equiv]
  map_mul' A B := by rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv]

variable [Rank] {F : Fld} [NumberField F] [IsCMField F] (ι : Ql p ≃+* ℂ) {r : ℕ} (τ : Fin r → (F →+* ℂ)) (a b : Fin r → ℕ)

theorem leviTensorRep_mem_integers {g : ArithmeticGroupCohomology.GLq F Rank.r} (hent : ∀ (σ : F →+* ℂ) (i j : Fin Rank.r), ι.symm (σ (g.val i j)) ∈ Ol p)
    (I J : WeightedShifting.AlgebraicLatticeStatements.TM r a b) : WeightedShifting.AlgebraicLatticeStatements.leviTensorRep ι τ a b g I J ∈ Ol p := by
  unfold WeightedShifting.AlgebraicLatticeStatements.leviTensorRep
  refine IntegralMatrixHom.tprod_mem _ _ (fun k => ?_) I J
  induction k using Fin.addCases with
  | left i => intro u v; rw [Fin.append_left]; exact hent (τ i) u v
  | right i => intro u v; rw [Fin.append_right]; exact hent ((τ i).comp (starRingEnd F)) (Fin.rev u) (Fin.rev v)

theorem leviActionExtremeQuotient_mem_integers {g : ArithmeticGroupCohomology.GLq F Rank.r} (hinv : ∀ (σ : F →+* ℂ) (i j : Fin Rank.r), ι.symm (σ ((g⁻¹).val i j)) ∈ Ol p)
    (I J : WeightedShifting.AlgebraicLatticeStatements.TM r a b) : WeightedShifting.leviActionExtremeQuotient ι τ a b g I J ∈ Ol p := by
  unfold WeightedShifting.leviActionExtremeQuotient
  refine IntegralMatrixHom.tprod_mem _ _ (fun k => ?_) I J
  induction k using Fin.addCases with
  | left i => intro u v; rw [Fin.append_left]; exact hinv ((τ i).comp (starRingEnd F)) (Fin.rev v) (Fin.rev u)
  | right i => intro u v; rw [Fin.append_right]; exact hinv (τ i) v u

theorem ent_mem (iw : Prop) {S : Finset (Pl F)} {a₀ : Pl F} {m : Pl F → ℕ} (hov : UnitaryTraceFormula.ovP F p ⊆ S)
    {g : ArithmeticGroupCohomology.GLq F Rank.r} (hg : g ∈ WeightedShifting.arithmeticGroupOfLevel Rank.r S (WeightedShifting.IwahoriLevelDatumStatements.mixedCongruenceLevel iw Rank.r a₀ m)) (σ : F →+* ℂ)
    (i j : Fin Rank.r) : ι.symm (σ (g.val i j)) ∈ Ol p :=
  UnitarySimilitudeShimura.Cl.mem_Ol.2 (IntegralEntriesEmbeddingNorm.emb_le ι σ _ fun w hw => IntegralEntriesEmbeddingNorm.ent_le iw hov hg hw i j)

def qMat (sg : Prop) (g : ArithmeticGroupCohomology.GLq F Rank.r) : Matrix (WeightedShifting.AlgebraicLatticeStatements.TM r a b) (WeightedShifting.AlgebraicLatticeStatements.TM r a b) (Ql p) :=
  if sg then WeightedShifting.AlgebraicLatticeStatements.leviTensorRep ι τ a b g else (WeightedShifting.nDet p g ^ Rank.r)⁻¹ • WeightedShifting.leviActionExtremeQuotient ι τ a b g

theorem qMat_mem (sg iw : Prop) {S : Finset (Pl F)} {a₀ : Pl F} {m : Pl F → ℕ} (hov : UnitaryTraceFormula.ovP F p ⊆ S)
    {g : ArithmeticGroupCohomology.GLq F Rank.r} (hg : g ∈ WeightedShifting.arithmeticGroupOfLevel Rank.r S (WeightedShifting.IwahoriLevelDatumStatements.mixedCongruenceLevel iw Rank.r a₀ m))
    (I J : WeightedShifting.AlgebraicLatticeStatements.TM r a b) : qMat ι τ a b sg g I J ∈ Ol p := by
  unfold qMat
  by_cases hs : sg
  · rw [if_pos hs]
    exact leviTensorRep_mem_integers ι τ a b (ent_mem ι iw hov hg) I J
  · rw [if_neg hs, Matrix.smul_apply, smul_eq_mul]
    have hn : ‖WeightedShifting.nDet p g‖ = 1 := IntegralEntriesEmbeddingNorm.norm_nrm ι fun w hw => IntegralEntriesEmbeddingNorm.det_norm iw hov hg hw
    have hu : (WeightedShifting.nDet p g ^ Rank.r)⁻¹ ∈ Ol p :=
      UnitarySimilitudeShimura.Cl.mem_Ol.2 (by rw [norm_inv, norm_pow, hn, one_pow, inv_one])
    exact mul_mem hu (leviActionExtremeQuotient_mem_integers ι τ a b (ent_mem ι iw hov (inv_mem hg)) I J)

def qHom (sg : Prop) : ArithmeticGroupCohomology.GLq F Rank.r →* Matrix (WeightedShifting.AlgebraicLatticeStatements.TM r a b) (WeightedShifting.AlgebraicLatticeStatements.TM r a b) (Ql p) where
  toFun := qMat ι τ a b sg
  map_one' := by
    unfold qMat
    split_ifs
    · exact IntegralMatrixHom.leviTensorRep_one ι τ a b
    · rw [IntegralMatrixHom.nDet_one, one_pow, inv_one, one_smul, IntegralMatrixHom.leviActionExtremeQuotient_one]
  map_mul' g h := by
    unfold qMat
    split_ifs
    · exact IntegralMatrixHom.leviTensorRep_mul ι τ a b g h
    · rw [IntegralMatrixHom.nDet_mul, IntegralMatrixHom.leviActionExtremeQuotient_mul, mul_pow, mul_inv, smul_mul_smul_comm]

end IntegralMatrixHom
end IntegralDuality
end
end
section
open scoped Classical
set_option linter.unusedVariables false
namespace IntegralDuality

theorem weightLatticeExists_holds : WeightedShifting.WeightLatticeStatements.WeightLatticeExists := by
  intro _ iw F _ _ p _ ι S a m r dM τ ea eb eqM sg Γ hS hov ha hτ hΓ
  let f : Γ →* Matrix (Fin dM) (Fin dM) (AutomorphyLiftingStatement.Ql p) :=
    (IntegralMatrixHom.reindexMonoidHom eqM).comp ((IntegralMatrixHom.qHom ι τ ea eb sg).comp Γ.subtype)
  have hm : ∀ γ i j, f γ i j ∈ AutomorphyLiftingStatement.Ol p := fun γ i j => by
    change IntegralMatrixHom.qMat ι τ ea eb sg γ.1 (eqM.symm i) (eqM.symm j) ∈ AutomorphyLiftingStatement.Ol p
    exact IntegralMatrixHom.qMat_mem ι τ ea eb sg iw hov (hΓ γ.2) (eqM.symm i) (eqM.symm j)
  exact ⟨IntegralMatrixHom.integralMatrixLift f hm, fun γ => IntegralMatrixHom.integralMatrixLift_map f hm γ⟩

end IntegralDuality

end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (GLq rationalToAdelicGL₅ localComponentGL)
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace StandardOrderLevelComparison

def standardBlockOrder (s : Prop) (F : Fld) (n : ℕ) : Pl F → Fin n → ℕ := fun _ i => if s then 0 else i.val

theorem isLevelOrder_standardBlockOrder (s : Prop) {F : Fld} [NumberField F] [IsCMField F] {n : ℕ} (a : Pl F) :
    NonPolarizableAndCovers.J.IsLevelOrder s a (standardBlockOrder s F n) := fun w _ =>
  ⟨fun hs i => if_pos hs, fun hs i j hij => Fin.ext (by simpa [standardBlockOrder, hs] using hij)⟩

theorem principalCongruence_zero {F : Fld} [NumberField F] (w : Pl F) (n : ℕ) : UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w n 0 = SymplecticTransfer.IntegralGLSubgroup w (Fin n) := by
  rw [UnitaryTraceFormula.UltrametricIntegralMatrices.Km_eq_principalCongruenceSubgroupGL, SymplecticTransfer.principalCongruenceSubgroupGL_zero]

theorem iwahori_le_integralGL₉ {F : Fld} [NumberField F] (w : Pl F) (n : ℕ) : AutomorphicRepresentationsGL.Iw w n ≤ SymplecticTransfer.IntegralGLSubgroup w (Fin n) :=
  (Subgroup.closure_le _).2 fun _ hg => hg.1

theorem iwahoriOrIntegralLevel_le_integralGL {F : Fld} [NumberField F] (iw : Prop) (n : ℕ) (w : Pl F) : iwahoriOrHyperspecialLevel₂ iw n w ≤ SymplecticTransfer.IntegralGLSubgroup w (Fin n) := by
  unfold iwahoriOrHyperspecialLevel₂
  split_ifs
  · exact iwahori_le_integralGL₉ w n
  · exact le_rfl

theorem parahoric_standardBlockOrder (hL : NonPolarizableAndCovers.J.StandardOrderParahorics) (s : Prop) {F : Fld} [NumberField F] (n : ℕ) (w : Pl F) :
    TameTaylorWilesSystems.Par w (standardBlockOrder s F n w) = iwahoriOrHyperspecialLevel₂ (¬ s) n w := by
  by_cases hs : s
  · have e : standardBlockOrder s F n w = fun _ => 0 := funext fun i => by simp [standardBlockOrder, hs]
    rw [e, (hL F w n).1, iwahoriOrHyperspecialLevel₂, if_neg (not_not.2 hs)]
  · have e : standardBlockOrder s F n w = fun i => i.val := funext fun i => by simp [standardBlockOrder, hs]
    rw [e, (hL F w n).2, iwahoriOrHyperspecialLevel₂, if_pos hs]

theorem lev_eq (hL : NonPolarizableAndCovers.J.StandardOrderParahorics) (s : Prop) {F : Fld} [NumberField F] [IsCMField F] {n : ℕ} {S : Finset (Pl F)}
    {a : Pl F} (hS : a ∈ S) (hS' : cP a ∈ S) (m : Pl F → ℕ) (h0 : m a = 0) (h0' : m (cP a) = 0) :
    NonPolarizableAndCovers.J.lev n S m a (standardBlockOrder s F n) = arithmeticGroupOfLevel n S (IwahoriLevelDatumStatements.mixedCongruenceLevel (¬ s) n a m) := by
  ext x
  rw [NonPolarizableAndCovers.J.ParahoricLevelNormality.mem_lev]
  simp only [arithmeticGroupOfLevel, Subgroup.mem_iInf, Subgroup.mem_comap, MonoidHom.coe_comp, Function.comp_apply, IwahoriLevelDatumStatements.mixedCongruenceLevel]
  constructor
  · rintro ⟨hc, hp⟩ w hw
    split_ifs with hwa
    · rw [← parahoric_standardBlockOrder hL s n w]; exact hp w hwa
    · exact hc w hw
  · intro hx
    refine ⟨fun w hw => ?_, fun w hwa => ?_⟩
    · by_cases hwa : w = a ∨ w = cP a
      · have hm : m w = 0 := by rcases hwa with rfl | rfl <;> assumption
        have := hx w hw
        rw [if_pos hwa] at this
        rw [hm, principalCongruence_zero]
        exact iwahoriOrIntegralLevel_le_integralGL _ n w this
      · have := hx w hw
        rwa [if_neg hwa] at this
    · have hw : w ∈ S := by rcases hwa with rfl | rfl <;> assumption
      have := hx w hw
      rw [if_pos hwa] at this
      rw [parahoric_standardBlockOrder hL s n w]
      exact this

theorem iwahoriLevel_congr {F : Fld} [NumberField F] [IsCMField F] (iw : Prop) (n : ℕ) (a : Pl F) {m m' : Pl F → ℕ}
    (h : ∀ w, ¬ (w = a ∨ w = cP a) → m w = m' w) : IwahoriLevelDatumStatements.mixedCongruenceLevel iw n a m = IwahoriLevelDatumStatements.mixedCongruenceLevel iw n a m' := by
  funext w
  unfold IwahoriLevelDatumStatements.mixedCongruenceLevel
  split_ifs with hw
  · rfl
  · rw [h w hw]

theorem lev_le_lev0 {F : Fld} [NumberField F] [IsCMField F] {n : ℕ} {S : Finset (Pl F)} {a : Pl F}
    (o : Pl F → Fin n → ℕ) (m : Pl F → ℕ) : NonPolarizableAndCovers.J.lev n S m a o ≤ NonPolarizableAndCovers.J.maximalLevel n S a o :=
  inf_le_inf_right _ (NonPolarizableAndCovers.J.ParahoricLevelNormality.cong_anti fun _ => Nat.zero_le _)

end StandardOrderLevelComparison
end WeightedShifting
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace WeightAbsoluteValueBounds

theorem lev_of_lvl {F : Fld} [NumberField F] {s : Prop} {N : ℕ} {Q : AutomorphicRepresentationsGL.Cusp F (Fin N)} {w : Pl F}
    (h : HasIwahoriOrHyperspecialFixedVector (¬ s) Q w) : (s → (Q.loc w).Sph) ∧ AutomorphicRepresentationsGL.Fixes (Q.loc w) (AutomorphicRepresentationsGL.Iw w N) := by
  unfold HasIwahoriOrHyperspecialFixedVector iwahoriOrHyperspecialLevel₂ at h
  by_cases hs : s
  · rw [if_neg (not_not.2 hs)] at h
    obtain ⟨y, hy, hk⟩ := h
    exact ⟨fun _ => ⟨y, hy, hk⟩, ⟨y, hy, fun g hg => hk g (StandardOrderLevelComparison.iwahori_le_integralGL₉ w N hg)⟩⟩
  · rw [if_pos hs] at h
    exact ⟨fun h' => absurd h' hs, h⟩

theorem blk_one {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (s : Prop) (B : ℕ)
    (a : Pl F) (n' : ℕ) (lam : Pl F → Multiset ℂ) (Q : AutomorphicRepresentationsGL.Cusp F (Fin (n' + 1))) (wt : (F →+* ℂ) → Fin (n' + 1) → ℤ)
    (hC : UnitaryTraceFormula.Coh wt Q) (hR : Q.IsRegularAlgebraicConjSelfDual) (hSI : UnitaryTraceFormula.SphIn Q) (hlev : NonPolarizableAndCovers.LevAt s Q a) (hwt : ∀ τ j, |wt τ j| ≤ B)
    (hlam : ∀ w, lam w = AutomorphicTensorProduct.sat (Q.loc w)) : NonPolarizableAndCovers.IsSumOfPolarisedTwists ι s B a lam (n' + 1) := by
  refine ⟨Unit, inferInstance, fun _ => n', fun _ => Q, fun _ => wt, fun _ => 0,
    fun _ => ⟨hC, hR, hSI, hlev, by simp, le_rfl, fun τ _ j => hwt τ j⟩, Filter.Eventually.of_forall fun w _ => ?_⟩
  rw [hlam w]
  simp only [Finset.univ_unique, Finset.sum_singleton, zpow_zero, mul_one]
  congr 1
  funext z
  congr 2
  push_cast
  ring

theorem blk_of_mem {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (s : Prop)
    (B : ℕ) (a : Pl F) {E₀ : Fld} {N : ℕ} {S : Finset (Pl F)} (hN : 0 < N) (x : GPt p ι E₀ N S)
    (h : IsCuspFormPointOfBoundedWeight ι (¬ s) B a x) : NonPolarizableAndCovers.IsSumOfPolarisedTwists ι s B a x.lam N := by
  obtain ⟨n', rfl⟩ : ∃ n', N = n' + 1 := ⟨N - 1, by omega⟩
  obtain ⟨Q, wt, hR, hC, hSI, _, hlam, hA, hA', hwt, _⟩ := h
  refine blk_one ι s B a n' x.lam Q wt hC hR hSI (fun w hw => ?_) hwt hlam
  rcases hw with rfl | rfl
  · exact lev_of_lvl hA
  · exact lev_of_lvl hA'

theorem abs_le_sum {F : Fld} [NumberField F] {n : ℕ} (lam : (F →+* ℂ) → Fin n → ℤ) (τ : F →+* ℂ) (i : Fin n) :
    |lam τ i| ≤ ((∑ σ, ∑ j, (lam σ j).natAbs : ℕ) : ℤ) := by
  rw [Int.abs_eq_natAbs]
  have h1 : (lam τ i).natAbs ≤ ∑ j, (lam τ j).natAbs :=
    Finset.single_le_sum (f := fun j => (lam τ j).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have h2 : ∑ j, (lam τ j).natAbs ≤ ∑ σ, ∑ j, (lam σ j).natAbs :=
    Finset.single_le_sum (f := fun σ => ∑ j, (lam σ j).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ τ)
  exact_mod_cast h1.trans h2

theorem abs_ite_le {F : Fld} [NumberField F] {n : ℕ} (c : (F →+* ℂ) → Prop) (lam : (F →+* ℂ) → Fin n → ℤ)
    (τ : F →+* ℂ) (i : Fin n) :
    |(if c τ then lam τ else 0) i| ≤ ((∑ σ, ∑ j, (lam σ j).natAbs : ℕ) : ℤ) := by
  split_ifs
  · exact abs_le_sum lam τ i
  · rw [Pi.zero_apply, abs_zero]; exact Nat.cast_nonneg _

end WeightAbsoluteValueBounds
end WeightedShifting
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting

theorem interior_of_interiorAllDegreesAnyWeight (hW : ∀ n, 0 < n → InteriorAllDegreesAnyWeight n) (hL : NonPolarizableAndCovers.J.StandardOrderParahorics) : ∀ s n, 0 < n → NonPolarizableAndCovers.J.InteriorClassesShiftFamilies s n := by
  intro s n hn
  unfold NonPolarizableAndCovers.J.InteriorClassesShiftFamilies UnitaryTraceFormula.AllL
  intro F _ _ p _ ι E₀ S a sit
  refine ⟨StandardOrderLevelComparison.standardBlockOrder s F n, StandardOrderLevelComparison.isLevelOrder_standardBlockOrder s a, ?_⟩
  intro lam d W D _ hwt
  refine ⟨(∑ σ, ∑ j, (lam σ j).natAbs) + n, fun j hj => ?_⟩
  obtain ⟨B', hB'⟩ := hW n hn _ j hj
  refine ⟨B', fun m₀ hm₀ => ?_⟩
  obtain ⟨N, hN⟩ := hB' (Fintype.card (AutomorphicRepresentationsGL.CP F)) (¬ s) F p ι E₀ a
    (fun τ => if OvA ι τ a ∨ OvA ι τ (cP a) then lam τ else 0) (NonPolarizableAndCovers.J.maximalLevel n S a (StandardOrderLevelComparison.standardBlockOrder s F n)) d W rfl
    sit.base sit.bs sit.mem sit.half (fun τ i => by
      split_ifs
      · exact WeightAbsoluteValueBounds.abs_le_sum lam τ i
      · rw [Pi.zero_apply, abs_zero]; exact Nat.cast_nonneg _) hwt
  obtain ⟨bad, hbad⟩ := hN S m₀ sit.spl sit.ov hm₀
  refine ⟨bad, fun ℓ hℓ hb hsp => ⟨N, fun k m hD => ?_⟩⟩
  obtain ⟨Γ, m', h1, h2, h3, h4, h5, hΦ⟩ := hbad ℓ hℓ hb hsp k m hD.1 hD.2.2.2
  have hS : a ∈ S := sit.ov sit.mem
  have hS' : cP a ∈ S := (sit.spl a hS).2
  have e1 := StandardOrderLevelComparison.lev_eq (n := n) hL s hS hS' m hD.2.1 hD.2.2.1
  have e2 : NonPolarizableAndCovers.J.lev n S (fun w => if w = a ∨ w = cP a then m w else m' w) a (StandardOrderLevelComparison.standardBlockOrder s F n) =
      arithmeticGroupOfLevel n S (IwahoriLevelDatumStatements.mixedCongruenceLevel (¬ s) n a m') := by
    rw [StandardOrderLevelComparison.lev_eq hL s hS hS' _ (by simp [hD.2.1]) (by simp [hD.2.2.1])]
    congr 1
    exact StandardOrderLevelComparison.iwahoriLevel_congr _ n a fun w hw => by simp [hw]
  have hΓ : Γ ≤ NonPolarizableAndCovers.J.lev n S m a (StandardOrderLevelComparison.standardBlockOrder s F n) := e1 ▸ h1
  have h0 : Γ ≤ NonPolarizableAndCovers.J.maximalLevel n S a (StandardOrderLevelComparison.standardBlockOrder s F n) := hΓ.trans (StandardOrderLevelComparison.lev_le_lev0 _ m)
  refine ⟨Γ, fun w => if w = a ∨ w = cP a then m w else m' w, h0, hΓ, by rw [e1]; exact h2, by rw [e2]; exact h3,
    ⟨fun w hw => ?_, by simp [hD.2.1], by simp [hD.2.2.1], fun w hw ha ha' => ?_⟩, fun A hA => ?_⟩
  · by_cases hwa : w = a ∨ w = cP a
    · simp only [if_pos hwa]; exact hD.1 w hw
    · simp only [if_neg hwa]; exact h5 w hw
  · have hwa : ¬ (w = a ∨ w = cP a) := by tauto
    simp only [if_neg hwa]
    exact (hD.2.2.2 w hw ha ha').trans (h4 w)
  obtain ⟨J, hJ, x, hx, hq⟩ := hΦ h0 A hA
  refine ⟨J, hJ, x, fun i => WeightAbsoluteValueBounds.blk_of_mem ι s B' a (by omega) (x i) (hx i), fun q _ => ?_⟩
  obtain ⟨u, hu, hu'⟩ := hq q
  refine ⟨u, ?_, ?_, fun t ht y hy => hu' t ht y hy⟩
  · rcases hu with rfl | rfl <;> simp
  · rcases hu with rfl | rfl <;> simp

end WeightedShifting

end
end
section
open CategoryTheory
open ArithmeticGroupCohomology (Level IsCoc IsCob headProd Induces Fn)
open AutomorphicCohomology (coefficientCohomology coefficientModule)
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace InteriorDegreeShiftingAssembly

theorem loss_eq {S T : Type} [CommRing S] [CommRing T] [Algebra S T] (X Y : S) (gS gL Q : T) :
    algebraMap S T (2 * X * Y) * (gS * gL * Q) = 2 * gS * gL * Q * algebraMap S T (X * Y) := by
  simp only [map_mul, map_ofNat]; ring

theorem interiorDegreeShiftQuotient_of_parts (hW : WeightedDegreeShifting.InteriorDegreeShiftAnyMultiplier) (hR : ResSec) (hA : WeightedDegreeShifting.DegreeShiftQuotientAlphaMap) : InteriorDegreeShiftQuotient := by
  intro S T Γu ΓP ΓM 𝔊 𝔓 𝔐 YP YM _ _ _ _ _ _ _ _ _ _ _ _ i π ιu ιP ιM j pr K au o aM p k R Ra D d y A lam dd uI Wu ρA
    𝒜P 𝒜M m gS gL Q hWD hVA hm hS hL dM s WM WM' κ e₀ Fl h1 h2 h3 h4 h5 h6 h7 q hq1 hq2 x hx
  obtain ⟨a', ha'o, -⟩ := hR S T ΓP 𝔊 𝔓 K au j ιP o hWD.inj.2 hWD.opU
  have ha' : ∀ t, a'.op t - o t ∈ (Level.triv S (K.comap j)).ideal := fun t => by
    rw [ha'o, sub_self]; exact zero_mem _
  obtain ⟨α, hαI, hinj⟩ := hA S T Γu ΓP ΓM 𝔊 𝔓 𝔐 YP YM i π ιu ιP ιM j pr K au o aM p k R Ra D d y A lam dd uI Wu
    𝒜P 𝒜M m a' hWD hm ha'o dM s WM WM' κ e₀ Fl h1 h2 h3 h4 h5 h6 h7 q hq1 hq2
  obtain ⟨lc, hlc⟩ := BocksteinCupClass.alpha_ex a' ιP hWD.prime hWD.pos (Wu.comp i) (lam.comp i) (D - 1)
  have := hW S T Γu ΓP ΓM 𝔊 𝔓 𝔐 YP YM i ιu ιP ιM j K ((K.comap j).map pr) au o a' aM p k d dM D q
    (algebraMap S T ((R.factorial : S) ^ 2 * tLoss uI (s + Ra) ^ (s * 2 ^ R))) Wu WM lam ρA 𝒜P 𝒜M gS gL Q α lc
    hWD.prime hWD.pos hWD.ne (by omega) hWD.inj.1 hWD.inj.2 hWD.cmp hWD.opU ha' hVA hlc (hinj lc hlc) hαI
    (fun 𝒜 z hz h => by subst h; exact hS z hz) hL x hx
  rw [loss_eq]
  exact this


theorem degreeShiftQuotientAlphaMap_of_topLift_cup_altCoh (hT : WeightedDegreeShifting.TopLift) (hC : WeightedDegreeShifting.CupAlpha) (hAlt : AltCoh) : WeightedDegreeShifting.DegreeShiftQuotientAlphaMap := by
  intro S T Γu ΓP ΓM 𝔊 𝔓 𝔐 YP YM _ _ _ _ _ _ _ _ _ _ _ _ i π ιu ιP ιM j pr K au o aM p k R Ra D d y A lam dd uI Wu
    𝒜P 𝒜M m a' hWD hm ha' dM s WM WM' κ e₀ Fl h1 h2 h3 h4 h5 h6 h7 q hq1 hq2
  have hpk : ((p : ZMod (p ^ k))) ^ k = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  have hHasMonomialCohomologyBasis := hAlt ΓP (ZMod (p ^ k)) p k R π.ker y hWD.prime hpk hWD.par.hasLatticeOfIndexPrimeTo₂
  obtain ⟨ω, hωc, hωe⟩ := hT S ΓP ΓM π p k R Ra d dM s hWD.lt y A dd uI (Wu.comp i) WM WM' κ e₀ Fl hWD.prime hWD.pos
    hWD.par.surj.1 hWD.crossedHomMul hWD.blk hHasMonomialCohomologyBasis hWD.cen hWD.scale₃ hWD.unit h1 h2 h3 h4 h5 h6 h7
  obtain ⟨α, hαI, hinj⟩ := hC S T Γu ΓP ΓM 𝔊 𝔓 𝔐 YP YM i π ιu ιP ιM j pr K au o aM p k R Ra D d y A lam dd uI Wu
    𝒜P 𝒜M m a' hWD hm ha' dM s WM WM' κ e₀ Fl h1 h2 h3 h4 h5 h6 h7 hWD.lt _ ω hωc hωe q hq1 hq2
  refine ⟨α, hαI, fun lc hlc x hx => ?_⟩
  have h0 := hinj lc hlc x hx
  obtain ⟨c, hc⟩ := Nat.factorial_dvd_factorial hWD.lt.le
  rw [hc, Nat.cast_mul, show ((Ra.factorial : S) * c) ^ 2 * tLoss uI (s + Ra) ^ (s * 2 ^ R) =
    (c : S) ^ 2 * ((Ra.factorial : S) ^ 2 * tLoss uI (s + Ra) ^ (s * 2 ^ R)) by ring, map_mul, mul_smul, h0, smul_zero]

end InteriorDegreeShiftingAssembly
end WeightedShifting
end
end
section
open CategoryTheory groupCohomology
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace WeightedDegreeShiftingGeneral

open CupProductIdealAction in
theorem interiorDegreeShiftAnyMultiplier_of (hB : BocksteinFreeCoefficients) (hR : ResSec) (h1 : IntegralDuality.InteriorMapNaturality) : WeightedDegreeShifting.InteriorDegreeShiftAnyMultiplier := by
  intro S T Γu ΓP ΓM 𝔊 𝔓 𝔐 YP YM _ _ _ _ _ _ _ _ _ _ _ _ i ιu ιP ιM j K KM au o a' aM p k d dM D q c Wu WM lam ρA
    𝒜P 𝒜M gS gL Q α lc hp hk hpS hD hi hj hιj hau ha' hA hlc hinj hαI hS hL x hx
  have hι : j.comp ιP = ιu.comp i := MonoidHom.ext hιj
  have hau' : ∀ t, au.op t - MonoidAlgebra.mapDomain j (a'.op t) ∈ (ArithmeticGroupCohomology.Level.triv S K).ideal := fun t => by
    have h2 := ideal_map K j _ (ha' t)
    have hs : MonoidAlgebra.mapDomain j (a'.op t - o t) =
        MonoidAlgebra.mapDomain j (a'.op t) - MonoidAlgebra.mapDomain j (o t) :=
      map_sub (MonoidAlgebra.mapDomainRingHom S j) _ _
    rw [hs] at h2
    have h3 := sub_mem (hau t) h2
    convert h3 using 1
    abel
  obtain ⟨a'', ha''o, hRS⟩ := hR S T ΓP 𝔊 𝔓 K au j ιP (fun t => a'.op t) hj hau'
  have haa : a'' = a' := by
    cases a''
    cases a'
    simp only at ha''o
    subst ha''o
    rfl
  subst haa
  rw [hι] at hRS
  obtain ⟨r, e, -, hre, heq, -⟩ := hRS (Fin d → quotientByPow S p k) (wRep p k d (Wu.comp i))
  obtain ⟨β, red, αl, hβI, hαC, hβα⟩ := hB S T 𝔊 ΓP YP K au (ιu.comp i) p k d (Wu.comp i) (lam.comp i) (ρA.comp i) 𝒜P
    (D - 1) hp hk hpS (fun γ v => hA (i γ) v)
  obtain ⟨z, hz⟩ : ∃ z, groupCohomology.π _ (D - 1) z = α x :=
    groupCohomology_induction_on (C := fun y => ∃ z, groupCohomology.π _ (D - 1) z = y) (α x) fun z => ⟨z, rfl⟩
  have hI0 := hαI x hx
  rw [← hz] at hI0
  obtain ⟨βe, hβe, -, -⟩ := ArithmeticGroupCohomology.semiMap T T ΓP ΓP (MonoidHom.id ΓP) (AutomorphicCohomology.coefficientModule a'' (wRep p k d (Wu.comp i)) ιP)
    (AutomorphicCohomology.coefficientModule au (wRep p k d (Wu.comp i)) (ιu.comp i)) e (D - 1) fun γ f => heq γ f
  obtain ⟨z3, hz3, hβez⟩ := hβe z
  have hI3 := h1 ΓP ΓP YP YP T T 𝒜P 𝒜P _ _
    (IntegralDuality.Mor.ofLe (𝒜 := 𝒜P) (ℬ := IntegralDuality.InvariantDownwardFamily.emp) (𝒜' := 𝒜P) (ℬ' := IntegralDuality.InvariantDownwardFamily.emp) (fun _ h => h) fun _ _ h => h)
    e (D - 1) βe (fun γ f => heq γ f) (by exact hβe) _ hI0
  erw [hβez] at hI3
  have hZ := hβI _ hI3
  have hK : ∀ n, n = D → ∀ w ∈ IntegralDuality.InteriorCohomology 𝒜P (Rep.res i (AutomorphicCohomology.coefficientModule au ρA ιu)) n, (gS * gL * Q) • w = 0 := by
    rintro n rfl w hw
    obtain ⟨Y, hY⟩ := hS 𝒜P w hw rfl
    rw [mul_assoc, mul_comm gS, mul_smul, hY, ← map_smul, hL, map_zero]
  have hc : (gS * gL * Q) • β (groupCohomology.π _ _ z3) = 0 := hK _ (by omega) _ hZ
  have hc2 : (gS * gL * Q) • ((2 : T) • αl (groupCohomology.π _ _ z3)) = 0 := by
    rw [← hβα, ← map_smul red, ← map_smul red, smul_comm (gS * gL * Q) (2 : T), hc, smul_zero, map_zero]
  obtain ⟨βr, hβr, hβrl, -⟩ := ArithmeticGroupCohomology.semiMap T T ΓP ΓP (MonoidHom.id ΓP) (AutomorphicCohomology.coefficientModule au (wRep p k d (Wu.comp i)) (ιu.comp i))
    (AutomorphicCohomology.coefficientModule a'' (wRep p k d (Wu.comp i)) ιP) r.hom.toLinearMap.toAddMonoidHom (1 + (D - 1))
    fun γ f => Rep.hom_comm_apply r γ f
  obtain ⟨z4, hz4, hαz3⟩ := hαC z3
  obtain ⟨z5, hz5, hβrz4⟩ := hβr z4
  obtain ⟨z6, hz6, hlz⟩ := hlc z
  have h5 : (gS * gL * Q * 2) • groupCohomology.π _ _ z5 = 0 := by
    rw [← hβrz4, ← hαz3]
    have := hβrl (gS * gL * Q * 2) (gS * gL * Q * 2) (fun v => map_smul r.hom _ v) (αl (groupCohomology.π _ _ z3))
    erw [← this, mul_smul, hc2, map_zero]
  have hr : ∀ (g : ΓP) v, r.hom.toLinearMap ((AutomorphicCohomology.coefficientRepresentation au (wRep p k d (Wu.comp i)) (ιu.comp i)) g (e v)) =
      (AutomorphicCohomology.coefficientRepresentation a'' (wRep p k d (Wu.comp i)) ιP) g v := fun g v => by
    erw [Rep.hom_comm_apply r g (e v)]; exact congrArg _ (hre v)
  have h56 : z5 = z6 := by
    apply (ModuleCat.mono_iff_injective (iCocycles _ (1 + (D - 1)))).1 inferInstance
    funext γ
    erw [hz5 γ, hz6 γ, hz4, hz3]
    simp only [lamCupV, MonoidHom.id_apply, AddMonoidHom.nsmul_apply, AddMonoidHom.id_apply, LinearMap.toAddMonoidHom_coe,
      map_nsmul]
    erw [hr]
  have h6 : lc (α ((gS * gL * Q * 2) • x)) = 0 := by
    rw [map_smul, cup_smul _ p k (lam.comp i) (D - 1) lc hlc, ← hz]
    erw [hlz, ← h56]
    exact h5
  have h7 := hinj _ h6
  rw [← mul_smul] at h7
  rw [show (2 : T) * gS * gL * Q * c = c * (gS * gL * Q * 2) by ring]
  exact h7

end WeightedDegreeShiftingGeneral
end WeightedShifting
end
end
section
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localComponentGL)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent siegel)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open scoped Classical
noncomputable section
namespace WeightedShifting
open CongruenceEntryComparison IwahoriBlockCriteria LeviBlockLevel LevelLocalComponents
theorem siegelLeviQuotientNormal_holds : SiegelLeviQuotientStatements.SiegelLeviQuotientNormal := by
  intro _ iw F _ _ p _ k S w w₀ m J lam X pr prq hy mcp
  have hp := hy.isSiegelProjection_rational
  let f : ↥(unitaryCongruenceSubgroup S J ⊓ siegel F) →* GLq F Rank.r := prq.comp (Subgroup.inclusion inf_le_right)
  have w0S : w₀ ∈ S := hy.ovp hy.wzero
  have wS : w ∈ S := hy.ovp hy.wover
  have cwS : cP w ∈ S := (hy.spl w wS).2
  have cw0S : cP w₀ ∈ S := (hy.spl w₀ w0S).2
  have hc : cP w₀ ∈ UnitaryTraceFormula.ovP F p := (UnitarySimilitudeShimura.E.nat_mem_cPl w₀ p).2 hy.wzero
  have c1 : cP w₀ ≠ w := fun e => hy.ne2 (by rw [← e, UnitaryLift.conjPlace_conjPlace₆])
  have c2 : cP w₀ ≠ cP w := fun e => hy.ne1 (by have := congrArg cP e; rwa [UnitaryLift.conjPlace_conjPlace₆, UnitaryLift.conjPlace_conjPlace₆] at this)
  have fr : 0 < Module.finrank ℚ F := Module.finrank_pos
  have m0 : 1 ≤ m w₀ := Nat.succ_le_of_lt ((Nat.mul_pos hy.kpos fr).trans_le (hy.deep _ hy.wzero hy.ne1 hy.ne2))
  have m1 : 1 ≤ m (cP w₀) := Nat.succ_le_of_lt ((Nat.mul_pos hy.kpos fr).trans_le (hy.deep _ hc c1 c2))
  refine ⟨f.range, f.rangeRestrict, fun γ => rfl, f.rangeRestrict_surjective, ?_, ?_, ?_⟩
  · rintro _ ⟨γ, rfl⟩
    rw [mem_rationalCongruenceSubgroup_iff]
    intro u hu
    have hγu := (mem_unitaryLevelSubgroup_iff.1 γ.2.1) u hu
    show localComponentGL u (rationalToAdelicGL₅ F Rank.r (prq ⟨γ.1, γ.2.2⟩)) ∈ _
    by_cases ew : u = w ∨ u = cP w
    · rw [if_pos ew]
      have hw := (mem_unitaryLevelSubgroup_iff.1 γ.2.1) w wS
      rw [hy.jw] at hw
      have hb := blk_lev iw w prq hp γ.1 γ.2.2 hw
      rcases ew with e | e <;> rw [e]
      · exact hb.1
      · exact hb.2
    · rw [if_neg ew]
      obtain ⟨ew1, ew2⟩ := not_or.1 ew
      by_cases e0 : u = w₀
      · rw [e0] at hγu ⊢; exact (blk w₀ prq hp γ.1 γ.2.2 (hy.isCuspidalType₂.le hγu)).1
      by_cases e1 : u = cP w₀
      · rw [e1]
        have h0 := (mem_unitaryLevelSubgroup_iff.1 γ.2.1) w₀ w0S
        exact lvl (blk w₀ prq hp γ.1 γ.2.2 (hy.isCuspidalType₂.le h0)).2 hy.exponent_conj_le
      · rw [hy.level_eq_congruence u hu e0 e1 ew1 ew2] at hγu; exact (blk u prq hp γ.1 γ.2.2 hγu).1
  · intro g hg γ hγ
    obtain ⟨δ, rfl⟩ := hγ
    have ha := leviEmbedding_mem_siegel g
    have hd : UnitaryLift.mH (n := Rank.r) g * δ.1 * (UnitaryLift.mH (n := Rank.r) g)⁻¹ ∈ unitaryCongruenceSubgroup S J ⊓ siegel F := by
      refine ⟨mem_unitaryLevelSubgroup_iff.2 fun u hu => ?_, (siegel F).mul_mem ((siegel F).mul_mem ha δ.2.2) ((siegel F).inv_mem ha)⟩
      have hx := (mem_unitaryLevelSubgroup_iff.1 δ.2.1) u hu
      have hcu := (hy.spl u hu).2
      have hk := mem_integralGLSubgroup_of_mem_level (leviEmbedding_mem_principalCongruence u g (ratGL_mem_km_zero hg hu) (ratGL_mem_km_zero hg hcu) le_rfl le_rfl)
      rw [map_mul, map_mul, map_inv, map_mul, map_mul, map_inv]
      by_cases ew : u = w
      · rw [ew] at hx ⊢; rw [hy.jw] at hx ⊢
        have hm := diag_lev iw w g (at_w hg wS) (ratGL_mem_iwahoriOrHyperspecialLevel_conj hg cwS)
        exact mul_mem (mul_mem hm hx) (inv_mem hm)
      by_cases ecw : u = cP w
      · rw [ecw] at hx hk ⊢; rw [hy.level_conjPlace_eq_integral] at hx ⊢
        exact mul_mem (mul_mem hk hx) (inv_mem hk)
      by_cases e0 : u = w₀
      · rw [e0] at hx ⊢
        exact hy.isCuspidalType₂.norm _ (leviEmbedding_mem_principalCongruence w₀ g (at_off hg w0S hy.ne1 hy.ne2) (at_off hg cw0S c1 c2) m0 m1) _ hx
      by_cases e1 : u = cP w₀
      · rw [e1] at hx hk ⊢; rw [hy.top] at hx ⊢
        exact mul_mem (mul_mem hk hx) (inv_mem hk)
      · rw [hy.level_eq_congruence u hu e0 e1 ew ecw] at hx ⊢
        exact conj_mem_principalCongruence₂ hk hx
    refine ⟨⟨_, hd⟩, ?_⟩
    show prq ⟨_, hd.2⟩ = g * prq ⟨δ.1, δ.2.2⟩ * g⁻¹
    have e : (⟨_, hd.2⟩ : siegel F) = ⟨_, ha⟩ * ⟨δ.1, δ.2.2⟩ * (⟨_, ha⟩ : siegel F)⁻¹ := rfl
    rw [e, map_mul, map_mul, map_inv, siegelProjection_leviEmbedding prq hp g]
  · obtain ⟨r₁, hr₁⟩ := hy.isCuspidalType₂.deep
    refine ⟨fun u => if u = w₀ ∨ u = cP w₀ then r₁ + m w₀ + m (cP w₀) else m u, fun u => ?_, fun u a b => ?_, fun g hg => ?_⟩
    · dsimp only
      by_cases h : u = w₀ ∨ u = cP w₀
      · rw [if_pos h]; rcases h with h | h <;> rw [h] <;> omega
      · rw [if_neg h]
    · exact if_neg (not_or.2 ⟨a, b⟩)
    have hd : UnitaryLift.mH (n := Rank.r) g ∈ unitaryCongruenceSubgroup S J ⊓ siegel F := by
      refine ⟨mem_unitaryLevelSubgroup_iff.2 fun u hu => ?_, leviEmbedding_mem_siegel g⟩
      have hcu := (hy.spl u hu).2
      by_cases ew : u = w
      · rw [ew, hy.jw]; exact diag_lev iw w g (at_w hg wS) (ratGL_mem_iwahoriOrHyperspecialLevel_conj hg cwS)
      by_cases ecw : u = cP w
      · rw [ecw, hy.level_conjPlace_eq_integral]
        exact mem_integralGLSubgroup_of_mem_level (leviEmbedding_mem_principalCongruence (cP w) g (ratGL_mem_km_zero hg cwS) (by rw [UnitaryLift.conjPlace_conjPlace₆]; exact ratGL_mem_km_zero hg wS) le_rfl le_rfl)
      by_cases e0 : u = w₀
      · rw [e0]
        have h1 := at_off hg w0S hy.ne1 hy.ne2
        have h2 := at_off hg cw0S c1 c2
        rw [if_pos (Or.inl rfl)] at h1
        rw [if_pos (Or.inr rfl)] at h2
        exact (hr₁ _ (leviEmbedding_mem_principalCongruence w₀ g h1 h2 (by omega) (by omega))).fst
      by_cases e1 : u = cP w₀
      · rw [e1, hy.top]; exact mem_integralGLSubgroup_of_mem_level (leviEmbedding_mem_principalCongruence (cP w₀) g (ratGL_mem_km_zero hg cw0S) (by rw [UnitaryLift.conjPlace_conjPlace₆]; exact ratGL_mem_km_zero hg w0S) le_rfl le_rfl)
      have ecu1 : cP u ≠ w := fun e => ecw (by rw [← e, UnitaryLift.conjPlace_conjPlace₆])
      have ecu2 : cP u ≠ cP w := fun e => ew (by have := congrArg cP e; rwa [UnitaryLift.conjPlace_conjPlace₆, UnitaryLift.conjPlace_conjPlace₆] at this)
      have ecu3 : cP u ≠ w₀ := fun e => e1 (by rw [← e, UnitaryLift.conjPlace_conjPlace₆])
      have ecu4 : cP u ≠ cP w₀ := fun e => e0 (by have := congrArg cP e; rwa [UnitaryLift.conjPlace_conjPlace₆, UnitaryLift.conjPlace_conjPlace₆] at this)
      have h1 := at_off hg hu ew ecw
      have h2 := at_off hg hcu ecu1 ecu2
      rw [if_neg (not_or.2 ⟨e0, e1⟩)] at h1
      rw [if_neg (not_or.2 ⟨ecu3, ecu4⟩)] at h2
      have hmc : m u ≤ m (cP u) := by
        rcases mcp u with h | h | h
        · rw [h]
        · exact absurd h e0
        · exact absurd h ecu3
      rw [hy.level_eq_congruence u hu e0 e1 ew ecw]
      exact leviEmbedding_mem_principalCongruence u g h1 h2 le_rfl hmc
    exact ⟨⟨_, hd⟩, siegelProjection_leviEmbedding prq hp g⟩
end WeightedShifting
end
end
section
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (GLq)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUq rationalToAdelicUnitary₂ unitaryLocalComponent siegel)
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace TensorTopFiltration
open BlockIndexEntries
variable [Rank] {F : CharactersWithLocalConditions.Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime]
def TensorWeightFactors {w : Pl F} {r : ℕ} (e : Fin r → (Fv F w →+* Ql p)) (g : GL (Fin (2 * Rank.r)) (Fv F w)) :
    Fin (r + r) → Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (Ql p) :=
  Fin.append (fun i => g.val.map (e i)) (fun i => ((g⁻¹).val.map (e i))ᵀ)
def topBlockIndex (r : ℕ) : Fin (r + r) → Fin (2 * Rank.r) → Prop :=
  Fin.append (fun _ i => i.val < Rank.r) (fun _ i => ¬ i.val < Rank.r)
def extremeIndexEmbedding (r : ℕ) : Fin (r + r) → Fin Rank.r → Fin (2 * Rank.r) := Fin.append (fun _ => fst) (fun _ => sec)
def phM (r : ℕ) : Fin (r + r) → Fin Rank.r → Fin (2 * Rank.r) := Fin.append (fun _ => sec) (fun _ => fst)
theorem tensorPowerRep_eq_tprod {w : Pl F} {r : ℕ} (e : Fin r → (Fv F w →+* Ql p)) (a b : Fin r → ℕ) (g : GL (Fin (2 * Rank.r)) (Fv F w)) :
    tensorPowerRep w e a b g = tprod (TensorWeightFactors e g) (Fin.append a b) := rfl
theorem topBlockIndex_extremeIndexEmbedding (r : ℕ) (l : Fin (r + r)) (a : Fin Rank.r) : topBlockIndex r l (extremeIndexEmbedding r l a) := by
  refine Fin.addCases (fun t => ?_) (fun t => ?_) l <;> simp only [topBlockIndex, extremeIndexEmbedding, Fin.append_left, Fin.append_right]
  · exact fst_lt a
  · exact sec_ge a
theorem not_topBlockIndex_oppositeEmbedding (r : ℕ) (l : Fin (r + r)) (a : Fin Rank.r) : ¬ topBlockIndex r l (phM r l a) := by
  refine Fin.addCases (fun t => ?_) (fun t => ?_) l <;> simp only [topBlockIndex, phM, Fin.append_left, Fin.append_right]
  · exact sec_ge a
  · exact not_not.2 (fst_lt a)
theorem exists_extremeIndexEmbedding_eq (r : ℕ) (l : Fin (r + r)) (i : Fin (2 * Rank.r)) (h : topBlockIndex r l i) : ∃ a, extremeIndexEmbedding r l a = i := by
  revert h
  refine Fin.addCases (fun t => ?_) (fun t => ?_) l <;> intro h <;> simp only [topBlockIndex, extremeIndexEmbedding, Fin.append_left, Fin.append_right] at h ⊢
  · exact fst_surj h
  · exact sec_surj h
theorem exists_oppositeEmbedding_eq (r : ℕ) (l : Fin (r + r)) (i : Fin (2 * Rank.r)) (h : ¬ topBlockIndex r l i) : ∃ a, phM r l a = i := by
  revert h
  refine Fin.addCases (fun t => ?_) (fun t => ?_) l <;> intro h <;> simp only [topBlockIndex, phM, Fin.append_left, Fin.append_right] at h ⊢
  · exact sec_surj h
  · exact fst_surj (not_not.1 h)
theorem extremeIndexEmbedding_injective (r : ℕ) (l : Fin (r + r)) : Function.Injective (extremeIndexEmbedding r l) := by
  refine Fin.addCases (fun t => ?_) (fun t => ?_) l <;> simp only [extremeIndexEmbedding, Fin.append_left, Fin.append_right]
  · exact fst_inj
  · exact sec_inj
theorem oppositeEmbedding_injective (r : ℕ) (l : Fin (r + r)) : Function.Injective (phM r l) := by
  refine Fin.addCases (fun t => ?_) (fun t => ?_) l <;> simp only [phM, Fin.append_left, Fin.append_right]
  · exact sec_inj
  · exact fst_inj
theorem h1 (w : Pl F) {r : ℕ} (e : Fin r → (Fv F w →+* Ql p)) (x : UUq F) (hx : x ∈ siegel F) :
    ∀ l i j, TensorWeightFactors e (unitaryLocalComponent w (rationalToAdelicUnitary₂ F x)) l i j ≠ 0 → topBlockIndex r l j → topBlockIndex r l i := by
  intro l
  refine Fin.addCases (fun t => ?_) (fun t => ?_) l <;> intro i j h hj <;>
    simp only [TensorWeightFactors, topBlockIndex, Fin.append_left, Fin.append_right, Matrix.map_apply, Matrix.transpose_apply] at h hj ⊢
  · by_contra hi
    exact h (by rw [g_low w x hx i j hi hj, map_zero])
  · intro hi
    apply h
    rw [localComponent_rational_inv, g_low w x⁻¹ (inv_mem hx) j i hj hi, map_zero]
theorem h2 (w : Pl F) {r : ℕ} (e : Fin r → (Fv F w →+* Ql p)) (x : UUq F)
    (hq : ∀ i j, UnitaryLift.mat x (.inl i) (.inl j) = (1 : Matrix (Fin Rank.r) (Fin Rank.r) F) i j)
    (hq' : ∀ i j, UnitaryLift.mat x⁻¹ (.inl i) (.inl j) = (1 : Matrix (Fin Rank.r) (Fin Rank.r) F) i j) :
    ∀ l i j, (topBlockIndex r l i ↔ topBlockIndex r l j) → TensorWeightFactors e (unitaryLocalComponent w (rationalToAdelicUnitary₂ F x)) l i j = if i = j then 1 else 0 := by
  intro l
  refine Fin.addCases (fun t => ?_) (fun t => ?_) l <;> intro i j h <;>
    simp only [TensorWeightFactors, topBlockIndex, Fin.append_left, Fin.append_right, Matrix.map_apply, Matrix.transpose_apply] at h ⊢
  · rw [unitaryComponent_apply_of_identity_blocks w x hq hq' i j h]
    split_ifs <;> simp
  · rw [localComponent_rational_inv, unitaryComponent_apply_of_identity_blocks w x⁻¹ hq' (by simpa using hq) j i (by rw [← not_iff_not]; exact h.symm)]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
end TensorTopFiltration
end WeightedShifting
end
end
section
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (GLq)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUq rationalToAdelicUnitary₂ unitaryLocalComponent siegel)
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace DiagonalMatrixInverse
open BlockIndexEntries TensorTopFiltration
variable [Rank] {F : CharactersWithLocalConditions.Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime]
theorem tensorWeight_plus_eq (w : Pl F) {r : ℕ} (e : Fin r → (Fv F w →+* Ql p)) (ι : Ql p ≃+* ℂ) (τ : Fin r → (F →+* ℂ))
    (he : ∀ i, IsContinuousExtensionToCompletion ι (τ i) w (e i)) (prq : siegel F →* GLq F Rank.r) (hp : IsSiegelProjection prq) (x : UUq F) (hx : x ∈ siegel F)
    (a b : Fin r → ℕ) (K K' : AlgebraicLatticeStatements.TM r a b) :
    tensorPowerRep w e a b (unitaryLocalComponent w (rationalToAdelicUnitary₂ F x)) (fun l t => extremeIndexEmbedding r l (K l t)) (fun l t => extremeIndexEmbedding r l (K' l t)) =
      AlgebraicLatticeStatements.leviTensorRep ι τ a b (prq ⟨x, hx⟩) K K' := by
  rw [tensorPowerRep_eq_tprod, TensorIndexCount.tprod_sub]
  unfold AlgebraicLatticeStatements.leviTensorRep
  refine congrFun (congrFun (congrArg (fun X => tprod X (Fin.append a b)) ?_) K) K'
  funext l
  refine Fin.addCases (fun i => ?_) (fun i => ?_) l <;> ext a' b' <;>
    simp only [TensorWeightFactors, extremeIndexEmbedding, Fin.append_left, Fin.append_right, Matrix.submatrix_apply, Matrix.map_apply, Matrix.transpose_apply]
  · rw [component_fst_entry, hp]; exact (he i).2 _
  · rw [localComponent_rational_inv, component_snd_entry, inv_inv, hp]; exact (he i).2 _
theorem tensorWeight_minus_eq (w : Pl F) {r : ℕ} (e : Fin r → (Fv F w →+* Ql p)) (ι : Ql p ≃+* ℂ) (τ : Fin r → (F →+* ℂ))
    (he : ∀ i, IsContinuousExtensionToCompletion ι (τ i) w (e i)) (prq : siegel F →* GLq F Rank.r) (hp : IsSiegelProjection prq) (x : UUq F) (hx : x ∈ siegel F)
    (a b : Fin r → ℕ) (K K' : AlgebraicLatticeStatements.TM r a b) :
    tensorPowerRep w e a b (unitaryLocalComponent w (rationalToAdelicUnitary₂ F x)) (fun l t => phM r l (K l t)) (fun l t => phM r l (K' l t)) =
      leviActionExtremeQuotient ι τ a b (prq ⟨x, hx⟩) K K' := by
  have hGi : ∀ i j, ((prq ⟨x, hx⟩)⁻¹).val i j = UnitaryLift.mat x⁻¹ (.inl i) (.inl j) := fun i j => by
    rw [← map_inv]; exact hp _ i j
  rw [tensorPowerRep_eq_tprod, TensorIndexCount.tprod_sub]
  unfold leviActionExtremeQuotient
  refine congrFun (congrFun (congrArg (fun X => tprod X (Fin.append a b)) ?_) K) K'
  funext l
  refine Fin.addCases (fun i => ?_) (fun i => ?_) l <;> ext a' b' <;>
    simp only [TensorWeightFactors, phM, Fin.append_left, Fin.append_right, Matrix.submatrix_apply, Matrix.map_apply, Matrix.transpose_apply]
  · rw [component_snd_entry, hGi]; exact (he i).2 _
  · rw [localComponent_rational_inv, component_fst_entry, hGi]; exact (he i).2 _
theorem diagonal_mul_inv_apply {n : ℕ} {K : Type} [Field K] (g : GL (Fin n) K) (d : Fin n → K)
    (hg : ∀ i j, g.val i j = if i = j then d i else 0) (i j : Fin n) :
    d i * (g⁻¹).val i j = (1 : Matrix (Fin n) (Fin n) K) i j := by
  have h : (g.val * (g⁻¹).val) i j = (1 : Matrix (Fin n) (Fin n) K) i j := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  rw [Matrix.mul_apply] at h
  simpa [hg] using h
theorem diagonal_entry_ne_zero {n : ℕ} {K : Type} [Field K] (g : GL (Fin n) K) (d : Fin n → K)
    (hg : ∀ i j, g.val i j = if i = j then d i else 0) (i : Fin n) : d i ≠ 0 := by
  have h := diagonal_mul_inv_apply g d hg i i
  rw [Matrix.one_apply_eq] at h
  exact left_ne_zero_of_mul_eq_one h
theorem ginv {n : ℕ} {K : Type} [Field K] (g : GL (Fin n) K) (d : Fin n → K)
    (hg : ∀ i j, g.val i j = if i = j then d i else 0) (i j : Fin n) :
    (g⁻¹).val i j = if i = j then (d i)⁻¹ else 0 := by
  have h := diagonal_mul_inv_apply g d hg i j
  split_ifs with hij
  · subst hij
    rw [Matrix.one_apply_eq] at h
    exact eq_inv_of_mul_eq_one_right h
  · rw [Matrix.one_apply_ne hij] at h
    exact (mul_eq_zero.1 h).resolve_left (diagonal_entry_ne_zero g d hg i)
end DiagonalMatrixInverse
end WeightedShifting
end
end
section
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open IwahoriModel (Rank)
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace DiagonalElementRelations
open BlockIndexEntries TensorTopFiltration DiagonalMatrixInverse
variable [Rank] {F : CharactersWithLocalConditions.Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime]
variable {w : Pl F} {r : ℕ} (e : Fin r → (Fv F w →+* Ql p)) (g : GL (Fin (2 * Rank.r)) (Fv F w)) (x z : Fv F w)
theorem tensorFactor_blockScalar_offDiag (hg : ∀ i i', g.val i i' = if i = i' then (if i.val < Rank.r then x else z) else 0) :
    ∀ l i j, i ≠ j → TensorWeightFactors e g l i j = 0 := by
  intro l
  refine Fin.addCases (fun t => ?_) (fun t => ?_) l <;> intro i j hij <;>
    simp only [TensorWeightFactors, Fin.append_left, Fin.append_right, Matrix.map_apply, Matrix.transpose_apply]
  · rw [hg, if_neg hij, map_zero]
  · rw [ginv g (fun i => if i.val < Rank.r then x else z) hg, if_neg (Ne.symm hij), map_zero]
theorem tensorFactor_blockScalar_diag (hg : ∀ i i', g.val i i' = if i = i' then (if i.val < Rank.r then x else z) else 0) :
    ∀ l i, TensorWeightFactors e g l i i = if topBlockIndex r l i then Fin.append (fun t => e t x) (fun t => e t z⁻¹) l
      else Fin.append (fun t => e t z) (fun t => e t x⁻¹) l := by
  intro l
  refine Fin.addCases (fun t => ?_) (fun t => ?_) l <;> intro i <;>
    simp only [TensorWeightFactors, topBlockIndex, Fin.append_left, Fin.append_right, Matrix.map_apply, Matrix.transpose_apply]
  · rw [hg, if_pos rfl]; split_ifs <;> rfl
  · rw [ginv g (fun i => if i.val < Rank.r then x else z) hg, if_pos rfl]; split_ifs <;> rfl
theorem tensorFactor_blockScalar_diag_mul (hg : ∀ i i', g.val i i' = if i = i' then (if i.val < Rank.r then x else z) else 0) :
    ∀ l i, ¬ topBlockIndex r l i → Fin.append (fun t => e t z) (fun t => e t x⁻¹) l * Fin.append (fun t => e t x) (fun t => e t x) l =
      Fin.append (fun t => e t x) (fun t => e t z⁻¹) l * Fin.append (fun t => e t z) (fun t => e t z) l := by
  intro l
  refine Fin.addCases (fun t => ?_) (fun t => ?_) l <;> intro i hi <;>
    simp only [topBlockIndex, Fin.append_left, Fin.append_right] at hi ⊢
  · exact mul_comm _ _
  · have hi' : i.val < Rank.r := not_not.1 hi
    have hx : x ≠ 0 := by
      have := diagonal_entry_ne_zero g (fun i => if i.val < Rank.r then x else z) hg i
      simpa [hi'] using this
    have hz : z ≠ 0 := by
      have := diagonal_entry_ne_zero g (fun i => if i.val < Rank.r then x else z) hg ⟨Rank.r, by omega⟩
      simpa using this
    rw [← map_mul, ← map_mul, inv_mul_cancel₀ hx, inv_mul_cancel₀ hz]
end DiagonalElementRelations
end WeightedShifting
end
end
section
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (GLq)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUq rationalToAdelicUnitary₂ unitaryLocalComponent siegel)
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace TensorDiagonalAction
open BlockIndexEntries TensorTopFiltration DiagonalMatrixInverse DiagonalElementRelations
variable [Rank] {F : CharactersWithLocalConditions.Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] {w : Pl F} {ΓP : Subgroup (UUq F)}
  {r δ : ℕ} {e : Fin r → (Fv F w →+* Ql p)} {a b : Fin r → ℕ} (eqU : TensorPowerIndex r a b ≃ Fin δ)
  {V : ΓP →* Matrix (Fin δ) (Fin δ) (Ol p)}
  (hV : ∀ γ : ΓP, (V γ).map (algebraMap (Ol p) (Ql p)) = (tensorPowerRep w e a b (unitaryLocalComponent w (rationalToAdelicUnitary₂ F γ.1))).reindex eqU eqU)
include hV
def mc (eqU : TensorPowerIndex r a b ≃ Fin δ) (i : Fin δ) : ℕ := TensorIndexCount.cnt (topBlockIndex r) (Fin.append a b) (eqU.symm i)
theorem inj : Function.Injective (algebraMap (Ol p) (Ql p)) := Subtype.val_injective
omit hV in
theorem inj' : Function.Injective (algebraMap (Ol p) (Ql p)) := Subtype.val_injective
theorem ent (γ : ΓP) (i j : Fin δ) :
    algebraMap (Ol p) (Ql p) (V γ i j) = tensorPowerRep w e a b (unitaryLocalComponent w (rationalToAdelicUnitary₂ F γ.1)) (eqU.symm i) (eqU.symm j) := by
  have := congrFun (congrFun (hV γ) i) j
  simpa [Matrix.reindex_apply] using this
theorem g1 (hP : ΓP ≤ siegel F) (γ : ΓP) (i j : Fin δ) (hz : V γ i j ≠ 0) : mc eqU i ≤ mc eqU j := by
  have hT : tensorPowerRep w e a b (unitaryLocalComponent w (rationalToAdelicUnitary₂ F γ.1)) (eqU.symm i) (eqU.symm j) ≠ 0 := by
    rw [← ent eqU hV]
    exact fun h0 => hz (inj' (by rw [h0, map_zero]))
  exact TensorIndexCount.cnt_le (h1 w e γ.1 (hP γ.2)) hT
theorem g2 (hP : ΓP ≤ siegel F) (γ : ΓP) (hq : ∀ i j, UnitaryLift.mat γ.1 (.inl i) (.inl j) = (1 : Matrix (Fin Rank.r) (Fin Rank.r) F) i j)
    (hq' : ∀ i j, UnitaryLift.mat γ.1⁻¹ (.inl i) (.inl j) = (1 : Matrix (Fin Rank.r) (Fin Rank.r) F) i j) (i j : Fin δ)
    (he : mc eqU i = mc eqU j) : V γ i j = if i = j then 1 else 0 := by
  apply inj'
  rw [ent eqU hV, tensorPowerRep_eq_tprod, TensorIndexCount.tprod_blk (h1 w e γ.1 (hP γ.2)) (h2 w e γ.1 hq hq') he]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]
theorem g3 (dd : ΓP) (x z : Fv F w)
    (hg : ∀ i i', (unitaryLocalComponent w (rationalToAdelicUnitary₂ F dd.1)).val i i' = if i = i' then (if i.val < Rank.r then x else z) else 0)
    (i j : Fin δ) (hij : i ≠ j) : V dd i j = 0 := by
  apply inj'
  rw [ent eqU hV, tensorPowerRep_eq_tprod, TensorIndexCount.tprod_diag (tensorFactor_blockScalar_offDiag e _ x z hg), if_neg (fun h => hij (eqU.symm.injective h)), map_zero]
theorem g4 (dd : ΓP) (x z : Fv F w)
    (hg : ∀ i i', (unitaryLocalComponent w (rationalToAdelicUnitary₂ F dd.1)).val i i' = if i = i' then (if i.val < Rank.r then x else z) else 0)
    (i j : Fin δ) (h : ∀ l t, topBlockIndex r l (eqU.symm i l t) ↔ topBlockIndex r l (eqU.symm j l t)) : V dd i i = V dd j j := by
  apply inj'
  rw [ent eqU hV, ent eqU hV, tensorPowerRep_eq_tprod, TensorIndexCount.tprod_diag (tensorFactor_blockScalar_offDiag e _ x z hg), TensorIndexCount.tprod_diag (tensorFactor_blockScalar_offDiag e _ x z hg),
    if_pos rfl, if_pos rfl]
  exact TensorIndexCount.diag_const _ _ (tensorFactor_blockScalar_diag e _ x z hg) h
end TensorDiagonalAction
end WeightedShifting
end
end
section
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (GLq)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUq rationalToAdelicUnitary₂ unitaryLocalComponent siegel)
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace TensorPrimePowerVanishing
open BlockIndexEntries TensorTopFiltration DiagonalMatrixInverse DiagonalElementRelations TensorDiagonalAction
variable [Rank] {F : CharactersWithLocalConditions.Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime]
theorem pk0 (k : ℕ) : algebraMap (Ol p) (quotientByPow (Ol p) p k) ((p : Ol p) ^ k) = 0 := by
  rw [Ideal.Quotient.algebraMap_eq]
  exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
variable {w : Pl F} {ΓP : Subgroup (UUq F)} {r δ : ℕ} {e : Fin r → (Fv F w →+* Ql p)} {a b : Fin r → ℕ}
  (eqU : TensorPowerIndex r a b ≃ Fin δ) {V : ΓP →* Matrix (Fin δ) (Fin δ) (Ol p)}
  (hV : ∀ γ : ΓP, (V γ).map (algebraMap (Ol p) (Ql p)) = (tensorPowerRep w e a b (unitaryLocalComponent w (rationalToAdelicUnitary₂ F γ.1))).reindex eqU eqU)
include hV
theorem g5 (k : ℕ) (dd : ΓP) (x z : Fv F w)
    (hg : ∀ i i', (unitaryLocalComponent w (rationalToAdelicUnitary₂ F dd.1)).val i i' = if i = i' then (if i.val < Rank.r then x else z) else 0)
    (hxz : ∀ i, (∃ o : Ol p, e i x - (1 + p) = (p : Ql p) ^ k * o) ∧ ∃ o : Ol p, e i z - 1 = (p : Ql p) ^ k * o)
    (i j : Fin δ) :
    algebraMap (Ol p) (quotientByPow (Ol p) p k) (V dd i i) * (1 + (p : quotientByPow (Ol p) p k)) ^ mc eqU i =
      algebraMap (Ol p) (quotientByPow (Ol p) p k) (V dd j j) * (1 + (p : quotientByPow (Ol p) p k)) ^ mc eqU j := by
  have hc : ∀ o : Ol p, algebraMap (Ol p) (Ql p) o = (o : Ql p) := fun _ => rfl
  choose ox hox using fun i => (hxz i).1
  choose oz hoz using fun i => (hxz i).2
  set P' : Fin (r + r) → Ol p := Fin.append (fun t => 1 + p + (p : Ol p) ^ k * ox t) (fun t => 1 + p + (p : Ol p) ^ k * ox t)
  set Q' : Fin (r + r) → Ol p := Fin.append (fun t => 1 + (p : Ol p) ^ k * oz t) (fun t => 1 + (p : Ol p) ^ k * oz t)
  have hP' : ∀ l, algebraMap (Ol p) (Ql p) (P' l) = Fin.append (fun t => e t x) (fun t => e t x) l := by
    intro l
    refine Fin.addCases (fun t => ?_) (fun t => ?_) l <;> simp only [P', Fin.append_left, Fin.append_right] <;>
      simp only [map_add, map_mul, map_pow, map_natCast, map_one] <;> simp only [hc] <;> linear_combination -(hox t)
  have hQ' : ∀ l, algebraMap (Ol p) (Ql p) (Q' l) = Fin.append (fun t => e t z) (fun t => e t z) l := by
    intro l
    refine Fin.addCases (fun t => ?_) (fun t => ?_) l <;> simp only [Q', Fin.append_left, Fin.append_right] <;>
      simp only [map_add, map_mul, map_pow, map_natCast, map_one] <;> simp only [hc] <;> linear_combination -(hoz t)
  set PP : Fin δ → Ol p := fun i => ∏ l, ∏ t, if topBlockIndex r l (eqU.symm i l t) then 1 else P' l
  set QQ : Fin δ → Ol p := fun i => ∏ l, ∏ t, if topBlockIndex r l (eqU.symm i l t) then 1 else Q' l
  have hD : ∀ i, algebraMap (Ol p) (Ql p) (V dd i i) * algebraMap (Ol p) (Ql p) (PP i) =
      (∏ l, ∏ t : Fin (Fin.append a b l), Fin.append (fun t => e t x) (fun t => e t z⁻¹) l) *
        algebraMap (Ol p) (Ql p) (QQ i) := by
    intro i
    rw [ent eqU hV, tensorPowerRep_eq_tprod, TensorIndexCount.tprod_diag (tensorFactor_blockScalar_offDiag e _ x z hg), if_pos rfl]
    simp only [PP, QQ, map_prod, apply_ite (algebraMap (Ol p) (Ql p)), map_one, hP', hQ']
    exact TensorIndexCount.diag_rel _ _ _ _ (tensorFactor_blockScalar_diag e _ x z hg) (tensorFactor_blockScalar_diag_mul e _ x z hg) _
  have key : V dd i i * PP i * QQ j = V dd j j * PP j * QQ i := by
    apply inj'
    simp only [map_mul]
    linear_combination (algebraMap (Ol p) (Ql p) (QQ j)) * hD i - (algebraMap (Ol p) (Ql p) (QQ i)) * hD j
  have hPm : ∀ l, algebraMap (Ol p) (quotientByPow (Ol p) p k) (P' l) = 1 + p := by
    intro l
    refine Fin.addCases (fun t => ?_) (fun t => ?_) l <;> simp only [P', Fin.append_left, Fin.append_right] <;>
      simp only [map_add, map_mul, pk0, zero_mul, add_zero, map_one, map_natCast]
  have hQm : ∀ l, algebraMap (Ol p) (quotientByPow (Ol p) p k) (Q' l) = 1 := by
    intro l
    refine Fin.addCases (fun t => ?_) (fun t => ?_) l <;> simp only [Q', Fin.append_left, Fin.append_right] <;>
      simp only [map_add, map_mul, pk0, zero_mul, add_zero, map_one]
  have hPP : ∀ i, algebraMap (Ol p) (quotientByPow (Ol p) p k) (PP i) = (1 + (p : quotientByPow (Ol p) p k)) ^ mc eqU i := by
    intro i
    simp only [PP, map_prod, apply_ite (algebraMap (Ol p) (quotientByPow (Ol p) p k)), map_one, hPm]
    exact TensorIndexCount.prod_ite_pow _ _ _ _
  have hQQ : ∀ i, algebraMap (Ol p) (quotientByPow (Ol p) p k) (QQ i) = 1 := by
    intro i
    simp only [QQ, map_prod, apply_ite (algebraMap (Ol p) (quotientByPow (Ol p) p k)), map_one, hQm, ite_self,
      Finset.prod_const_one]
  have := congrArg (algebraMap (Ol p) (quotientByPow (Ol p) p k)) key
  simpa only [map_mul, hPP, hQQ, mul_one] using this
end TensorPrimePowerVanishing
end WeightedShifting
end
end
section
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (GLq)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUq rationalToAdelicUnitary₂ unitaryLocalComponent siegel)
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace TensorPreimageExistence
open AlgebraicLatticeStatements (TM)
open BlockIndexEntries TensorTopFiltration DiagonalMatrixInverse DiagonalElementRelations TensorDiagonalAction
variable [Rank] {F : CharactersWithLocalConditions.Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] {w : Pl F} {ΓP : Subgroup (UUq F)}
  {r δ : ℕ} {e : Fin r → (Fv F w →+* Ql p)} {a b : Fin r → ℕ} (eqU : TensorPowerIndex r a b ≃ Fin δ)
  {V : ΓP →* Matrix (Fin δ) (Fin δ) (Ol p)}
  (hV : ∀ γ : ΓP, (V γ).map (algebraMap (Ol p) (Ql p)) = (tensorPowerRep w e a b (unitaryLocalComponent w (rationalToAdelicUnitary₂ F γ.1))).reindex eqU eqU)
include hV
theorem isUnit_diag_of_blockScalar (dd : ΓP) (x z : Fv F w)
    (hg : ∀ i i', (unitaryLocalComponent w (rationalToAdelicUnitary₂ F dd.1)).val i i' = if i = i' then (if i.val < Rank.r then x else z) else 0)
    (i : Fin δ) : IsUnit (V dd i i) := by
  have h : (V dd * V dd⁻¹) i i = 1 := by rw [← map_mul, mul_inv_cancel, map_one, Matrix.one_apply_eq]
  rw [Matrix.mul_apply, Finset.sum_eq_single i] at h
  · exact ⟨⟨_, _, h, by rw [mul_comm]; exact h⟩, rfl⟩
  · intro j _ hj; rw [g3 eqU hV dd x z hg i j (Ne.symm hj), zero_mul]
  · simp
theorem hv2 {ΓM : Type} [Group ΓM] (hP : ΓP ≤ siegel F) (π : ΓP →* ΓM) (f : ΓM →* GLq F Rank.r)
    (prq : siegel F →* GLq F Rank.r) (hp : IsSiegelProjection prq) (hπ : ∀ γ, f (π γ) = prq ⟨γ.1, hP γ.2⟩) (γ : ΓP) (hγ : π γ = 1)
    (i j : Fin δ) (he : mc eqU i = mc eqU j) : V γ i j = if i = j then 1 else 0 := by
  have h1 : prq ⟨γ.1, hP γ.2⟩ = 1 := by rw [← hπ, hγ, map_one]
  refine g2 eqU hV hP γ (fun i j => ?_) (fun i j => ?_) i j he
  · have := hp ⟨γ.1, hP γ.2⟩ i j
    rw [h1] at this
    exact this.symm
  · have := hp ⟨γ.1, hP γ.2⟩⁻¹ i j
    rw [map_inv, h1, inv_one] at this
    exact this.symm
omit hV in
theorem fpI (φ : Fin (r + r) → Fin Rank.r → Fin (2 * Rank.r)) (hφ : ∀ l, Function.Injective (φ l)) :
    Function.Injective (fun K : TM r a b => eqU (fun l t => φ l (K l t))) := fun K K' h =>
  funext fun l => funext fun t => hφ l (congrFun (congrFun (eqU.injective h) l) t)
omit hV in
theorem mc0 (K : TM r a b) : mc eqU (eqU (fun l t => extremeIndexEmbedding r l (K l t))) = 0 := by
  unfold mc; rw [Equiv.symm_apply_apply]; exact TensorIndexCount.cnt_zero _ _ _ (topBlockIndex_extremeIndexEmbedding r) K
omit hV in
theorem mcS (K : TM r a b) : mc eqU (eqU (fun l t => phM r l (K l t))) = ∑ i, (a i + b i) := by
  unfold mc; rw [Equiv.symm_apply_apply, TensorIndexCount.cnt_top _ _ _ (not_topBlockIndex_oppositeEmbedding r) K, TensorIndexCount.sum_append]
omit hV in
theorem mc_le (i : Fin δ) : mc eqU i ≤ ∑ i, (a i + b i) := by
  unfold mc; rw [← TensorIndexCount.sum_append]; exact TensorIndexCount.cnt_le_sum _ _ _
omit hV in
theorem exists_eq_extremeIndex_of_eq_zero (i : Fin δ) (h : mc eqU i = 0) : ∃ K : TM r a b, i = eqU (fun l t => extremeIndexEmbedding r l (K l t)) := by
  obtain ⟨K, hK⟩ := TensorIndexCount.ex_pre (extremeIndexEmbedding r) (exists_extremeIndexEmbedding_eq r) (TensorIndexCount.all_top h)
  exact ⟨K, eqU.symm_apply_eq.1 hK⟩
omit hV in
theorem preS (i : Fin δ) (h : ∑ i, (a i + b i) ≤ mc eqU i) : ∃ K : TM r a b, i = eqU (fun l t => phM r l (K l t)) := by
  obtain ⟨K, hK⟩ := TensorIndexCount.ex_pre (phM r) (exists_oppositeEmbedding_eq r) (TensorIndexCount.not_top_of_sum_le_count (by rw [TensorIndexCount.sum_append]; exact h))
  exact ⟨K, eqU.symm_apply_eq.1 hK⟩
omit hV in
theorem nonempty_of_tensorPowerIndex (I : TensorPowerIndex r a b) : Nonempty (TM r a b) :=
  ⟨fun l t => ⟨0, by have := (I l t).2; omega⟩⟩
end TensorPreimageExistence
end WeightedShifting
end
end
section
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (GLq)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUq rationalToAdelicUnitary₂ unitaryLocalComponent siegel)
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace PositiveSignTensor
open AlgebraicLatticeStatements (TM leviTensorRep)
open BlockIndexEntries TensorTopFiltration DiagonalMatrixInverse DiagonalElementRelations TensorDiagonalAction TensorPrimePowerVanishing TensorPreimageExistence
theorem plus [Rank] {F : CharactersWithLocalConditions.Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (k : ℕ) {w : Pl F}
    {ΓP : Subgroup (UUq F)} (hP : ΓP ≤ siegel F) {ΓM : Subgroup (GLq F Rank.r)} (π : ΓP →* ΓM)
    (prq : siegel F →* GLq F Rank.r) (dd : ΓP) (uI : Ol p) {r δ dM : ℕ} (τ : Fin r → (F →+* ℂ))
    (e : Fin r → (Fv F w →+* Ql p)) (a b : Fin r → ℕ) (eqU : TensorPowerIndex r a b ≃ Fin δ) (eqM : TM r a b ≃ Fin dM)
    (V : ΓP →* Matrix (Fin δ) (Fin δ) (Ol p)) (hp : IsSiegelProjection prq) (hπ : ∀ γ, (π γ).1 = prq ⟨γ.1, hP γ.2⟩)
    (huI : uI * (1 + (p : Ol p)) = 1) (he : ∀ i, IsContinuousExtensionToCompletion ι (τ i) w (e i)) (x z : Fv F w)
    (hg : ∀ i i', (unitaryLocalComponent w (rationalToAdelicUnitary₂ F dd.1)).val i i' = if i = i' then (if i.val < Rank.r then x else z) else 0)
    (hxz : ∀ i, (∃ o : Ol p, e i x - (1 + p) = (p : Ql p) ^ k * o) ∧ ∃ o : Ol p, e i z - 1 = (p : Ql p) ^ k * o)
    (hV : ∀ γ : ΓP, (V γ).map (algebraMap (Ol p) (Ql p)) = (tensorPowerRep w e a b (unitaryLocalComponent w (rationalToAdelicUnitary₂ F γ.1))).reindex eqU eqU)
    (WM : ΓM →* Matrix (Fin dM) (Fin dM) (Ol p))
    (hWM : ∀ γ : ΓM, (WM γ).map (algebraMap (Ol p) (Ql p)) = (leviTensorRep ι τ a b γ.1).reindex eqM eqM) :
    ∃ (ι₀ : Matrix (Fin δ) (Fin dM) (Ol p)) (e₀ : (Ol p)ˣ) (Fl : ℕ → Submodule (Ol p) (Fin δ → quotientByPow (Ol p) p k)),
      (∀ γ, V γ * ι₀ = ι₀ * WM (π γ)) ∧ (∃ σ : Matrix (Fin dM) (Fin δ) (Ol p), σ * ι₀ = 1) ∧ V dd * ι₀ = (e₀ : Ol p) • ι₀ ∧
      IsStableFiltrationModPrimePow π p k V dd Fl (fun c => e₀ * uI ^ c) ∧
      (∀ v, v ∈ Fl 0 ↔ ∃ v', v = ι₀.map (algebraMap (Ol p) (quotientByPow (Ol p) p k)) *ᵥ v') ∧ Fl (∑ i, (a i + b i)) = ⊤ := by
  set f' : Fin dM → Fin δ := fun k => eqU (fun l t => extremeIndexEmbedding r l (eqM.symm k l t)) with hf'
  have f'I : Function.Injective f' := (fpI eqU (extremeIndexEmbedding r) (extremeIndexEmbedding_injective r)).comp eqM.symm.injective
  have f'0 : ∀ k, mc eqU (f' k) = 0 := fun k => mc0 eqU _
  have f'pre : ∀ i, mc eqU i = 0 → ∃ k, i = f' k := fun i h => by
    obtain ⟨K, hK⟩ := exists_eq_extremeIndex_of_eq_zero eqU i h
    exact ⟨eqM K, by simp [hf', hK]⟩
  have hu := isUnit_diag_of_blockScalar eqU hV dd x z hg
  let e₀ : (Ol p)ˣ := if h : ∃ i, mc eqU i = 0 then (hu h.choose).unit else 1
  have he₀ : ∀ i, mc eqU i = 0 → (e₀ : Ol p) = V dd i i := by
    intro i hi
    have h : ∃ i, mc eqU i = 0 := ⟨i, hi⟩
    simp only [e₀, dif_pos h, IsUnit.unit_spec]
    exact g4 eqU hV dd x z hg _ _ (fun l t => iff_of_true (TensorIndexCount.all_top h.choose_spec l t) (TensorIndexCount.all_top hi l t))
  have hWMe : ∀ g k1 k2, algebraMap (Ol p) (Ql p) (WM g k1 k2) = leviTensorRep ι τ a b g.1 (eqM.symm k1) (eqM.symm k2) := by
    intro g k1 k2
    have := congrFun (congrFun (hWM g) k1) k2
    simpa [Matrix.reindex_apply] using this
  have hρu : (1 + (p : quotientByPow (Ol p) p k)) * algebraMap (Ol p) (quotientByPow (Ol p) p k) uI = 1 := by
    have := congrArg (algebraMap (Ol p) (quotientByPow (Ol p) p k)) huI
    rw [map_mul, map_one, map_add, map_one, map_natCast] at this
    rw [mul_comm]; exact this
  refine ⟨SelectionMatrixOfMap.sel f', e₀, fun c => SupportWeightFiltration.supp (fun i => c < mc eqU i + 0), ?_,
    ⟨(SelectionMatrixOfMap.sel f')ᵀ, SelectionMatrixOfMap.sel_transpose_mul_sel f' f'I⟩, ?_, ?_, ?_, ?_⟩
  · intro γ
    ext i k
    by_cases hi : ∃ k', i = f' k'
    · obtain ⟨k', rfl⟩ := hi
      rw [SelectionMatrixOfMap.mul_sel_apply, SelectionMatrixOfMap.sel_mul_apply f' f'I]
      suffices hs : algebraMap (Ol p) (Ql p) (V γ (f' k') (f' k)) = algebraMap (Ol p) (Ql p) (WM (π γ) k' k) by
        rw [inj' hs]
      rw [ent eqU hV, hWMe]
      simp only [hf', Equiv.symm_apply_apply]
      rw [hπ]
      exact tensorWeight_plus_eq w e ι τ he prq hp γ.1 (hP γ.2) a b _ _
    · push_neg at hi
      rw [SelectionMatrixOfMap.mul_sel_apply, SelectionMatrixOfMap.sel_mul_apply_eq_zero f' _ i hi]
      suffices hs : V γ i (f' k) = 0 by rw [hs]
      by_contra hz
      have := g1 eqU hV hP γ i (f' k) hz
      rw [f'0] at this
      obtain ⟨k', hk'⟩ := f'pre i (by omega)
      exact hi k' hk'
  · refine Matrix.ext fun i k => ?_
    rw [SelectionMatrixOfMap.mul_sel_apply, Matrix.smul_apply]
    by_cases h : i = f' k
    · subst h
      simp [SelectionMatrixOfMap.sel, he₀ _ (f'0 k)]
    · simp [SelectionMatrixOfMap.sel, h, g3 eqU hV dd x z hg i (f' k) h]
  · refine SupportWeightFiltration.weightFiltration_of_triangular π V dd _ (mc eqU) 0 (g1 eqU hV hP)
      (hv2 eqU hV hP π ΓM.subtype prq hp hπ) (g3 eqU hV dd x z hg) (fun i => ?_)
    obtain ⟨K⟩ := nonempty_of_tensorPowerIndex (eqU.symm i)
    have h5 := g5 eqU hV k dd x z hg hxz i (f' (eqM K))
    rw [f'0, pow_zero, mul_one, ← he₀ _ (f'0 _)] at h5
    calc algebraMap (Ol p) (quotientByPow (Ol p) p k) (V dd i i)
        = algebraMap (Ol p) (quotientByPow (Ol p) p k) (V dd i i) *
            ((1 + (p : quotientByPow (Ol p) p k)) * algebraMap (Ol p) (quotientByPow (Ol p) p k) uI) ^ mc eqU i := by
          rw [hρu, one_pow, mul_one]
      _ = (algebraMap (Ol p) (quotientByPow (Ol p) p k) (V dd i i) * (1 + (p : quotientByPow (Ol p) p k)) ^ mc eqU i) *
            algebraMap (Ol p) (quotientByPow (Ol p) p k) uI ^ mc eqU i := by rw [mul_pow, ← mul_assoc]
      _ = _ := by rw [h5]; simp [map_mul, map_pow]
  · intro v
    constructor
    · intro hv
      refine ⟨fun k => v (f' k), funext fun i => ?_⟩
      by_cases hi : ∃ k', i = f' k'
      · obtain ⟨k', rfl⟩ := hi
        rw [SelectionMatrixOfMap.sel_map_mulVec_apply _ (map_zero _) (map_one _) f' f'I]
      · push_neg at hi
        rw [SelectionMatrixOfMap.map_sel_mulVec_apply_eq_zero _ (map_zero _) f' _ i hi]
        apply hv
        by_contra h0
        obtain ⟨k', hk'⟩ := f'pre i (by omega)
        exact hi k' hk'
    · rintro ⟨v', rfl⟩ i hi
      apply SelectionMatrixOfMap.map_sel_mulVec_apply_eq_zero _ (map_zero _)
      intro k' h
      rw [h, f'0] at hi
      omega
  · exact eq_top_iff.2 fun v _ i hi => absurd hi (by have := mc_le eqU i; omega)
end PositiveSignTensor
end WeightedShifting
end
end
section
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (GLq)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUq rationalToAdelicUnitary₂ unitaryLocalComponent siegel)
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace NegativeSignTensor
open AlgebraicLatticeStatements (TM leviTensorRep)
open BlockIndexEntries TensorTopFiltration DiagonalMatrixInverse DiagonalElementRelations TensorDiagonalAction TensorPrimePowerVanishing TensorPreimageExistence
theorem minus [Rank] {F : CharactersWithLocalConditions.Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (k : ℕ) {w : Pl F}
    {ΓP : Subgroup (UUq F)} (hP : ΓP ≤ siegel F) {ΓM : Subgroup (GLq F Rank.r)} (π : ΓP →* ΓM)
    (prq : siegel F →* GLq F Rank.r) (dd : ΓP) (uI : Ol p) {r δ dM : ℕ} (τ : Fin r → (F →+* ℂ))
    (e : Fin r → (Fv F w →+* Ql p)) (a b : Fin r → ℕ) (eqU : TensorPowerIndex r a b ≃ Fin δ) (eqM : TM r a b ≃ Fin dM)
    (V : ΓP →* Matrix (Fin δ) (Fin δ) (Ol p)) (hp : IsSiegelProjection prq) (hπ : ∀ γ, (π γ).1 = prq ⟨γ.1, hP γ.2⟩)
    (huI : uI * (1 + (p : Ol p)) = 1) (he : ∀ i, IsContinuousExtensionToCompletion ι (τ i) w (e i)) (x z : Fv F w)
    (hg : ∀ i i', (unitaryLocalComponent w (rationalToAdelicUnitary₂ F dd.1)).val i i' = if i = i' then (if i.val < Rank.r then x else z) else 0)
    (hxz : ∀ i, (∃ o : Ol p, e i x - (1 + p) = (p : Ql p) ^ k * o) ∧ ∃ o : Ol p, e i z - 1 = (p : Ql p) ^ k * o)
    (hV : ∀ γ : ΓP, (V γ).map (algebraMap (Ol p) (Ql p)) = (tensorPowerRep w e a b (unitaryLocalComponent w (rationalToAdelicUnitary₂ F γ.1))).reindex eqU eqU)
    (WM' : ΓM →* Matrix (Fin dM) (Fin dM) (Ol p))
    (hWM : ∀ γ : ΓM, (WM' γ).map (algebraMap (Ol p) (Ql p)) = (leviActionExtremeQuotient ι τ a b γ.1).reindex eqM eqM) :
    ∃ (κ : Matrix (Fin dM) (Fin δ) (Ol p)) (e₀ : (Ol p)ˣ) (Fl : ℕ → Submodule (Ol p) (Fin δ → quotientByPow (Ol p) p k)),
      (∀ γ, κ * V γ = WM' (π γ) * κ) ∧ (∃ σ : Matrix (Fin δ) (Fin dM) (Ol p), κ * σ = 1) ∧ κ * V dd = (e₀ : Ol p) • κ ∧
      IsStableFiltrationModPrimePow π p k V dd Fl (fun c => e₀ * (1 + (p : Ol p)) ^ (∑ i, (a i + b i) + 1 - c)) ∧ Fl 0 = ⊥ ∧
      ∀ v, v ∈ Fl (∑ i, (a i + b i)) ↔ κ.map (algebraMap (Ol p) (quotientByPow (Ol p) p k)) *ᵥ v = 0 := by
  set s := ∑ i, (a i + b i) with hs
  set f' : Fin dM → Fin δ := fun k => eqU (fun l t => phM r l (eqM.symm k l t)) with hf'
  have f'I : Function.Injective f' := (fpI eqU (phM r) (oppositeEmbedding_injective r)).comp eqM.symm.injective
  have f'S : ∀ k, mc eqU (f' k) = s := fun k => mcS eqU _
  have f'pre : ∀ i, s ≤ mc eqU i → ∃ k, i = f' k := fun i h => by
    obtain ⟨K, hK⟩ := preS eqU i h
    exact ⟨eqM K, by simp [hf', hK]⟩
  have hu := isUnit_diag_of_blockScalar eqU hV dd x z hg
  let e₀ : (Ol p)ˣ := if h : ∃ i, mc eqU i = s then (hu h.choose).unit else 1
  have hnt : ∀ i, mc eqU i = s → ∀ l t, ¬ topBlockIndex r l (eqU.symm i l t) := fun i hi =>
    TensorIndexCount.not_top_of_sum_le_count (by rw [TensorIndexCount.sum_append]; exact hi.ge)
  have he₀ : ∀ i, mc eqU i = s → (e₀ : Ol p) = V dd i i := by
    intro i hi
    have h : ∃ i, mc eqU i = s := ⟨i, hi⟩
    simp only [e₀, dif_pos h, IsUnit.unit_spec]
    exact g4 eqU hV dd x z hg _ _ (fun l t => iff_of_false (hnt _ h.choose_spec l t) (hnt i hi l t))
  have hWMe : ∀ g k1 k2, algebraMap (Ol p) (Ql p) (WM' g k1 k2) = leviActionExtremeQuotient ι τ a b g.1 (eqM.symm k1) (eqM.symm k2) := by
    intro g k1 k2
    have := congrFun (congrFun (hWM g) k1) k2
    simpa [Matrix.reindex_apply] using this
  have hρu : (1 + (p : quotientByPow (Ol p) p k)) * algebraMap (Ol p) (quotientByPow (Ol p) p k) uI = 1 := by
    have := congrArg (algebraMap (Ol p) (quotientByPow (Ol p) p k)) huI
    rw [map_mul, map_one, map_add, map_one, map_natCast] at this
    rw [mul_comm]; exact this
  refine ⟨(SelectionMatrixOfMap.sel f')ᵀ, e₀, fun c => SupportWeightFiltration.supp (fun i => c < mc eqU i + 1), ?_,
    ⟨SelectionMatrixOfMap.sel f', SelectionMatrixOfMap.sel_transpose_mul_sel f' f'I⟩, ?_, ?_, ?_, ?_⟩
  · intro γ
    refine Matrix.ext fun k j => ?_
    rw [SelectionMatrixOfMap.squareProjection_mul]
    by_cases hj : ∃ k', j = f' k'
    · obtain ⟨k', rfl⟩ := hj
      rw [SelectionMatrixOfMap.mul_squareProjection f' f'I]
      suffices hs : algebraMap (Ol p) (Ql p) (V γ (f' k) (f' k')) = algebraMap (Ol p) (Ql p) (WM' (π γ) k k') by
        rw [inj' hs]
      rw [ent eqU hV, hWMe]
      simp only [hf', Equiv.symm_apply_apply]
      rw [hπ]
      exact tensorWeight_minus_eq w e ι τ he prq hp γ.1 (hP γ.2) a b _ _
    · push_neg at hj
      rw [SelectionMatrixOfMap.mul_sel_transpose_apply_eq_zero f' _ k j hj]
      suffices hs : V γ (f' k) j = 0 by rw [hs]
      by_contra hz
      have := g1 eqU hV hP γ (f' k) j hz
      rw [f'S] at this
      obtain ⟨k', hk'⟩ := f'pre j this
      exact hj k' hk'
  · refine Matrix.ext fun k j => ?_
    rw [SelectionMatrixOfMap.squareProjection_mul, Matrix.smul_apply]
    by_cases h : j = f' k
    · subst h
      simp [SelectionMatrixOfMap.sel, he₀ _ (f'S k)]
    · simp [SelectionMatrixOfMap.sel, h, g3 eqU hV dd x z hg (f' k) j (Ne.symm h)]
  · refine SupportWeightFiltration.weightFiltration_of_triangular π V dd _ (mc eqU) 1 (g1 eqU hV hP)
      (hv2 eqU hV hP π ΓM.subtype prq hp hπ) (g3 eqU hV dd x z hg) (fun i => ?_)
    obtain ⟨K⟩ := nonempty_of_tensorPowerIndex (eqU.symm i)
    have h5 := g5 eqU hV k dd x z hg hxz i (f' (eqM K))
    rw [f'S, ← he₀ _ (f'S _)] at h5
    have hle : mc eqU i ≤ s := mc_le eqU i
    have hsub : s + 1 - (mc eqU i + 1) = s - mc eqU i := by omega
    have hsp : (1 + (p : quotientByPow (Ol p) p k)) ^ s = (1 + (p : quotientByPow (Ol p) p k)) ^ (s - mc eqU i) *
        (1 + (p : quotientByPow (Ol p) p k)) ^ mc eqU i := by rw [← pow_add, Nat.sub_add_cancel hle]
    calc algebraMap (Ol p) (quotientByPow (Ol p) p k) (V dd i i)
        = algebraMap (Ol p) (quotientByPow (Ol p) p k) (V dd i i) *
            ((1 + (p : quotientByPow (Ol p) p k)) * algebraMap (Ol p) (quotientByPow (Ol p) p k) uI) ^ mc eqU i := by
          rw [hρu, one_pow, mul_one]
      _ = (algebraMap (Ol p) (quotientByPow (Ol p) p k) (V dd i i) * (1 + (p : quotientByPow (Ol p) p k)) ^ mc eqU i) *
            algebraMap (Ol p) (quotientByPow (Ol p) p k) uI ^ mc eqU i := by rw [mul_pow, ← mul_assoc]
      _ = algebraMap (Ol p) (quotientByPow (Ol p) p k) e₀ * (1 + (p : quotientByPow (Ol p) p k)) ^ (s - mc eqU i) *
            ((1 + (p : quotientByPow (Ol p) p k)) * algebraMap (Ol p) (quotientByPow (Ol p) p k) uI) ^ mc eqU i := by
          rw [h5, hsp, mul_pow, ← mul_assoc, ← mul_assoc]
      _ = _ := by
          rw [hρu, one_pow, mul_one, hsub, map_mul, map_pow, map_add, map_one, map_natCast]
  · exact eq_bot_iff.2 fun v hv => (Submodule.mem_bot _).2 (funext fun i => hv i (by omega))
  · intro v
    constructor
    · intro hv
      funext k
      rw [SelectionMatrixOfMap.vec_squareProjection _ (map_zero _) (map_one _) f']
      exact hv _ (by show s < mc eqU (f' k) + 1; rw [f'S]; omega)
    · intro h i hi
      obtain ⟨k', rfl⟩ := f'pre i (by omega)
      have := congrFun h k'
      rwa [SelectionMatrixOfMap.vec_squareProjection _ (map_zero _) (map_one _) f'] at this
end NegativeSignTensor
end WeightedShifting
end
end
section
set_option linter.unusedVariables false
namespace WeightedShifting
theorem vTens_holds : TensorLatticeExtremeSubAndQuotient := by
  intro _ F _ _ p _ ι k w ΓP hP ΓM π prq dd uI r δ dM τ e a b eqU eqM V hw hp hπ huI hK he hdd hV
  obtain ⟨x, z, hg, hxz⟩ := hdd
  exact ⟨fun WM hWM => PositiveSignTensor.plus ι k hP π prq dd uI τ e a b eqU eqM V hp hπ huI he x z hg hxz hV WM hWM,
    fun WM' hWM' => NegativeSignTensor.minus ι k hP π prq dd uI τ e a b eqU eqM V hp hπ huI he x z hg hxz hV WM' hWM'⟩
end WeightedShifting
end
section
set_option linter.unusedVariables false
namespace WeightedShifting
theorem cupInjT_main : CupInjT := cupInjT_of topDegreeLerayHirsch_holds monoPerm_holds determinantCochainIsCocycle_holds₂
theorem cupInjL_main : CupInjL := cupInjL_of topDegreeLerayHirsch_holds monoPerm_holds determinantCochainIsCocycle_holds₂
theorem decTensZ_main : DecTensZ := decTensZ_of (AlgebraicDecompositionProof.decAlg_holds AutomorphicCohomology.polDec_holds)
theorem siegDatW_main  : SiegDatW :=
  siegDatW_holds' siegelLeviQuotientNormal_holds (siegelCrossedHomomorphism_holds (siegelUnipotentCrossedHom_holds (lBasW_holds) (lIntW_holds) IntegralDuality.chineseRemainderElementExists_of (smulW_holds) (trivW_holds) (vanW_holds) (IntegralDuality.rkW_of) (IntegralDuality.tW_of)))
theorem interiorAllDegreesAnyWeight_van (hV : ∀ [IwahoriModel.Rank], UnitaryVanishing.Van)  : ∀ n, 0 < n → InteriorAllDegreesAnyWeight n :=
  interiorAllDegreesAnyWeight_of
    (tensorLatticeShiftingUntwisted_of
      (genericWeightedShifting_of (interiorDegreeShiftSubmodule_of (interiorDegreeShiftWeighted_of (bocksteinFreeCoefficients_holds IntegralDuality.intN2) resSec_holds IntegralDuality.intN1) (alphaInj_of semilinearLongExactAnnihilation_holds wtKill_holds) cupInjL_main (cmpV_of cmp_proved) resSec_holds altCoh_holds IntegralDuality.intN1 IntegralDuality.intN3)
        (InteriorDegreeShiftingAssembly.interiorDegreeShiftQuotient_of_parts (WeightedDegreeShiftingGeneral.interiorDegreeShiftAnyMultiplier_of (bocksteinFreeCoefficients_holds IntegralDuality.intN2) resSec_holds IntegralDuality.intN1) resSec_holds
          (InteriorDegreeShiftingAssembly.degreeShiftQuotientAlphaMap_of_topLift_cup_altCoh (topLift_holds) (CupAlphaConclusion.cupAlpha_of (cmpV_of cmp_proved) IntegralDuality.intN1 IntegralDuality.intN3 cupInjT_main altCoh_holds) altCoh_holds))
        (siegDatW_main ) (vTens_holds) (AutomorphicCohomology.detA_holds) (fun [IwahoriModel.Rank] => (AutomorphicCohomology.lifts_of_van hV).2.1) hsG_holds)
      (AutomorphicCohomology.tensEx_holds) decTensZ_main (fun [IwahoriModel.Rank] => (AutomorphicCohomology.lifts_of_van hV).2.2.2.2.2) actExU_holds (satUg_holds satakeSiegelGenerator_holds) siegelProjectionExists_holds
      UnitaryTraceFormula.Top.galW)
    (normDetTwistedWeightLattice_of_cx AutomorphicCohomology.tensorLatticeShifting_cx_holds) (geometricDatumIntermediateLevel_holds IntegralDuality.generalLinear_geometricData IntegralDuality.pullS IntegralDuality.partGL IntegralDuality.congruenceTorsionFree_holds₂) IntegralDuality.finTop_holds IntegralDuality.intN1 IntegralDuality.weightLatticeExists_holds
theorem hGx_van (hV : ∀ [IwahoriModel.Rank], UnitaryVanishing.Van)  : ∀ n, 0 < n → HGx n :=
  hGx_of (interiorAllDegreesAnyWeight_van hV ) IntegralDuality.bdK nilI_holds flagStd_holds piKill_holds (wCont_holds)
theorem interior_of_vanishing (hV : ∀ [IwahoriModel.Rank], UnitaryVanishing.Van)  : ∀ s n, 0 < n → NonPolarizableAndCovers.J.InteriorClassesShiftFamilies s n :=
  interior_of_interiorAllDegreesAnyWeight (interiorAllDegreesAnyWeight_van hV ) NonPolarizableAndCovers.J.standardOrderParahorics_holds
end WeightedShifting
end
