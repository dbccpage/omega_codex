import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Semisimple.StableSubspaces
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Polarisations.InducedIrreducible
import Gln.Reciprocity.RegularWeight.Statements.EndStatements.MonodromyCorollaries
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.Comparison.SemistablePeriodRing
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Oddness.DeterminantSign
section
open scoped Matrix Kronecker
open Matrix DworkFamily.St
noncomputable section
namespace RegularReciprocity.RankTwoMatrixIdentities
variable {p : ℕ} [Fact p.Prime]

def jm : Matrix (Fin 2) (Fin 2) (Ql p) := !![0, 1; -1, 0]
def quarterTurnMatrix : Matrix (Fin 2) (Fin 2) (Ql p) := !![0, -1; 1, 0]

theorem jm_mul_quarterTurnMatrix : (jm : Matrix (Fin 2) (Fin 2) (Ql p)) * quarterTurnMatrix = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [jm, quarterTurnMatrix, Matrix.mul_apply, Fin.sum_univ_two]
theorem quarterTurnMatrix_mul_jm : (quarterTurnMatrix : Matrix (Fin 2) (Fin 2) (Ql p)) * jm = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [jm, quarterTurnMatrix, Matrix.mul_apply, Fin.sum_univ_two]

theorem det_smul_inv_transpose (M : Matrix (Fin 2) (Fin 2) (Ql p)) (h : M.det ≠ 0) : M.det • (M⁻¹)ᵀ = jm * M * quarterTurnMatrix := by
  rw [Matrix.inv_def, Matrix.adjugate_fin_two, Ring.inverse_eq_inv']
  ext i j; fin_cases i <;> fin_cases j <;> simp [jm, quarterTurnMatrix, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct] <;> field_simp

theorem transpose_mul_symplectic_mul_eq_det_smul (M : Matrix (Fin 2) (Fin 2) (Ql p)) : Mᵀ * jm * M = M.det • jm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [jm, Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two] <;> ring
theorem mul_jm_mul_transpose (M : Matrix (Fin 2) (Fin 2) (Ql p)) : M * jm * Mᵀ = M.det • jm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [jm, Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two] <;> ring

def av : Matrix (Fin 1) (Fin (2 * 2)) (Ql p) := fun _ k => jm (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
def bv : Matrix (Fin (2 * 2)) (Fin 1) (Ql p) := fun k _ => 2⁻¹ * jm (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2

theorem av_mul_kr_eq_det_smul (A : GL (Fin 2) (Ql p)) : (av * StableSubspaceTransfer.kr A A : Matrix (Fin 1) (Fin (2 * 2)) (Ql p)) = A.val.det • av := by
  refine Matrix.ext fun i k => ?_
  obtain ⟨⟨c, d⟩, rfl⟩ := finProdFinEquiv.surjective k
  erw [Matrix.mul_apply]; rw [← finProdFinEquiv.sum_comp]
  simp only [av, StableSubspaceTransfer.kr, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul]
  fin_cases c <;> fin_cases d <;> simp [jm, Matrix.det_fin_two] <;> ring

theorem kr_mul_bv_eq_det_smul (A : GL (Fin 2) (Ql p)) : (StableSubspaceTransfer.kr A A * bv : Matrix (Fin (2 * 2)) (Fin 1) (Ql p)) = A.val.det • bv := by
  refine Matrix.ext fun k i => ?_
  obtain ⟨⟨c, d⟩, rfl⟩ := finProdFinEquiv.surjective k
  erw [Matrix.mul_apply]; rw [← finProdFinEquiv.sum_comp]
  simp only [bv, StableSubspaceTransfer.kr, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul]
  fin_cases c <;> fin_cases d <;> simp [jm, Matrix.det_fin_two] <;> ring

theorem av_mul_bv : (av (p := p) * bv : Matrix (Fin 1) (Fin 1) (Ql p)) = 1 := by
  refine Matrix.ext fun i k => ?_
  erw [Matrix.mul_apply]; rw [← finProdFinEquiv.sum_comp]
  simp only [av, bv, Equiv.symm_apply_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  obtain rfl := Subsingleton.elim i k
  simp [jm]
  norm_num

end RegularReciprocity.RankTwoMatrixIdentities
end
end
section
open scoped NumberField Classical
open NumberField DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity
namespace RankTwoMatrixIdentities
open St

def PureTwo : Prop := ∀ (k : Kind) (p : ℕ) [Fact p.Prime] (F : Fld) [NumberField F] (ι : Ql p ≃+* ℂ)
  (μ : (Qb →+* Ql p) → Multiset ℤ) (ρ : Rep p 2), IsTotallyReal F → RegGeom k F μ ρ → IsPureWeight ι μ

theorem realCyc_tr (p : ℕ) [Fact p.Prime] (F : Fld) [NumberField F] (hT : IsTotallyReal F) : RealCyc p F := by
  intro c hc
  have hg := QuadraticExtensionGalois.gal_of_real (k := F) ⟨inferInstance, hT⟩ hc
  refine ⟨1, ?_, fun x hx => ?_⟩
  · have h1 : (1 : AbsGaloisRat).toRingEquiv = 1 := rfl
    simp only [eps, h1, map_one, Units.val_one, PadicInt.coe_one]
  have e : c • x = x := (IntermediateField.mem_fixingSubgroup_iff F c).1 hg x hx
  show x = c • x
  exact e.symm

theorem l4two_of (B : Basic) (hP : PureTwo) (hA : DeterminantSign.AutDet) {k : Kind} (h : FontaineMazurPrimeRank k) : FontaineMazurGL2TotallyReal k := by
  intro p _ F _ ι μ ρ hT hG hI
  have ha := h p 2 F ι μ ρ (Or.inl hT) Nat.prime_two hG hI (hP k p F ι μ ρ hT hG) (realCyc_tr p F hT)
  refine ⟨ha, fun c hc => ?_⟩
  obtain ⟨φ, e, h1, h2, h3⟩ := ha
  obtain ⟨u, hu, hf, hcu⟩ := hA k p F ι μ ρ φ e hT hG h1 h2 h3
  exact DeterminantSign.det_c B inferInstance ⟨inferInstance, hT⟩ hG.rep u hu hf hc (hcu c hc)

end RankTwoMatrixIdentities
end RegularReciprocity
end
end
section
open scoped NumberField Matrix Kronecker
open NumberField Matrix DworkFamily.St
noncomputable section
namespace RegularReciprocity.RankTwoMatrixIdentities
open St

def SummandDeRham : Prop := ∀ (p : ℕ) [Fact p.Prime] (n d : ℕ) (k : Kind) (F : Fld) (μ : HTw p) (ρ : Rep p n) (τ : Rep p d)
  (A : Matrix (Fin d) (Fin n) (PadicAlgClosure p)) (B : Matrix (Fin n) (Fin d) (PadicAlgClosure p)),
  SemistablePeriodInvariants.CutOut (Gal F) ρ τ A B → Geo k F μ ρ → ∃ ν, Geo .dR F ν τ

variable {p : ℕ} [Fact p.Prime]

def detCh (ρ : Rep p 2) : AbsGaloisRat → (Ql p)ˣ := fun g => Matrix.GeneralLinearGroup.det (ρ g)

theorem scal_val {n m : ℕ} (u : (Ql p)ˣ) (M : Matrix (Fin n) (Fin m) (Ql p)) :
    ((Matrix.GeneralLinearGroup.scalar (Fin n) u).val * M : Matrix (Fin n) (Fin m) (Ql p)) = (u : Ql p) • M := by
  rw [Matrix.smul_eq_diagonal_mul]
  rfl

theorem mul_scalar_val_eq_smul {n d : ℕ} (u : (Ql p)ˣ) (M : Matrix (Fin d) (Fin n) (Ql p)) :
    (M * (Matrix.GeneralLinearGroup.scalar (Fin n) u).val : Matrix (Fin d) (Fin n) (Ql p)) = (u : Ql p) • M := by
  rw [Matrix.smul_eq_mul_diagonal]
  rfl

theorem cut_det (F : Fld) (ρ : Rep p 2) :
    SemistablePeriodInvariants.CutOut (Gal F) (fun g => StableSubspaceTransfer.krU (ρ g) (ρ g)) (chRep (detCh ρ)) av bv := by
  refine ⟨av_mul_bv, fun g _ => ?_, fun g _ => ?_⟩
  · show av * StableSubspaceTransfer.kr (ρ g) (ρ g) = (Matrix.GeneralLinearGroup.scalar (Fin 1) (detCh ρ g)).val * av
    exact (av_mul_kr_eq_det_smul _).trans (scal_val (detCh ρ g) av).symm
  · show StableSubspaceTransfer.kr (ρ g) (ρ g) * bv = bv * (Matrix.GeneralLinearGroup.scalar (Fin 1) (detCh ρ g)).val
    exact (kr_mul_bv_eq_det_smul _).trans (mul_scalar_val_eq_smul (detCh ρ g) bv).symm

theorem real_eq (F : Fld) [NumberField F] (hT : IsTotallyReal F) (ι : Ql p ≃+* ℂ) (j j' : Qb →+* Ql p)
    (h : ∀ x, ι (j' x) = star (ι (j x))) : ∀ x ∈ F, j x = j' x := by
  intro x hx
  let ψ : F →+* ℂ := (ι.toRingHom.comp j).comp (algebraMap F Qb)
  have hr := (NumberField.InfinitePlace.isReal_mk_iff (φ := ψ)).1 (IsTotallyReal.isReal _)
  have e := RingHom.congr_fun (NumberField.ComplexEmbedding.isReal_iff.1 hr) ⟨x, hx⟩
  apply ι.injective
  rw [h]
  simpa [ψ] using e.symm

theorem iso_tw (F : Fld) (ρ σ : Rep p 2) (hσ : IsDual (Gal F) ρ σ) : Iso F ρ (twRep (detCh ρ) σ) := by
  refine ⟨⟨jm, quarterTurnMatrix, jm_mul_quarterTurnMatrix, quarterTurnMatrix_mul_jm⟩, fun g hg => Units.ext ?_⟩
  have hd : (ρ g).val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 (ρ g).isUnit).ne_zero
  show (Matrix.GeneralLinearGroup.scalar (Fin 2) (detCh ρ g) * σ g).val = jm * (ρ g).val * quarterTurnMatrix
  rw [Units.val_mul, hσ g hg, scal_val, Matrix.coe_units_inv, ← det_smul_inv_transpose _ hd]
  rfl

theorem pureTwo (H : Hodge) (hC : SummandDeRham) : PureTwo := by
  intro k p _ F _ ι μ ρ hT hG
  have hF : IsFiniteOverRat F := inferInstance
  have hg := (regGeom_iff.1 hG).1
  obtain ⟨ν, hν⟩ := hC p (2 * 2) 1 k F _ _ _ av bv (cut_det F ρ)
    (H.tens p 2 2 k F μ μ ρ ρ (fun g => StableSubspaceTransfer.krU (ρ g) (ρ g)) hF (fun g _ => rfl) hg hg)
  obtain ⟨a, N, hN, hle, hχ⟩ := H.charR p F ν (detCh ρ) ⟨inferInstance, hT⟩ hν
  have hmul : ∀ g ∈ Gal F, ∀ h ∈ Gal F, detCh ρ (g * h) = detCh ρ g * detCh ρ h := fun g hg' h hh => by
    simp only [detCh, hg.rep.1 g hg' h hh, map_mul]
  have hpc := (H.twist p).2 F N a (detCh ρ) hN hle hmul hχ
  obtain ⟨σ, hσ⟩ := (StableSubspaceTransfer.dual_part F ρ hg.rep).1
  have hd := H.dual p 2 k F μ ρ σ hF hσ hg
  have ht := (H.twist p).1 2 k F _ (fun _ => -a) (detCh ρ) σ hF hpc hd
  have hi := H.iso p 2 k F μ ρ _ hF (iso_tw F ρ σ hσ) hg
  obtain ⟨hu1, hu2⟩ := H.uniq p 2 k k F _ _ _ hF hi ht
  refine ⟨-a, fun j j' hjj => ?_⟩
  have e1 : μ j' = μ j := (hu2 j j' (real_eq F hT ι j j' hjj)).symm
  rw [e1]
  conv_lhs => rw [hu1]
  simp only [Multiset.map_map]
  congr 1
  funext m
  simp only [Function.comp]
  ring

end RegularReciprocity.RankTwoMatrixIdentities
end
end
section
open scoped NumberField
open NumberField DworkFamily.St
noncomputable section
namespace RegularReciprocity
namespace RankTwoMatrixIdentities

theorem summandDeRham_holds : SummandDeRham := fun _ _ _ _ _ _ _ _ _ _ _ hc h =>
  SemistablePeriodInvariants.geo_cut (k' := .dR) hc h fun _ _ => trivial

theorem pureTwo_closed : PureTwo := pureTwo hodge summandDeRham_holds

end RankTwoMatrixIdentities

namespace ReciprocityAssembly₂
open St

theorem l4two {k : Kind} (h : St.FontaineMazurPrimeRank k) : St.FontaineMazurGL2TotallyReal k :=
  RankTwoMatrixIdentities.l4two_of basic RankTwoMatrixIdentities.pureTwo_closed (DeterminantSign.autDet_of basic w0Laws w0Calc DeterminantSign.rankTwoDeterminantInput_holds) h

end ReciprocityAssembly₂
end RegularReciprocity

end
end
