import Gln.Reciprocity.RegularWeight.AutomorphicForms.DefiniteUnitary.PolynomialModels
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.AutomorphicForms.ClozelConjugation.TwistedWeights
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DefiniteUnitary.EigenvalueBound
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DefiniteUnitary.DoubleCosetComposition
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DefiniteUnitary.IwahoriEigenvectors
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DefiniteUnitary.LevelFixedVector
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DefiniteUnitary.UniformiserEmbeddings
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DefiniteUnitary.ConjugateSelfDualDescent
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TateSen.SuccessiveApproximation
import Gln.Functoriality.SmallRank.Assembly.SimpleTraceFormula.BaseChangeIdentity
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineBox.DefiniteGroupConstituents
import Gln.Functoriality.SmallRank.GaloisRepresentations.Polarisable.Main
import Gln.Reciprocity.RegularWeight.AutomorphicForms.IwahoriTower.TraceFieldTower
import Gln.Reciprocity.RegularWeight.AutomorphicForms.IwahoriTower.BaseChangeEigenvectors
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.ExactWeights.Statement
import Gln.Reciprocity.RegularWeight.AutomorphicForms.NonPolarizable.ScalarUnitaryEmbedding
import Gln.Reciprocity.RegularWeight.AutomorphicForms.NonPolarizable.RankOneDeRham
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.ExactWeights.AllPlaces
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CongruenceRelation.Main
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableDeformations.IdempotentInvariants
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistablePeriods.MinorsFiltrationOrder
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistablePeriods.IntegralFrobeniusEigenvalues
section
open scoped Matrix Classical
open WeilDeligneTheory (Mat)
open UnitaryBaseChange.UClH
noncomputable section
namespace NonPolarizableAndCovers.SingleFactorModel
variable {n d d' : ℕ}

theorem alg_iso {ξ : GL (Fin n) ℂ →* Mat d ℂ} {ξ' : GL (Fin n) ℂ →* Mat d' ℂ} (T : Matrix (Fin d') (Fin d) ℂ)
    (T' : Matrix (Fin d) (Fin d') ℂ) (e : ∀ g, ξ' g = T * ξ g * T') (h : UnitaryTraceComparison.Wt.Alg ξ) : UnitaryTraceComparison.Wt.Alg ξ' := by
  obtain ⟨N, P, hP⟩ := h
  refine ⟨N, fun i j => ∑ b, ∑ c, MvPolynomial.C (T i c * T' b j) * P c b, fun g i j => ?_⟩
  simp only [e, Matrix.mul_apply, map_sum, map_mul, MvPolynomial.eval_C, ← hP, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem hwD {a : Fin n → ℤ} {ξ ξ' : GL (Fin n) ℂ →* Mat d ℂ} (h : DefiniteUnitaryGroup.IsHighestWeightRep a ξ)
    (e : ∀ g g' : GL (Fin n) ℂ, g'.val = (g⁻¹).valᵀ → ξ' g = ξ g') : DefiniteUnitaryGroup.IsHighestWeightRep (fun j => -a j.rev) ξ' := by
  have hi := h.2.1
  obtain ⟨hA, -, v, hv0, hv⟩ := isHighestWeight_comp_nu h
  have ww : wG n * wG n = 1 := Units.ext W_W
  have e1 : ∀ g, ξ' g = ξ (gT g)⁻¹ := fun g => e g _ rfl
  have e2 : ∀ g, ξ' g = ξ (wG n) * (ξ.comp (nu n)) g * ξ (wG n) := fun g => by
    rw [e1, MonoidHom.comp_apply, ← map_mul, ← map_mul, nu_def, wG_inv_eq_self]
    congr 1
    calc (gT g)⁻¹ = (wG n * wG n) * (gT g)⁻¹ * (wG n * wG n) := by rw [ww]; simp
      _ = _ := by simp only [mul_assoc]
  have xw : ξ (wG n) * ξ (wG n) = 1 := by rw [← map_mul, ww, map_one]
  refine ⟨alg_iso _ _ e2 hA, ⟨hi.1, fun U hU => hi.2 U fun g y hy => ?_⟩, ξ (wG n) *ᵥ v, fun h0 => hv0 ?_, fun b hb => ?_⟩
  · have := hU (gT g⁻¹) y hy
    rwa [e1, glTranspose_glTranspose₂, inv_inv] at this
  · have := congrArg (fun y => ξ (wG n) *ᵥ y) h0
    simpa [Matrix.mulVec_mulVec, xw] using this
  · rw [e2, Matrix.mulVec_mulVec, mul_assoc, xw, mul_one, ← Matrix.mulVec_mulVec, hv b hb, Matrix.mulVec_smul]

theorem ww : wG n * wG n = 1 := Units.ext W_W

def cjW (g : GL (Fin n) ℂ) : GL (Fin n) ℂ := wG n * g * wG n

theorem revConj_val (g : GL (Fin n) ℂ) (i j : Fin n) : (cjW g).val i j = g.val i.rev j.rev := by
  have : (cjW g).val = W n * g.val * W n := rfl
  rw [this, mul_W, W_mul]

theorem revConj_mul_longestElement (g : GL (Fin n) ℂ) : cjW g * wG n = wG n * g := by
  rw [cjW, mul_assoc, ww, mul_one]

theorem longestElement_mul_revConj (g : GL (Fin n) ℂ) : wG n * cjW g = g * wG n := by
  rw [cjW, ← mul_assoc, ← mul_assoc, ww, one_mul]

theorem lowerUnipotentGL_val (x : Low n → ℂ) : (nbG x).val = lowerUnipotentMatrix x := rfl

theorem lowerUnipotentGL_apply_of_lt (x : Low n → ℂ) {i j : Fin n} (h : i < j) : (nbG x).val i j = 0 := by
  simp [lowerUnipotentGL_val, lowerUnipotentMatrix, not_lt_of_gt h, h.ne]

theorem lowerUnipotentGL_diag (x : Low n → ℂ) (i : Fin n) : (nbG x).val i i = 1 := by
  simp [lowerUnipotentGL_val, lowerUnipotentMatrix]

theorem exists_eq_lowerUnipotentGL (L : GL (Fin n) ℂ) (h1 : ∀ i j, i < j → L.val i j = 0) (h2 : ∀ i, L.val i i = 1) :
    ∃ x, L = nbG x := by
  refine ⟨fun q => L.val q.1.1 q.1.2, ?_⟩
  ext i j
  rcases lt_trichotomy i j with h | h | h
  · rw [lowerUnipotentGL_apply_of_lt _ h, h1 _ _ h]
  · subst h; rw [lowerUnipotentGL_diag, h2]
  · simp [lowerUnipotentGL_val, lowerUnipotentMatrix, h]

theorem cell (g : GL (Fin n) ℂ) (h : Gd g.val) : ∃ x, ∃ b : GL (Fin n) ℂ, b.val.BlockTriangular id ∧ g = nbG x * b := by
  obtain ⟨L, h1, h2, h3⟩ := ex_L g h
  obtain ⟨t1, t2⟩ := tri_inv (gT L) fun i j hij => h1 _ _ hij
  obtain ⟨x, hx⟩ := exists_eq_lowerUnipotentGL L⁻¹ (fun i j hij => t1 hij) fun i => by
    have := t2 i
    rw [glTranspose_val₂, Matrix.transpose_apply, h2, inv_one] at this
    exact this
  exact ⟨x, L * g, h3, by rw [← hx]; simp⟩

def dgG (b : GL (Fin n) ℂ) (hb : b.val.BlockTriangular id) : GL (Fin n) ℂ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.diagonal fun i => b.val i i) (by
    rw [Matrix.det_diagonal, ← Matrix.det_of_isUpperTriangular hb]
    exact (isUnit_iff_ne_zero.1 ((Matrix.isUnit_iff_isUnit_det _).1 b.isUnit)))

theorem diagonalPartGL_val (b : GL (Fin n) ℂ) (hb) : (dgG b hb).val = Matrix.diagonal fun i => b.val i i := rfl

theorem diagonalPartGL_apply_of_ne (b : GL (Fin n) ℂ) (hb) {i j : Fin n} (h : i ≠ j) : (dgG b hb).val i j = 0 := by
  rw [diagonalPartGL_val, Matrix.diagonal_apply_ne _ h]

theorem borel₂ (b : GL (Fin n) ℂ) (hb : b.val.BlockTriangular id) : ∃ x, b = dgG b hb * cjW (nbG x) := by
  have hd : ∀ i, b.val i i ≠ 0 := fun i h => by
    have := (isUnit_iff_ne_zero.1 ((Matrix.isUnit_iff_isUnit_det _).1 b.isUnit))
    rw [Matrix.det_of_isUpperTriangular hb] at this
    exact this (Finset.prod_eq_zero (Finset.mem_univ i) h)
  refine ⟨fun q => (b.val q.1.1.rev q.1.1.rev)⁻¹ * b.val q.1.1.rev q.1.2.rev, ?_⟩
  ext i j
  rw [Units.val_mul, diagonalPartGL_val, Matrix.diagonal_mul, revConj_val]
  rcases lt_trichotomy i j with h | h | h
  · simp [lowerUnipotentGL_val, lowerUnipotentMatrix, h, hd]
  · subst h; rw [lowerUnipotentGL_diag, mul_one]
  · rw [lowerUnipotentGL_apply_of_lt _ (Fin.rev_lt_rev.2 h), mul_zero, hb h]

theorem exists_weight_covector_lowerTriangular {a : Fin n → ℤ} {ξ : GL (Fin n) ℂ →* Mat d ℂ} (h : DefiniteUnitaryGroup.IsHighestWeightRep a ξ) :
    ∃ w v : Fin d → ℂ, w ⬝ᵥ v = 1 ∧
      (∀ b : GL (Fin n) ℂ, b.val.BlockTriangular id → ξ b *ᵥ v = (∏ i, b.val i i ^ a i) • v) ∧
      ∀ L : GL (Fin n) ℂ, (∀ i j, i < j → L.val i j = 0) → w ᵥ* ξ L = (∏ i, L.val i i ^ a i) • w := by
  obtain ⟨c, -, -, -, w, hw0, hw⟩ := UnitaryTraceComparison.Wt.Alg.hw (transposeRep_algebraic h.1) (transposeRep_irreducible h.2.1)
  obtain ⟨hA, hi, v, hv0, hv⟩ := h
  have hw1 : ∀ L : GL (Fin n) ℂ, (∀ i j, i < j → L.val i j = 0) → w ᵥ* ξ L = (∏ i, L.val i i ^ c i) • w := fun L h1 => by
    have := hw (gT L) (fun i j hij => h1 _ _ hij)
    rw [transposeRep_apply, glTranspose_glTranspose₂, Matrix.mulVec_transpose] at this
    exact this
  have ne := w_v hA hi hv0 hw0 hv fun L h1 h2 => by simpa [h2] using hw1 L h1
  refine ⟨(w ⬝ᵥ v)⁻¹ • w, v, by rw [smul_dotProduct, smul_eq_mul, inv_mul_cancel₀ ne], hv, fun L h1 => ?_⟩
  have hb : (gT L).val.BlockTriangular id := fun i j hij => h1 _ _ hij
  have e1 := hw1 (dgG _ hb) fun i j hij => diagonalPartGL_apply_of_ne _ _ hij.ne
  have e2 := hv (dgG _ hb) fun i j hij => diagonalPartGL_apply_of_ne _ _ (ne_of_gt hij)
  have e3 : (w ᵥ* ξ (dgG _ hb)) ⬝ᵥ v = w ⬝ᵥ (ξ (dgG _ hb) *ᵥ v) := (Matrix.dotProduct_mulVec _ _ _).symm
  rw [e1, e2, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at e3
  have e4 := mul_right_cancel₀ ne e3
  simp only [diagonalPartGL_val, Matrix.diagonal_apply_eq, glTranspose_val₂, Matrix.transpose_apply] at e4
  rw [Matrix.smul_vecMul, hw1 L h1, e4, smul_comm]

theorem span_of_dual {κ : Type} [Fintype κ] (S : Set (κ → ℂ)) (h : ∀ f : κ → ℂ, (∀ s ∈ S, f ⬝ᵥ s = 0) → f = 0) :
    Submodule.span ℂ S = ⊤ := by
  by_contra ht
  obtain ⟨f, hf0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 ht)
  let x : κ → ℂ := fun i => f (Pi.single i 1)
  have hfx : ∀ u, f u = x ⬝ᵥ u := fun u => by
    conv_lhs => rw [← Finset.univ_sum_single u]
    simp only [map_sum, dotProduct, x]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e : (Pi.single i (u i) : κ → ℂ) = u i • Pi.single i (1 : ℂ) := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [e, map_smul, smul_eq_mul, mul_comm]
  have := h x fun s hs => by rw [← hfx]; exact hf (Submodule.subset_span hs)
  exact hf0 (LinearMap.ext fun u => by simp [hfx, this])

theorem dual_of_span {κ : Type} [Fintype κ] {S : Set (κ → ℂ)} (h : Submodule.span ℂ S = ⊤) (f : κ → ℂ)
    (hf : ∀ s ∈ S, f ⬝ᵥ s = 0) : f = 0 := by
  have ht : ∀ y ∈ Submodule.span ℂ S, f ⬝ᵥ y = 0 := fun y hy => by
    induction hy using Submodule.span_induction with
    | mem x hx => exact hf x hx
    | zero => simp
    | add x y _ _ hx hy => rw [dotProduct_add, hx, hy, add_zero]
    | smul c x _ hx => rw [dotProduct_smul, hx, smul_zero]
  rw [h] at ht
  exact dotProduct_eq_zero_iff.1 fun y => ht y Submodule.mem_top

def IsPolynomialOnLowerUnipotent (ξ : GL (Fin n) ℂ →* Mat d ℂ) (Q : Fin d → Fin d → MvPolynomial (Low n) ℂ) : Prop :=
  ∀ x i j, MvPolynomial.eval x (Q i j) = ξ (nbG x) i j

theorem ex_Q {ξ : GL (Fin n) ℂ →* Mat d ℂ} (h : UnitaryTraceComparison.Wt.Alg ξ) : ∃ Q, IsPolynomialOnLowerUnipotent ξ Q := by
  obtain ⟨N, P, hP⟩ := h
  let c : Fin n × Fin n → MvPolynomial (Low n) ℂ := fun p =>
    if h : p.2 < p.1 then MvPolynomial.X ⟨p, h⟩ else if p.1 = p.2 then 1 else 0
  refine ⟨fun i j => MvPolynomial.aeval c (P i j), fun x i j => ?_⟩
  have := hP (nbG x) i j
  rw [lowerUnipotentGL_val, det_lowerUnipotentMatrix, one_pow, mul_one] at this
  rw [this]
  have hc : ∀ p, MvPolynomial.eval x (c p) = lowerUnipotentMatrix x p.1 p.2 := fun p => by
    simp only [c, lowerUnipotentMatrix, Matrix.of_apply]
    split_ifs <;> simp
  beta_reduce
  induction P i j using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p q hp => simp only [map_mul, hp, MvPolynomial.aeval_X, MvPolynomial.eval_X, hc]

theorem ex_D (n : ℕ) : ∃ D : (Fin n → ℤ) → ℕ, ∀ (a : Fin n → ℤ) (d : ℕ) (ξ : GL (Fin n) ℂ →* Mat d ℂ), DefiniteUnitaryGroup.IsHighestWeightRep a ξ →
    ∃ Q, IsPolynomialOnLowerUnipotent ξ Q ∧ ∀ i j, (Q i j).totalDegree ≤ D a := by
  suffices h : ∀ a : Fin n → ℤ, ∃ D : ℕ, ∀ (d : ℕ) (ξ : GL (Fin n) ℂ →* Mat d ℂ), DefiniteUnitaryGroup.IsHighestWeightRep a ξ →
      ∃ Q, IsPolynomialOnLowerUnipotent ξ Q ∧ ∀ i j, (Q i j).totalDegree ≤ D by
    choose D hD using h
    exact ⟨D, hD⟩
  intro a
  by_cases he : ∃ (d : ℕ) (ξ : GL (Fin n) ℂ →* Mat d ℂ), DefiniteUnitaryGroup.IsHighestWeightRep a ξ
  swap
  · exact ⟨0, fun d ξ h => (he ⟨d, ξ, h⟩).elim⟩
  obtain ⟨d0, ξ0, h0⟩ := he
  obtain ⟨Q, hQ⟩ := ex_Q h0.1
  refine ⟨Finset.univ.sup fun p : Fin d0 × Fin d0 => (Q p.1 p.2).totalDegree, fun d ξ h => ?_⟩
  obtain ⟨T, T', h1, -, h3⟩ := iso_of_same_highestWeight h0 h
  have e : ∀ g, ξ g = T * ξ0 g * T' := fun g => by rw [h3, Matrix.mul_assoc, h1, Matrix.mul_one]
  refine ⟨fun i j => ∑ b, ∑ c, (T i c * T' b j) • Q c b, fun x i j => ?_, fun i j => ?_⟩
  · simp only [e, Matrix.mul_apply, map_sum, MvPolynomial.smul_eval, hQ x, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  · refine MvPolynomial.totalDegree_finsetSum_le fun b _ => MvPolynomial.totalDegree_finsetSum_le fun c _ =>
      (MvPolynomial.totalDegree_smul_le _ _).trans ?_
    exact Finset.le_sup (f := fun p : Fin d0 × Fin d0 => (Q p.1 p.2).totalDegree) (Finset.mem_univ (c, b))

end NonPolarizableAndCovers.SingleFactorModel
end
end
section
open scoped Matrix Classical
open WeilDeligneTheory (Mat)
open UnitaryBaseChange.UClH NonPolarizableAndCovers.SingleFactorModel
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.FactorDegreeBound
variable {n d : ℕ}

def IsIntegralUpperUnipotent (g : GL (Fin n) ℂ) : Prop := g.val.BlockTriangular id ∧ (∀ j, g.val j j = 1) ∧ ∀ j j', ∃ z : ℤ, g.val j j' = z

theorem ex_one {a : Fin n → ℤ} {ξ : GL (Fin n) ℂ →* Mat d ℂ} (h : DefiniteUnitaryGroup.IsHighestWeightRep a ξ) : ∃ l lo : Fin d → ℂ,
    (∀ b : GL (Fin n) ℂ, b.val.BlockTriangular id → l ᵥ* ξ b = (∏ j, b.val j j ^ a j.rev) • l) ∧
    (∀ x, l ⬝ᵥ ξ (nbG x) *ᵥ lo = 1) ∧
    Submodule.span ℂ {y | ∃ x, y = l ᵥ* ξ (nbG x)} = ⊤ ∧
    Submodule.span ℂ {y | ∃ g, IsIntegralUpperUnipotent g ∧ y = ξ g *ᵥ lo} = ⊤ := by
  obtain ⟨w, v, hwv, hv, hw⟩ := exists_weight_covector_lowerTriangular h
  obtain ⟨hA, hi, -⟩ := h
  have hv0 : v ≠ 0 := fun e => by simp [e] at hwv
  have hw0 : w ≠ 0 := fun e => by simp [e] at hwv
  have xw : ξ (wG n) * ξ (wG n) = 1 := by rw [← map_mul, ww, map_one]
  have hwn : ∀ x, w ᵥ* ξ (nbG x) = w := fun x => by
    simpa [lowerUnipotentGL_diag] using hw (nbG x) fun i j hij => lowerUnipotentGL_apply_of_lt x hij
  have hup : ∀ x : Low n → ℂ, (cjW (nbG x)).val.BlockTriangular id := fun x i j hij => by
    rw [revConj_val]; exact lowerUnipotentGL_apply_of_lt x (Fin.rev_lt_rev.2 hij)
  have hvn : ∀ x, ξ (cjW (nbG x)) *ᵥ v = v := fun x => by
    simpa [revConj_val, lowerUnipotentGL_diag] using hv _ (hup x)
  refine ⟨w ᵥ* ξ (wG n), ξ (wG n) *ᵥ v, fun b hb => ?_, fun x => ?_, span_of_dual _ fun y hy => ?_,
    span_of_dual _ fun f hf => ?_⟩
  · rw [Matrix.vecMul_vecMul, ← map_mul, ← revConj_mul_longestElement, map_mul, ← Matrix.vecMul_vecMul,
      hw _ fun i j hij => by rw [revConj_val]; exact hb (Fin.rev_lt_rev.2 hij), Matrix.smul_vecMul]
    congr 1
    rw [← Equiv.prod_comp Fin.revPerm]
    simp [revConj_val]
  · rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← map_mul, ← map_mul]
    exact (congrArg (fun z => w ⬝ᵥ z) (hvn x)).trans hwv
  · obtain ⟨N, P, hP⟩ := matrixCoefficient_regular ξ hA w (ξ (wG n) *ᵥ y)
    have hz := dens hP fun g hg => by
      obtain ⟨x, b, hb, rfl⟩ := cell g hg
      obtain ⟨x', hx'⟩ := borel₂ b hb
      have h1 := hy _ ⟨x', rfl⟩
      rw [cf, hx', Matrix.mulVec_mulVec, ← map_mul, mul_assoc, mul_assoc, revConj_mul_longestElement, Matrix.dotProduct_mulVec, map_mul,
        map_mul, map_mul, ← Matrix.vecMul_vecMul, hwn, ← Matrix.vecMul_vecMul, hw _ fun i j hij => diagonalPartGL_apply_of_ne _ _ hij.ne,
        Matrix.smul_vecMul, smul_dotProduct, ← Matrix.vecMul_vecMul, dotProduct_comm, h1, smul_zero]
    have h2 := dual_of_span (orb_span (transposeRep_irreducible hi) hw0) (ξ (wG n) *ᵥ y) (by
      rintro _ ⟨g, rfl⟩
      have := hz (gT g)
      rw [cf, Matrix.dotProduct_mulVec, dotProduct_comm] at this
      beta_reduce
      rw [transposeRep_apply, Matrix.mulVec_transpose]
      exact this)
    have := congrArg (fun z => ξ (wG n) *ᵥ z) h2
    simpa [Matrix.mulVec_mulVec, xw] using this
  · obtain ⟨Q, hQ⟩ := ex_Q hA
    let f' := f ᵥ* ξ (wG n)
    let p : MvPolynomial (Low n) ℂ := ∑ i, ∑ j, (f' i * v j) • Q i j
    have hp : ∀ x, MvPolynomial.eval x p = f' ⬝ᵥ ξ (nbG x) *ᵥ v := fun x => by
      simp only [p, dotProduct, Matrix.mulVec, map_sum, MvPolynomial.smul_eval, hQ x, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    have hp0 : p = 0 := by
      refine MvPolynomial.funext_set (fun _ => Set.range (Int.cast : ℤ → ℂ))
        (fun _ => Set.infinite_range_of_injective Int.cast_injective) fun x hx => ?_
      have := hf _ ⟨cjW (nbG x), ⟨hup x, fun j => by rw [revConj_val, lowerUnipotentGL_diag], fun j j' => by
        rw [revConj_val, lowerUnipotentGL_val, lowerUnipotentMatrix, Matrix.of_apply]
        split_ifs with h1 h2
        · obtain ⟨z, hz⟩ := hx ⟨(j.rev, j'.rev), h1⟩ (Set.mem_univ _)
          exact ⟨z, hz.symm⟩
        · exact ⟨1, by simp⟩
        · exact ⟨0, by simp⟩⟩, rfl⟩
      rw [Matrix.mulVec_mulVec, ← map_mul, revConj_mul_longestElement, map_mul, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec] at this
      rw [hp, map_zero]
      exact this
    obtain ⟨N, P, hP⟩ := matrixCoefficient_regular ξ hA f' v
    have hz := dens hP fun g hg => by
      obtain ⟨x, b, hb, rfl⟩ := cell g hg
      rw [cf, map_mul, ← Matrix.mulVec_mulVec, hv b hb, Matrix.mulVec_smul, dotProduct_smul, ← hp, hp0, map_zero, smul_zero]
    have h2 := dual_of_span (orb_span hi hv0) f' (by
      rintro _ ⟨g, rfl⟩
      exact hz g)
    have := congrArg (fun z => z ᵥ* ξ (wG n)) h2
    simpa [f', Matrix.vecMul_vecMul, xw] using this

section tens
variable {I : Type} [Fintype I] [DecidableEq I] {e : I → ℕ}

def tens (y : ∀ i, Fin (e i) → ℂ) : (∀ i, Fin (e i)) → ℂ := fun k => ∏ i, y i (k i)

theorem tensor_update₂ (y : ∀ i, Fin (e i) → ℂ) (i : I) (z : Fin (e i) → ℂ) (k : ∀ i, Fin (e i)) :
    tens (Function.update y i z) k = z (k i) * ∏ j ∈ Finset.univ.erase i, y j (k j) := by
  rw [tens, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

theorem tens_span (S : ∀ i, Set (Fin (e i) → ℂ)) (h : ∀ i, Submodule.span ℂ (S i) = ⊤)
    (U : Submodule ℂ ((∀ i, Fin (e i)) → ℂ)) (hU : ∀ y, (∀ i, y i ∈ S i) → tens y ∈ U) : U = ⊤ := by
  have key : ∀ (T : Finset I) (y : ∀ i, Fin (e i) → ℂ), (∀ i, i ∉ T → y i ∈ S i) → tens y ∈ U := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact fun y hy => hU y fun i => hy i (Finset.notMem_empty i)
    | insert i T _ ih =>
      intro y hy
      have : ∀ z ∈ Submodule.span ℂ (S i), tens (Function.update y i z) ∈ U := fun z hz => by
        induction hz using Submodule.span_induction with
        | mem x hx =>
          refine ih _ fun j hj => ?_
          by_cases hji : j = i
          · subst hji; rwa [Function.update_self]
          · rw [Function.update_of_ne hji]
            exact hy j (by simp [hji, hj])
        | zero =>
          have : tens (Function.update y i 0) = 0 := by ext k; simp [tensor_update₂]
          rw [this]; exact U.zero_mem
        | add x x' _ _ hx hx' =>
          have : tens (Function.update y i (x + x')) = tens (Function.update y i x) + tens (Function.update y i x') := by
            ext k; simp [tensor_update₂, add_mul]
          rw [this]; exact U.add_mem hx hx'
        | smul c x _ hx =>
          have : tens (Function.update y i (c • x)) = c • tens (Function.update y i x) := by
            ext k; simp [tensor_update₂, mul_assoc]
          rw [this]; exact U.smul_mem c hx
      have h1 := this (y i) (by rw [h]; exact Submodule.mem_top)
      rwa [Function.update_eq_self] at h1
  refine eq_top_iff.2 fun u _ => ?_
  rw [← Finset.univ_sum_single u]
  refine U.sum_mem fun k _ => ?_
  have : (Pi.single k (u k) : (∀ i, Fin (e i)) → ℂ) = u k • tens fun i => Pi.single (k i) 1 := by
    ext k'
    by_cases hk : k' = k
    · subst hk; simp [tens]
    · obtain ⟨j, hj⟩ := Function.ne_iff.1 hk
      rw [Pi.single_eq_of_ne hk, Pi.smul_apply, tens, Finset.prod_eq_zero (Finset.mem_univ j) (Pi.single_eq_of_ne hj _),
        smul_zero]
  rw [this]
  exact U.smul_mem _ (key Finset.univ _ fun i hi => (hi (Finset.mem_univ i)).elim)

theorem tens_dot (y z : ∀ i, Fin (e i) → ℂ) : tens y ⬝ᵥ tens z = ∏ i, y i ⬝ᵥ z i := by
  simp only [dotProduct, tens, Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.prod_mul_distrib]

theorem tens_smul (c : I → ℂ) (y : ∀ i, Fin (e i) → ℂ) : tens (fun i => c i • y i) = (∏ i, c i) • tens y := by
  ext k
  simp [tens, Finset.prod_mul_distrib]

variable {Γ : Type} [Group Γ] (τ : ∀ i, Γ →* Mat (e i) ℂ)

theorem tens_mulVec (g : Γ) (y : ∀ i, Fin (e i) → ℂ) : DefiniteUnitaryGroup.piHom τ g *ᵥ tens y = tens fun i => τ i g *ᵥ y i := by
  ext k
  simp only [DefiniteUnitaryGroup.piHom, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.mulVec, dotProduct, tens, Finset.prod_univ_sum,
    Fintype.piFinset_univ, Finset.prod_mul_distrib, Matrix.of_apply]

theorem tens_vecMul (g : Γ) (y : ∀ i, Fin (e i) → ℂ) : tens y ᵥ* DefiniteUnitaryGroup.piHom τ g = tens fun i => y i ᵥ* τ i g := by
  ext k
  simp only [DefiniteUnitaryGroup.piHom, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.vecMul, dotProduct, tens, Finset.prod_univ_sum,
    Fintype.piFinset_univ, Finset.prod_mul_distrib, Matrix.of_apply]

end tens

section deg
variable {I : Type} [Fintype I] [DecidableEq I]

def FactorDegreeLe (i : I) (m : ℕ) (p : MvPolynomial (Var I n) ℂ) : Prop := ∀ e ∈ p.support, dgI i e ≤ m

theorem factorDegreeLe_mul {i : I} {m m' : ℕ} {p p' : MvPolynomial (Var I n) ℂ} (h : FactorDegreeLe i m p) (h' : FactorDegreeLe i m' p') :
    FactorDegreeLe i (m + m') (p * p') := by
  intro e he
  obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.1 (MvPolynomial.support_mul p p' he)
  have := add_le_add (h x hx) (h' y hy)
  simpa [dgI, Finset.sum_add_distrib] using this

theorem factorDegreeLe_prod {i : I} {J : Type} (s : Finset J) (m : J → ℕ) (p : J → MvPolynomial (Var I n) ℂ)
    (h : ∀ j, FactorDegreeLe i (m j) (p j)) : FactorDegreeLe i (∑ j ∈ s, m j) (∏ j ∈ s, p j) := by
  induction s using Finset.induction_on with
  | empty =>
    intro e he
    have : e = 0 := by simpa [MvPolynomial.support_one] using he
    simp [this, dgI]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.prod_insert hj]
    exact factorDegreeLe_mul (h j) ih

theorem factorDegreeLe_sum {i : I} {J : Type} [Fintype J] (m : ℕ) (c : J → ℂ) (p : J → MvPolynomial (Var I n) ℂ)
    (h : ∀ j, FactorDegreeLe i m (p j)) : FactorDegreeLe i m (∑ j, c j • p j) := by
  intro e he
  obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.1 (MvPolynomial.support_sum he)
  exact h j e (MvPolynomial.support_smul hj)

theorem factorDegreeLe_rename (i j : I) (m : ℕ) (p : MvPolynomial (Low n) ℂ) (h : p.totalDegree ≤ m) :
    FactorDegreeLe i (if j = i then m else 0) (MvPolynomial.rename (fun q => ((j, q) : Var I n)) p) := by
  intro e he
  have inj : Function.Injective fun q => ((j, q) : Var I n) := fun a b hab => (Prod.ext_iff.1 hab).2
  rw [MvPolynomial.support_rename_of_injective inj] at he
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 he
  split_ifs with hji
  · subst hji
    have h1 := (MvPolynomial.le_totalDegree hx).trans h
    rw [Finsupp.sum_fintype _ _ fun _ => rfl] at h1
    refine le_trans (le_of_eq ?_) h1
    exact Finset.sum_congr rfl fun q _ => Finsupp.mapDomain_apply_of_injective inj x q
  · refine le_of_eq (Finset.sum_eq_zero fun q _ => Finsupp.mapDomain_of_notMem_range _ _ ?_)
    rintro ⟨q', hq⟩
    exact hji (Prod.ext_iff.1 hq).1

end deg
end NonPolarizableAndCovers.FactorDegreeBound
end
end
section
open scoped Matrix Classical
open NonPolarizableAndCovers.SingleFactorModel NonPolarizableAndCovers.FactorDegreeBound
noncomputable section
namespace NonPolarizableAndCovers

theorem hwD_holds : HwD := fun _ _ _ _ _ h e => hwD h e

theorem modEx_holds : ModEx := by
  intro N
  obtain ⟨D, hD⟩ := ex_D N
  refine ⟨D, fun I _ _ a d ξ hw => ?_⟩
  choose Q hQ hdeg using fun i => hD (a i) (d i) (ξ i) (hw i)
  choose l lo h1 h2 h3 h4 using fun i => ex_one (hw i)
  let τ : ∀ i, (I → GL (Fin N) ℂ) →* WeilDeligneTheory.Mat (d i) ℂ := fun i => (ξ i).comp (Pi.evalMonoidHom (fun _ => GL (Fin N) ℂ) i)
  have hτ : ∀ i g, τ i g = ξ i (g i) := fun _ _ => rfl
  let QQ : (∀ i, Fin (d i)) → (∀ i, Fin (d i)) → MvPolynomial (Var I N) ℂ := fun k k' =>
    ∏ j, MvPolynomial.rename (fun q => ((j, q) : Var I N)) (Q j (k j) (k' j))
  have hQQ : ∀ x k k', MvPolynomial.eval x (QQ k k') = DefiniteUnitaryGroup.piHom τ (nbP x) k k' := fun x k k' => by
    simp only [QQ, map_prod, MvPolynomial.eval_rename]
    exact Finset.prod_congr rfl fun j _ => hQ j _ _ _
  let R : (∀ i, Fin (d i)) → MvPolynomial (Var I N) ℂ := fun k' => ∑ k, tens l k • QQ k k'
  let Φ : ((∀ i, Fin (d i)) → ℂ) →ₗ[ℂ] MvPolynomial (Var I N) ℂ := Fintype.linearCombination ℂ R
  have hΦ : ∀ y, Φ y = ∑ k', y k' • R k' := fun y => Fintype.linearCombination_apply _ _ _
  have hev : ∀ y x, MvPolynomial.eval x (Φ y) = tens l ⬝ᵥ DefiniteUnitaryGroup.piHom τ (nbP x) *ᵥ y := fun y x => by
    rw [Matrix.dotProduct_mulVec]
    simp only [hΦ, R, map_sum, MvPolynomial.smul_eval, hQQ, dotProduct, Matrix.vecMul]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  refine ⟨{ lo := tens lo, l := tens l, Φ := Φ, inj := ?_, ev := hev, borel₂ := fun b hb => ?_, one := fun x => ?_,
            span := ?_ }, fun i y => ?_⟩
  · refine (injective_iff_map_eq_zero Φ).2 fun y hy => ?_
    refine dual_of_span (S := {z | ∃ x, z = tens l ᵥ* DefiniteUnitaryGroup.piHom τ (nbP x)})
      (tens_span _ h3 _ fun z hz => Submodule.subset_span ?_) y ?_
    · choose x hx using hz
      refine ⟨fun p => x p.1 p.2, ?_⟩
      rw [tens_vecMul]
      exact congrArg tens (funext hx)
    · rintro _ ⟨x, rfl⟩
      rw [dotProduct_comm, ← Matrix.dotProduct_mulVec, ← hev, hy, map_zero]
  · rw [tens_vecMul, chB, ← tens_smul]
    exact congrArg tens (funext fun i => h1 i _ (hb i))
  · rw [tens_mulVec, tens_dot]
    exact Finset.prod_eq_one fun i _ => h2 i _
  · refine tens_span _ h4 _ fun z hz => Submodule.subset_span ?_
    choose g hg hz using hz
    refine ⟨g, hg, ?_⟩
    rw [tens_mulVec]
    exact congrArg tens (funext hz)
  · show FactorDegreeLe i (D (a i)) (Φ y)
    rw [hΦ]
    refine factorDegreeLe_sum _ _ _ fun k' => factorDegreeLe_sum _ _ _ fun k => ?_
    have := factorDegreeLe_prod (i := i) Finset.univ (fun j => if j = i then D (a j) else 0) _
      fun j => factorDegreeLe_rename i j _ _ (hdeg j (k j) (k' j))
    simpa using this

end NonPolarizableAndCovers
end
end
section
namespace NonPolarizableAndCovers
open UnitaryTraceFormula
theorem act : Act := act_holds gauss_holds cell_holds
theorem core : Core := core_holds det_holds act (modelApproximationImplication_holds gauss_holds cell_holds act)
theorem locM : LocalDeRhamSenInputs := fun p _ => ⟨PhiModuleTheory.T.deRhamBasis_laws p, PhiModuleTheory.T.lawSMain p, PhiModuleTheory.T.clPMain p, PhiModuleTheory.T.pLim p⟩
theorem glue : Glue := (glue_holds locM).1
theorem limG : LimitsOfPoints := (glue_holds locM).2
section
variable (h0 : LocalInputs₃) (hl : HeckePreservesSpherical) (lr : LocalTraceProperties)
include h0 hl lr
theorem iwLoc_of : IwahoriRefinements := iwLoc_holds h0.2.2.1 hl lr SimpleTraceFormula.iwahoriDoubleCosetTrace_holds iwahoriOperatorsMultiply_holds
theorem int0_of : WeightInterpolation := interpolationImplication_holds h0 hl lr iwahoriOperatorsMultiply_holds modEx_holds core (frame_holds hwD_holds) (hecke_level_holds h0 hl lr iwahoriOperatorsMultiply_holds)
  (vec_holds h0 hl lr iwahoriOperatorsMultiply_holds) (ext_holds h0 hl lr iwahoriOperatorsMultiply_holds (iwLoc_of h0 hl lr))
end
section
variable (h : SpectralInputs)
include h
theorem iwahori_refinements_holds : IwahoriRefinements := iwLoc_of h.1 h.2.1 h.2.2.2.2.2.2.2.1
theorem weightInterpolation_of_galoisDefinite (g : GaloisDefiniteAllForms) : GaloisWeightInterpolation := galoisInterpolationImplication_holds h g slope_holds₂ (int0_of h.1 h.2.1 h.2.2.2.2.2.2.2.1) trCl_holds
theorem geometricDefinite_of_galoisDefinite (g : GaloisDefiniteAllForms) (c : CrystallineConstituents) : PointsDeRhamInBox := definiteGeometricImplication_holds h (iwahori_refinements_holds h) slope_holds₂ (weightInterpolation_of_galoisDefinite h g) glue limG c
end
end NonPolarizableAndCovers
end
section
namespace NonPolarizableAndCovers
open UnitaryTraceFormula
theorem iwLoc : IwahoriRefinements := iwahori_refinements_holds Top.in1
theorem weightInterpolation_holds : GaloisWeightInterpolation := weightInterpolation_of_galoisDefinite Top.in1 Top.galDall
theorem geometricDefinite_holds : PointsDeRhamInBox := geometricDefinite_of_galoisDefinite Top.in1 Top.galDall FramedDeformation.CrystallineBox.crystallineDefiniteBox_holds
theorem cuspFormPointExists_holds : CuspFormPointExists := conjugateSelfDualDescent_holds Top.in1 Top.down conjugateSelfDualPolarisation_holds₃ Top.galW iwLoc
theorem geoBox_of (t : IwahoriBaseChange) : GeoBox := geoBox_holds pLC glue t cuspFormPointExists_holds geometricDefinite_holds
end NonPolarizableAndCovers
end
section
attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
namespace NonPolarizableAndCovers
theorem geoBox : GeoBox := geoBox_of iwahoriBaseChange_holds
theorem towS : SplitBaseChangeRefinement := splitBaseChangeRefinement_of_steps UnitaryTraceFormula.qF UnitaryTraceFormula.pLC UnitaryTraceFormula.conjugateSelfDualPolarisation_holds₃ CyclicBaseChange.Top.inn CyclicBaseChange.T.op.op4.op3.supercuspidalCorrespondenceExists_holds CyclicBaseChange.T.op.op4.op3.recT CyclicBaseChange.T.op.op4.op3.X2'
end NonPolarizableAndCovers
end
section
namespace NonPolarizableAndCovers
open UnitaryTraceFormula
theorem locF : LocalCrystallineInputs := ⟨EichlerShimuraIwahori.rDw, fun l _ => ⟨EichlerShimuraIwahori.laws_holds l, EichlerShimuraIwahori.cpT l, SemistableCompatibility.fStr_holds, SemistableCompatibility.eig_holds, SemistableCompatibility.filB_holds⟩⟩
theorem one0 : One := one_holds Top.in1 Top.galW eXC galoisAlgebraicCharacter_holds pLC EichlerShimuraIwahori.r1T' locM glue
theorem detD : DeterminantWeightsAndFrobenius := determinantWeightsOfRankOne_holds Top.in1 Top.galW conjugateSelfDualPolarisation_holds₃ pLC locF EichlerShimuraIwahori.detW locM glue (centralCharacterImplication_holds Top.in1 Top.up) one0
theorem sphericalPointProperty_holds : SphericalPointProperty := sphericalPointImplication_holds Top.in1 pLC locF FramedDeformation.CrystallineBox.crystallineDefiniteBox_holds EichlerShimuraIwahori.esD glue detD
theorem nh0 : NewtonAboveHodge₂ := newtonHodgeImplication_holds locM locF glue slope_holds₂
end NonPolarizableAndCovers
end
