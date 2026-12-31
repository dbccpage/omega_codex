import Gln.Reciprocity.RegularWeight.AutomorphicForms.HarmonicForms.CasimirOperator
import Gln.Reciprocity.RegularWeight.RealGroups.ComplexPlace.MatrixCoefficients
import Gln.Functoriality.SmallRank.RealGroups.ComplexGLnCohomology.ExteriorAlgebraWeights
import Gln.Functoriality.SmallRank.RealGroups.UnitaryCohomology.CompactInvariance
import Gln.Functoriality.SmallRank.LieTheory.WignerLemma.Statement
import Gln.Functoriality.SmallRank.RealGroups.UnitaryCohomology.BurnsideCommutant
import Gln.Functoriality.SmallRank.RealGroups.UnitaryCohomology.ProductLaplacians
section
open Matrix Complex
open scoped Kronecker Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology.TorusWeightExponents
open AutomorphicRepresentationsGL LocalHarmonicAnalysis UnitaryBaseChange UnitaryBaseChange.Sy UnitaryBaseChange.ExteriorWeightCohomology UnitaryBaseChange.ExteriorMultiplicationMatrices AutomorphicCohomology.ComplexPlaceStatements
variable {N d d' : ℕ}
theorem conj_left {m : Type} [Fintype m] [DecidableEq m] {X B B' D : Matrix m m ℂ} (h1 : B' * B = 1) (h2 : B * B' = 1)
    (e : X * B = B * D) : B' * X = D * B' := by
  calc B' * X = B' * X * (B * B') := by rw [h2, mul_one]
    _ = B' * (X * B) * B' := by simp only [mul_assoc]
    _ = B' * (B * D) * B' := by rw [e]
    _ = (B' * B) * D * B' := by simp only [mul_assoc]
    _ = D * B' := by rw [h1, one_mul]
def WeightBasisChange (B1 : Matrix (Fin d) (Fin d) ℂ) (B2 : Matrix (Fin d') (Fin d') ℂ) :
    Matrix (Finset (ιP N) × (Fin d × Fin d')) (Finset (ιP N) × (Fin d × Fin d')) ℂ := Lam (ReindexedBasisMatrix N) ⊗ₖ (B1 ⊗ₖ B2)
def InverseBasisChangeMatrix (B1 : Matrix (Fin d) (Fin d) ℂ) (B2 : Matrix (Fin d') (Fin d') ℂ) :
    Matrix (Finset (ιP N) × (Fin d × Fin d')) (Finset (ιP N) × (Fin d × Fin d')) ℂ := Lam (ReindexedInverseMatrix N) ⊗ₖ (B1 ⊗ₖ B2)
theorem Q_R : ReindexedBasisMatrix N * ReindexedInverseMatrix N = 1 := mul_eq_one_comm.1 R_Q
theorem weightBasisChange_mul_Ai {B1 B1' : Matrix (Fin d) (Fin d) ℂ} {B2 B2' : Matrix (Fin d') (Fin d') ℂ} (h1 : B1' * B1 = 1) (h2 : B2' * B2 = 1) :
    (WeightBasisChange B1' B2' : Matrix (Finset (ιP N) × (Fin d × Fin d')) _ ℂ) * InverseBasisChangeMatrix B1 B2 = 1 := by
  rw [WeightBasisChange, InverseBasisChangeMatrix, ← mul_kronecker_mul, ← mul_kronecker_mul, h1, h2, ← Lam_mul', Q_R, Lam_one']
  simp
theorem ai_mul_am_eq_one {B1 B1' : Matrix (Fin d) (Fin d) ℂ} {B2 B2' : Matrix (Fin d') (Fin d') ℂ} (h1 : B1 * B1' = 1) (h2 : B2 * B2' = 1) :
    (InverseBasisChangeMatrix B1 B2 : Matrix (Finset (ιP N) × (Fin d × Fin d')) _ ℂ) * WeightBasisChange B1' B2' = 1 := by
  rw [WeightBasisChange, InverseBasisChangeMatrix, ← mul_kronecker_mul, ← mul_kronecker_mul, h1, h2, ← Lam_mul', R_Q, Lam_one']
  simp
theorem W_torus_eq_kronecker {ξ : GL (Fin N) ℂ →* WeilDeligneTheory.Mat d ℂ} {ξ' : GL (Fin N) ℂ →* WeilDeligneTheory.Mat d' ℂ} {s : ℝ}
    {c : (complexGLSymmetricSpace N).CoefficientSystem (Fin d × Fin d')} (hc : IsTensorCoefficientSystem ξ ξ' s c) (z : Fin N → ℂ) (hz : ∀ a, ‖z a‖ = 1) :
    c.W (tz z hz) = ξ (tz z hz) ⊗ₖ ξ' (Matrix.GeneralLinearGroup.map (starRingEnd ℂ) (tz z hz)) := by
  rw [hc, diagonalUnit_val₄, det_diagonal, norm_prod, Finset.prod_eq_one fun a _ => hz a]
  simp
theorem conj_val (z : Fin N → ℂ) (hz : ∀ a, ‖z a‖ = 1) :
    (Matrix.GeneralLinearGroup.map (starRingEnd ℂ) (tz z hz)).val = diagonal fun i => (z i)⁻¹ := by
  ext i j
  have e : ∀ a, star (z a) = (z a)⁻¹ := fun a => eq_inv_of_mul_eq_one_right (zu (hz a))
  by_cases h : i = j
  · subst h
    simpa [diagonalUnit_val₄] using e i
  · simp [diagonalUnit_val₄, h]
def mm (x : Fin d → Fin N → ℤ) (y : Fin d' → Fin N → ℤ) (q : Finset (ιP N) × (Fin d × Fin d')) (c : Fin N) : ℤ :=
  wtS (q.1.map (eN N).toEmbedding) c + x q.2.1 c - y q.2.2 c
theorem prod_torus_weight_eq_prod_zpow (x : Fin d → Fin N → ℤ) (y : Fin d' → Fin N → ℤ) (z : Fin N → ℂ) (hz : ∀ a, ‖z a‖ = 1) (q : Finset (ιP N) × (Fin d × Fin d')) :
    (∏ i ∈ q.1, z (eN N i).1 * star (z (eN N i).2)) * ((∏ c, z c ^ x q.2.1 c) * ∏ c, (z c)⁻¹ ^ y q.2.2 c) = ∏ c, z c ^ mm x y q c := by
  have h0 : ∀ c, z c ≠ 0 := fun c e => by simpa [e] using hz c
  have e3 : (∏ i ∈ q.1, z (eN N i).1 * star (z (eN N i).2)) = ∏ c, z c ^ wtS (q.1.map (eN N).toEmbedding) c := by
    rw [← prod_wt z h0, Finset.prod_map]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [eq_inv_of_mul_eq_one_right (zu (hz _))]
    rfl
  rw [e3, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun c _ => ?_
  rw [mm, zpow_sub₀ (h0 c), zpow_add₀ (h0 c), _root_.inv_zpow, div_eq_mul_inv, mul_assoc]
theorem core {ξ : GL (Fin N) ℂ →* WeilDeligneTheory.Mat d ℂ} {ξ' : GL (Fin N) ℂ →* WeilDeligneTheory.Mat d' ℂ} {s : ℝ}
    {c : (complexGLSymmetricSpace N).CoefficientSystem (Fin d × Fin d')} (hc : IsTensorCoefficientSystem ξ ξ' s c)
    {B1 B1' : Matrix (Fin d) (Fin d) ℂ} {B2 B2' : Matrix (Fin d') (Fin d') ℂ} {x : Fin d → Fin N → ℤ} {y : Fin d' → Fin N → ℤ}
    (h1 : B1 * B1' = 1) (h1' : B1' * B1 = 1) (h2 : B2 * B2' = 1) (h2' : B2' * B2 = 1)
    (t1 : ∀ (g : GL (Fin N) ℂ) (w : Fin N → ℂ), g.val = diagonal w → ξ g * B1 = B1 * diagonal fun k => ∏ i, w i ^ x k i)
    (t2 : ∀ (g : GL (Fin N) ℂ) (w : Fin N → ℂ), g.val = diagonal w → ξ' g * B2 = B2 * diagonal fun k => ∏ i, w i ^ y k i)
    (z : Fin N → ℂ) (hz : ∀ a, ‖z a‖ = 1) :
    WeightBasisChange B1' B2' * ExteriorTensorAction c (tz z hz) = diagonal (fun q => ∏ c, z c ^ mm x y q c) * WeightBasisChange B1' B2' := by
  have hu := fun a => zu (hz a)
  have e1 := conj_left h1' h1 (t1 _ z (diagonalUnit_val₄ z hz))
  have e2 := conj_left h2' h2 (t2 _ _ (conj_val z hz))
  rw [WeightBasisChange, ExteriorTensorAction, W_torus_eq_kronecker hc, ← mul_kronecker_mul, ← mul_kronecker_mul, e1, e2]
  have e0 : (Lam (ReindexedBasisMatrix N) * (Lam (adp (tz z hz))).map Complex.ofReal) = _ := Lam_Qm_mul_Lam_adp_eq_diagonal_mul (tz_mem_KU z hz) rfl hu
  rw [e0, mul_kronecker_mul, mul_kronecker_mul, diagonal_kronecker_diagonal, diagonal_kronecker_diagonal]
  congr 2
  funext q
  exact prod_torus_weight_eq_prod_zpow x y z hz q
end AutomorphicCohomology.TorusWeightExponents
end
end
section
open Matrix Complex
open scoped Kronecker Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology.TorusWeightDegree
open AutomorphicRepresentationsGL LocalHarmonicAnalysis UnitaryBaseChange UnitaryBaseChange.Sy UnitaryBaseChange.ExteriorWeightCohomology UnitaryBaseChange.ExteriorMultiplicationMatrices AutomorphicCohomology.ComplexPlaceStatements AutomorphicCohomology.TorusWeightExponents
variable {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ] {c : (complexGLSymmetricSpace N).CoefficientSystem δ} {k : Fin N → ℤ}
  {A A' : Matrix (Finset (ιP N) × δ) (Finset (ιP N) × δ) ℂ} {m : Finset (ιP N) × δ → Fin N → ℤ}
theorem wt_ne (hA : ∀ z (hz : ∀ a, ‖z a‖ = 1), A * ExteriorTensorAction c (tz z hz) = diagonal (fun q => ∏ c, z c ^ m q c) * A)
    {v} (hv : HasTorusWeight c k v) {q} (hq : (A *ᵥ v) q ≠ 0) : ∀ i, k i + m q i = 0 := by
  have : (fun i => k i + m q i) = 0 := UnitaryBaseChange.ExteriorWeightCohomology.eq_zero_of_prod_zpow_eq_one _ fun z hz => by
    have h0 : ∀ i, z i ≠ 0 := fun i e => by simpa [e] using hz i
    have e2 := congrFun (congrArg (A *ᵥ ·) (hv z hz)) q
    rw [mulVec_smul, mulVec_mulVec, hA, ← mulVec_mulVec, Pi.smul_apply, mulVec_diagonal, smul_eq_mul] at e2
    have e3 : ((∏ j, z j ^ k j) * ∏ i, z i ^ m q i) * (A *ᵥ v) q = 1 * (A *ᵥ v) q := by
      rw [one_mul, mul_assoc]; exact e2
    have e4 := mul_right_cancel₀ hq e3
    simp only [zpow_add₀ (h0 _), Finset.prod_mul_distrib]
    exact e4
  exact fun i => congrFun this i
theorem wt_ex (hA : ∀ z (hz : ∀ a, ‖z a‖ = 1), A * ExteriorTensorAction c (tz z hz) = diagonal (fun q => ∏ c, z c ^ m q c) * A)
    (h1 : A * A' = 1) (h2 : A' * A = 1) {q} (hq : ∀ i, k i + m q i = 0) : ∃ v, v ≠ 0 ∧ HasTorusWeight c k v := by
  have hu : A *ᵥ (A' *ᵥ Pi.single q 1) = Pi.single q 1 := by rw [mulVec_mulVec, h1, one_mulVec]
  have inj : ∀ u u' : Finset (ιP N) × δ → ℂ, A *ᵥ u = A *ᵥ u' → u = u' := fun u u' e => by
    have := congrArg (A' *ᵥ ·) e
    simpa only [mulVec_mulVec, h2, one_mulVec] using this
  refine ⟨A' *ᵥ Pi.single q 1, fun e => ?_, fun z hz => ?_⟩
  · rw [e, mulVec_zero] at hu
    have := congrFun hu q
    simp at this
  · have h0 : ∀ i, z i ≠ 0 := fun i e => by simpa [e] using hz i
    have e1 : ExteriorTensorAction c (tz z hz) *ᵥ (A' *ᵥ Pi.single q 1) = (∏ i, z i ^ m q i) • (A' *ᵥ Pi.single q 1) := by
      refine inj _ _ ?_
      rw [mulVec_mulVec, hA, ← mulVec_mulVec, hu, mulVec_smul, hu]
      funext p
      rw [mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
      by_cases e : p = q
      · subst e; rfl
      · simp [e]
    rw [e1, smul_smul]
    have e2 : (∏ j, z j ^ k j) * ∏ i, z i ^ m q i = 1 := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun i _ => ?_
      rw [← zpow_add₀ (h0 i), hq i, zpow_zero]
    rw [e2, one_smul]
variable {d d' : ℕ}
theorem deg_ne {B1 : Matrix (Fin d) (Fin d) ℂ} {B2 : Matrix (Fin d') (Fin d') ℂ}
    {A : Matrix (Finset (ιP N) × (Fin d × Fin d')) (Finset (ιP N) × (Fin d × Fin d')) ℂ}
    (h : InverseBasisChangeMatrix B1 B2 * A = 1) {v} {q} (hq : v q ≠ 0) : ∃ q', q'.1.card = q.1.card ∧ (A *ᵥ v) q' ≠ 0 := by
  by_contra hn0
  have hn : ∀ q' : Finset (ιP N) × (Fin d × Fin d'), q'.1.card = q.1.card → (A *ᵥ v) q' = 0 :=
    fun q' h => by_contra fun e => hn0 ⟨q', h, e⟩
  apply hq
  have e : v = InverseBasisChangeMatrix B1 B2 *ᵥ (A *ᵥ v) := by rw [mulVec_mulVec, h, one_mulVec]
  rw [e]
  refine Finset.sum_eq_zero fun q' _ => ?_
  by_cases hc : q'.1.card = q.1.card
  · simp only [hn q' hc, mul_zero]
  · have : Lam (ReindexedInverseMatrix N) q.1 q'.1 = 0 := Lam_deg' _ _ _ (Ne.symm hc)
    simp [InverseBasisChangeMatrix, kroneckerMap_apply, this]
end AutomorphicCohomology.TorusWeightDegree
end
end
section
open Matrix Complex
open scoped Kronecker Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology.TorusWeightDiagonal
open AutomorphicRepresentationsGL LocalHarmonicAnalysis UnitaryBaseChange UnitaryBaseChange.Sy UnitaryBaseChange.ExteriorWeightCohomology UnitaryBaseChange.ExteriorMultiplicationMatrices UnitaryTraceFormula.WeylCharacterFormula₂ AutomorphicCohomology.ComplexPlaceStatements AutomorphicCohomology.PermutedWeightBasis AutomorphicCohomology.TorusWeightExponents AutomorphicCohomology.TorusWeightDegree
theorem wtA_holds : WtA := by
  intro N d d' a b ξ ξ' s c k π ha hb hc hk
  obtain ⟨B1, B1', x, k1, p1, p1', x0, xa, xs, t1⟩ := perm_basis ha π
  obtain ⟨B2, B2', y, k2, p2, p2', y0, ya, ys, t2⟩ := perm_basis hb (π.trans Fin.revPerm)
  have hA := core hc p1 p1' p2 p2' t1 t2
  have hK : ∀ i, - k i = a (π i) - b (π i).rev + twoRhoArrangement π i := fun i => by
    rw [hk i, twoRhoArrangement]; ring
  refine ⟨?_, fun v q hv hq => ?_⟩
  · refine wt_ex hA (weightBasisChange_mul_Ai p1' p2') (ai_mul_am_eq_one p1 p2)
      (q := ((positivePairs (twoRhoArrangement π)).map (eN N).symm.toEmbedding, k1, k2)) fun i => ?_
    have e : ((positivePairs (twoRhoArrangement π)).map (eN N).symm.toEmbedding).map (eN N).toEmbedding = positivePairs (twoRhoArrangement π) := by
      ext p
      constructor
      · intro h
        obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 h
        obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hu
        simpa using hw
      · intro h
        exact Finset.mem_map.2 ⟨(eN N).symm p, Finset.mem_map.2 ⟨p, h, rfl⟩, by simp⟩
    have y1 := y0 i
    simp only [Equiv.trans_apply, Fin.revPerm_apply] at y1
    have e2 := twoRhoArrangement_wt π i
    have e3 := hK i
    simp only [mm, e, x0, y1]
    omega
  · obtain ⟨q', hc', hu⟩ := deg_ne (ai_mul_am_eq_one p1 p2) hq
    have w := wt_ne hA hv hu
    set S := q'.1.map (eN N).toEmbedding with hS
    have w' : ∀ i, wtS S i + x q'.2.1 i - y q'.2.2 i = a (π i) - b (π i).rev + twoRhoArrangement π i := fun i => by
      have e4 : k i + (wtS S i + x q'.2.1 i - y q'.2.2 i) = 0 := w i
      have e3 := hK i
      omega
    have hX : ∑ i, x q'.2.1 i * rr N (π i) ≤ pr a (rr N) := xa _ _ strictAnti_rr.antitone
    have hY : ∑ i, y q'.2.2 i * rr N (π i).rev ≤ pr b (rr N) := ya _ _ strictAnti_rr.antitone
    obtain ⟨fX, fY⟩ := force π S hX hY w'
    have k1e : q'.2.1 = k1 := by
      by_contra hn
      have : ∑ i, x q'.2.1 i * rr N (π i) < pr a (rr N) := xs _ hn _ strictAnti_rr
      omega
    have k2e : q'.2.2 = k2 := by
      by_contra hn
      have : ∑ i, y q'.2.2 i * rr N (π i).rev < pr b (rr N) := ys _ hn _ strictAnti_rr
      omega
    have hw : ∀ i, wtS S i = twoRhoArrangement π i := fun i => by
      have e1 := w' i
      have y1 := y0 i
      simp only [Equiv.trans_apply, Fin.revPerm_apply] at y1
      rw [k1e, k2e, x0, y1] at e1
      omega
    have hcard : S.card = q.1.card := by rw [hS, Finset.card_map, hc']
    rw [← hcard]
    exact card_bd π S hw
end AutomorphicCohomology.TorusWeightDiagonal
end
end
section
open Matrix Complex Module
open scoped ComplexConjugate InnerProductSpace Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
open UnitaryBaseChange UnitaryBaseChange.Wt AutomorphicCohomology.CasimirEigenKFinite AutomorphicCohomology.CasimirScalarDensity AutomorphicCohomology.GelfandTranspose
open AutomorphicRepresentationsGL hiding ev
open AutomorphicRepresentationsGL.Loc AutomorphicRepresentationsGL.BadulescuRenardClassification LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.E LocalHarmonicAnalysis.NumberFieldFlath
namespace AutomorphicCohomology.AdjointEntrySymmetry
theorem adj_ent {n : ℕ} (σ : SymplecticTransfer.URep (GL (Fin n) ℂ)) (a b : Fin n) (x y : KFiniteVectorSpace σ) :
    ⟪holomorphicPartMatrix (A := End ℂ (KFiniteVectorSpace σ)) (RealLieAction σ) a b x, y⟫_ℂ = ⟪x, antiholomorphicPartMatrix (A := End ℂ (KFiniteVectorSpace σ)) (NegTransposeComposite (RealLieAction σ)) b a y⟫_ℂ := by
  rw [antiE_dt, LinearMap.neg_apply, inner_neg_right, holE_eq_holomorphicPart, Hm_apply₂, antiE_eq_antiholomorphicPart, Am_ap]
  simp only [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.add_apply, inner_smul_left, inner_smul_right,
    inner_sub_left, inner_add_right, realLieAction_ap, D_skew]
  have c2 : (starRingEnd ℂ) (2 : ℂ) = 2 := map_ofNat _ 2
  simp
  rw [c2]
  ring
theorem S_t {n : ℕ} (σ : SymplecticTransfer.URep (GL (Fin n) ℂ)) {k : Fin n → ℤ} {u : Fin n → ℂ} {S : PP k u →ₗ[ℂ] KFiniteVectorSpace σ}
    (s2 : ∀ X f, S (DD (gk (ch k u)) X f) = DL σ X (S f)) (m) (v) :
    S ((Et k u ^ m).trace v) = ((antiholomorphicPartMatrix (A := End ℂ (KFiniteVectorSpace σ)) (NegTransposeComposite (RealLieAction σ))) ^ m).trace (S v) := by
  have hE : ∀ a' b' v', S (Et k u a' b' v') = antiholomorphicPartMatrix (A := End ℂ (KFiniteVectorSpace σ)) (NegTransposeComposite (RealLieAction σ)) a' b' (S v') := fun a' b' v' => by
    have := intertwines_antiE (D := RealLinearDerivedAction (gk (ch k u))) (D' := RealLieAction σ) S s2 b' a' v'
    have e1 : Et k u a' b' = -antiholomorphicPartMatrix (A := End ℂ (PP k u)) (RealLinearDerivedAction (gk (ch k u))) b' a' := antiE_dt _ a' b'
    rw [e1, antiE_dt, LinearMap.neg_apply, LinearMap.neg_apply, map_neg, this]
  exact intertwine_trace_pow S hE m v
theorem sym_of {n : ℕ} (σ : SymplecticTransfer.URep (GL (Fin n) ℂ)) {k : Fin n → ℤ} {u : Fin n → ℂ} {a : σ.E} (ha : a ≠ 0)
    (hm : Maps (MonoidHom.id _) (Submodule.span ℂ (principalSeriesKFinite fun i => chC (k i) (u i))) (MatrixCoefficientModule σ a)) (m : ℕ) :
    UnitaryWhittaker.pp (fun i => starRingEnd ℂ (u i + (k i : ℂ) / 2)) m = UnitaryWhittaker.pp (lt k u) m := by
  have h1 := (eig_of σ ha hm).1
  obtain ⟨T, t, f, hf, f0⟩ := hm
  rw [span_principalSeriesKFinite] at t hf
  obtain ⟨S, s1, s2⟩ := S_ex σ (k := k) (u := u) ha t
  have w0 : S ⟨f, hf⟩ ≠ 0 := fun e => f0 (by rw [← s1 ⟨f, hf⟩, e, map_zero])
  have hS : ((antiholomorphicPartMatrix (A := End ℂ (KFiniteVectorSpace σ)) (NegTransposeComposite (RealLieAction σ))) ^ m).trace (S ⟨f, hf⟩) = UnitaryWhittaker.pp (lt k u) m • S ⟨f, hf⟩ := by
    rw [← S_t σ s2, trace_et_pow_apply, map_smul]
  have := adj_tr (adj_ent σ) m (S ⟨f, hf⟩) (S ⟨f, hf⟩)
  rw [h1 m, hS, inner_smul_left, inner_smul_right] at this
  rw [← conj_pp_eq_pp_conj]
  exact mul_right_cancel₀ (inner_self_ne_zero.2 w0) this
end AutomorphicCohomology.AdjointEntrySymmetry
namespace AutomorphicCohomology.CasimirSymmetry
open AutomorphicCohomology.AdjointEntrySymmetry
theorem casimir_statement_holds : AutomorphicCohomology.ComplexPlaceStatements.CasimirEigenvalue₃ := fun N Y u₀ k r h0 hm hr =>
  casSc_of Y r fun v => by
    rw [hr]
    exact casimir_apply_kFinite Y (k := k) (u := fun _ => 0) h0 hm v
theorem symU_holds : AutomorphicCohomology.ComplexPlaceStatements.UnitaryInfinitesimalHermitian := by
  rintro N Y u₀ φ h0 ⟨b, -, rfl, hm⟩
  have e := sym_of Y (k := fun i => (b i).1) (u := fun i => (b i).2) h0 hm
  have e3 := UnitaryBaseChange.Wt.multiset_eq_of_powerSum_eq₃ e
  have e4 : Finset.univ.val.map (lt (fun i => (b i).1) fun i => (b i).2) =
      Finset.univ.val.map fun i => -((b i).2 - ((b i).1 : ℂ) / 2) := by
    rw [show lt (fun i => (b i).1) (fun i => (b i).2) =
      (fun i => -((b i).2 - ((b i).1 : ℂ) / 2)) ∘ (Fin.revPerm : Equiv.Perm (Fin N)) from rfl, ← Multiset.map_map,
      Multiset.map_univ_val_equiv]
  have e5 := congrArg (Multiset.map (starRingEnd ℂ)) (e3.trans e4)
  simp only [Multiset.map_map, Function.comp_def, Complex.conj_conj, map_neg] at e5
  simpa only [AutomorphicRepresentationsGL.pz, AutomorphicRepresentationsGL.antiholomorphicExponents, Multiset.map_map, Function.comp_def, Complex.star_def] using e5
end AutomorphicCohomology.CasimirSymmetry
end
end
section
open Matrix Complex Module Filter Topology MeasureTheory
open scoped ComplexConjugate Kronecker ContDiff Matrix.Norms.Operator InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace AutomorphicCohomology.GelfandInvariantCochain
open UnitaryBaseChange UnitaryBaseChange.Wt UnitaryBaseChange.Sy
variable {N : ℕ} (π : LocalHarmonicAnalysis.UnitaryContinuousRep (GL (Fin N) ℂ)) (c : ℝ)
def mt (X : Sy.M N) : (complexGLSymmetricSpace N).g := ⟨X, Submodule.mem_top⟩
def V : Submodule ℂ (SmoothVectorEstimates.SmoothVectors₄ (complexGLSymmetricSpace N) π) := (SmoothVectorEstimates.WeakCasimirEigenspace (complexGLSymmetricSpace N) π c).comap (SmoothVectorEstimates.SmoothVectors₄ (complexGLSymmetricSpace N) π).subtype
theorem symGL_dL_mem_zc {v : π.E} (hs : v ∈ SmoothVectorEstimates.SmoothVectors₄ (complexGLSymmetricSpace N) π) (hz : v ∈ SmoothVectorEstimates.WeakCasimirEigenspace (complexGLSymmetricSpace N) π c) (Z) :
    (complexGLSymmetricSpace N).DL π Z v ∈ SmoothVectorEstimates.WeakCasimirEigenspace (complexGLSymmetricSpace N) π c := by
  have h := (SmoothVectorEstimates.hD0 hs Z).tendsto_slope_zero
  refine (SmoothVectorEstimates.CI_Zc (S := complexGLSymmetricSpace N) (π := π) c).1.mem_of_tendsto h (.of_forall fun t => ?_)
  have e : ∀ (r : ℝ) (y : π.E), r • y = (r : ℂ) • y := fun r y => by simp
  rw [e]
  refine Submodule.smul_mem _ _ (Submodule.sub_mem _ ?_ ?_)
  · exact (SmoothVectorEstimates.CI_Zc (S := complexGLSymmetricSpace N) (π := π) c).2 _ _ hz
  · exact (SmoothVectorEstimates.CI_Zc (S := complexGLSymmetricSpace N) (π := π) c).2 _ _ hz
theorem D_mem (X : Sy.M N) : ∀ v ∈ V π c, SmoothVectorEstimates.D (complexGLSymmetricSpace N) π (mt X) v ∈ V π c := fun v hv => symGL_dL_mem_zc π c v.2 hv _
theorem symGL_dL_mt_add {v : π.E} (hs : v ∈ SmoothVectorEstimates.SmoothVectors₄ (complexGLSymmetricSpace N) π) (X X' : Sy.M N) :
    (complexGLSymmetricSpace N).DL π (mt (X + X')) v = (complexGLSymmetricSpace N).DL π (mt X) v + (complexGLSymmetricSpace N).DL π (mt X') v := by
  obtain ⟨D', B, -, h2, -⟩ := SmoothVectorEstimates.jet hs
  rw [h2, h2, h2]
  exact map_add D' X X'
theorem symGL_dL_mt_smul {v : π.E} (hs : v ∈ SmoothVectorEstimates.SmoothVectors₄ (complexGLSymmetricSpace N) π) (r : ℝ) (X : Sy.M N) :
    (complexGLSymmetricSpace N).DL π (mt (r • X)) v = (r : ℂ) • (complexGLSymmetricSpace N).DL π (mt X) v := by
  obtain ⟨D', B, -, h2, -⟩ := SmoothVectorEstimates.jet hs
  rw [h2, h2]
  have : D' (r • X) = r • D' X := map_smul D' r X
  simpa [mt] using this
def LieAlgebraAction : Sy.M N →ₗ[ℝ] End ℂ (V π c) :=
  reR (fun X : Sy.M N => ((SmoothVectorEstimates.D (complexGLSymmetricSpace N) π (mt X)).restrict (D_mem π c X) : End ℂ (V π c)))
    (fun X X' => LinearMap.ext fun v => Subtype.ext (Subtype.ext (symGL_dL_mt_add π v.1.2 X X')))
    fun r X => LinearMap.ext fun v => Subtype.ext (Subtype.ext (by
      have h := symGL_dL_mt_smul π v.1.2 r X
      rw [Complex.coe_smul] at h
      exact h))
theorem dV_val_eq_dL (X) (v : V π c) : (LieAlgebraAction π c X v).1.1 = (complexGLSymmetricSpace N).DL π (mt X) v.1.1 := rfl
theorem lieR_dV : IsRealLieHom (A := End ℂ (V π c)) (LieAlgebraAction π c) := fun X X' => LinearMap.ext fun v => Subtype.ext (Subtype.ext (by
  obtain ⟨D', B, h1, h2, h3⟩ := SmoothVectorEstimates.jet v.1.2
  have e : (LieAlgebraAction π c (X * X' - X' * X) v).1.1 = D' (X * X' - X' * X) := by rw [dV_val_eq_dL, h2]; rfl
  simp only [Module.End.mul_apply, LinearMap.sub_apply, Submodule.coe_sub, e, dV_val_eq_dL, h3]
  rw [h1 (mt X) (mt X'), map_sub]
  show D' (X * X') - D' (X' * X) = _
  abel))
section gen
variable {δ : Type} [Fintype δ] [DecidableEq δ] (w : (complexGLSymmetricSpace N).CoefficientSystem δ) (dW : Sy.M N →ₗ[ℝ] Matrix δ δ ℂ) (hw : ∀ Z, w.dW Z = dW Z.1)
theorem subtype_dV (X : Sy.M N) (Z : (complexGLSymmetricSpace N).g) (h : Z.1 = X) (v : V π c) : (V π c).subtype (LieAlgebraAction π c X v) = SmoothVectorEstimates.D (complexGLSymmetricSpace N) π Z ((V π c).subtype v) := by
  obtain ⟨Z, hZ⟩ := Z
  subst h
  exact Subtype.ext (dV_val_eq_dL π c Z v)
def SmoothCochain (x : Finset (ιP N) × δ → V π c) : Finset (ιP N) × δ → SmoothVectorEstimates.SmoothVectors₄ (complexGLSymmetricSpace N) π := fun p => (x p).1
theorem sub_inj : Function.Injective (V π c).subtype := Subtype.val_injective
theorem invariant_iff_smoothCochain_sum_eq_zero (x) (a) : matrixTensorOperator 1 (LieAlgebraAction π c (SkewHermitianBasisMatrix a)) x + matrixTensorOperator ((1 : Matrix (Finset (ιP N)) (Finset (ιP N)) ℂ) ⊗ₖ w.dW ((complexGLSymmetricSpace N).X a) + dLam ((cc a).map Complex.ofReal) ⊗ₖ (1 : Matrix δ δ ℂ)) 1 x = 0 ↔
    SmoothVectorEstimates.LeftKroneckerOperator δ _ (dLam ((cc a).map Complex.ofReal)) (SmoothCochain π c x) + SmoothVectorEstimates.aa π w ((complexGLSymmetricSpace N).X a) (SmoothCochain π c x) = 0 :=
  inv_gen w (V π c).subtype (sub_inj π c) (LieAlgebraAction π c (SkewHermitianBasisMatrix a)) ((complexGLSymmetricSpace N).X a) (subtype_dV π c _ _ (X1 a))
    (dLam ((cc a).map Complex.ofReal)) x
include hw in
theorem invariant_iff_forall_smoothCochain_eq_zero (x) : (generalLinearCartanBases N).Inv (LieAlgebraAction π c) dW x ↔
    ∀ a, SmoothVectorEstimates.LeftKroneckerOperator δ _ (dLam ((cc a).map Complex.ofReal)) (SmoothCochain π c x) + SmoothVectorEstimates.aa π w ((complexGLSymmetricSpace N).X a) (SmoothCochain π c x) = 0 := by
  rw [Inv_def]
  refine forall_congr' fun a => ?_
  have e : dW ((generalLinearCartanBases N).X a) = w.dW ((complexGLSymmetricSpace N).X a) := (hw ((complexGLSymmetricSpace N).X a)).symm
  rw [e]
  exact invariant_iff_smoothCochain_sum_eq_zero π c w x a
include hw in
theorem smoothCochain_d_eq_dd (x) : SmoothCochain π c ((generalLinearCartanBases N).d (LieAlgebraAction π c) dW x) = SmoothVectorEstimates.dd π w (SmoothCochain π c x) := by
  have := d_gen w (V π c).subtype (fun i => LieAlgebraAction π c (HermitianBasisMatrix₂ i)) (fun i => subtype_dV π c _ _ (Y1 i)) x
  simp only [hw, Y1] at this
  exact this
theorem fv_injective : Function.Injective (SmoothCochain (δ := δ) π c) := fun x y e => funext fun p => Subtype.ext (congrFun e p)
include hw in
theorem closedV (hc : w.cas = c) (x) (hi : (generalLinearCartanBases N).Inv (LieAlgebraAction π c) dW x) : (generalLinearCartanBases N).d (LieAlgebraAction π c) dW x = 0 := by
  have := complexGL_haar_isMulRightInvariant N (Measure.haar : Measure (GL (Fin N) ℂ))
  have hx : SmoothCochain π c x ∈ SmoothVectorEstimates.SmoothInvariantCochains π w := csInf N _ w π _ hw _ ((invariant_iff_forall_smoothCochain_eq_zero π c w dW hw x).1 hi)
  have h := SmoothVectorEstimates.lap w hx
  have e : (w.cas : ℂ) • SmoothCochain π c x - SmoothVectorEstimates.PP _ _ (SmoothVectorEstimates.CasimirOnSmoothVectors (complexGLSymmetricSpace N) π) (SmoothCochain π c x) = 0 := by
    funext p
    apply Subtype.ext
    have := SmoothVectorEstimates.casimir_eq_smul_of_mem_Zc (S := complexGLSymmetricSpace N) (π := π) (Measure.haar : Measure (GL (Fin N) ℂ)) (v := (x p).1) (c := c) (x p).2
    simp only [SmoothVectorEstimates.PP_apply₂, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, Submodule.coe_sub, Submodule.coe_smul, Submodule.coe_zero]
    rw [hc]
    exact sub_eq_zero.2 this.symm
  rw [e, map_zero] at h
  have z := (SmoothVectorEstimates.eq_zero_of_inner_self_add_eq_zero h.symm).2
  apply fv_injective π c
  rw [smoothCochain_d_eq_dd π c w dW hw, z]
  funext p
  rfl
include hw in
theorem gelfand_invariants_casimir_eigenspace (hc : w.cas = c) (hL : IsRealLieHom (A := Matrix _ _ ℂ) dW) (lam lam' : Fin N → ℂ)
    (v : ∀ m, ((-(holomorphicPartMatrix (A := Matrix _ _ ℂ) dW)ᵀ) ^ m).trace = UnitaryWhittaker.pp lam m • 1 ∧ ((-(antiholomorphicPartMatrix (A := Matrix _ _ ℂ) dW)ᵀ) ^ m).trace = UnitaryWhittaker.pp lam' m • 1)
    (x : Finset (ιP N) × δ → V π c) (hx : SmoothCochain π c x ∈ SmoothVectorEstimates.SmoothInvariantCochains π w) (m : ℕ) (p) :
    ((holomorphicPartMatrix (A := End ℂ (V π c)) (LieAlgebraAction π c)) ^ m).trace (x p) = UnitaryWhittaker.pp lam m • x p ∧
    ((antiholomorphicPartMatrix (A := End ℂ (V π c)) (LieAlgebraAction π c)) ^ m).trace (x p) = UnitaryWhittaker.pp lam' m • x p := by
  have hi : (generalLinearCartanBases N).Inv (LieAlgebraAction π c) dW x := (invariant_iff_forall_smoothCochain_eq_zero π c w dW hw x).2 fun b =>
    (congrArg (· + _) (SmoothVectorEstimates.X_id w hx b)).trans (neg_add_cancel _)
  obtain ⟨S', q⟩ := p
  obtain ⟨w1', w2⟩ := w1 (Fin N) _ _ δ _ (generalLinearCartanBases N) (LieAlgebraAction π c) dW (lieR_dV π c) hL (closedV π c w dW hw hc) x hi m S' q
  obtain ⟨v1, v2⟩ := v m
  rw [v1] at w1'
  rw [v2] at w2
  refine ⟨w1'.trans ?_, w2.trans ?_⟩ <;>
  · simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, ite_smul, zero_smul]
    simp
end gen
end AutomorphicCohomology.GelfandInvariantCochain
end
end
