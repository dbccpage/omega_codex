import Gln.Functoriality.SmallRank.RealGroups.ComplexGLnCohomology.CasimirTensors
import Gln.Functoriality.SmallRank.AutomorphicForms.GL2Eisenstein.ComplexBorelSubgroup
import Gln.Reciprocity.RegularWeight.AutomorphicForms.QuasiSplitUnitary.ParabolicSubgroups
import Gln.Functoriality.SmallRank.AutomorphicForms.CohomologyGL2.Main
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.KernelConvolution
import Gln.Functoriality.SmallRank.RealGroups.LocallySymmetricDeRham.SmoothLocalSections
import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.Main
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.SeparatingWeights
import Gln.Functoriality.SmallRank.RealGroups.ComplexGLnCohomology.ArchimedeanComponent
section
open Matrix Complex Module Filter Topology
open scoped ComplexConjugate Kronecker ContDiff Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology.ConjugateCoefficientDerivative
open AutomorphicRepresentationsGL hiding ev
open AutomorphicRepresentationsGL.Loc UnitaryBaseChange UnitaryBaseChange.Sy UnitaryBaseChange.Wt
variable {n d e : ℕ}
abbrev cg (g : GL (Fin n) ℂ) : GL (Fin n) ℂ := Matrix.GeneralLinearGroup.map (starRingEnd ℂ) g
def cM (Z : M n) : M n := Zᴴᵀ
theorem cM_ap (Z : M n) (a b) : cM Z a b = star (Z a b) := by simp [cM, transpose_apply, conjTranspose_apply]
theorem cg_val (g : GL (Fin n) ℂ) : (cg g).val = cM g.val := by
  ext a b
  rw [cM_ap]
  rfl
theorem cg_exp (Z : M n) (t : ℝ) : cg (matrixExpGL Z t) = matrixExpGL (cM Z) t := Units.ext (by
  rw [cg_val, expG_val, expG_val, cM, cM, ← Matrix.exp_conjTranspose, ← Matrix.exp_transpose]
  congr 1
  ext a b
  simp [transpose_apply, conjTranspose_apply])
def conjEntriesCLM : M n →L[ℝ] M n := LinearMap.toContinuousLinearMap
  { toFun := cM
    map_add' := fun X Y => by ext a b; simp [cM_ap]
    map_smul' := fun r X => by ext a b; simp [cM_ap] }
theorem conjEntriesCLM_apply (Z : M n) : conjEntriesCLM Z = cM Z := rfl
theorem cM_unit {X : M n} (h : IsUnit X) : IsUnit (cM X) := by
  obtain ⟨u, rfl⟩ := h
  rw [← cg_val]
  exact (cg u).isUnit
def chi (s : ℝ) : GL (Fin n) ℂ →* ℂ where
  toFun g := ((‖g.val.det‖ ^ s : ℝ) : ℂ)
  map_one' := by simp
  map_mul' x y := by
    rw [Units.val_mul, Matrix.det_mul, norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
    push_cast
    rfl
theorem chi_ap (s : ℝ) (g : GL (Fin n) ℂ) : chi s g = ((‖g.val.det‖ ^ s : ℝ) : ℂ) := rfl
def normDetRpow (s : ℝ) (x : Fin n → Fin n → ℂ) : ℂ := ((‖(Matrix.of x).det‖ ^ s : ℝ) : ℂ)
theorem contDiffOn_normDetRpow (s : ℝ) : ContDiffOn ℝ ∞ (normDetRpow (n := n) s) (InvertibleMatrixSet ℂ (Fin n)) := fun x hx => by
  have hd : ContDiffAt ℝ ∞ (fun x : Fin n → Fin n → ℂ => (Matrix.of x).det) x := contDiff_det_matrixOf.contDiffAt
  have h1 : ContDiffAt ℝ ∞ (fun x : Fin n → Fin n → ℂ => ‖(Matrix.of x).det‖) x := hd.norm ℝ hx
  have h2 := h1.rpow_const_of_ne (p := s) (norm_ne_zero_iff.2 hx)
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp x h2).contDiffWithinAt
theorem smoothG_chi (s : ℝ) : SmoothG fun g : GL (Fin n) ℂ => chi s g := ⟨normDetRpow s, contDiffOn_normDetRpow s, fun g => rfl⟩
theorem chi_K (s : ℝ) {k : GL (Fin n) ℂ} (hk : k ∈ UnitaryMaximalCompact ℂ (Fin n)) : chi s k = 1 := by
  have h := congrArg Matrix.det (mem_unitaryMaximalCompact.1 hk)
  rw [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one] at h
  have h2 : ‖star k.val.det * k.val.det‖ = ‖(1 : ℂ)‖ := by rw [h]
  rw [norm_mul, norm_star, norm_one] at h2
  have h3 : ‖k.val.det‖ = 1 := by nlinarith [norm_nonneg k.val.det]
  rw [chi_ap, h3]
  simp
theorem cg_K {k : GL (Fin n) ℂ} (hk : k ∈ UnitaryMaximalCompact ℂ (Fin n)) : cg k ∈ UnitaryMaximalCompact ℂ (Fin n) := by
  refine mem_unitaryMaximalCompact.2 ?_
  have h := mem_unitaryMaximalCompact.1 hk
  have h2 := congrArg cM h
  have e : ∀ X Y : M n, cM (X * Y) = cM X * cM Y := fun X Y => by
    ext a b; simp [cM_ap, Matrix.mul_apply]
  have e1 : cM (1 : M n) = 1 := by ext a b; simp [cM_ap, one_apply, apply_ite]
  rw [e, e1] at h2
  rw [cg_val]
  refine Eq.trans ?_ h2
  congr 1
def TwistedTensorCoefficient (s : ℝ) (ξ : GL (Fin n) ℂ →* WeilDeligneTheory.Mat d ℂ) (ξ' : GL (Fin n) ℂ →* WeilDeligneTheory.Mat e ℂ) :
    GL (Fin n) ℂ →* Matrix (Fin d × Fin e) (Fin d × Fin e) ℂ where
  toFun g := chi s g • (ξ g ⊗ₖ ξ' (cg g))
  map_one' := by simp
  map_mul' x y := by
    have c : cg (x * y) = cg x * cg y := map_mul _ _ _
    rw [map_mul, map_mul, c, map_mul, mul_kronecker_mul, smul_mul_smul_comm]
variable {ξ : GL (Fin n) ℂ →* WeilDeligneTheory.Mat d ℂ} {ξ' : GL (Fin n) ℂ →* WeilDeligneTheory.Mat e ℂ}
theorem Wc_apply (s : ℝ) (g) : TwistedTensorCoefficient s ξ ξ' g = chi s g • (ξ g ⊗ₖ ξ' (cg g)) := rfl
theorem Wc_entry_eventuallyEq_contDiff (h : Alg ξ) (h' : Alg ξ') (s : ℝ) (p q) (x : GL (Fin n) ℂ) : ∃ F : M n → ℂ, ContDiff ℝ (⊤ : ℕ∞) F ∧
    ∀ᶠ y in 𝓝 x, TwistedTensorCoefficient s ξ ξ' y p q = F ((complexGLSymmetricSpace n).r y) := by
  obtain ⟨F₁, a1, a2, -⟩ := exists_contDiffOn_alg_entry h p.1 q.1
  obtain ⟨F₂, b1, b2, -⟩ := exists_contDiffOn_alg_entry h' p.2 q.2
  have op : IsOpen {X : M n | IsUnit X} := Units.isOpen
  have c0 : ContDiffOn ℝ ∞ (fun X : M n => normDetRpow s (matrixEntriesCLM X)) {X | IsUnit X} :=
    (contDiffOn_normDetRpow s).comp matrixEntriesCLM.contDiff.contDiffOn fun X hX => ((Matrix.isUnit_iff_isUnit_det X).1 hX).ne_zero
  have c2 : ContDiffOn ℝ ∞ (fun X : M n => F₂ (conjEntriesCLM X)) {X | IsUnit X} :=
    b1.comp conjEntriesCLM.contDiff.contDiffOn fun X hX => cM_unit hX
  obtain ⟨F, f1, f2⟩ := loc_ext op (f := fun X => normDetRpow s (matrixEntriesCLM X) * (F₁ X * F₂ (conjEntriesCLM X)))
    (c0.mul (a1.mul c2)) (x := x.val) x.isUnit
  refine ⟨F, f1, ?_⟩
  have c : Filter.Tendsto (complexGLSymmetricSpace n).r (𝓝 x) (𝓝 x.val) := ((complexGLSymmetricSpace n).emb.continuous).tendsto x
  filter_upwards [c.eventually f2] with y hy
  rw [← hy]
  show (chi s y • (ξ y ⊗ₖ ξ' (cg y))) p q = normDetRpow s (matrixEntriesCLM y.val) * (F₁ y.val * F₂ (cM y.val))
  rw [Matrix.smul_apply, kroneckerMap_apply, a2, b2, cg_val]
  rfl
def ph (s : ℝ) (Z : M n) : ℂ := deriv (fun t : ℝ => chi s (matrixExpGL Z t)) 0
theorem hasDerivAt_chi_expG (s : ℝ) (Z : M n) : HasDerivAt (fun t : ℝ => chi s (matrixExpGL Z t)) (ph s Z) 0 := by
  have := hasDerivAt_lD_of_smoothG (smoothG_chi (n := n) s) Z 1
  simp only [one_mul] at this
  exact this.differentiableAt.hasDerivAt
theorem ph_of_hermitian (s : ℝ) {Y : M n} (hY : Yᴴ = Y) : ph s Y = ((s * Y.trace.re : ℝ) : ℂ) := by
  have e : ∀ t : ℝ, chi s (matrixExpGL Y t) = ((Real.exp (t * (s * Y.trace.re)) : ℝ) : ℂ) := fun t => by
    have q : (matrixExpGL Y t).val.det = Complex.exp (t * Y.trace) := LocallySymmetricDeRham.DiscreteBruhatBound.det_exp_herm hY t
    rw [chi_ap, q, Complex.norm_exp, ← Real.exp_mul]
    congr 2
    simp
    ring
  have a : HasDerivAt (fun t : ℝ => ((Real.exp (t * (s * Y.trace.re)) : ℝ) : ℂ)) ((s * Y.trace.re : ℝ) : ℂ) 0 := by
    have := (((hasDerivAt_id (0 : ℝ)).mul_const (s * Y.trace.re)).exp).ofReal_comp
    simpa using this
  exact (hasDerivAt_chi_expG s Y).unique (a.congr_of_eventuallyEq (.of_forall e))
theorem ph_eq_zero_of_skew_hermitian (s : ℝ) {X : M n} (hX : Xᴴ = -X) : ph s X = 0 := by
  have e : (fun t : ℝ => chi s (matrixExpGL X t)) = fun _ => 1 := funext fun t => chi_K s (exp_skewHermitian_mem_unitary hX t)
  rw [ph, e]
  simp
def dC (s : ℝ) (ξ : GL (Fin n) ℂ →* WeilDeligneTheory.Mat d ℂ) (ξ' : GL (Fin n) ℂ →* WeilDeligneTheory.Mat e ℂ) (Z : M n) :
    Matrix (Fin d × Fin e) (Fin d × Fin e) ℂ :=
  ph s Z • ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (1 : Matrix (Fin e) (Fin e) ℂ)) + dX ξ Z ⊗ₖ 1 + 1 ⊗ₖ dX ξ' (cM Z)
theorem hasDerivAt_Wc_expG (h : Alg ξ) (h' : Alg ξ') (s : ℝ) (Z : M n) (p q) :
    HasDerivAt (fun t : ℝ => TwistedTensorCoefficient s ξ ξ' (matrixExpGL Z t) p q) (dC s ξ ξ' Z p q) 0 := by
  have a := (hasDerivAt_chi_expG s Z).mul ((h.has Z p.1 q.1).mul (h'.has (cM Z) p.2 q.2))
  refine (a.congr_of_eventuallyEq (.of_forall fun t => ?_)).congr_deriv ?_
  · simp only [Wc_apply, cg_exp, Matrix.smul_apply, kroneckerMap_apply, smul_eq_mul]
    rfl
  · simp only [dC, Pi.mul_apply, expG_zero, map_one, Matrix.add_apply, Matrix.smul_apply, kroneckerMap_apply, smul_eq_mul]
    ring
end AutomorphicCohomology.ConjugateCoefficientDerivative
end
end
section
open Matrix Complex Module Filter Topology
open scoped ComplexConjugate Kronecker ContDiff Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology.ComplexCoefficientSystem
open AutomorphicRepresentationsGL hiding ev
open AutomorphicRepresentationsGL.Loc UnitaryBaseChange UnitaryBaseChange.Sy UnitaryBaseChange.Wt AutomorphicCohomology.ConjugateCoefficientDerivative
variable {n d e : ℕ}
section gen
variable {R : Type} [Ring R] [Algebra ℂ R] (A B : M n →ₗ[ℂ] R)
def TT (L : M n →ₗ[ℂ] R) : R := ∑ c, ∑ f, L (single f c 1) * L (single c f 1)
theorem sqY (hc : ∀ Z Z', B Z' * A Z = A Z * B Z') (φ : ℂ) (Z : M n) :
    (φ • (1 : R) + A Z + B Z) * (φ • (1 : R) + A Z + B Z) =
      (φ * φ) • (1 : R) + (2 : ℂ) • (φ • A Z) + (2 : ℂ) • (φ • B Z) + A Z * A Z + B Z * B Z + (2 : ℂ) • (A Z * B Z) := by
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul, hc]
  module
theorem sqX (hc : ∀ Z Z', B Z' * A Z = A Z * B Z') (Z : M n) :
    (A Z - B Z) * (A Z - B Z) = A Z * A Z + B Z * B Z - (2 : ℂ) • (A Z * B Z) := by
  simp only [sub_mul, mul_sub, hc]
  module
theorem casimir_sum_expansion (hc : ∀ Z Z', B Z' * A Z = A Z * B Z') (φ : ιP n → ℂ) :
    ∑ i, (φ i • (1 : R) + A (HermitianBasisMatrix₂ i) + B (HermitianBasisMatrix₂ i)) * (φ i • (1 : R) + A (HermitianBasisMatrix₂ i) + B (HermitianBasisMatrix₂ i)) -
      ∑ b, (A (SkewHermitianBasisMatrix b) - B (SkewHermitianBasisMatrix b)) * (A (SkewHermitianBasisMatrix b) - B (SkewHermitianBasisMatrix b)) =
    (∑ i, φ i * φ i) • (1 : R) + (2 : ℂ) • (A (∑ i, φ i • HermitianBasisMatrix₂ i) + B (∑ i, φ i • HermitianBasisMatrix₂ i)) + (2 : ℂ) • (TT A + TT B) := by
  simp only [sqY A B hc, sqX A B hc, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.smul_sum, ← Finset.sum_smul,
    map_sum, map_smul]
  rw [sum_Yv_casimir_tensor A A, sum_Yv_casimir_tensor B B, sum_Yv_casimir_tensor A B, sum_Xv_casimir_tensor A A, sum_Xv_casimir_tensor B B, sum_Xv_casimir_tensor A B, TT, TT]
  module
end gen
def k1 : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d × Fin e) (Fin d × Fin e) ℂ where
  toFun x := x ⊗ₖ 1
  map_add' x y := add_kronecker _ _ _
  map_smul' c x := smul_kronecker _ _ _
def k2 : Matrix (Fin e) (Fin e) ℂ →ₗ[ℂ] Matrix (Fin d × Fin e) (Fin d × Fin e) ℂ where
  toFun x := 1 ⊗ₖ x
  map_add' x y := kronecker_add _ _ _
  map_smul' c x := kronecker_smul _ _ _
theorem k1_mul (x y : Matrix (Fin d) (Fin d) ℂ) : (k1 x * k1 y : Matrix (Fin d × Fin e) (Fin d × Fin e) ℂ) = k1 (x * y) := by
  show (x ⊗ₖ 1) * (y ⊗ₖ 1) = (x * y) ⊗ₖ 1
  rw [← mul_kronecker_mul]; simp
theorem k2_mul (x y : Matrix (Fin e) (Fin e) ℂ) : (k2 x * k2 y : Matrix (Fin d × Fin e) (Fin d × Fin e) ℂ) = k2 (x * y) := by
  show (1 ⊗ₖ x) * (1 ⊗ₖ y) = 1 ⊗ₖ (x * y)
  rw [← mul_kronecker_mul]; simp
theorem k21 (x : Matrix (Fin d) (Fin d) ℂ) (y : Matrix (Fin e) (Fin e) ℂ) :
    (k2 y * k1 x : Matrix (Fin d × Fin e) (Fin d × Fin e) ℂ) = k1 x * k2 y := by
  show (1 ⊗ₖ y) * (x ⊗ₖ 1) = (x ⊗ₖ 1) * (1 ⊗ₖ y)
  rw [← mul_kronecker_mul, ← mul_kronecker_mul]; simp
theorem k1_one : (k1 (1 : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d × Fin e) (Fin d × Fin e) ℂ) = 1 := by
  show _ ⊗ₖ _ = _
  simp
theorem k2_one : (k2 (1 : Matrix (Fin e) (Fin e) ℂ) : Matrix (Fin d × Fin e) (Fin d × Fin e) ℂ) = 1 := by
  show _ ⊗ₖ _ = _
  simp
def transposeLinear : M n →ₗ[ℂ] M n where
  toFun Z := Zᵀ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
theorem transposeLinear_apply (Z : M n) : transposeLinear Z = Zᵀ := rfl
abbrev pw (a : Fin n → ℤ) (m : ℕ) : ℂ := UnitaryWhittaker.pp (fun i => (a i : ℂ) + rhoB n i) m
theorem conj_powerSum (a : Fin n → ℤ) (m : ℕ) : conj (pw a m) = pw a m := by
  have e : (fun i => (a i : ℂ) + rhoB n i) = fun i => (((a i : ℝ) + (((n : ℝ) - 1) / 2 - ((i : ℕ) : ℝ)) : ℝ) : ℂ) := funext fun i => by
    simp only [rhoB]; push_cast; ring
  have := UnitaryWhittaker.conj_pp_of_real (fun i : Fin n => (a i : ℝ) + (((n : ℝ) - 1) / 2 - ((i : ℕ) : ℝ))) m
  rw [← e] at this
  exact this
variable {ξ : GL (Fin n) ℂ →* WeilDeligneTheory.Mat d ℂ} {ξ' : GL (Fin n) ℂ →* WeilDeligneTheory.Mat e ℂ} {a a' : Fin n → ℤ}
theorem one_sum : (1 : M n) = ∑ c, single c c 1 := by
  ext i j
  rw [Matrix.sum_apply, Finset.sum_eq_single i]
  · by_cases h : i = j <;> simp [one_apply, h]
  · intro b _ hb
    simp [hb]
  · simp
theorem L_one (h : DefiniteUnitaryGroup.IsHighestWeightRep a ξ) (L : M n →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ) (hL : ∀ X, L X = dX ξ X) : L 1 = pw a 1 • 1 := by
  have v := val_self h 1
  rw [pow_one] at v
  rw [← v, one_sum, map_sum]
  simp [Matrix.trace, Matrix.diag, MatrixUnitDerivativeMatrix, hL]
theorem L_two (h : DefiniteUnitaryGroup.IsHighestWeightRep a ξ) (L : M n →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ) (hL : ∀ X, L X = dX ξ X) :
    ∑ c, ∑ f, L (single f c 1) * L (single c f 1) = pw a 2 • 1 := by
  have v := val_self h 2
  rw [tr2] at v
  simpa only [MatrixUnitDerivativeMatrix, of_apply, hL] using v
def cz (a a' : Fin n → ℤ) (s : ℝ) : ℂ :=
  ((∑ i : ιP n, (s * (HermitianBasisMatrix₂ i).trace.re) * (s * (HermitianBasisMatrix₂ i).trace.re) : ℝ) : ℂ) + 2 * ((s : ℂ) * (pw a 1 + pw a' 1)) + 2 * (pw a 2 + pw a' 2)
theorem ofReal_re_casimirScalar (a a' : Fin n → ℤ) (s : ℝ) : (((cz a a' s).re : ℝ) : ℂ) = cz a a' s := by
  have h : conj (cz a a' s) = cz a a' s := by
    simp only [cz, map_add, map_mul, conj_powerSum, Complex.conj_ofReal, map_ofNat]
  obtain ⟨r, hr⟩ := Complex.conj_eq_iff_real.1 h
  rw [hr]
  simp
theorem sum_tr : ∑ i : ιP n, (((HermitianBasisMatrix₂ i).trace.re : ℝ) : ℂ) • HermitianBasisMatrix₂ i = (1 : M n) := by
  have q := sum_ip_smul_Yv_of_hermitian (n := n) (Z := 1) conjTranspose_one
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) q
  rw [Complex.coe_smul]
  congr 1
  simp [ip, hermitian_conjTranspose_Yv]
theorem casimir_eq_casimirScalar_smul (h : DefiniteUnitaryGroup.IsHighestWeightRep a ξ) (h' : DefiniteUnitaryGroup.IsHighestWeightRep a' ξ') (s : ℝ) :
    ∑ i, dC s ξ ξ' (HermitianBasisMatrix₂ i) * dC s ξ ξ' (HermitianBasisMatrix₂ i) - ∑ b, dC s ξ ξ' (SkewHermitianBasisMatrix b) * dC s ξ ξ' (SkewHermitianBasisMatrix b) = cz a a' s • 1 := by
  obtain ⟨L, hL⟩ := (hwA h).lin
  obtain ⟨L', hL'⟩ := (hwA h').lin
  let A : M n →ₗ[ℂ] Matrix (Fin d × Fin e) (Fin d × Fin e) ℂ := k1 ∘ₗ L
  let B : M n →ₗ[ℂ] Matrix (Fin d × Fin e) (Fin d × Fin e) ℂ := k2 ∘ₗ L' ∘ₗ transposeLinear
  have eY : ∀ i, dC s ξ ξ' (HermitianBasisMatrix₂ i) = ((s * (HermitianBasisMatrix₂ i).trace.re : ℝ) : ℂ) • 1 + A (HermitianBasisMatrix₂ i) + B (HermitianBasisMatrix₂ i) := fun i => by
    have c : cM (HermitianBasisMatrix₂ i) = (HermitianBasisMatrix₂ i)ᵀ := by rw [cM, hermitian_conjTranspose_Yv]
    rw [dC, ph_of_hermitian s (hermitian_conjTranspose_Yv i), c, ← hL, ← hL', one_kronecker_one]
    rfl
  have eX : ∀ b, dC s ξ ξ' (SkewHermitianBasisMatrix b) = A (SkewHermitianBasisMatrix b) - B (SkewHermitianBasisMatrix b) := fun b => by
    have c : cM (SkewHermitianBasisMatrix b) = -(SkewHermitianBasisMatrix b)ᵀ := by rw [cM, conjTranspose_Xv_eq_neg, transpose_neg]
    rw [dC, ph_eq_zero_of_skew_hermitian s (conjTranspose_Xv_eq_neg b), c, ← hL, ← hL', map_neg, zero_smul, zero_add, sub_eq_add_neg]
    exact congrArg₂ (· + ·) rfl (map_neg k2 _)
  have hc : ∀ Z Z', B Z' * A Z = A Z * B Z' := fun Z Z' => k21 _ _
  simp only [eY, eX]
  rw [casimir_sum_expansion A B hc]
  have y1 : ∑ i : ιP n, ((s * (HermitianBasisMatrix₂ i).trace.re : ℝ) : ℂ) • HermitianBasisMatrix₂ i = (s : ℂ) • (1 : M n) := by
    rw [← sum_tr, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul]
    push_cast
    rfl
  have a1 : A 1 = pw a 1 • 1 := by
    show k1 (L 1) = _
    rw [L_one h L hL, map_smul, k1_one]
  have b1 : B 1 = pw a' 1 • 1 := by
    show k2 (L' (1 : M n)ᵀ) = _
    rw [transpose_one, L_one h' L' hL', map_smul, k2_one]
  have t1 : TT A = pw a 2 • 1 := by
    have : TT A = k1 (∑ c, ∑ f, L (single f c 1) * L (single c f 1)) := by
      simp only [TT, A, LinearMap.comp_apply, k1_mul, map_sum]
    rw [this, L_two h L hL, map_smul, k1_one]
  have t2 : TT B = pw a' 2 • 1 := by
    have : TT B = k2 (∑ c, ∑ f, L' (single f c 1) * L' (single c f 1)) := by
      simp only [TT, B, LinearMap.comp_apply, k2_mul, map_sum]
      rw [Finset.sum_comm]
      simp only [transposeLinear_apply, transpose_single]
    rw [this, L_two h' L' hL', map_smul, k2_one]
  have r1 : ∑ i : ιP n, ((s * (HermitianBasisMatrix₂ i).trace.re : ℝ) : ℂ) * ((s * (HermitianBasisMatrix₂ i).trace.re : ℝ) : ℂ) =
      ((∑ i : ιP n, (s * (HermitianBasisMatrix₂ i).trace.re) * (s * (HermitianBasisMatrix₂ i).trace.re) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [y1, map_smul, map_smul, a1, b1, t1, t2, r1, cz]
  module
theorem cM_H (Z : M n) : (cM Z)ᴴ = cM Zᴴ := by
  ext a b
  simp [cM_ap, conjTranspose_apply]
theorem hermitian_conjTranspose_dC_Yv (h : Alg ξ) (h' : Alg ξ') (hu : ∀ k ∈ UnitaryMaximalCompact ℂ (Fin n), (ξ k)ᴴ * ξ k = 1)
    (hu' : ∀ k ∈ UnitaryMaximalCompact ℂ (Fin n), (ξ' k)ᴴ * ξ' k = 1) (s : ℝ) (i : ιP n) : (dC s ξ ξ' (HermitianBasisMatrix₂ i))ᴴ = dC s ξ ξ' (HermitianBasisMatrix₂ i) := by
  rw [dC, ph_of_hermitian s (hermitian_conjTranspose_Yv i), conjTranspose_add, conjTranspose_add, conjTranspose_smul, conjTranspose_kronecker,
    conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_dX h hu, conjTranspose_dX h' hu', cM_H, hermitian_conjTranspose_Yv]
  simp [conjTranspose_one]
def cfC (h : DefiniteUnitaryGroup.IsHighestWeightRep a ξ) (h' : DefiniteUnitaryGroup.IsHighestWeightRep a' ξ') (hu : ∀ k ∈ UnitaryMaximalCompact ℂ (Fin n), (ξ k)ᴴ * ξ k = 1)
    (hu' : ∀ k ∈ UnitaryMaximalCompact ℂ (Fin n), (ξ' k)ᴴ * ξ' k = 1) (s : ℝ) : (complexGLSymmetricSpace n).CoefficientSystem (Fin d × Fin e) where
  W := TwistedTensorCoefficient s ξ ξ'
  sm p q x := Wc_entry_eventuallyEq_contDiff (hwA h) (hwA h') s p q x
  dW Z := dC s ξ ξ' Z.1
  hasDerivAtCoefficient Z p q := hasDerivAt_Wc_expG (hwA h) (hwA h') s Z.1 p q
  herm i := hermitian_conjTranspose_dC_Yv (hwA h) (hwA h') hu hu' s i
  unit k hk := by
    show (TwistedTensorCoefficient s ξ ξ' k)ᴴ * TwistedTensorCoefficient s ξ ξ' k = 1
    rw [Wc_apply, chi_K s (show k ∈ UnitaryMaximalCompact ℂ (Fin n) from hk), one_smul, conjTranspose_kronecker, ← mul_kronecker_mul, hu k hk,
      hu' _ (cg_K hk)]
    simp
  cas := (cz a a' s).re
  casimirEq := by
    rw [ofReal_re_casimirScalar]
    exact casimir_eq_casimirScalar_smul h h' s
  I := 0
  I_eq x := by simp
theorem complexCoefficientSystem_W (h : DefiniteUnitaryGroup.IsHighestWeightRep a ξ) (h' : DefiniteUnitaryGroup.IsHighestWeightRep a' ξ') (hu hu') (s : ℝ) (g) :
    (cfC h h' hu hu' s).W g = ((‖g.val.det‖ ^ s : ℝ) : ℂ) • (ξ g ⊗ₖ ξ' (Matrix.GeneralLinearGroup.map (starRingEnd ℂ) g)) := rfl
theorem complexCoefficientSystem_I (h : DefiniteUnitaryGroup.IsHighestWeightRep a ξ) (h' : DefiniteUnitaryGroup.IsHighestWeightRep a' ξ') (hu hu') (s : ℝ) : (cfC h h' hu hu' s).I = 0 := rfl
end AutomorphicCohomology.ComplexCoefficientSystem
end
end
section
open Matrix UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula Filter Topology NumberField
open scoped Matrix.Norms.Operator NumberField Kronecker
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology.SymmetricSpaceCoefficients
section mod
variable {G A ι κ Gf δ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] [Fintype δ] [DecidableEq δ]
def symWithTrivialInvolution (S : Sym G A ι κ) : Sym G A ι κ :=
  { S with
    θ := MulEquiv.refl G
    θ_cont := continuous_id
    θθ := fun _ => rfl
    θK := fun _ _ => rfl
    s := 1
    hs := Or.inl rfl
    θY := fun i t => by simp
    ϑ := id
    contDiffOn_theta := contDiffOn_id
    ϑ_act := fun _ => rfl }
def cfT {S : Sym G A ι κ} (w : S.CoefficientSystem δ) : (symWithTrivialInvolution S).CoefficientSystem δ :=
  { W := w.W
    sm := w.sm
    dW := w.dW
    hasDerivAtCoefficient := w.hasDerivAtCoefficient
    herm := w.herm
    unit := w.unit
    cas := w.cas
    casimirEq := w.casimirEq
    I := 1
    I_eq := fun x => by
      show 1 * w.W x = w.W x * 1
      simp }
def glT (g : Glob G Gf) : Glob G Gf :=
  { g with
    θ := ContinuousMulEquiv.refl g.H
    aut := ⟨MeasureTheory.Measure.map_id, fun _ => Iff.rfl, fun _ _ _ => Iff.rfl⟩
    θθ := fun _ => rfl }
theorem harm_of {S : Sym G A ι κ} {w : S.CoefficientSystem δ} {g : Glob G Gf} {M : AutomorphicComparison.Rp Gf} {i} {s₀ I}
    (h : IsHarm (glT g) (cfT w) s₀ M i I) : Harm w g M i := ⟨h.inj, h.range, h.eqv, h.hm, h.span, h.closed⟩
theorem exists_harm (lg : HasCompactOpenSubgroupBasis Gf) {S : Sym G A ι κ} (w : S.CoefficientSystem δ) (g : Glob G Gf) (hS : g.SmoothedCuspFormsBounded₃ S) :
    ∃ M i, Harm w g M i := by
  obtain ⟨ex, id', sp, dc⟩ := LocallySymmetricDeRham.eulerPoincareProperties_holds
  obtain ⟨M, i, I, hH, -⟩ := UnitaryBaseChange.aut ex sp id' dc G A ι κ Gf δ (glT g) (symWithTrivialInvolution S) (cfT w) lg hS (by show (1 : Matrix δ δ ℂ) * 1 = 1; simp)
    1 id ⟨fun x => by simp [glT, symWithTrivialInvolution]; rfl, (symWithTrivialInvolution S).K.one_mem, mul_one 1⟩
  exact ⟨M, i, harm_of hH⟩
theorem isHarm_of {S : Sym G A ι κ} {w : S.CoefficientSystem δ} {g : Glob G Gf} {M : AutomorphicComparison.Rp Gf} {i} (s₀ : G) (h : Harm w g M i)
    (hI : w.I = 0) : IsHarm g w s₀ M i 0 := by
  have := g.hG; have := g.hf
  obtain ⟨I₀, hI₀, -⟩ := SimpleTraceFormula.twistedKernelTraceFormula_of_traceCalculus SimpleTraceFormula.traceCalculus_holds g.H g.Γ g.μ g.D g.𝒩 g.hD g.vol g.disc g.θ g.aut
  refine ⟨h.inj, h.range, h.eqv, ⟨I₀, hI₀, fun y => ?_⟩, h.hm, h.span, h.closed⟩
  ext p
  simp [Sym.CoefficientSystem.sθ, matrixTensorOperator, hI]
end mod
section main
open AutomorphicCohomology
attribute [local instance] TwistedTraceFormula.complexPlaceLinearOrder
theorem nonempty_complexPlace₃ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] : Nonempty (AutomorphicRepresentationsGL.CP E) := by
  obtain ⟨w⟩ : Nonempty (InfinitePlace E) := inferInstance
  exact ⟨⟨w, IsTotallyComplex.isComplex w⟩⟩
theorem pi_I_zero (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (n : ℕ) {δ : (UnitaryTraceFormula.A0 E n).I → Type} [∀ i, Fintype (δ i)] [∀ i, DecidableEq (δ i)]
    (c : ∀ i, (complexGLSymmetricSpace (n + 1)).CoefficientSystem (δ i)) (hc : ∀ i, (c i).I = 0) [LG (GiN E n)] :
    (Sym.CoefficientSystem.pi (fun _ => complexGLSymmetricSpace (n + 1)) (-1) (Or.inr rfl) (generalLinearSymmetricSpace_sign (n + 1) _) c).I = 0 := by
  obtain ⟨i₀⟩ := nonempty_complexPlace₃ E
  ext p q
  rw [Sym.CoefficientSystem.pi_I, SP.piKronecker_apply₂]
  let i₁ : (UnitaryTraceFormula.A0 E n).I := i₀
  exact Finset.prod_eq_zero (Finset.mem_univ i₁) (by show (c i₁).I (p i₁) (q i₁) = 0; rw [hc]; rfl)
theorem r_P (N : ℕ) (I : Type) [Fintype I] [LinearOrder I] : ∃ L : (I → Fin N → Fin N → ℂ) → (I → Matrix (Fin N) (Fin N) ℂ),
    ContDiff ℝ (⊤ : ℕ∞) L ∧ ∀ x : I → GL (Fin N) ℂ, (symP N I).r x = L fun i a b => (x i).val a b :=
  ⟨matrixCoordsCLM N I, (matrixCoordsCLM N I).contDiff, fun x => rfl⟩
theorem generalLinearDatumExists_aux : AutomorphicCohomology.GeneralLinearDatumExists := by
  intro E _ _ n
  obtain ⟨d⟩ := UnitaryTraceFormula.nonempty_latticeDatum E n UnitaryBaseChange.soft SimpleTraceFormula.soft SimpleTraceFormula.smoothedCuspFormsBounded₂_holds
  have := d.lgH
  have := d.lgF
  have := d.hf
  have := d.hG
  have sf := UnitaryBaseChange.soft E (UnitaryTraceFormula.StandardMatrixAlgebra E (n + 1)) (n + 1) (UnitaryTraceFormula.A0 E n) (Nat.succ_pos _)
  have lg : HasCompactOpenSubgroupBasis (GfN E n) := sf.2.2.2.2.1
  refine ⟨d.lgH, d.lgF, fun l hu => ?_⟩
  let c : ∀ i : (UnitaryTraceFormula.A0 E n).I, (complexGLSymmetricSpace (n + 1)).CoefficientSystem (l.f i) := fun i =>
    ComplexCoefficientSystem.cfC (l.hw i) (l.hw' i) (fun k hk => (hu i k hk).1) (fun k hk => (hu i k hk).2) (-l.ex)
  have st : d.g.SmoothedCuspFormsBounded₃ (SymmetricSpaceGL E n) := UnitaryTraceFormula.smooth_of_contDiff_chart d _ (r_P _ _)
  obtain ⟨M, i, hH⟩ := exists_harm lg (Sym.CoefficientSystem.pi (fun _ => complexGLSymmetricSpace (n + 1)) (-1) (Or.inr rfl) (generalLinearSymmetricSpace_sign (n + 1) _) c) d.g st
  have hM := isHarm_of 1 hH (pi_I_zero E n c fun i => rfl)
  have br := UnitaryTraceFormula.spectralComparison_latticeDatum d SimpleTraceFormula.cuspidalModelComparison_holds UnitaryBaseChange.arc CyclicBaseChange.Top.inn.smo CyclicBaseChange.Top.inn.glob RankinSelbergTheory.Main.ms RankinSelbergTheory.Main.h2 ExteriorWeightCohomology.w5 hM
  exact ⟨{ d := d, c := c, cW := fun i g => rfl, uni := hu,
           lie := @LocallySymmetricDeRham.DiscreteBruhatBound.lieM (n + 1) (UnitaryTraceFormula.A0 E n).I (UnitaryTraceFormula.A0 E n).fin (TwistedTraceFormula.complexPlaceLinearOrder E n) _ _,
           finiteAdelicGLGroupData := lg, smoothSymmetricSpaceGL := st, M := M, i := i, harm := hH, comparisonCondition := br }⟩
end main
end AutomorphicCohomology.SymmetricSpaceCoefficients
end
end
section
namespace AutomorphicCohomology
theorem generalLinearDatumExists_holds : GeneralLinearDatumExists := SymmetricSpaceCoefficients.generalLinearDatumExists_aux
end AutomorphicCohomology
end
