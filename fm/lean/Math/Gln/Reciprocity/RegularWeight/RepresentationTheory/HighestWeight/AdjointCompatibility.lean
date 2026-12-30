import Gln.Functoriality.SmallRank.RealGroups.ComplexGLnCohomology.CoefficientSystem
import Gln.Functoriality.SmallRank.RepresentationTheory.WeylCharacterFormula.StableSubspaces
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryComparison.Defs
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryComparison.HighestWeightVectors
import Gln.Reciprocity.RegularWeight.RepresentationTheory.HighestWeight.UnitaryTrick
import Gln.Reciprocity.RegularWeight.PadicGroups.SupercuspidalTypes.LatticeFiltration
import Gln.Reciprocity.RegularWeight.RepresentationTheory.HighestWeight.MinorVectors
import Gln.Functoriality.SmallRank.AutomorphicForms.ClozelConjugation.BigCell
import Gln.Functoriality.SmallRank.RealGroups.ComplexGLnCohomology.CasimirTensors
section
open Matrix Complex
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology.UnitaryStarCompatibility
open UnitaryBaseChange.Wt UnitaryTraceFormula.WeylCharacterFormula₂
open AutomorphicRepresentationsGL hiding ev
open AutomorphicRepresentationsGL.Loc
variable {n d : ℕ} {ξ : GL (Fin n) ℂ →* WeilDeligneTheory.Mat d ℂ}
theorem conjTranspose_exp (X : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) : (matrixExpGL X t).valᴴ = (matrixExpGL Xᴴ t).val := by
  open scoped Matrix.Norms.Operator in
  rw [expG_val, expG_val, ← Matrix.exp_conjTranspose, conjTranspose_smul]
  simp
theorem exp_mem {Y : Matrix (Fin n) (Fin n) ℂ} (hY : Yᴴ = -Y) (t : ℝ) : matrixExpGL Y t ∈ UnitaryMaximalCompact ℂ (Fin n) := by
  refine Subgroup.subset_closure ?_
  show (matrixExpGL Y t).valᴴ * (matrixExpGL Y t).val = 1
  rw [conjTranspose_exp, hY]
  have e : matrixExpGL (-Y) t = matrixExpGL Y (-t) := Units.ext (by simp [expG_val])
  rw [e, ← Units.val_mul, ← expG_add]
  simp [expG_zero]
theorem skew (h : Alg ξ) (hu : ∀ k ∈ UnitaryMaximalCompact ℂ (Fin n), (ξ k)ᴴ * ξ k = 1) {Y : Matrix (Fin n) (Fin n) ℂ} (hY : Yᴴ = -Y) :
    (dX ξ Y)ᴴ = -dX ξ Y := by
  ext i j
  have d1 : HasDerivAt (fun t : ℝ => ∑ c, star (ξ (matrixExpGL Y t) c i) * ξ (matrixExpGL Y t) c j)
      (∑ c, (star (dX ξ Y c i) * ξ (matrixExpGL Y 0) c j + star (ξ (matrixExpGL Y 0) c i) * dX ξ Y c j)) 0 :=
    HasDerivAt.fun_sum fun c _ => ((h.has Y c i).star).mul (h.has Y c j)
  have d2 : (fun t : ℝ => ∑ c, star (ξ (matrixExpGL Y t) c i) * ξ (matrixExpGL Y t) c j) = fun t => (1 : WeilDeligneTheory.Mat d ℂ) i j := funext fun t => by
    rw [← hu _ (exp_mem hY t)]
    simp [Matrix.mul_apply, conjTranspose_apply]
  rw [d2] at d1
  have := d1.unique (hasDerivAt_const _ _)
  simp only [expG_zero, map_one, Matrix.one_apply, apply_ite star, star_one, star_zero, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, if_true] at this
  simp only [conjTranspose_apply, Matrix.neg_apply]
  exact eq_neg_of_add_eq_zero_left this
theorem dX_conjTranspose (h : Alg ξ) (hu : ∀ k ∈ UnitaryMaximalCompact ℂ (Fin n), (ξ k)ᴴ * ξ k = 1) (X : Matrix (Fin n) (Fin n) ℂ) :
    dX ξ Xᴴ = (dX ξ X)ᴴ := by
  obtain ⟨L, hL⟩ := h.lin
  set Y1 : Matrix (Fin n) (Fin n) ℂ := (1 / 2 : ℂ) • (X - Xᴴ) with h1
  set Y2 : Matrix (Fin n) (Fin n) ℂ := (I / 2 : ℂ) • (X + Xᴴ) with h2
  have s1 : Y1ᴴ = -Y1 := by
    rw [h1, conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose, ← smul_neg, neg_sub]
    simp
  have s2 : Y2ᴴ = -Y2 := by
    rw [h2, conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose, add_comm Xᴴ X, ← neg_smul]
    congr 1
    simp only [Complex.star_def, map_div₀, conj_I, neg_div, map_ofNat]
  have e1 : X = Y1 + (-I) • Y2 := by
    rw [h1, h2, smul_smul]
    ext a b
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    have : -I * (I / 2) = 1 / 2 := by
      rw [show -I * (I / 2) = -(I * I) / 2 by ring, I_mul_I]; norm_num
    rw [this]; ring
  have e2 : Xᴴ = -Y1 + (-I) • Y2 := by
    rw [h1, h2, smul_smul]
    ext a b
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.neg_apply, smul_eq_mul]
    have : -I * (I / 2) = 1 / 2 := by
      rw [show -I * (I / 2) = -(I * I) / 2 by ring, I_mul_I]; norm_num
    rw [this]; ring
  clear_value Y1 Y2
  have k1 := skew h hu s1
  have k2 := skew h hu s2
  rw [← hL] at k1 k2 ⊢
  rw [← hL, e2, map_add, map_neg, map_smul]
  conv_rhs => rw [e1, map_add, map_smul, conjTranspose_add, conjTranspose_smul, k1, k2]
  simp
theorem st_exp (h : Alg ξ) (hu : ∀ k ∈ UnitaryMaximalCompact ℂ (Fin n), (ξ k)ᴴ * ξ k = 1) (X : Matrix (Fin n) (Fin n) ℂ) (g g' : GL (Fin n) ℂ)
    (e : g = matrixExpGL X 1) (e' : g' = matrixExpGL Xᴴ 1) : ξ g' = (ξ g)ᴴ := by
  rw [e, e', xi_exp h, xi_exp h, dX_conjTranspose h hu, conjTranspose_exp]
theorem star_of_unit (h : Alg ξ) (hu : ∀ k ∈ UnitaryMaximalCompact ℂ (Fin n), (ξ k)ᴴ * ξ k = 1) (g : GL (Fin n) ℂ) : ξ (UnitaryTraceComparison.dgI g) = (ξ g)ᴴ := by
  have key := Matrix.diagonal_transvection_induction_of_det_ne_zero
    (fun M => ∀ g : GL (Fin n) ℂ, g.val = M → ξ (UnitaryTraceComparison.dgI g) = (ξ g)ᴴ) g.val
    (by simpa using (Matrix.GeneralLinearGroup.det g).ne_zero) (fun D hD g e => ?_) ?_ ?_
  · exact key g rfl
  · have y0 : ∀ i, D i ≠ 0 := fun i => by
      rw [det_diagonal] at hD
      exact fun z => hD (Finset.prod_eq_zero (Finset.mem_univ i) z)
    set X : Matrix (Fin n) (Fin n) ℂ := diagonal fun i => Complex.log (D i) with hX
    have ge : g = matrixExpGL X 1 := Units.ext (by
      open scoped Matrix.Norms.Operator in
      rw [e, expG_val]
      simp only [RCLike.ofReal_one, one_smul, hX]
      rw [Matrix.exp_diagonal]
      congr 1
      ext i
      rw [Pi.coe_exp]
      simp [← Complex.exp_eq_exp_ℂ, Complex.exp_log (y0 i)])
    refine st_exp h hu X _ _ ge (Units.ext ?_)
    show (g.val)ᴴ = _
    rw [ge, conjTranspose_exp]
  · intro t g e
    set X : Matrix (Fin n) (Fin n) ℂ := single t.i t.j t.c with hX
    have XX : X * X = 0 := by
      rw [hX, Matrix.single_mul_single_of_ne _ _ _ _ t.hij.symm]
    have ge : g = matrixExpGL X 1 := Units.ext (by
      rw [e, expG_val]
      open scoped Matrix.Norms.Operator in
      have := exp_sq (A := Matrix (Fin n) (Fin n) ℂ) (X := X) XX
      simp only [RCLike.ofReal_one, one_smul]
      exact Eq.trans rfl this.symm)
    refine st_exp h hu X _ _ ge (Units.ext ?_)
    show (g.val)ᴴ = _
    rw [ge, conjTranspose_exp]
  · intro A B hA hB pA pB g e
    have : g = GeneralLinearGroup.mkOfDetNeZero A hA * GeneralLinearGroup.mkOfDetNeZero B hB := Units.ext (by simpa [GeneralLinearGroup.mkOfDetNeZero] using e)
    have m : UnitaryTraceComparison.dgI g = UnitaryTraceComparison.dgI (GeneralLinearGroup.mkOfDetNeZero B hB) * UnitaryTraceComparison.dgI (GeneralLinearGroup.mkOfDetNeZero A hA) :=
      Units.ext (by rw [this]; simp [UnitaryTraceComparison.dgI, conjTranspose_mul])
    rw [m, map_mul, pA (GeneralLinearGroup.mkOfDetNeZero A hA) rfl, pB (GeneralLinearGroup.mkOfDetNeZero B hB) rfl, this, map_mul, conjTranspose_mul]
end AutomorphicCohomology.UnitaryStarCompatibility
end
end
section
open Matrix
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology.AlgebraicSchurLemma
variable {ι : Type} [Fintype ι] [DecidableEq ι]
theorem frame (V : Submodule ℂ (ι → ℂ)) : ∃ B : Matrix ι (Fin (Module.finrank ℂ V)) ℂ, Bᴴ * B = 1 ∧
    ∀ v, v ∈ V ↔ ∃ u, v = B *ᵥ u := by
  let e : EuclideanSpace ℂ ι ≃ₗ[ℂ] (ι → ℂ) := (WithLp.linearEquiv 2 ℂ (ι → ℂ))
  let V' : Submodule ℂ (EuclideanSpace ℂ ι) := V.comap e.toLinearMap
  have r : Module.finrank ℂ V' = Module.finrank ℂ V := LinearEquiv.finrank_eq (e.submoduleMap V' |>.trans (LinearEquiv.ofEq _ _ (by
    ext v; simp [V', Submodule.mem_map])))
  let b : OrthonormalBasis (Fin (Module.finrank ℂ V)) ℂ V' := (stdOrthonormalBasis ℂ V').reindex (finCongr r)
  refine ⟨of fun i j => e (b j : EuclideanSpace ℂ ι) i, ?_, fun v => ?_⟩
  · ext j k
    have := (orthonormal_iff_ite.1 b.orthonormal) j k
    rw [Submodule.coe_inner, EuclideanSpace.inner_eq_star_dotProduct] at this
    simp only [Matrix.mul_apply, conjTranspose_apply, of_apply, Matrix.one_apply]
    rw [← this]
    simp [dotProduct, e, mul_comm]
  · constructor
    · intro hv
      have m : e.symm v ∈ V' := by simpa [V'] using hv
      refine ⟨fun j => b.repr ⟨_, m⟩ j, ?_⟩
      have := b.sum_repr ⟨_, m⟩
      have t := congrArg (fun y : V' => e (y : EuclideanSpace ℂ ι)) this
      simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul, LinearEquiv.apply_symm_apply] at t
      ext i
      have t' := congrFun t i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at t'
      simp only [mulVec, dotProduct, of_apply]
      rw [← t']
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    · rintro ⟨u, rfl⟩
      have : (of fun i j => e (b j : EuclideanSpace ℂ ι) i) *ᵥ u = ∑ j, u j • e (b j : EuclideanSpace ℂ ι) := by
        ext i
        simp [mulVec, dotProduct, mul_comm]
      rw [this]
      exact V.sum_mem fun j _ => V.smul_mem _ (b j).2
section cmp
variable {H : Type} [Group H] {d m : ℕ} (R : H →* WeilDeligneTheory.Mat d ℂ) {B : Matrix (Fin d) (Fin m) ℂ}
theorem col_of (hB : Bᴴ * B = 1) (hs : ∀ h u, ∃ w, R h *ᵥ (B *ᵥ u) = B *ᵥ w) (h : H) : R h * B = B * (Bᴴ * R h * B) := by
  refine Matrix.mulVec_injective (funext fun u => ?_)
  obtain ⟨w, hw⟩ := hs h u
  rw [← mulVec_mulVec, hw, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hw, mulVec_mulVec w Bᴴ B, hB, one_mulVec]
def cmp (hB : Bᴴ * B = 1) (hc : ∀ h, R h * B = B * (Bᴴ * R h * B)) : H →* WeilDeligneTheory.Mat m ℂ where
  toFun h := Bᴴ * R h * B
  map_one' := by rw [map_one, Matrix.mul_one, hB]
  map_mul' x y := by
    rw [map_mul]
    calc Bᴴ * (R x * R y) * B = Bᴴ * R x * (R y * B) := by simp only [Matrix.mul_assoc]
      _ = Bᴴ * R x * (B * (Bᴴ * R y * B)) := by rw [hc y]
      _ = _ := by simp only [Matrix.mul_assoc]
variable {R} (hB : Bᴴ * B = 1) (hc : ∀ h, R h * B = B * (Bᴴ * R h * B))
theorem cmp_ap (h) : cmp R hB hc h = Bᴴ * R h * B := rfl
theorem cmp_r (h) : R h * B = B * cmp R hB hc h := hc h
theorem cmp_st {st : H → H} (hst : ∀ h, R (st h) = (R h)ᴴ) (h) : cmp R hB hc (st h) = (cmp R hB hc h)ᴴ := by
  simp only [cmp_ap, hst, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
theorem cmp_l {st : H → H} (hst : ∀ h, R (st h) = (R h)ᴴ) (h) : Bᴴ * R h = cmp R hB hc h * Bᴴ := by
  have := congrArg conjTranspose (cmp_r hB hc (st h))
  rw [hst, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, cmp_st hB hc hst, conjTranspose_conjTranspose] at this
  exact this
end cmp
section alg
variable {n d e : ℕ}
open UnitaryTraceComparison.Wt
theorem alg_cmp {ξ : GL (Fin n) ℂ →* WeilDeligneTheory.Mat d ℂ} {ξ' : GL (Fin n) ℂ →* WeilDeligneTheory.Mat e ℂ} (A : Matrix (Fin e) (Fin d) ℂ) (C : Matrix (Fin d) (Fin e) ℂ)
    (h : ∀ g, ξ' g = A * ξ g * C) (ha : Alg ξ) : Alg ξ' := by
  obtain ⟨N, Q, q⟩ := ha
  refine ⟨N, fun i j => ∑ x, ∑ y, MvPolynomial.C (A i x * C y j) * Q x y, fun g i j => ?_⟩
  simp only [h, Matrix.mul_apply, map_sum, map_mul, MvPolynomial.eval_C, ← q, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
theorem schur_c {ξ : GL (Fin n) ℂ →* WeilDeligneTheory.Mat e ℂ} (hi : WeilDeligneTheory.Irred ξ) {C : Matrix (Fin e) (Fin e) ℂ} (hc : ∀ g, ξ g * C = C * ξ g) :
    ∃ c : ℂ, C = c • 1 := by
  haveI : Nonempty (Fin e) := ⟨⟨0, hi.1⟩⟩
  obtain ⟨c, hc'⟩ := Module.End.exists_eigenvalue C.mulVecLin
  obtain ⟨v, hv⟩ := hc'.exists_hasEigenvector
  refine ⟨c, UnitaryBaseChange.Wt.schur hi hc hv.2 ?_⟩
  simpa using hv.apply_eq_smul
end alg
end AutomorphicCohomology.AlgebraicSchurLemma
end
end
section
open Matrix
open scoped ComplexConjugate Kronecker
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology.IntertwinerOrthonormalBasis
open AutomorphicCohomology.AlgebraicSchurLemma
section mem
variable {n d e : ℕ} {R0 : GL (Fin n) ℂ →* WeilDeligneTheory.Mat d ℂ} {ξ : GL (Fin n) ℂ →* WeilDeligneTheory.Mat e ℂ}
def Mem (R0 : GL (Fin n) ℂ →* WeilDeligneTheory.Mat d ℂ) (ξ : GL (Fin n) ℂ →* WeilDeligneTheory.Mat e ℂ) (C : Matrix (Fin d) (Fin e) ℂ) : Prop :=
  ∀ g, R0 g * C = C * ξ g
def IntertwinerVectors (R0 : GL (Fin n) ℂ →* WeilDeligneTheory.Mat d ℂ) (ξ : GL (Fin n) ℂ →* WeilDeligneTheory.Mat e ℂ) : Submodule ℂ (Fin d × Fin e → ℂ) where
  carrier := {v | Mem R0 ξ (of fun i c => v (i, c))}
  add_mem' := fun {a b} ha hb g => by
    have : (of fun i c => (a + b) (i, c) : Matrix (Fin d) (Fin e) ℂ) = of (fun i c => a (i, c)) + of fun i c => b (i, c) := by ext; simp
    rw [this, Matrix.mul_add, Matrix.add_mul, ha g, hb g]
  zero_mem' := fun g => by
    have : (of fun i c => (0 : Fin d × Fin e → ℂ) (i, c) : Matrix (Fin d) (Fin e) ℂ) = 0 := by ext; simp
    rw [this]; simp
  smul_mem' := fun t a ha g => by
    have : (of fun i c => (t • a) (i, c) : Matrix (Fin d) (Fin e) ℂ) = t • of fun i c => a (i, c) := by ext; simp
    rw [this, Matrix.mul_smul, Matrix.smul_mul, ha g]
theorem schur_conjTranspose_mul_eq_smul_one (hi : WeilDeligneTheory.Irred ξ) (h0 : ∀ g, R0 (UnitaryTraceComparison.dgI g) = (R0 g)ᴴ) (h1 : ∀ g, ξ (UnitaryTraceComparison.dgI g) = (ξ g)ᴴ) {C D : Matrix (Fin d) (Fin e) ℂ}
    (hC : Mem R0 ξ C) (hD : Mem R0 ξ D) : ∃ c : ℂ, Cᴴ * D = c • 1 := by
  refine schur_c hi fun g => ?_
  have a := congrArg conjTranspose (hC (UnitaryTraceComparison.dgI g))
  rw [h0, h1, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_conjTranspose] at a
  rw [← Matrix.mul_assoc, ← a, Matrix.mul_assoc, hD g, Matrix.mul_assoc]
theorem exists_orthonormal_intertwiners (hi : WeilDeligneTheory.Irred ξ) (h0 : ∀ g, R0 (UnitaryTraceComparison.dgI g) = (R0 g)ᴴ) (h1 : ∀ g, ξ (UnitaryTraceComparison.dgI g) = (ξ g)ᴴ) :
    ∃ (m : ℕ) (A : Fin m → Matrix (Fin d) (Fin e) ℂ), (∀ k, Mem R0 ξ (A k)) ∧ (∀ k l, (A k)ᴴ * A l = if k = l then 1 else 0) ∧
      ∀ C, Mem R0 ξ C → ∃ u : Fin m → ℂ, C = ∑ k, u k • A k := by
  obtain ⟨B, hB, hv⟩ := frame (IntertwinerVectors R0 ξ)
  have e0 : (e : ℂ) ≠ 0 := by exact_mod_cast hi.1.ne'
  set r : ℂ := ((Real.sqrt e : ℝ) : ℂ) with hr
  have rr : star r * r = e := by
    rw [hr, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]; simp
  have r0 : r ≠ 0 := fun z => e0 (by rw [← rr, z]; simp)
  let A0 : Fin (Module.finrank ℂ (IntertwinerVectors R0 ξ)) → Matrix (Fin d) (Fin e) ℂ := fun k => of fun i c => B (i, c) k
  have m0 : ∀ k, Mem R0 ξ (A0 k) := fun k => by
    have : B.col k ∈ IntertwinerVectors R0 ξ := (hv _).2 ⟨Pi.single k 1, by ext p; simp [Matrix.col]⟩
    exact this
  have m1 : ∀ k, Mem R0 ξ (r • A0 k) := fun k g => by rw [Matrix.mul_smul, Matrix.smul_mul, m0 k g]
  refine ⟨_, fun k => r • A0 k, m1, fun k l => ?_, fun C hC => ?_⟩
  · obtain ⟨c, hc⟩ := schur_conjTranspose_mul_eq_smul_one hi h0 h1 (m1 k) (m1 l)
    have t := congrArg Matrix.trace hc
    have t1 : ((r • A0 k)ᴴ * (r • A0 l)).trace = (e : ℂ) * (Bᴴ * B) k l := by
      rw [← rr, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.trace]
      simp only [Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, of_apply, star_mul', A0]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => by ring
    rw [t1, hB, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, mul_comm] at t
    have t2 : c = (1 : Matrix _ _ ℂ) k l := (mul_right_cancel₀ e0 t).symm
    rw [hc, t2, Matrix.one_apply]
    split_ifs <;> simp
  · obtain ⟨u, hu⟩ := (hv (fun p => C p.1 p.2)).1 hC
    refine ⟨fun k => r⁻¹ * u k, ?_⟩
    ext i c
    have := congrFun hu (i, c)
    simp only [mulVec, dotProduct] at this
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, of_apply, A0]
    rw [this]
    refine Finset.sum_congr rfl fun k _ => ?_
    field_simp
end mem
end AutomorphicCohomology.IntertwinerOrthonormalBasis
end
end
section
open Matrix
open scoped ComplexConjugate Kronecker
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology.IrreducibleSubrepresentation
open AutomorphicCohomology.AlgebraicSchurLemma AutomorphicCohomology.IntertwinerOrthonormalBasis
variable {n d : ℕ} {R0 : GL (Fin n) ℂ →* WeilDeligneTheory.Mat d ℂ}
theorem sub_irr (hd : 0 < d) (ha : UnitaryTraceComparison.Wt.Alg R0) (h0 : ∀ g, R0 (UnitaryTraceComparison.dgI g) = (R0 g)ᴴ) :
    ∃ (e : ℕ) (a : Fin n → ℤ) (ξ : GL (Fin n) ℂ →* WeilDeligneTheory.Mat e ℂ) (B : Matrix (Fin d) (Fin e) ℂ), Antitone a ∧ DefiniteUnitaryGroup.IsHighestWeightRep a ξ ∧ Bᴴ * B = 1 ∧
      (∀ g, ξ (UnitaryTraceComparison.dgI g) = (ξ g)ᴴ) ∧ ∀ g, R0 g * B = B * ξ g := by
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have top : (⊤ : Submodule ℂ (Fin d → ℂ)) ≠ ⊥ := top_ne_bot
  obtain ⟨U, ⟨u0, us⟩, hmin⟩ := (wellFounded_lt (α := Submodule ℂ (Fin d → ℂ))).has_min
    {V | V ≠ ⊥ ∧ ∀ g, ∀ v ∈ V, R0 g *ᵥ v ∈ V} ⟨⊤, top, fun _ _ _ => Submodule.mem_top⟩
  obtain ⟨B, hB, hv⟩ := frame U
  have hs : ∀ g u, ∃ w, R0 g *ᵥ (B *ᵥ u) = B *ᵥ w := fun g u =>
    (hv _).1 (us g _ ((hv _).2 ⟨u, rfl⟩))
  have hc := col_of R0 hB hs
  have inj : ∀ u u', B *ᵥ u = B *ᵥ u' → u = u' := fun u u' e => by
    have := congrArg (Bᴴ *ᵥ ·) e
    simpa [mulVec_mulVec, hB] using this
  have e0 : 0 < Module.finrank ℂ U := by
    rw [Module.finrank_pos_iff]
    exact Submodule.nontrivial_iff_ne_bot.2 u0
  have irr : WeilDeligneTheory.Irred (cmp R0 hB hc) := ⟨e0, fun V hV => ?_⟩
  · obtain ⟨a, an, hw⟩ := UnitaryTraceComparison.Wt.Alg.hw (alg_cmp Bᴴ B (fun g => rfl) ha) irr
    exact ⟨_, a, _, B, an, hw, hB, cmp_st hB hc h0, cmp_r hB hc⟩
  by_cases vb : V = ⊥
  · exact .inl vb
  refine .inr ?_
  set W := V.map B.mulVecLin with hW
  have wU : W ≤ U := by
    rintro _ ⟨u, -, rfl⟩
    exact (hv _).2 ⟨u, rfl⟩
  have w0 : W ≠ ⊥ := fun z => vb (by
    rw [Submodule.eq_bot_iff]
    intro u hu
    have : B *ᵥ u ∈ W := ⟨u, hu, rfl⟩
    rw [z, Submodule.mem_bot] at this
    exact inj _ _ (by rw [this, mulVec_zero]))
  have ws : ∀ g, ∀ v ∈ W, R0 g *ᵥ v ∈ W := by
    rintro g _ ⟨u, hu, rfl⟩
    refine ⟨_, hV g u hu, ?_⟩
    simp only [mulVecLin_apply, mulVec_mulVec, ← cmp_r hB hc]
  have wE : W = U := by
    by_contra ne
    exact hmin W ⟨w0, ws⟩ (lt_of_le_of_ne wU ne)
  refine (Submodule.eq_top_iff').2 fun u => ?_
  have : B *ᵥ u ∈ W := by
    rw [wE]
    exact (hv _).2 ⟨u, rfl⟩
  obtain ⟨u', h', e⟩ := this
  rwa [← inj _ _ e]
end AutomorphicCohomology.IrreducibleSubrepresentation
end
end
section
open Matrix
open scoped ComplexConjugate Kronecker
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology.IsotypicTensorDecomposition
open AutomorphicCohomology.AlgebraicSchurLemma AutomorphicCohomology.IntertwinerOrthonormalBasis AutomorphicCohomology.IrreducibleSubrepresentation
variable {n d : ℕ} {R0 : GL (Fin n) ℂ →* WeilDeligneTheory.Mat d ℂ} {H : Type} [Group H] {Rr : H →* WeilDeligneTheory.Mat d ℂ}
theorem iso (hd : 0 < d) (ha : UnitaryTraceComparison.Wt.Alg R0) (h0 : ∀ g, R0 (UnitaryTraceComparison.dgI g) = (R0 g)ᴴ) (hcm : ∀ g y, R0 g * Rr y = Rr y * R0 g)
    (hirr : ∀ V : Submodule ℂ (Fin d → ℂ), (∀ g, ∀ v ∈ V, R0 g *ᵥ v ∈ V) → (∀ y, ∀ v ∈ V, Rr y *ᵥ v ∈ V) → V = ⊥ ∨ V = ⊤) :
    ∃ (e m : ℕ) (a : Fin n → ℤ) (ξ : GL (Fin n) ℂ →* WeilDeligneTheory.Mat e ℂ) (Q : Matrix (Fin d) (Fin e × Fin m) ℂ) (Z : Matrix (Fin d) (Fin m) ℂ),
      Antitone a ∧ DefiniteUnitaryGroup.IsHighestWeightRep a ξ ∧ Qᴴ * Q = 1 ∧ Q * Qᴴ = 1 ∧ Zᴴ * Z = 1 ∧ (∀ y, Rr y * Z = Z * (Zᴴ * Rr y * Z)) ∧
      (∀ g, R0 g * Q = Q * (ξ g ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ) : Matrix (Fin e × Fin m) (Fin e × Fin m) ℂ)) ∧
      ∀ y, Rr y * Q = Q * ((1 : Matrix (Fin e) (Fin e) ℂ) ⊗ₖ (Zᴴ * Rr y * Z) : Matrix (Fin e × Fin m) (Fin e × Fin m) ℂ) := by
  obtain ⟨e, a, ξ, B, an, hw, hB, h1, hBm⟩ := sub_irr hd ha h0
  have irr := hw.2.1
  obtain ⟨m, A, hM, hO, hS⟩ := exists_orthonormal_intertwiners irr h0 h1
  have c0 : Fin e := ⟨0, irr.1⟩
  have hOc : ∀ k l, ((A k)ᴴ * A l) c0 c0 = if k = l then 1 else 0 := fun k l => by
    rw [hO]; split_ifs <;> simp
  have hE : ∀ C, Mem R0 ξ C → C = ∑ k, ((A k)ᴴ * C) c0 c0 • A k := fun C hC => by
    obtain ⟨u, rfl⟩ := hS C hC
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    rw [Matrix.mul_sum]
    simp only [Matrix.mul_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hOc]
    simp
  have hMr : ∀ y C, Mem R0 ξ C → Mem R0 ξ (Rr y * C) := fun y C hC g => by
    rw [← Matrix.mul_assoc, hcm, Matrix.mul_assoc, hC g, Matrix.mul_assoc]
  let Z : Matrix (Fin d) (Fin m) ℂ := of fun i k => A k i c0
  let Q : Matrix (Fin d) (Fin e × Fin m) ℂ := of fun i p => A p.2 i p.1
  have hZ : Zᴴ * Z = 1 := by
    ext k l
    have := hOc k l
    rw [Matrix.one_apply, ← this]
    rfl
  have hSy : ∀ y k l, (Zᴴ * Rr y * Z) k l = ((A k)ᴴ * (Rr y * A l)) c0 c0 := fun y k l => by
    rw [Matrix.mul_assoc]; rfl
  have hR : ∀ y l, Rr y * A l = ∑ k, (Zᴴ * Rr y * Z) k l • A k := fun y l => by
    conv_lhs => rw [hE _ (hMr y _ (hM l))]
    simp only [hSy]
  have hRe : ∀ y l i c, (Rr y * A l) i c = ∑ k, A k i c * (Zᴴ * Rr y * Z) k l := fun y l i c => by
    rw [hR]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_comm]
  have hZc : ∀ y, Rr y * Z = Z * (Zᴴ * Rr y * Z) := fun y => by
    ext i l
    rw [Matrix.mul_apply (M := Z)]
    exact hRe y l i c0
  have hQ1 : Qᴴ * Q = 1 := by
    ext ⟨c, k⟩ ⟨c', l⟩
    have : (Qᴴ * Q) (c, k) (c', l) = ((A k)ᴴ * A l) c c' := rfl
    rw [this, hO, Matrix.one_apply]
    by_cases h : k = l
    · subst h; simp [Matrix.one_apply]
    · simp [h]
  have hQ0 : ∀ g, R0 g * Q = Q * (ξ g ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ) : Matrix (Fin e × Fin m) (Fin e × Fin m) ℂ) := fun g => by
    ext i ⟨c, k⟩
    have l1 : (R0 g * Q) i (c, k) = (R0 g * A k) i c := rfl
    rw [l1, hM k g, Matrix.mul_apply]
    show _ = ∑ p : Fin e × Fin m, Q i p * (ξ g ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) p (c, k)
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c' _ => ?_
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply, Q]
  have hQr : ∀ y, Rr y * Q = Q * ((1 : Matrix (Fin e) (Fin e) ℂ) ⊗ₖ (Zᴴ * Rr y * Z) : Matrix (Fin e × Fin m) (Fin e × Fin m) ℂ) := fun y => by
    ext i ⟨c, l⟩
    have l1 : (Rr y * Q) i (c, l) = (Rr y * A l) i c := rfl
    rw [l1, hRe]
    show _ = ∑ p : Fin e × Fin m, Q i p * ((1 : Matrix (Fin e) (Fin e) ℂ) ⊗ₖ (Zᴴ * Rr y * Z)) p (c, l)
    rw [Fintype.sum_prod_type, Finset.sum_eq_single c]
    · refine Finset.sum_congr rfl fun k _ => ?_
      simp [Matrix.kroneckerMap_apply, Q]
    · intro c' _ h
      simp [Matrix.kroneckerMap_apply, Matrix.one_apply, h]
    · simp
  have hr := hirr (LinearMap.range Q.mulVecLin) (by
    rintro g _ ⟨u, rfl⟩
    exact ⟨(ξ g ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *ᵥ u, by
      simp only [mulVecLin_apply, mulVec_mulVec, hQ0]⟩) (by
    rintro y _ ⟨u, rfl⟩
    exact ⟨((1 : Matrix (Fin e) (Fin e) ℂ) ⊗ₖ (Zᴴ * Rr y * Z)) *ᵥ u, by
      simp only [mulVecLin_apply, mulVec_mulVec, hQr]⟩)
  rcases hr with z | z
  · exfalso
    have q0 : ∀ k, A k = 0 := fun k => by
      ext i c
      have : Q *ᵥ Pi.single (c, k) 1 ∈ LinearMap.range Q.mulVecLin := ⟨_, rfl⟩
      rw [z, Submodule.mem_bot] at this
      have := congrFun this i
      simpa [Q] using this
    have b0 : B = 0 := by
      rw [hE B hBm]
      simp [q0]
    have : (Bᴴ * B) c0 c0 = 1 := by rw [hB]; simp
    rw [b0] at this
    simp at this
  · refine ⟨e, m, a, ξ, Q, Z, an, hw, hQ1, ?_, hZ, hZc, hQ0, hQr⟩
    refine Matrix.mulVec_injective (funext fun v => ?_)
    have : v ∈ LinearMap.range Q.mulVecLin := z ▸ Submodule.mem_top
    obtain ⟨u, rfl⟩ := this
    simp only [mulVecLin_apply, mulVec_mulVec, Matrix.mul_assoc, hQ1, Matrix.mul_one, Matrix.one_mul]
end AutomorphicCohomology.IsotypicTensorDecomposition
end
end
section
open Matrix
open scoped ComplexConjugate Kronecker
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology.HighestWeightReduction
open AutomorphicCohomology.AlgebraicSchurLemma
structure HighestWeightModel (n : ℕ) where
  a : Fin n → ℤ
  e : ℕ
  ξ : GL (Fin n) ℂ →* WeilDeligneTheory.Mat e ℂ
  anti : Antitone a
  hw : DefiniteUnitaryGroup.IsHighestWeightRep a ξ
variable {n d m : ℕ} {T T' : Type} [Fintype T] [Fintype T']
def tt (X : T → HighestWeightModel n) {ι : Type} (ε : ι ≃ ∀ τ, Fin (X τ).e) (x : T → GL (Fin n) ℂ) : Matrix ι ι ℂ :=
  of fun a b => ∏ τ, (X τ).ξ (x τ) (ε a τ) (ε b τ)
def FactorsThroughTensorProduct (R : (T → GL (Fin n) ℂ) →* WeilDeligneTheory.Mat d ℂ) (M : WeilDeligneTheory.Mat d ℂ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (X : T → HighestWeightModel n) (ε : ι ≃ ∀ τ, Fin (X τ).e) (p : Matrix ι (Fin d) ℂ) (s : Matrix (Fin d) ι ℂ),
    (∀ x, p * R x = tt X ε x * p) ∧ (∀ x, R x * s = s * tt X ε x) ∧ s * p = M
def DS (R : (T → GL (Fin n) ℂ) →* WeilDeligneTheory.Mat d ℂ) : AddSubmonoid (WeilDeligneTheory.Mat d ℂ) := AddSubmonoid.closure {M | FactorsThroughTensorProduct R M}
theorem map_mem_factoringSpan {R : (T → GL (Fin n) ℂ) →* WeilDeligneTheory.Mat d ℂ} {R' : (T' → GL (Fin n) ℂ) →* WeilDeligneTheory.Mat m ℂ} (f : WeilDeligneTheory.Mat d ℂ →+ WeilDeligneTheory.Mat m ℂ)
    (hf : ∀ M, FactorsThroughTensorProduct R M → FactorsThroughTensorProduct R' (f M)) {M} (h : M ∈ DS R) : f M ∈ DS R' := by
  induction h using AddSubmonoid.closure_induction with
  | mem x hx => exact AddSubmonoid.subset_closure (hf x hx)
  | zero => simpa using (DS R').zero_mem
  | add x y _ _ hx hy => rw [map_add]; exact (DS R').add_mem hx hy
theorem mul_conjTranspose_mem_factoringSpan {R : (T → GL (Fin n) ℂ) →* WeilDeligneTheory.Mat d ℂ} {R1 : (T → GL (Fin n) ℂ) →* WeilDeligneTheory.Mat m ℂ} {B : Matrix (Fin d) (Fin m) ℂ}
    (hr : ∀ x, R x * B = B * R1 x) (hl : ∀ x, Bᴴ * R x = R1 x * Bᴴ) (h : 1 ∈ DS R1) : B * Bᴴ ∈ DS R := by
  let f : WeilDeligneTheory.Mat m ℂ →+ WeilDeligneTheory.Mat d ℂ := { toFun := fun M => B * M * Bᴴ, map_zero' := by simp,
                                                                      map_add' := fun x y => by simp [Matrix.mul_add, Matrix.add_mul] }
  have := map_mem_factoringSpan (R' := R) f ?_ h
  · simpa [f] using this
  rintro M ⟨ι, fi, X, ε, p, s, hp, hs, rfl⟩
  refine ⟨ι, fi, X, ε, p * Bᴴ, B * s, fun x => ?_, fun x => ?_, ?_⟩
  · rw [Matrix.mul_assoc, hl, ← Matrix.mul_assoc, hp, Matrix.mul_assoc]
  · rw [← Matrix.mul_assoc, hr, Matrix.mul_assoc, hs, Matrix.mul_assoc]
  · simp only [f, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Matrix.mul_assoc]
open Classical in
def sg (τ : T) : GL (Fin n) ℂ →* (T → GL (Fin n) ℂ) := MonoidHom.mulSingle (fun _ => GL (Fin n) ℂ) τ
def st (x : T → GL (Fin n) ℂ) : T → GL (Fin n) ℂ := fun τ => UnitaryTraceComparison.dgI (x τ)
def Gd (R : (T → GL (Fin n) ℂ) →* WeilDeligneTheory.Mat d ℂ) : Prop := (∀ τ, UnitaryTraceComparison.Wt.Alg (R.comp (sg τ))) ∧ ∀ x, R (st x) = (R x)ᴴ
theorem good_compression {R : (T → GL (Fin n) ℂ) →* WeilDeligneTheory.Mat d ℂ} (h : Gd R) {B : Matrix (Fin d) (Fin m) ℂ} (hB : Bᴴ * B = 1)
    (hc : ∀ h, R h * B = B * (Bᴴ * R h * B)) : Gd (cmp R hB hc) :=
  ⟨fun τ => alg_cmp (ξ := R.comp (sg τ)) (ξ' := (cmp R hB hc).comp (sg τ)) Bᴴ B (fun g => rfl) (h.1 τ), fun x => cmp_st (st := st) hB hc h.2 x⟩
theorem red (hirr : ∀ (d : ℕ) (R : (T → GL (Fin n) ℂ) →* WeilDeligneTheory.Mat d ℂ), Gd R → WeilDeligneTheory.Irred R → 1 ∈ DS R) (d : ℕ) :
    ∀ R : (T → GL (Fin n) ℂ) →* WeilDeligneTheory.Mat d ℂ, Gd R → 1 ∈ DS R := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro R hR
  by_cases i : WeilDeligneTheory.Irred R
  · exact hirr d R hR i
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have : (1 : WeilDeligneTheory.Mat 0 ℂ) = 0 := Subsingleton.elim _ _
    rw [this]; exact (DS R).zero_mem
  have : ∃ V : Submodule ℂ (Fin d → ℂ), (∀ g, ∀ v ∈ V, R g *ᵥ v ∈ V) ∧ V ≠ ⊥ ∧ V ≠ ⊤ := by
    by_contra hn
    push Not at hn
    exact i ⟨hd, fun V hV => by
      by_cases b : V = ⊥
      · exact .inl b
      · exact .inr (hn V hV b)⟩
  obtain ⟨V, hV, v0, vt⟩ := this
  obtain ⟨B, hB, hv⟩ := frame V
  obtain ⟨B2, hB2, hv2⟩ := frame (LinearMap.ker Bᴴ.mulVecLin)
  have hs : ∀ g u, ∃ w, R g *ᵥ (B *ᵥ u) = B *ᵥ w := fun g u => (hv _).1 (hV g _ ((hv _).2 ⟨u, rfl⟩))
  have hc := col_of R hB hs
  have hs2 : ∀ g u, ∃ w, R g *ᵥ (B2 *ᵥ u) = B2 *ᵥ w := fun g u => (hv2 _).1 (by
    have m : B2 *ᵥ u ∈ LinearMap.ker Bᴴ.mulVecLin := (hv2 _).2 ⟨u, rfl⟩
    simp only [LinearMap.mem_ker, mulVecLin_apply] at m ⊢
    rw [mulVec_mulVec, cmp_l hB hc hR.2, ← mulVec_mulVec, m, mulVec_zero])
  have hc2 := col_of R hB2 hs2
  have m1 : Module.finrank ℂ V < d := by simpa using Submodule.finrank_lt vt
  have m2 : Module.finrank ℂ (LinearMap.ker Bᴴ.mulVecLin) < d := by
    have : LinearMap.ker Bᴴ.mulVecLin ≠ ⊤ := fun z => v0 (by
      rw [Submodule.eq_bot_iff]
      intro v hv'
      obtain ⟨u, rfl⟩ := (hv v).1 hv'
      have : B *ᵥ u ∈ LinearMap.ker Bᴴ.mulVecLin := z ▸ Submodule.mem_top
      simp only [LinearMap.mem_ker, mulVecLin_apply, mulVec_mulVec, hB, one_mulVec] at this
      simp [this])
    simpa using Submodule.finrank_lt this
  have a1 := mul_conjTranspose_mem_factoringSpan (cmp_r hB hc) (cmp_l hB hc hR.2) (ih _ m1 (cmp R hB hc) (good_compression hR hB hc))
  have a2 := mul_conjTranspose_mem_factoringSpan (cmp_r hB2 hc2) (cmp_l hB2 hc2 hR.2) (ih _ m2 (cmp R hB2 hc2) (good_compression hR hB2 hc2))
  have z : B2ᴴ * B = 0 := by
    have : Bᴴ * B2 = 0 := Matrix.mulVec_injective (funext fun u => by
      have m : B2 *ᵥ u ∈ LinearMap.ker Bᴴ.mulVecLin := (hv2 _).2 ⟨u, rfl⟩
      simp only [LinearMap.mem_ker, mulVecLin_apply] at m
      rw [← mulVec_mulVec, m, zero_mulVec])
    simpa [conjTranspose_mul] using congrArg conjTranspose this
  have sum : B * Bᴴ + B2 * B2ᴴ = 1 := Matrix.mulVec_injective (funext fun v => by
    have w : v - B *ᵥ (Bᴴ *ᵥ v) ∈ LinearMap.ker Bᴴ.mulVecLin := by
      simp only [LinearMap.mem_ker, mulVecLin_apply, mulVec_sub]
      rw [mulVec_mulVec (Bᴴ *ᵥ v) Bᴴ B, hB, one_mulVec, sub_self]
    obtain ⟨u, hu⟩ := (hv2 _).1 w
    have e : v = B *ᵥ (Bᴴ *ᵥ v) + B2 *ᵥ u := by rw [← hu]; abel
    have e2 : B2ᴴ *ᵥ v = u := by
      conv_lhs => rw [e]
      rw [mulVec_add, mulVec_mulVec (Bᴴ *ᵥ v) B2ᴴ B, z, zero_mulVec, mulVec_mulVec u B2ᴴ B2, hB2, one_mulVec, zero_add]
    rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, e2, one_mulVec, ← e])
  rw [← sum]
  exact (DS R).add_mem a1 a2
end AutomorphicCohomology.HighestWeightReduction
end
end
section
open Matrix
open scoped ComplexConjugate Kronecker
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology.DecompositionBaseCase
open AutomorphicCohomology.AlgebraicSchurLemma AutomorphicCohomology.IsotypicTensorDecomposition AutomorphicCohomology.HighestWeightReduction
variable {n d m : ℕ} {T T' : Type} [Fintype T] [Fintype T']
theorem conjTransposeInv_one : UnitaryTraceComparison.dgI (1 : GL (Fin n) ℂ) = 1 := Units.ext (by simp [UnitaryTraceComparison.dgI])
theorem singleFactor_same (τ : T) (g : GL (Fin n) ℂ) : sg τ g τ = g := by simp [sg]
theorem factorEmbedding_apply_of_ne {τ τ' : T} (h : τ' ≠ τ) (g : GL (Fin n) ℂ) : sg τ g τ' = 1 := by simp [sg, h]
theorem base [IsEmpty T] (R : (T → GL (Fin n) ℂ) →* WeilDeligneTheory.Mat d ℂ) : 1 ∈ DS R := by
  have r1 : ∀ x, R x = 1 := fun x => by rw [Subsingleton.elim x 1, map_one]
  have e : (1 : WeilDeligneTheory.Mat d ℂ) = ∑ i, Matrix.single i i (1 : ℂ) := by
    ext a b
    rw [Matrix.sum_apply, Finset.sum_eq_single a]
    · by_cases h : a = b <;> simp [Matrix.one_apply, Matrix.single_apply, h]
    · intro c _ hc
      simp [Matrix.single_apply, hc]
    · simp
  rw [e]
  refine AddSubmonoid.sum_mem _ fun i _ => AddSubmonoid.subset_closure ?_
  let X : T → HighestWeightModel n := fun τ => isEmptyElim τ
  have tt1 : ∀ (ε : Unit ≃ ∀ τ, Fin (X τ).e) x, tt X ε x = 1 := fun ε x => by
    ext a b
    simp [tt]
  refine ⟨Unit, inferInstance, X, Equiv.ofUnique _ _, of fun _ j => if j = i then 1 else 0, of fun j _ => if j = i then 1 else 0,
    fun x => ?_, fun x => ?_, ?_⟩
  · rw [r1, tt1, Matrix.mul_one, Matrix.one_mul]
  · rw [r1, tt1, Matrix.mul_one, Matrix.one_mul]
  · ext a b
    rw [Matrix.mul_apply]
    by_cases h : a = i <;> by_cases h' : b = i <;> simp [Matrix.single_apply, h, h', eq_comm (a := i)]
theorem one_mem_factoringSpan_of_equiv (e : T ≃ T') (ih : ∀ (d : ℕ) (R : (T → GL (Fin n) ℂ) →* WeilDeligneTheory.Mat d ℂ), Gd R → 1 ∈ DS R) (d : ℕ)
    (R : (T' → GL (Fin n) ℂ) →* WeilDeligneTheory.Mat d ℂ) (hR : Gd R) : 1 ∈ DS R := by
  let pl : (T → GL (Fin n) ℂ) →* (T' → GL (Fin n) ℂ) :=
    { toFun := fun x τ => x (e.symm τ), map_one' := rfl, map_mul' := fun _ _ => rfl }
  have ps : ∀ τ g, pl (sg τ g) = sg (e τ) g := fun τ g => by
    funext τ'
    by_cases h : τ' = e τ
    · subst h
      simp [pl, singleFactor_same]
    · rw [factorEmbedding_apply_of_ne h, show pl (sg τ g) τ' = sg τ g (e.symm τ') from rfl, factorEmbedding_apply_of_ne]
      exact fun z => h (by rw [← z]; simp)
  have gd : Gd (R.comp pl) := ⟨fun τ => by
    have : (R.comp pl).comp (sg τ) = R.comp (sg (e τ)) := MonoidHom.ext fun g => by
      simp only [MonoidHom.comp_apply, ps]
    rw [this]; exact hR.1 _, fun x => hR.2 (pl x)⟩
  have := map_mem_factoringSpan (R' := R) (AddMonoidHom.id _) ?_ (ih d _ gd)
  · simpa using this
  rintro M ⟨ι, fi, X, ε, p, s, hp, hs, rfl⟩
  have px : ∀ x : T' → GL (Fin n) ℂ, pl (fun τ => x (e τ)) = x := fun x => by
    funext τ
    simp [pl]
  have te : ∀ x : T' → GL (Fin n) ℂ, tt X ε (fun τ => x (e τ)) =
      tt (fun τ' => X (e.symm τ')) (ε.trans (Equiv.piCongrLeft (fun τ => Fin (X τ).e) e.symm).symm) x := fun x => by
    ext a b
    simp only [tt, of_apply]
    rw [← Equiv.prod_comp e.symm]
    refine Finset.prod_congr rfl fun τ' _ => ?_
    simp [Equiv.piCongrLeft_symm_apply]
  refine ⟨ι, fi, _, ε.trans (Equiv.piCongrLeft (fun τ => Fin (X τ).e) e.symm).symm, p, s, fun x => ?_, fun x => ?_, rfl⟩
  · have := hp fun τ => x (e τ)
    rwa [MonoidHom.comp_apply, px, te] at this
  · have := hs fun τ => x (e τ)
    rwa [MonoidHom.comp_apply, px, te] at this
end AutomorphicCohomology.DecompositionBaseCase
end
end
section
open Matrix
open scoped ComplexConjugate Kronecker
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology.DecompositionConsStep
open AutomorphicCohomology.AlgebraicSchurLemma AutomorphicCohomology.IsotypicTensorDecomposition AutomorphicCohomology.HighestWeightReduction AutomorphicCohomology.DecompositionBaseCase
variable {n d m : ℕ} {T : Type} [Fintype T]
def ex : (T → GL (Fin n) ℂ) →* (Option T → GL (Fin n) ℂ) where
  toFun y o := o.elim 1 y
  map_one' := by funext o; cases o <;> rfl
  map_mul' x y := by funext o; cases o <;> simp
theorem sg_none_some (g : GL (Fin n) ℂ) (t : T) : sg (none : Option T) g (some t) = 1 := factorEmbedding_apply_of_ne (by simp) g
theorem ex_none (y : T → GL (Fin n) ℂ) : ex y none = 1 := rfl
theorem ex_some (y : T → GL (Fin n) ℂ) (t : T) : ex y (some t) = y t := rfl
theorem dec_x (x : Option T → GL (Fin n) ℂ) : x = sg none (x none) * ex fun t => x (some t) := by
  funext o
  cases o with
  | none => simp [ex_none, singleFactor_same]
  | some t => simp [ex_some, sg_none_some]
theorem comm_x (g : GL (Fin n) ℂ) (y : T → GL (Fin n) ℂ) : sg none g * ex y = ex y * sg none g := by
  funext o
  cases o with
  | none => simp [ex_none, singleFactor_same]
  | some t => simp [ex_some, sg_none_some]
theorem extend_singleFactor (t : T) (g : GL (Fin n) ℂ) : ex (sg t g) = sg (some t) g := by
  funext o
  cases o with
  | none => rw [ex_none, factorEmbedding_apply_of_ne (by simp)]
  | some t' =>
    rw [ex_some]
    by_cases h : t' = t
    · subst h; simp [singleFactor_same]
    · rw [factorEmbedding_apply_of_ne h, factorEmbedding_apply_of_ne (by simpa using h)]
theorem star_singleFactor_none (g : GL (Fin n) ℂ) : st (sg (none : Option T) g) = sg none (UnitaryTraceComparison.dgI g) := by
  funext o
  cases o with
  | none => simp [st, singleFactor_same]
  | some t => simp [st, sg_none_some, conjTransposeInv_one]
theorem st_ex (y : T → GL (Fin n) ℂ) : st (ex y) = ex (st y) := by
  funext o
  cases o with
  | none => simp [st, ex_none, conjTransposeInv_one]
  | some t => simp [st, ex_some]
def cons (Y : HighestWeightModel n) (X : T → HighestWeightModel n) : Option T → HighestWeightModel n := fun o => o.elim Y X
def consIndexEquiv (Y : HighestWeightModel n) (X : T → HighestWeightModel n) {ι : Type} (ε : ι ≃ ∀ τ, Fin (X τ).e) : Fin Y.e × ι ≃ ∀ o, Fin (cons Y X o).e :=
  (Equiv.prodCongr (Equiv.refl _) ε).trans (Equiv.piOptionEquivProd (β := fun o => Fin (cons Y X o).e)).symm
theorem tt_cons (Y : HighestWeightModel n) (X : T → HighestWeightModel n) {ι : Type} (ε : ι ≃ ∀ τ, Fin (X τ).e) (x : Option T → GL (Fin n) ℂ) :
    tt (cons Y X) (consIndexEquiv Y X ε) x = Y.ξ (x none) ⊗ₖ tt X ε fun t => x (some t) := by
  ext ⟨c, a⟩ ⟨c', b⟩
  simp only [tt, of_apply, kroneckerMap_apply, Fintype.prod_option]
  rfl
end AutomorphicCohomology.DecompositionConsStep
end
end
section
open Matrix
open scoped ComplexConjugate Kronecker
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology.DecompositionInduction
open AutomorphicCohomology.AlgebraicSchurLemma AutomorphicCohomology.IsotypicTensorDecomposition AutomorphicCohomology.HighestWeightReduction AutomorphicCohomology.DecompositionBaseCase AutomorphicCohomology.DecompositionConsStep
variable {n d m : ℕ} {T : Type} [Fintype T]
theorem opt (ih : ∀ (d : ℕ) (R : (T → GL (Fin n) ℂ) →* WeilDeligneTheory.Mat d ℂ), Gd R → 1 ∈ DS R) (d : ℕ)
    (R : (Option T → GL (Fin n) ℂ) →* WeilDeligneTheory.Mat d ℂ) (hR : Gd R) (hI : WeilDeligneTheory.Irred R) : 1 ∈ DS R := by
  have h0 : ∀ g, (R.comp (sg none)) (UnitaryTraceComparison.dgI g) = ((R.comp (sg none)) g)ᴴ := fun g => by
    simp only [MonoidHom.comp_apply, ← star_singleFactor_none]
    exact hR.2 _
  have hr : ∀ y, (R.comp ex) (st y) = ((R.comp ex) y)ᴴ := fun y => by
    simp only [MonoidHom.comp_apply, ← st_ex]
    exact hR.2 _
  have hcm : ∀ g y, (R.comp (sg none)) g * (R.comp ex) y = (R.comp ex) y * (R.comp (sg none)) g := fun g y => by
    simp only [MonoidHom.comp_apply, ← map_mul, comm_x]
  have hRx : ∀ x, R x = (R.comp (sg none)) (x none) * (R.comp ex) fun t => x (some t) := fun x => by
    simp only [MonoidHom.comp_apply, ← map_mul, ← dec_x]
  obtain ⟨e, m, a, ξ, Q, Z, an, hw, q1, q2, hZ, hZc, hQ0, hQr⟩ := iso (Rr := R.comp ex) hI.1 (hR.1 none) h0 hcm fun V h1 h2 =>
    hI.2 V fun x v hv => by
      rw [hRx x, ← mulVec_mulVec]
      exact h1 _ _ (h2 _ _ hv)
  let S := cmp (R.comp ex) hZ hZc
  have gS : Gd S := ⟨fun t => alg_cmp (ξ := R.comp (sg (some t))) (ξ' := S.comp (sg t)) Zᴴ Z (fun g => by
    show Zᴴ * R (ex (sg t g)) * Z = _
    rw [extend_singleFactor]; rfl) (hR.1 (some t)), fun x => cmp_st (st := st) hZ hZc hr x⟩
  have hS := ih m S gS
  have kx : ∀ g y, ((ξ g ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) * ((1 : Matrix (Fin e) (Fin e) ℂ) ⊗ₖ S y)) = ξ g ⊗ₖ S y := fun g y => by
    rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have hQx : ∀ x, R x * Q = Q * (ξ (x none) ⊗ₖ (S fun t => x (some t)) : Matrix (Fin e × Fin m) (Fin e × Fin m) ℂ) := fun x => by
    rw [hRx, Matrix.mul_assoc, hQr, ← Matrix.mul_assoc, hQ0, Matrix.mul_assoc]
    congr 1
    exact kx _ _
  have hQl : ∀ x, Qᴴ * R x = (ξ (x none) ⊗ₖ (S fun t => x (some t)) : Matrix (Fin e × Fin m) (Fin e × Fin m) ℂ) * Qᴴ := fun x => by
    calc Qᴴ * R x = Qᴴ * R x * (Q * Qᴴ) := by rw [q2, Matrix.mul_one]
      _ = Qᴴ * (R x * Q) * Qᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hQx, ← Matrix.mul_assoc, q1, Matrix.one_mul]
  let f : WeilDeligneTheory.Mat m ℂ →+ WeilDeligneTheory.Mat d ℂ :=
    { toFun := fun M => Q * ((1 : Matrix (Fin e) (Fin e) ℂ) ⊗ₖ M) * Qᴴ
      map_zero' := by simp
      map_add' := fun x y => by simp [Matrix.mul_add, Matrix.add_mul, Matrix.kronecker_add] }
  have f1 : f 1 = 1 := by
    show Q * ((1 : Matrix (Fin e) (Fin e) ℂ) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) * Qᴴ = 1
    rw [one_kronecker_one, Matrix.mul_one]
    exact q2
  rw [← f1]
  refine map_mem_factoringSpan (R' := R) f ?_ hS
  rintro M ⟨ι, fi, X, ε, p, s, hp, hs, rfl⟩
  let Y : HighestWeightModel n := ⟨a, e, ξ, an, hw⟩
  refine ⟨Fin e × ι, inferInstance, cons Y X, consIndexEquiv Y X ε, ((1 : Matrix (Fin e) (Fin e) ℂ) ⊗ₖ p) * Qᴴ, Q * ((1 : Matrix (Fin e) (Fin e) ℂ) ⊗ₖ s),
    fun x => ?_, fun x => ?_, ?_⟩
  · rw [tt_cons, Matrix.mul_assoc, hQl, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    congr 1
    show ((1 : Matrix (Fin e) (Fin e) ℂ) ⊗ₖ p) * (ξ (x none) ⊗ₖ S _) = (ξ (x none) ⊗ₖ tt X ε _) * ((1 : Matrix (Fin e) (Fin e) ℂ) ⊗ₖ p)
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, hp, Matrix.one_mul, Matrix.mul_one]
  · rw [tt_cons, ← Matrix.mul_assoc, hQx, Matrix.mul_assoc, Matrix.mul_assoc]
    congr 1
    show (ξ (x none) ⊗ₖ S _) * ((1 : Matrix (Fin e) (Fin e) ℂ) ⊗ₖ s) = ((1 : Matrix (Fin e) (Fin e) ℂ) ⊗ₖ s) * (ξ (x none) ⊗ₖ tt X ε _)
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, hs, Matrix.one_mul, Matrix.mul_one]
  · show Q * ((1 : Matrix (Fin e) (Fin e) ℂ) ⊗ₖ s) * (((1 : Matrix (Fin e) (Fin e) ℂ) ⊗ₖ p) * Qᴴ) = Q * ((1 : Matrix (Fin e) (Fin e) ℂ) ⊗ₖ (s * p)) * Qᴴ
    rw [← Matrix.mul_assoc, Matrix.mul_assoc Q, ← mul_kronecker_mul, Matrix.one_mul]
theorem dec_all (T : Type) [Fintype T] : ∀ (d : ℕ) (R : (T → GL (Fin n) ℂ) →* WeilDeligneTheory.Mat d ℂ), Gd R → 1 ∈ DS R := by
  refine Fintype.induction_empty_option (P := fun T _ => ∀ (d : ℕ) (R : (T → GL (Fin n) ℂ) →* WeilDeligneTheory.Mat d ℂ), Gd R → 1 ∈ DS R) ?_ ?_ ?_ T
  · intro α β _ e h
    letI : Fintype α := Fintype.ofEquiv β e.symm
    exact one_mem_factoringSpan_of_equiv e h
  · exact fun d R _ => base R
  · intro α _ ih d
    exact red (fun d R h i => opt ih d R h i) d
end AutomorphicCohomology.DecompositionInduction
end
end
section
open Matrix
open scoped ComplexConjugate Kronecker
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology.RationalRepDecomposition₂
open AutomorphicCohomology.AlgebraicSchurLemma AutomorphicCohomology.HighestWeightReduction AutomorphicCohomology.DecompositionBaseCase AutomorphicCohomology.DecompositionInduction
variable {n d : ℕ} {T : Type} [Fintype T]
def IsRationalProductRep (R : (T → GL (Fin n) ℂ) →* WeilDeligneTheory.Mat d ℂ) : Prop :=
  ∃ (m : ℕ) (P : Fin d → Fin d → MvPolynomial (T × Fin n × Fin n) ℂ), ∀ x p q,
    R x p q * (∏ τ, (x τ).val.det) ^ m = MvPolynomial.eval (fun z => (x z.1).val z.2.1 z.2.2) (P p q)
theorem ev_b {σ σ' : Type} (f : σ → MvPolynomial σ' ℂ) (v : σ' → ℂ) (p : MvPolynomial σ ℂ) :
    MvPolynomial.eval v (MvPolynomial.bind₁ f p) = MvPolynomial.eval (fun z => MvPolynomial.eval v (f z)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i ih => simp [ih]
theorem prod_det_singleFactor (τ : T) (g : GL (Fin n) ℂ) : ∏ t, (sg τ g t).val.det = g.val.det := by
  rw [Finset.prod_eq_single τ]
  · rw [singleFactor_same]
  · intro t _ h
    rw [factorEmbedding_apply_of_ne h]; simp
  · simp
open Classical in
theorem algebraic_comp_singleFactor {R : (T → GL (Fin n) ℂ) →* WeilDeligneTheory.Mat d ℂ} (h : IsRationalProductRep R) (τ : T) : UnitaryTraceComparison.Wt.Alg (R.comp (sg τ)) := by
  obtain ⟨m, P, e⟩ := h
  refine ⟨m, fun i j => MvPolynomial.bind₁ (fun z : T × Fin n × Fin n =>
    if z.1 = τ then MvPolynomial.X (z.2.1, z.2.2) else MvPolynomial.C ((1 : Matrix (Fin n) (Fin n) ℂ) z.2.1 z.2.2)) (P i j), fun g i j => ?_⟩
  have := e (sg τ g) i j
  rw [prod_det_singleFactor] at this
  rw [MonoidHom.comp_apply, this, ev_b]
  refine congrArg (fun v => MvPolynomial.eval v (P i j)) (funext fun z => ?_)
  by_cases hz : z.1 = τ
  · simp [hz, singleFactor_same]
  · simp [hz, factorEmbedding_apply_of_ne hz]
theorem continuous_rationalRep_on_compact {R : (T → GL (Fin n) ℂ) →* WeilDeligneTheory.Mat d ℂ} (h : IsRationalProductRep R) (i j) :
    Continuous fun k : T → LocalHarmonicAnalysis.Lr.MaximalCompactGL ℂ n => R (fun τ => (k τ).1) i j := by
  obtain ⟨m, P, e⟩ := h
  have c : ∀ a b τ, Continuous fun k : T → LocalHarmonicAnalysis.Lr.MaximalCompactGL ℂ n => ((k τ).1).val a b := fun a b τ => by
    have h1 : Continuous fun k : T → LocalHarmonicAnalysis.Lr.MaximalCompactGL ℂ n => (k τ).1 := continuous_subtype_val.comp (continuous_apply τ)
    have h2 : Continuous fun k : T → LocalHarmonicAnalysis.Lr.MaximalCompactGL ℂ n => ((k τ).1).val := Units.continuous_val.comp h1
    exact h2.matrix_elem a b
  have d0 : Continuous fun k : T → LocalHarmonicAnalysis.Lr.MaximalCompactGL ℂ n => ∏ τ, ((k τ).1).val.det := by
    refine continuous_finsetProd _ fun τ _ => ?_
    exact Continuous.matrix_det (continuous_matrix fun a b => c a b τ)
  have n0 : ∀ k : T → LocalHarmonicAnalysis.Lr.MaximalCompactGL ℂ n, (∏ τ, ((k τ).1).val.det) ^ m ≠ 0 := fun k =>
    pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun τ _ => (Matrix.GeneralLinearGroup.det (k τ).1).ne_zero)
  have eq : (fun k : T → LocalHarmonicAnalysis.Lr.MaximalCompactGL ℂ n => R (fun τ => (k τ).1) i j) = fun k =>
      MvPolynomial.eval (fun z => ((k z.1).1).val z.2.1 z.2.2) (P i j) / (∏ τ, ((k τ).1).val.det) ^ m := funext fun k => by
    rw [eq_div_iff (n0 k)]
    exact e _ i j
  rw [eq]
  refine Continuous.div ?_ (d0.pow m) n0
  exact (MvPolynomial.continuous_eval (P i j)).comp (continuous_pi fun z => c _ _ _)
def conjugateRepresentation₂ {H : Type} [Group H] (R : H →* WeilDeligneTheory.Mat d ℂ) {C C' : WeilDeligneTheory.Mat d ℂ} (h1 : C * C' = 1) (h2 : C' * C = 1) : H →* WeilDeligneTheory.Mat d ℂ where
  toFun x := C * R x * C'
  map_one' := by rw [map_one, Matrix.mul_one, h1]
  map_mul' x y := by
    rw [map_mul]
    calc C * (R x * R y) * C' = C * R x * 1 * R y * C' := by simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = _ := by rw [← h2]; simp only [Matrix.mul_assoc]
theorem st_sg' (τ : T) (g : GL (Fin n) ℂ) : st (sg τ g) = sg τ (UnitaryTraceComparison.dgI g) := by
  funext t
  by_cases h : t = τ
  · subst h
    simp [st, singleFactor_same]
  · simp [st, factorEmbedding_apply_of_ne h, conjTransposeInv_one]
theorem st_all {R : (T → GL (Fin n) ℂ) →* WeilDeligneTheory.Mat d ℂ} (h : ∀ τ g, R (sg τ (UnitaryTraceComparison.dgI g)) = (R (sg τ g))ᴴ) (x) : R (st x) = (R x)ᴴ := by
  classical
  have key : ∀ S : Finset T, ∀ x : T → GL (Fin n) ℂ, (∀ τ ∉ S, x τ = 1) → R (st x) = (R x)ᴴ := fun S => by
    induction S using Finset.induction_on with
    | empty =>
      intro x hx
      have e : x = 1 := funext fun τ => hx τ (by simp)
      have e' : st x = 1 := by
        funext τ
        simp [st, e, conjTransposeInv_one]
      rw [e', e]; simp
    | insert a S ha ih =>
      intro x hx
      set y := Function.update x a 1 with hy
      have y1 : ∀ τ ∉ S, y τ = 1 := fun τ hτ => by
        by_cases e : τ = a
        · subst e; simp [hy]
        · rw [hy, Function.update_of_ne e]
          exact hx τ (by simp [e, hτ])
      have e1 : x = y * sg a (x a) := by
        funext τ
        by_cases e : τ = a
        · subst e; simp [hy, singleFactor_same]
        · simp [hy, Function.update_of_ne e, factorEmbedding_apply_of_ne e]
      have e2 : st x = sg a (UnitaryTraceComparison.dgI (x a)) * st y := by
        funext τ
        by_cases e : τ = a
        · subst e; simp [st, hy, singleFactor_same, conjTransposeInv_one]
        · simp [st, hy, Function.update_of_ne e, factorEmbedding_apply_of_ne e]
      rw [e2, map_mul, h, ih y y1]
      conv_rhs => rw [e1, map_mul, conjTranspose_mul]
  exact key Finset.univ x (by simp)
theorem dec_poly {R : (T → GL (Fin n) ℂ) →* WeilDeligneTheory.Mat d ℂ} (h : IsRationalProductRep R) : 1 ∈ DS R := by
  let ρ : (T → LocalHarmonicAnalysis.Lr.MaximalCompactGL ℂ n) →* WeilDeligneTheory.Mat d ℂ :=
    { toFun := fun k => R fun τ => (k τ).1, map_one' := map_one R, map_mul' := fun x y => by rw [← map_mul]; rfl }
  obtain ⟨C, C', h1, h2, hu⟩ := WeylUnitaryTrick.ex_P (ρ := ρ) (continuous_rationalRep_on_compact h)
  let R1 := conjugateRepresentation₂ R h1 h2
  have a1 : ∀ τ, UnitaryTraceComparison.Wt.Alg (R1.comp (sg τ)) := fun τ =>
    alg_cmp (ξ := R.comp (sg τ)) (ξ' := R1.comp (sg τ)) C C' (fun g => rfl) (algebraic_comp_singleFactor h τ)
  have u1 : ∀ τ, ∀ k ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin n), ((R1.comp (sg τ)) k)ᴴ * (R1.comp (sg τ)) k = 1 := fun τ k hk => by
    classical
    have := hu (Pi.mulSingle τ ⟨k, hk⟩)
    have e : ρ (Pi.mulSingle τ ⟨k, hk⟩) = R (sg τ k) := by
      show R _ = R _
      congr 1
      funext t
      by_cases ht : t = τ
      · subst ht; simp [singleFactor_same]
      · simp [factorEmbedding_apply_of_ne ht, ht]
    rwa [e] at this
  have g1 : Gd R1 := ⟨a1, st_all fun τ g => UnitaryStarCompatibility.star_of_unit (ξ := R1.comp (sg τ)) (a1 τ) (u1 τ) g⟩
  have hD := dec_all T d R1 g1
  let f : WeilDeligneTheory.Mat d ℂ →+ WeilDeligneTheory.Mat d ℂ := { toFun := fun M => C' * M * C, map_zero' := by simp,
                                                                      map_add' := fun x y => by simp [Matrix.mul_add, Matrix.add_mul] }
  have f1 : f 1 = 1 := by
    show C' * 1 * C = 1
    rw [Matrix.mul_one, h2]
  rw [← f1]
  refine map_mem_factoringSpan (R' := R) f ?_ hD
  rintro M ⟨ι, fi, X, ε, p, s, hp, hs, rfl⟩
  have r1 : ∀ x, R1 x * C = C * R x := fun x => by
    show C * R x * C' * C = _
    rw [Matrix.mul_assoc, h2, Matrix.mul_one]
  have r2 : ∀ x, C' * R1 x = R x * C' := fun x => by
    show C' * (C * R x * C') = _
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h2, Matrix.one_mul]
  refine ⟨ι, fi, X, ε, p * C, C' * s, fun x => ?_, fun x => ?_, ?_⟩
  · rw [Matrix.mul_assoc, ← r1, ← Matrix.mul_assoc, hp, Matrix.mul_assoc]
  · rw [← Matrix.mul_assoc, ← r2, Matrix.mul_assoc, hs, Matrix.mul_assoc]
  · show C' * s * (p * C) = C' * (s * p) * C
    simp only [Matrix.mul_assoc]
end AutomorphicCohomology.RationalRepDecomposition₂
end
end
section
open Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicCohomology
namespace TensorRepresentationSummand
open AutomorphicCohomology.HighestWeightReduction AutomorphicCohomology.RationalRepDecomposition₂
variable {N m : ℕ}

def tensorPowerHom (N m : ℕ) : GL (Fin N) ℂ →* Matrix (Fin m → Fin N) (Fin m → Fin N) ℂ :=
  DefiniteUnitaryGroup.piHom (J := Fin m) (d := fun _ => N) fun _ => Units.coeHom _
theorem tensorPowerHom_apply (g : GL (Fin N) ℂ) : tensorPowerHom N m g = tens m g.val := rfl

def tupleEquivFin (N m : ℕ) : (Fin m → Fin N) ≃ Fin (Fintype.card (Fin m → Fin N)) := Fintype.equivFin _

def rr (N m : ℕ) : (Unit → GL (Fin N) ℂ) →* WeilDeligneTheory.Mat (Fintype.card (Fin m → Fin N)) ℂ where
  toFun x := (tensorPowerHom N m (x ())).submatrix (tupleEquivFin N m).symm (tupleEquivFin N m).symm
  map_one' := by simp [submatrix_one_equiv]
  map_mul' x y := by simp [submatrix_mul_equiv]

theorem isRationalProductRep_tensorPower : IsRationalProductRep (rr N m) := ⟨0, fun p q => ∏ t, MvPolynomial.X ((), (tupleEquivFin N m).symm p t, (tupleEquivFin N m).symm q t),
  fun x p q => by simp [rr, tensorPowerHom_apply, tens, map_prod]⟩

theorem find {d : ℕ} {R : (Unit → GL (Fin N) ℂ) →* WeilDeligneTheory.Mat d ℂ} (w : Fin d → ℂ) {M : WeilDeligneTheory.Mat d ℂ} (hM : M ∈ DS R)
    (h : M *ᵥ w ≠ 0) : ∃ M', FactorsThroughTensorProduct R M' ∧ M' *ᵥ w ≠ 0 := by
  revert h
  induction hM using AddSubmonoid.closure_induction with
  | mem x hx => exact fun h => ⟨x, hx, h⟩
  | zero => exact fun h => absurd (zero_mulVec w) h
  | add x y _ _ hx hy =>
    intro h
    rw [add_mulVec] at h
    by_cases h1 : x *ᵥ w = 0
    · rw [h1, zero_add] at h
      exact hy h
    · exact hx h1

theorem piece (v : (Fin m → Fin N) → ℂ) (hv : v ≠ 0) : ∃ (a' : Fin N → ℤ) (e1 : ℕ) (ξ1 : GL (Fin N) ℂ →* WeilDeligneTheory.Mat e1 ℂ)
    (q : Matrix (Fin e1) (Fin m → Fin N) ℂ), DefiniteUnitaryGroup.IsHighestWeightRep a' ξ1 ∧ q *ᵥ v ≠ 0 ∧ ∀ g : GL (Fin N) ℂ, q * tens m g.val = ξ1 g * q := by
  set e := tupleEquivFin N m
  let w : Fin (Fintype.card (Fin m → Fin N)) → ℂ := fun k => v (e.symm k)
  have hw : (1 : WeilDeligneTheory.Mat _ ℂ) *ᵥ w ≠ 0 := by
    rw [one_mulVec]
    intro h0
    exact hv (funext fun t => by simpa [w] using congrFun h0 (e t))
  obtain ⟨M, ⟨ι, _, X, ε, p, s, hp, -, rfl⟩, hM⟩ := find w (dec_poly isRationalProductRep_tensorPower) hw
  have hpw : p *ᵥ w ≠ 0 := fun h0 => hM (by rw [← mulVec_mulVec, h0, mulVec_zero])
  let ε' : ι ≃ Fin (X ()).e := ε.trans (Equiv.piUnique fun τ : Unit => Fin (X τ).e)
  have htt : ∀ x, (tt X ε x).submatrix ε'.symm ε'.symm = (X ()).ξ (x ()) := fun x => by
    ext i j
    simp [tt, ε']
  refine ⟨(X ()).a, (X ()).e, (X ()).ξ, p.submatrix ε'.symm e, (X ()).hw, fun h0 => hpw ?_, fun g => ?_⟩
  · funext k
    have := congrFun h0 (ε' k)
    simp only [mulVec, dotProduct, submatrix_apply, Equiv.symm_apply_apply, Pi.zero_apply] at this
    show (p *ᵥ w) k = 0
    rw [← this]
    simp only [mulVec, dotProduct]
    exact (Fintype.sum_equiv e _ _ fun t => by simp [w]).symm
  · have e2 : tens m g.val = (rr N m fun _ => g).submatrix e e := by
      ext p1 q1
      simp [rr, tensorPowerHom_apply, e]
    have h3 := htt fun _ => g
    rw [e2, submatrix_mul_equiv, hp, ← h3, submatrix_mul_equiv]

end TensorRepresentationSummand
end AutomorphicCohomology
end
end
section
open Matrix
open scoped ComplexOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicCohomology
namespace TensorStarCompatibility
variable {N : ℕ}

theorem unit_sum {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : GL (Fin N) ℂ →* Matrix ι ι ℂ) (hρ : ∀ g, ρ (UnitaryTraceComparison.dgI g) = (ρ g)ᴴ)
    {d : ℕ} (ξ : GL (Fin N) ℂ →* WeilDeligneTheory.Mat d ℂ) (hi : WeilDeligneTheory.Irred ξ) (hξ : ∀ g, ξ (UnitaryTraceComparison.dgI g) = (ξ g)ᴴ)
    (q : Matrix (Fin d) ι ℂ) (hq0 : q ≠ 0) (hq : ∀ g, q * ρ g = ξ g * q) :
    ∃ (I : Matrix ι (Fin d) ℂ) (P : Matrix (Fin d) ι ℂ), P * I = 1 ∧ ∀ g, ρ g * I = I * ξ g ∧ P * ρ g = ξ g * P := by
  have hs : ∀ g, ρ g * qᴴ = qᴴ * ξ g := fun g => by
    have := congrArg conjTranspose (hq (UnitaryTraceComparison.dgI g))
    rwa [hρ, hξ, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_conjTranspose] at this
  obtain ⟨c, hc⟩ := hi.scalar (q * qᴴ) fun g => by
    rw [← Matrix.mul_assoc, ← hq, Matrix.mul_assoc, hs, ← Matrix.mul_assoc]
  have c0 : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hc
    exact hq0 (self_mul_conjTranspose_eq_zero.1 hc)
  refine ⟨c⁻¹ • qᴴ, q, ?_, fun g => ⟨?_, hq g⟩⟩
  · rw [Matrix.mul_smul, hc, smul_smul, inv_mul_cancel₀ c0, one_smul]
  · rw [Matrix.mul_smul, hs, Matrix.smul_mul]

theorem star_tens (m : ℕ) (g : GL (Fin N) ℂ) : tens m (UnitaryTraceComparison.dgI g).val = (tens m g.val)ᴴ := by
  ext p q
  simp [tens, conjTranspose_apply, UnitaryTraceComparison.dgI]

end TensorStarCompatibility
open TensorStarCompatibility

theorem highestWeightUniqueness_holds : HighestWeightUniqueness := fun _ _ _ _ _ _ h h' => UnitaryBaseChange.UClH.iso_of_same_highestWeight h h'

theorem highestWeightTensorSummand_holds : HighestWeightTensorSummand := by
  intro N d m a ξ h ha h0 hm
  obtain ⟨v, hv, heig⟩ := TensorHighestWeightVector.exists_highestWeightVector_tensorPower a ha h0 hm
  obtain ⟨a', e1, ξ1, q1, h1, hq1, hint⟩ := TensorRepresentationSummand.piece v hv
  have hw1 : DefiniteUnitaryGroup.IsHighestWeightRep a ξ1 := ⟨h1.1, h1.2.1, q1 *ᵥ v, hq1, fun b hb => by
    rw [mulVec_mulVec, ← hint, ← mulVec_mulVec, heig b.val hb, mulVec_smul]⟩
  obtain ⟨ξu, hu, hKU, -⟩ := UnitaryBaseChange.Wt.uni h
  have hst : ∀ g, ξu (UnitaryTraceComparison.dgI g) = (ξu g)ᴴ := UnitaryStarCompatibility.star_of_unit (UnitaryBaseChange.Wt.hwA hu) hKU
  obtain ⟨T, T', -, hT'T, hT⟩ := UnitaryBaseChange.UClH.iso_of_same_highestWeight hw1 hu
  have hq0 : T * q1 ≠ 0 := fun h2 => hq1 (by
    rw [show q1 = T' * (T * q1) by rw [← Matrix.mul_assoc, hT'T, Matrix.one_mul], h2, Matrix.mul_zero, zero_mulVec])
  have hq : ∀ g, T * q1 * TensorRepresentationSummand.tensorPowerHom N m g = ξu g * (T * q1) := fun g => by
    rw [TensorRepresentationSummand.tensorPowerHom_apply, Matrix.mul_assoc, hint, ← Matrix.mul_assoc, hT, Matrix.mul_assoc]
  obtain ⟨I, P, hPI, hIP⟩ := unit_sum (TensorRepresentationSummand.tensorPowerHom N m) (star_tens m) ξu hu.2.1 hst _ hq0 hq
  obtain ⟨S, S', hSS', hS'S, hS⟩ := UnitaryBaseChange.UClH.iso_of_same_highestWeight hu h
  have hS2 : ∀ g, ξu g * S' = S' * ξ g := fun g => by
    calc ξu g * S' = S' * S * ξu g * S' := by rw [hS'S, Matrix.one_mul]
      _ = S' * (S * ξu g) * S' := by rw [Matrix.mul_assoc S']
      _ = S' * ξ g * (S * S') := by rw [hS, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ S']
      _ = S' * ξ g := by rw [hSS', Matrix.mul_one]
  refine ⟨I * S', S * P, ?_, fun g => ⟨?_, ?_⟩⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc P, hPI, Matrix.one_mul, hSS']
  · rw [← Matrix.mul_assoc, ← TensorRepresentationSummand.tensorPowerHom_apply, (hIP g).1, Matrix.mul_assoc, hS2, ← Matrix.mul_assoc]
  · rw [Matrix.mul_assoc, ← TensorRepresentationSummand.tensorPowerHom_apply, (hIP g).2, ← Matrix.mul_assoc, hS, Matrix.mul_assoc]

end AutomorphicCohomology

end
end
