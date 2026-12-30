import Gln.Results.Clauses.AutomorphicForms.JointSatoTate.AnalyticSteps
import Gln.Results.Clauses.AutomorphicForms.NewformSatoTate.EquidistributedClasses
import Gln.Results.Clauses.EllipticCurves.SatoTate.CompactSubgroupsSL2

set_option autoImplicit false

noncomputable section

open NumberField MeasureTheory Filter Topology Matrix Complex
open GeneralLinearForms.MainStatements₂ (ComplexUnitaryGroup₂ unitaryMatrixEigenvalues)
open GeneralLinearForms.MainStatements₂.Sato2 (UnitaryGroupProduct₃)
open scoped Kronecker ComplexConjugate

namespace MainClauses.ArithmeticGeometry.Joint
open SatoTateMaximalCompact SatoTateMaximalCompact.WeylCriterionMean Law

section
variable {Γ Γ' m : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [MeasurableSpace Γ] [BorelSpace Γ]
  [Group Γ'] [TopologicalSpace Γ'] [IsTopologicalGroup Γ'] [CompactSpace Γ'] [MeasurableSpace Γ'] [BorelSpace Γ'] [Fintype m] [DecidableEq m]
  (μ : Measure Γ) [μ.IsHaarMeasure] [IsProbabilityMeasure μ] (μ' : Measure Γ') [μ'.IsHaarMeasure] [IsProbabilityMeasure μ']

theorem mul_mean (T : Γ →* Matrix m m ℂ) (hT : Continuous T) (h) : T h * matrixIntegral μ T = matrixIntegral μ T := by
  have := mul_matrixIntegral_mul μ (T h) 1 hT
  simp only [mul_one, ← map_mul] at this
  rw [this, mi_mul_left_eq μ T h]

omit [IsTopologicalGroup Γ] [μ.IsHaarMeasure] in
theorem mean_mul (T : Γ →* Matrix m m ℂ) (hT : Continuous T) {X : Matrix m m ℂ} (h : ∀ x, T x * X = X) : matrixIntegral μ T * X = X := by
  have := mul_matrixIntegral_mul μ 1 X hT
  simp only [one_mul, h] at this
  rw [this]
  ext i j
  simp [matrixIntegral]

theorem fixes_mean (T : Γ →* Matrix m m ℂ) (hT : Continuous T) (T' : Γ' →* Matrix m m ℂ) (hT' : Continuous T') (sub : ∀ x, ∃ y, T' y = T x)
    (h : ∫ x, (T x).trace ∂μ = ∫ y, (T' y).trace ∂μ') (c) : T' c * matrixIntegral μ T = matrixIntegral μ T := by
  have a := mean_mul μ T hT (mul_mean μ T hT)
  have b := mean_mul μ' T' hT' (mul_mean μ' T' hT')
  have d := mean_mul μ T hT (X := matrixIntegral μ' T') fun x => by
    obtain ⟨y, e⟩ := sub x
    rw [← e, mul_mean μ' T' hT']
  have t := (map_matrixIntegral μ (traceLinearMap m ℂ ℂ) hT).trans (h.trans (map_matrixIntegral μ' (traceLinearMap m ℂ ℂ) hT').symm)
  simp only [traceLinearMap_apply] at t
  have k := mul_mean μ' T' hT' c
  generalize matrixIntegral μ T = P at *
  generalize matrixIntegral μ' T' = Q at *
  have idem : (P - Q * P) * (P - Q * P) = P - Q * P := by
    rw [mul_sub, sub_mul, sub_mul, a, mul_assoc Q, a, ← mul_assoc P, d, mul_assoc Q, ← mul_assoc P, d, ← mul_assoc, b, sub_self, sub_zero]
  have idem' : IsIdempotentElem (P - Q * P).toLin' := by
    rw [IsIdempotentElem, Module.End.mul_eq_comp, ← toLin'_mul, idem]
  have z := (LinearMap.IsIdempotentElem.isProj_range _ idem').trace
  rw [trace_toLin'_eq, trace_sub, trace_mul_comm, d, t, sub_self, eq_comm, Nat.cast_eq_zero, Submodule.finrank_eq_zero, LinearMap.range_eq_bot,
    LinearEquiv.map_eq_zero_iff, sub_eq_zero] at z
  rw [z, ← mul_assoc, k]

theorem onto_of_moments (j : Γ →* Matrix m m ℂ) (hj : Continuous j) (j' : Γ' →* Matrix m m ℂ) (hj' : Continuous j') (sub : ∀ x, ∃ y, j' y = j x)
    (h : ∀ a b : ℕ, ∫ x, (j x).trace ^ a * (j x⁻¹).trace ^ b ∂μ = ∫ y, (j' y).trace ^ a * (j' y⁻¹).trace ^ b ∂μ') (c : Γ') : ∃ x, j x = j' c := by
  let p := j.toHomUnits
  let p' := j'.toHomUnits
  have hp : Continuous p := Units.continuous_iff.2 ⟨hj, hj.comp continuous_inv⟩
  have hp' : Continuous p' := Units.continuous_iff.2 ⟨hj', hj'.comp continuous_inv⟩
  have sub' (x) : p x ∈ p'.range := (sub x).imp fun _ e => Units.ext e
  have hc : Continuous fun x => p' c * p x := continuous_const.mul hp
  have key : ∀ q ∈ regularFunctionsGL m, Continuous q ∧ ∫ x, q (p' c * p x) ∂μ = ∫ x, q (p x) ∂μ := fun q hq => by
    have hq' := st_tens.span q hq
    clear hq
    induction hq' using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, b, s, t, rfl⟩ := hx
      let S : GL m ℂ →* Matrix _ _ ℂ := ⟨⟨tens a b, st_tens.one a b⟩, st_tens.mul a b⟩
      have hS : Continuous S := continuous_matrix fun u v => zariskiClosureProperties_holds.continuous _ (st_tens.mem a b u v)
      have f := fixes_mean μ μ' (S.comp p) (hS.comp hp) (S.comp p') (hS.comp hp') (fun x => (sub' x).imp fun _ e => congrArg S e) (by
        have e (g) : (S g).trace = _ := st_tens.trace a b g
        simp only [MonoidHom.comp_apply, e]
        exact h a b) c
      have g := mul_matrixIntegral_mul μ (S (p' c)) 1 (hS.comp hp)
      simp only [mul_one, Function.comp, ← map_mul] at g
      exact ⟨hS.matrix_elem s t, congrFun₂ (g.symm.trans f) s t⟩
    | zero => exact ⟨continuous_const, rfl⟩
    | add x y _ _ hx hy =>
      refine ⟨hx.1.add hy.1, ?_⟩
      exact (integral_add (intg μ (hx.1.comp hc)) (intg μ (hy.1.comp hc))).trans ((congrArg₂ _ hx.2 hy.2).trans (integral_add (intg μ (hx.1.comp hp)) (intg μ (hy.1.comp hp))).symm)
    | smul r x _ hx =>
      refine ⟨hx.1.const_smul r, ?_⟩
      simp only [Pi.smul_apply, integral_smul, hx.2]
  by_contra no
  have : CompactSpace p'.range := isCompact_iff_compactSpace.1 (isCompact_range hp')
  let A : Γ → p'.range := fun x => ⟨p x, sub' x⟩
  let B : Γ → p'.range := fun x => ⟨p' c * p x, mul_mem ⟨c, rfl⟩ (sub' x)⟩
  obtain ⟨f, f0, f1, -⟩ := exists_continuous_zero_one_of_isClosed (isCompact_range (f := A) (hp.subtype_mk _)).isClosed (isCompact_range (f := B) (hc.subtype_mk _)).isClosed
    (Set.disjoint_left.2 fun _ ⟨x, e⟩ ⟨y, e'⟩ => no ⟨x * y⁻¹, by
      have : p (x * y⁻¹) = p' c := by rw [map_mul, map_inv, mul_inv_eq_iff_eq_mul]; exact congrArg Subtype.val (e.trans e'.symm)
      exact congrArg Units.val this⟩)
  obtain ⟨q, hq, near⟩ := Compact.exists_near p'.range.subtype (fun x => (f x : ℂ)) continuous_subtype_val Subtype.val_injective
    (continuous_ofReal.comp f.continuous) (1 / 3) (by norm_num)
  obtain ⟨cq, e⟩ := key q hq
  have a := integral_near μ (a := fun _ => 0) (b := fun x => q (p x)) continuous_const (cq.comp hp) fun x => by simpa [f0 ⟨x, rfl⟩] using near (A x)
  have b := integral_near μ (a := fun _ => 1) (b := fun x => q (p' c * p x)) continuous_const (cq.comp hc) fun x => by simpa [f1 ⟨x, rfl⟩] using near (B x)
  rw [e] at b
  simp only [integral_const, probReal_univ, one_smul] at a b
  have := norm_sub_le_of_le b a
  norm_num at this
end

open Grp in
theorem exists_commutator (u : ComplexUnitaryGroup₂ 2) (h : u.val.det = 1) : ∃ s t : ComplexUnitaryGroup₂ 2, s.val.det = 1 ∧ t.val.det = 1 ∧ u = s * t * s⁻¹ * t⁻¹ := by
  obtain ⟨e, n⟩ := eq_M (mem_specialUnitaryGroup_iff.2 ⟨u.2, h⟩)
  have le : |(u.val 0 0).re| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith [normSq_nonneg (u.val 0 1), normSq_apply (u.val 0 0), mul_self_nonneg (u.val 0 0).im])
  let f := exp ((Real.arccos (u.val 0 0).re / 2 : ℝ) * I)
  have nf : normSq f = 1 := by rw [normSq_eq_norm_sq, norm_exp_ofReal_mul_I, one_pow]
  obtain ⟨c, d, n', cj⟩ := exists_diagonal (e := f * f) n (by rw [map_mul, nf, mul_one]) (by
    rw [← exp_add, ← add_mul, ← ofReal_add, add_halves, exp_ofReal_mul_I_re, Real.cos_arccos (abs_le.1 le).1 (abs_le.1 le).2])
  have nf' : normSq f + normSq 0 = 1 := by simpa using nf
  have nw : normSq 0 + normSq 1 = 1 := by simp
  let V : ComplexUnitaryGroup₂ 2 := ⟨_, (M_mem n').1⟩
  let S : ComplexUnitaryGroup₂ 2 := ⟨_, (M_mem nf').1⟩
  let W : ComplexUnitaryGroup₂ 2 := ⟨_, (M_mem nw).1⟩
  have det (x : ComplexUnitaryGroup₂ 2) : (V⁻¹ * x * V).val.det = x.val.det := by
    have : V.val * (V⁻¹ * x).val = x.val := congrArg Subtype.val (mul_inv_cancel_left V x)
    rw [Submonoid.coe_mul, det_mul_comm, this]
  refine ⟨V⁻¹ * S * V, V⁻¹ * W * V, (det _).trans (M_mem nf').2, (det _).trans (M_mem nw).2, ?_⟩
  have : V * u = S * W * S⁻¹ * W⁻¹ * V := Subtype.ext (by
    show M c d * u.val = M f 0 * M 0 1 * star (M f 0) * star (M 0 1) * M c d
    rw [e, cj]
    simp [M_star, M_mul])
  rw [← inv_mul_cancel_left V u, this]
  group

def adjoint : ComplexUnitaryGroup₂ 2 →* Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ where
  toFun x := x.val ⊗ₖ x.val.map conj
  map_one' := by simp
  map_mul' x y := by rw [Submonoid.coe_mul, Matrix.map_mul, mul_kronecker_mul]

theorem adjoint_apply (x : ComplexUnitaryGroup₂ 2) (a b : Fin 2 × Fin 2) : adjoint x a b = x.val a.1 b.1 * conj (x.val a.2 b.2) := rfl

theorem adjoint_cont : Continuous adjoint := continuous_matrix fun a b =>
  (continuous_subtype_val.matrix_elem a.1 b.1).mul (continuous_conj.comp (continuous_subtype_val.matrix_elem a.2 b.2))

theorem adjoint_character (x : ComplexUnitaryGroup₂ 2) : (adjoint x).trace = (‖x.val.trace‖ : ℂ) ^ 2 := by
  rw [← mul_conj', AddMonoidHom.map_trace]
  exact trace_kronecker _ _

theorem adjoint_act {x y : ComplexUnitaryGroup₂ 2} (e : adjoint x = adjoint y) (z : ComplexUnitaryGroup₂ 2) : x * z * x⁻¹ = y * z * y⁻¹ := Subtype.ext (Matrix.ext fun a b => by
  have e' (c d : Fin 2) := congrFun₂ e (a, b) (c, d)
  simp only [adjoint_apply] at e'
  show (x.val * z.val * x.valᴴ) a b = (y.val * z.val * y.valᴴ) a b
  simp only [mul_apply, Fin.sum_univ_two, conjTranspose_apply, star_def]
  linear_combination z.val 0 0 * e' 0 0 + z.val 1 0 * e' 1 0 + z.val 0 1 * e' 0 1 + z.val 1 1 * e' 1 1)

theorem adjoint_special (x : ComplexUnitaryGroup₂ 2) : ∃ y : ComplexUnitaryGroup₂ 2, y.val.det = 1 ∧ adjoint y = adjoint x := by
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_eq_mul_self (conj x.val.det)
  have u : x.val.det * conj x.val.det = 1 := (det_of_mem_unitary x.2).2
  have one : ‖x.val.det‖ = 1 := CStarRing.norm_of_mem_unitary (det_of_mem_unitary x.2)
  have n : c * conj c = 1 := by
    have := congrArg norm hc
    rw [norm_conj, one, norm_mul] at this
    rw [mul_conj', sq, ← ofReal_mul, ← this, ofReal_one]
  refine ⟨⟨c • x.val, mem_unitaryGroup_iff.2 ?_⟩, ?_, Matrix.ext fun a b => ?_⟩
  · rw [star_smul, smul_mul_smul_comm, star_def, n, one_smul, x.2.2]
  · show (c • x.val).det = 1
    rw [det_smul, Fintype.card_fin, sq, ← hc, mul_comm, u]
  · simp only [adjoint_apply, Matrix.smul_apply, smul_eq_mul, map_mul]
    linear_combination (x.val a.1 b.1 * conj (x.val a.2 b.2)) * n

theorem exists_adjoint (J : Type) [Fintype J] [DecidableEq J] : ∃ j : (UnitaryGroupProduct₃ fun _ : J => 2) →* Matrix ((Fin 2 × Fin 2) × J) ((Fin 2 × Fin 2) × J) ℂ, Continuous j ∧
    (∀ x, (j x).trace = ∑ i, (‖(x i).val.trace‖ : ℂ) ^ 2) ∧ ∀ x y, j x = j y ↔ ∀ i, adjoint (x i) = adjoint (y i) :=
  ⟨{ toFun := fun x => blockDiagonal fun i => adjoint (x i)
     map_one' := (congrArg blockDiagonal (funext fun _ => adjoint.map_one)).trans blockDiagonal_one
     map_mul' := fun x y => (congrArg blockDiagonal (funext fun i => adjoint.map_mul (x i) (y i))).trans (blockDiagonal_mul _ _) },
    Continuous.matrix_blockDiagonal (continuous_pi fun i => adjoint_cont.comp (continuous_apply i)),
    fun x => (trace_blockDiagonal fun i => adjoint (x i)).trans (Finset.sum_congr rfl fun _ _ => adjoint_character _),
    fun x y => (blockDiagonal_injective.eq_iff (a := fun i => adjoint (x i)) (b := fun i => adjoint (y i))).trans funext_iff⟩

theorem s_full : St_full := fun K _ _ J _ α β Γ Γ' ⟨_, g, hg, law⟩ ⟨_, g', hg', law'⟩ same full => by
  classical
  obtain ⟨j, hj, t0, ker⟩ := exists_adjoint J
  have tr (x : UnitaryGroupProduct₃ fun _ : J => 2) : (j x).trace = ∑ i, (‖(unitaryMatrixEigenvalues (x i)).sum‖ : ℂ) ^ 2 := by
    simp only [t0, trace_eq_sum_roots_charpoly, unitaryMatrixEigenvalues]
  have tr' (x : UnitaryGroupProduct₃ fun _ : J => 2) : (j x⁻¹).trace = (j x).trace := by
    have e (i : J) : (x⁻¹ i).val.trace = star (x i).val.trace := trace_conjTranspose (x i).val
    simp only [t0, e, norm_star]
  have act {x y : UnitaryGroupProduct₃ fun _ : J => 2} (e : j x = j y) (z : UnitaryGroupProduct₃ fun _ : J => 2) : x * z * x⁻¹ = y * z * y⁻¹ := funext fun i => adjoint_act ((ker x y).1 e i) (z i)
  have sub (x : UnitaryGroupProduct₃ fun _ : J => 2) : ∃ y : Γ', j y = j x := by
    choose y d e using fun i => adjoint_special (x i)
    exact ⟨⟨y, full y d⟩, (ker y x).2 e⟩
  let _ := borel Γ
  have : BorelSpace Γ := ⟨rfl⟩
  let _ := borel Γ'
  have : BorelSpace Γ' := ⟨rfl⟩
  obtain ⟨μ, _, _⟩ := Indep.exists_haar Γ
  obtain ⟨μ', _, _⟩ := Indep.exists_haar Γ'
  have c := hj.comp (continuous_subtype_val (p := (· ∈ Γ)))
  have c' := hj.comp (continuous_subtype_val (p := (· ∈ Γ')))
  have onto := onto_of_moments μ μ' (j.comp Γ.subtype) c (j.comp Γ'.subtype) c' (fun x => sub x) fun a b => by
    have := tendsto_nhds_unique ((Forms.mean_trace_det μ law (j.comp Γ.subtype) c (fun y => y.1 ^ a * y.1 ^ b) (by fun_prop)).congr ?_)
      (Forms.mean_trace_det μ' law' (j.comp Γ'.subtype) c' (fun y => y.1 ^ a * y.1 ^ b) (by fun_prop))
    · simpa only [MonoidHom.comp_apply, map_inv Γ.subtype, map_inv Γ'.subtype, tr'] using this
    · filter_upwards [hg, hg', same] with v e e' s
      simp only [MonoidHom.comp_apply, Subgroup.subtype_apply, tr, e, e', s]
  intro u hu
  choose s t ds dt e using fun i => exists_commutator (u i) (hu i)
  obtain ⟨x, hx⟩ := onto ⟨s, full s ds⟩
  obtain ⟨y, hy⟩ := onto ⟨t, full t dt⟩
  have : u = x.val * y.val * x.val⁻¹ * y.val⁻¹ := by
    rw [act (x := x.val) (y := s) hx, mul_assoc s, mul_assoc s, act (x := y.val) (y := t) hy, ← mul_assoc, ← mul_assoc]
    exact funext e
  exact this ▸ (x * y * x⁻¹ * y⁻¹).2

end MainClauses.ArithmeticGeometry.Joint
