import Gln.Results.Clauses.AutomorphicForms.Functoriality.CharactersToWeilDeligne
import Gln.Results.Clauses.AutomorphicForms.Functoriality.ParameterModelLinearAlgebra
import Gln.Results.Clauses.AutomorphicForms.Functoriality.AlgebraicSemisimplicity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Matrix Complex NormedSpace

noncomputable section
namespace MainClauses.ArithmeticGeometry.Rest.WeilDeligneOperations₂
open WeilDeligneTheory LocalLanglandsTheory MainClauses.ArithmeticGeometry.FunctorialOperations

theorem mul_exp_neg {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸] {h : ℂ → 𝔸} {N : 𝔸} (one : h 0 = 1)
    (add : ∀ s t, h (s + t) = h s * h t) (D : HasDerivAt h N 0) (t : ℂ) : h t * NormedSpace.exp (t • -N) = 1 := by
  have d (t) : HasDerivAt h (h t * N) t := by
    have e : h = fun u => h t * h (u - t) := funext fun u => by rw [← add, add_sub_cancel]
    have := (HasDerivAt.comp_sub_const t t (by rwa [sub_self])).const_mul (h t)
    rwa [← e] at this
  have k (t) : HasDerivAt (fun t => h t * NormedSpace.exp (t • -N)) 0 t := by
    have := (d t).fun_mul (hasDerivAt_exp_smul_const' (-N) t)
    rwa [neg_mul, mul_neg, mul_assoc, add_neg_cancel] at this
  have := is_const_of_deriv_eq_zero (fun t => (k t).differentiableAt) (fun t => (k t).deriv) t 0
  rwa [one, zero_smul, NormedSpace.exp_zero, mul_one] at this

variable {n m : ℕ} {r : GL (Fin n) ℂ →* GL (Fin m) ℂ}

theorem exp_add_smul (N : LocalLanglandsTheory.Mat n) (s t : ℂ) : NormedSpace.exp ((s + t) • N) = NormedSpace.exp (s • N) * NormedSpace.exp (t • N) := by
  rw [add_smul, Matrix.exp_add_of_commute _ _ (((Commute.refl N).smul_left s).smul_right t)]

def expUnit (N : LocalLanglandsTheory.Mat n) (t : ℂ) : GL (Fin n) ℂ := ⟨NormedSpace.exp (t • N), NormedSpace.exp (-t • N),
  by rw [← exp_add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero], by rw [← exp_add_smul, neg_add_cancel, zero_smul, NormedSpace.exp_zero]⟩

open scoped Matrix.Norms.Operator in
theorem exists_differential (alg : IsAlgebraic r) {N : LocalLanglandsTheory.Mat n} (nil : IsNilpotent N) :
    ∃ N' : LocalLanglandsTheory.Mat m, ∀ t : ℂ, (r (expUnit N t)).val = NormedSpace.exp (t • N') := by
  obtain ⟨K, hK⟩ := nil
  have entry (a b) : Differentiable ℂ fun t : ℂ => NormedSpace.exp (t • N) a b := by
    have e (t : ℂ) := Model.exp_eq (K := K) (A := t • N) (by rw [_root_.smul_pow, hK, smul_zero])
    simp only [e, Matrix.sum_apply, _root_.smul_pow, Matrix.smul_apply, smul_eq_mul]
    fun_prop
  have reg := SatoTateMaximalCompact.ZariskiClosure.ind (P := fun f => Differentiable ℂ fun t => f (expUnit N t)) entry (fun a b => (entry a b).comp differentiable_neg)
    (fun _ => differentiable_const _) (fun _ _ a b => a.add b) fun _ _ a b => a.mul b
  have D : DifferentiableAt ℂ (fun t => (r (expUnit N t)).val) 0 := by
    have e (t) : (r (expUnit N t)).val = ∑ a, ∑ b, (r (expUnit N t)).val a b • single a b (1 : ℂ) := by
      simpa only [smul_single, smul_eq_mul, mul_one] using matrix_eq_sum_single (r (expUnit N t)).val
    rw [funext e]
    exact .fun_sum fun a _ => .fun_sum fun b _ => (reg _ (alg a b) 0).smul_const _
  refine ⟨deriv (fun t => (r (expUnit N t)).val) 0, fun t => ?_⟩
  have := mul_exp_neg (by rw [show expUnit N 0 = 1 from Units.ext (by simp [expUnit]), map_one, Units.val_one])
    (fun s t => by rw [show expUnit N (s + t) = expUnit N s * expUnit N t from Units.ext (exp_add_smul N s t), map_mul, Units.val_mul]) D.hasDerivAt t
  rw [smul_neg, ← neg_smul] at this
  exact (Units.mul_inv_eq_one (u := expUnit _ t)).1 this

theorem nilpotent_of_charpoly {M : LocalLanglandsTheory.Mat n} {c : ℂ} (h : M.charpoly = (c • (1 : LocalLanglandsTheory.Mat n)).charpoly) : IsNilpotent (M - c • 1) := by
  have := aeval_self_charpoly M
  rw [h, smul_one_eq_diagonal, charpoly_diagonal, Finset.prod_const, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
    Algebra.algebraMap_eq_smul_one] at this
  exact ⟨_, this⟩

variable {x : Pt}

theorem exists_composite (alg : IsAlgebraic r) (V : ComplexWeilDeligne x n) : ∃ T, IsWeilDeligneComposite r V T := by
  obtain ⟨N', hN⟩ := exists_differential alg V.nil
  have rel (w) : (r (V.ρ.toHomUnits w)).val * N' * (r (V.ρ.toHomUnits w))⁻¹.val = (GaloisComparison.qq x.k x.P : ℂ) ^ deg x.k x.P w • N' := Local.eq_of_exp fun t => by
    rw [smul_smul, ← hN, ← smul_mul_assoc, ← mul_smul_comm, Matrix.exp_units_conj, ← hN, ← map_inv, ← Units.val_mul, ← Units.val_mul, ← map_mul, ← map_mul]
    refine congrArg (fun g => (r g).val) (Units.ext ((Matrix.exp_units_conj _ _).symm.trans (congrArg NormedSpace.exp ?_)))
    rw [Units.mul_inv_eq_iff_eq_mul, mul_smul_comm, MonoidHom.coe_toHomUnits, V.rel, smul_smul, smul_mul_assoc]
  refine ⟨⟨(Units.coeHom _).comp (r.comp V.ρ.toHomUnits), N', V.smooth.imp fun _ h => ⟨h.1, fun g a b => ?_⟩, ?_, fun w => ?_⟩, fun w g e => ?_, fun t g e => ?_⟩
  · show (r (V.ρ.toHomUnits g)).val = 1
    rw [show V.ρ.toHomUnits g = 1 from Units.ext (h.2 g a b), map_one, Units.val_one]
  · obtain ⟨mem, d, one, -⟩ := weil.phi x
    have := nilpotent_of_charpoly (c := 0) (st_alg.newton m N' _ fun j => by
      rcases j with _ | j
      · rw [pow_zero, pow_zero]
      have e := congrArg (fun M => (M ^ (j + 1)).trace) (rel ⟨_, mem⟩)
      simp only [Units.conj_pow, trace_units_conj, _root_.smul_pow, trace_smul, smul_eq_mul, d] at e
      rw [zero_smul, zero_pow j.succ_ne_zero, trace_zero]
      refine eq_zero_of_mul_eq_self_left (fun k => ?_) e.symm
      rw [_root_.zpow_neg_one, inv_pow, inv_eq_one, ← Nat.cast_pow, Nat.cast_eq_one] at k
      exact (Nat.one_lt_pow j.succ_ne_zero one).ne' k)
    rwa [zero_smul, sub_zero] at this
  · exact ((Units.mul_inv_eq_iff_eq_mul _).1 (rel w)).trans (smul_mul_assoc ..)
  · exact congrArg (fun g => (r g).val) (Units.ext e)
  · exact (congrArg (fun g => (r g).val) (Units.ext e)).trans (hN t)

theorem isFrobeniusSemisimplification_composite (alg : IsAlgebraic r) {V V' : ComplexWeilDeligne x n} {T T' : ComplexWeilDeligne x m} (h : V.IsFrobeniusSemisimplification V') (t : IsWeilDeligneComposite r V T) (t' : IsWeilDeligneComposite r V' T')
    (fss : T'.IsFrobeniusSemisimple) : T.IsFrobeniusSemisimplification T' := by
  obtain ⟨N, Φ, u, frob, nil, comm, -, e⟩ := h
  refine ⟨Local.eq_of_exp fun s => (t'.2 s (expUnit V.N s) (by rw [N]; rfl)).symm.trans (t.2 s _ rfl), Φ, r u, frob, ?_, ?_, fss Φ fun k => ?_, fun w => ?_⟩
  · have c : u.val.charpoly = (1 : GL (Fin n) ℂ).val.charpoly := st_alg.newton n _ _ fun j => by
      have k : IsNilpotent (u.val ^ j - 1 ^ j) := by
        rw [← (Commute.one_right u.val).geom_sum₂_mul]
        refine Commute.isNilpotent_mul_left ?_ nil
        rw [Commute, SemiconjBy, (Commute.one_right u.val).geom_sum₂_mul, (Commute.one_right u.val).mul_geom_sum₂]
      have := (isNilpotent_trace_of_isNilpotent k).eq_zero
      rwa [trace_sub, sub_eq_zero] at this
    have := nilpotent_of_charpoly (c := 1) ((st_alg.charpoly n m r u 1 alg c).trans (by rw [map_one, one_smul, Units.val_one]))
    rwa [one_smul] at this
  · rw [← t.1 Φ (V.ρ.toHomUnits Φ) rfl]
    exact ((Commute.units_of_val (u₂ := V.ρ.toHomUnits Φ) comm).map r).units_val
  · have a := (weil.ker x _ (inv_mem Φ.2)).1.2 (inv_mem k)
    rw [(weil.ker x _ (inv_mem Φ.2)).2.2 frob] at a
    exact one_ne_zero a
  · rw [← t'.1 w (V.ρ.toHomUnits w * u ^ deg x.k x.P w) (e w).symm, map_mul, map_zpow, Units.val_mul, t.1 w _ rfl]

end MainClauses.ArithmeticGeometry.Rest.WeilDeligneOperations₂
