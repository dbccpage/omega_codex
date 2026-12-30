import Gln.GaussianModel.QuaternionForms.ModularCurves.ModularFunctions.LevelOne

noncomputable section
namespace QuaternionForms.Modular
open UpperHalfPlane MulAction Finset CongruenceSubgroup
open scoped MatrixGroups Manifold

variable {A B : Matrix (Fin 2) (Fin 2) ℤ}

def toGL (A : Matrix (Fin 2) (Fin 2) ℤ) : GL (Fin 2) ℝ :=
  if h : 0 < A.det then .mkOfDetNeZero (A.map (↑)) (by rw [← Int.cast_det]; positivity) else 1

theorem coe_toGL (h : 0 < A.det) : (toGL A).1 = A.map (↑) := by rw [toGL, dite_eq_left h]; rfl

theorem det_toGL (A) : 0 < (toGL A).det.val := by
  by_cases h : 0 < A.det
  · rw [Matrix.GeneralLinearGroup.val_det_apply, coe_toGL h, ← Int.cast_det]; positivity
  · simp [toGL, h]

theorem toGL_mul (h : 0 < A.det) (k : 0 < B.det) : toGL (A * B) = toGL A * toGL B := Units.ext <| by
  rw [Units.val_mul, coe_toGL h, coe_toGL k, coe_toGL (by simpa using mul_pos h k)]; exact Matrix.map_mul (f := Int.castRingHom ℝ)

theorem toGL_smul (γ : SL(2, ℤ)) (τ : ℍ) : toGL γ • τ = γ • τ := congrArg (· • τ) (Units.ext (coe_toGL (by simp)))

theorem toGL_upper {a b d : ℤ} (ha : 0 < a) (hd : 0 < d) (τ : ℍ) : ↑(toGL !![a, b; 0, d] • τ) = (a / d : ℚ) * (τ : ℂ) + b / d := by
  rw [coe_smul_of_det_pos (det_toGL _), num, denom, coe_toGL (by simpa using mul_pos ha hd)]; simp; ring

theorem exists_upper (h : 0 < A.det) : ∃ (γ : SL(2, ℤ)) (a b d : ℤ), 0 < a ∧ 0 ≤ b ∧ b < d ∧ A = γ.1 * !![a, b; 0, d] := by
  rw [Matrix.det_fin_two] at h
  obtain ⟨a, x, y, p, c, e, f⟩ := Int.exists_gcd_one' (m := A 0 0) (n := A 1 0) (Int.gcd_pos_iff.2 (by by_contra! n; simp [n] at h))
  obtain ⟨u, v, c⟩ := Int.isCoprime_iff_gcd_eq_one.2 c
  have l : 0 < x * A 1 1 - y * A 0 1 := pos_of_mul_pos_left (b := (a : ℤ)) (by rw [e, f] at h; linarith) (by positivity)
  obtain ⟨k, b, b0, b1, q⟩ : ∃ k b, 0 ≤ b ∧ b < x * A 1 1 - y * A 0 1 ∧ (x * A 1 1 - y * A 0 1) * k + b = u * A 0 1 + v * A 1 1 :=
    ⟨_, _, Int.emod_nonneg _ l.ne', Int.emod_lt_of_pos _ l, Int.mul_ediv_add_emod _ _⟩
  refine ⟨⟨!![x, x * k - v; y, y * k + u], by simp; linarith⟩, a, b, _, mod_cast p, b0, b1, ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [e, f]
  exacts [by linear_combination -x * q - A 0 1 * c, by linear_combination -y * q - A 1 1 * c]

namespace Fn

theorem upper_eq (f : Fn) (γ : SL(2, ℤ)) {a b d : ℤ} (ha : 0 < a) (hd : 0 < d) (τ : ℍ) :
    f (toGL (γ.1 * !![a, b; 0, d]) • τ) = (γ⁻¹ • f) (toGL !![a, b; 0, d] • τ) := by
  rw [toGL_mul (by simp) (by simpa using mul_pos ha hd), mul_smul, toGL_smul, smul_apply, inv_inv]

theorem expands_upper (f : Fn) (γ : SL(2, ℤ)) {a b d : ℤ} (ha : 0 < a) (hd : 0 < d) :
    Expands (fun τ => f (toGL (γ.1 * !![a, b; 0, d]) • τ)) (scale (a / d) (by positivity) (rot (b / d) (exAt γ⁻¹ f))) := by
  simp only [upper_eq f γ ha hd]; exact (γ⁻¹ • f).expands.affine _ _ (toGL_upper ha hd)

def pull (f : Fn) (A : Matrix (Fin 2) (Fin 2) ℤ) : Fn := mk (fun τ => f (toGL A • τ)) <| by
  by_cases h : 0 < A.det; swap; · simpa only [toGL, dite_eq_right h, one_smul] using f.isModular
  have e (γ : SL(2, ℤ)) (τ : ℍ) : toGL A • γ • τ = toGL (A * γ.1) • τ := by rw [toGL_mul h (by simp), mul_smul, toGL_smul]
  have k (γ : SL(2, ℤ)) := exists_upper (A := A * γ.1) (by simpa)
  have i := Set.finite_Icc 0 A.det
  refine ⟨f.isModular.holo.comp (mdifferentiable_smul (det_toGL A)), ((f.finite_orbit.prod (i.prod (i.prod i))).image
    fun (g, a, b, d) τ => g (toGL !![a, b; 0, d] • τ)).subset (Set.range_subset_iff.2 fun γ => ?_), fun γ => ?_⟩ <;>
    obtain ⟨δ, a, b, d, ha, hb, hd, q⟩ := k γ <;> simp only [e, q]
  · have : A.det = a * d := by simpa using congrArg Matrix.det q
    exact ⟨(_, a, b, d), ⟨⟨δ⁻¹, rfl⟩, ⟨ha.le, by nlinarith⟩, ⟨hb, by nlinarith⟩, hb.trans hd.le, by nlinarith⟩,
      (funext (f.upper_eq δ ha (hb.trans_lt hd))).symm⟩
  · exact (f.expands_upper δ ha (hb.trans_lt hd)).moderate

theorem smul_pull (f : Fn) (h : 0 < A.det) (γ : SL(2, ℤ)) : γ⁻¹ • f.pull A = f.pull (A * γ.1) := ext fun τ => by
  simp only [smul_apply, inv_inv, pull, coe_mk, toGL_mul h (B := γ) (by simp), mul_smul, toGL_smul]

theorem pull_smul (f : Fn) (h : 0 < A.det) (γ : SL(2, ℤ)) : f.pull (γ.1 * A) = (γ⁻¹ • f).pull A := ext fun τ => by
  simp only [smul_apply, inv_inv, pull, coe_mk, toGL_mul (A := γ) (by simp) h, mul_smul, toGL_smul]

theorem ex_pull (f : Fn) {a b d : ℤ} (ha : 0 < a) (hd : 0 < d) : ex (f.pull !![a, b; 0, d]) = scale (a / d) (by positivity) (rot (b / d) (ex f)) :=
  (expands _).unique (f.expands.affine _ _ (toGL_upper ha hd))

end Fn

variable {N : ℕ} [NeZero N]

def jLevel (N : ℕ) : Fn := jFn.pull !![N, 0; 0, 1]

theorem exAt_jLevel (γ : SL(2, ℤ)) : ∃ (a : ℚ) (h : 0 < a) (b : ℚ), exAt γ (jLevel N) = scale a h (rot b jSer) ∧ (a = N → γ ∈ Gamma0 N) := by
  obtain ⟨δ, a, b, d, ha, hb, hd, e⟩ := exists_upper (A := !![(N : ℤ), 0; 0, 1] * γ⁻¹.1) (by rw [Matrix.det_mul, γ⁻¹.2]; simp [NeZero.pos])
  replace hd := hb.trans_lt hd
  refine ⟨a / d, by positivity, b / d, ?_, fun k => inv_mem_iff.1 ?_⟩
  · rw [exAt_apply, ← inv_inv γ, jLevel, Fn.smul_pull _ (by simp [NeZero.pos]), e, Fn.pull_smul _ (by simpa using mul_pos ha hd), smul_j, Fn.ex_pull _ ha hd]
    simp [jSer]
  · have k : a = N * d := by rw [div_eq_iff (by positivity)] at k; exact mod_cast k
    generalize γ⁻¹ = γ at e
    have : γ 1 0 = δ 1 0 * a := by simpa [Matrix.mul_apply, -Matrix.cons_mul] using congrFun₂ e 1 0
    simp [this, k]

theorem ex_jLevel : ex (jLevel N) = scale N (mod_cast NeZero.pos N) jSer := by
  rw [jLevel, Fn.ex_pull _ (mod_cast NeZero.pos N) one_pos]; ext; simp [jSer]

theorem smul_jLevel {γ : SL(2, ℤ)} : γ • jLevel N = jLevel N ↔ γ ∈ Gamma0 N := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨a, p, b, e, k⟩ := exAt_jLevel (N := N) γ
    have l {F : Ser} {c a} (p) (l : Lead F (-1) c) : Lead (scale a p F) (-a) c :=
      ⟨fun β k => by rw [coeff_scale]; exact l.lt _ (by rw [div_lt_iff₀ p]; linarith), by simp [p.ne', l.eq]⟩
    rw [exAt_apply, h, ex_jLevel] at e
    exact k (neg_injective ((l p (lead_j.tw _)).unique (e ▸ l _ lead_j) (by simp) one_ne_zero).1)
  · obtain ⟨c, e⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (Gamma0_mem.1 h)
    let δ : SL(2, ℤ) := ⟨!![γ 0 0, N * γ 0 1; c, γ 1 1], Eq.trans (by rw [Matrix.det_fin_two γ.1, e]; simp; ring) γ.2⟩
    have p : 0 < !![(N : ℤ), 0; 0, 1].det := by simp [NeZero.pos]
    rw [eq_comm, ← inv_smul_eq_iff, jLevel, Fn.smul_pull _ p, show !![(N : ℤ), 0; 0, 1] * γ.1 = δ.1 * !![(N : ℤ), 0; 0, 1] by
      ext i j; fin_cases i <;> fin_cases j <;> simp [δ, Matrix.mul_apply, e, mul_comm, -Matrix.cons_mul], Fn.pull_smul _ p, smul_j]

open Polynomial in
theorem exists_denominator {s : Set Fn} (hs : s.Finite) :
    ∃ d ≠ 0, ∀ f : Fn, (∀ γ : SL(2, ℤ), (∀ θ ∈ s, γ • θ = θ) → γ • f = f) → d * f ∈ Algebra.adjoin ℂ (insert jFn s) := by
  classical
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨1, one_ne_zero, fun f h => by obtain ⟨Q, rfl⟩ := Fn.exists_polynomial fun γ => h γ (by simp); simp⟩
  | @insert θ s _ _ ih =>
    obtain ⟨d, n, h⟩ := ih
    let H := fixingSubgroup SL(2, ℤ) s
    have fin (f : Fn) : (orbit H f).Finite := f.finite_orbit.subset (orbit_subgroup_subset _ _)
    let O := (fin θ).toFinset
    refine ⟨d * ∏ y ∈ O.erase θ, (θ - y), mul_ne_zero n (prod_ne_zero_iff.2 fun y m => sub_ne_zero.2 (ne_of_mem_erase m).symm), fun f k => ?_⟩
    have fin' : (orbit H (θ, f)).Finite := ((fin θ).prod (fin f)).subset (Set.range_subset_iff.2 fun γ => ⟨⟨γ, rfl⟩, ⟨γ, rfl⟩⟩)
    let Q := ∑ x ∈ fin'.toFinset, (∏ y ∈ O.erase x.1, (X - C y)) * C x.2
    have inv (γ : H) : γ.1 • Q = Q := by
      rw [smul_sum]
      refine sum_equiv (toPerm γ) (fun x => by simp only [Set.Finite.mem_toFinset, toPerm_apply, ← orbit_eq_iff, orbit_smul]) fun x _ => ?_
      rw [smul_mul', smul_prod', smul_C]
      congr 1
      exact prod_equiv (toPerm γ) (fun y => by simp [O, ← orbit_eq_iff]) fun y _ => by rw [smul_sub, smul_X, smul_C]; rfl
    have ev : Q.eval θ = (∏ y ∈ O.erase θ, (θ - y)) * f := by
      simp only [Q, eval_finsetSum, eval_mul, eval_prod, eval_sub, eval_X, eval_C]
      refine sum_eq_single_of_mem (θ, f) (by simp) fun x m n => mul_eq_zero_of_left (prod_eq_zero (mem_erase.2 ⟨fun e => n ?_, by simp [O]⟩) (sub_self θ)) _
      obtain ⟨γ, rfl⟩ := fin'.mem_toFinset.1 m
      exact Prod.ext e.symm (k γ (Set.forall_mem_insert.2 ⟨e.symm, (mem_fixingSubgroup_iff _).1 γ.2⟩))
    rw [mul_assoc, ← ev, eval_eq_sum_range, mul_sum]
    refine sum_mem fun i _ => mul_assoc d _ _ ▸ mul_mem (Algebra.adjoin_mono (Set.insert_subset_insert (Set.subset_insert _ _)) (h _ fun γ m => ?_))
      (pow_mem (Algebra.subset_adjoin (by simp)) _)
    rw [← coeff_smul, inv ⟨γ, (mem_fixingSubgroup_iff _).2 m⟩]

end QuaternionForms.Modular
