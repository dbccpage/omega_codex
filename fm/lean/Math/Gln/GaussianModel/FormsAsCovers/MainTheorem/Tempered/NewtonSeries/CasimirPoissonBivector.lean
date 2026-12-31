import Gln.GaussianModel.FormsAsCovers.MainTheorem.Tempered.Defs

noncomputable section

namespace FormsAsCovers.Summit.Tempered.Series

open Infinity Newton Tail Finset
open scoped Matrix

variable {n : ℕ} {W : Forms n}

theorem poisson_apply {J} [Fintype J] {s t : J → Fin n → ℂ} (h : ∀ v, ∑ j, (t j ⬝ᵥ v) • s j = v) (W : Forms n) (x) :
    poisson W x = ∑ j, clAt false false (clAt false false (W x) (Sum.elim 0 (t j ᵥ* gm x))) (Sum.elim (s j) 0) := by
  have e (i a) : x.1 i a = ∑ j, s j i * (t j ᵥ* gm x) a := by simpa [mul_comm] using! (congrFun (h (x.1 · a)) i).symm
  simp [poisson, clAt, cl, smul_sum, smul_smul]
  rw [sum_comm (γ := J)]; refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]; simp only [e, sum_smul]

theorem poisson_eq : poisson = ∑ i : Fin n, clOp false false (Sum.elim (Pi.single i 1) 0) * clOp false false (Sum.elim 0 (gC i)) := FormOperator.ext fun W x _ => by
  simp [poisson, clOp_apply, clAt, cl, Pi.single_apply, apply_ite fun h : Coef n => h x]

theorem dg_cliffordAction_elim_uV (j) : ActsWithDegree (cliffordAction false) (1 + wt j) fun x : Point n => Sum.elim (uV j x.2.1) 0 := by
  obtain _ | i := j
  · exact (actsWithDegree_contraction_vector (d := 1) (s := pC) (fun i => SmoothAwayFromZero.steady (H := (· i)) fun _ _ => by fun_prop) (by simp)).congr (fun _ _ => by ext (_ | _) <;> rfl) le_rfl
  · exact (actsWithDegree_contraction_vector (d := 2) (s := fun j => algebraMap ℂ _ ((Pi.single i 1 : Fin n → ℂ) j)) (fun _ => algebraMap_mem _ _) (by simp)).congr
      (fun _ _ => by ext (_ | _) <;> rfl) le_rfl

theorem deg_poisson : Deg 2 (poisson : FormOperator n) := by
  choose A a p using fun j => dg_cliffordAction_elim_uV (n := n) j false
  choose B b q using fun j => actsWithDegree_clifford_wV_vecMul (n := n) j false
  convert Deg.sum fun j => (a j).mul (w := 2) (b j)
  exact FormOperator.ext fun W x m => by simp only [poisson_apply (sum_u x.2.1), LinearMap.sum_apply, Forms.sum_apply, Module.End.mul_apply, p _ _ x m, q _ _ x m, cliffordAction]

theorem deg_keep (e) : Deg 1 (keep (false, e) : FormOperator n) := by
  refine ActsWithDegree.cl (((dg_cliffordAction_elim_uV none).add ((ActsWithDegree.sum (d := 1) univ fun j => (actsWithDegree_clifford_wV_vecMul j).smul (actsWithDegree_times_beta_dotProduct_uV j)).smul (actsWithDegree_times_const (-1)) le_rfl)).congr (fun x m => ?_) le_rfl) e
  have : x.2.2 = ∑ j, (beta x ⬝ᵥ uV j x.2.1) • wV j x.2.1 ᵥ* gm x := by
    simp only [← Matrix.smul_vecMul, ← Matrix.sum_vecMul, sum_w]; simp [beta, inv_gm m]
  rw [kept_false, this]; ext (_ | _) <;> simp [uV, -Fintype.sum_option]

def bivector : FormOperator n := poisson * (keep (false, false) * partner (false, false))

theorem deg_bivector : Deg 2 (bivector : FormOperator n) :=
  deg_poisson.mul ((deg_keep _).mul (k := -1) (w := 0) (ActsWithDegree.cl (o := true) (h := mate false) ((actsWithDegree_clifford_wV none).congr (k := -1) (fun _ _ => mate_false) (by simp [wt])) false))

theorem bivector_apply (h : eulerOp false W = 0) : bivector W = poisson W := by
  simp [bivector, ac_apply (ac_partner (n := n) (false, false) (false, false)), show keep (false, false) W = 0 from h]

theorem poisson_keep (q) : (poisson * keep q : FormOperator n) = keep q * poisson + if q = (true, false) then keep (false, false) else 0 := FormOperator.ext fun W x m => by
  have e := poisson_apply (n := n) (s := (Pi.single · 1)) (t := (Pi.single · 1)) fun v => by ext; simp [Pi.single_apply]
  simp only [LinearMap.add_apply, Forms.add_apply, Module.End.mul_apply, e, keep, clOp_apply, ← clL_apply]
  have swap (h w) := eq_sub_of_add_eq (clL_anticomm q.1 false q.2 h (kept q.1 · x) w)
  simp only [swap, map_sub, map_smul, map_sum, ← sub_add, sum_add_distrib]
  rw [add_comm, add_right_inj]
  obtain ⟨_ | _, _ | _⟩ := q <;> [simp; simp; skip; simp]
  simp [clOp_apply, kept_true, kept_false]
  have a (i) : (gm x).row i ⬝ᵥ (gm x)⁻¹ *ᵥ x.2.1 = x.2.1 i := congrFun (show gm x *ᵥ (gm x)⁻¹ *ᵥ x.2.1 = _ by simp [gm_inv m]) i
  have b : x.2.2 = beta x ᵥ* gm x := by simp [beta, inv_gm m]
  simp only [a]
  simp [clL_apply, clAt, cl, b, Matrix.vecMul, dotProduct, smul_sum, sum_smul, smul_smul, sub_eq_add_neg]; exact sum_comm

theorem mul_clOp (h : Coef n) (o e k) : Commute (mul h) (clOp o e k) := FormOperator.ext fun W x _ => by simp [clOp_apply, ← clL_apply]

theorem eqn_bivector {b c} {B : FormOperator n} (h : IsEqn b c B) : Commute B bivector := by
  have m (h : Coef n) : Commute (mul h) bivector :=
    .mul_right (poisson_eq (n := n) ▸ .sum_right _ _ _ fun _ _ => (mul_clOp ..).mul_right (mul_clOp ..)) ((mul_clOp ..).mul_right (mul_clOp ..))
  rcases h with e | e | e
  iterate 2 exact m _
  rw [show (dyWedgeOperator e : FormOperator n) = mul (detCoef.bar e) * keep (true, e) from
    FormOperator.ext fun W x _ => by simp [dyWedgeOperator, wedgeOp_apply, keep, clOp_apply, clAt, cl, kept, smul_sum, mul_smul, -Fintype.sum_sum_type]]
  refine (m _).mul_left (LinearMap.ext fun W => ?_)
  have sq (V : Forms n) : keep (false, false) (keep (false, false) V) = 0 := congr($(contractOp_sq false (kept false)) V)
  have p (V : Forms n) := congr($(poisson_keep (true, e)) V)
  simp only [Module.End.mul_apply] at p
  simp only [bivector, Module.End.mul_apply, ac_apply ((ac_comm ..).trans (ac_partner (n := n) (true, e) (false, false)))]
  cases e <;> simp [ac_apply (ac_keep (n := n) (false, false) (true, _)), p, sq]

theorem scales_bivector (σ : Scaling) : bivector ∈ σ.scales n (σ.t false * σ.t true)⁻¹ := by
  have := σ.c_ne; have := σ.d_ne; have := σ.ne false
  refine σ.mul (k := (σ.t false * σ.t true)⁻¹) (l := 1) ?_ (σ.mul (scales_clOp σ _ _ 1 ?_) (scales_clOp σ _ _ 1 ?_) (by simpa using inv_mul_cancel₀ this))
  · rw [poisson_eq]
    refine sum_mem fun i _ => σ.mul (scales_clOp σ _ _ σ.c⁻¹ ?_) (scales_clOp σ _ _ σ.d⁻¹ ?_) (by simp [σ.eq]; ring) <;> rintro (a | a) x <;>
      simp [Scaling.on, Pi.single_apply, DFunLike.ite_apply, rescale, *]
  · rintro (a | a) x <;> simp [kept, eulerC_apply, Infinity.euler, Scaling.on, rescale]
  · rintro (a | a) x <;> simp [mate, Scaling.on, σ.dualP]

theorem fine_bivector : Fine (-1) (bivector : FormOperator n) := by
  refine ⟨fun γ => right_ops γ deg_bivector.mem, fun σ => by simpa using scales_bivector σ, fun k W w => ⟨fun σ h => ?_, fun e => ?_⟩,
    fun b c W w => keeps_ideal (fun B V h => commute_apply (eqn_bivector h) V ▸ h.mem _) w, (eqn_bivector (.dy (b := 0) (c := 0) _)).mul_left (eqn_bivector (.dy (b := 0) (c := 0) _))⟩
  · simpa [h] using scales_bivector σ _ W (w.1 σ h)
  rw [bivector_apply (w.2 _)]
  simpa [show keep (false, e) W = 0 from w.2 e] using! congr($(poisson_keep (false, e)) W).symm

end FormsAsCovers.Summit.Tempered.Series
