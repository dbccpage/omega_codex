import Gln.GaussianModel.FormsAsCovers.MainTheorem.Tempered.Projector.KernelWeights
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Tempered.NewtonSeries.EulerDerivative

noncomputable section

namespace FormsAsCovers.Summit.Tempered.Leaf

open Infinity Infinity.Newton Infinity.Tail Matrix MeasureTheory
open Finset hiding mk
open Complex (I)
open scoped ContDiff

variable {n : ℕ} {x : Point n} {c d : ℤ} {A : FormOperator n} {T : ℝ → FormOperator n} {X : ℕ → ℝ → FormOperator n}

def latField (x : Point n) : Point n :=
  mk (vecMulVec x.2.1 (tau x ᵥ* gm x)) 0 0 + (beta x ⬝ᵥ x.2.1) • mk 0 0 (tau x ᵥ* gm x) + (-(n : ℂ)⁻¹) • (mk (gm x) 0 0 + mk 0 0 x.2.2)

def leafField (x : Point n) : Point n := mk (vecMulVec x.2.1 (tau x ᵥ* gm x)) 0 0 + mk 0 0 x.2.2 + (-(n : ℂ)⁻¹) • (mk (gm x) 0 0 + mk 0 0 x.2.2)

theorem alpha_eq (m : x ∈ dom n) : mk 0 0 x.2.2 = ∑ j, (beta x ⬝ᵥ uV j x.2.1) • mk 0 0 (wV j x.2.1 ᵥ* gm x) := by
  conv_lhs => rw [← beta_gm m, ← sum_w x.2.1 (beta x)]
  ext <;> simp [Prod.fst_sum, Prod.snd_sum, mk, sum_vecMul, smul_vecMul, -Fintype.sum_option]

theorem dg_derives_latField : ActsWithDegree derives 0 (latField (n := n)) ∧ ActsWithDegree derives 0 (leafField (n := n)) := by
  have a (j : Option (Fin n)) := (actsWithDegree_derives_wV_vecMul j).smul (w := 0) (actsWithDegree_times_beta_dotProduct_uV j)
  have α : ActsWithDegree derives 0 fun x : Point n => mk 0 0 x.2.2 := (ActsWithDegree.sum univ a).congr fun _ => alpha_eq
  have s : SmoothAwayFromZero fun _ : Fin n → ℂ => mk (1 : Mat n) 0 0 := fun _ _ => contDiffAt_const
  have g : ActsWithDegree derives 0 fun x : Point n => mk (gm x) 0 0 := (s.actsWithDegree_derives_zero fun _ _ => ⟨0, 1, by simp⟩).congr fun _ _ => by apply point_ext₂ <;> simp [s.vect_apply_eq_frameAt]
  have t := (g.add α).smul (w := 0) (actsWithDegree_times_const (-(n : ℂ)⁻¹))
  exact ⟨(((actsWithDegree_derives_vecMulVec none none).add (a none)).add t).congr (fun _ _ => by simp only [latField, ← tauCovector_eq_tau]; rfl) le_rfl,
    (((actsWithDegree_derives_vecMulVec none none).add α).add t).congr (fun _ _ => by simp only [leafField, ← tauCovector_eq_tau]; rfl) le_rfl⟩

def latOp : FormOperator n := (dg_derives_latField.1 false).choose

def leafOp : FormOperator n := (dg_derives_latField.2 false).choose

theorem deg_latOp : Deg 0 (latOp : FormOperator n) := (dg_derives_latField.1 false).choose_spec.1

theorem deg_leafOp : Deg 0 (leafOp : FormOperator n) := (dg_derives_latField.2 false).choose_spec.1

theorem latOp_apply (W : Forms n) (m : x ∈ dom n) : latOp W x = wirtingerDeriv false W x (latField x) := (dg_derives_latField.1 false).choose_spec.2 W x m

theorem leafOp_apply (W : Forms n) (m : x ∈ dom n) : leafOp W x = wirtingerDeriv false W x (leafField x) := (dg_derives_latField.2 false).choose_spec.2 W x m

theorem leafOp_sub : ∃ A B : Fin n → FormOperator n, (∀ i, Deg (-1) (A i) ∧ B i ∈ ops n) ∧ leafOp = latOp + algebraMap ℂ _ (1 - n) + ∑ i, A i * B i := by
  choose A a e using fun i : Fin n => actsWithDegree_derives_wV_vecMul (some i) false
  refine ⟨A, fun i => mul (βC i), fun i => ⟨a i, (βC_mem i false :)⟩, FormOperator.ext fun W x m => ?_⟩
  have this (i) : A i (mul (βC i) W) x = beta x i • wirtingerDeriv false W x (mk 0 0 (wV (some i) x.2.1 ᵥ* gm x)) + wV (some i) x.2.1 i • W x := by
    have d := ((βC i).smooth x m).differentiableAt (by simp)
    refine (e i _ x m).trans ((wirtingerDeriv_smul d (W.smooth.diff m) ..).trans ?_)
    rw [beta_apply, wirtinger_eq_of_eq_on_line (G := fun t : ℂ => βC i x + t * wV (some i) x.2.1 i) (y := 0) (w := 1) d (by fun_prop) fun t => by
      simp [← beta_apply, beta, add_vecMul, smul_vecMul, gm_inv m]]
    congr 2
    rw [wirtingerDeriv, (((hasDerivAt_mul_const _).const_add _).hasFDerivAt.restrictScalars ℝ).fderiv]; simp [← mul_assoc]; ring
  have s : ∑ i, wV (some i) x.2.1 i = n - 1 := by simpa [wV, dotProduct, mul_comm] using tauCovector_dotProduct m.1
  simp only [LinearMap.add_apply, LinearMap.sum_apply, Forms.add_apply, Forms.sum_apply, Module.End.mul_apply, this, leafOp_apply _ m, latOp_apply _ m, leafField, latField,
    wirtinger_add_right, sum_add_distrib, ← sum_smul, s, Module.algebraMap_end_apply, Forms.smul_apply]
  nth_rw 1 [alpha_eq m]
  simp only [wirtinger_sum_right, Fintype.sum_option, wirtinger_add_right, wirtinger_smul_right, tw_false, uV, Option.elim, dotProduct_single_one, show wV none x.2.1 = tau x from tauCovector_eq_tau]
  module

theorem leafOp_move (W : Forms n) (m : x ∈ dom n) (v) : leafOp (move v W) x = leafOp W (shift v x) - wirtingerDeriv false W (shift v x) (flatVectorField v x) := by
  have o := (shift_mem v x).2 m
  have z (w) : proj x.2.1 w ⬝ᵥ x.2.1 = 0 := by simp [proj_eq, tauCovector_dotProduct m.1]
  have s (y : Point n) : shift v y = y + mk (vecMulVec y.2.1 (proj y.2.1 (v ∘ .inl) ᵥ* gm y)) 0 (proj y.2.1 (v ∘ .inr) ᵥ* gm y) :=
    congrArg (y + ·) (point_ext₂ (vecMulVec_mul y.2.1 (proj y.2.1 (v ∘ .inl)) (gm y)) rfl rfl)
  have t : tau (shift v x) = tau x := by rw [← tauCovector_eq_tau, shift_p, tauCovector_eq_tau]
  rw [leafOp_apply _ m, leafOp_apply _ o, sub_eq_add_neg, ← wirtinger_neg_right, ← wirtinger_add_right, ← add_sub_cancel_left x (flatVectorField v x), ← shift_eq]
  refine wirtinger_eq_of_eq_on_line ((move v W).smooth.diff m) (W.smooth.diff o) (fun c => (move_apply ..).trans (congrArg W ?_)) _
  have neg (y : Point n) : gm (-y) = -gm y := rfl
  simp only [leafField, t]; simp only [s, add_sub_cancel_left]
  apply point_ext₂ <;> simp [vecMul_add, vecMul_smul, vecMul_neg, vecMul_vecMulVec, z, tau_p m, vecMulVec_add, neg] <;> module

namespace BumpWithPhaseWeight

variable (φ : BumpWithPhaseWeight n)

theorem fderiv_eq {u : ℂ} (o : ‖u‖ = 1) (v w) : fderiv ℝ φ.1 (u • v) (u • w) = u ^ φ.w * fderiv ℝ φ.1 v w := by
  have d := φ.smooth.differentiable (by simp)
  simp only [← (d _).lineDeriv_eq_fderiv, lineDeriv, smul_comm _ u, ← smul_add, φ.spin u o, deriv_const_mul_field]

def der (e : Bool) (w : Flat n) : BumpWithPhaseWeight n := ⟨φ.1.der e w, φ.w - if e then -1 else 1, fun u o v => by
  have ne : u ≠ 0 := norm_ne_zero_iff.1 (o ▸ one_ne_zero)
  have : wirtingerDeriv e φ.1 (u • v) (u • w) = u ^ φ.w * wirtingerDeriv e φ.1 v w := by simp only [wirtingerDeriv, smul_comm I u, φ.fderiv_eq o, smul_eq_mul]; ring
  rw [zpow_sub₀ ne, div_mul_eq_mul_div, eq_div_iff (zpow_ne_zero _ ne), mul_comm]
  refine .trans ?_ this
  rw [wirtinger_smul_right]; cases e <;> simp [Bump.der, Complex.inv_eq_conj o]⟩

def step (j : ℤ) (φ : BumpWithPhaseWeight n) : BumpWithPhaseWeight n :=
  ⟨⟨fun v => j * φ.1 v + φ.euler v, (contDiff_const.mul φ.smooth).add φ.euler.smooth, φ.compact.mul_left.add φ.euler.compact⟩, φ.w, fun u o v => by
    simp only [Bump.euler, φ.spin u o, φ.fderiv_eq o]; ring⟩

theorem mollify_step (j R) : mollify (φ.step j).1 R = (j : ℂ) • mollify φ.1 R + mollify φ.euler R := FormOperator.ext fun W x m => by
  have c := (contDiff_along W R m).continuous
  simp only [LinearMap.add_apply, LinearMap.smul_apply, Forms.add_apply, Forms.smul_apply, mollify_apply _ _ _ m, step, add_smul, mul_smul, ← integral_smul]
  exact integral_add ((φ.integrable c).smul (j : ℂ)) (φ.euler.integrable c)

theorem parts_turn {G : Flat n → ExteriorFockSpace (Idx n)} (s : ContDiff ℝ ∞ G) : ∫ v, φ.1 v • fderiv ℝ G v (I • v) = (-φ.w * I) • ∫ v, φ.1 v • G v := by
  have f : ContDiff ℝ ∞ fun z : ℝ × Flat n => G ((z.1 * I).exp • z.2) := s.comp (.smul ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const).cexp contDiff_snd)
  have e (c : ℂ) : HasDerivAt (fun t : ℝ => (t * c).exp) c 0 := by simpa using ((hasDerivAt_mul_const c).cexp).comp_ofReal (z := 0)
  obtain ⟨d, k⟩ := φ.kernel.deriv_integral isOpen_univ (fun _ _ => f.contDiffAt) (x := (0 : ℝ)) trivial
  refine .trans (.trans (integral_congr_ae (.of_forall fun v => congrArg _ ?_)) (k 1).symm) (d.hasFDerivAt.hasDerivAt.unique ?_)
  · refine HasDerivAt.unique ?_ (((f.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_id _).prodMk (hasDerivAt_const _ v)))
    exact (s.differentiable (by simp) v).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) ((e I).smul_const v) (by simp)
  convert (e (-φ.w * I)).smul_const (∫ v, φ.1 v • G v) using 2 with t
  let r := rotation (Circle.exp t)
  have m : MeasurePreserving (MeasurableEquiv.piCongrRight fun _ : Period n => r.toHomeomorph.toMeasurableEquiv) := volume_preserving_pi fun _ => r.measurePreserving
  rw [← m.integral_comp' fun v => φ.1 v • G v, ← integral_smul]
  refine integral_congr_ae (.of_forall fun v => ?_)
  change φ.1 v • _ = _ • φ.1 ((t * I).exp • v) • G ((t * I).exp • v)
  rw [φ.spin _ (Complex.norm_exp_ofReal_mul_I t), smul_smul, ← mul_assoc _ _ (φ.1 v), ← Complex.exp_int_mul, ← Complex.exp_add, show t * (-φ.w * I) + _ = 0 by ring]; simp; rfl

theorem leafOp_mollify (R) : leafOp * mollify φ.1 R = mollify φ.1 R * leafOp + (2⁻¹ : ℂ) • ((φ.w : ℂ) • mollify φ.1 R - mollify φ.euler R) := FormOperator.ext fun W x m => by
  have s := contDiff_along W R m
  have i (c : ℂ) := φ.integrable ((s.continuous_fderiv (by simp)).clm_apply (continuous_const_smul c))
  have j := i 1; simp only [one_smul] at j
  have this (v) : wirtingerDeriv false W (shift (R • v) x) (flatVectorField (R • v) x) = wirtingerDeriv false (fun v => W (shift (R • v) x)) v v :=
    wirtinger_eq_of_eq_on_line (W.smooth.diff ((shift_mem ..).2 m)) (s.differentiable (by simp) v) (fun t => by
      simp only [shift_eq, ← Complex.coe_smul, flatVectorField_add, flatVectorField_smul]; congr 1; module) _
  refine (op_conv φ.kernel R (ops_le deg_leafOp.mem) W m).trans ?_
  change ∫ v, φ.1 v • leafOp (move (R • v) W) x = _
  simp only [leafOp_move _ m, this]
  simp only [wirtingerDeriv, tw_false, smul_sub (φ.1 _), smul_comm (φ.1 _) (2⁻¹ : ℂ), smul_comm (φ.1 _) I]
  rw [integral_sub (φ.integrable (contDiff_along _ R m).continuous) (by exact (j.sub ((i I).smul I)).smul (2⁻¹ : ℂ)), integral_smul, integral_sub j (by exact (i I).smul I),
    integral_smul, parts_euler _ s, φ.parts_turn s, smul_smul, show I * (-φ.w * I) = φ.w by linear_combination -φ.w * Complex.I_sq]
  simp only [← mollify_apply _ _ _ m, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply, Forms.add_apply, Forms.smul_apply, Forms.sub_apply, Module.End.mul_apply]
  module

def tower (j : ℤ) (i : ℕ) (R : ℝ) : FormOperator n := (R : ℂ) ^ j • mollify ((step j)^[i] φ).1 R

theorem leafOp_tower (j i R) :
    leafOp * φ.tower j i R = φ.tower j i R * leafOp + (2⁻¹ : ℂ) • ((φ.w + j : ℂ) • φ.tower j i R - φ.tower j (i + 1) R) := by
  have : ((step j)^[i] φ).w = φ.w := congrFun (Function.iterate_invariant (f := step j) (g := w) rfl i) φ
  simp only [tower, Function.iterate_succ_apply', mul_smul_comm, smul_mul_assoc, leafOp_mollify, mollify_step, this]; module

theorem isEuler_tower (j i) : IsEuler (φ.tower j i) (φ.tower j (i + 1)) := fun W x R p => by
  have ne : (R : ℂ) ≠ 0 := mod_cast p.ne'
  refine ((hasDerivAt_zpow j (R : ℂ) (.inl ne)).comp_ofReal.smul (isEuler_mollify _ W x R p)).congr_deriv ?_
  simp only [tower, Function.iterate_succ_apply', mollify_step, ← Complex.coe_smul, zpow_sub_one₀ ne, LinearMap.add_apply, LinearMap.smul_apply, Forms.add_apply, Forms.smul_apply]
  push_cast; module

end BumpWithPhaseWeight

inductive Tower (c : ℤ) : (ℕ → ℝ → FormOperator n) → Prop
  | mono {j : ℤ} (φ : BumpWithPhaseWeight n) {A : FormOperator n} : j ≤ c → A ∈ ops n → Tower c fun i R => φ.tower j i R * A
  | zero : Tower c 0
  | add {X Y : ℕ → ℝ → FormOperator n} : Tower c X → Tower c Y → Tower c (X + Y)

theorem Tower.isEuler (h : Tower c X) (i) : IsEuler (X i) (X (i + 1)) := by
  induction h with
  | mono φ => exact (φ.isEuler_tower _ _).right _
  | zero => exact .const 0
  | add _ _ a b => exact a.add b

def HasTower (c : ℤ) (T : ℝ → FormOperator n) : Prop := ∃ X, Tower c X ∧ ∀ R > 0, ∀ W, ∀ x ∈ dom n, T R W x ∅ = X 0 R W x ∅

theorem HasTower.add {U} (a : HasTower c T) (b : HasTower c U) : HasTower c fun R => T R + U R :=
  let ⟨_, s, e⟩ := a; let ⟨_, t, f⟩ := b; ⟨_, s.add t, fun R p W x m => congr($(e R p W x m) + $(f R p W x m))⟩

theorem hasTower_fil (f : Fil d A) (φ : BumpWithPhaseWeight n) (j : ℤ) (l : j - d ≤ c) : HasTower c fun R => (R : ℂ) ^ j • (mollify φ.1 R * A) := by
  induction f generalizing φ j with
  | base _ b => exact ⟨_, .mono (j := j) φ (by omega) b, fun _ _ _ _ _ => rfl⟩
  | raise r _ _ p =>
    cases r with
    | flat e v =>
      refine (p ⟨⟨_, (φ.der e v).smooth.neg, (φ.der e v).compact.neg⟩, _, (φ.der e v).spin.neg⟩ (j - 1) (by omega)).imp fun _ => .imp_right fun h R o W x m => .trans ?_ (h R o W x m)
      have ne : (R : ℂ) ≠ 0 := mod_cast o.ne'
      have this (W) : mollify ⟨_, (φ.der e v).smooth.neg, (φ.der e v).compact.neg⟩ R W x = (R : ℂ) • mollify φ.1 R (flatDeriv e v W) x :=
        .trans (by simp [mollify_apply _ _ _ m, integral_neg, BumpWithPhaseWeight.der]) congr($(mollify_mul_flatDeriv φ.1 R e v) W x).symm
      simp [this, zpow_sub_one₀ ne, mul_assoc, ne]
    | cov e _ =>
      refine ⟨_, .zero, fun R _ W x m => mul_eq_zero_of_right _ ?_⟩
      refine (congrFun (mollify_apply φ.1 R _ m) ∅).trans ?_
      refine .trans ((ContinuousLinearMap.proj (R := ℂ) ∅).integral_comp_comm (φ.integrable (contDiff_along _ _ m).continuous)).symm ?_
      simp [wedgeOp_apply, ExteriorFockSpace.wedge_apply]
  | zero => exact ⟨_, .zero, by simp⟩
  | add _ _ p q => simpa only [mul_add, smul_add] using (p φ j l).add (q φ j l)

theorem IsHomogeneousSmoothing.hasTower (s : IsHomogeneousSmoothing c T) : HasTower c T := by
  induction s with
  | mono j φ b => exact hasTower_fil (b.fil (.base le_rfl (one_mem _))) φ j (by omega)
  | zero => exact ⟨_, .zero, by simp⟩
  | add _ _ a b => exact a.add b

theorem IsHomogeneousSmoothing.soft (s : IsHomogeneousSmoothing c T) : Soft c T := s.rec (fun j φ _ b => .mono j φ.1 b) .zero fun _ _ => .add

end FormsAsCovers.Summit.Tempered.Leaf
