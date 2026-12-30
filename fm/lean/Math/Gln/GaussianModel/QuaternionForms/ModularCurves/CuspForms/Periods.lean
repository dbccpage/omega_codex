import Gln.GaussianModel.QuaternionForms.ModularCurves.CuspForms.WeightTwo
import Gln.GaussianModel.QuaternionForms.ModularCurves.CuspForms.HeckeOnClasses

noncomputable section
namespace QuaternionForms.Modular.Forms
open CongruenceSubgroup Filter UpperHalfPlane Function
open scoped MatrixGroups ModularForm Manifold Topology Real

variable {N q : ℕ} {A : Mat} {f P R : ℍ → ℂ}

def Prim (P f : ℍ → ℂ) : Prop := ∀ τ : ℍ, HasDerivAt (fun z => P (ofComplex z)) (f τ) τ

theorem Prim.sl (h : Prim P f) (hA : 0 < A.det) : Prim (fun τ => P (gl A • τ)) (sl A f) := fun τ => by
  simpa [comp_def, sl_apply, det_gl hA, denom_gl hA] using
    (h (gl A • τ)).comp_of_eq (τ : ℂ) (hasStrictDerivAt_smul (g := gl A) (by simpa [det_gl hA]) τ).hasDerivAt (by simp)

theorem Prim.sub_eq (h : Prim P f) (k : Prim R f) (τ τ' : ℍ) : P τ - R τ = P τ' - R τ' := by
  have d (z : ℂ) (hz : 0 < z.im) := (h ⟨z, hz⟩).fun_sub (k ⟨z, hz⟩)
  simpa using isOpen_upperHalfPlaneSet.is_const_of_deriv_eq_zero (convex_halfSpace_im_gt 0).isPreconnected
    (fun z hz => (d z hz).differentiableAt.differentiableWithinAt) (fun z hz => (d z hz).deriv.trans (sub_self _)) τ.2 τ'.2

theorem periodic_of_sl {n : ℕ} (h : sl !![1, n; 0, 1] f = f) : Periodic (f ∘ ofComplex) (n : ℝ) := fun z => by
  rcases le_or_gt z.im 0 with hz | hz
  · exact congrArg f (ofComplex_apply_eq_of_im_nonpos (by simpa) hz)
  have : ofComplex (z + n) = gl !![1, n; 0, 1] • ofComplex z := by
    ext1; rw [coe_act (by simp), ofComplex_apply_of_im_pos hz, ofComplex_apply_of_im_pos (by simpa)]; simp [den]
  simpa [sl_apply, den, this] using congrFun h (ofComplex z)

theorem periodic_one (hf : f ∈ cusp N) : Periodic (f ∘ ofComplex) (1 : ℝ) := by
  simpa using periodic_of_sl (n := 1) (hf.2 _ (.of_det (by simp) (by simp)))

theorem exists_prim {h : ℝ} (hh : 0 < h) (hf : f ∈ tame) (hp : Periodic (f ∘ ofComplex) h) :
    ∃ H : ℂ → ℂ, ContinuousAt H 0 ∧ Prim (fun τ => H (Periodic.qParam h τ)) f := by
  obtain ⟨H, hH⟩ := ((Complex.differentiableOn_dslope (Metric.ball_mem_nhds 0 one_pos)).2
    (differentiableOn_cuspFunction_ball hh hp hf.1 (tame_zero hf).isBoundedAtImInfty)).isExactOn_ball
  have hc := (hH 0 (by simp)).continuousAt
  refine ⟨fun z => h / (2 * π * Complex.I) * H z, by fun_prop, fun τ => ?_⟩
  have d : HasDerivAt (Periodic.qParam h) (Periodic.qParam h τ * (2 * π * Complex.I * 1 / h)) τ := by
    unfold Periodic.qParam
    exact (((hasDerivAt_id' (τ : ℂ)).const_mul (2 * π * Complex.I)).div_const (h : ℂ)).cexp
  have k := ((hH (Periodic.qParam h τ) (by simpa using Periodic.norm_qParam_lt_one hh τ.2)).comp (τ : ℂ) d).const_mul (h / (2 * π * Complex.I))
  refine (k.congr_deriv ?_).congr_of_eventuallyEq
    (eventually_of_mem (isOpen_upperHalfPlaneSet.mem_nhds τ.2) fun z hz => by simp only [ofComplex_apply_of_im_pos hz, comp_apply])
  have h0 : Periodic.qParam h τ ≠ 0 := Complex.exp_ne_zero _
  have : (h : ℂ) ≠ 0 := mod_cast hh.ne'
  rw [dslope_of_ne _ h0, slope_def_field, eq_cuspFunction τ hh.ne' hp, (tame_zero hf).cuspFunction_apply_zero hh, sub_zero, sub_zero]
  field_simp

def period (f : ℍ → ℂ) (γ : Gamma0 N) : ℂ := Classical.epsilon (Prim · f) (gl γ.1.1 • I) - Classical.epsilon (Prim · f) I

theorem Prim.period_eq (h : Prim P f) (hf : f ∈ cusp N) (τ : ℍ) (γ : Gamma0 N) : period f γ = P (gl γ.1.1 • τ) - P τ := by
  have k := h.sl (atkinLehner_one_coe_gamma0 γ).pos
  rw [hf.2 _ (atkinLehner_one_coe_gamma0 γ)] at k
  unfold period
  linear_combination k.sub_eq h I τ - h.sub_eq (Classical.epsilon_spec (p := (Prim · f)) ⟨P, h⟩) (gl γ.1.1 • I) I

theorem period_mem (hf : f ∈ cusp N) : period f ∈ classes N ℂ := by
  obtain ⟨H, -, h⟩ := exists_prim one_pos hf.1 (periodic_one hf)
  refine ⟨fun γ δ => ?_, ?_⟩
  · rw [h.period_eq hf (gl δ.1.1 • I) γ, h.period_eq hf I, h.period_eq hf I, sub_add_sub_cancel, ← mul_smul, ← gl_mul (by simp) (by simp)]
    rfl
  · rw [h.period_eq hf I, coe_act (by simp)]
    simp [shift, ModularGroup.T, den, Periodic.qParam, mul_add, Complex.exp_add]

theorem period_hecke {t : Gamma0 N → Option (Fin q) → Gamma0 N} {a : ℂ} (hf : f ∈ cusp N) (hq : q.Prime) (hN : ¬ q ∣ N) (ht : IsHecke t)
    (ha : hecke N q f = a • f) (γ) : ∑ i, period f (t γ i) = a * period f γ := by
  obtain ⟨P, h⟩ : ∃ P, Prim P f := ⟨_, (exists_prim one_pos hf.1 (periodic_one hf)).choose_spec.2⟩
  obtain ⟨e, he⟩ := ht γ
  have h1 : Prim (fun τ => ∑ i, P (gl (heckeMatrix q i) • τ)) (a • f) := fun τ =>
    (HasDerivAt.fun_sum fun i _ => h.sl (hecke_pos hq i) τ).congr_deriv (by rw [← ha]; simp [hecke_apply, cosets, hN])
  have h2 : Prim (fun τ => a * P τ) (a • f) := fun τ => (h τ).const_mul a
  have this (i) : period f (t γ i) = P (gl (heckeMatrix q i) • gl γ.1.1 • I) - P (gl (heckeMatrix q (e i)) • I) := by
    rw [← mul_smul, ← gl_mul (hecke_pos hq _) (by simp), he, gl_mul (by simp) (hecke_pos hq _), mul_smul, ← h.period_eq hf]
  simp only [this, Finset.sum_sub_distrib, Equiv.sum_comp e fun i => P (gl (heckeMatrix q i) • I)]
  linear_combination h1.sub_eq h2 (gl γ.1.1 • I) I - a * h.period_eq hf I γ

theorem const_of_bounded [NeZero N] (hP : MDiff P) (hi : ∀ (γ : Gamma0 N) τ, P (gl γ.1.1 • τ) = P τ)
    (hb : ∀ γ : Mat, γ.det = 1 → IsBoundedAtImInfty fun τ => P (gl γ • τ)) : ∃ c, P = const ℍ c := by
  have e (γ : SL(2, ℤ)) : P ∣[(0 : ℤ)] γ = fun τ => P (gl γ.1 • τ) := by
    ext; rw [ModularForm.SL_slash_apply, gl_coe, neg_zero, zpow_zero, mul_one]; rfl
  exact ModularForm.eq_const_of_weight_zero (𝒢 := Gamma0 N) {
    toFun := P
    slash_action_eq' := by
      rintro _ ⟨γ, h, rfl⟩
      exact (e γ).trans (funext (hi ⟨γ, h⟩))
    holo' := hP
    bdd_at_cusps' hc := by
      rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
      exact (OnePoint.isBoundedAt_iff_forall_SL2Z hc).2 fun γ _ => e γ ▸ hb γ.1 γ.2 }

theorem eq_zero_of_period [NeZero N] (hf : f ∈ cusp N) (h0 : ∀ γ : Gamma0 N, period f γ = 0) : f = 0 := by
  obtain ⟨P, h⟩ : ∃ P, Prim P f := ⟨_, (exists_prim one_pos hf.1 (periodic_one hf)).choose_spec.2⟩
  suffices ∃ c, P = const ℍ c by
    obtain ⟨c, rfl⟩ := this
    exact funext fun τ => (h τ).unique (hasDerivAt_const _ c)
  refine const_of_bounded (N := N) (fun τ => UpperHalfPlane.mdifferentiableAt_iff.2 (h τ).differentiableAt)
    (fun γ τ => by rw [← sub_eq_zero, ← h.period_eq hf, h0]) fun γ hγ => ?_
  have pos : 0 < γ.det := by simp [hγ]
  have k : IsAtkinLehnerMatrix N 1 (γ * !![1, (N : ℤ); 0, 1] * γ.adjugate) := .of_det (by simp [Matrix.det_adjugate, hγ])
    ⟨-γ 1 0 ^ 2, by simp only [mul_entry]; simp [Matrix.adjugate_fin_two]; ring⟩
  have : sl !![1, N; 0, 1] (sl γ f) = sl γ f := by
    conv_rhs => rw [← hf.2 _ k, ← sl_mul k.pos pos, mul_assoc, Matrix.adjugate_mul, hγ, one_smul, mul_one, sl_mul pos (by simp)]
  obtain ⟨H, hc, hH⟩ := exists_prim (mod_cast NeZero.pos N) (sl_tame hf.1 pos) (periodic_of_sl this)
  have e (τ) := sub_eq_iff_eq_add.1 ((h.sl pos).sub_eq hH τ I)
  rw [funext e]
  exact ((hc.tendsto.comp (qParam_tendsto_atImInfty (mod_cast NeZero.pos N))).const_add _).isBigO_one ℝ

instance [NeZero N] : FiniteDimensional ℂ (cusp N) := by
  have : Group.FG SL(2, ℤ) := Group.fg_iff.2 ⟨_, SpecialLinearGroup.SL2Z_generators, by simp⟩
  obtain ⟨s, hs⟩ := Group.FG.out (G := Gamma0 N)
  have ex (f : cusp N) : ∃ P, Prim P f := ⟨_, (exists_prim one_pos f.2.1 (periodic_one f.2)).choose_spec.2⟩
  choose P h using ex
  let L : cusp N →ₗ[ℂ] s → ℂ := {
    toFun f γ := period f γ.1
    map_add' f g := funext fun γ => by
      rw [Prim.period_eq (f := ↑(f + g)) (P := P f + P g) (fun τ => (h f τ).add (h g τ)) (f + g).2 I, Pi.add_apply (fun γ : s => _),
        (h f).period_eq f.2 I, (h g).period_eq g.2 I]
      exact add_sub_add_comm ..
    map_smul' c f := funext fun γ => by
      rw [Prim.period_eq (f := ↑(c • f)) (P := fun τ => c * P f τ) (fun τ => (h f τ).const_mul c) (c • f).2 I, Pi.smul_apply, (h f).period_eq f.2 I]
      exact (mul_sub ..).symm }
  refine .of_injective L ((injective_iff_map_eq_zero L).2 fun f h0 => Subtype.ext (eq_zero_of_period f.2 fun γ => ?_))
  let F : Gamma0 N →* Multiplicative ℂ := .mk' (fun γ => .ofAdd (period f γ)) (period_mem f.2).1
  exact DFunLike.congr_fun (MonoidHom.eq_of_eqOn_dense hs (f := F) (g := 1) fun γ hγ => congrFun h0 ⟨γ, hγ⟩) γ

end QuaternionForms.Modular.Forms
