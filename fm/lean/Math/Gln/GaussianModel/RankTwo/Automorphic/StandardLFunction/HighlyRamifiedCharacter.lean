import Gln.GaussianModel.RankTwo.Automorphic.StandardLFunction.EntireContinuation

noncomputable section
namespace Automorphic.Standard
open NumberField Topology GaussianFoundations.Ideles RankTwoForms.Statement Tate Vectors
open MeasureTheory hiding integral
open Matrix.GeneralLinearGroup (map upperRightHom)
open scoped Classical
variable {F : Type} [Field F] [NumberField F] {f : Eigenform F} {R : Space f} {φ φ' : Fn F} {y t : Idele F} {x : Adele F} {s : ℂ} {v : Place F}
  {u : (v.adicCompletion F)ˣ} {𝔠 : Ideal (𝓞 F)}

theorem continuous_size (v : Place F) (t : Idele F) (x) : Continuous fun y : Idele F => ‖ev v ((t * y).1 * x)‖ :=
  ((continuous_ev v).comp' ((Units.continuous_val.const_mul t.1).mul_const x)).norm

theorem near_atFin (e : ‖u.1‖ = 1) (l : ‖u.1 - 1‖ ≤ absAt v 𝔠) : Near 𝔠 (atFin v u) := ⟨arch_atFin u, fun w => by
  obtain rfl | n := eq_or_ne w v
  · rw [ev_atFin]; exact ⟨e, l⟩
  · rw [ev_atFin_ne n]; simp [(absAt_pos ..).le]⟩

theorem Base.le (b : Base R φ) (n : W φ (diagonalGL (y / different F) 1) ≠ 0) (v) : ‖ev v y.1‖ * absAt v f.level ≤ 1 := by
  have e := norm_ideleOf f.level_ne_bot v
  refine le_of_eq_of_le ?_ ((psi_local_iff (x := ev v (y / different F * ideleOf f.level).1)).1 fun a l => Circle.ext (mul_right_cancel₀ n ?_))
  · rw [← map_mul, ← Units.val_mul, ← mul_assoc, mul_div_cancel]; simp [e]
  have := localGL_mem (upper_mem_localLevel (𝔫 := f.level) (x := a * ev v (ideleOf f.level).1) (by grw [norm_mul, l, e, one_mul]))
  rw [Units.val_mul, map_mul, mul_left_comm, ← mul_adeleAt, ← W_translate b.has.1, ← localGL_upper, show rightBy _ φ = φ from DFunLike.ext _ _ (b.right · this)]
  exact (one_mul _).symm

namespace Twist
variable (X : Twist f)

def Deep : Prop := ∀ v ∈ X.S, pnorm v * absAt v X.𝔠 ≤ absAt v f.level ^ 2 ∧
  ∃ u : (v.adicCompletion F)ˣ, ‖u.1‖ = 1 ∧ ‖u.1 - 1‖ ≤ pnorm v * absAt v X.𝔠 ∧ X.χ (atFin v u) ≠ 1

theorem sq_level_le : absAt v f.level ^ 2 ≤ absAt v f.level := pow_le_of_le_one (absAt_pos ..).le (absAt_le_one ..) two_ne_zero

theorem kirillov_heckeIntegrand_mul_atFin (b : Base R φ) (e : ‖u.1‖ = 1) (l : ‖u.1 - 1‖ ≤ absAt v f.level) : X.kirillovIntegrand (rightBy (upperRightHom x) φ) s (y * atFin v u) =
    X.χ (atFin v u) * (psi (adeleAt v ((u.1 - 1) * ev v ((y / different F).1 * x))) * X.kirillovIntegrand (rightBy (upperRightHom x) φ) s y) := by
  simp only [kirillovIntegrand, mul_div_right_comm y, W_translate b.has.1]
  generalize y / different F = y
  rw [Twist.W_near ⟨_, f.level_ne_bot, fun _ => le_rfl, 1, fun _ => rfl⟩ b (near_atFin e l), QuotientGroup.mk_mul, quasi_mul, quasi.eq_1 X s (atFin v u), (near_atFin e l).pos_eq,
    show (y * atFin v u).1 * x = adeleAt v ((u.1 - 1) * ev v (y.1 * x)) + y.1 * x by
      apply adele_ext_at v <;> simp +contextual only [Units.val_mul, map_mul, arch_atFin, ev_atFin, ev_atFin_ne, ne_eq, not_false_eq_true] <;> simp +contextual; ring, psi.map_add_eq_mul]
  simp only [Circle.coe_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero]; ring

variable {X} (d : X.Deep) (b : Base R φ)
include d b

theorem Deep.off_shell (m : v ∈ X.S) {A : Set (Idele F)} (meas : MeasurableSet A) (i : IntegrableOn (X.kirillovIntegrand (rightBy (upperRightHom x) φ) s) A)
    (inv : ∀ u, ‖u.1‖ = 1 → ∀ y, y * atFin v u ∈ A ↔ y ∈ A)
    (h : (∀ y ∈ A, ‖ev v ((ideleOf X.𝔠 * y).1 * x)‖ < 1) ∨ ∀ y ∈ A, 1 < ‖ev v ((ideleOf X.𝔠 * y).1 * x)‖) : ∫ y in A, X.kirillovIntegrand (rightBy (upperRightHom x) φ) s y = 0 := by
  have move (u) (e : ‖u.1‖ = 1) (l : ‖u.1 - 1‖ ≤ absAt v f.level) : X.χ (atFin v u) * ∫ y in A, psi (adeleAt v ((u.1 - 1) * ev v ((y / different F).1 * x))) *
      X.kirillovIntegrand (rightBy (upperRightHom x) φ) s y = ∫ y in A, X.kirillovIntegrand (rightBy (upperRightHom x) φ) s y := by
    simpa only [show (· * atFin v u) ⁻¹' A = A from Set.ext (inv u e), X.kirillov_heckeIntegrand_mul_atFin b e l, integral_const_mul] using
      (measurePreserving_mul_right volume (atFin v u)).setIntegral_preimage_emb (MeasurableEquiv.mulRight _).measurableEmbedding (X.kirillovIntegrand (rightBy (upperRightHom x) φ) s) A
  generalize X.kirillovIntegrand _ s = G at move i
  have eq (a) (y : Idele F) : ev v (different F).1 * (a * ev v ((y / different F).1 * x)) = a * ev v (y.1 * x) := by
    rw [mul_left_comm, ← map_mul, ← mul_assoc, ← Units.val_mul, mul_div_cancel]
  have c := norm_ideleOf X.ne v
  simp only [Units.val_mul, mul_assoc, map_mul _ (ideleOf X.𝔠).1] at h
  generalize ev v (ideleOf X.𝔠).1 = q at c h
  obtain h | h := h
  · obtain ⟨le, u, e, l, n⟩ := d v m
    refine eq_zero_of_mul_eq_self_left (Circle.coe_injective.ne n) (.trans (congrArg _ (setIntegral_congr_fun meas fun y m => ?_)) (move u e (l.trans (le.trans sq_level_le))))
    rw [← one_mul (_ * ev v _), (psi_local_iff (v := v)).2 _ 1 norm_one.le, Circle.coe_one, one_mul]
    grw [eq, norm_mul, l, mul_assoc, ← c, ← norm_mul, norm_lt_one_iff.1 (h y m), mul_inv_le_one]
  let O := v.adicCompletionIntegers F
  borelize ↥O
  have same (a : O) : ∫ y in A, psi (adeleAt v (a * (q * ev v ((y / different F).1 * x)))) * G y = ∫ y in A, G y := by
    have l : ‖a * q‖ ≤ absAt v X.𝔠 := by grw [norm_mul, mem_integers.1 a.2, c, one_mul]
    have lt := l.trans_lt ((absAt_le_one ..).lt_of_ne fun e => (absAt_eq_one_iff X.ne).1 e (X.mem_S.1 m))
    have e : ‖1 + a * q‖ = 1 := by rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (norm_one.trans_ne lt.ne'), norm_one, max_eq_left lt.le]
    let u := Units.mk0 _ (norm_ne_zero_iff.1 (ne_zero_of_eq_one e))
    have sub : u.1 - 1 = a * q := add_sub_cancel_left ..
    simpa only [X.kills (near_atFin (u := u) e (sub ▸ l)), sub, Circle.coe_one, one_mul, mul_assoc] using move u e (sub ▸ l.trans (X.le v))
  have k : Continuous fun z => psi (adeleAt v z) := continuous_iff_continuousAt.2 fun z => Filter.EventuallyEq.continuousAt (y := psi (adeleAt v z)) <| by
    filter_upwards [Metric.closedBall_mem_nhds z one_pos] with w l
    rw [← sub_add_cancel w z, adeleAt_add, psi.map_add_eq_mul, psi_adeleAt (mem_closedBall_iff_norm.1 l), one_mul]
  have m : Continuous fun p : O × Idele F => (psi (adeleAt v (p.1 * (q * ev v ((p.2 / different F).1 * x)))) : ℂ) := by
    simp only [div_eq_mul_inv, Units.val_mul]
    exact continuous_subtype_val.comp' (k.comp' (continuous_fst.subtype_val.fun_mul
      (((continuous_ev v).comp' (((Units.continuous_val.comp' continuous_snd).mul_const _).mul_const x)).const_mul q)))
  have swap := integral_integral_swap (μ := .addHaar) (ν := volume.restrict A) (f := fun (a : O) (y : Idele F) => psi (adeleAt v (a * (q * ev v ((y / different F).1 * x)))) * G y)
    (by rw [Function.uncurry_def]; exact (Integrable.comp_snd i _).bdd_mul m.aestronglyMeasurable (.of_forall fun _ => (Circle.norm_coe _).le))
  simp only [same, integral_mul_const] at swap
  simpa [measureReal_univ_ne_zero] using swap.trans (setIntegral_eq_zero_of_forall_eq_zero fun y m => mul_eq_zero_of_left (by
    obtain ⟨a, l, n⟩ := not_forall₂.1 (mt psi_local_iff.1 (eq q y ▸ h y m).not_ge)
    refine eq_zero_of_mul_eq_self_left (Circle.coe_injective.ne n) (.trans ?_ (integral_add_left_eq_self _ (⟨a, mem_integers.2 l⟩ : O)))
    simp only [← integral_const_mul, ← Circle.coe_mul, ← psi.map_add_eq_mul, ← adeleAt_add, ← add_mul]; rfl) _)

omit d b in
theorem measurable_shell (S : Finset (Place F)) (t : Idele F) (x) : MeasurableSet {y | y ∈ unitsOff X.S ∧ ∀ v ∈ S, ‖ev v ((t * y).1 * x)‖ = 1} :=
  (measurableSet_unitsOff.mem.and (.forall fun v => measurable_const.imp ((continuous_size v t x).measurable.eq_const _))).setOf

theorem Deep.zeta_eq (l : 1 / 2 < s.re) : X.zeta (rightBy (upperRightHom x) φ) s =
    ∫ y in {y | y ∈ unitsOff X.S ∧ ∀ v ∈ X.S, ‖ev v ((ideleOf X.𝔠 * y).1 * x)‖ = 1}, X.kirillovIntegrand (rightBy (upperRightHom x) φ) s y := by
  have i : IntegrableOn (X.kirillovIntegrand (rightBy (upperRightHom x) φ) s) (unitsOff X.S) := (X.kirillov_integrableOn_heckeIntegrand (b.has.mono X.S.empty_subset).1 l).congr'
    (X.kirillov_continuous_heckeIntegrand ..).aestronglyMeasurable (.of_forall fun y => by simp only [kirillovIntegrand, W_translate b.has.1, norm_mul, Circle.norm_coe, one_mul])
  refine X.S.induction_on' (motive := fun S => _ = ∫ y in {y | y ∈ unitsOff X.S ∧ ∀ v ∈ S, ‖ev v ((ideleOf X.𝔠 * y).1 * x)‖ = 1}, X.kirillovIntegrand _ s y)
    (by simp only [Finset.notMem_empty, false_imp_iff, implies_true, and_true]; rfl) fun v S m _ _ e => e.trans ?_
  have meas := X.measurable_shell S (ideleOf X.𝔠) x
  have k := (continuous_size v (ideleOf X.𝔠) x).measurable
  have p := measurableSet_le k (measurable_const (a := 1))
  have q := measurableSet_le (measurable_const (a := 1)) k
  have one {u} (e : ‖u.1‖ = 1) (w) : ‖ev w (atFin v u).1‖ = 1 := by obtain rfl | n := eq_or_ne w v; rwa [ev_atFin]; rw [ev_atFin_ne n, norm_one]
  rw [← integral_inter_add_sdiff p (i.mono_set fun _ h => h.1), ← integral_inter_add_sdiff q (i.mono_set fun _ h => h.1.1),
    d.off_shell b m (meas.diff p) (i.mono_set fun _ h => h.1.1) (fun u e => by have := one e; generalize atFin v u = t at this; simp [mem_unitsOff, this]) (.inr fun _ h => not_le.1 h.2),
    d.off_shell b m ((meas.inter p).diff q) (i.mono_set fun _ h => h.1.1.1) (fun u e => by have := one e; generalize atFin v u = t at this; simp [mem_unitsOff, this]) (.inl fun _ h => not_le.1 h.2), add_zero, add_zero]
  congr 2; ext y
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.forall_mem_insert, and_assoc, ← le_antisymm_iff]; tauto

theorem Deep.period_zero (l : Local X.S x) (m : v ∈ X.S) (h : ‖ev v x‖ * absAt v f.level < 1) (s) : X.period (rightBy (upperRightHom x) φ) s = 0 := by
  refine eq_of_far (X.differentiable_period (b.upper l).1) (differentiable_const 0) (1 / 2) (fun s r => ?_) s
  rw [X.period_eq (b.upper l).1 r, d.zeta_eq b r]
  refine mul_eq_zero_of_right _ (setIntegral_eq_zero_of_forall_eq_zero fun y e => not_not.1 fun n => (e.2 v m).not_lt (lt_of_le_of_lt ?_ h))
  rw [kirillovIntegrand, W_translate b.has.1] at n
  have := absAt_pos v f.level
  grw [← mul_one (_ * absAt ..), ← b.le (right_ne_zero_of_mul (left_ne_zero_of_mul n)) v]
  simp only [Units.val_mul, map_mul, norm_mul, norm_ideleOf X.ne]
  grw [(le_mul_of_one_le_left (absAt_pos ..).le (one_lt_pnorm' v).le).trans (d v m).1]; linarith

theorem Deep.shift (b' : Base R φ') (l : Local X.S x) (a : arch t.1 = 1) (h : ∀ v, ‖ev v t.1‖ = if v ∈ X.S then ‖ev v x‖ else 1) {c : ℂ}
    (e : ∀ y, W φ' (diagonalGL y 1) = c * mixedEmbedding.norm (arch y.1) ^ 2 * W φ (diagonalGL y 1)) (s) : X.period (rightBy (upperRightHom x) φ') s * X.L (s + 2) =
    c * (inorm (different F * ideleOf X.𝔠) * inorm t) ^ 2 * X.period (rightBy (upperRightHom x) φ) (s + 2) * X.L s := by
  have := X.entire; have := X.differentiable_period (b.upper l).1; have := X.differentiable_period (b'.upper l).1
  revert s; refine eq_of_far (by fun_prop) (by fun_prop) (1 / 2) fun s r => ?_
  have r' : 1 / 2 < (s + 2).re := r.trans (by simp)
  suffices X.zeta (rightBy (upperRightHom x) φ') s = c * (inorm (different F * ideleOf X.𝔠) * inorm t) ^ 2 * X.zeta (rightBy (upperRightHom x) φ) (s + 2) by
    rw [X.period_eq (b.upper l).1 r', X.period_eq (b'.upper l).1 r, this]; ring
  rw [d.zeta_eq b r', d.zeta_eq b' r, ← integral_const_mul]
  refine setIntegral_congr_fun (measurable_shell ..) fun y m => ?_
  have : mixedEmbedding.norm (arch (y / different F).1) = inorm (different F * ideleOf X.𝔠) * inorm t * inorm (y / different F) := by
    rw [← map_mul, ← map_mul, inorm_eq, finprod_eq_one_of_forall_eq_one]; simp [a]
    intro v
    rw [show different F * ideleOf X.𝔠 * t * (y / different F) = ideleOf X.𝔠 * (different F * (y / different F)) * t by ac_rfl, mul_div_cancel]
    exact if i : v ∈ X.S then by simpa [h, i] using m.2 v i else by simp [h, i, m.1 v i, norm_ideleOf X.ne, X.one i]
  rw [kirillovIntegrand, kirillovIntegrand, W_translate b.has.1, W_translate b'.has.1, e, this, quasi_add, inorm_eq_exp (y / _), neg_mul_comm, two_mul, Complex.exp_add]
  simp only [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg]; ring

end Automorphic.Standard.Twist
