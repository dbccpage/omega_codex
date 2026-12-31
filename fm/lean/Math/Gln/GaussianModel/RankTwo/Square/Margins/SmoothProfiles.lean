import Gln.GaussianModel.RankTwo.Square.Margins.Defs
import Gln.GaussianModel.RankTwo.Square.Kernels.Profile

noncomputable section
namespace RankTwoForms.Square
open Set Filter Topology Metric
variable {φ ψ : Posn → ℝ} {R R' M M' a b c d ℓ : ℝ} {σ ξ : Posn}

def mainLift (σ : Posn) : MainLog := (σ.1, σ.lift.2.1)

theorem coe_mainLift (σ : Posn) (i) : (mainLift σ).2 i = σ.2.1 i := congr($(position_lift σ).2.1 i)
theorem principalPosition_mainLift (z : σ.2.2 = 0) : principalPosition (mainLift σ) = σ := Prod.ext rfl (Prod.ext (funext (coe_mainLift σ)) z.symm)

theorem abs_lift (σ : Posn) (i) : |(mainLift σ).2 i| = ‖σ.2.1 i‖ := by
  have m := (AddCircle.equivIco 1 (-2⁻¹ : ℝ) (σ.2.1 i)).2
  rw [← coe_mainLift]
  exact ((AddCircle.norm_coe_eq_abs_iff _ one_ne_zero).2 (by simp only [mainLift, Posn.lift]; grind)).symm

theorem norm_lift (z : σ.2.2 = 0) : ‖mainLift σ‖ = ‖σ‖ :=
  congrArg (max _) (eq_of_forall_ge_iff fun r => by
    rw [Prod.norm_def, z, norm_zero, max_eq_left (norm_nonneg _)]
    obtain n | n := le_or_gt 0 r
    · simp only [pi_norm_le_iff_of_nonneg n, Real.norm_eq_abs, abs_lift]
    · exact iff_of_false (n.trans_le (norm_nonneg _)).not_ge (n.trans_le (norm_nonneg _)).not_ge)

namespace Semiconcave

theorem const (c : ℝ) (n : 0 ≤ M) : Semiconcave M fun _ => c := fun _ => ⟨0, fun _ => by simp only [LinearMap.zero_apply, add_zero]; bound⟩

theorem of_fst {f : ℝ → ℝ} (n : 0 ≤ M) (h : ∀ y, ∃ s, ∀ x, f x ≤ f y + s * (x - y) + M * (x - y) ^ 2) : Semiconcave M fun σ => f σ.1 := fun y =>
  let ⟨s, h⟩ := h y.1
  ⟨s • .fst .., fun x => (h _).trans (by grw [← norm_fst_le x]; simp)⟩

theorem sq (a b : ℝ) : Semiconcave (a ^ 2) fun x => max (a * x.1 + b) 0 ^ 2 :=
  of_fst (f := fun x => max (a * x + b) 0 ^ 2) (sq_nonneg a) fun y => ⟨2 * a * max (a * y + b) 0, fun x => by
    rcases le_total (a * y + b) 0 with p | p <;> rcases le_total (a * x + b) 0 with q | q <;> simp only [max_eq_right, max_eq_left, p, q]
    exacts [by nlinarith [sq_nonneg (a * (x - y))], by nlinarith, by nlinarith, by nlinarith]⟩

theorem of_touch (h : ∀ y, ∃ ψ, Semiconcave M ψ ∧ φ ≤ ψ ∧ ψ y ≤ φ y) : Semiconcave M φ := fun y =>
  let ⟨_, k, l, e⟩ := h y; (k y).imp fun _ k x => by linarith [k x, l (y + principalPosition x)]

variable (h : Semiconcave M φ)
include h

theorem mono (l : M ≤ M') : Semiconcave M' φ := fun y => (h y).imp fun _ h x => (h x).trans (by gcongr)

theorem add (k : Semiconcave M' ψ) : Semiconcave (M + M') (φ + ψ) := fun y =>
  let ⟨s, h⟩ := h y; let ⟨t, k⟩ := k y; ⟨s + t, fun x => by simp only [Pi.add_apply, LinearMap.add_apply]; linarith [h x, k x]⟩

theorem smul (n : 0 ≤ c) : Semiconcave (c * M) (c • φ) := fun y =>
  let ⟨s, h⟩ := h y; ⟨c • s, fun x => by simp only [Pi.smul_apply, LinearMap.smul_apply, smul_eq_mul]; nlinarith [h x]⟩

theorem inf (k : Semiconcave M ψ) : Semiconcave M (φ ⊓ ψ) := of_touch fun y =>
  (le_total (φ y) (ψ y)).elim (⟨φ, h, inf_le_left, le_min le_rfl ·⟩) (⟨ψ, k, inf_le_right, le_min · le_rfl⟩)

protected theorem shift (t) : Semiconcave M (shift t φ) := fun y => (h (y - t)).imp fun _ h x => by simpa only [shift, add_sub_right_comm] using h x

protected theorem neg : Semiconcave M fun σ => φ (-σ) := fun y =>
  let ⟨s, h⟩ := h (-y); ⟨-s, fun x => by simpa only [neg_add, map_neg, norm_neg, LinearMap.neg_apply] using h (-x)⟩

theorem exists_slope (n : ∀ σ, 0 ≤ φ σ) (y) : ∃ s : MainLog →ₗ[ℝ] ℝ, (∀ x, |s x| ≤ (φ y + M) * ‖x‖) ∧ ∀ x, φ (y + principalPosition x) ≤ φ y + s x + M * ‖x‖ ^ 2 :=
  (h y).imp fun s k => ⟨fun x => by
    obtain rfl | z := eq_or_ne x 0
    · simp
    have u := (n _).trans (k (‖x‖⁻¹ • x)); have v := (n _).trans (k (-(‖x‖⁻¹ • x)))
    have p := norm_pos_iff.2 z
    simp only [norm_neg, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ p.ne', map_neg, map_smul, smul_eq_mul] at u v
    field_simp at u v
    exact abs_le.2 ⟨by linarith, by linarith⟩, k⟩

theorem le_add (n : ∀ σ, 0 ≤ φ σ) (x y : Posn) (e : x.2.2 = y.2.2) : φ x ≤ φ y + (φ y + M) * dist x y + M * dist x y ^ 2 := by
  obtain ⟨s, b, k⟩ := h.exists_slope n y
  have z : (x - y).2.2 = 0 := sub_eq_zero.2 e
  have := k (mainLift (x - y))
  grw [le_abs_self (s _), b] at this
  rwa [principalPosition_mainLift z, add_sub_cancel, norm_lift z, ← dist_eq_norm] at this

theorem continuous (n : ∀ σ, 0 ≤ φ σ) : Continuous φ := continuous_iff_continuousAt.2 fun y => by
  have near : ∀ᶠ x in 𝓝 y, x.2.2 = y.2.2 := Metric.eventually_nhds_iff.2 ⟨4⁻¹, by simp, fun _ => Posn.cls_eq⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun x => (φ y - M * dist y x - M * dist y x ^ 2) / (1 + dist y x))
    (Continuous.tendsto' (by fun_prop (disch := intros; positivity)) _ _ (by simp)) (Continuous.tendsto' (by fun_prop) _ _ (by simp))
    (near.mono fun x e => (div_le_iff₀ (by positivity)).2 (by linarith [h.le_add n y x e.symm])) (h := fun x => φ y + (φ y + M) * dist x y + M * dist x y ^ 2)
    (near.mono (h.le_add n · y))

end Semiconcave

namespace Gentle

theorem zero (n : 0 ≤ M) : Gentle R M 0 := ⟨fun _ => le_rfl, by simp, .const 0 n⟩

variable (h : Gentle R M φ)
include h

theorem continuous : Continuous φ := h.semiconcave.continuous h.nonneg

theorem eq_zero (l : R < |σ.1|) : φ σ = 0 := by_contra fun n => (h.near n).not_gt l

theorem profile : Profile φ := .of_continuous h.continuous
  (.intro ((isCompact_closedBall 0 R).prod isCompact_univ) fun _ m => h.eq_zero (by simpa using m)) h.nonneg

theorem isOpen : OpenProfile φ := h.profile.isOpen h.continuous

theorem zero_le : 0 ≤ M := by
  obtain ⟨s, l, -⟩ := h.3.exists_slope h.1 (R + 1, 0)
  simpa [h.eq_zero (σ := (R + 1, 0)) ((lt_add_one R).trans_le (le_abs_self _))] using (abs_nonneg _).trans (l (1, 0))

theorem le_sq (x) : φ x ≤ (|R| + 1) ^ 2 * M := by
  have := h.zero_le
  by_cases n : φ x = 0
  · rw [n]; positivity
  obtain ⟨t, out, l⟩ : ∃ t, R < |t| ∧ |x.1 - t| ≤ |R| + 1 / 2 := by
    have := h.near n
    obtain p | p := le_total 0 x.1; exacts [⟨R + 1 / 2, by grind⟩, ⟨-R - 1 / 2, by grind⟩]
  have b : dist x (t, x.2) ≤ |R| + 1 / 2 := max_le l ((dist_self _).trans_le (by positivity))
  grw [h.3.le_add h.1 x (t, x.2) rfl, h.eq_zero (σ := (t, x.2)) out, b]
  linarith

theorem le (x) : φ x ≤ (2 * |R| + 2) ^ 2 * M := by linarith [h.le_sq x, h.1 x]

theorem mono (l : M ≤ M') : Gentle R M' φ := ⟨h.1, h.2, h.3.mono l⟩

theorem widen (l : R ≤ R') : Gentle R' M φ := ⟨h.1, fun n => (h.2 n).trans l, h.3⟩

theorem add (k : Gentle R M' ψ) : Gentle R (M + M') (φ + ψ) :=
  ⟨fun σ => add_nonneg (h.1 σ) (k.1 σ), fun n => not_lt.1 fun l => n (by simp [h.eq_zero l, k.eq_zero l]), h.3.add k.3⟩

theorem smul (n : 0 ≤ c) : Gentle R (c * M) (c • φ) := ⟨fun σ => mul_nonneg n (h.1 σ), fun n => h.2 (right_ne_zero_of_mul n), h.3.smul n⟩

theorem inf (n : ∀ σ, 0 ≤ ψ σ) (k : Semiconcave M ψ) : Gentle R M (φ ⊓ ψ) :=
  ⟨fun σ => le_min (h.1 σ) (n σ), fun e => not_lt.1 fun l => e (by simp [h.eq_zero l, n]), h.3.inf k⟩

protected theorem shift (t : Posn) : Gentle (R + |t.1|) M (shift t φ) :=
  ⟨fun _ => h.1 _, fun n => by have := h.2 n; rw [Prod.fst_sub] at this; grind, h.3.shift t⟩

protected theorem neg : Gentle R M fun σ => φ (-σ) := ⟨fun _ => h.1 _, fun n => by simpa using h.2 n, h.3.neg⟩

omit h in
theorem sum {α : Type*} {s : Finset α} {M : α → ℝ} {φ : α → Posn → ℝ} (h : ∀ a ∈ s, Gentle R (M a) (φ a)) : Gentle R (∑ a ∈ s, M a) (∑ a ∈ s, φ a) := by
  induction s using Finset.cons_induction with
  | empty => exact zero le_rfl
  | cons a s _ ih => simpa using (h a (by simp)).add (ih fun a m => h a (by simp [m]))

end Gentle

theorem exists_gentle {φ : ℝ → ℝ} (d : ContDiff ℝ 2 φ) (n : ∀ σ, 0 ≤ φ σ) (near : ∀ σ, φ σ ≠ 0 → |σ| ≤ R) : ∃ M, Gentle R M fun σ => φ σ.1 := by
  have k : HasCompactSupport φ := .intro (isCompact_closedBall 0 R) fun σ => Not.imp_symm (by simpa using near σ)
  obtain ⟨M, l⟩ := ContDiff.lipschitzWith_of_hasCompactSupport k.deriv (d.deriv' (n := 1)) one_ne_zero
  refine ⟨M, fun _ => n _, near _, .of_fst M.2 fun y => ⟨deriv φ y, fun x => ?_⟩⟩
  have := (convex_uIcc y x).norm_image_sub_le_of_norm_hasDerivWithin_le (C := M * |x - y|)
    (fun z _ => ((d.differentiable two_ne_zero z).hasDerivAt.fun_sub (hasDerivAt_mul_const (deriv φ y))).hasDerivWithinAt)
    (fun z m => (l.dist_le_mul z y).trans (by gcongr; exact abs_sub_left_of_mem_uIcc m)) left_mem_uIcc right_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs, mul_assoc, abs_mul_abs_self] at this
  linarith [le_of_abs_le this]

def quadraticCutoff (d t σ : ℝ) : ℝ := min 1 (max ((t - σ) / d) 0 ^ 2)

section
variable {t t' σ : ℝ}

theorem quadraticCutoff_nonneg (σ) : 0 ≤ quadraticCutoff d t σ := by unfold quadraticCutoff; positivity
theorem cutoff_le_one₂ (σ) : quadraticCutoff d t σ ≤ 1 := min_le_left ..

theorem cutoff_eq_zero₂ (p : 0 < d) (l : t ≤ σ) : quadraticCutoff d t σ = 0 := by simp [quadraticCutoff, div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 l) p.le]

theorem cutoff_eq_one₂ (p : 0 < d) (l : σ ≤ t - d) : quadraticCutoff d t σ = 1 :=
  min_eq_left (one_le_pow₀ (le_max_of_le_left ((one_le_div p).2 (by linarith))))

end

theorem semiconcave_cutoff (d t) : Semiconcave (d⁻¹ ^ 2) fun σ => quadraticCutoff d t σ.1 := by
  convert (Semiconcave.const 1 (sq_nonneg _)).inf (.sq (-d⁻¹) (t / d)) using 1
  · ring
  · ext; simp only [quadraticCutoff, Pi.inf_apply]; congr 3; ring

def plateau (a b d : ℝ) (σ : Posn) : ℝ := min (quadraticCutoff d (b + d) σ.1) (quadraticCutoff d (d - a) (-σ.1))

theorem plateau_le_one (σ) : plateau a b d σ ≤ 1 := min_le_of_left_le (cutoff_le_one₂ _)

theorem plateau_eq_one (p : 0 < d) (m : σ.1 ∈ Icc a b) : plateau a b d σ = 1 := by
  rw [plateau, cutoff_eq_one₂ p (by linarith [m.2]), cutoff_eq_one₂ p (by linarith [m.1]), min_self]

theorem mem_of_plateau (p : 0 < d) (n : plateau a b d σ ≠ 0) : σ.1 ∈ Ioo (a - d) (b + d) :=
  ⟨not_le.1 fun k => n (by simp [plateau, cutoff_eq_zero₂ p (show d - a ≤ -σ.1 by linarith), quadraticCutoff_nonneg]),
    not_le.1 fun k => n (by simp [plateau, cutoff_eq_zero₂ p k, quadraticCutoff_nonneg])⟩

theorem gentle_plateau (p : 0 < d) (l : -R ≤ a - d) (l' : b + d ≤ R) : Gentle R (d⁻¹ ^ 2) (plateau a b d) :=
  ⟨fun _ => le_min (quadraticCutoff_nonneg _) (quadraticCutoff_nonneg _), fun n => have m := mem_of_plateau p n; abs_le.2 ⟨l.trans m.1.le, m.2.le.trans l'⟩,
    (semiconcave_cutoff d (b + d)).inf (semiconcave_cutoff d (d - a)).neg⟩

def sqNorm (σ : Posn) : ℝ := σ.1 ^ 2 + (∑ i, ‖σ.2.1 i‖ ^ 2 + ‖σ.2.2‖ ^ 2)

@[simp] theorem sqNorm_zero : sqNorm 0 = 0 := by simp [sqNorm]
@[fun_prop] theorem continuous_sqNorm : Continuous sqNorm := by unfold sqNorm; fun_prop
theorem sqNorm_nonneg (σ) : 0 ≤ sqNorm σ := by unfold sqNorm; positivity

theorem le_sqNorm (σ) : ‖σ‖ ^ 2 ≤ sqNorm σ := (Real.le_sqrt (norm_nonneg _) (sqNorm_nonneg _)).1 <|
  max_le (Real.abs_le_sqrt (le_add_of_nonneg_right (by positivity))) <| max_le ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i =>
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_of_le (sq_nonneg _) (le_add_of_le_of_nonneg
      (Finset.single_le_sum (f := fun i => ‖σ.2.1 i‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)) (sq_nonneg _))))
    (Real.le_sqrt_of_sq_le (le_add_of_nonneg_of_le (sq_nonneg _) (le_add_of_nonneg_left (by positivity))))

theorem semiconcave_sqNorm : Semiconcave (datum.d + 1) sqNorm := fun y => by
  refine ⟨(2 * y.1) • .fst .. + ∑ i, (2 * (mainLift y).2 i) • .proj i ∘ₗ .snd .., fun x => ?_⟩
  have k (i) : ‖(y + principalPosition x).2.1 i‖ ^ 2 ≤ ‖y.2.1 i‖ ^ 2 + 2 * (mainLift y).2 i * x.2 i + ‖x‖ ^ 2 := by
    have : ‖(y + principalPosition x).2.1 i‖ ≤ |(mainLift y).2 i + x.2 i| := by
      change ‖y.2.1 i + _‖ ≤ _; rw [← coe_mainLift]; exact QuotientAddGroup.norm_mk_le_norm
    grw [this, ← norm_snd_le x, ← norm_le_pi_norm x.2 i, ← abs_lift]
    simp only [Real.norm_eq_abs, sq_abs, add_sq, le_rfl]
  have : x.1 ^ 2 ≤ ‖x‖ ^ 2 := by grw [← norm_fst_le x]; simp
  grw [sqNorm, Finset.sum_le_sum fun i _ => k i]
  simp [sqNorm, principalPosition, Finset.sum_add_distrib]; linarith

def moreau (M : ℝ) (φ : Posn → ℝ) (σ : Posn) : ℝ := ⨅ y, φ y + M * sqNorm (σ - y)

section
variable (n : ∀ σ, 0 ≤ φ σ) (p : 0 ≤ M)
include p

theorem le_moreau (h : ∀ y, c ≤ φ y + M * dist σ y ^ 2) : c ≤ moreau M φ σ := le_ciInf fun y => by grw [h y, dist_eq_norm, le_sqNorm]

include n

theorem moreau_nonneg (σ) : 0 ≤ moreau M φ σ := le_moreau p fun y => add_nonneg (n y) (by positivity)

theorem moreau_le_add (σ y) : moreau M φ σ ≤ φ y + M * sqNorm (σ - y) :=
  ciInf_le ⟨0, forall_mem_range.2 fun y => add_nonneg (n y) (mul_nonneg p (sqNorm_nonneg _))⟩ y

theorem moreau_le (σ) : moreau M φ σ ≤ φ σ := by simpa using moreau_le_add n p σ σ

theorem semiconcave_moreau : Semiconcave ((datum.d + 1) * M) (moreau M φ) := .of_touch fun σ => by
  obtain rfl | q := p.eq_or_lt
  · exact ⟨_, .const (moreau 0 φ σ) (by simp), fun _ => by simp [moreau], le_rfl⟩
  let S := {z : Posn × ℝ | 0 ≤ z.2 ∧ ∀ x, moreau M φ x ≤ z.2 + M * sqNorm (x - z.1)}
  let f (z : Posn × ℝ) := z.2 + M * sqNorm (σ - z.1)
  have m (y) : (y, φ y) ∈ S := ⟨n y, (moreau_le_add n p · y)⟩
  have c : IsClosed S := (isClosed_le continuous_const continuous_snd).and (by rw [ofPred_forall]; exact isClosed_iInter fun _ => isClosed_le (by fun_prop) (by fun_prop))
  obtain ⟨z, s, l⟩ := ContinuousOn.exists_isMinOn' (f := f) (by fun_prop) c (m σ) (eventually_inf_principal.2 <| by
    filter_upwards [((isCompact_closedBall σ √(φ σ / M)).prod (isCompact_Icc (a := 0) (b := φ σ))).compl_mem_cocompact] with z k s
    refine le_of_not_ge fun l => k ?_
    simp only [f, sub_self, sqNorm_zero] at l
    grw [← le_sqNorm, ← dist_eq_norm'] at l
    exact ⟨Real.le_sqrt_of_sq_le ((le_div_iff₀' q).2 (by linarith [s.1])), s.1, by nlinarith [sq_nonneg (dist z.1 σ)]⟩)
  exact ⟨_, ((Semiconcave.const z.2 le_rfl).add ((semiconcave_sqNorm.shift z.1).smul p)).mono (by linarith), s.2, le_ciInf fun y => l (m y)⟩

end

variable {U V : Set Posn}

def rampOn (d : ℝ) (U : Set Posn) : Posn → ℝ := moreau (d⁻¹ ^ 2) (U.indicator 1)

private theorem ind (U : Set Posn) (σ) : (0 : ℝ) ≤ U.indicator 1 σ := indicator_nonneg (fun _ _ => zero_le_one) σ

theorem rampOn_nonneg (σ) : 0 ≤ rampOn d U σ := moreau_nonneg (ind U) (sq_nonneg _) σ
theorem rampOn_le (σ) : rampOn d U σ ≤ U.indicator 1 σ := moreau_le (ind U) (sq_nonneg _) σ
theorem rampOn_le_one (σ) : rampOn d U σ ≤ 1 := (rampOn_le σ).trans (indicator_le_self' (fun _ _ => zero_le_one) σ)
theorem rampOn_eq_zero (m : σ ∉ U) : rampOn d U σ = 0 := ((rampOn_le σ).trans_eq (indicator_of_notMem m _)).antisymm (rampOn_nonneg σ)

theorem rampOn_le_rampOn (p : 0 < d) (s : ball σ d ∩ U ⊆ V) : rampOn d U σ ≤ rampOn d V σ := le_ciInf fun y => by
  by_cases m : y ∈ ball σ d
  · exact (moreau_le_add (ind U) (sq_nonneg _) σ y).trans (add_le_add_left (indicator_apply_le' (fun u => by simp [s ⟨m, u⟩]) fun _ => ind V y) _)
  · grw [rampOn_le_one, ← ind, ← le_sqNorm, ← dist_eq_norm', ← show d ≤ dist y σ from not_lt.1 m]; simp [p.ne']

theorem rampOn_mono (p : 0 < d) : Monotone (rampOn d) := fun _ _ s _ => rampOn_le_rampOn p (inter_subset_right.trans s)

theorem rampOn_eq_one (p : 0 < d) (s : ball σ d ⊆ U) : rampOn d U σ = 1 := (rampOn_le_one σ).antisymm <|
  (le_moreau (sq_nonneg _) fun _ => by simp only [indicator_univ, Pi.one_apply]; bound).trans (rampOn_le_rampOn (U := univ) p (by simpa))

theorem mem_of_rampOn_ne (p : 0 < d) (s : U ⊆ V) (n : rampOn d U σ ≠ rampOn d V σ) : ∃ y ∈ V \ U, dist σ y < d := by_contra fun h =>
  n ((rampOn_mono p s σ).antisymm (rampOn_le_rampOn p fun y m => by_contra fun u => h ⟨y, ⟨m.2, u⟩, mem_ball'.1 m.1⟩))

theorem semiconcave_rampOn (d U) : Semiconcave ((datum.d + 1) * d⁻¹ ^ 2) (rampOn d U) := semiconcave_moreau (ind U) (sq_nonneg _)

@[fun_prop] theorem continuous_rampOn : Continuous (rampOn d U) := (semiconcave_rampOn d U).continuous rampOn_nonneg

def plateauOn (U : Set Posn) (d : ℝ) : Posn → ℝ := rampOn d (thickening d U)

theorem plateauOn_nonneg (σ) : 0 ≤ plateauOn U d σ := rampOn_nonneg σ
theorem plateauOn_le_one (σ) : plateauOn U d σ ≤ 1 := rampOn_le_one σ
theorem plateauOn_eq_one (p : 0 < d) (m : σ ∈ U) : plateauOn U d σ = 1 := rampOn_eq_one p (ball_subset_thickening m d)
theorem plateauOn_closure : plateauOn (closure U) d = plateauOn U d := by simp [plateauOn]
theorem mem_of_plateauOn (n : plateauOn U d σ ≠ 0) : ∃ y ∈ U, dist σ y < d := mem_thickening_iff.1 (not_imp_comm.1 rampOn_eq_zero n)
@[fun_prop] theorem continuous_plateauOn : Continuous (plateauOn U d) := continuous_rampOn

theorem gentle_plateauOn (l : ∀ σ ∈ U, |σ.1| + d ≤ R) : Gentle R ((datum.d + 1) * d⁻¹ ^ 2) (plateauOn U d) := by
  refine ⟨plateauOn_nonneg, fun {σ} n => ?_, semiconcave_rampOn d _⟩
  obtain ⟨y, m, k⟩ := mem_of_plateauOn n
  have : |σ.1 - y.1| < d := (le_max_left ..).trans_lt k
  have := l y m; grind

theorem strip_le_plateauOn (p : 0 < d) : strip ξ ℓ 1 ≤ plateauOn (boxAt ξ ℓ) d :=
  indicator_le' (fun _ m => (plateauOn_eq_one p m).ge) fun σ _ => plateauOn_nonneg σ

theorem plateauOn_le_strip (l : d ≤ 4⁻¹) : plateauOn (boxAt ξ ℓ) d ≤ strip (ξ - (d, 0)) (volOf (sideOf ℓ + 2 * d)) 1 :=
  fun σ => (rampOn_le σ).trans (indicator_le_indicator_of_subset (thickening_boxAt l) zero_le_one σ)

theorem exists_plateau_box : ∃ C > 0, ∀ (ξ : Posn) {ℓ γ : ℝ}, 0 < ℓ → ℓ ≤ 1 → 0 < γ → γ ≤ 1 → ∃ ψ, Gentle (|ξ.1| + 2 * sideOf ℓ) (C / (γ * ℓ) ^ 2) ψ ∧
    (∀ σ ∈ closure (boxAt ξ ℓ), ψ σ = 1) ∧ (∀ σ, ψ σ ≤ 1) ∧ (∀ σ, ψ σ ≠ 0 → dist σ ξ < 2 * sideOf ℓ) ∧ mass ψ ≤ (1 + γ) * ℓ := by
  have pow (n : ℕ) {x : ℝ} (p : 0 ≤ x) (l : x ≤ 1) : (1 + x) ^ n ≤ 1 + (2 ^ n - 1) * x := by
    induction n with
    | zero => simp
    | succ n k => grw [pow_succ, k, pow_succ]; nlinarith [mul_nonneg p (sub_nonneg.2 (one_le_pow₀ (n := n) (one_le_two (α := ℝ))))]
  refine ⟨(datum.d + 1) * (2 * 2 ^ boxDim) ^ 2, by positivity, fun ξ ℓ γ p one g l => ?_⟩
  have s := sideOf_pos p
  have half : γ / 2 ^ boxDim ≤ 1 / 2 := by gcongr; exact le_self_pow₀ one_le_two (by simp)
  have x : γ / 2 ^ boxDim ≤ 1 := by linarith
  let d := γ / 2 ^ boxDim * sideOf ℓ / 2
  have q : 0 < d := by positivity
  have le : d ≤ sideOf ℓ := by unfold d; nlinarith
  have k := gentle_plateauOn (U := boxAt ξ ℓ) (d := d) (R := |ξ.1| + 2 * sideOf ℓ) fun σ m => by obtain ⟨⟨_, _⟩, -⟩ := m; clear_value d; grind
  refine ⟨_, k.mono ?_, fun σ m => plateauOn_closure ▸ plateauOn_eq_one q m, plateauOn_le_one, fun σ n => ?_, ?_⟩
  · unfold d; grw [← le_sideOf]; exact le_of_eq (by field_simp)
  · obtain ⟨y, m, k⟩ := mem_of_plateauOn n; linarith [dist_triangle σ y ξ, dist_lt_of_mem_boxAt m]
  · grw [mass_mono k.profile (profile_strip zero_le_one) (plateauOn_le_strip (by unfold d; grw [half, sideOf_le_one one]; norm_num)), mass_strip (volOf_nonneg (by positivity)), mul_one,
      show sideOf ℓ + 2 * d = (1 + γ / 2 ^ boxDim) * sideOf ℓ by unfold d; ring, volOf_mul_le s.le (by bound), volOf_sideOf p.le, pow _ (by positivity) x,
      sub_le_self _ zero_le_one, mul_div_cancel₀ _ (by positivity)]

theorem Gentle.abs_sub_le (h : Gentle R M φ) (x y) : |φ x - φ y| ≤ ((2 * |R| + 2) ^ 2 + 2) * M * dist x y := by
  suffices k : ∀ x y, φ x - φ y ≤ ((2 * |R| + 2) ^ 2 + 2) * M * dist x y from abs_sub_le_iff.2 ⟨k x y, dist_comm x y ▸ k y x⟩
  intro x y
  have p := h.zero_le
  have := mul_nonneg p (dist_nonneg (x := x) (y := y))
  obtain l | l := lt_or_ge (dist x y) 4⁻¹
  · nlinarith [h.3.le_add h.1 x y (Posn.cls_eq l), mul_le_mul_of_nonneg_right (h.le y) (dist_nonneg (x := x) (y := y))]
  · linarith [h.le_sq x, h.1 y, mul_le_mul_of_nonneg_left l ((h.1 x).trans (h.le x))]

theorem Gentle.mul (h : Gentle R M φ) (k : Gentle R' M' ψ) : Gentle R (((2 * |R| + 2) ^ 2 + 3) * ((2 * |R'| + 2) ^ 2 + 3) * M' * M) (φ * ψ) := by
  refine ⟨fun σ => mul_nonneg (h.1 σ) (k.1 σ), fun n => h.2 (left_ne_zero_of_mul n), fun y => ?_⟩
  obtain ⟨s, a⟩ := h.3 y; obtain ⟨t, b⟩ := k.3 y
  refine ⟨ψ y • s + φ y • t, fun x => ?_⟩
  have := h.zero_le; have := k.zero_le; have := h.1 y; have := k.1 y
  have l : dist (y + principalPosition x) y ≤ ‖x‖ := (dist_self_add_left ..).trans_le <| max_le_max le_rfl <| max_le
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => QuotientAddGroup.norm_mk_le_norm.trans (norm_le_pi_norm x.2 i)) (norm_zero.trans_le (norm_nonneg _))
  have c := le_abs_self ((φ (y + principalPosition x) - φ y) * (ψ (y + principalPosition x) - ψ y))
  grw [abs_mul, h.abs_sub_le, k.abs_sub_le, l, l] at c
  have z : 0 ≤ 5 * M * M' * ‖x‖ ^ 2 := by positivity
  simp only [Pi.mul_apply, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  linear_combination ψ y * a x + φ y * b x + c + M * ‖x‖ ^ 2 * k.le y + M' * ‖x‖ ^ 2 * h.le y + z

theorem exists_gentle_mul {f : ℝ → ℝ} (d : ContDiff ℝ 2 f) (n : ∀ σ, 0 ≤ f σ) (R) : ∃ C ≥ 0, ∀ {M φ}, Gentle R M φ → Gentle R (C * M) fun σ => f σ.1 * φ σ := by
  let ρ : ContDiffBump (0 : ℝ) := ⟨|R| + 1, |R| + 2, by positivity, by simp⟩
  obtain ⟨C, g⟩ := exists_gentle (R := ρ.rOut) (ρ.contDiff.mul d) (fun _ => mul_nonneg ρ.nonneg (n _))
    fun σ n => le_of_not_ge fun l => left_ne_zero_of_mul n (ρ.zero_of_le_dist (by simpa))
  have := g.zero_le
  refine ⟨((2 * |R| + 2) ^ 2 + 3) * ((2 * |ρ.rOut| + 2) ^ 2 + 3) * C, by positivity, fun {M φ} h => ?_⟩
  convert h.mul g with σ
  by_cases z : φ σ = 0
  exacts [by simp [z], by simp [ρ.one_of_mem_closedBall (x := σ.1) (by have := h.near z; simp [ρ]; grind), mul_comm]]

theorem Gentle.exists_adj (h : Gentle R M φ) : ∃ M, Gentle R M (adj φ) :=
  (exists_gentle_mul contDiff_neg.exp (fun _ => (Real.exp_pos _).le) R).elim fun _ k => ⟨_, k.2 h.neg⟩

theorem Profile.exists_gentle_le (p : Profile φ) (c : Continuous φ) {ε : ℝ} (e : 0 < ε) : ∃ ψ R M, Gentle R M ψ ∧ ψ ≤ φ ∧ ∀ σ, φ σ - ε ≤ ψ σ := by
  obtain ⟨δ, pos, u⟩ := uniformContinuous_iff.1 (p.compact.uniformContinuous_of_continuous c) ε e
  obtain ⟨B, b⟩ := c.bounded_above_of_compact_support p.compact
  obtain ⟨R, r⟩ := p.compact.isCompact.isBounded.exists_norm_le
  have n := (norm_nonneg _).trans (b 0)
  have m : 0 ≤ B / δ ^ 2 := by positivity
  refine ⟨_, R, _, ⟨moreau_nonneg p.1 m, fun {σ} z => σ.abs_fst_le.trans (r σ (subset_tsupport _ ?_)), semiconcave_moreau p.1 m⟩, moreau_le p.1 m,
    fun σ => le_moreau m fun y => ?_⟩
  · exact (((moreau_nonneg p.1 m σ).lt_of_ne' z).trans_le (moreau_le p.1 m σ)).ne'
  obtain l | l := lt_or_ge (dist σ y) δ
  · exact le_add_of_le_of_nonneg (by linarith [lt_of_abs_lt (u l)]) (by positivity)
  · grw [← l, div_mul_cancel₀ _ (by positivity)]; linarith [le_of_abs_le (b σ), p.1 y]

end RankTwoForms.Square
