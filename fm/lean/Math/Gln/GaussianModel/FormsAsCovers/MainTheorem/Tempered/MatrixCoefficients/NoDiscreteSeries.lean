import Gln.GaussianModel.FormsAsCovers.MainTheorem.Tempered.MatrixCoefficients.BigCell
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Tempered.MatrixCoefficients.Basic

noncomputable section

namespace FormsAsCovers.Summit.Tempered.Coef

open Infinity Filter Topology Set Real MeasureTheory
open Newton (invertibles wirtingerDeriv tw)
open Capelli (Mat Weights leftFunDerivation traceless less_apply)
open Complex (I)
open Matrix (of)
open scoped ComplexConjugate

variable {n N : ℕ} {κ ι : Type} {r r' d : ℝ} {F G : κ → Weights 2} {f : Weights 2} {g v : Mat 2}

@[simp] theorem weights_neg (f : Weights n) (g) : (-f) g = -f g := rfl

theorem has_comp (f : Weights n) {γ γ' : ℂ → Mat n} (m : ∀ s, γ s ∈ invertibles n) (d : ∀ s a b, HasDerivAt (γ · a b) (γ' s a b) s) :
    Has (fun s => f (γ s)) (fun s => wirtingerDeriv false f (γ s) (γ' s)) fun s => wirtingerDeriv true f (γ s) (γ' s) := fun s v =>
  ((f.diff (m s)).hasFDerivAt.comp_hasDerivAt_of_eq (f := fun t : ℝ => γ (s + t * v)) (f' := v • γ' s) 0
    (hasDerivAt_pi.2 fun a => hasDerivAt_pi.2 fun b => by simpa using has_of_deriv (d · a b) s v) (by simp)).congr_deriv
      (by simp only [Newton.fderiv_eq_wirtinger_add, Newton.wirtinger_smul_right]; rfl)

theorem wirtinger_left_traceless_fin_two (m : g ∈ invertibles 2) (a b c) (eq : of v = !![a, b; c, -a] * of g) (e f) :
    wirtingerDeriv e (f : Weights 2) g v = 2 * tw e a * leftFunDerivation e 0 0 f g + tw e b * leftFunDerivation e 0 1 f g + tw e c * leftFunDerivation e 1 0 f g := by
  simp [wirtinger_left_eq_sum m e f _ eq, leftFunDerivation, traceless, less_apply]; ring

theorem wirtinger_right_traceless_fin_two (m : g ∈ invertibles 2) (a b c) (eq : of v = of g * !![a, b; c, -a]) (e f) :
    wirtingerDeriv e (f : Weights 2) g v = 2 * tw e a * rightF e 0 0 f g + tw e b * rightF e 1 0 f g + tw e c * rightF e 0 1 f g := by
  simp [wirtinger_right_eq_sum m e f _ eq, rightF, traceless, less_apply]; ring

theorem traceless_two {A : Type*} [Ring A] [Algebra ℂ A] (L : Fin 2 → Fin 2 → A) : traceless L 1 1 = -traceless L 0 0 := by simp [traceless, less_apply]; module

def Decays (r : ℝ) : ℕ → (κ → Weights 2) → Prop
  | 0, F => ∃ C ≥ 0, ∀ i g, (of g).det = 1 → ‖F i g‖ ≤ C * (1 + ‖g‖) ^ (2 * r)
  | N + 1, F => Decays r N F ∧ ∀ e a b, Decays r N (fun i => leftFunDerivation e a b (F i)) ∧ Decays r N fun i => rightF e a b (F i)

namespace Decays

theorem mono {M} (h : Decays r N F) (le : M ≤ N := by omega) : Decays r M F := by induction le with | refl => exact h | step _ i => exact i h.1

theorem sum [Fintype ι] {F : ι → κ → Weights 2} (h : ∀ a, Decays r N (F a)) {c : ι → κ → ℂ} {B} (p : 0 ≤ B) (le : ∀ a i, ‖c a i‖ ≤ B) :
    Decays r N fun i => ∑ a, c a i • F a i := by
  induction N generalizing F with
  | zero =>
    choose C pC h using h
    exact ⟨∑ a, B * C a, Finset.sum_nonneg fun a _ => mul_nonneg p (pC a), fun i g m => by
      simp only [Weights.sum_apply, Finset.sum_mul, mul_assoc]; exact norm_sum_le_of_le _ fun a _ => norm_mul_le_of_le (le a i) (h a i g m)⟩
  | succ N i => exact ⟨i (h · |>.1), fun e a b => by simpa using ⟨i fun x => ((h x).2 e a b).1, i fun x => ((h x).2 e a b).2⟩⟩

theorem norm_le_mul {h k : Matrix (Fin 2) (Fin 2) ℂ} (a : ∀ a b, ‖h a b‖ ≤ 1) (b : ∀ a b, ‖k a b‖ ≤ 1) (e : of v = h * of g * k) : ‖v‖ ≤ 4 * ‖g‖ := by
  simp only [pi_norm_le_iff_of_nonneg (show 0 ≤ 4 * ‖g‖ by positivity)]; intro i j
  rw [show v i j = _ from congr($e i j)]; simp only [Matrix.mul_apply]
  exact (norm_sum_le_of_le _ fun _ _ => norm_mul_le_of_le (norm_sum_le_of_le _ fun _ _ => norm_mul_le_of_le (a ..) (entry_le g ..)) (b ..)).trans_eq (by simp; ring)

theorem translate (h : Decays r N fun _ : Unit => f) (neg : r ≤ 0) {s t : κ → GL (Fin 2) ℂ} (det : ∀ i, (s i).1.det * (t i).1.det = 1)
    (le : ∀ i a b, (‖(s i).1 a b‖ ≤ 1 ∧ ‖(s i)⁻¹.1 a b‖ ≤ 1) ∧ ‖(t i).1 a b‖ ≤ 1 ∧ ‖(t i)⁻¹.1 a b‖ ≤ 1) : Decays r N fun i => Capelli.translate (s i) (t i) f := by
  induction N generalizing f with
  | zero =>
    obtain ⟨C, p, h⟩ := h
    refine ⟨C / 4 ^ (2 * r), by positivity, fun i g m => (h () (of.symm ((s i).1 * of g * (t i).1)) (by simp [m, det])).trans ?_⟩
    have := norm_le_mul (v := g) (g := of.symm ((s i).1 * of g * (t i).1)) (le i · · |>.1.2) (le i · · |>.2.2) (by simp [mul_assoc, -Matrix.coe_units_inv])
    rw [div_mul_eq_mul_div, mul_div_assoc, ← div_rpow (by positivity) (by simp)]
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)) p
  | succ N ih =>
    have small e {x y : ℂ} (a : ‖x‖ ≤ 1) (b : ‖y‖ ≤ 1) : ‖tw e x * tw e y‖ ≤ 1 * 1 := by cases e <;> exact norm_mul_le_of_le (by simpa) (by simpa)
    refine ⟨ih h.1, fun e a b => ?_⟩
    simp only [← Module.End.mul_apply, leftF_mul_translate, rightF_translate, ← Fintype.sum_prod_type']
    simp only [Module.End.mul_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
    exact ⟨sum (fun _ => ih (h.2 ..).1) (by simp) fun _ i => small e (le i ..).1.1 (le i ..).1.2, sum (fun _ => ih (h.2 ..).2) (by simp) fun _ i => small e (le i ..).2.1 (le i ..).2.2⟩

end Decays

theorem det_cell (s z) : (of (cell s z)).det = 1 := by simp [cell, Complex.exp_neg]; field_simp; ring

theorem cell_mem (s z) : cell s z ∈ invertibles 2 := (det_cell s z).trans_ne one_ne_zero

def onCell (f : Weights 2) (s : ℂ) (z : ℂ × ℂ) : ℂ := s.exp * conj s.exp * f (cell s z)

def step (e : Bool) (y : ℂ) : Module.End ℂ (Weights 2) := 1 + (2 : ℂ) • rightF e 0 0 + (2 * tw e y) • rightF e 1 0

theorem has_onCell (f z) : Has (onCell f · z) (onCell (step false z.2 f) · z) (onCell (step true z.2 f) · z) := by
  have e := has_of_deriv Complex.hasDerivAt_exp
  refine ((e.mul e.star).mul (has_comp f (γ' := fun s => of.symm (of (cell s z) * !![1, 2 * z.2; 0, -1])) (cell_mem · z) fun s => ?_)).congr fun s => ?_
  · have e := Complex.hasDerivAt_exp s
    simp only [Fin.forall_fin_two]
    refine ⟨⟨(e.mul_const _).congr_deriv ?_, (((e.mul_const _).mul_const _).sub (hasDerivAt_neg' s).cexp).congr_deriv ?_⟩, e.congr_deriv ?_, (e.mul_const _).congr_deriv ?_⟩ <;>
      simp [cell] <;> ring
  simp [wirtinger_right_traceless_fin_two (cell_mem s z) 1 (2 * z.2) 0 (of.apply_symm_apply _), onCell, step, map_ofNat]; constructor <;> ring

theorem has_slides (f s z) : Has (fun t => onCell f s (z + t • (1, 0))) (fun t => onCell (leftFunDerivation false 0 1 f) s (z + t • (1, 0))) (fun t => onCell (leftFunDerivation true 0 1 f) s (z + t • (1, 0))) ∧
    Has (fun t => onCell f s (z + t • (0, 1))) (fun t => onCell (rightF false 1 0 f) s (z + t • (0, 1))) fun t => onCell (rightF true 1 0 f) s (z + t • (0, 1)) := by
  have key (w : ℂ × ℂ) (v : Mat 2) (e : ∀ t : ℂ, ∀ a b, cell s (z + t • w) a b = cell s z a b + t * v a b) :=
    (has_of_deriv (hasDerivAt_const · (s.exp * conj s.exp))).mul (has_comp f (γ' := fun _ => v) (fun t : ℂ => cell_mem s (z + t • w)) fun t a b => by
      simpa [e] using (hasDerivAt_id t).mul_const (v a b))
  refine ⟨(key (1, 0) ![![s.exp, s.exp * z.2], ![0, 0]] (by intro; simp [cell]; constructor <;> ring)).congr fun t => ?_,
    (key (0, 1) ![![0, s.exp * z.1], ![0, s.exp]] (by intro; simp [cell]; constructor <;> ring)).congr fun t => ?_⟩
  · simp only [Pi.add_apply, Pi.mul_apply, wirtinger_left_traceless_fin_two (v := ![![s.exp, s.exp * z.2], ![0, 0]]) (cell_mem s (z + t • (1, 0))) 0 1 0 (by simp [cell])]; simp [onCell]
  · simp only [Pi.add_apply, Pi.mul_apply, wirtinger_right_traceless_fin_two (v := ![![0, s.exp * z.1], ![0, s.exp]]) (cell_mem s (z + t • (0, 1))) 0 1 0 (by simp [cell])]; simp [onCell]

theorem onCell_left (e f s z) : tw e (-2 * s).exp * onCell (leftFunDerivation e 0 1 f) s z =
    2 * tw e z.2 * onCell (rightF e 0 0 f) s z + tw e z.2 ^ 2 * onCell (rightF e 1 0 f) s z - onCell (rightF e 0 1 f) s z := by
  have := (wirtinger_left_traceless_fin_two (cell_mem s z) 0 (-2 * s).exp 0 (of.apply_symm_apply _) e f).symm.trans (wirtinger_right_traceless_fin_two (cell_mem s z) z.2 (z.2 ^ 2) (-1) (by
    ext a b; fin_cases a <;> fin_cases b <;> simp [cell, Complex.exp_neg, two_mul, Complex.exp_add] <;> field_simp <;> ring) e f)
  simp only [map_zero, map_pow, map_neg, map_one, onCell] at this ⊢
  linear_combination s.exp * conj s.exp * this

theorem Decays.onCell_le (h : Decays (-1 - d) 0 fun _ : Unit => f) : ∃ C ≥ 0, ∀ s z, ‖onCell f s z‖ ≤ C * (‖s.exp‖ ^ 2 * (1 + ‖cell s z‖) ^ (-(2 + 2 * d))) :=
  h.imp fun C => .imp_right fun h s z => by grw [onCell, norm_mul, norm_mul, Complex.norm_conj, h () _ (det_cell s z)]; apply le_of_eq; ring_nf

theorem Decays.lights (h : Decays (-1 - d) N fun _ : Unit => f) (p : 0 < d) : LightDerivatives (2 * d) N (onCell f) := by
  induction N generalizing f with
  | zero =>
    obtain ⟨C, pC, le⟩ := h.onCell_le
    exact light_of_le (by positivity) (.mul (by fun_prop) (continuous_iff_continuousAt.2 fun x =>
      (f.smooth (cell_mem x.1 x.2)).continuousAt.comp (f := fun x : ℂ × _ => cell x.1 x.2) (by unfold cell; fun_prop))) pC le
  | succ N i =>
    suffices ∀ e, LightDerivatives (2 * d) N fun s z => onCell (step e z.2 f) s z from ⟨(i h.1).light, _, _, this _, this _, has_onCell f⟩
    intro e
    have pos (y : ℂ) : (1 + ‖y‖ ^ 2 : ℂ) ≠ 0 := by norm_cast; positivity
    have norm (y : ℂ) : ‖tw e y‖ = ‖y‖ := by cases e <;> simp
    have := (Newton.contDiff_tw (k := 0) e).continuous
    have term {f} (h : Decays (-1 - d) N fun _ : Unit => f) (c : ℂ) (a b : ℕ) (α β : ℝ) (neg : α + β ≤ 0) (le : a + b ≤ 2) :=
      (i h).mul (b := fun z => c * (tw e z.2 ^ a * conj (tw e z.2) ^ b / (1 + ‖z.2‖ ^ 2))) (by fun_prop (disch := intro; apply pos)) (K := ‖c‖ * 1) (fun z =>
        norm_mul_le_of_le le_rfl (by
          rw [norm_div, norm_mul, norm_pow, norm_pow, Complex.norm_conj, norm, ← pow_add]; norm_cast
          refine div_le_one_of_le₀ (le_trans ?_ (le_abs_self _)) (abs_nonneg _)
          generalize a + b = k at le; interval_cases k <;> nlinarith)) neg
    convert ((((term h.1 1 0 0 0 0 (by simp) (by simp)).add (term h.1 1 1 1 0 0 (by simp) le_rfl)).add
      ((term (h.2 e 0 0).2 2 0 0 0 0 (by simp) (by simp)).add (term (h.2 e 0 0).2 (-2) 1 1 0 0 (by simp) le_rfl))).add
      ((term (h.2 e 1 0).2 2 1 0 0 0 (by simp) (by simp)).add (term (h.2 e 0 1).2 2 0 1 0 0 (by simp) (by simp)))).add
      (term (h.2 e 0 1).1 2 0 1 (cond e 0 (-2)) (cond e (-2) 0) (by cases e <;> simp) (by simp)) using 1
    ext s z
    simp only [Pi.add_apply, show ((cond e 0 (-2) : ℝ) * s).exp * conj ((cond e (-2) 0 : ℝ) * s).exp = tw e (-2 * s).exp by cases e <;> simp, mul_assoc _ (tw e (-2 * s).exp), onCell_left]
    have ne := pos z.2
    rw [← norm, ← Complex.mul_conj'] at ne ⊢
    simp [onCell, step]; field_simp; ring

theorem step_swap (y f) : step false y (step true y f) = step true y (step false y f) := by
  have (a b c d) (f : Weights 2) := LinearMap.congr_fun (rightF_mixed Bool.false_ne_true a b c d).eq f
  simp only [Module.End.mul_apply] at this
  simp [step, this]; module

variable {c : Bool → ℂ}

def IsEigen (c : Bool → ℂ) (f : Weights 2) : Prop := ∀ e, block (k := 0) (rightF e) 0 f = c e • f

set_option maxHeartbeats 400000 in
theorem Decays.eq_zero (h : Decays (-1 - d) 3 fun _ : Unit => f) (p : 0 < d) (eigen : IsEigen c f) (s z) : f (cell s z) = 0 := by
  have p' : 0 < 2 * d := by positivity
  suffices ∀ ℓ, hat ℓ (onCell f) s = 0 by simpa [onCell] using (h.lights p).light.eq_zero p' this z
  intro ℓ
  have derive {N} {F : ℂ → Weights 2} (l : LightDerivatives (2 * d) (N + 1) fun s z => onCell (F z.2) s z) :
      (∀ e, LightDerivatives (2 * d) N fun s z => onCell (step e z.2 (F z.2)) s z) ∧ Has (hat ℓ fun s z => onCell (F z.2) s z)
        (hat ℓ fun s z => onCell (step false z.2 (F z.2)) s z) (hat ℓ fun s z => onCell (step true z.2 (F z.2)) s z) := by
    obtain ⟨l, A, B, a, b, der⟩ := l
    obtain rfl := funext₂ fun s z => congrFun ((der z).unique (has_onCell (F z.2) z)).1 s
    obtain rfl := funext₂ fun s z => congrFun ((der z).unique (has_onCell (F z.2) z)).2 s
    exact ⟨Bool.rec a b, l.has ℓ p' a.light b.light der⟩
  have light {N f} (h : Decays (-1 - d) N fun _ : Unit => f) := (h.lights p).light
  have bessel e : ∃ k : ℂ, hat ℓ (fun s z => onCell (step e z.2 (step e z.2 f)) s z) = (fun s => 1 - 4 * c e + k * tw e (-2 * s).exp) * hat ℓ (onCell f) := by
    have h' := (h.2 e 1 0).2
    have x := (light h).parts ℓ p' (light (h.2 ..).2) (light (h.2 ..).2) _ (has_slides f · · |>.2)
    have y := (light h').parts ℓ p' (light (h'.2 ..).1) (light (h'.2 ..).1) _ (has_slides _ · · |>.1)
    obtain ⟨a, b, x, y⟩ : ∃ a b, (∀ s, hat ℓ (onCell (rightF e 1 0 f)) s = a * hat ℓ (onCell f) s) ∧
        ∀ s, hat ℓ (onCell (leftFunDerivation e 0 1 (rightF e 1 0 f))) s = b * hat ℓ (onCell (rightF e 1 0 f)) s := by
      cases e; exacts [⟨_, _, (x · |>.1), (y · |>.1)⟩, ⟨_, _, (x · |>.2), (y · |>.2)⟩]
    refine ⟨4 * a * b, funext fun s => .trans (b := (1 - 4 * c e) * hat ℓ (onCell f) s + 4 * tw e (-2 * s).exp * hat ℓ (onCell (leftFunDerivation e 0 1 (rightF e 1 0 f))) s) ?_
      (by rw [y, x]; dsimp; ring)⟩
    simp only [hat, ← integral_const_mul]
    rw [← integral_add (((light h).integrable ℓ p' s).const_mul _) (((light (h'.2 e 0 1).1).integrable ℓ p' s).const_mul _)]
    congr 1; ext z
    have left := onCell_left e (rightF e 1 0 f) s z
    have eig := congrArg (· (cell s z)) (eigen e)
    have comm := congrArg (· f (cell s z)) (isGL_rightF (n := 2) e 0 0 1 0)
    rw [block, show rightF (n := 2) e 1 1 = -rightF e 0 0 from traceless_two _] at eig
    simp [onCell, step] at left eig comm ⊢
    linear_combination -4 * unitaryCharacter₂ ℓ z * (left + s.exp * conj s.exp * (eig + tw e z.2 * comm))
  obtain ⟨l, hJ⟩ := derive (F := fun _ => f) (h.lights p)
  obtain ⟨lA, hA⟩ := derive (F := (step false · f)) (l _)
  obtain ⟨lB, hB⟩ := derive (F := (step true · f)) (l _)
  have hM := (derive (F := fun y => step true y (step false y f)) (lA _)).2
  have x := (derive (F := fun y => step false y (step false y f)) (lA _)).2
  have y := (derive (F := fun y => step true y (step true y f)) (lB _)).2
  choose k bessel using bessel
  simp only [step_swap, bessel] at hA hB hM x y
  have e := has_of_deriv fun s => ((hasDerivAt_id s).const_mul (-2)).cexp
  have affine {f a b} (h : Has f a b) (u v : ℂ) : Has (u + v * f ·) (v * a ·) (v * b ·) := fun s w => (((h s w).const_mul v).const_add u).congr_deriv (by ring)
  rw [(x.unique ((affine e _ _).mul hJ)).2, (y.unique ((affine e.star _ _).mul hJ)).1] at hM
  obtain ⟨⟨C, pC, le⟩, B, fin, int⟩ := And.intro (h.mono (M := 0)).onCell_le (exists_cell p)
  refine eq_zero_of_bessel (C := (.ofReal C * B).toReal) hJ hA hB (hM.congr (by simp)) ((light h).continuous ℓ p') (fun s => by
    simp only [hat, onCell, cell, Complex.exp_neg, Complex.exp_periodic s]) (fun s => (norm_integral_le_lintegral_norm _).trans (ENNReal.toReal_mono (by finiteness) ?_))
    (by simpa using ⟨(light h).tendsto ℓ p', (l _).light.tendsto ℓ p', (l _).light.tendsto ℓ p', (lA _).light.tendsto ℓ p'⟩) s
  grw [← int s, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono fun z => by grw [norm_mul, norm_unitaryCharacter, one_mul, le, ENNReal.ofReal_mul pC]

end FormsAsCovers.Summit.Tempered.Coef
