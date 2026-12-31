import Gln.GaussianModel.Ramanujan.Labels.Tests
import Gln.GaussianModel.Ramanujan.Gaussian.Defs
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Pi

noncomputable section

namespace RamanujanBound.Labels.Digits
open GaussianFoundations GaussianFoundations.Galois Gauss MeasureTheory ProbabilityTheory Set Real

variable {L : Lin} [Ranked L] {T : Type} [MeasurableSpace T] {u : Label L T} {ψ ψ' : Density L} {φ φ' : T → ℝ}

theorem integrable_rk (ψ : Density L) : IntegrableOn (fun t => rk (ψ.step t)) (Ioi 0) :=
  Integrable.of_integral_ne_zero (by simp [ψ.total])

theorem integrable_inf (ψ : Density L) {Z : ℝ → L.Sub Unit} (h : Antitone Z) : IntegrableOn (fun t => rk (ψ.step t ⊓ Z t)) (Ioi 0) :=
  (integrable_rk ψ).mono' (Antitone.measurable fun _ _ l => rk_mono (inf_le_inf (ψ.antitone l) (h l))).aestronglyMeasurable
    (.of_forall fun t => by rw [norm_of_nonneg (rk_nonneg _)]; exact rk_mono inf_le_left)

theorem dist_eq_sub (a b : L.Sub Unit) : dist a b = rk a + rk b - 2 * rk (a ⊓ b) := by linarith [dist_eq_rk a b, rk_sup_add_inf a b]

theorem integrable_dist (ψ ψ' : Density L) : IntegrableOn (fun t => dist (ψ.step t) (ψ'.step t)) (Ioi 0) := by
  simp only [dist_eq_sub]
  exact ((integrable_rk ψ).add (integrable_rk ψ')).sub ((integrable_inf ψ ψ'.antitone).const_mul 2)

theorem distance_eq (ψ ψ' : Density L) : ψ.distance ψ' = 2 - 2 * ∫ t in Ioi 0, rk (ψ.step t ⊓ ψ'.step t) := by
  simp only [Density.distance, dist_eq_sub]
  rw [integral_sub ?_ ((integrable_inf ψ ψ'.antitone).const_mul 2), integral_add (integrable_rk ψ) (integrable_rk ψ'), ψ.total, ψ'.total,
    integral_const_mul, one_add_one_eq_two]
  exact (integrable_rk ψ).add (integrable_rk ψ')

theorem distance_comm (ψ ψ' : Density L) : ψ.distance ψ' = ψ'.distance ψ := by simp only [Density.distance, dist_comm]

@[simp] theorem distance_self (ψ : Density L) : ψ.distance ψ = 0 := by simp [Density.distance]

theorem distance_trans {χ : Density L} {a b : ℝ} (h : ψ.distance χ ≤ a) (h' : χ.distance ψ' ≤ b) : ψ.distance ψ' ≤ a + b := by
  refine le_trans ?_ (add_le_add h h')
  simp only [Density.distance, ← integral_add (integrable_dist _ _) (integrable_dist _ _)]
  exact integral_mono (integrable_dist _ _) ((integrable_dist _ _).add (integrable_dist _ _)) fun t => dist_triangle ..

structure Weighs (u : Label L T) (ψ : Density L) (φ : T → ℝ) : Prop where
  measurable : Measurable φ
  integrable : Integrable φ u.law
  nonneg (x) : 0 ≤ φ x
  step (t) : ψ.step t = u {x | t ≤ φ x}

theorem integral_rk (m : Measurable φ) (i : Integrable φ u.law) (p : ∀ x, 0 ≤ φ x) : ∫ t in Ioi 0, rk (u {x | t ≤ φ x}) = ∫ x, φ x ∂u.law := by
  simp only [i.integral_eq_integral_meas_le (.of_forall p), u.rk_eq (measurableSet_le measurable_const m)]

theorem Weighs.total (h : Weighs u ψ φ) : ∫ x, φ x ∂u.law = 1 := by
  simp only [← integral_rk h.1 h.2 h.3, ← h.step, ψ.total]

theorem Weighs.mass (h : Weighs u ψ φ) {V : Set T} (m : MeasurableSet V) : ψ.mass (u V) = ∫ x in V, φ x ∂u.law := by
  have k (t) : MeasurableSet {x | t ≤ φ x} := measurableSet_le measurable_const h.1
  simp only [Density.mass, h.step, h.2.restrict.integral_eq_integral_meas_le (.of_forall h.3), ← u.inter (k _) m, u.rk_eq ((k _).inter m),
    measureReal_restrict_apply' m]

theorem Weighs.distance (h : Weighs u ψ φ) (h' : Weighs u ψ' φ') : ψ.distance ψ' = 2 - 2 * ∫ x, min (φ x) (φ' x) ∂u.law := by
  rw [distance_eq, ← integral_rk (h.1.min h'.1) (h.2.inf h'.2) fun x => le_min (h.3 x) (h'.3 x)]
  simp only [h.step, h'.step, le_min_iff, ← u.inter (measurableSet_le measurable_const h.1) (measurableSet_le measurable_const h'.1)]
  rfl

def flat : Density L where
  step t := if t ≤ 1 then ⊤ else ⊥
  antitone s t l := by
    by_cases h : t ≤ 1
    · simp [l.trans h]
    · simp [h]
  total := by
    have (t : ℝ) : rk (if t ≤ 1 then ⊤ else ⊥ : L.Sub Unit) = (Iic 1).indicator 1 t := by by_cases h : t ≤ 1 <;> simp [h]
    simp [this, Iic_inter_Ioi]

def expStep (y : GaussianFoundations.Flag (L.Sub Unit)) (b t : ℝ) : L.Sub Unit := if 0 < t then y (log (t * ∫ x, exp (b * x) ∂y.law) / b) else ⊤

open Classical in
def expState (y : GaussianFoundations.Flag (L.Sub Unit)) (b : ℝ) : Density L :=
  if h : Antitone (expStep y b) ∧ ∫ t in Ioi 0, rk (expStep y b t) = 1 then ⟨_, h.1, h.2⟩ else flat

variable {y z : GaussianFoundations.Flag (L.Sub Unit)} {f g : T → ℝ} {b : ℝ}

theorem expState_in {P : Class L} (h : y.In (P ·)) (b t) : P ((expState y b).step t) := by
  unfold expState; split_ifs
  · simp only [expStep]; split_ifs; exacts [h _, P.top]
  · simp only [flat]; split_ifs; exacts [P.top, P.bot]

theorem weighs_exp (h : HasWeight u y f) (pos : 0 < b) {k : ℝ} (e : ∫ x, exp (b * f x) ∂u.law = exp k) :
    Weighs u (expState y b) fun x => exp (b * f x - k) := by
  have m := h.measurable
  have law : y.law = u.law.map f := y.law_eq fun t => by
    rw [map_measureReal_apply m measurableSet_Ici, h.step, u.rk_eq (measurableSet_le measurable_const m)]; rfl
  have s (t) : expStep y b t = u {x | t ≤ exp (b * f x - k)} := by
    rw [expStep, law, integral_map m.aemeasurable (by fun_prop), e]
    split_ifs with p
    · simp only [h.step, div_le_iff₀' pos, log_le_iff_le_exp (mul_pos p (exp_pos k)), exp_sub, le_div_iff₀ (exp_pos k)]
    · simp [(not_lt.1 p).trans (exp_nonneg _)]
  have i : Integrable (fun x => exp (b * f x - k)) u.law := .of_integral_ne_zero (by simp [exp_sub, integral_div, e])
  rw [expState, dite_eq_left]
  · exact ⟨by fun_prop, i, fun _ => exp_nonneg _, s⟩
  refine ⟨fun _ _ l => ?_, ?_⟩ <;> simp only [s]
  · exact u.mono (measurableSet_le measurable_const (by fun_prop)) fun _ => l.trans
  · rw [integral_rk (by fun_prop) i fun _ => exp_nonneg _]; simp [exp_sub, integral_div, e]

theorem hasWeight_zero : HasWeight u 0 fun _ => 0 := ⟨measurable_const, fun t => by by_cases h : t ≤ 0 <;> simp [h, Flag.zero_apply]⟩

theorem hasWeight_add [Complete L] (h : HasWeight u y f) (h' : HasWeight u z g) : HasWeight u (y + z) fun x => f x + g x := by
  have k {f : T → ℝ} (m : Measurable f) (t) : MeasurableSet {x | t ≤ f x} := measurableSet_le measurable_const m
  refine ⟨h.1.add h'.1, fun t => (eq_of_le_of_rk_le (Flag.le_glb fun a => ?_) ?_).symm⟩
  · rw [h.step, h'.step, ← u.union (k h.1 _) (k h'.1 _)]
    exact u.mono ((k h.1 _).union (k h'.1 _)) fun x (l : t ≤ _) => (le_or_gt (a : ℝ) (f x)).imp id fun _ => show _ ≤ g x by linarith
  · rw [← Flag.joint_real_le_add_eq_rk_glb, Flag.joint_eq_map y z (P := u.law) (h.1.prodMk h'.1), map_measureReal_apply (h.1.prodMk h'.1)]
    · exact (u.rk_eq (k (h.1.add h'.1) t)).ge
    · exact measurableSet_le measurable_const (by fun_prop)
    · intro s t; rw [h.step, h'.step, ← u.inter (k h.1 _) (k h'.1 _), u.rk_eq ((k h.1 _).inter (k h'.1 _))]; rfl

variable {E : Type} [Fintype E] {v : E → ℝ}

def form (v c : E → ℝ) : ℝ := ∑ e, c e ^ 2 * v e

def tilt (v c g : E → ℝ) : ℝ := exp (c ⬝ᵥ g - form v c / 2)

theorem integral_exp_dot (p : ∀ e, 0 ≤ v e) (c : E → ℝ) : ∫ g, exp (c ⬝ᵥ g) ∂normal v = exp (form v c / 2) := by
  simp only [dotProduct, form, Finset.sum_div, exp_sum, normal]
  rw [integral_fintype_prod_eq_prod fun e x => exp (c e * x)]
  refine Finset.prod_congr rfl fun e _ => (congrFun mgf_fun_id_gaussianReal (c e)).trans ?_
  simp [p e, mul_comm]

theorem integral_exp_sub (p : ∀ e, 0 ≤ v e) (c : E → ℝ) (k : ℝ) : ∫ g, exp (c ⬝ᵥ g - k) ∂normal v = exp (form v c / 2 - k) := by
  simp only [exp_sub, integral_div, integral_exp_dot p]

theorem integrable_exp_sub (p : ∀ e, 0 ≤ v e) (c : E → ℝ) (k : ℝ) : Integrable (fun g => exp (c ⬝ᵥ g - k)) (normal v) :=
  .of_integral_ne_zero (by simp [integral_exp_sub p])

variable {u : Label L (E → ℝ)} {c c' : E → ℝ}

theorem weighs_tilt (p : ∀ e, 0 ≤ v e) (law : u.law = normal v) (h : HasWeight u y (c ⬝ᵥ ·)) (pos : 0 < b) :
    Weighs u (expState y b) (tilt v (b • c)) := by
  unfold tilt
  simpa using weighs_exp h pos (k := form v (b • c) / 2) (by simpa [law] using integral_exp_dot p (b • c))

theorem distance_tilt (p : ∀ e, 0 ≤ v e) (law : u.law = normal v) (h : Weighs u ψ (tilt v c)) (h' : Weighs u ψ' (tilt v c')) :
    ψ.distance ψ' ≤ √(form v (c' - c)) := by
  refine le_of_forall_gt_imp_ge_of_dense fun l lt => ?_
  have pos := (sqrt_nonneg _).trans_lt lt
  rw [sqrt_lt' pos] at lt
  set d : E → ℝ := (2⁻¹ : ℝ) • (c + c')
  set k := (form v c + form v c') / 4
  have e : form v d / 2 - k = -(form v (c' - c) / 8) := by
    simp only [k, form, Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun e _ => by simp [d]; ring
  have key (g) : (l - 2 - l ^ 2 / 4) * (tilt v c g + tilt v c' g) + 4 * exp (d ⬝ᵥ g - k) ≤ 2 * l * min (tilt v c g) (tilt v c' g) := by
    have sq (c) : tilt v c g = exp ((c ⬝ᵥ g - form v c / 2) / 2) ^ 2 := by rw [pow_two, ← exp_add, add_halves, tilt]
    have : exp (d ⬝ᵥ g - k) = exp ((c ⬝ᵥ g - form v c / 2) / 2) * exp ((c' ⬝ᵥ g - form v c' / 2) / 2) := by
      rw [← exp_add]; simp [d, k]; ring
    rw [this, sq, sq]
    generalize exp ((c ⬝ᵥ g - form v c / 2) / 2) = a, exp ((c' ⬝ᵥ g - form v c' / 2) / 2) = b
    rcases min_choice (a ^ 2) (b ^ 2) with e | e <;> rw [e]
    · nlinarith [sq_nonneg (4 * (a - b) + l * (a + b)), sq_nonneg (l * (a - b))]
    · nlinarith [sq_nonneg (4 * (a - b) - l * (a + b)), sq_nonneg (l * (a - b))]
  have i : Integrable (fun g => (l - 2 - l ^ 2 / 4) * (tilt v c g + tilt v c' g)) u.law := (h.2.add h'.2).const_mul _
  have j : Integrable (fun g => 4 * exp (d ⬝ᵥ g - k)) u.law := law ▸ (integrable_exp_sub p d k).const_mul 4
  have := integral_mono (i.add j) ((h.2.inf h'.2).const_mul (2 * l)) key
  simp only [Pi.add_apply, Pi.inf_apply, integral_add i j, integral_const_mul, integral_add h.2 h'.2, h.total, h'.total] at this
  rw [h.distance h']
  rw [law] at this ⊢
  rw [integral_exp_sub p, e] at this
  exact le_of_mul_le_mul_left (by linarith [add_one_le_exp (-(form v (c' - c) / 8))]) pos

end RamanujanBound.Labels.Digits
