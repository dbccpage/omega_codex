import Gln.GaussianModel.QuaternionForms.Cone.ExplicitFormula.GammaFactors

noncomputable section
namespace QuaternionForms.Cone.Forms
open Complex Set MeasureTheory Filter GaussianFoundations Zeros LFun Statement
open scoped ContDiff
variable {A : ℝ → ℝ} {F G G₁ a : ℝ → ℂ} {x y z : ℂ} {σ l d : ℝ} {R Q : ℂ → ℂ}

structure Probe (A : ℝ → ℝ) where
  g : ℝ → ℂ
  T : ℝ → ℝ
  integrable : Integrable g
  continuous : Continuous T
  eq (ξ) : (A ξ : ℂ) = ∫ y, g y * exp (-(T y * I) * ξ)
  zero {ξ} : ξ ≤ 0 → A ξ = 0

theorem exists_testDatum (d : ContDiff ℝ ∞ A) (c : HasCompactSupport A) (p : tsupport A ⊆ Ioi 0) : Nonempty (Probe A) := by
  obtain ⟨g, S, W⟩ := Zeta.exists_waves (A := fun ξ => A ξ * Real.exp (-(2 * ξ))) (by fun_prop) c.mul_right
  refine ⟨g, fun y => (S y).im, W.integrable, continuous_im.comp W.path, fun ξ => mul_right_cancel₀ (exp_ne_zero (-(2 * ξ))) ?_,
    fun l => image_eq_zero_of_notMem_tsupport fun m => l.not_gt (p m)⟩
  have := W.eq ξ
  push_cast at this
  rw [this, ← integral_mul_const]; congr 1; ext y
  conv_lhs => rw [← re_add_im (S y), W.re]
  rw [mul_assoc, ← exp_add]; push_cast; ring_nf

variable (W : Probe A)

def Pairs (F : ℝ → ℂ) (x : ℂ) : Prop := ∃ F₁ F₂ : ℝ → ℂ, (∀ t, F t ≠ 0 ∧ HasDerivAt F (F t * F₁ t) t ∧ HasDerivAt F₁ (-F₂ t) t) ∧
  Integrable (fun y => W.g y * F₂ (W.T y)) ∧ ∫ y, W.g y * F₂ (W.T y) = x

def Sees (σ : ℝ) (R : ℂ → ℂ) : ℂ → Prop := Pairs W fun t => R (σ + t * I) / R (1 - (σ + t * I))

variable {W}

namespace Pairs

theorem congr (h : Pairs W F x) (e : ∀ t, G t = F t) (f : y = x) : Pairs W G y := f ▸ funext e ▸ h

theorem unique : Pairs W F x → Pairs W F y → x = y := by
  rintro ⟨F₁, F₂, h, -, rfl⟩ ⟨G₁, G₂, k, -, rfl⟩
  obtain rfl : F₁ = G₁ := funext fun t => mul_left_cancel₀ (h t).1 ((h t).2.1.unique (k t).2.1)
  simp only [fun t => neg_inj.1 ((h t).2.2.unique (k t).2.2)]

theorem mul : Pairs W F x → Pairs W G y → Pairs W (fun t => F t * G t) (x + y) := by
  rintro ⟨F₁, F₂, h, i, rfl⟩ ⟨G₁, G₂, k, j, rfl⟩
  exact ⟨F₁ + G₁, fun t => F₂ t + G₂ t, fun t => ⟨mul_ne_zero (h t).1 (k t).1, ((h t).2.1.mul (k t).2.1).congr_deriv (by simp; ring),
    ((h t).2.2.add (k t).2.2).congr_deriv (by ring)⟩, by simp only [mul_add]; exact ⟨i.add j, integral_add i j⟩⟩

theorem inv : Pairs W F x → Pairs W (fun t => (F t)⁻¹) (-x) := by
  rintro ⟨F₁, F₂, h, i, rfl⟩
  exact ⟨-F₁, -F₂, fun t => ⟨inv_ne_zero (h t).1, ((h t).2.1.inv (h t).1).congr_deriv (by have := (h t).1; simp; field_simp), (h t).2.2.neg⟩,
    by simpa [integral_neg] using i.neg⟩

theorem linear (B C : ℂ) : Pairs W (fun t => exp (B * t + C)) 0 := ⟨fun _ => B, 0, fun t => ⟨exp_ne_zero _,
  ((hasDerivAt_const_mul (x := (t : ℂ)) B).add_const C).cexp.comp_ofReal, by simpa using hasDerivAt_const t B⟩, by simp⟩

theorem eq_zero (h : Pairs W F x) (e : ∀ t, F t = y) : x = 0 := by
  obtain ⟨_, _, k, -⟩ := id h
  exact h.unique ((linear 0 (log y)).congr (by simp [e, exp_log (e 0 ▸ (k 0).1)]) rfl)

theorem of_deriv {X : Type} [MeasurableSpace X] {μ : Measure X} [SFinite μ] {w : X → ℂ} {φ : X → ℝ} (i : Integrable w μ) (m : Measurable φ)
    (d₁ : ∀ t, HasDerivAt G (G₁ t) t) (d₂ : ∀ t : ℝ, HasDerivAt G₁ (-∫ x, w x * exp (-(t * I) * φ x) ∂μ) t) :
    Pairs W (fun t => exp (G t)) (∫ x, w x * A (φ x) ∂μ) := by
  have c := W.continuous
  have : Integrable (Function.uncurry fun y x => W.g y * (w x * exp (-(W.T y * I) * φ x))) (volume.prod μ) := by
    simp only [← mul_assoc]
    exact (W.integrable.mul_prod i).mul_bdd (c := 1) (Measurable.aestronglyMeasurable (by fun_prop)) (by simp [norm_exp])
  refine ⟨G₁, _, fun t => ⟨exp_ne_zero _, (d₁ t).cexp, d₂ t⟩, ?_⟩
  simp only [W.eq, ← integral_const_mul]
  exact ⟨this.integral_prod_left, (integral_integral_swap this).trans (by simp only [mul_left_comm (W.g _)])⟩

theorem arch {f} (h : Arch a f) (p : 0 < σ) (e : ℝ) : Pairs W (fun t => f (σ + e * t * I)) (∫ ξ in Ioi 0, e ^ 2 * (a ξ * k2 σ ξ) * A (e * ξ)) := by
  obtain ⟨m, ⟨d, l⟩, B, C, eq⟩ := h
  have D {F F' : ℂ → ℂ} (d : ∀ {s}, 0 < s.re → HasDerivAt F (F' s) s) (t : ℝ) :
      HasDerivAt (fun t : ℝ => F (σ + e * t * I)) (F' (σ + e * t * I) * (e * I)) t :=
    ((d (by simpa)).comp (t : ℂ) (((hasDerivAt_const_mul (e : ℂ)).mul_const I).const_add (σ : ℂ))).comp_ofReal
  refine ((of_deriv ((dom_k2.integrable_mul (s := σ) m l p).const_mul (e ^ 2)) (measurable_const_mul e) (D (hasDerivAt_archimedean_k0 m l))
    fun t => ((D (hasDerivAt_archimedean_k1 m l) t).mul_const _).congr_deriv ?_).mul (linear (B * e * I) (B * σ + C))).congr (fun t => ?_) (add_zero _).symm
  · simp only [LFun.arch, ← integral_mul_const, ← integral_neg, k2]; congr 1; ext ξ
    rw [show -(σ + e * t * I) * ξ = -σ * ξ + -(t * I) * (e * ξ : ℝ) by push_cast; ring, exp_add]; grind [I_sq]
  · rw [eq _ (by simpa), ← exp_add]; ring_nf

theorem series {b : ℕ → ℂ} (bd : ∀ j, ‖b j‖ ≤ d) (lt : ‖z‖ < 1) (l : ℝ) :
    Pairs W (fun t => exp (∑' j : ℕ, b j / j * (z * exp (-(t * I) * l)) ^ j)) (∑' j : ℕ, b j / j * z ^ j * (j * l) ^ 2 * A (j * l)) := by
  let w (k j : ℕ) : ℂ := b j / j * z ^ j * (j * l) ^ k
  have sum (k) : Summable (‖w k ·‖) :=
    ((summable_pow_mul_geometric_of_norm_lt_one k (r := ‖z‖) (by simpa)).mul_left (d * |l| ^ k)).of_nonneg_of_le (by simp) fun j => by
      have : ‖b j‖ / j ≤ d := by obtain _ | j := j; exacts [by simpa using (norm_nonneg _).trans (bd 0), (div_le_self (by simp) (by simp)).trans (bd _)]
      simp [w]; grw [this]; exact le_of_eq (by ring)
  have D (k) (t : ℝ) : HasDerivAt (fun t : ℝ => ∑' j, w k j * exp (-(t * I) * (j * l : ℝ))) (-I * ∑' j, w (k + 1) j * exp (-(t * I) * (j * l : ℝ))) t := by
    rw [← tsum_mul_left]
    refine hasDerivAt_tsum (g' := fun j (t : ℝ) => -I * (w (k + 1) j * exp (-(t * I) * (j * l : ℝ)))) (y₀ := 0) (sum (k + 1)) (fun j t => ?_)
      (by simp [norm_exp]) (by simpa using (sum k).of_norm) t
    exact (((hasDerivAt_mul_const (x := (t : ℂ)) I).fun_neg.mul_const _).cexp.const_mul _).comp_ofReal.congr_deriv (by simp only [w]; push_cast; ring)
  have tot {f : ℕ → ℂ} : ∫ j, f j ∂.count = ∑' j, f j := by
    by_cases i : Integrable f .count
    · simpa using integral_countable i
    · rw [integral_undef i, tsum_eq_zero_of_not_summable fun s => i (integrable_count_iff.2 s.norm)]
  refine (of_deriv (φ := fun j : ℕ => j * l) (integrable_count_iff.2 (sum 2)) .of_discrete (D 0)
    fun t => ((D 1 t).const_mul _).congr_deriv (by rw [tot, ← mul_assoc]; simp)).congr (fun t => ?_) tot.symm
  congr 2; ext j; rw [mul_pow, ← exp_nat_mul]; simp only [w]; push_cast; ring_nf

theorem one_sub (lt : ‖z‖ < 1) (l : ℝ) : Pairs W (fun t => 1 - z * exp (-(t * I) * l)) (∑' j : ℕ, -1 / j * z ^ j * (j * l) ^ 2 * A (j * l)) := by
  refine (series (b := fun _ => -1) (fun _ => le_rfl) lt l).congr (fun t => ?_) rfl
  have : ‖z * exp (-(t * I) * l)‖ < 1 := by simpa [norm_exp]
  rw [((hasSum_taylorSeries_neg_log this).neg.congr_fun fun j => by ring).tsum_eq, neg_neg, exp_log (sub_ne_zero.2 fun e => by rw [← e] at this; simp at this)]

theorem one_sub_zero (ne : ‖z‖ ≠ 1) (v : ∀ j : ℤ, A (j * l) = 0) : Pairs W (fun t => 1 - z * exp (-(t * I) * l)) 0 := by
  obtain lt | lt := ne.lt_or_gt
  · exact (one_sub lt l).congr (fun _ => rfl) (by simp [show ∀ j : ℕ, A (j * l) = 0 from (v ·)])
  have n : z ≠ 0 := norm_pos_iff.1 (by linarith)
  refine ((one_sub (z := z⁻¹) (by simpa using inv_lt_one_of_one_lt₀ lt) (-l)).mul (linear (-I * l) (log (-z)))).congr (fun t => ?_) ?_
  · rw [exp_add, exp_log (by simpa), ofReal_neg, mul_neg (-_), exp_neg, show -I * l * t = -(t * I) * l by ring]; field_simp; ring
  · simp [show ∀ j : ℕ, A (-(j * l)) = 0 from fun j => by simpa using v (-j)]

end Pairs

namespace Sees

theorem of_pairs {f : ℝ → ℝ → ℂ} (h : ∀ σ' e : ℝ, σ' = σ ∧ e = 1 ∨ σ' = 1 - σ ∧ e = -1 → Pairs W (fun t => R (σ' + e * t * I)) (f σ' e))
    (e : x = f σ 1 - f (1 - σ) (-1)) : Sees W σ R x :=
  ((h σ 1 (by simp)).mul (h (1 - σ) (-1) (by simp)).inv).congr (fun t => by push_cast; ring_nf) e

theorem one : Sees W σ (fun _ => 1) 0 := (Pairs.linear 0 0).congr (by simp) rfl
theorem mul (h : Sees W σ R x) (k : Sees W σ Q y) : Sees W σ (fun s => R s * Q s) (x + y) := (Pairs.mul h k).congr (fun _ => mul_div_mul_comm ..) rfl
theorem inv (h : Sees W σ R x) : Sees W σ (fun s => (R s)⁻¹) (-x) := (Pairs.inv h).congr (fun _ => by simp [div_eq_inv_mul, mul_comm]) rfl

theorem prod {ι : Type} {s : Finset ι} {R : ι → ℂ → ℂ} {x : ι → ℂ} (h : ∀ i ∈ s, Sees W σ (R i) (x i)) :
    Sees W σ (fun z => ∏ i ∈ s, R i z) (∑ i ∈ s, x i) := by
  induction s using Finset.cons_induction with
  | empty => exact one
  | cons i s _ ih => simpa only [Finset.prod_cons, Finset.sum_cons] using (h i (by simp)).mul (ih fun i m => h i (by simp [m]))

theorem pow (h : Sees W σ R x) (n : ℕ) : Sees W σ (R · ^ n) (n * x) := by simpa using prod (s := .range n) fun _ _ => h

theorem arch (h : Arch a R) (m : σ ∈ Ioo 0 1) : Sees W σ R (∫ ξ in Ioi 0, a ξ * k2 σ ξ * A ξ) := by
  refine of_pairs (fun σ' e c => .arch h (by grind) e) ?_
  rw [setIntegral_eq_zero_of_forall_eq_zero (f := fun ξ => _ * (A (-1 * ξ) : ℂ)) fun ξ p => by simp [W.zero (neg_nonpos.2 p.out.le)]]
  simp

theorem cpow_line {q : ℕ} (p : q.Prime) (σ e t : ℝ) : (q : ℂ) ^ (-(σ + e * t * I)) = (q : ℂ) ^ (-σ : ℂ) * exp (-(t * I) * (e * Real.log q : ℝ)) := by
  simp only [cpow_def_of_ne_zero (Nat.cast_ne_zero.2 p.ne_zero), ← exp_add]; push_cast; ring_nf

theorem norm_cpow_lt {q : ℕ} (p : q.Prime) (l : 0 < σ) : ‖(q : ℂ) ^ (-σ : ℂ)‖ < 1 := by
  rw [norm_natCast_cpow_of_pos p.pos]; exact Real.rpow_lt_one_of_one_lt_of_neg (mod_cast p.one_lt) (by simpa)

def term (A : ℝ → ℝ) (σ : ℝ) (q : ℕ) (b : ℕ → ℂ) : ℂ := ∑' j : ℕ, b j / j * ((q : ℂ) ^ (-σ : ℂ)) ^ j * (j * Real.log q) ^ 2 * A (j * Real.log q)

theorem _root_.QuaternionForms.Cone.Forms.Probe.neg (W : Probe A) (j q : ℕ) : A (-(j * Real.log q)) = 0 := W.zero (neg_nonpos.2 (by positivity))

theorem factor {q : ℕ} (p : q.Prime) (bd : ∀ ξ, ‖a ξ‖ ≤ d) (m : σ ∈ Ioo 0 1) : Sees W σ (factorAt a q) (term A σ q fun j => a (j * Real.log q)) := by
  refine of_pairs (fun σ' e c => (Pairs.series (fun j : ℕ => bd (j * Real.log q)) (norm_cpow_lt (σ := σ') p (by grind)) (e * Real.log q)).congr
    (fun t => ?_) rfl) (by simp [term, W.neg])
  rw [← cpow_line p, factorAt, ← PNat.coe_injective.tsum_eq fun j n => ⟨⟨j, Nat.pos_of_ne_zero fun e => n (by simp [e])⟩, rfl⟩]
  simp only [← cpow_nat_mul, neg_mul, mul_neg]

theorem small {q : ℕ} (p : q.Prime) (bd : ‖z‖ ≤ 1) (m : σ ∈ Ioo 0 1) : Sees W σ (fun s => 1 - z * (q : ℂ) ^ (-s)) (-term A σ q (z ^ ·)) :=
  of_pairs (fun σ' e c => (Pairs.one_sub (z := z * (q : ℂ) ^ (-σ' : ℂ)) (by grw [norm_mul, bd, one_mul]; exact norm_cpow_lt p (by grind))
    (e * Real.log q)).congr (fun t => by rw [cpow_line p, mul_assoc]) rfl) (by simp [term, W.neg, ← tsum_neg]; congr 1; ext; ring)

theorem root {q : ℕ} (p : q.Prime) (z : ℂ) : ∀ᶠ σ in cofinite, ∀ (A) (W : Probe A), (∀ j : ℤ, A (j * Real.log q) = 0) →
    Sees W σ (fun s => 1 - z * (q : ℂ) ^ (-s)) 0 := by
  have : ∀ᶠ σ : ℝ in cofinite, ‖z * (q : ℂ) ^ (-σ : ℂ)‖ ≠ 1 := Set.Subsingleton.finite fun a e b f => by
    simp [norm_natCast_cpow_of_pos p.pos] at e f
    simpa [Real.rpow_right_inj (x := q) (mod_cast p.pos) (mod_cast p.ne_one)] using mul_left_cancel₀ (left_ne_zero_of_mul_eq_one e) (e.trans f.symm)
  filter_upwards [this, (sub_right_injective (b := (1 : ℝ))).tendsto_cofinite.eventually this] with σ a b A W v
  refine of_pairs (fun σ' e c => (Pairs.one_sub_zero (z := z * (q : ℂ) ^ (-σ' : ℂ)) (l := e * Real.log q) (by grind) fun j => ?_).congr
    (fun t => by rw [cpow_line p, mul_assoc]) rfl) (by simp)
  obtain ⟨-, rfl⟩ | ⟨-, rfl⟩ := c; exacts [by simpa using v j, by simpa using v (-j)]

end Sees
end QuaternionForms.Cone.Forms
