import Gln.GaussianModel.SteinbergForms.Automorphic.StandardLFunction.Convergence

noncomputable section
namespace SteinbergForms.Analysis.Standard
open NumberField GaussianFoundations.Ideles Set
open MeasureTheory hiding integral

variable [Datum] {Φ : AlgebraAdeles → ℂ} {φ : AlgebraAdelesˣ → ℂ} {B : Set AlgebraAdelesˣ} {s : ℂ}

def term (Φ : AlgebraAdeles → ℂ) (φ : AlgebraAdelesˣ → ℂ) (s : ℂ) (g : AlgebraAdelesˣ) : ℂ := Φ g * (φ g * (size g : ℂ) ^ (s + m / 2))

theorem norm_term (g) : ‖term Φ φ s g‖ = ‖Φ g‖ * ‖φ g‖ * size g ^ (s.re + m / 2) := by
  simp [term, Complex.norm_cpow_eq_rpow_re_of_pos (size_pos g), mul_assoc]

theorem norm_term_shift (z : ℂ) (g) : ‖term Φ φ s g‖ = ‖term Φ φ z g‖ * size g ^ (s.re - z.re) := by
  simp only [norm_term, mul_assoc, ← Real.rpow_add (size_pos g)]; congr 3; ring

structure Converges (Φ : AlgebraAdeles → ℂ) (φ : AlgebraAdelesˣ → ℂ) : Prop where
  rapid : IsRapid Φ
  continuous : Continuous φ
  bounded : ∃ C, ∀ g, ‖φ g‖ ≤ C

namespace Converges
variable (h : Converges Φ φ)
include h

theorem comp {u : AlgebraAdelesˣ → AlgebraAdelesˣ} (c : Continuous u) : Converges Φ fun g => φ (u g) := ⟨h.rapid, h.continuous.comp c, h.bounded.imp fun _ l _ => l _⟩

theorem continuous_term (s) : Continuous (term Φ φ s) := (h.rapid.continuous.comp Units.continuous_val).mul <| h.continuous.mul <|
  (Complex.continuous_ofReal.comp continuous_size).cpow continuous_const fun g => .inl (size_pos g)

theorem integrable (l : n + 1 < s.re) : Integrable (term Φ φ s) :=
  have ⟨C, b⟩ := h.bounded
  ((h.rapid.integrable (σ := s.re + m / 2) (lt_add_of_lt_of_nonneg l (by positivity))).mul_const C).mono' (h.continuous_term s).aestronglyMeasurable <|
    .of_forall fun g => by
      have := size_pos g
      rw [norm_term, mul_right_comm]; gcongr; exact b g

variable (o : MeasurableSet B) {r : ℝ} (p : 0 < r) (l : ∀ g ∈ B, r ≤ size g)
include o p l

theorem dominated (R : ℝ) : ∃ b, IntegrableOn b B ∧ ∀ᵐ g ∂volume.restrict B, ∀ s : ℂ, s.re ≤ R → ‖term Φ φ s g‖ ≤ b g * r ^ s.re := by
  obtain ⟨σ, k⟩ := exists_gt (max R (n + 1))
  refine ⟨_, ((h.integrable (s := σ) (max_lt_iff.1 k).2).norm.div_const (r ^ σ)).restrict, ae_restrict_of_forall_mem o fun g i s b => ?_⟩
  rw [norm_term_shift σ, div_mul_eq_mul_div, mul_div_assoc, ← Real.rpow_sub p]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos p (l g i) (sub_nonpos.2 (b.trans (max_lt_iff.1 k).1.le))) (norm_nonneg _)

theorem tail (z) : IntegrableOn (term Φ φ z) B :=
  have ⟨_, i, b⟩ := h.dominated o p l z.re
  (i.mul_const _).mono' (h.continuous_term z).aestronglyMeasurable (b.mono fun _ b => b z le_rfl)

theorem entire : Differentiable ℂ fun s => ∫ g in B, term Φ φ s g := fun z => by
  obtain ⟨b, i, k⟩ := h.dominated o (lt_min p one_pos) (fun g i => min_le_of_left_le (l g i)) (z.re + 2)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := term Φ φ) (F' := fun s g => term Φ φ s g * Real.log (size g))
    (Metric.ball_mem_nhds z one_pos) (.of_forall fun s => (h.tail o p l s).1) (h.tail o p l z)
    ((h.tail o p l z).1.mul (Complex.measurable_ofReal.comp continuous_size.measurable.log).aestronglyMeasurable) (k.mono fun g k s d => ?_)
    (i.abs.mul_const (min r 1 ^ (z.re - 2))) (.of_forall fun g s _ => ?_)).2.differentiableAt
  · have d : |s.re - z.re| < 1 := (Complex.abs_re_le_norm (s - z)).trans_lt (mem_ball_iff_norm.1 d)
    obtain ⟨t, a, e⟩ : ∃ t : ℝ, |t| ≤ 1 ∧ |Real.log (size g)| = t * Real.log (size g) :=
      (abs_choice _).elim (fun e => ⟨1, by simp, e.trans (one_mul _).symm⟩) fun e => ⟨-1, by simp, e.trans (neg_one_mul _).symm⟩
    have := k (s + t) (by simp; grind)
    rw [norm_term_shift s, Complex.add_re, add_sub_cancel_left, Complex.ofReal_re] at this
    grw [norm_mul, Complex.norm_real, Real.norm_eq_abs, e, ← Real.log_rpow (size_pos g), Real.log_le_self (Real.rpow_pos_of_pos (size_pos g) t).le, this]
    exact mul_le_mul (le_abs_self _) (Real.rpow_le_rpow_of_exponent_ge (by positivity) (min_le_right ..) (by grind)) (by positivity) (abs_nonneg _)
  · simpa [term, mul_assoc, Complex.ofReal_log (size_pos g).le] using
      (((hasDerivAt_id s).add_const (m / 2 : ℂ)).const_cpow (c := size g) (.inl (mod_cast (size_pos g).ne'))).const_mul (Φ g * φ g)

end Converges

structure IsBalanced (Φ : AlgebraAdeles → ℂ) : Prop where
  bruhat : IsBruhat Φ
  zero : Φ 0 = 0
  dual : transform Φ 0 = 0

structure IsBounded (φ : AlgebraAdelesˣ → ℂ) : Prop where
  continuous : Continuous φ
  bounded : ∃ C, ∀ g, ‖φ g‖ ≤ C
  left (δ g) : φ (rational δ * g) = φ g

theorem IsBounded.direct (f : IsBounded φ) (b : IsBruhat Φ) (x) : Converges Φ fun g => φ (x * g) := .comp ⟨b.rapid, f.1, f.2⟩ (by fun_prop)

theorem IsBounded.dual (f : IsBounded φ) (b : IsBruhat Φ) (x) : Converges (transform Φ) fun g => φ (x * g⁻¹) :=
  .comp ⟨(isBruhat_iff.1 b).2, f.1, f.2⟩ (by fun_prop)

def covolume : ℂ := poisson.choose

theorem reflect (f : IsBounded φ) (b : IsBalanced Φ) {x} {B : Set ℝ} (o : MeasurableSet B) (i : IntegrableOn (term Φ (fun g => φ (x * g)) s) (size ⁻¹' B))
    (j : IntegrableOn (term (transform Φ) (fun g => φ (x * g⁻¹)) (1 - s)) (size ⁻¹' B⁻¹)) :
    ∫ g in size ⁻¹' B, term Φ (fun g => φ (x * g)) s g = covolume * ∫ g in size ⁻¹' B⁻¹, term (transform Φ) (fun g => φ (x * g⁻¹)) (1 - s) g := by
  have a := continuous_size.measurable o
  have a' := continuous_size.measurable o.inv
  replace i := i.integrable_indicator a
  replace j := (j.integrable_indicator a').comp_inv.const_mul covolume
  rw [← integral_indicator a, ← integral_indicator a', eq_comm, ← integral_inv_eq_self, ← integral_const_mul, eq_comm, ← sub_eq_zero, ← integral_sub i j]
  let w := B.indicator fun r => (r : ℂ) ^ (s + m / 2)
  let u (g : AlgebraAdelesˣ) := (Φ g - covolume * ((size g : ℂ) ^ n)⁻¹ * transform Φ g⁻¹.1) * (w (size g) * φ (x * g))
  have e (g) : (size ⁻¹' B).indicator (term Φ (fun g => φ (x * g)) s) g -
      covolume * (size ⁻¹' B⁻¹).indicator (term (transform Φ) (fun g => φ (x * g⁻¹)) (1 - s)) g⁻¹ = u g := by
    have : (size g : ℂ)⁻¹ ^ (1 - s + m / 2) = (size g : ℂ) ^ (s + m / 2) / (size g : ℂ) ^ n := by
      rw [Complex.inv_cpow_ofReal_nonneg (size_pos g).le, ← Complex.cpow_neg, ← Complex.cpow_natCast, ← Complex.cpow_sub _ _ (mod_cast (size_pos g).ne')]
      congr 1; push_cast; ring
    by_cases k : size g ∈ B <;> simp [u, w, k, term, this]; ring
  have k : Integrable u := (i.sub j).congr (.of_forall e)
  simp only [e]
  refine (integral_mul_left_eq_self u x⁻¹).symm.trans (integral_eq_zero (k.comp_mul_left x⁻¹) fun g => ?_)
  convert (poisson.choose_spec.2 Φ b.1 x⁻¹ g).mul_right (w (size (x⁻¹ * g)) * φ g) using 1
  · simp only [u, covolume, mul_assoc, mul_inv_cancel_left, f.left, map_mul, size_rational, one_mul]
  · simp only [b.zero, b.dual, mul_zero, sub_self, zero_mul]

def zeta (Φ : AlgebraAdeles → ℂ) (φ : AlgebraAdelesˣ → ℂ) (x : AlgebraAdelesˣ) (s : ℂ) : ℂ :=
  (∫ g in size ⁻¹' Ici 1, term Φ (fun g => φ (x * g)) s g) + covolume * ∫ g in size ⁻¹' Ioi 1, term (transform Φ) (fun g => φ (x * g⁻¹)) (1 - s) g

theorem measurable_large : MeasurableSet (size ⁻¹' Ici 1) := continuous_size.measurable measurableSet_Ici
theorem measurable_larger : MeasurableSet (size ⁻¹' Ioi 1) := continuous_size.measurable measurableSet_Ioi

variable (f : IsBounded φ) (b : IsBalanced Φ) (x : AlgebraAdelesˣ)
include f b

theorem differentiable_zeta : Differentiable ℂ (zeta Φ φ x) := ((f.direct b.1 x).entire measurable_large one_pos fun _ => id).fun_add <|
  (((f.dual b.1 x).entire measurable_larger one_pos fun _ l => (mem_Ioi.1 l).le).fun_comp (differentiable_fun_id.const_sub 1)).const_mul _

theorem zeta_eq (l : n + 1 < s.re) : zeta Φ φ x s = ∫ g, term Φ (fun g => φ (x * g)) s g := by
  have i := (f.direct b.1 x).integrable l
  have e : size ⁻¹' (Ici 1)ᶜ⁻¹ = size ⁻¹' Ioi 1 := by ext g; simp [inv_lt_one₀ (size_pos g)]
  rw [← integral_add_compl measurable_large i, ← preimage_compl,
    reflect f b measurableSet_Ici.compl i.integrableOn (e ▸ (f.dual b.1 x).tail measurable_larger one_pos (fun _ l => (mem_Ioi.1 l).le) _), e, zeta]

theorem zeta_one_sub (l : n + 1 < s.re) : zeta Φ φ x (1 - s) = covolume * ∫ g, term (transform Φ) (fun g => φ (x * g⁻¹)) s g := by
  have i := (f.dual b.1 x).integrable l
  have e : size ⁻¹' (Ici 1)⁻¹ = (size ⁻¹' Ioi 1)ᶜ := by ext g; simp [one_le_inv₀ (size_pos g)]
  rw [← integral_add_compl measurable_larger i, zeta, reflect f b measurableSet_Ici ((f.direct b.1 x).tail measurable_large one_pos (fun _ => id) _)
    ((sub_sub_cancel 1 s).symm ▸ i.integrableOn), e, sub_sub_cancel]
  ring

end SteinbergForms.Analysis.Standard
