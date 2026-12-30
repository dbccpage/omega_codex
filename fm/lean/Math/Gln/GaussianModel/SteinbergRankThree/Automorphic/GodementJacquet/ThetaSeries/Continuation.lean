import Gln.GaussianModel.SteinbergRankThree.Automorphic.GodementJacquet.ThetaSeries.Convergence
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GodementJacquet.ThetaSeries.Unfolding

noncomputable section

namespace SteinbergRankThree.Analysis.Standard.Theta

open NumberField GaussianFoundations.Ideles Set
open MeasureTheory hiding integral
open Automorphic.Tate (psi)

variable [Datum] {Φ : AdelicAlgebra → ℂ} {φ : AdelicAlgebraˣ → ℂ} {B : Set ℝ} {s : ℂ}

def term (Φ : AdelicAlgebra → ℂ) (φ : AdelicAlgebraˣ → ℂ) (s : ℂ) (g : AdelicAlgebraˣ) : ℂ := Φ g * φ g * (size g : ℂ) ^ (s + 1)

def part (Φ : AdelicAlgebra → ℂ) (φ : AdelicAlgebraˣ → ℂ) (B : Set ℝ) (s : ℂ) : ℂ := ∫ g in size ⁻¹' B, term Φ φ s g

theorem norm_term (g) : ‖term Φ φ s g‖ = ‖Φ g‖ * ‖φ g‖ * size g ^ (s.re + 1) := by
  simp [term, Complex.norm_cpow_eq_rpow_re_of_pos (size_pos g)]

structure Converges (Φ : AdelicAlgebra → ℂ) (φ : AdelicAlgebraˣ → ℂ) : Prop where
  rapid : IsRapid Φ
  continuous : Continuous φ
  bounded : ∃ C, ∀ g, ‖φ g‖ ≤ C

namespace Converges

variable (h : Converges Φ φ)
include h

theorem measurable (s μ) : AEStronglyMeasurable (term Φ φ s) (μ : Measure AdelicAlgebraˣ) :=
  (((h.rapid.continuous.comp Units.continuous_val).mul h.continuous).mul <|
    (Complex.continuous_ofReal.comp continuous_size).cpow continuous_const fun g => .inl (size_pos g)).aestronglyMeasurable

theorem integrable (l : 3 < s.re) : Integrable (term Φ φ s) :=
  have ⟨C, b⟩ := h.bounded
  ((h.rapid.integrable (σ := s.re + 1) (by linarith)).mul_const C).mono' (h.measurable _ _) <| .of_forall fun g => by
    have := size_pos g
    rw [norm_term, mul_right_comm]; gcongr; exact b g

theorem split (l : 3 < s.re) (m : MeasurableSet B) : zeta Φ φ s = part Φ φ B s + part Φ φ Bᶜ s :=
  (integral_add_compl (continuous_size.measurable m) (h.integrable l)).symm

variable (m : MeasurableSet B) (l : B ⊆ Ici 1)
include m l

theorem part_le (R : ℝ) : ∃ C, ∀ s : ℂ, s.re ≤ R → ‖part Φ φ B s‖ ≤ C :=
  ⟨_, fun s r => norm_integral_le_of_norm_le (h.integrable (s := (max R 4 : ℝ)) (by norm_num)).norm.restrict <|
    ae_restrict_of_forall_mem (continuous_size.measurable m) fun g k => by
      have : 1 ≤ size g := l k
      simp only [norm_term, Complex.ofReal_re]; gcongr; exact le_max_of_le_left r⟩

theorem tail (z) : IntegrableOn (term Φ φ z) (size ⁻¹' B) :=
  (h.integrable (s := (max z.re 4 : ℝ)) (by norm_num)).restrict.mono (h.measurable _ _) <|
    ae_restrict_of_forall_mem (continuous_size.measurable m) fun g k => by
      have : 1 ≤ size g := l k
      simp only [norm_term, Complex.ofReal_re]; gcongr; exact le_max_left _ _

theorem entire : Differentiable ℂ (part Φ φ B) := fun z => by
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := term Φ φ) (F' := fun s g => term Φ φ s g * Real.log (size g))
    (Metric.ball_mem_nhds z one_pos) (.of_forall fun s => h.measurable s _) (h.tail m l z)
    ((h.measurable _ _).mul (Complex.measurable_ofReal.comp continuous_size.measurable.log).aestronglyMeasurable) ?_
    (h.integrable (s := (max (z.re + 2) 4 : ℝ)) (by norm_num)).norm.restrict (.of_forall fun g s _ => ?_)).2.differentiableAt
  · refine ae_restrict_of_forall_mem (continuous_size.measurable m) fun g k s b => ?_
    have o : 1 ≤ size g := l k
    have r : s.re - z.re < 1 := (Complex.re_le_norm (s - z)).trans_lt (mem_ball_iff_norm.1 b)
    rw [norm_mul, norm_term, norm_term, Complex.norm_of_nonneg (Real.log_nonneg o)]
    grw [Real.log_le_self (size_pos g).le]
    rw [mul_assoc, ← Real.rpow_add_one (size_pos g).ne']
    gcongr; exact le_max_of_le_left (by linarith)
  · simpa [term, mul_assoc, Complex.ofReal_log (size_pos g).le] using
      (((hasDerivAt_id s).add_const 1).const_cpow (c := size g) (.inl (mod_cast (size_pos g).ne'))).const_mul (Φ g * φ g)

end Converges

theorem reflect : ∃ c ≠ (0 : ℂ), ∀ φ Φ x s B, IsForm φ → IsBruhat Φ → MeasurableSet B → IntegrableOn (term Φ (fun g => φ (x * g)) s) (size ⁻¹' B) →
    IntegrableOn (term (transform psi Φ) (fun g => φ (x * g⁻¹)) (1 - s)) (size ⁻¹' B⁻¹) →
      part Φ (fun g => φ (x * g)) B s = c * part (transform psi Φ) (fun g => φ (x * g⁻¹)) B⁻¹ (1 - s) := by
  have := right; have := inv
  refine poisson.imp fun c p => ⟨p.1, fun φ Φ x s B f b m i j => ?_⟩
  have a := continuous_size.measurable m
  have a' := continuous_size.measurable m.inv
  replace i := i.integrable_indicator a
  replace j := (j.integrable_indicator a').comp_inv.const_mul c
  rw [part, part, ← integral_indicator a, ← integral_indicator a', eq_comm, ← integral_inv_eq_self, ← integral_const_mul, eq_comm, ← sub_eq_zero,
    ← integral_sub i j]
  let w := B.indicator fun r => (r : ℂ) ^ (s + 1)
  let u (g : AdelicAlgebraˣ) := (Φ g - c * ((size g : ℂ) ^ 3)⁻¹ * transform psi Φ g⁻¹.1) * (w (size g) * φ (x * g))
  have e (g) : (size ⁻¹' B).indicator (term Φ (fun g => φ (x * g)) s) g -
      c * (size ⁻¹' B⁻¹).indicator (term (transform psi Φ) (fun g => φ (x * g⁻¹)) (1 - s)) g⁻¹ = u g := by
    have : (size g : ℂ)⁻¹ ^ (1 - s + 1) = (size g : ℂ) ^ (s + 1) / (size g : ℂ) ^ 3 := by
      rw [Complex.inv_cpow_ofReal_nonneg (size_pos g).le, ← Complex.cpow_neg, ← Complex.cpow_ofNat, ← Complex.cpow_sub _ _ (mod_cast (size_pos g).ne')]
      congr 1; ring
    by_cases k : size g ∈ B <;> simp [u, w, k, term, this]; ring
  have k : Integrable u := (i.sub j).congr (.of_forall e)
  simp only [e]
  obtain ⟨ι, _, _, y, d, z⟩ := f.balanced
  have t (i) : Integrable fun g => u (x⁻¹ * g * y i) := (k.comp_mul_right (y i)).comp_mul_left x⁻¹
  have := integral_eq_zero (integrable_finsetSum .univ fun i _ => t i) fun g => by
    have o (i) : size (y i) = 1 := by simp [size, d]
    convert hasSum_sum (s := .univ) fun i _ => (p.2 Φ b x⁻¹ (g * y i)).mul_right (w (size (x⁻¹ * g)) * φ (g * y i)) using 1
    · simp only [u, mul_assoc, mul_inv_cancel_left, f.left, map_mul, o, size_rational, one_mul, mul_one]
    · simp only [map_mul, o, mul_one, ← Finset.mul_sum, z, mul_zero]
  rw [integral_finsetSum _ fun i _ => t i] at this
  simpa [fun i => (integral_mul_left_eq_self (μ := volume) (fun g => u (g * y i)) x⁻¹).trans (integral_mul_right_eq_self u _)] using this

theorem continues : ∃ c ≠ (0 : ℂ), ∀ φ Φ x, IsForm φ → IsBruhat Φ → ∃ Z : ℂ → ℂ, Differentiable ℂ Z ∧ (∀ R, ∃ C, ∀ s, |s.re| ≤ R → ‖Z s‖ ≤ C) ∧
    ∀ s, 3 < s.re → Z s = zeta Φ (fun g => φ (x * g)) s ∧ Z (1 - s) = c * zeta (transform psi Φ) (fun g => φ (x * g⁻¹)) s := by
  refine reflect.imp fun c r => ⟨r.1, fun φ Φ x f b => ?_⟩
  have h : Converges Φ fun g => φ (x * g) := ⟨b.rapid, f.continuous.comp (by fun_prop), f.bounded.imp fun _ l _ => l _⟩
  have k : Converges (transform psi Φ) fun g => φ (x * g⁻¹) := ⟨(isBruhat_iff.1 b).2, f.continuous.comp (by fun_prop), f.bounded.imp fun _ l _ => l _⟩
  refine ⟨_, (h.entire measurableSet_Ici subset_rfl).fun_add <|
    ((k.entire measurableSet_Ioi Ioi_subset_Ici_self).fun_comp (differentiable_fun_id.const_sub 1)).const_mul c, fun R => ?_, fun s l => ⟨?_, ?_⟩⟩
  · obtain ⟨A, a⟩ := h.part_le measurableSet_Ici subset_rfl R
    obtain ⟨B, b⟩ := k.part_le measurableSet_Ioi Ioi_subset_Ici_self (1 + R)
    exact ⟨_, fun s l => norm_add_le_of_le (a s (abs_le.1 l).2) (norm_mul_le_of_le le_rfl (b _ (by simp; linarith [abs_le.1 l])))⟩
  · rw [h.split l (measurableSet_Ici (a := 1))]
    have e : size ⁻¹' (Ici 1)ᶜ⁻¹ = size ⁻¹' Ioi 1 := by ext g; simp [inv_lt_one₀ (size_pos g)]
    rw [r.2 φ Φ x s _ f b measurableSet_Ici.compl (h.integrable l).integrableOn (e ▸ k.tail measurableSet_Ioi Ioi_subset_Ici_self _)]
    simp only [part, e]
  · have e : size ⁻¹' (Ici 1)⁻¹ = size ⁻¹' (Ioi 1)ᶜ := by ext g; simp [one_le_inv₀ (size_pos g)]
    rw [k.split l (measurableSet_Ioi (a := 1)), r.2 φ Φ x _ _ f b measurableSet_Ici (h.tail measurableSet_Ici subset_rfl _)
      (k.integrable (by simpa)).integrableOn]
    simp only [part, e, sub_sub_cancel]; ring

end SteinbergRankThree.Analysis.Standard.Theta
