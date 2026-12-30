import Gln.GaussianModel.FormsAsCovers.MainTheorem.Tempered.Defs
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

noncomputable section

namespace FormsAsCovers.Summit.Tempered.Mean

open Infinity Newton MeasureTheory
open scoped ContDiff

variable {k : ℕ} {κ X : Type} [NormedAddCommGroup X] {φ : (Fin (k + 1) → ℂ) → ℂ}

structure IsBump (φ : (Fin (k + 1) → ℂ) → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ φ
  compact : HasCompactSupport φ

namespace IsBump

variable (h : IsBump φ) {f : (Fin (k + 1) → ℂ) → ℂ}
include h

theorem integrable (c : Continuous f) : Integrable fun w => φ w * f w := (h.smooth.continuous.mul c).integrable_of_hasCompactSupport h.compact.mul_right

def kernel : Kernel (k + 1) (Fin (k + 1) → ℂ) :=
  ⟨volume, φ, fun w => w ∘ Sum.elim id id, inferInstance, h.smooth.continuous.integrable_of_hasCompactSupport h.compact, by fun_prop,
    h.compact.isBounded.exists_norm_le.imp fun _ l w ne => (pi_norm_comp_le ..).trans (l w (subset_tsupport _ ne))⟩

theorem der (v) : IsBump fun w => fderiv ℝ φ w v := ⟨(h.smooth.fderiv_right (by simp)).clm_apply contDiff_const, h.compact.fderiv_apply ℝ v⟩

theorem integral_pair {g : _ → ℂ} (a : Continuous f) (b : Continuous g) (c d : ℂ) :
    ∫ w, φ w * c • (f w - d • g w) = c • ((∫ w, φ w * f w) - d • ∫ w, φ w * g w) := by
  rw [smul_eq_mul d, ← integral_const_mul, ← integral_sub (h.integrable a) ((h.integrable b).const_mul d), ← integral_smul]
  congr; ext; simp only [smul_eq_mul]; ring

theorem parts (s : ContDiff ℝ ∞ f) (e v) : ∫ w, φ w * wirtingerDeriv e f w v = -∫ w, wirtingerDeriv e φ w v * f w := by
  have c v : Continuous fun w => fderiv ℝ f w v := (s.continuous_fderiv (by simp)).clm_apply continuous_const
  have i v := (h.der v).integrable s.continuous
  have key v := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (i v) (h.integrable (c v)) (h.integrable s.continuous)
    (fun w _ => h.smooth.differentiable (by simp) w) fun w _ => s.differentiable (by simp) w
  simp only [wirtingerDeriv, smul_mul_assoc, sub_mul]
  rw [h.integral_pair (c _) (c _), key, key, integral_smul, integral_sub (i _) (by exact (i _).const_mul _), integral_smul]; module

section

variable [NormedSpace ℝ X] [FiniteDimensional ℝ X] {U : Set X} {F : X → (Fin (k + 1) → ℂ) → ℂ} {x : X} (o : IsOpen U)
  (s : ∀ z : X × _, z.1 ∈ U → ContDiffAt ℝ ∞ (fun z => F z.1 z.2) z) (m : x ∈ U)
include s m

omit h [FiniteDimensional ℝ X] in
theorem continuous_der (v) : Continuous fun w => fderiv ℝ (F · w) x v := continuous_iff_continuousAt.2 fun w =>
  ((ContDiffAt.fderiv (m := 0) (f := fun w x => F x w) (g := fun _ => x) ((s (x, w) m).comp (w, x) (contDiffAt_snd.prodMk contDiffAt_fst)) contDiffAt_const
    (by simp)).clm_apply contDiffAt_const).continuousAt

include o

theorem param : ContDiffAt ℝ ∞ (fun y => ∫ w, φ w * F y w) x ∧ ∀ v, fderiv ℝ (fun y => ∫ w, φ w * F y w) x v = ∫ w, φ w * fderiv ℝ (F · w) x v := by
  have smooth (z : X × Flat (k + 1)) (m : z.1 ∈ U) : ContDiffAt ℝ ∞ (fun z : X × Flat (k + 1) => F z.1 fun i => z.2 (.inl i)) z :=
    (s (z.1, fun i => z.2 (.inl i)) m).comp (f := fun z : X × Flat (k + 1) => (z.1, fun i => z.2 (.inl i))) z (by fun_prop)
  refine ⟨h.kernel.contDiffAt_integral o smooth m, fun v => ((h.kernel.deriv_integral o smooth m).2 v).trans (integral_congr_ae (.of_forall fun w => congrArg (φ w * ·) ?_))⟩
  exact congr($((((smooth (x, h.kernel.pos w) m).differentiableAt (by simp)).hasFDerivAt.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x (h.kernel.pos w))).fderiv) v).symm

end

theorem wirtinger_integral_param [NormedSpace ℂ X] [FiniteDimensional ℝ X] {U : Set X} {F : X → (Fin (k + 1) → ℂ) → ℂ} {x : X} (o : IsOpen U)
    (s : ∀ z : X × _, z.1 ∈ U → ContDiffAt ℝ ∞ (fun z => F z.1 z.2) z) (m : x ∈ U) (e v) :
    wirtingerDeriv e (fun y => ∫ w, φ w * F y w) x v = ∫ w, φ w * wirtingerDeriv e (F · w) x v := by
  simp only [wirtingerDeriv, (h.param o s m).2, h.integral_pair (continuous_der s m _) (continuous_der s m _)]

theorem hasDerivAt {F : ℝ → (Fin (k + 1) → ℂ) → ℂ} {x : ℝ} (s : ContDiff ℝ ∞ fun z : ℝ × _ => F z.1 z.2) (d : ∀ w, HasDerivAt (F · w) (f w) x) :
    HasDerivAt (fun y => ∫ w, φ w * F y w) (∫ w, φ w * f w) x := by
  obtain ⟨a, b⟩ := h.param (x := x) isOpen_univ (fun _ _ => s.contDiffAt) trivial
  exact (a.differentiableAt (by simp)).hasDerivAt.congr_deriv ((b 1).trans (by simp [(d _).deriv]))

end IsBump

end Mean

namespace Kernels

open Infinity Newton MeasureTheory Mean
open scoped ContDiff

variable {k : ℕ} {κ ι : Type} {φ : κ → (Fin (k + 1) → ℂ) → ℂ} (h : Kernels φ)
include h

theorem bump (i) : IsBump (φ i) := let ⟨r, s⟩ := h.support
  ⟨contDiff_iff_contDiffAt.2 fun w => h.bdd.base.smooth i w trivial, .intro (isCompact_closedBall 0 r) fun w no => by_contra fun ne => no (by simpa using s i w ne)⟩

theorem comp (j : ι → κ) : Kernels fun i => φ (j i) := ⟨h.support.imp fun _ s _ => s _, h.bdd.reindex j⟩

theorem mul {f : _ → ℂ} (s : ContDiff ℝ ∞ f) : Kernels fun i w => f w * φ i w :=
  ⟨h.support.imp fun _ s i w ne => s i w (right_ne_zero_of_mul ne), (Thom.Bdd.const isOpen_univ fun _ _ => s.contDiffAt).smul h.bdd⟩

theorem der (e v) : Kernels fun i w => wirtingerDeriv e (φ i) w v :=
  have c (c : ℂ) := Thom.Bdd.const (ι := κ) (f := fun _ : Fin (k + 1) → ℂ => c) isOpen_univ fun _ _ => contDiffAt_const
  ⟨h.support.imp fun _ s i w ne => not_lt.1 fun lt => ne <| (wirtingerDeriv_congr (G := fun _ => 0)
    ((continuous_norm.continuousAt.eventually_const_lt lt).mono fun w l => by_contra fun ne => l.not_ge (s i w ne)) e v).trans (wirtingerDeriv_const ..),
    (c _).smul ((h.bdd.der v).sub ((c _).smul (h.bdd.der _)))⟩

theorem exists_le : ∃ r ≥ 1, ∀ i w, φ i w ≠ 0 → ‖w‖ ≤ r ∧ ‖φ i w‖ ≤ r := by
  obtain ⟨r, s⟩ := h.support
  obtain ⟨C, -, l⟩ := h.bdd.base.le _ (isCompact_closedBall 0 r) (Set.subset_univ _)
  exact ⟨max 1 (max r C), le_max_left .., fun i w ne => ⟨by simp [s i w ne], (l i w (by simpa using s i w ne)).trans (by simp)⟩⟩

theorem exists_integral_le : ∃ r ≥ 1, ∃ C ≥ 0, ∀ i {f : _ → ℂ} {A : ℝ}, (∀ w, ‖w‖ ≤ r → ‖f w‖ ≤ A) → ‖∫ w, φ i w * f w‖ ≤ C * A := by
  obtain ⟨r, one, s⟩ := h.exists_le
  refine ⟨r, one, r * volume.real (Metric.closedBall (0 : Fin (k + 1) → ℂ) r), by positivity, fun i f A l => ?_⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Metric.closedBall 0 r) fun w no => by_contra fun ne => no (by simpa using (s i w (left_ne_zero_of_mul ne)).1),
    mul_right_comm]
  refine norm_setIntegral_le_of_norm_le_const measure_closedBall_lt_top fun w m => norm_mul_le_of_le ?_ (l w (by simpa using m))
  obtain z | z := eq_or_ne (φ i w) 0
  exacts [by rw [z, norm_zero]; linarith, (s i w z).2]

end FormsAsCovers.Summit.Tempered.Kernels
