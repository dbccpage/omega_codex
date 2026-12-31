import Gln.GaussianModel.QuaternionForms.Walls.Smooth.ChainRule

noncomputable section
namespace QuaternionForms.Walls
open Set Filter Topology MeasureTheory
open scoped ENNReal ContDiff

variable {X X' X'' κ : Type} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace X''] {H H₁ : Set (X → ℝ≥0∞)} {H' : Set (X' → ℝ≥0∞)}
  {H'' : Set (X'' → ℝ≥0∞)} {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {x : X} {K U V : Set X} {f g φ ψ : X → ℝ} {u w : X → F} {h : X → ℝ≥0∞} {r : ℝ} {q : Form X} {c c' : Multiset (Form X)} {π : X' → X}

set_option linter.unusedSectionVars false
variable [MeasurableSpace X] [BorelSpace X] [T2Space X] [MeasurableSpace X'] [BorelSpace X'] [T2Space X']
variable [Boxed H]
open Elem

namespace Rules
variable {I : (X → ℝ) → Multiset (Form X) → ℝ} (C : Rules H I) {f' g' : X → ℝ}
include C

theorem binor_identity (t : Tests H φ (.mul f g ::ₘ .mul f' g' ::ₘ c)) :
    I φ (.mul f g ::ₘ .mul f' g' ::ₘ c) + I φ (.mul f g' ::ₘ .mul f' g ::ₘ c) + I φ (.mul f f' ::ₘ .mul g g' ::ₘ c) = 0 := by
  obtain ⟨a, t⟩ := tests_cons_iff.1 t
  obtain ⟨b, t⟩ := tests_cons_iff.1 t
  let S : AddSubsemigroup (X → ℝ) := ⟨{f | SmoothOn H f (tsupport φ)}, fun a b x i => (a x i).add (b x i)⟩
  have T (f g : S) {c} (t : Tests H φ c) : Tests H φ (.mul f g ::ₘ c) := tests_cons_iff.2 ⟨fun x i => ⟨f.2 x i, g.2 x i⟩, t⟩
  suffices ∀ B : S → S → S → S → ℝ, (∀ f g h k, B f g h k = B g f h k) → (∀ f g h k, B f g h k = B h k f g) →
      (∀ f f' g h k, B (f + f') g h k = B f g h k + B f' g h k) → (∀ f, B f f f f = 0) → ∀ f g h k, B f g h k + B f k h g + B f h g k = 0 from
    this (fun f g h k => I φ (.mul f g ::ₘ .mul h k ::ₘ c)) (fun f g h k => C.mul_comm (T f g (T h k t)))
      (fun _ _ _ _ => congrArg _ (Multiset.cons_swap ..)) (fun f f' g h k => C.mul_add (T h k t) f.2 f'.2 g.2) (fun f => C.parallel (T f f t))
      ⟨f, fun x i => (a x i).1⟩ ⟨g, fun x i => (a x i).2⟩ ⟨f', fun x i => (b x i).1⟩ ⟨g', fun x i => (b x i).2⟩
  intro B s w a₁ z f g h k
  have s' f g h k : B f g h k = B f g k h := by rw [w, s, w]
  have a₂ f f' g h k : B g (f + f') h k = B g f h k + B g f' h k := by rw [s, a₁, s f, s f']
  have a₃ f f' g h k : B h k (f + f') g = B h k f g + B h k f' g := by rw [w, a₁, w f, w f']
  have a₄ f f' g h k : B h k g (f + f') = B h k g f + B h k g f' := by rw [w, a₂, w g, w g]
  have e f g := (z (f + g)).trans (z f).symm
  have e₃ f g h := z (f + g + h)
  have e₄ := z (f + g + h + k)
  have e₂ := And.intro (And.intro (e f g) (And.intro (e f h) (e f k))) (And.intro (e g h) (And.intro (e g k) (e h k)))
  replace e₃ := And.intro (And.intro (e₃ f g h) (e₃ f g k)) (And.intro (e₃ f h k) (e₃ g h k))
  simp only [a₁, a₂, a₃, a₄, z] at e₂ e₃ e₄
  simp only [s, s', w] at e₂ e₃ e₄ ⊢
  linarith

theorem green (k : Carries H φ f) (b : SmoothOn H g (tsupport φ)) (e : AreHessians H c (tsupport φ)) :
    I φ (.mul f g ::ₘ c) = -I f (.hess g ::ₘ c) := by
  have t : Tests H φ c := ⟨k.1, fun q m x i => (e q m x i).smoothAt⟩
  have l : Carries H φ (f * g) := ⟨k.1, fun x i => (k.smooth x i).mul (b x i), fun n => (k.zero n).mono (by simp +contextual)⟩
  have z := C.parts (g := 1) l (fun _ _ => smoothAt_const) e
  rw [C.hess_affine (h := 1) ⟨l.isTest_right, fun q m x i => t.smooth q m x (l.tsupport_subset i)⟩ fun _ _ => affineAt_const, mul_one,
    C.hess_mul t k.smooth b, carries_mul k] at z
  linarith [C.parts k b e]

theorem cauchy (a : Tests H φ {.sq f}) (b : Tests H ψ {.sq g}) (p : IsCut H c (tsupport φ ∪ tsupport ψ)) :
    I (φ * ψ) (.mul f g ::ₘ c) ^ 2 ≤ I (φ * φ) (.sq f ::ₘ c) * I (ψ * ψ) (.sq g ::ₘ c) := by
  obtain ⟨a, s⟩ := tests_singleton_iff.1 a
  obtain ⟨b, t⟩ := tests_singleton_iff.1 b
  let K := tsupport φ ∩ tsupport ψ
  have k : IsCompact K := s.compact.inter t.compact
  have pos {χ f} (t : IsTest χ) (l : 0 ≤ χ) (a : ∀ x ∈ tsupport χ, SmoothAt H f x ∧ x ∈ tsupport φ ∪ tsupport ψ) : 0 ≤ I χ (.sq f ::ₘ c) :=
    C.nonneg t l (Multiset.forall_mem_cons.2 ⟨fun x i => ⟨rfl, (a x i).1⟩, fun q m x i => p q m x (a x i).2⟩)
  have M {q U} (a : ∀ x ∈ U, q.SmoothAt H x ∧ x ∈ tsupport φ ∪ tsupport ψ) : IsMeasureOn (I · (q ::ₘ c)) U :=
    (C.measure _).mono fun x i => Multiset.forall_mem_cons.2 ⟨(a x i).1, fun q m => (p q m x (a x i).2).smoothAt⟩
  have le {χ f} (t : IsTest χ) (a : ∀ x ∈ tsupport χ, (Form.sq f).SmoothAt H x ∧ x ∈ tsupport φ ∪ tsupport ψ) :
      I (K.indicator (χ * χ)) (.sq f ::ₘ c) ∈ Icc 0 (I (χ * χ) (.sq f ::ₘ c)) := by
    have s {U : Set X} : tsupport (U.indicator (χ * χ)) ⊆ tsupport χ := tsupport_indicator_subset.trans tsupport_mul_subset_left
    have t {U} (m : MeasurableSet U) := isTest_restrict (t.mul t) m
    have l {U} (m : MeasurableSet U) := pos (t m) (indicator_nonneg fun _ _ => mul_self_nonneg _) fun x i => (a x (s i)).imp_left And.left
    have e := (M a).apply_add (t k.measurableSet) (t k.measurableSet.compl) s s
    rw [indicator_self_add_compl] at e
    exact ⟨l k.measurableSet, by linarith [l k.measurableSet.compl]⟩
  have l := le s fun x i => ⟨a x i, .inl i⟩
  have l' := le t fun x i => ⟨b x i, .inr i⟩
  refine le_trans ?_ (mul_le_mul l.2 l'.2 l'.1 (l.1.trans l.2))
  obtain ⟨μ, -, -, e⟩ := exists_densities (κ := Bool × Bool) (fun i => M (q := .mul (cond i.1 f g) (cond i.2 f g)) (U := K) fun x m =>
    ⟨by rcases i with ⟨_ | _, _ | _⟩ <;> simp [(a x m.1).1, (b x m.2).1], .inl m.1⟩) fun _ => k
  obtain ⟨A, -, iA, eA⟩ := e (true, true)
  obtain ⟨B, -, iB, eB⟩ := e (true, false)
  obtain ⟨D, -, iD, eD⟩ := e (false, false)
  simp only [Bool.cond_true, Bool.cond_false] at eA eB eD
  have lin {A B D : X → ℝ} (a : Integrable A μ) (b : Integrable B μ) (d : Integrable D μ) (r : ℝ) :
      ∫ x, r * (r * A x) - 2 * r * B x + D x ∂μ = r * (r * ∫ x, A x ∂μ) - 2 * r * ∫ x, B x ∂μ + ∫ x, D x ∂μ := by
    simp (disch := fun_prop) only [integral_add, integral_sub, integral_const_mul]
  have z (r : ℝ) : ∀ᵐ x ∂μ, x ∈ K → 0 ≤ r * (r * A x) - 2 * r * B x + D x := by
    refine ae_imp_of_ae_restrict (ae_nonneg_of_forall_setIntegral_nonneg (.restrict (by fun_prop)) fun U m _ => ?_)
    have t := isTest_indicator (m.inter k.measurableSet) inter_subset_right k
    have s := tsupport_indicator_subset_of (φ := 1) (inter_subset_right (s := U)) k
    have a x i := (a x (s i).1).1
    have b x i := (b x (s i).2).1
    have d x i : SmoothAt H (r • f) x := smoothAt_const.mul (a x i)
    have T : Tests H _ c := ⟨t, fun q m x i => (p q m x (.inl (s i).1)).smoothAt⟩
    have l := pos (f := r • f - g) t (indicator_nonneg (by simp)) fun x i => ⟨(d x i).sub (b x i), .inl (s i).1⟩
    rw [C.sq_sub T d b, C.mul_smul T a d, C.mul_comm (tests_cons_iff.2 ⟨fun x i => ⟨a x i, d x i⟩, T⟩), C.mul_smul T a a, C.mul_smul T a b,
      eA _ t s, eB _ t s, eD _ t s, ← mul_assoc 2, ← lin (integrable_smul t iA) (integrable_smul t iB) (integrable_smul t iD)] at l
    rw [Measure.restrict_restrict m, ← integral_indicator_smul (m.inter k.measurableSet)]
    convert l using 3
    simp only [smul_eq_mul]
    ring
  have j {χ} := tsupport_indicator_subset_of (φ := χ) le_rfl k
  have s' := isTest_restrict (s.mul s) k.measurableSet
  have t' := isTest_restrict (t.mul t) k.measurableSet
  have disc {a b d : ℝ} (l : ∀ r, 0 ≤ r * (r * a) - 2 * r * b + d) : b ^ 2 ≤ a * d := by
    linarith [show (-2 * b) ^ 2 - 4 * a * d ≤ 0 from discrim_le_zero fun r => by linarith [l r]]
  refine disc fun r => ?_
  rw [eA _ s' j, eD _ t' j, eB _ (s.mul t) (subset_inter tsupport_mul_subset_left tsupport_mul_subset_right),
    ← lin (integrable_smul s' iA) (integrable_smul (s.mul t) iB) (integrable_smul t' iD)]
  refine integral_nonneg_of_ae ((ae_all_iff.2 fun r : ℚ => z r).mono fun x z => ?_)
  by_cases i : x ∈ K
  · have z (r : ℝ) : 0 ≤ r * (r * A x) - 2 * r * B x + D x :=
      Rat.denseRange_cast.induction_on r (isClosed_le continuous_const (by fun_prop)) (z · i)
    simp only [indicator_of_mem i, Pi.mul_apply, smul_eq_mul, Pi.zero_apply]
    generalize ψ x = y
    refine (dense_compl_singleton (0 : ℝ)).denseRange_val.induction_on y (isClosed_le continuous_const (by fun_prop)) fun ⟨y, (n : y ≠ 0)⟩ => ?_
    exact (mul_nonneg (sq_nonneg y) (z (r * φ x / y))).trans_eq (by field_simp)
  · obtain n | n := not_and_or.1 i <;> simp [i, image_eq_zero_of_notMem_tsupport n]

end Rules

end QuaternionForms.Walls
