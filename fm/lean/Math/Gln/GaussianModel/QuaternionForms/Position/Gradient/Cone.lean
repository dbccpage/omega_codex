import Gln.GaussianModel.QuaternionForms.Position.Nahm.SeparatedPotentials
import Gln.GaussianModel.QuaternionForms.Threefold.Curve.Main
import Gln.GaussianModel.QuaternionForms.Walls.Smooth.Main

noncomputable section
namespace QuaternionForms.Position
open Set Function Filter Topology MeasureTheory Walls
open scoped ENNReal ContDiff Quaternion RightActions
set_option linter.unusedSectionVars false

variable {C X : Type} [TopologicalSpace C] [MeasurableSpace C] [Layered C] [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [T2Space X]
  [SigmaCompactSpace X] {H : Set (X → ℝ≥0∞)} [Boxed H] {V : Set X} {Y : Cut H V} (G : Y.Gradient) (π : X → C)

def eta : X → Vec := G.d fun x => level (π x)

structure Covers : Prop where
  curve : Y.IsCurve
  measurable : Measurable π
  continuousOn : ContinuousOn π V
  compact {K : Set ℝ} : IsCompact K → IsCompact {x ∈ V | level (π x) ∈ K}
  affine {x} : x ∈ V → AffineAt H (fun x => Real.exp (level (π x))) x
  tendsto {x} : x ∈ V → Tendsto (fun x => level (π x)) (boxes H x) (𝓝 (level (π x)))
  map : (G.μ.withDensity fun x => .ofReal (Real.exp (level (π x)) * ‖eta G π x‖ ^ 2)).map π = vol C

variable (H V) in
structure Sm (f : C → ℝ) : Prop where
  continuous : Continuous f
  smooth : SmoothOn H (fun x => f (π x)) V

structure Has (f : C → ℝ) (u : C → ℍ) : Prop extends Sm H V π f where
  continuous' : Continuous u
  eq : ∀ᵐ x ∂G.μ, G.d (fun x => f (π x)) x = eta G π x <• u (π x)

variable {G π} {f g : C → ℝ} {u w : C → ℍ} {α : ℝ → ℝ} {K : Set ℝ}

theorem Sm.add (a : Sm H V π f) (b : Sm H V π g) : Sm H V π fun a => f a + g a := ⟨a.1.add b.1, fun x m => (a.2 x m).add (b.2 x m)⟩
theorem Sm.mul (a : Sm H V π f) (b : Sm H V π g) : Sm H V π fun a => f a * g a := ⟨a.1.mul b.1, fun x m => (a.2 x m).mul (b.2 x m)⟩
theorem Sm.const (r : ℝ) : Sm H V π fun _ => r := ⟨continuous_const, fun _ _ => smoothAt_const⟩

theorem op_smul_smul (v : Vec) (r : ℝ) (c : ℍ) : v <• (r • c) = r • (v <• c) := by rw [MulOpposite.op_smul, smul_assoc]

theorem Has.add (a : Has G π f u) (b : Has G π g w) : Has G π (fun a => f a + g a) fun a => u a + w a := by
  refine ⟨a.1.add b.1, a.2.add b.2, ?_⟩
  filter_upwards [G.ae_mem, a.eq, b.eq, G.add (fun x => f (π x)) fun x => g (π x)] with x m p q r
  exact (r (a.smooth x m) (b.smooth x m)).1.trans (by simp [p, q, add_smul])

theorem Has.mul (a : Has G π f u) (b : Has G π g w) : Has G π (fun a => f a * g a) fun a => f a • w a + g a • u a := by
  refine ⟨a.1.mul b.1, (a.1.1.smul b.2).add (b.1.1.smul a.2), ?_⟩
  filter_upwards [G.ae_mem, a.eq, b.eq, G.mul (fun x => f (π x)) fun x => g (π x)] with x m p q r
  exact (r (a.smooth x m) (b.smooth x m)).1.trans (by simp [p, q, add_smul])

theorem smoothAt_log {l : X → ℝ} {x} (a : AffineAt H (fun x => Real.exp (l x)) x) : SmoothAt H l x := by
  simpa using a.smoothAt.comp_of_eventually Real.contDiffOn_log isOpen_compl_singleton (by simp)

theorem d_comp_log (G : Y.Gradient) {l : X → ℝ} (a : ∀ x ∈ V, AffineAt H (fun x => Real.exp (l x)) x) (s : ContDiff ℝ ∞ α) : ∀ᵐ x ∂G.μ,
    G.d (fun x => α (l x)) x = deriv α (l x) • G.d l x ∧ G.Δ (fun x => α (l x)) x = (deriv (deriv α) (l x) - deriv α (l x)) * ‖G.d l x‖ ^ 2 := by
  filter_upwards [G.ae_mem, G.comp l isOpen_univ s.contDiffOn, G.comp l isOpen_univ Real.contDiff_exp.contDiffOn, G.Δ_affine (Real.exp ∘ l)] with x m p q r
  have p := p (smoothAt_log (a x m)) (by simp)
  have q := (q (smoothAt_log (a x m)) (by simp)).2
  simp [r (a x m), ← mul_add] at q
  exact ⟨p.1, p.2.trans (by linear_combination deriv α (l x) * q)⟩

namespace Covers
variable (c : Covers G π)
include c

theorem rad (s : ContDiff ℝ ∞ α) : Has G π (fun a => α (level a)) fun a => (deriv α (level a) : ℝ) :=
  ⟨⟨s.continuous.comp continuous_level, fun _ m => (smoothAt_log (c.affine m)).comp s⟩,
    Quaternion.continuous_coe.comp ((smooth_deriv s).continuous.comp continuous_level),
    (d_comp_log G (fun _ => c.affine) s).mono fun _ h => h.1.trans Vec.op_smul_coe.symm⟩

theorem const (r : ℝ) : Has G π (fun _ => r) fun _ => 0 := by simpa using c.rad (contDiff_const (c := r))

theorem measurable_weight : Measurable fun x => ENNReal.ofReal (Real.exp (level (π x)) * ‖eta G π x‖ ^ 2) := by
  have := c.measurable; unfold eta; fun_prop

theorem integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : C → E} (m : AEStronglyMeasurable φ (vol C)) :
    ∫ x, (Real.exp (level (π x)) * ‖eta G π x‖ ^ 2) • φ (π x) ∂G.μ = ∫ a, φ a ∂vol C := by
  rw [← c.map] at m ⊢
  rw [integral_map c.measurable.aemeasurable m, integral_withDensity_eq_integral_toReal_smul c.measurable_weight (by simp [-ENNReal.ofReal_mul])]
  congr with x; rw [ENNReal.toReal_ofReal (by positivity)]

theorem integrable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : C → E} (m : Integrable φ (vol C)) :
    Integrable (fun x => (Real.exp (level (π x)) * ‖eta G π x‖ ^ 2) • φ (π x)) G.μ := by
  rw [← c.map] at m
  refine ((integrable_withDensity_iff_integrable_smul' c.measurable_weight (by simp [-ENNReal.ofReal_mul])).1 (m.comp_measurable c.measurable)).congr ?_
  filter_upwards with x; rw [ENNReal.toReal_ofReal (by positivity)]; rfl

theorem unique (a : Has G π f u) (b : Has G π f w) : u = w := by
  refine (a.2.ae_eq_iff_eq (vol C) b.2).1 ?_
  rw [EventuallyEq, ← c.map, ae_map_iff c.measurable.aemeasurable (isClosed_eq a.2 b.2).measurableSet, ae_withDensity_iff c.measurable_weight]
  filter_upwards [a.eq, b.eq] with x p q n
  exact by_contra fun z => n (by simp [(smul_eq_zero.1 ((sub_smul ..).trans (sub_eq_zero.2 (p.symm.trans q)))).resolve_left (by simpa [sub_eq_zero])])

theorem congr (p : Has G π f u) (q : Has G π g w) {a : C} (h : ∀ᶠ x in 𝓝 (level a), ∀ b, level b = x → f b = g b) : u a = w a := by
  obtain ⟨χ, k, s, -, pos, -⟩ := exists_cutoff h
  have e (b) : χ (level b) * f b = χ (level b) * g b := by by_cases z : χ (level b) = 0; exacts [by simp [z], by rw [s (subset_closure z) b rfl]]
  have := (c.rad k.smooth).mul p
  simp only [e] at this
  simpa [h.self_of_nhds a rfl, pos.ne'] using congrFun (c.unique this ((c.rad k.smooth).mul q)) a

theorem boxes_congr {x} (m : x ∈ V) (h : ∀ᶠ τ in 𝓝 (level (π x)), ∀ b, level b = τ → g b = f b) :
    (fun x => f (π x)) =ᶠ[boxes H x] fun x => g (π x) := ((c.tendsto m).eventually h).mono fun _ h => (h _ rfl).symm

theorem d_supp (k : IsClosed K) (s : Supp K f) : ∀ᵐ x ∂G.μ, level (π x) ∉ K → G.d (fun x => f (π x)) x = 0 := by
  filter_upwards [G.ae_mem, G.congr (fun x => f (π x)) fun _ => 0, G.const 0] with x m p q n
  exact (p (c.boxes_congr (g := fun _ => 0) m (mem_of_superset (k.compl_mem_nhds n) fun _ n b e => (s b (e ▸ n)).symm))).1.trans q.1

theorem glue (h : ∀ τ, ∃ g w, Has G π g w ∧ ∀ᶠ x in 𝓝 τ, ∀ a, level a = x → g a = f a ∧ w a = u a) : Has G π f u := by
  choose g w h e using h
  have near (a : C) := (continuous_level.continuousAt.eventually (e (level a))).mono fun b h => h b rfl
  obtain ⟨T, k, cov⟩ := TopologicalSpace.countable_cover_nhds fun τ => (e τ).eventually_nhds
  refine ⟨⟨continuous_iff_continuousAt.2 fun a => (h _).1.1.continuousAt.congr ((near a).mono fun _ => And.left),
    fun x m => ((h _).smooth x m).congr (c.boxes_congr m ((e _).mono fun _ e b l => (e b l).1))⟩,
    continuous_iff_continuousAt.2 fun a => (h _).2.continuousAt.congr ((near a).mono fun _ => And.right), ?_⟩
  filter_upwards [G.ae_mem, (ae_ball_iff k).2 fun τ _ => (h τ).eq.and (G.congr (fun x => f (π x)) fun x => g τ (π x))] with x m p
  obtain ⟨τ, t, n⟩ := mem_iUnion₂.1 (cov.ge (mem_univ (level (π x))))
  rw [((p τ t).2 (c.boxes_congr m (Eventually.mono n fun _ e b l => (e b l).1))).1, (p τ t).1, (Eventually.self_of_nhds n _ rfl).2]

theorem green (a : Sm H V π f) (k : IsCompact K) (s : Supp K f) {h : X → ℝ} (b : ∀ x ∈ V, level (π x) ∈ K → SmoothAt H h x) :
    Integrable (fun x => herm (G.d (fun x => f (π x)) x) (G.d h x)) G.μ ∧
      ∫ x, herm (G.d (fun x => f (π x)) x) (G.d h x) ∂G.μ = (-∫ x, f (π x) * G.Δ h x ∂G.μ : ℝ) :=
  (G.green c.curve (c.compact k) (fun _ => And.left) (fun x m => a.2 x m.1) (fun x m => b x m.1 m.2)
    (G.ae_mem.mono fun _ m n => s _ fun k => n ⟨m, k⟩)).imp_right And.right

theorem green_affine (a : Sm H V π f) (k : IsCompact K) (s : Supp K f) {h : X → ℝ} (b : ∀ x ∈ V, level (π x) ∈ K → AffineAt H h x) :
    Integrable (fun x => herm (G.d (fun x => f (π x)) x) (G.d h x)) G.μ ∧ ∫ x, herm (G.d (fun x => f (π x)) x) (G.d h x) ∂G.μ = 0 := by
  refine (c.green a k s fun x m n => (b x m n).smoothAt).imp_right fun e => e.trans ?_
  rw [integral_eq_zero_of_ae]; · simp
  filter_upwards [G.ae_mem, G.Δ_affine h] with x m p
  by_cases n : level (π x) ∈ K
  exacts [by simp [p (b x m n)], by simp [s _ n]]

theorem laplacian {ι : Type} [Fintype ι] {e : ι → ℍ} {p : ι → C → ℝ} {w : ι → C → ℍ} (b : Has G π g fun a => ∑ i, p i a • e i)
    (q : ∀ i, Has G π (p i) (w i)) (a : Sm H V π f) (k : IsCompact K) (s : Supp K f) :
    (∫ x, f (π x) * G.Δ (fun x => g (π x)) x ∂G.μ : ℝ) =
      ∫ a, f a • Real.exp (-level a) • ∑ i, (star (w i a) * e i - p i a • e i) ∂vol C := by
  have r (i) := (c.rad (α := fun τ => Real.exp (-τ)) (by fun_prop)).mul (q i)
  have z (i) := c.green_affine (a.mul (r i).1) k (fun a n => by simp [s a n]) fun _ m _ => c.affine m
  obtain ⟨i, main⟩ := c.green a k s fun x m _ => b.smooth x m
  have int : Integrable (fun a => f a • Real.exp (-level a) • ∑ i, (star (w i a) * e i - p i a • e i)) (vol C) := by
    have := a.1; have := fun i => (q i).1.1; have := fun i => (q i).2
    exact Continuous.integrable_of_hasCompactSupport (by fun_prop) (s.compact k).smul_right
  have zero := integral_finsetSum (μ := G.μ) .univ fun i _ => (z i).1.mul_const (e i)
  simp only [fun i => integral_mul_const_of_integrable (c := e i) (z i).1, fun i => (z i).2, zero_mul, Finset.sum_const_zero] at zero
  rw [← c.integral int.1, ← neg_add_eq_zero, ← Quaternion.coe_neg, ← main, ← integral_add i (c.integrable int), ← zero]
  refine integral_congr_ae ?_
  filter_upwards [G.ae_mem, b.eq, (c.rad Real.contDiff_exp).eq, ae_all_iff.2 fun i => (r i).eq.and
    (G.mul (fun x => f (π x)) fun x => Real.exp (-level (π x)) * p i (π x))] with x m b t h
  have h (i) := ((h i).2 (a.2 x m) ((r i).smooth x m)).1.trans congr(_ • $((h i).1) + _)
  simp only [Pi.mul_def] at h
  simp only [h, b, t, herm_op_smul, Finset.mul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [add_herm, smul_herm, op_smul_herm, herm_self, Real.deriv_exp, (hasDerivAt_neg' _).exp.deriv, star_add, Quaternion.star_smul, mul_smul_comm,
    Quaternion.star_coe, Quaternion.mul_coe_eq_smul, Quaternion.coe_mul_eq_smul, add_mul, smul_mul_assoc, smul_add]
  simp only [Real.exp_neg]
  match_scalars <;> field_simp

end Covers
end QuaternionForms.Position
