import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Gln.GaussianModel.RationalPoints.Construction.Poincare.MomentExpansion

noncomputable section
namespace GaussianFoundations.Points.Construction.Poincare
open MeasureTheory ComplexConjugate Filter Topology Complex
variable {ν ν₀ : Measure Chern} {D d d' : ℝ} {f f' : Chern → ℝ}

structure Gain (ν ν₀ : Measure Chern) (f : Chern → ℝ) (d : ℝ) : Prop where
  left : Integrable f ν
  right : Integrable f ν₀
  eq : ∫ g, f g ∂ν = ∫ g, f g ∂ν₀ + d

namespace Gain

theorem add (h : Gain ν ν₀ f d) (k : Gain ν ν₀ f' d') : Gain ν ν₀ (fun g => f g + f' g) (d + d') :=
  ⟨h.1.add k.1, h.2.add k.2, by rw [integral_add h.1 k.1, integral_add h.2 k.2, h.eq, k.eq]; ring⟩

theorem sub (h : Gain ν ν₀ f d) (k : Gain ν ν₀ f' d') : Gain ν ν₀ (fun g => f g - f' g) (d - d') :=
  ⟨h.1.sub k.1, h.2.sub k.2, by rw [integral_sub h.1 k.1, integral_sub h.2 k.2, h.eq, k.eq]; ring⟩

theorem mul (h : Gain ν ν₀ f d) (c : ℝ) : Gain ν ν₀ (fun g => c * f g) (c * d) :=
  ⟨h.1.const_mul c, h.2.const_mul c, by rw [integral_const_mul, integral_const_mul, h.eq, mul_add]⟩

theorem congr (h : Gain ν ν₀ f d) (e : ∀ g, f g = f' g) (e' : d = d') : Gain ν ν₀ f' d' := funext e ▸ e' ▸ h

end Gain

def Params.gain (t : Params) (m : ℝ) (a₁ a₂ : ℂ) (η' : ℝ) : ℝ :=
  (t.s + normSq a₂ * η') * t.q₂ + (t.a - normSq a₁ * η') * (t.ℓ - t.q₁) + 2 * t.v.re * ((conj a₁ * a₂).re * η' / m - t.φ)

namespace Moments
variable (h : Moments ν ν₀ D) (t : Params) (m : ℝ) (a₁ a₂ : ℂ) (η' : ℝ)
include h

theorem one (p) : Gain ν ν₀ (fun g => g p) 0 :=
  have := h.prob; have := h.prob₀
  ⟨(h.memLp.eval p).integrable one_le_two, (h.memLp₀.eval p).integrable one_le_two, by simp [h.mean]⟩

theorem two (p q : Fin 2 × Fin 3) : Gain ν ν₀ (fun g => g p * g q) (if p.1 ≠ q.1 ∧ p.2 = q.2 then if p.2 = 2 then D / 2 else D else 0) :=
  ⟨(h.memLp.eval p).integrable_mul (h.memLp.eval q), (h.memLp₀.eval p).integrable_mul (h.memLp₀.eval q), h.second p q⟩

theorem f₁ : Gain ν ν₀ (t.f₁ m a₁ a₂ η') 0 :=
  ((((((h.one _).mul _).sub ((h.one _).mul _)).mul _).add (((((h.one _).mul _).add ((h.one _).mul _)).add ((h.one _).mul _)).mul _)).add
    (((((h.one _).mul _).add ((h.one _).mul _)).add ((h.one _).mul _)).mul _)).congr (f := t.f₁ m a₁ a₂ η') (fun _ => rfl) (by simp)

theorem f₂ : Gain ν ν₀ (t.f₂ m a₁ a₂ η') (D * t.gain m a₁ a₂ η') := by
  have r j := (((h.two (0, j) (1, 0)).mul (-t.q₂)).add ((h.two (0, j) (1, 1)).mul (t.ℓ - t.q₁))).add ((h.two (0, j) (1, 2)).mul (2 * t.v.re))
  refine (((((h.two (0, 1) (1, 0)).mul (2 * t.A * t.ℓ)).add (((h.two (0, 0) (0, 1)).sub ((h.two (0, 2) (0, 2)).mul m⁻¹)).mul t.rank)).add
    ((((r 0).mul (-t.s - normSq a₂ * η')).add ((r 1).mul (t.a - normSq a₁ * η'))).add ((r 2).mul (2 * ((conj a₁ * a₂).re * η' / m - t.φ))))).add
    (((h.two (1, 2) (1, 2)).sub (h.two (1, 0) (1, 1))).mul (t.X₀ m a₁ a₂ η'))).congr (fun g => ?_) ?_
  · simp only [Params.f₂, Params.X₁, Params.X₂, Params.r₁, Params.r₂]; ring
  · simp [Params.gain]; ring

end Moments

variable {Ω Ω₀ : Type} [MeasurableSpace Ω] [MeasurableSpace Ω₀] {μ : Measure Ω} {μ₀ : Measure Ω₀} [IsFiniteMeasure μ] [IsFiniteMeasure μ₀]
  {g : Ω → Chern} {γ : Ω₀ → Chern} {η η' : Ω → ℝ} {η₀ η₀' : Ω₀ → ℝ} {c : Ω → ℝ × ℝ × ℂ} {c₀ : Ω₀ → ℝ × ℝ × ℂ} {s s₀ ε m : ℝ}

def IsValue (μ : Measure Ω) (g : Ω → Chern) (η η' : Ω → ℝ) (c : Ω → ℝ × ℝ × ℂ) (t : Params) (m : ℝ) (a₁ a₂ : ℂ) (ε : ℝ) (n : ℕ) (β : ℝ) : Prop :=
  ∃ r : Ω → Chern, Measurable r ∧ (∀ᵐ ω ∂μ, ω ∈ good g η ε n → dist (r ω) (g ω) ≤ 1 / n ^ 3) ∧
    β = ∫ ω in good g η ε n, ((t.scale (n ^ 2)).shift m (r ω)).value m (n * a₁) (n * a₂) (η ω) (η' ω) ((n : ℝ) ^ 2 • c ω) ∂μ

theorem Variables.eventually (h : Variables μ g η η' c s) (t : Params) (a₁ a₂ : ℂ) (hm : m ≠ 0) (pos : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ β, IsValue μ g η η' c t m a₁ a₂ ε n β →
      dist (β / n ^ 4 - (n ^ 4 * ∫ ω, t.f₀ m a₁ a₂ (η' ω) ∂μ + n ^ 2 * ∫ ω, t.f₁ m a₁ a₂ (η' ω) (g ω) ∂μ))
        (∫ ω, t.f₂ m a₁ a₂ (η' ω) (g ω) + t.linear (η ω) (c ω) ∂μ) < 1 := by
  let R (n : ℕ) := {r : Ω → Chern // Measurable r ∧ ∀ᵐ ω ∂μ, ω ∈ good g η ε n → dist (r ω) (g ω) ≤ 1 / n ^ 3}
  have (n : ℕ) : Nonempty (R n) := ⟨g, h.mg, by simp⟩
  have key {p : ∀ n, R n → Prop} (k : ∀ r : ∀ n, R n, ∀ᶠ n in atTop, p n (r n)) : ∀ᶠ n in atTop, ∀ r, p n r :=
    (k fun n => Classical.epsilon (¬p n ·)).mono fun n e r => by_contra fun f => Classical.epsilon_spec (p := (¬p n ·)) ⟨r, f⟩ e
  refine (key (p := fun n r => dist ((∫ ω in good g η ε n, ((t.scale (n ^ 2)).shift m (r.1 ω)).value m (n * a₁) (n * a₂) (η ω) (η' ω) ((n : ℝ) ^ 2 • c ω) ∂μ) /
    n ^ 4 - (n ^ 4 * ∫ ω, t.f₀ m a₁ a₂ (η' ω) ∂μ + n ^ 2 * ∫ ω, t.f₁ m a₁ a₂ (η' ω) (g ω) ∂μ)) _ < 1) fun r =>
    Metric.tendsto_nhds.1 (h.tendsto t a₁ a₂ hm pos (fun n => (r n).2.1) fun n => (r n).2.2) 1 one_pos).mono ?_
  rintro n k β ⟨r, a, b, rfl⟩
  exact k ⟨r, a, b⟩

theorem Params.integral_linear (t : Params) {μ : Measure Ω} (i : Integrable η μ) (j : Integrable c μ) :
    Integrable (fun ω => t.linear (η ω) (c ω)) μ ∧ ∫ ω, t.linear (η ω) (c ω) ∂μ = t.linear (∫ ω, η ω ∂μ) (∫ ω, c ω ∂μ) := by
  let f : (ℝ × ℝ × ℝ × ℂ) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    ⟨⟨fun p => t.linear p.1 p.2, fun _ _ => by simp [linear]; ring⟩, fun _ _ => by simp [linear]; ring⟩
  exact ⟨f.integrable_comp (i.prodMk j), (f.integral_comp_comm (i.prodMk j)).trans (by rw [integral_pair i j]; rfl)⟩

theorem Moments.le (h : Moments ν ν₀ D) (v : Variables μ g η η' c s) (v₀ : Variables μ₀ γ η₀ η₀' c₀ s₀) {ν' : Measure ℝ} [IsFiniteMeasure ν']
    (l : μ.map (fun ω => (g ω, η' ω)) = ν.prod ν') (l₀ : μ₀.map (fun ω => (γ ω, η₀' ω)) = ν₀.prod ν') {t : Params} {a₁ a₂ : ℂ} (hm : m ≠ 0) (pos : 0 < ε)
    (bell : ∃ᶠ n : ℕ in atTop, ∃ β β₀, IsValue μ g η η' c t m a₁ a₂ ε n β ∧ IsValue μ₀ γ η₀ η₀' c₀ t m a₁ a₂ ε n β₀ ∧ β₀ ≤ β + n ^ 4) :
    t.linear (∫ ω, η₀ ω ∂μ₀) (∫ ω, c₀ ω ∂μ₀) ≤ t.linear (∫ ω, η ω ∂μ) (∫ ω, c ω ∂μ) + D * ∫ ω, t.gain m a₁ a₂ (η' ω) ∂μ + 3 := by
  have := h.prob; have := h.prob₀
  have fubini {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {g η η' c s} (v : Variables μ g η η' c s) {ν} [IsProbabilityMeasure ν]
      (l : μ.map (fun ω => (g ω, η' ω)) = ν.prod ν') (f : ℝ → Chern → ℝ) (i : Integrable (fun ω => f (η' ω) (g ω)) μ)
      (k : Continuous fun p : Chern × ℝ => f p.2 p.1) : ∫ ω, f (η' ω) (g ω) ∂μ = ∫ y, ∫ x, f y x ∂ν ∂ν' := by
    have a := (v.mg.prodMk v.mη').aemeasurable (μ := μ)
    rw [← integral_prod_symm (fun p : Chern × ℝ => f p.2 p.1) (l ▸ (integrable_map_measure k.aestronglyMeasurable a).2 i), ← l,
      integral_map a k.aestronglyMeasurable]
  obtain ⟨i₀, i₁, i₂⟩ := v.integrable_f t a₁ a₂ m
  obtain ⟨j₀, j₁, j₂⟩ := v₀.integrable_f t a₁ a₂ m
  have iη : Integrable η' μ := (integrable_const s).mono' v.mη'.aestronglyMeasurable (v.bounds.mono fun _ h => h.2)
  have ig : Integrable (fun ω => D * t.gain m a₁ a₂ (η' ω)) μ := by unfold Params.gain; fun_prop
  have e₀ : ∫ ω, t.f₀ m a₁ a₂ (η' ω) ∂μ = ∫ ω, t.f₀ m a₁ a₂ (η₀' ω) ∂μ₀ := by
    rw [fubini v l (fun y _ => t.f₀ m a₁ a₂ y) i₀ (by fun_prop), fubini v₀ l₀ (fun y _ => t.f₀ m a₁ a₂ y) j₀ (by fun_prop)]; simp
  have e₁ : ∫ ω, t.f₁ m a₁ a₂ (η' ω) (g ω) ∂μ = ∫ ω, t.f₁ m a₁ a₂ (η₀' ω) (γ ω) ∂μ₀ := by
    rw [fubini v l _ i₁ (by fun_prop), fubini v₀ l₀ _ j₁ (by fun_prop)]; simp only [(h.f₁ ..).eq, add_zero]
  have e₂ : ∫ ω, t.f₂ m a₁ a₂ (η' ω) (g ω) - D * t.gain m a₁ a₂ (η' ω) ∂μ = ∫ ω, t.f₂ m a₁ a₂ (η₀' ω) (γ ω) ∂μ₀ := by
    rw [fubini v l (fun y x => t.f₂ m a₁ a₂ y x - D * t.gain m a₁ a₂ y) (i₂.sub ig) (by unfold Params.gain; fun_prop), fubini v₀ l₀ _ j₂ (by fun_prop)]
    congr with y; rw [integral_sub (h.f₂ ..).left (integrable_const _), (h.f₂ ..).eq]; simp
  obtain ⟨n, ⟨β, β₀, b, b₀, le⟩, p, k, k₀⟩ :=
    (bell.and_eventually ((eventually_gt_atTop 0).and ((v.eventually t a₁ a₂ hm pos).and (v₀.eventually t a₁ a₂ hm pos)))).exists
  replace k := abs_lt.1 (k β b); replace k₀ := abs_lt.1 (k₀ β₀ b₀)
  obtain ⟨x, x'⟩ := t.integral_linear v.integrable v.coef
  obtain ⟨y, y'⟩ := t.integral_linear v₀.integrable v₀.coef
  rw [integral_add i₂ x, x', e₀, e₁] at k; rw [integral_add j₂ y, y'] at k₀; rw [integral_sub i₂ ig, integral_const_mul] at e₂
  have : β₀ / n ^ 4 ≤ β / n ^ 4 + 1 := by rw [div_add_one (by positivity)]; gcongr
  linarith [k.2, k₀.1]

end GaussianFoundations.Points.Construction.Poincare
