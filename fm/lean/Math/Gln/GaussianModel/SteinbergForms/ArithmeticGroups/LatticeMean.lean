import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.Lattice.HaarMeasure
import Mathlib.Probability.ConditionalProbability

noncomputable section

namespace SteinbergForms

open Filter Topology MeasureTheory Function
open scoped Pointwise

variable {Λ X H : Type*} [Group Λ] [Group X] [TopologicalSpace X] [Group H] [TopologicalSpace H] (d : Λ →* X)

class IsLattice : Prop where
  injective : Injective d
  finite {C} : IsCompact C → (d ⁻¹' C).Finite
  cocompact : ∃ C, IsCompact C ∧ ∀ x, ∃ γ, d γ * x ∈ C

namespace IsLattice

theorem map [l : IsLattice d] (e : X ≃ₜ* H) {f : Λ →* H} (h : ∀ γ, e (d γ) = f γ) : IsLattice f where
  injective a b k := l.injective (e.injective (by rwa [h, h]))
  finite c := (l.finite (e.toHomeomorph.isCompact_preimage.2 c)).subset fun γ m => by rwa [Set.mem_preimage, ← h] at m
  cocompact := by
    obtain ⟨C, c, k⟩ := l.cocompact
    exact ⟨_, c.image (map_continuous e), fun x => (k (e.symm x)).imp fun γ m => ⟨_, m, by simp [h]⟩⟩

variable [IsTopologicalGroup X]

theorem exists_classes [l : IsLattice d] {C : Set X} (c : IsCompact C) :
    ∃ T : Set Λ, T.Finite ∧ ∃ K, IsCompact K ∧ ∀ γ x, x⁻¹ * d γ * x ∈ C → ∃ δ, δ * γ * δ⁻¹ ∈ T ∧ d δ * x ∈ K := by
  obtain ⟨K, k, h⟩ := l.cocompact
  exact ⟨_, l.finite ((k.mul c).mul k.inv), K, k, fun γ x m => (h x).imp fun δ p =>
    ⟨⟨_, Set.mul_mem_mul p m, _, Set.inv_mem_inv.2 p, by simp [mul_assoc]⟩, p⟩⟩

section

variable (f : Λ →* H) [l : IsLattice (d.prod f)]

omit [IsTopologicalGroup X] in
theorem finite₂ {C C'} (h : IsCompact C) (h' : IsCompact C') : {γ | d γ ∈ C ∧ f γ ∈ C'}.Finite := l.finite (h.prod h')

omit [IsTopologicalGroup X] in
theorem cocompact₂ : ∃ C C', IsCompact C ∧ IsCompact C' ∧ ∀ g s, ∃ γ, d γ * g ∈ C ∧ f γ * s ∈ C' := by
  obtain ⟨C, c, h⟩ := l.cocompact
  exact ⟨_, _, c.image continuous_fst, c.image continuous_snd, fun g s => (h (g, s)).imp fun _ m => ⟨⟨_, m, rfl⟩, _, m, rfl⟩⟩

theorem eventually_eq [IsTopologicalGroup H] [LocallyCompactSpace X] {Y : Type*} [TopologicalSpace Y] [T1Space Y] {φ : X → Y} (t : Continuous φ)
    (e : ∀ g x, φ (g * x * g⁻¹) = φ x) {C} (c : IsCompact C) (a) : ∀ᶠ x in 𝓝 a, ∀ γ g s, g⁻¹ * d γ * g = x → s⁻¹ * f γ * s ∈ C → φ (d γ) = φ a := by
  obtain ⟨V, v, m⟩ := exists_compact_mem_nhds a
  obtain ⟨T, k, _, -, h⟩ := exists_classes (d.prod f) (v.prod c)
  filter_upwards [m, (k.inter_of_left {γ | φ a ≠ φ (d γ)}).eventually_all.2 fun γ p => t.continuousAt.eventually_ne p.2]
  rintro _ p q γ g s rfl r
  obtain ⟨δ, u, -⟩ := h γ (g, s) ⟨p, r⟩
  by_contra z
  exact q _ ⟨u, by simpa [e] using Ne.symm z⟩ (by simpa [e] using e g⁻¹ (d γ))

end

variable [MeasureSpace X] [BorelSpace X] [T2Space X] [SecondCountableTopology X] [Countable Λ] [l : IsLattice d]

theorem exists_domain : ∃ s, MeasurableSet s ∧ IsCompact (closure s) ∧ ∀ x, ∃! γ, d γ * x ∈ s := by
  obtain ⟨C, c, k⟩ := l.cocompact
  obtain ⟨s, p, m, u⟩ := SteinbergRankThree.Haar.exists_domain d l.injective (fun _ => l.finite) c k
  exact ⟨s, m, c.closure_of_subset p, u⟩

def domain : Set X := (exists_domain d).choose

def prob : Measure X := (volume (domain d))⁻¹ • volume.restrict (domain d)

def Periodic {α : Type*} (f : X → α) : Prop := ∀ γ x, f (d γ * x) = f x

def Mixing (l : Filter X) : Prop := ∀ f ψ : X → ℝ, Periodic d f → Measurable f → (∃ C, ∀ x, |f x| ≤ C) → Integrable ψ →
  Tendsto (fun a => ∫ x, f (x * a) * ψ x) l (𝓝 ((∫ x, f x ∂prob d) * ∫ x, ψ x))

set_option linter.unusedSectionVars false

theorem isFundamentalDomain_of {s : Set X} (m : MeasurableSet s) (h : ∀ x, ∃! γ, d γ * x ∈ s) : IsFundamentalDomain d.range s :=
  .mk' m.nullMeasurableSet fun x => by
    obtain ⟨γ, p, u⟩ := h x
    exact ⟨⟨_, γ, rfl⟩, p, by rintro ⟨_, δ, rfl⟩ q; obtain rfl := u δ q; rfl⟩

theorem isFundamentalDomain : IsFundamentalDomain d.range (domain d) :=
  isFundamentalDomain_of d (exists_domain d).choose_spec.1 (exists_domain d).choose_spec.2.2

instance countable_range : Countable d.range := (Set.countable_range d).to_subtype

variable [(volume : Measure X).IsHaarMeasure]

instance : IsProbabilityMeasure (prob d) := ProbabilityTheory.cond_isProbabilityMeasure_of_finite
  ((isFundamentalDomain d).measure_ne_zero (NeZero.ne _)) (measure_ne_top_of_subset subset_closure (exists_domain d).choose_spec.2.1.measure_ne_top)

variable {d} in
theorem Periodic.integral_mul_right [(volume : Measure X).IsMulRightInvariant] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : X → V}
    (h : Periodic d f) (a) : ∫ x, f (x * a) ∂prob d = ∫ x, f x ∂prob d := by
  have k := isFundamentalDomain_of d (s := (· * a) ⁻¹' domain d) (measurable_mul_const a (exists_domain d).choose_spec.1) fun x => by
    simp only [Set.mem_preimage, mul_assoc]; exact (exists_domain d).choose_spec.2.2 (x * a)
  rw [prob, integral_smul_measure, integral_smul_measure, (isFundamentalDomain d).setIntegral_eq k,
    (measurePreserving_mul_right volume a).setIntegral_preimage_emb (measurableEmbedding_mulRight a)]
  rintro ⟨_, γ, rfl⟩ x
  exact (congrArg f (mul_assoc ..)).trans (h γ _)

theorem lintegral_tsum {f : X → ENNReal} (h : Measurable f) : ∫⁻ x, ∑' γ, f (d γ * x) ∂prob d = (volume (domain d))⁻¹ * ∫⁻ x, f x := by
  rw [prob, lintegral_smul_measure, (isFundamentalDomain d).lintegral_eq_tsum'', ← (MonoidHom.ofInjective l.injective).toEquiv.tsum_eq,
    MeasureTheory.lintegral_tsum (f := fun γ x => f (d γ * x)) fun γ => (h.comp (measurable_const_mul _)).aemeasurable]
  rfl

end IsLattice

end SteinbergForms
