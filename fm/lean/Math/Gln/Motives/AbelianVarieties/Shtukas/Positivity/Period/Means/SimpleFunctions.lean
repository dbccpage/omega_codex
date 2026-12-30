import Gln.Motives.AbelianVarieties.Shtukas.Positivity.Defs
import Gln.Motives.AbelianVarieties.Shtukas.Basic.AlmostAllPlaces
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace ShtukaTheory.Positive
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory Filter Topology Set
variable {W : HeightedPlaceSystem} {α β γ : Type*}

namespace Colours
variable {X : Colours W} {N N' : Subgroup GalQ}

theorem Simple.const (a : α) : X.Simple ⊤ fun _ => a :=
  ⟨inferInstance, isOpen_univ, fun _ _ _ _ => trivial, fun _ _ _ _ => rfl, finite_range_const, fun _ _ => .const _⟩

theorem Simple.measurableSet {C : X.Γ → α} (h : X.Simple N C) (σ : GalQ) (P : α → Prop) :
    MeasurableSet {g | P (C (g, σ))} := by
  convert (h.finite.inter_of_left {a | P a}).measurableSet_biUnion fun a _ => h.measurable σ a
  ext g
  simp only [mem_iUnion]
  exact ⟨fun p => ⟨_, ⟨mem_range_self _, p⟩, rfl⟩, by rintro ⟨_, p, rfl⟩; exact p.2⟩

theorem Simple.comp {C : X.Γ → α} (h : X.Simple N C) (f : α → β) : X.Simple N fun z => f (C z) :=
  ⟨h.normal, h.isOpen, h.unram, fun g σ τ m => congrArg f (h.level g σ τ m), range_comp f C ▸ h.finite.image f,
    fun σ a => h.measurableSet σ (f · = a)⟩

theorem Simple.pair {C : X.Γ → α} {C' : X.Γ → β} (h : X.Simple N C) (k : X.Simple N' C') :
    X.Simple (N ⊓ N') fun z => (C z, C' z) :=
  have := h.normal
  have := k.normal
  ⟨inferInstance, h.isOpen.inter k.isOpen, fun v σ a b => ⟨h.unram v σ a b, k.unram v σ a b⟩,
    fun g σ τ m => Prod.ext (h.level g σ τ m.1) (k.level g σ τ m.2), (h.finite.prod k.finite).subset (range_pair_subset _ _),
    fun σ a => by simpa only [Prod.ext_iff, setOf_and] using (h.measurable σ a.1).inter (k.measurable σ a.2)⟩

theorem Simple.translate {C : X.Γ → α} (h : X.Simple N C) (a b : X.Γ) : X.Simple N fun z => C (a * z * b) :=
  ⟨h.normal, h.isOpen, h.unram, fun g σ τ m => (by
    simpa [Prod.mul_def, mul_assoc] using h.level (a.1 * g * b.1) (a.2 * σ * b.2) _ (h.normal.conj_mem' τ m b.2)), h.finite.subset (range_comp_subset_range _ C),
    fun σ c => (show Continuous fun g => a.1 * g * b.1 by fun_prop).measurable (h.measurable (a.2 * σ * b.2) c)⟩

theorem Simple.measurableSet_simple_colour {C : X.Γ → α} (h : X.Simple N C) (P : α → Prop) : MeasurableSet {ω | P (C (X.lab ω))} := by
  have : Finite (GalQ ⧸ N) := N.quotient_finite_of_isOpen h.isOpen
  have := QuotientGroup.discreteTopology h.isOpen
  have e (ω) : C (X.g ω, (W.frob ω : GalQ ⧸ N).out) = C (X.lab ω) := by
    obtain ⟨τ, e⟩ := QuotientGroup.mk_out_eq_mul N (W.frob ω)
    exact e ▸ h.level _ _ _ τ.2
  convert MeasurableSet.iUnion fun c : GalQ ⧸ N =>
    (W.measurable_frob ((isOpen_discrete {c}).preimage QuotientGroup.continuous_mk).measurableSet).inter
      (X.measurable (h.measurableSet c.out P))
  ext ω
  simp [e]

variable (X) in
def Visible (C : W.Place → α) : Prop :=
  ∃ (N : Subgroup GalQ) (D : ℕ → X.Γ → α), (∀ q, X.Simple N (D q)) ∧ ∀ ω, C ω = D (W.char ω) (X.lab ω)

variable {C : W.Place → α} {C' : W.Place → β}

theorem Visible.char (f : ℕ → α) : X.Visible fun ω => f (W.char ω) := ⟨⊤, fun q _ => f q, fun _ => .const _, fun _ => rfl⟩

theorem Visible.const (a : α) : X.Visible fun _ => a := .char fun _ => a

theorem Visible.comp (h : X.Visible C) (f : α → β) : X.Visible fun ω => f (C ω) :=
  let ⟨N, _, s, e⟩ := h
  ⟨N, _, fun q => (s q).comp f, fun ω => congrArg f (e ω)⟩

theorem Visible.comp₂ (h : X.Visible C) (k : X.Visible C') (f : α → β → γ) : X.Visible fun ω => f (C ω) (C' ω) :=
  let ⟨_, _, s, e⟩ := h
  let ⟨_, _, s', e'⟩ := k
  ⟨_, _, fun q => ((s q).pair (s' q)).comp fun a => f a.1 a.2, fun ω => congrArg₂ f (e ω) (e' ω)⟩

theorem Visible.measurableSet (h : X.Visible C) (P : α → Prop) : MeasurableSet {ω | P (C ω)} := by
  obtain ⟨N, D, s, e⟩ := h
  convert MeasurableSet.iUnion fun q => (W.measurableSet_char (· = q)).inter ((s q).measurableSet_simple_colour P)
  ext ω
  simp [e]

theorem Visible.measurable [MeasurableSpace α] (h : X.Visible C) : Measurable C := fun A _ => h.measurableSet (· ∈ A)

theorem Visible.step [Zero α] (h : X.Visible C) (T : Finset ℕ) (hT : ∀ q ∈ T, q.Prime ∧ X.q₀ ≤ q)
    (z : ∀ ω, W.char ω ∉ T → C ω = 0) : X.Step C :=
  let ⟨N, D, s, e⟩ := h
  ⟨T, N, D, hT, s, fun ω => by split_ifs with m; exacts [e ω, z ω m]⟩

namespace Step
variable [Zero α] [Zero β] [Zero γ]

theorem visible (h : X.Step C) : X.Visible C := by
  obtain ⟨T, N, D, -, s, e⟩ := h
  exact ⟨N, _, fun q => (s q).comp fun a => if q ∈ T then a else 0, e⟩

theorem supp (h : X.Step C) : ∃ T : Finset ℕ, (∀ q ∈ T, q.Prime ∧ X.q₀ ≤ q) ∧ ∀ ω, W.char ω ∉ T → C ω = 0 :=
  let ⟨T, _, _, p, _, e⟩ := h
  ⟨T, p, fun ω m => (e ω).trans (if_neg m)⟩

theorem zero : X.Step fun _ => (0 : α) := (Visible.const _).step ∅ (by simp) fun _ _ => rfl

theorem map (h : X.Step C) (f : α → β) (z : f 0 = 0) : X.Step fun ω => f (C ω) :=
  let ⟨T, p, e⟩ := h.supp
  (h.visible.comp f).step T p fun ω m => by rw [e ω m, z]

theorem map₂ (h : X.Step C) (k : X.Step C') (f : α → β → γ) (z : f 0 0 = 0) : X.Step fun ω => f (C ω) (C' ω) :=
  let ⟨T, p, e⟩ := h.supp
  let ⟨T', p', e'⟩ := k.supp
  (h.visible.comp₂ k.visible f).step (T ∪ T') (Finset.forall_mem_union.2 ⟨p, p'⟩) fun ω m => by
    rw [Finset.notMem_union] at m
    rw [e ω m.1, e' ω m.2, z]

theorem finite_range (h : X.Step C) : (range C).Finite := by
  obtain ⟨T, N, D, -, s, e⟩ := h
  refine ((T.finite_toSet.biUnion fun q _ => (s q).finite).insert 0).subset ?_
  rintro _ ⟨ω, rfl⟩
  rw [e]
  split_ifs with m
  exacts [.inr (mem_biUnion m (mem_range_self _)), .inl rfl]

theorem integrable {f : W.Place → ℝ} (h : X.Step f) : Integrable f := by
  obtain ⟨T, p, e⟩ := h.supp
  obtain ⟨B, b⟩ := h.finite_range.isBounded.exists_norm_le
  refine (integrableOn_finset_iUnion (s := T) (t := fun q => {ω | W.char ω = q}).2 fun q m => ?_).integrable_of_forall_notMem_eq_zero
    fun ω m => e ω (by simpa using m)
  have := W.isProbability_above (.inr (p q m).1)
  exact Integrable.of_bound (μ := W.above q) h.visible.measurable.aestronglyMeasurable B (.of_forall fun ω => b _ ⟨ω, rfl⟩)

end Step
end Colours

structure ColourProbabilityWeights (X : Colours W) where
  means : X.Means
  d : W.Place → ℝ
  nonneg (ω) : 0 ≤ d ω
  simple : X.Step d
  total : ∫ ω, d ω = 1

namespace ColourProbabilityWeights
variable {X : Colours W} (w : ColourProbabilityWeights X)

def law : Measure W.Place := volume.withDensity fun ω => .ofReal (w.d ω)

def avg {Ω : Type} (s : ℝ) (C : W.Place → W.Flag Ω) : W.Flag Ω := ((s⁻¹ : ℝ) • (X.hn fun ω => ((s * w.d ω : ℝ) • C ω)))

instance : IsProbabilityMeasure w.law := ⟨by
  rw [law, withDensity_apply _ .univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal w.simple.integrable (.of_forall w.nonneg), w.total, ENNReal.ofReal_one]⟩

theorem measurable : Measurable w.d := w.simple.visible.measurable

theorem integral_law (f : W.Place → ℝ) : ∫ ω, f ω ∂w.law = ∫ ω, w.d ω * f ω := by
  rw [law, integral_withDensity_eq_integral_toReal_smul w.measurable.ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (w.nonneg _), smul_eq_mul]

theorem ae_ne_zero : ∀ᵐ ω ∂w.law, w.d ω ≠ 0 :=
  (ae_withDensity_iff w.measurable.ennreal_ofReal).2 (.of_forall fun _ a b => a (by simp [b]))

theorem exists_ne_zero : ∃ ω, w.d ω ≠ 0 := w.ae_ne_zero.exists

theorem integrable_law {f : W.Place → ℝ} (h : X.Step f) : Integrable f w.law :=
  let ⟨B, b⟩ := h.finite_range.isBounded.exists_norm_le
  .of_bound h.visible.measurable.aestronglyMeasurable B (.of_forall fun ω => b _ ⟨ω, rfl⟩)

theorem nonempty (h : X.Means) : Nonempty (ColourProbabilityWeights X) := by
  obtain ⟨q, le, p⟩ := Nat.exists_infinite_primes X.q₀
  refine ⟨h, {ω | W.char ω = q}.indicator 1, indicator_nonneg (by simp), Colours.Visible.step ?_ {q} (by simp [*])
    (by simp +contextual), ?_⟩
  · convert Colours.Visible.char (X := X) fun r => if r = q then (1 : ℝ) else 0
    simp [indicator_apply]
  · have := W.isProbability_above (.inr p)
    rw [integral_indicator (W.measurableSet_char (· = q))]
    exact (integral_const (μ := W.above q) (1 : ℝ)).trans (by simp)

end ColourProbabilityWeights
end ShtukaTheory.Positive
