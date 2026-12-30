import Gln.GaussianModel.QuaternionForms.Threefold.Curve.HilbertSpace
import Gln.GaussianModel.QuaternionForms.Walls.Smooth.Main

noncomputable section
namespace QuaternionForms.Walls
open Set Filter Topology MeasureTheory
open scoped ENNReal ContDiff Quaternion RightActions
namespace Grad
set_option linter.unusedSectionVars false

def reL : ℍ →L[ℝ] ℝ := ⟨QuaternionAlgebra.reₗ _ _ _, Quaternion.continuous_re⟩

def starL : ℍ →L[ℝ] ℍ := ⟨⟨⟨star, star_add⟩, by simp⟩, continuous_star⟩

@[simp] theorem reL_apply (c : ℍ) : reL c = c.re := rfl
@[simp] theorem starL_apply (c : ℍ) : starL c = star c := rfl
theorem abs_re_le (c : ℍ) : |c.re| ≤ ‖c‖ := by simpa [Quaternion.inner_def] using abs_real_inner_le_norm c 1

variable {X κ E F : Type} [MeasurableSpace X] {μ : Measure X}

theorem integrable_herm {u v : X → Vec} (a : MemLp u 2 μ) (b : MemLp v 2 μ) : Integrable (fun x => herm (u x) (v x)) μ :=
  memLp_one_iff_integrable.1 (hermitianFormBilin.memLp_of_bilin 1 a b)

variable [TopologicalSpace X] [BorelSpace X] [T2Space X] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [CompleteSpace F] {K K' S : Set X} {φ f : X → ℝ} {p q : X → E} {L L' : (X → ℝ) → E}

section
variable [IsFiniteMeasure μ] [μ.Regular] {P : X → Prop}

variable (μ) in
theorem exists_compacts (m : MeasurableSet S) : ∃ K : ℕ → Set X, (∀ n, IsCompact (K n) ∧ K n ⊆ S) ∧ ∀ᵐ x ∂μ, x ∈ S → ∃ n, x ∈ K n := by
  choose K s k l using fun n : ℕ => m.exists_isCompact_sdiff_lt (measure_ne_top μ S) (ε := (n : ℝ≥0∞)⁻¹) (by simp)
  exact ⟨K, fun n => ⟨k n, s n⟩, ae_iff.2 <| le_zero_iff.1 <| ge_of_tendsto' ENNReal.tendsto_inv_nat_nhds_zero fun n =>
    (measure_mono fun x h => by simp_all).trans (l n).le⟩

theorem ae_of_compact (o : IsOpen S) (h : ∀ K ⊆ S, IsCompact K → ∀ᵐ x ∂μ.restrict K, P x) : ∀ᵐ x ∂μ, x ∈ S → P x := by
  obtain ⟨K, k, c⟩ := exists_compacts μ o.measurableSet
  filter_upwards [c, ae_all_iff.2 fun n => ae_imp_of_ae_restrict (h _ (k n).2 (k n).1)] with x c h m using (c m).elim h

theorem ae_of_local (h : ∀ x, ¬P x → ∃ V ∈ 𝓝 x, ∀ᵐ y ∂μ, y ∈ V → P y) : ∀ᵐ x ∂μ, P x := by
  have o : IsOpen {x | ∃ V ∈ 𝓝 x, ∀ᵐ y ∂μ, y ∈ V → P y} :=
    isOpen_iff_eventually.2 fun x ⟨V, m, e⟩ => (eventually_mem_nhds_iff.2 m).mono fun y m => ⟨V, m, e⟩
  refine (ae_of_compact (μ := μ) (P := P) o fun K s k => ?_).mono fun x e => by_contra fun n => n (e (h x n))
  refine (ae_restrict_iff' k.measurableSet).2 <| k.induction_on (p := fun K => ∀ᵐ y ∂μ, y ∈ K → P y) (by simp)
    (fun _ _ s e => e.mono fun _ e m => e (s m)) (fun _ _ a b => (a.and b).mono fun _ e m => m.elim e.1 e.2)
    fun x m => (s m).imp fun V e => ⟨mem_nhdsWithin_of_mem_nhds e.1, e.2⟩

end

theorem memLp_test (t : IsTest φ) : MemLp φ ⊤ μ :=
  t.bounded.elim fun C b => memLp_top_of_bound t.measurable.aestronglyMeasurable C (.of_forall b)

theorem memLp_smul {r} (k : IsCompact K) (c : ContinuousOn f K) (m : MemLp p r (μ.restrict K)) : MemLp (fun x => f x • p x) r (μ.restrict K) :=
  (k.exists_bound_of_continuousOn c).elim fun C b =>
    (memLp_top_of_bound (c.aestronglyMeasurable k.measurableSet) C (ae_restrict_of_forall_mem k.measurableSet b)).smul m

theorem smul_test_eq_zero (s : tsupport φ ⊆ K) (x) (n : x ∉ K) : φ x • p x = 0 := by
  rw [image_eq_zero_of_notMem_tsupport (mt (@s x) n), zero_smul]

theorem integrable_test (t : IsTest φ) (s : tsupport φ ⊆ K) (i : IntegrableOn p K μ) : Integrable (fun x => φ x • p x) μ :=
  IntegrableOn.integrable_of_forall_notMem_eq_zero (Integrable.smul_of_top_right i (memLp_test t)) (smul_test_eq_zero s)

theorem tsupport_indicator (k : IsClosed K) (s : S ⊆ K) : tsupport (S.indicator φ) ⊆ K := closure_minimal (support_indicator_subset.trans s) k

theorem integral_indicator_smul (m : MeasurableSet S) : ∫ x, S.indicator (1 : X → ℝ) x • p x ∂μ = ∫ x in S, p x ∂μ := by
  rw [← integral_indicator m]
  congr with x
  by_cases h : x ∈ S <;> simp [h]

structure Dens (μ : Measure X) (K : Set X) (L : (X → ℝ) → E) (p : X → E) : Prop where
  compact : IsCompact K
  integrable : IntegrableOn p K μ
  eq {φ : X → ℝ} : IsTest φ → tsupport φ ⊆ K → L φ = ∫ x, φ x • p x ∂μ

theorem exists_dens (m : IsMeasureOn L S) (k : IsCompact K) (s : K ⊆ S) : ∃ μ p, Dens μ K L p :=
  let ⟨μ, p, _, _, i, e⟩ := m K s k
  ⟨μ, p, k, i.integrableOn, e _⟩

namespace Dens

theorem empty (m : IsMeasureOn L S) : Dens μ ∅ L p :=
  ⟨isCompact_empty, integrableOn_empty, fun _ s => by simp [tsupport_eq_empty_iff.1 (subset_empty_iff.1 s), m.apply_zero]⟩

theorem sum [Fintype κ] {L : κ → (X → ℝ) → E} {p : κ → X → E} (k : IsCompact K) (d : ∀ a, Dens μ K (L a) (p a)) :
    Dens μ K (∑ a, L a ·) (∑ a, p a ·) := ⟨k, integrable_finsetSum _ fun a _ => (d a).integrable, fun t s => by
  simp only [Finset.smul_sum, integral_finsetSum _ fun a _ => integrable_test t s (d a).integrable, (d _).eq t s]⟩

variable (d : Dens μ K L p)
include d

theorem mono (k : IsCompact K') (s : K' ⊆ K) : Dens μ K' L p := ⟨k, d.integrable.mono_set s, fun t u => d.eq t (u.trans s)⟩

theorem of_eq (e : ∀ φ, IsTest φ → tsupport φ ⊆ K → L' φ = L φ) : Dens μ K L' p := ⟨d.compact, d.integrable, fun t s => (e _ t s).trans (d.eq t s)⟩

theorem congr (e : ∀ᵐ x ∂μ.restrict K, p x = q x) : Dens μ K L q := ⟨d.compact, d.integrable.congr e, fun t s => (d.eq t s).trans <|
  integral_congr_ae <| (ae_imp_of_ae_restrict e).mono fun x e => by by_cases h : x ∈ K <;> simp only [e, h, smul_test_eq_zero s x, not_false_eq_true]⟩

theorem add (e : Dens μ K L' q) : Dens μ K (fun φ => L φ + L' φ) fun x => p x + q x := ⟨d.compact, d.integrable.add e.integrable, fun t s => by
  simp only [smul_add, integral_add (integrable_test t s d.integrable) (integrable_test t s e.integrable), d.eq t s, e.eq t s]⟩

theorem clm (T : E →L[ℝ] F) : Dens μ K (fun φ => T (L φ)) fun x => T (p x) := ⟨d.compact, T.integrable_comp d.integrable, fun t s => by
  simp [d.eq t s, ← T.integral_comp_comm (integrable_test t s d.integrable)]⟩

theorem mul (c : ContinuousOn f K) : Dens μ K (fun φ => L fun x => φ x * f x) fun x => f x • p x :=
  ⟨d.compact, d.integrable.continuousOn_smul c d.compact, fun t s =>
    (d.eq (t.mul_continuousOn (c.mono s)) (tsupport_mul_subset_left.trans s)).trans (by simp [mul_smul])⟩

theorem indicator (m : MeasurableSet S) (s : S ⊆ K) : L (S.indicator 1) = ∫ x in S, p x ∂μ :=
  (d.eq (isTest_indicator m s d.compact) (tsupport_indicator d.compact.isClosed s)).trans (integral_indicator_smul m)

theorem unique (e : Dens μ K L q) : ∀ᵐ x ∂μ.restrict K, p x = q x := d.integrable.ae_eq_of_forall_setIntegral_eq _ _ e.integrable fun S m _ => by
  have n := m.inter d.compact.measurableSet
  rw [Measure.restrict_restrict m, ← d.indicator n inter_subset_right, e.indicator n inter_subset_right]

theorem union (e : Dens μ K' L p) (m : IsMeasureOn L (K ∪ K')) : Dens μ (K ∪ K') L p := by
  refine ⟨d.compact.union e.compact, d.integrable.union e.integrable, fun {φ} t s => ?_⟩
  have a := t.mul (isTest_indicator d.compact.measurableSet subset_rfl d.compact)
  have b := t.mul (isTest_indicator (e.compact.measurableSet.diff d.compact.measurableSet) sdiff_subset e.compact)
  have u : tsupport (φ * K.indicator 1) ⊆ K := tsupport_mul_subset_right.trans (tsupport_indicator d.compact.isClosed subset_rfl)
  have v : tsupport (φ * (K' \ K).indicator 1) ⊆ K' := tsupport_mul_subset_right.trans (tsupport_indicator e.compact.isClosed sdiff_subset)
  have : φ = φ * K.indicator 1 + φ * (K' \ K).indicator 1 := funext fun x => by
    have (n : φ x ≠ 0) := s (subset_closure n)
    by_cases h : x ∈ K <;> by_cases h' : x ∈ K' <;> simp_all
  rw [this, m.apply_add a b (u.trans subset_union_left) (v.trans subset_union_right), d.eq a u, e.eq b v,
    ← integral_add (integrable_test a u d.integrable) (integrable_test b v e.integrable)]
  simp only [Pi.add_apply, add_smul]

omit d in
theorem nonneg {L} (d : Dens μ K L f) (h : ∀ φ, IsTest φ → tsupport φ ⊆ K → 0 ≤ φ → 0 ≤ L φ) : ∀ᵐ x ∂μ.restrict K, 0 ≤ f x :=
  ae_nonneg_of_forall_setIntegral_nonneg d.integrable fun S m _ => by
    have n := m.inter d.compact.measurableSet
    rw [Measure.restrict_restrict m, ← d.indicator n inter_subset_right]
    exact h _ (isTest_indicator n inter_subset_right d.compact) (tsupport_indicator d.compact.isClosed inter_subset_right) (indicator_nonneg (by simp))

end Dens
end Grad
end QuaternionForms.Walls
