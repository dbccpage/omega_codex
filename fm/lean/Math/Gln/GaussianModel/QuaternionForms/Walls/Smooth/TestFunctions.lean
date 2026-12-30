import Gln.GaussianModel.QuaternionForms.Walls.Smooth.PartitionOfUnity
import Gln.GaussianModel.QuaternionForms.Walls.Smooth.CoordinateChange

noncomputable section
namespace QuaternionForms.Walls
open Set Filter Topology MeasureTheory
open scoped ENNReal ContDiff

variable {X X' X'' κ : Type} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace X''] {H H₁ : Set (X → ℝ≥0∞)} {H' : Set (X' → ℝ≥0∞)}
  {H'' : Set (X'' → ℝ≥0∞)} {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {x : X} {K U V : Set X} {f g φ ψ : X → ℝ} {u w : X → F} {h : X → ℝ≥0∞} {r : ℝ} {q : Form X} {c c' : Multiset (Form X)} {π : X' → X}

open Elem

theorem Elem.continuousOn_smooth (a : SmoothOn H u K) : ContinuousOn u K := fun x m => (a x m).continuousAt.continuousWithinAt

theorem Elem.mul_eq_mul (e : ∀ x ∈ tsupport φ, f x = g x) : (fun x => φ x * f x) = fun x => φ x * g x :=
  funext fun x => mul_eq_mul_left_iff.2 (or_iff_not_imp_right.2 fun n => e x (subset_tsupport φ n))

set_option linter.unusedSectionVars false
variable [MeasurableSpace X] [BorelSpace X] [T2Space X] [MeasurableSpace X'] [BorelSpace X'] [T2Space X']

@[simp] theorem isTest_zero : IsTest (0 : X → ℝ) := ⟨measurable_const, ⟨0, by simp⟩, .zero⟩
theorem IsTest.of_continuous (k : Continuous φ) (s : HasCompactSupport φ) : IsTest φ := ⟨k.measurable, k.bounded_above_of_compact_support s, s⟩

theorem isTest_indicator (m : MeasurableSet U) (s : U ⊆ K) (k : IsCompact K) : IsTest (U.indicator 1) :=
  ⟨measurable_const.indicator m, ⟨1, fun x => by by_cases i : x ∈ U <;> simp [i]⟩, .intro k fun x n => indicator_of_notMem (mt (@s x) n) _⟩

theorem IsTest.add (a : IsTest φ) (b : IsTest ψ) : IsTest (φ + ψ) :=
  let ⟨_, r⟩ := a.bounded
  let ⟨_, s⟩ := b.bounded
  ⟨a.measurable.add b.measurable, ⟨_, fun x => (abs_add_le ..).trans (add_le_add (r x) (s x))⟩, a.compact.add b.compact⟩

theorem IsTest.mul_bounded (a : IsTest φ) (m : Measurable f) (b : ∀ x ∈ tsupport φ, |f x| ≤ r) : IsTest (φ * f) := by
  obtain ⟨s, l⟩ := a.bounded
  refine ⟨a.measurable.mul m, ⟨|s| * |r|, fun x => ?_⟩, a.compact.mul_right⟩
  by_cases i : x ∈ tsupport φ
  · grw [Pi.mul_apply, abs_mul, (l x).trans (le_abs_self s), (b x i).trans (le_abs_self r)]
  · simp [image_eq_zero_of_notMem_tsupport i, mul_nonneg]

theorem IsTest.smul (a : IsTest φ) : IsTest (r • φ) := by
  convert a.mul_bounded (measurable_const (a := r)) fun _ _ => le_rfl using 1
  exact funext fun _ => mul_comm ..

theorem IsTest.mul (a : IsTest φ) (b : IsTest ψ) : IsTest (φ * ψ) := b.bounded.elim fun _ l => a.mul_bounded b.measurable fun x _ => l x

theorem IsTest.mul_continuousOn (a : IsTest φ) (k : ContinuousOn f (tsupport φ)) : IsTest (φ * f) := by
  classical
  obtain ⟨r, b⟩ := a.compact.exists_bound_of_continuousOn k
  convert a.mul_bounded (r := r) (k.measurable_piecewise (continuousOn_const (c := 0)) (isClosed_tsupport φ).measurableSet)
    fun x i => by simpa [i] using b x i using 1
  exact mul_eq_mul (by simp +contextual)

theorem IsTest.mul_smoothOn (a : IsTest φ) (k : SmoothOn H f (tsupport φ)) : IsTest (φ * f) := a.mul_continuousOn (continuousOn_smooth k)

theorem IsTest.comp (a : IsTest φ) (p : IsProperMap π) : IsTest (φ ∘ π) :=
  ⟨a.measurable.comp p.continuous.measurable, a.bounded.imp fun _ b _ => b _,
    (p.isCompact_preimage a.compact).of_isClosed_subset (isClosed_tsupport _) (tsupport_comp_subset_preimage φ p.continuous)⟩

theorem Tests.mul_smoothOn (a : Tests H φ c) (k : SmoothOn H f (tsupport φ)) : Tests H (φ * f) c :=
  ⟨a.toIsTest.mul_smoothOn k, fun q m x i => a.smooth q m x (tsupport_mul_subset_left i)⟩

theorem Tests.comap (a : Tests H φ c) (p : Pulls π H' H) (k : IsProperMap π) : Tests H' (φ ∘ π) (c.map (.comap π)) :=
  ⟨a.toIsTest.comp k, Multiset.forall_mem_map_iff.2 fun q m _ i => (a.smooth q m _ (tsupport_comp_subset_preimage φ p.continuous i)).comap p⟩

@[simp] theorem tests_zero_iff_isTest : Tests H φ 0 ↔ IsTest φ := ⟨Tests.toIsTest, fun a => ⟨a, by simp⟩⟩

@[simp] theorem tests_cons_iff : Tests H φ (q ::ₘ c) ↔ (∀ x ∈ tsupport φ, q.SmoothAt H x) ∧ Tests H φ c :=
  ⟨fun a => (Multiset.forall_mem_cons.1 a.smooth).imp_right (.mk a.1), fun a => ⟨a.2.1, Multiset.forall_mem_cons.2 ⟨a.1, a.2.2⟩⟩⟩

@[simp] theorem tests_singleton_iff : Tests H φ {q} ↔ (∀ x ∈ tsupport φ, q.SmoothAt H x) ∧ IsTest φ := by
  rw [← Multiset.cons_zero, tests_cons_iff, tests_zero_iff_isTest]

@[simp] theorem tests_add_iff : Tests H φ (c + c') ↔ Tests H φ c ∧ Tests H φ c' := by
  induction c using Multiset.induction with
  | empty => simpa using Tests.toIsTest
  | cons q c e => simp [e, and_assoc]

theorem IsBump.isTest (b : IsBump H φ U) : IsTest φ :=
  let ⟨_, _, k, _, s⟩ := b.compact
  .of_continuous (continuous_iff_continuousAt.2 fun x => (b.smooth x).continuousAt) (k.of_isClosed_subset (isClosed_tsupport _) s)

theorem IsBump.tsupport_subset (b : IsBump H φ U) : tsupport φ ⊆ U := b.compact.elim fun _ k => k.2.2.2.trans k.1

theorem Elem.carries_mul (k : Carries H φ f) : φ * f = f := funext fun x => by
  by_cases e : φ x = 1
  · simp [e]
  · simp [((k.zero e).filter_mono nhds_le_boxes).eq_of_nhds]

theorem Carries.isTest_right (k : Carries H φ f) : IsTest f := carries_mul k ▸ k.toIsTest.mul_smoothOn k.smooth
theorem Carries.tsupport_subset (k : Carries H φ f) : tsupport f ⊆ tsupport φ := carries_mul k ▸ tsupport_mul_subset_left

theorem exists_carries [Boxed H] (k : HasCompactSupport f) (a : SmoothOn H f (tsupport f)) (m : ∀ x ∈ tsupport f, U ∈ boxes H x) :
    ∃ φ, IsBump H φ U ∧ Carries H φ f := by
  obtain ⟨φ, b, o⟩ := exists_bump k m
  refine ⟨φ, b, b.isTest, fun x _ => a.smoothAt k x, fun {x} n => ?_⟩
  obtain m | ⟨y, m, e⟩ := boxes_dichotomy H k x
  · exact mem_of_superset m fun _ => image_eq_zero_of_notMem_tsupport
  · exact (n ((o y m).filter_mono (nhds_le_boxes.trans e.ge)).eq_of_nhds).elim

end QuaternionForms.Walls
