import Gln.GaussianModel.QuaternionForms.Walls.Brackets.Localisation

noncomputable section
namespace QuaternionForms.Walls.Brackets
open Set Filter Topology MeasureTheory
open scoped ENNReal
set_option linter.unusedSectionVars false

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] {H : Set (X → ℝ≥0∞)} {S K : Set X} {φ f g : X → ℝ} {x : X} {d n k : ℕ}
  {μ : Multiset (X → ℝ) → Measure X} {m m' : Multiset (X → ℝ)}

abbrev Fn (X : Type) := (X → ℝ) → Multiset (X → ℝ) → ℝ

def pair (μ : Multiset (X → ℝ) → Measure X) : Fn X := fun φ m => ∫ x, φ x ∂μ m

structure ConcaveProductCombination (H : Set (X → ℝ≥0∞)) (n : ℕ) where
  ι : Type
  [fintype : Fintype ι]
  a : ι → X → ℝ
  m : ι → Multiset (X → ℝ)
  card (i) : (m i).card = n
  ok (i) {φ} : IsTest φ → TestOn (concaveSet H (m i)) (φ * a i)

attribute [instance] ConcaveProductCombination.fintype

def ConcaveProductCombination.act (A : ConcaveProductCombination H n) (T : Fn X) : Fn X := fun φ m => ∑ i, T (φ * A.a i) (A.m i + m)

@[simp] theorem mem_concaveSet_cons : x ∈ concaveSet H (f ::ₘ m) ↔ ConcaveAt H f x ∧ x ∈ concaveSet H m := by simp [concaveSet]

@[simp] theorem mem_concaveSet_add : x ∈ concaveSet H (m + m') ↔ x ∈ concaveSet H m ∧ x ∈ concaveSet H m' := by
  simp [concaveSet, or_imp, forall_and]

@[simp] theorem concaveSet_zero : concaveSet H 0 = univ := by simp [concaveSet]

theorem concaveAt_iff : ConcaveAt H f x ↔ ∀ᶠ K in (boxes H x).smallSets, PolyhedralLimitOn H f K := (eventually_smallSets' fun _ _ s a => PolyhedralLimitOn.mono a s).symm
theorem affineAt_iff : AffineAt H f x ↔ ∀ᶠ K in (boxes H x).smallSets, AffineOn H f K := (eventually_smallSets' fun _ _ s a => AffineOn.mono a s).symm

theorem concaveAt_add (a : ConcaveAt H f x) (b : ConcaveAt H g x) : ConcaveAt H (f + g) x := by
  rw [concaveAt_iff] at *; filter_upwards [a, b] with K a b using a.add b

theorem concaveAt_inf (a : ConcaveAt H f x) (b : ConcaveAt H g x) : ConcaveAt H (f ⊓ g) x := by
  rw [concaveAt_iff] at *; filter_upwards [a, b] with K a b using a.min b

theorem concaveAt_smul {r : ℝ} (p : 0 ≤ r) (a : ConcaveAt H f x) : ConcaveAt H (r • f) x := a.imp fun _ h => ⟨h.1, h.2.const_mul p⟩

theorem concaveAt_congr (a : ConcaveAt H f x) (e : g =ᶠ[boxes H x] f) : ConcaveAt H g x := by
  rw [concaveAt_iff] at *; filter_upwards [a, e.smallSets] with K a b using a.congr b

theorem concaveAt_zero : ConcaveAt H 0 x := (affineAt_const (r := 0)).concaveAt
theorem concaveAt_nhds (a : ConcaveAt H f x) : ∀ᶠ y in 𝓝 x, ConcaveAt H f y := isRegion_concaveAt.isOpen.mem_nhds a
theorem boxes_nhds (a : K ∈ boxes H x) : ∀ᶠ y in 𝓝 x, K ∈ boxes H y := isRegion_interior.isOpen.mem_nhds a
theorem continuousAt_of_concave (a : ConcaveAt H f x) : ContinuousAt f x := a.elim fun _ h => h.2.continuousOn.continuousAt (nhds_le_boxes h.1)

variable [BorelSpace X] [T2Space X]

theorem mul_indicator (t : tsupport φ ⊆ K) : φ * K.indicator 1 = φ := by
  ext x; by_cases h : φ x = 0
  · simp [h]
  · simp [t (subset_closure h)]

theorem pair_eq_setIntegral (s : tsupport φ ⊆ K) : pair μ φ m = ∫ x in K, φ x ∂μ m :=
  (setIntegral_eq_integral_of_forall_compl_eq_zero fun _ h => image_eq_zero_of_notMem_tsupport fun a => h (s a)).symm

section
variable (W : IsWalls H d μ)
include W

theorem pair_measure (m) : IsMeasureOn (pair μ · m) (concaveSet H m) := fun K s k => by
  have := W.innerRegular m
  have : IsFiniteMeasure ((μ m).restrict K) := isFiniteMeasure_restrict.2 (W.finite k s).ne
  exact ⟨(μ m).restrict K, fun _ => 1, this, inferInstance, integrable_const _, fun φ _ u => by simpa using pair_eq_setIntegral u⟩

theorem pair_measure_cons (s : S ⊆ concaveSet H m) (a : ∀ x ∈ S, ConcaveAt H f x) : IsMeasureOn (pair μ · (f ::ₘ m)) S :=
  (pair_measure W _).mono fun x h => mem_concaveSet_cons.2 ⟨a x h, s h⟩

theorem integrable (t : TestOn (concaveSet H m) φ) : Integrable φ (μ m) :=
  t.1.bounded.elim fun _ h => (integrableOn_iff_integrable_of_support_subset subset_closure).1
    (Measure.integrableOn_of_bounded (W.finite t.1.compact t.2).ne t.1.measurable.aestronglyMeasurable (.of_forall h))

theorem restrict_congr (n : MeasurableSet S) (e : ∀ x ∈ S, f =ᶠ[boxes H x] g) : (μ (f ::ₘ m)).restrict S = (μ (g ::ₘ m)).restrict S :=
  (Measure.restrict_congr_meas n).2 fun _ s n => W.congr n fun x h => e x (s h)

theorem pair_congr (t : TestOn S φ) (e : ∀ x ∈ S, f =ᶠ[boxes H x] g) : pair μ φ (f ::ₘ m) = pair μ φ (g ::ₘ m) := by
  simp only [pair_eq_setIntegral subset_rfl, restrict_congr W (isClosed_tsupport φ).measurableSet fun x h => e x (t.2 h)]

theorem pair_add (t : TestOn S φ) (s : S ⊆ concaveSet H m) (a : ∀ x ∈ S, ConcaveAt H f x) (b : ∀ x ∈ S, ConcaveAt H g x) :
    pair μ φ ((f + g) ::ₘ m) = pair μ φ (f ::ₘ m) + pair μ φ (g ::ₘ m) := by
  simp only [pair_eq_setIntegral subset_rfl]
  rw [← integral_add_measure (integrable W (t.mono fun x h => mem_concaveSet_cons.2 ⟨a x h, s h⟩)).restrict
    (integrable W (t.mono fun x h => mem_concaveSet_cons.2 ⟨b x h, s h⟩)).restrict]
  congr 1; ext A n
  simpa [Measure.restrict_apply n] using W.add (n.inter (isClosed_tsupport φ).measurableSet) fun x h => ⟨a x (t.2 h.2), b x (t.2 h.2)⟩

theorem pair_smul {r : ℝ} (p : 0 < r) : pair μ φ (r • f ::ₘ m) = r * pair μ φ (f ::ₘ m) := by
  lift r to NNReal using p.le
  rw [pair, W.smul p, integral_smul_nnreal_measure]; rfl

theorem pair_wall (a : ∀ x ∈ tsupport φ, ConcaveAt H f x ∧ 0 < f x) : pair μ φ ((f ⊓ 0) ::ₘ m) = 0 := by
  rw [pair_eq_setIntegral subset_rfl]
  exact setIntegral_measure_zero _ (measure_mono_null a (W.wall f m))

theorem pair_zero : pair μ φ (0 ::ₘ m) = 0 := by
  simpa using pair_wall W (φ := φ) (m := m) (f := 1) fun x _ => ⟨(affineAt_const (r := 1)).concaveAt, one_pos⟩

end

namespace ConcaveProductCombination

def zero : ConcaveProductCombination H n := ⟨Empty, nofun, nofun, nofun, nofun⟩
instance instNonempty : Nonempty (ConcaveProductCombination H n) := ⟨zero⟩
def one : ConcaveProductCombination H 0 := ⟨Unit, fun _ => 1, fun _ => 0, fun _ => rfl, fun _ _ t => ⟨by simpa, by simp⟩⟩

def single (t : TestOn (concaveSet H m) f) (e : m.card = n) : ConcaveProductCombination H n :=
  ⟨Unit, fun _ => f, fun _ => m, fun _ => e, fun _ _ u => mul_comm f _ ▸ t.mul_test u⟩

def add (A B : ConcaveProductCombination H n) : ConcaveProductCombination H n := ⟨A.ι ⊕ B.ι, Sum.elim A.a B.a, Sum.elim A.m B.m, Sum.rec A.card B.card, Sum.rec A.ok B.ok⟩

theorem testOn (A : ConcaveProductCombination H n) (t : TestOn S φ) (i) : TestOn S (φ * A.a i) := ⟨(A.ok i t.1).1, tsupport_mul_subset_left.trans t.2⟩

theorem testOn_add (A : ConcaveProductCombination H n) (t : TestOn (concaveSet H m) φ) (i) : TestOn (concaveSet H (A.m i + m)) (φ * A.a i) :=
  ⟨(A.ok i t.1).1, fun _ h => mem_concaveSet_add.2 ⟨(A.ok i t.1).2 h, (A.testOn t i).2 h⟩⟩

def comp (A : ConcaveProductCombination H n) (B : ConcaveProductCombination H k) : ConcaveProductCombination H (n + k) :=
  ⟨A.ι × B.ι, fun i => A.a i.1 * B.a i.2, fun i => B.m i.2 + A.m i.1, fun i => by simp [card, add_comm],
    fun i _ t => by simpa only [mul_assoc] using B.testOn_add (A.ok i.1 t) i.2⟩

variable {T : Fn X} (A : ConcaveProductCombination H n) (B : ConcaveProductCombination H k)

@[simp] theorem act_zero : (zero : ConcaveProductCombination H n).act T φ m = 0 := Fintype.sum_empty (ι := Empty) _
@[simp] theorem act_one : (one : ConcaveProductCombination H 0).act T = T := by ext; exact (Fintype.sum_unique (ι := Unit) _).trans (by simp [one])

@[simp] theorem act_single {t : TestOn (concaveSet H m') f} {e : m'.card = n} : (single t e).act T φ m = T (φ * f) (m' + m) :=
  Fintype.sum_unique (ι := Unit) _

@[simp] theorem act_add (B : ConcaveProductCombination H n) : (A.add B).act T φ m = A.act T φ m + B.act T φ m := Fintype.sum_sum_type _

@[simp] theorem act_comp : (A.comp B).act T = A.act (B.act T) := by
  ext; exact (Fintype.sum_prod_type _).trans (by simp [act, comp, mul_assoc, add_assoc])

theorem act_comm : A.act (B.act T) = B.act (A.act T) := by
  ext φ m; exact Finset.sum_comm.trans (Fintype.sum_congr _ _ fun _ => Fintype.sum_congr _ _ fun _ => by rw [mul_right_comm, add_left_comm])

theorem measure (W : IsWalls H d μ) (m) : IsMeasureOn (A.act (pair μ) · m) (concaveSet H m) :=
  measure_sum fun i => measure_of_compact fun K s k =>
    have t := A.testOn_add ((testOn_indicator k).mono s) i
    ⟨_, ((pair_measure W _).map continuous_id t.1 t.2).mono (subset_univ _), fun φ u => by
      rw [Function.comp_id, mul_comm _ φ, ← mul_assoc, mul_indicator u.2]⟩

end ConcaveProductCombination

variable (H) in
def Agree (K : Set X) (T T' : Fn X) : Prop := ∀ ⦃φ m⦄, TestOn (concaveSet H m) φ → tsupport φ ⊆ K → T φ m = T' φ m

variable {T T' : Fn X}

theorem Agree.act (a : Agree H K T T') (A : ConcaveProductCombination H n) : Agree H K (A.act T) (A.act T') := fun _ _ t s =>
  Fintype.sum_congr _ _ fun i => a (A.testOn_add t i) (tsupport_mul_subset_left.trans s)

variable (H μ) in
def Rep (K : Set X) (T : Fn X) : Prop := ∃ A : ConcaveProductCombination H 1, Agree H K (A.act (pair μ)) T

theorem Rep.mul (a : Rep H μ K T) (k : IsCompact K) (c : ContinuousOn f K) : Rep H μ K fun φ => T (φ * f) := by
  obtain ⟨A, a⟩ := a
  refine ⟨(ConcaveProductCombination.single (m := 0) (n := 0) (((testOn_indicator k).mul c).mono (by simp)) Multiset.card_zero).comp A, fun φ m t s => ?_⟩
  rw [ConcaveProductCombination.act_comp, ConcaveProductCombination.act_single, ← mul_assoc, mul_indicator s, zero_add m]
  exact a (((testOn_self t.1).mul (c.mono s)).mono t.2) (tsupport_mul_subset_left.trans s)

theorem Rep.const_mul (W : IsWalls H d μ) (a : Rep H μ K T) (k : IsCompact K) (r : ℝ) : Rep H μ K fun φ m => r * T φ m := by
  obtain ⟨A, a⟩ := a
  obtain ⟨B, b⟩ := Rep.mul (μ := μ) ⟨A, fun _ _ _ _ => rfl⟩ k (continuousOn_const (c := r))
  refine ⟨B, fun φ m t s => (b t s).trans ?_⟩
  dsimp only
  rw [← a t s, ← apply_smul (A.measure W m) t, mul_comm]; rfl

theorem Rep.sub (W : IsWalls H d μ) (a : Rep H μ K T) (k : IsCompact K) (b : Rep H μ K T') : Rep H μ K fun φ m => T φ m - T' φ m := by
  obtain ⟨⟨A, a⟩, B, b⟩ := And.intro a (b.const_mul W k (-1))
  exact ⟨A.add B, fun φ m t s => by simp [a t s, b t s, sub_eq_add_neg]⟩

end QuaternionForms.Walls.Brackets
