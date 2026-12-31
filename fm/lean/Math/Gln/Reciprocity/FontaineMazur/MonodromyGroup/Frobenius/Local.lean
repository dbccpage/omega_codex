import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Frobenius.Separated
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Frobenius.Density

noncomputable section

open Filter Topology Real Set MeasureTheory MetricLattice

namespace FontaineMazurTheory.Monodromy

namespace LocalStep

open Metric

variable {Λ : DepthSpace} {G : Ground Λ} {X Y K : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {𝔪 : Measure X} [IsProbabilityMeasure 𝔪] [𝔪.IsOpenPosMeasure] [MetricSpace Y] {rel : X → X → Y} [Group K] [CompactGroup K]
  [MulAction K X] [ContinuousSMul K X] [IsIsometricSMul K X] {J : Type*} {F : Filter J} {e : J → Λ} {V : ∀ j, Spectrum (e j)}
  (𝒰 : Ultrafilter (Σ j, (V j).X)) {t t' : J → ℝ} {a b a' b' : J → G.Sub} {M N M' N' : J → Set X → G.Sub} {g g' : K}

structure Clean (F : Filter J) (e : J → Λ) (𝔪 : Measure X) (M : J → Set X → G.Sub) : Prop where
  grading : AsympGrading F 𝔪 M
  good : ∀ {t : J → ℝ}, (∀ j, 0 < t j) → ∀ {A B}, MeasurableSet A → MeasurableSet B → Good F (fun j => t j • e j) (M · A) (M · B)

def Null (t : J → ℝ) (a b : J → G.Sub) : Prop := ∀ ε > (0 : ℝ), ∀ᶠ v in 𝒰.toFilter, (V v.1).dens (t v.1) (a v.1) (b v.1) v.2 ≤ ε

def Meets (t : J → ℝ) (M N : J → Set X → G.Sub) (x y : X) : Prop := ∀ r > 0, ¬Null 𝒰 t (M · (closedBall x r)) (N · (closedBall y r)ᶜ)

def Carries (t : J → ℝ) (M N : J → Set X → G.Sub) (g : K) : Prop :=
  ∀ ⦃A B⦄, IsClosed A → IsClosed B → (∀ x ∈ A, g • x ∉ B) → Null 𝒰 t (M · A) (N · Bᶜ)

variable (X) in
structure Tests where
  source : ℕ → Set X
  target : ℕ → Set X
  closed : ∀ n, IsClosed (source n) ∧ IsClosed (target n)
  small : ∀ x y, ∀ r > 0, ∃ n, (source n ∈ 𝓝 x ∧ source n ⊆ closedBall x r) ∧ target n ∈ 𝓝 y ∧ target n ⊆ closedBall y r

omit [MeasurableSpace X] [BorelSpace X] in
variable (X) in
theorem nonempty_testData : Nonempty (Tests X) := by
  obtain ⟨U, all⟩ := countable_iff_exists_subset_range.1 (TopologicalSpace.countable_countableBasis X)
  have small (x : X) {r : ℝ} (pos : 0 < r) : ∃ n, closure (U n) ∈ 𝓝 x ∧ closure (U n) ⊆ closedBall x r := by
    obtain ⟨W, basic, mem, sub⟩ := (TopologicalSpace.isBasis_countableBasis X).mem_nhds_iff.1 (closedBall_mem_nhds x pos)
    obtain ⟨n, rfl⟩ := all basic
    exact ⟨n, mem_of_superset ((TopologicalSpace.isBasis_countableBasis X).mem_nhds basic mem) subset_closure,
      closure_minimal sub isClosed_closedBall⟩
  refine ⟨fun n => closure (U n.unpair.1), fun n => closure (U n.unpair.2), fun _ => ⟨isClosed_closure, isClosed_closure⟩, fun x y r pos => ?_⟩
  obtain ⟨m, a⟩ := small x pos
  obtain ⟨n, b⟩ := small y pos
  exact ⟨m.pair n, by simpa only [Nat.unpair_pair] using ⟨a, b⟩⟩

def Tests.Selects (T : Tests X) {e : Λ} (V : Spectrum e) (t : ℝ) (M N : Set X → G.Sub) (k : ℕ) (s : V.X → K) : Prop :=
  ∀ v, let fits := Fits (fun n => {g : K | ∀ x ∈ T.source n, g • x ∉ T.target n}) fun n => V.dens t (M (T.source n)) (N (T.target n)ᶜ) v
    ∀ m < k, (∃ g, fits m g) → fits m (s v)

variable {𝒰} (h𝒰 : (𝒰 : Filter _) ≤ most F fun j => (V j).μ) (ht : ∀ j, 0 < t j)
include h𝒰

theorem at_place {R : ∀ j, (V j).X → Prop} (h : ∀ j, ∀ᵐ x ∂(V j).μ, R j x) : ∀ᶠ v in 𝒰.toFilter, R v.1 v.2 := h𝒰 (most_of_ae (.of_forall h))

theorem at_index {R : J → Prop} (h : ∀ᶠ j in F, R j) : ∀ᶠ v in 𝒰.toFilter, R v.1 := h𝒰 (tendsto_most.eventually h)

include ht

theorem Null.of_le (h : ∀ j, a j ≤ b j) : Null 𝒰 t a b := fun _ pos =>
  (at_place h𝒰 fun j => (V j).dens_le (a j) (b j) (ht j)).mono fun _ k => k.trans ((relVal_nonpos_iff.2 (h _)).trans pos.le)

theorem Null.mono (h : Null 𝒰 t a' b') (ha : AsympLE F a a') (hb : AsympLE F b' b) : Null 𝒰 t a b := fun ε pos => by
  have pos : 0 < ε / 3 := by positivity
  filter_upwards [h _ pos, at_index h𝒰 (ha.eventually_le pos), at_index h𝒰 (hb.eventually_le pos),
    at_place h𝒰 fun j => (V j).dens_le_add (a j) (b j) (a' j) (b' j) (ht j)] with v _ _ _ _ using by linarith

theorem Good.at_most (h : Good F (fun j => t j • e j) a b) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ v in 𝒰.toFilter, relVal (a v.1) (b v.1) - (V v.1).dens (t v.1) (a v.1) (b v.1) v.2 ≤ ε := by
  have k (j) := (V j).isDensity_contact (a j) (b j) (ht j)
  refine h𝒰 ((tendsto_most_of_integral (fun j => (k j).1) (fun j => ((V j).dens_le (a j) (b j) (ht j)).mono fun _ => sub_nonneg.2)
    fun η hη => (h η hη).mono fun j h => le_of_mul_le_mul_left ((k j).total.ge.trans (h.trans_eq ?_)) (ht j)).eventually_le_const pos)
  simp only [size_smul, Spectrum.real_univ]; ring

theorem null_or_null [G.SplitPlaces] (h : Small F (fun j => (2 * t j) • e j) fun j =>
    lengthMod ((2 * t j) • e j) (G.tensor.left (a j) ⊓ G.tensor.right (b j)) (G.tensor.left (a' j) ⊔ G.tensor.right (b' j))) :
    Null 𝒰 t a a' ∨ Null 𝒰 t b b' := by
  by_contra neither
  simp only [not_or, Null, not_forall, ← Ultrafilter.eventually_not, not_le] at neither
  obtain ⟨⟨ε, hε, c⟩, η, hη, d⟩ := neither
  have pos := lt_min hε hη
  have rare : ∀ᶠ v in 𝒰.toFilter, ¬(min ε η ≤ (V v.1).dens (t v.1) (a v.1) (a' v.1) v.2 ∧ min ε η ≤ (V v.1).dens (t v.1) (b v.1) (b' v.1) v.2) :=
    h𝒰 fun σ hσ => (h (min ε η * min ε η * σ / 2) (by positivity)).mono fun j h => by
      have := ((V j).measure_both_le (a j) (b j) (a' j) (b' j) (ht j) pos.le).trans h
      simp only [mem_setOf_eq, not_not, Spectrum.real_univ, size_smul] at this ⊢
      exact le_of_mul_le_mul_left (by linarith) (mul_pos (mul_pos pos pos) (ht j))
  obtain ⟨v, k, c, d⟩ := (rare.and (c.and d)).exists
  exact k ⟨min_le_of_left_le c.le, min_le_of_right_le d.le⟩

theorem Carries.lower (h : Carries 𝒰 t' M N g) (le : ∀ j, t j ≤ t' j) : Carries 𝒰 t M N g := fun A B a b k ε pos => by
  filter_upwards [h a b k ε pos, at_place h𝒰 fun j => (V j).dens_mono (M j A) (N j Bᶜ) (ht j) (le j)] with v c d using d.trans c

variable (hM : Clean F e 𝔪 M) (hN : Clean F e 𝔪 N)
include hM hN

theorem isIdeal_null : IsIdeal₂ fun A B => Null 𝒰 t (M · A) (N · Bᶜ) where
  left {C} _ :=
    ⟨(Null.of_le h𝒰 ht fun _ => bot_le).mono h𝒰 ht hM.grading.empty.le .rfl,
    fun a b sub k => k.mono h𝒰 ht (hM.grading.mono a.measurableSet b.measurableSet sub) .rfl, fun {A B} a b k k' => by
      refine Null.mono h𝒰 ht (fun ε pos => ?_) (hM.grading.union a.measurableSet b.measurableSet).le .rfl
      have pos : 0 < ε / 3 := by positivity
      filter_upwards [k _ pos, k' _ pos, (hM.good ht a.measurableSet b.measurableSet).at_most h𝒰 ht pos,
        at_place h𝒰 fun j => (V j).dens_sup_le (M j A) (N j Cᶜ) (M j B) (ht j)] with v _ _ _ _ using by linarith⟩
  right {C} _ := isIdeal_compl hN.grading (.of_le h𝒰 ht fun _ => le_top) (fun le k => k.mono h𝒰 ht .rfl le) fun {A B} a b k k' ε pos => by
    have pos : 0 < ε / 3 := by positivity
    filter_upwards [k _ pos, k' _ pos, (hN.good ht a.measurableSet.compl b.measurableSet.compl).at_most h𝒰 ht pos,
      at_place h𝒰 fun j => (V j).dens_inf_le (M j C) (N j Aᶜ) (N j Bᶜ) (ht j)] with v _ _ _ _ using by linarith

theorem exists_meets (x : X) : ∃ y, Meets 𝒰 t M N x y := by
  unfold Meets
  by_contra! none
  obtain ⟨r, pos, null⟩ := (isIdeal_null h𝒰 ht hM hN).exists_ball isClosed_univ fun y _ => none y
  have mass : 0 < 𝔪.real (closedBall x r) := ENNReal.toReal_pos (measure_closedBall_pos 𝔪 x pos).ne' (measure_ne_top _ _)
  have lim := (hM.grading.tendsto_val (Ω := closedBall x r) measurableSet_closedBall).sub (hN.grading.tendsto_val MeasurableSet.univ.compl)
  obtain ⟨v, a, b, c⟩ := ((null _ (half_pos mass)).and ((at_place h𝒰 fun j => (V j).le_dens (M j (closedBall x r)) (N j univᶜ) (ht j)).and
    (at_index h𝒰 (lim.eventually_const_lt (u := 𝔪.real (closedBall x r) / 2) (by simpa))))).exists
  linarith

theorem Carries.meets (h : Carries 𝒰 t M N g) (x : X) : Meets 𝒰 t M N x (g • x) := by
  obtain ⟨y, meets⟩ := exists_meets h𝒰 ht hM hN x
  obtain rfl | ne := eq_or_ne (g • x) y
  · exact meets
  have pos := dist_pos.2 ne
  refine (meets (dist (g • x) y / 3) (by positivity) (h isClosed_closedBall isClosed_closedBall fun z a b => ?_)).elim
  linarith [dist_triangle_left (g • x) y (g • z), dist_smul g z x, mem_closedBall.1 a, mem_closedBall.1 b]

theorem exists_carries [G.SplitPlaces] (continuous : Continuous rel.uncurry) (diagonal : ∀ x y z, rel x y = rel z z → x = y)
    (full : ∀ f : X → X, (∀ x y, rel (f x) (f y) = rel x y) → ∃ g : K, ∀ x, f x = g • x)
    (same : Matches F (fun j => (2 * t j) • e j) rel M N) : ∃ g : K, Carries 𝒰 t M N g := by
  have keeps {x y x' y'} (h : Meets 𝒰 t M N x x') (k : Meets 𝒰 t M N y y') : rel x' y' = rel x y := by
    by_contra ne
    obtain ⟨r, pos, apart⟩ := exists_disjoint_balls continuous (Ne.symm ne)
    exact (null_or_null h𝒰 ht (same isClosed_closedBall isClosed_closedBall isClosed_closedBall isClosed_closedBall apart)).elim (h r pos) (k r pos)
  choose f meets using exists_meets h𝒰 ht hM hN
  obtain ⟨g, eq⟩ := full f fun x y => keeps (meets x) (meets y)
  refine ⟨g, fun A B a b out => (isIdeal_null h𝒰 ht hM hN).of_local a b fun x hx y hy => ?_⟩
  by_contra! k
  exact out x hx (eq x ▸ diagonal _ _ _ (keeps k (meets x)) ▸ hy)

theorem Carries.tendsto [FaithfulSMul K X] (h : Carries 𝒰 t M N g) {T : Tests X} {k : J → ℕ} (many : Tendsto k F atTop)
    {s : ∀ j, (V j).X → K} (selects : ∀ j, T.Selects (V j) (t j) (M j) (N j) (k j) (s j)) : Tendsto (fun v => s v.1 v.2) 𝒰.toFilter (𝓝 g) := by
  obtain ⟨g', lim⟩ : ∃ g', Tendsto (fun v : Σ j, (V j).X => s v.1 v.2) 𝒰 (𝓝 g') :=
    ⟨_, (𝒰.map fun v : Σ j, (V j).X => s v.1 v.2).le_nhds_lim⟩
  suffices g' = g from this ▸ lim
  refine eq_of_smul_eq_smul fun x : X => by_contra fun ne => ?_
  have pos : 0 < dist (g' • x) (g • x) / 3 := by linarith [dist_pos.2 ne]
  obtain ⟨n, ⟨a, sa⟩, b, sb⟩ := T.small x (g • x) _ pos
  obtain ⟨r, hr, a, b⟩ := ((eventually_closedBall_subset a).and (eventually_closedBall_subset b)).exists_gt
  refine h.meets h𝒰 ht hM hN x r hr (Null.mono h𝒰 ht (fun ε hε => ?_) (hM.grading.mono measurableSet_closedBall (T.closed n).1.measurableSet a)
    (hN.grading.mono (T.closed n).2.measurableSet.compl measurableSet_closedBall.compl (compl_subset_compl.2 b)))
  obtain ⟨m, lt, small⟩ := ((eventually_gt_atTop n).and (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const hε)).exists
  filter_upwards [(finite_Iio m).eventually_all.2 fun n _ => eventually_imp_distrib_left.2 fun out =>
    h (T.closed n).1 (T.closed n).2 out (1 / (m + 1)) (by positivity), at_index h𝒰 (many.eventually_gt_atTop m),
    Metric.tendsto_nhds.1 (lim.smul_const x) _ pos] with v fits large near
  refine (selects v.1 v.2 m large ⟨g, fits⟩ n lt fun z c d => ?_).trans small
  linarith [dist_triangle4 (g' • x) (s v.1 v.2 • x) (s v.1 v.2 • z) (g • x), dist_smul (s v.1 v.2) x z, mem_closedBall'.1 (sa c),
    mem_closedBall.1 (sb d), dist_comm (g' • x) (s v.1 v.2 • x)]

end LocalStep

end FontaineMazurTheory.Monodromy
