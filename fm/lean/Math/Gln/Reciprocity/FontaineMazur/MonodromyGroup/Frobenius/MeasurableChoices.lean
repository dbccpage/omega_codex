import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Marks.AsymptoticGradings
import Gln.ForMathlib.Compatibility.Lemmas

noncomputable section

open Filter Topology Real Set MeasureTheory MetricLattice

namespace FontaineMazurTheory.Monodromy

namespace LocalStep

open Metric

section Rectangles

variable {X Y : Type*} [MetricSpace X] [CompactSpace X] [MetricSpace Y] {N : Set X → Set X → Prop} {A B A' B' : Set X}

structure IsIdeal (N : Set X → Prop) : Prop where
  empty : N ∅
  mono : ∀ {A B}, IsClosed A → IsClosed B → A ⊆ B → N B → N A
  union : ∀ {A B}, IsClosed A → IsClosed B → N A → N B → N (A ∪ B)

theorem IsIdeal.of_local {N : Set X → Prop} (h : IsIdeal N) (closed : IsClosed A) (near : ∀ a ∈ A, ∃ r > 0, N (closedBall a r)) :
    N A := closed.closure_eq ▸ closed.isCompact.induction_on (p := fun A => N (closure A)) (by simpa using h.empty)
  (fun _ _ sub => h.mono isClosed_closure isClosed_closure (closure_mono sub))
  (fun _ _ a b => by rw [closure_union]; exact h.union isClosed_closure isClosed_closure a b) fun a mem =>
    have ⟨r, pos, k⟩ := near a mem
    ⟨_, mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds a pos), by rwa [closure_closedBall]⟩

structure IsIdeal₂ (N : Set X → Set X → Prop) : Prop where
  left : ∀ {B}, IsClosed B → IsIdeal (N · B)
  right : ∀ {A}, IsClosed A → IsIdeal (N A)

theorem IsIdeal₂.exists_ball (h : IsIdeal₂ N) (closed : IsClosed B) {a : X}
    (near : ∀ b ∈ B, ∃ r > 0, N (closedBall a r) (closedBall b r)) : ∃ r > 0, N (closedBall a r) B := by
  refine IsIdeal.of_local (N := fun B => ∃ r > 0, N (closedBall a r) B) ⟨⟨1, one_pos, (h.right isClosed_closedBall).empty⟩,
    fun c c' sub k => k.imp fun r k => ⟨k.1, (h.right isClosed_closedBall).mono c c' sub k.2⟩, fun c c' ⟨r, hr, k⟩ ⟨r', hr', k'⟩ =>
    ⟨min r r', lt_min hr hr', (h.right isClosed_closedBall).union c c' ?_ ?_⟩⟩ closed fun b mem => (near b mem).imp fun r k => ⟨k.1, r, k⟩
  · exact (h.left c).mono isClosed_closedBall isClosed_closedBall (closedBall_subset_closedBall (min_le_left ..)) k
  · exact (h.left c').mono isClosed_closedBall isClosed_closedBall (closedBall_subset_closedBall (min_le_right ..)) k'

theorem IsIdeal₂.of_local (h : IsIdeal₂ N) (hA : IsClosed A) (hB : IsClosed B)
    (near : ∀ a ∈ A, ∀ b ∈ B, ∃ r > 0, N (closedBall a r) (closedBall b r)) : N A B :=
  (h.left hB).of_local hA fun a mem => h.exists_ball hB (near a mem)

variable {rel : X → X → Y} (continuous : Continuous rel.uncurry)
include continuous

theorem eventually_image2_subset (hA : IsClosed A) (hB : IsClosed B) {U : Set Y} (hU : IsOpen U) (sub : image2 rel A B ⊆ U) :
    ∀ᶠ r in 𝓝[>] 0, image2 rel (cthickening r A) (cthickening r B) ⊆ U := by
  obtain ⟨u, v, hu, hv, a, b, k⟩ := generalized_tube_lemma hA.isCompact hB.isCompact (hU.preimage continuous)
    fun x h => sub (mem_image2_of_mem h.1 h.2)
  obtain ⟨r, hr, a⟩ := hA.isCompact.exists_cthickening_subset_open hu a
  obtain ⟨s, hs, b⟩ := hB.isCompact.exists_cthickening_subset_open hv b
  filter_upwards [Ioo_mem_nhdsGT hr, Ioo_mem_nhdsGT hs] with t c d
  exact image2_subset_iff.2 fun x hx y hy => k (mk_mem_prod (a (cthickening_mono c.2.le _ hx)) (b (cthickening_mono d.2.le _ hy)))

theorem exists_disjoint_cthickening (hA : IsClosed A) (hB : IsClosed B) (hA' : IsClosed A') (hB' : IsClosed B')
    (h : Disjoint (image2 rel A B) (image2 rel A' B')) :
    ∃ r > 0, Disjoint (image2 rel (cthickening r A) (cthickening r B)) (image2 rel (cthickening r A') (cthickening r B')) := by
  have compact {A B : Set X} (hA : IsClosed A) (hB : IsClosed B) : IsCompact (image2 rel A B) :=
    image_uncurry_prod rel A B ▸ (hA.prod hB).isCompact.image continuous
  obtain ⟨U, U', hU, hU', a, b, disjoint⟩ := SeparatedNhds.of_isCompact_isCompact (compact hA hB) (compact hA' hB') h
  exact (eventually_mem_nhdsWithin.and ((eventually_image2_subset continuous hA hB hU a).and
    (eventually_image2_subset continuous hA' hB' hU' b))).exists.imp fun r k => ⟨k.1, disjoint.mono k.2.1 k.2.2⟩

theorem exists_disjoint_balls {a b a' b' : X} (ne : rel a b ≠ rel a' b') :
    ∃ r > 0, Disjoint (image2 rel (closedBall a r) (closedBall b r)) (image2 rel (closedBall a' r) (closedBall b' r)) :=
  (exists_disjoint_cthickening continuous (A := {a}) (B := {b}) (A' := {a'}) (B' := {b'}) isClosed_singleton isClosed_singleton
    isClosed_singleton isClosed_singleton (by simpa using ne)).imp fun r k =>
    ⟨k.1, by simpa only [cthickening_singleton _ k.1.le] using k.2⟩

end Rectangles

section Most

variable {J : Type*} {Ω : J → Type*} [∀ j, MeasurableSpace (Ω j)] (F : Filter J) (μ : ∀ j, Measure (Ω j)) [∀ j, IsFiniteMeasure (μ j)]

def most : Filter (Σ j, Ω j) where
  sets := {s | ∀ ε > (0 : ℝ), ∀ᶠ j in F, (μ j).real {x | ⟨j, x⟩ ∉ s} ≤ ε * (μ j).real univ}
  univ_sets ε pos := .of_forall fun j => by simp; positivity
  sets_of_superset h sub ε pos := (h ε pos).mono fun j => le_trans (by gcongr; exact measure_ne_top _ _)
  inter_sets h h' ε pos := ((h _ (half_pos pos)).and (h' _ (half_pos pos))).mono fun j k => by
    simp only [mem_inter_iff, not_and_or, setOf_or]
    exact (measureReal_union_le ..).trans (by linarith [k.1, k.2])

variable {F μ} {f : ∀ j, Ω j → ℝ}

theorem most_of_ae {R : ∀ j, Ω j → Prop} (h : ∀ᶠ j in F, ∀ᵐ x ∂μ j, R j x) : ∀ᶠ v in most F μ, R v.1 v.2 := fun ε pos =>
  h.mono fun j h => le_of_eq_of_le (measureReal_eq_zero_iff (measure_ne_top _ _) |>.2 (ae_iff.1 h)) (by positivity)

theorem tendsto_most : Tendsto Sigma.fst (most F μ) F := fun s h =>
  most_of_ae (R := fun j _ => j ∈ s) ((eventually_mem_set.2 h).mono fun _ h => .of_forall fun _ => h)

theorem tendsto_most_of_integral (int : ∀ j, Integrable (f j) (μ j)) (nonneg : ∀ j, ∀ᵐ x ∂μ j, 0 ≤ f j x)
    (h : ∀ ε > (0 : ℝ), ∀ᶠ j in F, ∫ x, f j x ∂μ j ≤ ε * (μ j).real univ) : Tendsto (fun v => f v.1 v.2) (most F μ) (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a lt => (most_of_ae (.of_forall nonneg)).mono fun _ => lt.trans_le, fun a pos ε hε => ?_⟩
  filter_upwards [h (a * ε) (mul_pos pos hε)] with j h
  simpa using le_of_mul_le_mul_left ((mul_meas_ge_le_integral_of_nonneg (nonneg j) (int j) a).trans (h.trans_eq (mul_assoc ..))) pos

theorem integral_le_of_tendsto_most {C ε : ℝ} (int : ∀ j, Integrable (f j) (μ j)) (hC : 0 < C) (le : ∀ j, ∀ᵐ x ∂μ j, f j x ≤ C)
    (h : ∀ η > (0 : ℝ), ∀ᶠ v in most F μ, f v.1 v.2 ≤ η) (pos : 0 < ε) : ∀ᶠ j in F, ∫ x, f j x ∂μ j ≤ ε * (μ j).real univ := by
  filter_upwards [h _ (half_pos pos) (ε / 2 / C) (by positivity)] with j small
  obtain ⟨A, sub, m, eq⟩ := exists_measurable_superset (μ j) {x | ¬f j x ≤ ε / 2}
  have ind := (integrable_const (μ := μ j) C).indicator m
  refine (integral_mono_ae (int j) ((integrable_const (ε / 2)).add ind) ((le j).mono fun x le => ?_)).trans ?_
  · by_cases mem : x ∈ A
    · simp [mem]; linarith
    · simpa [mem] using not_not.1 fun h => mem (sub h)
  · have : (μ j).real A * C ≤ ε / 2 * (μ j).real univ := by
      rw [Measure.real, eq]
      exact (mul_le_mul_of_nonneg_right small hC.le).trans_eq (by field_simp)
    rw [integral_add' (integrable_const _) ind, integral_indicator_const _ m, integral_const, smul_eq_mul, smul_eq_mul]
    linarith

end Most

section Choice

variable {Ω K : Type*} [MeasurableSpace Ω] [MeasurableSpace K] [Nonempty K]

def Fits (U : ℕ → Set K) (D : ℕ → ℝ) (N : ℕ) (g : K) : Prop := ∀ n < N, g ∈ U n → D n ≤ 1 / (N + 1)

theorem exists_selection (U : ℕ → Set K) {D : ℕ → Ω → ℝ} (m : ∀ n, Measurable (D n)) (k : ℕ) :
    ∃ s : Ω → K, Measurable s ∧ ∀ x, ∀ N < k, (∃ g, Fits U (D · x) N g) → Fits U (D · x) N (s x) := by
  classical
  induction k with
  | zero => exact ⟨fun _ => Classical.ofNonempty, measurable_const, by simp⟩
  | succ k ih =>
    obtain ⟨s, ms, fits⟩ := ih
    set R : (Fin k → Prop) → K → Prop := fun b g => ∀ n (lt : n < k), g ∈ U n → b ⟨n, lt⟩
    set data : Ω → Fin k → Prop := fun x n => D n x ≤ 1 / (k + 1)
    have md : Measurable data := CompatibilityTheory.measurable_pi_lambda _ fun n => measurableSet_setOf.1 (measurableSet_le (m n) measurable_const)
    refine ⟨fun x => if ∃ g, R (data x) g then Classical.epsilon (R (data x)) else s x,
      .ite (md (toFinite {b | ∃ g, R b g}).measurableSet) ((measurable_of_finite fun b => Classical.epsilon (R b)).comp md) ms,
      fun x N lt some => ?_⟩
    dsimp only
    split_ifs with h
    · exact fun n hn mem => le_trans (Classical.epsilon_spec h n (by omega) mem) (Nat.one_div_le_one_div (by omega))
    · exact fits x N ((Nat.le_of_lt_succ lt).lt_of_ne fun eq => h (by subst eq; exact some)) some

variable [MetricSpace K] [CompactSpace K] [BorelSpace K] {μ : Measure Ω} [IsFiniteMeasure μ]

theorem dist_le_diam (a b : K) : dist a b ≤ diam (univ : Set K) := dist_le_diam_of_mem isCompact_univ.isBounded trivial trivial

theorem integrable_dist {f g : Ω → K} (hf : Measurable f) (hg : Measurable g) : Integrable (fun x => dist (f x) (g x)) μ :=
  .of_mem_Icc 0 _ (hf.dist hg).aemeasurable (.of_forall fun _ => ⟨dist_nonneg, dist_le_diam _ _⟩)

theorem exists_centre {ι : Type*} {f : ι → Ω → K} (m : ∀ i, Measurable (f i)) {T : ℕ → Set ι} (anti : Antitone T) {c : ℕ → ℝ}
    (summable : Summable c) (near : ∀ n, ∀ i ∈ T n, ∀ j ∈ T n, ∫ x, dist (f i x) (f j x) ∂μ ≤ c n) :
    ∃ g, Measurable g ∧ ∀ n, ∀ i ∈ T n, ∫ x, dist (f i x) (g x) ∂μ ≤ c n := by
  by_cases! all : ∃ n, T n = ∅
  · obtain ⟨N, empty⟩ := all
    have lt {N n i} (empty : T N = ∅) (mem : i ∈ T n) : n < N := not_le.1 fun le => by simpa [empty] using anti le mem
    induction N with
    | zero => exact ⟨fun _ => Classical.ofNonempty, measurable_const, fun n i mem => absurd (lt empty mem) n.not_lt_zero⟩
    | succ N ih =>
      obtain h | ⟨j, hj⟩ := (T N).eq_empty_or_nonempty
      exacts [ih h, ⟨f j, m j, fun n i mem => near n i mem j (anti (Nat.le_of_lt_succ (lt empty mem)) hj)⟩]
  choose j hj using all
  have finite : ∫⁻ x, ∑' n, edist (f (j n) x) (f (j (n + 1)) x) ∂μ ≠ ⊤ := by
    rw [lintegral_tsum fun n => ((m _).edist (m _)).aemeasurable]
    refine ne_top_of_le_ne_top summable.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum fun n => ?_)
    simp only [edist_dist]
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_dist (m _) (m _)) (.of_forall fun _ => dist_nonneg)]
    exact ENNReal.ofReal_le_ofReal (near n _ (hj n) _ (anti n.le_succ (hj _)))
  obtain ⟨g, mg, lim⟩ := measurable_limit_of_tendsto_metrizable_ae (L := atTop) (fun n => (m (j n)).aemeasurable (μ := μ))
    ((ae_lt_top (Measurable.ennreal_tsum fun n => (m _).edist (m _)) finite).mono fun x lt =>
      cauchySeq_tendsto_of_complete (cauchySeq_of_edist_le_of_tsum_ne_top _ (fun _ => le_rfl) lt.ne))
  refine ⟨g, mg, fun n i mem => le_of_tendsto (tendsto_integral_of_dominated_convergence (fun _ => diam (univ : Set K))
    (fun k => (integrable_dist (m i) (m (j k))).1) (integrable_const _) (fun k => .of_forall fun x => by simpa using dist_le_diam _ _)
    (lim.mono fun x => tendsto_const_nhds.dist)) ((eventually_ge_atTop n).mono fun k le => near n i mem _ (anti le (hj k)))⟩

end Choice

end LocalStep

end FontaineMazurTheory.Monodromy
