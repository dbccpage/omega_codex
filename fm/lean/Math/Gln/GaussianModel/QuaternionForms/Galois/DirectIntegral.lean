import Gln.GaussianModel.QuaternionForms.Galois.Defs

noncomputable section
namespace GaussianFoundations.Laurent.Label
open Set Function MeasureTheory Filter Topology

variable {F L E : Type} [OpField F] [OpField L] [OpField E] {T U γ : Type*} [MeasurableSpace T] [MeasurableSpace U] [MulAction Sym γ] {z : γ}
  {u : Label L T} {b c : T → L} {x y : L} {V : Set T}

theorem rank_biUnion (k : ∀ V, Commute (u V) x) {ι : Type*} (s : Finset ι) {A : ι → Set T} (m : ∀ i, MeasurableSet (A i))
    (d : Pairwise (Disjoint on A)) : ‖u (⋃ i ∈ s, A i) * x‖ = ∑ i ∈ s, ‖u (A i) * x‖ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s n h =>
    have ms := s.measurableSet_biUnion fun i _ => m i
    have e : Disjoint (A i) (⋃ j ∈ s, A j) := disjoint_iUnion₂_right.2 fun j l => d (by rintro rfl; exact n l)
    rw [Finset.set_biUnion_insert, ← u.add (m i) ms e, add_mul, Finset.sum_insert n, ← h]
    have o : u (A i) * (u (⋃ j ∈ s, A j) * x) = 0 := by rw [← mul_assoc, u.mul (m i) ms, e.inter_eq]; simp
    have p : u (A i) * (u (A i) * x) = u (A i) * x := by rw [← mul_assoc, idem]
    exact rank_add_of_blocks p o ((((u.commute_apply _ _).mul_right (k _)).eq).symm.trans p) ((((u.commute_apply _ _).mul_right (k _)).eq).symm.trans o)

theorem integrable_rank (s : StronglyMeasurable b) (μ : Measure T) [IsFiniteMeasure μ] : Integrable (‖b ·‖) μ :=
  .of_bound s.norm.aestronglyMeasurable 1 (.of_forall fun _ => by simpa using rank_le_one _)

namespace Riemann
variable {s s' : SimpleFunc T L}

def sum (u : Label L T) (s : SimpleFunc T L) : L := ∑ y ∈ s.range, u (s ⁻¹' {y}) * y

theorem mul_sum (m : MeasurableSet V) (h : ∀ t ∈ V, s t = y) : u V * sum u s = u V * y := by
  rw [sum, Finset.mul_sum, Finset.sum_eq_single y]
  · rw [← mul_assoc, u.mul m (s.measurableSet_fiber _), inter_eq_left.2 (show V ⊆ s ⁻¹' {y} from h)]
  · intro w _ n
    rw [← mul_assoc, u.mul m (s.measurableSet_fiber _), show V ∩ s ⁻¹' {w} = ∅ by ext; simp; grind]; simp
  · intro n; simp [(s.preimage_eq_empty_iff y).2 n]

theorem cover {ι : Type*} (f : SimpleFunc T ι) : ⋃ i ∈ f.range, f ⁻¹' {i} = univ := by ext; simp

theorem eq_of_fibres {ι : Type*} (f : SimpleFunc T ι) (h : ∀ i V, MeasurableSet V → (∀ t ∈ V, f t = f i) → u V * x = u V * y) : x = y := by
  have e : ∑ i ∈ f.range, u (f ⁻¹' {i}) = 1 := by
    rw [u.sum (fun _ _ => f.measurableSet_fiber _) (pairwiseDisjoint_fiber _ _), cover, Label.univ]
  rw [← one_mul x, ← one_mul y, ← e, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl (f.forall_mem_range.2 fun i => h i _ (f.measurableSet_fiber _) fun _ => id)

theorem commute (a : ∀ t, s t ⫫ u) (V) : Commute (u V) (sum u s) :=
  .sum_right _ _ _ (s.forall_mem_range.2 fun t => (u.commute_apply _ _).mul_right (apply_apart (a t).symm).commute)

theorem sum_const : sum u (.const T x) = x := by simpa using mul_sum (u := u) (s := .const T x) (y := x) .univ fun _ _ => rfl

theorem sum_add : sum u (s + s') = sum u s + sum u s' := eq_of_fibres (u := u) (s.pair s') fun i V m h => by
  simp only [SimpleFunc.pair_apply, Prod.mk.injEq] at h
  rw [mul_add, mul_sum m fun t v => (h t v).1, mul_sum m fun t v => (h t v).2, mul_sum (y := s i + s' i) m (by simp +contextual [h]), mul_add]

theorem sum_sub : sum u (s - s') = sum u s - sum u s' := by rw [eq_sub_iff_add_eq, ← sum_add, sub_add_cancel]

theorem sum_mul (a : ∀ t, s t ⫫ u) : sum u (s * s') = sum u s * sum u s' := eq_of_fibres (u := u) (s.pair s') fun i V m h => by
  simp only [SimpleFunc.pair_apply, Prod.mk.injEq] at h
  have k := (apply_apart (B := V) (a i).symm).commute
  rw [← mul_assoc, mul_sum m fun t v => (h t v).1, k.eq, mul_assoc, mul_sum m fun t v => (h t v).2,
    mul_sum (y := s i * s' i) m (by simp +contextual [h]), k.left_comm]

theorem rank_sum (a : ∀ t, s t ⫫ u) (m : MeasurableSet V) : ‖u V * sum u s‖ = ∫ t in V, ‖s t‖ ∂u.law := by
  have e : V = ⋃ y ∈ s.range, V ∩ s ⁻¹' {y} := by rw [← inter_iUnion₂, cover, inter_univ]
  have k y := m.inter (s.measurableSet_fiber y)
  have d : Pairwise (Disjoint on fun y => V ∩ s ⁻¹' {y}) := fun _ _ n => (pairwise_disjoint_fiber s n).mono inter_subset_right inter_subset_right
  rw [e, rank_biUnion (commute a) _ k d, integral_biUnion_finset _ (fun y _ => k y) (d.set_pairwise _) fun _ _ => integrable_rank s.stronglyMeasurable _]
  refine Finset.sum_congr rfl (s.forall_mem_range.2 fun t => ?_)
  rw [mul_sum (y := s t) (k _) fun _ h => h.2, (apply_apart (a t).symm).rank_mul, u.rank (k _),
    setIntegral_congr_fun (g := fun _ => ‖s t‖) (k _) fun _ h => congrArg norm h.2]; simp

structure Approx (u : Label L T) (b : T → L) (s : ℕ → SimpleFunc T L) : Prop where
  apart (n t) : s n t ⫫ u
  tendsto (t) : Tendsto (s · t) atTop (𝓝 (b t))

theorem tendsto_integral {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {s : ι → SimpleFunc T L} (h : ∀ t, Tendsto (s · t) l (𝓝 (b t)))
    (μ : Measure T) [IsFiniteMeasure μ] : Tendsto (fun n => ∫ t, ‖s n t‖ ∂μ) l (𝓝 (∫ t, ‖b t‖ ∂μ)) :=
  tendsto_integral_filter_of_dominated_convergence 1 (.of_forall fun n => (s n).stronglyMeasurable.norm.aestronglyMeasurable)
    (.of_forall fun _ => .of_forall fun _ => by simpa using rank_le_one _) (integrable_const _) (.of_forall fun t => (h t).norm)

namespace Approx
variable {s s' : ℕ → SimpleFunc T L}

theorem const (h : x ⫫ u) : Approx u (fun _ => x) fun _ => .const T x := ⟨fun _ _ => h, fun _ => tendsto_const_nhds⟩

theorem sub (h : Approx u b s) (k : Approx u c s') : Approx u (fun t => b t - c t) fun n => s n - s' n :=
  ⟨fun n t => (h.apart n t).sub (k.apart n t), fun t => (h.tendsto t).sub (k.tendsto t)⟩

theorem exists_limit (h : Approx u b s) : ∃ x, Tendsto (fun n => sum u (s n)) atTop (𝓝 x) := by
  refine cauchySeq_tendsto_of_complete (cauchySeq_iff_tendsto_dist_atTop_0.2 ?_)
  have := tendsto_integral (l := atTop ×ˢ atTop) (s := fun n => s n.1 - s n.2) (fun t => ((h.tendsto t).comp tendsto_fst).sub ((h.tendsto t).comp tendsto_snd)) u.law
  simp only [sub_self, norm_zero, integral_zero, prod_atTop_atTop_eq] at this
  refine this.congr fun n => ?_
  simpa [sum_sub, dist_eq_norm] using (rank_sum (s := s n.1 - s n.2) (fun t => (h.apart _ t).sub (h.apart _ t)) .univ).symm

theorem rank (h : Approx u b s) (l : Tendsto (fun n => sum u (s n)) atTop (𝓝 x)) (m : MeasurableSet V) : ‖u V * x‖ = ∫ t in V, ‖b t‖ ∂u.law :=
  tendsto_nhds_unique (l.const_mul _).norm ((tendsto_integral h.tendsto _).congr fun n => (rank_sum (h.apart n) m).symm)

end Approx
end Riemann
open Riemann

theorem HasDirectIntegral.unique (s : StronglyMeasurable b) (h : u.HasDirectIntegral b x) (k : u.HasDirectIntegral b y) : x = y := by
  refine eq_of_forall_dist_le fun ε p => ?_
  obtain ⟨C, l, c, d⟩ := s.isSeparable_range.exists_countable_dense_subset
  have := u.nonempty
  obtain ⟨f, rfl⟩ := c.exists_eq_range (closure_nonempty_iff.1 ((range_nonempty b).mono d))
  choose t e using fun n => l (mem_range_self n)
  let A n := {r | ‖b r - b (t n)‖ < ε / 2}
  have m n : MeasurableSet (A n) := measurableSet_lt (s.sub stronglyMeasurable_const).norm.measurable measurable_const
  have all : ⋃ n, A n = univ := eq_univ_of_forall fun r => by
    simpa [A, e, dist_eq_norm] using Metric.mem_closure_range_iff.1 (d (mem_range_self r)) _ (half_pos p)
  have loc n V (v : MeasurableSet V) (i : V ⊆ A n) : ‖u V * (x - y)‖ ≤ ε * u.law.real V := by
    have q : ∫ r in V, ‖b r - b (t n)‖ ∂u.law ≤ ∫ _ in V, ε / 2 ∂u.law :=
      setIntegral_mono_on (integrable_rank (s.sub stronglyMeasurable_const) _) (integrable_const _) v fun _ j => (i j).le
    have := norm_sub_le (u V * (x - b (t n))) (u V * (y - b (t n)))
    rw [← mul_sub, sub_sub_sub_cancel_right] at this
    rw [setIntegral_const, smul_eq_mul] at q
    linarith [h (t n) V v, k (t n) V v]
  have fin (I : Finset ℕ) : ‖u (⋃ i ∈ I, A i) * (x - y)‖ ≤ ε * u.law.real (⋃ i ∈ I, A i) := by
    induction I using Finset.induction with
    | empty => simp
    | insert i I _ q =>
      have v := I.measurableSet_biUnion fun i _ => m i
      rw [Finset.set_biUnion_insert, ← sdiff_union_self, ← u.add ((m i).diff v) v disjoint_sdiff_left, measureReal_union disjoint_sdiff_left v (measure_ne_top _ _) (measure_ne_top _ _),
        add_mul, mul_add]
      exact norm_add_le_of_le (loc i _ ((m i).diff v) sdiff_subset) q
  simpa [all, dist_eq_norm] using le_of_tendsto' ((u.tendsto_iUnion m).mul_const (x - y)).norm fun n =>
    (fin _).trans (mul_le_of_le_one_right p.le measureReal_le_one)

theorem integrand_const (h : x ⫫ u) : u.Integrand fun _ => x := ⟨stronglyMeasurable_const, h.of fun _ e => funext fun _ => e⟩

namespace Integrand

theorem add (h : u.Integrand b) (k : u.Integrand c) : u.Integrand fun t => b t + c t :=
  ⟨h.1.add k.1, h.2.of₂ k.2 (by simp +contextual [funext_iff])⟩

theorem sub (h : u.Integrand b) (k : u.Integrand c) : u.Integrand fun t => b t - c t :=
  ⟨h.1.sub k.1, h.2.of₂ k.2 (by simp +contextual [funext_iff, smul_sub])⟩

theorem mul (h : u.Integrand b) (k : u.Integrand c) : u.Integrand fun t => b t * c t :=
  ⟨h.1.mul k.1, h.2.of₂ k.2 (by simp +contextual [funext_iff])⟩

theorem image (h : u.Integrand b) (φ : L →ₒ E) : (u.image φ).Integrand fun t => φ (b t) :=
  ⟨φ.continuous.comp_stronglyMeasurable h.1, (image_apart φ (h.2.of (by simp +contextual [funext_iff, ← map_smul])).symm).symm⟩

theorem smul (h : u.Integrand b) (g : Sym) : (g • u).Integrand (g • b) := ⟨(continuous_const_smul g).comp_stronglyMeasurable h.1, h.2.smul g⟩

theorem exists_approx (h : u.Integrand b) : ∃ s, Approx u b s ∧ ∀ n t, s n t ∈ range b := by
  borelize L
  have := h.1.isSeparable_range.separableSpace
  have k := SimpleFunc.approxOn_mem h.1.measurable (mem_range_self (f := b) u.nonempty.some)
  exact ⟨_, ⟨fun n t => let ⟨r, e⟩ := k n t; e ▸ h.2.apply r, fun t => SimpleFunc.tendsto_approxOn h.1.measurable _ (subset_closure (mem_range_self t))⟩, k⟩

theorem hasDirectIntegral_of_tendsto (h : u.Integrand b) {s} (a : Approx u b s) (l : Tendsto (fun n => Riemann.sum u (s n)) atTop (𝓝 x)) : u.HasDirectIntegral b x :=
  fun t _ m => ((a.sub (.const (h.2.apply t))).rank (by simpa only [sum_sub, sum_const] using l.sub_const _) m).le

theorem hasDirectIntegral_iff (h : u.Integrand b) : u.HasDirectIntegral b x ↔ u.directIntegral₂ b = x := by
  obtain ⟨s, a, -⟩ := h.exists_approx
  have k : u.HasDirectIntegral b (u.directIntegral₂ b) := Classical.epsilon_spec (a.exists_limit.imp fun _ => h.hasDirectIntegral_of_tendsto a)
  exact ⟨k.unique h.1, (· ▸ k)⟩

theorem tendsto (h : u.Integrand b) {s} (a : Approx u b s) : Tendsto (fun n => Riemann.sum u (s n)) atTop (𝓝 (u.directIntegral₂ b)) :=
  let ⟨_, l⟩ := a.exists_limit; h.hasDirectIntegral_iff.1 (h.hasDirectIntegral_of_tendsto a l) ▸ l

theorem directIntegral_sub (h : u.Integrand b) (k : u.Integrand c) : (u.directIntegral₂ fun t => b t - c t) = u.directIntegral₂ b - u.directIntegral₂ c := by
  obtain ⟨⟨s, p, -⟩, s', q, -⟩ := And.intro h.exists_approx k.exists_approx
  exact tendsto_nhds_unique ((h.sub k).tendsto (p.sub q)) (by simpa only [sum_sub] using (h.tendsto p).sub (k.tendsto q))

theorem directIntegral_add (h : u.Integrand b) (k : u.Integrand c) : (u.directIntegral₂ fun t => b t + c t) = u.directIntegral₂ b + u.directIntegral₂ c := by
  rw [← sub_eq_iff_eq_add, ← (h.add k).directIntegral_sub k]; simp

theorem directIntegral_mul (h : u.Integrand b) (k : u.Integrand c) : (u.directIntegral₂ fun t => b t * c t) = u.directIntegral₂ b * u.directIntegral₂ c := by
  obtain ⟨⟨s, p, -⟩, s', q, -⟩ := And.intro h.exists_approx k.exists_approx
  refine tendsto_nhds_unique ((h.mul k).tendsto (s := fun n => s n * s' n) ⟨fun n t => (p.1 n t).mul (q.1 n t), fun t => (p.2 t).mul (q.2 t)⟩) ?_
  simpa only [sum_mul (p.1 _)] using (h.tendsto p).mul (k.tendsto q)

theorem norm_mul_directIntegral (h : u.Integrand b) (m : MeasurableSet V) : ‖u V * u.directIntegral₂ b‖ = ∫ t in V, ‖b t‖ ∂u.law :=
  let ⟨_, p, _⟩ := h.exists_approx; p.rank (h.tendsto p) m

theorem norm_directIntegral (h : u.Integrand b) : ‖u.directIntegral₂ b‖ = ∫ t, ‖b t‖ ∂u.law := by simpa using h.norm_mul_directIntegral .univ

theorem directIntegral_mem_of_isClosed (h : u.Integrand b) {S : AddSubgroup L} (cl : IsClosed (S : Set L)) (m : ∀ V t, u V * b t ∈ S) : u.directIntegral₂ b ∈ S :=
  let ⟨s, p, r⟩ := h.exists_approx
  cl.mem_of_tendsto (h.tendsto p) (.of_forall fun n => S.sum_mem ((s n).forall_mem_range.2 fun t => let ⟨_, e⟩ := r n t; by rw [← e]; exact m _ _))

theorem commute (h : u.Integrand b) (V) : _root_.Commute (u V) (u.directIntegral₂ b) :=
  let ⟨_, p, _⟩ := h.exists_approx
  tendsto_nhds_unique ((h.tendsto p).const_mul _) (((h.tendsto p).mul_const _).congr fun n => (Riemann.commute (p.1 n) V).eq.symm)

theorem map_directIntegral (h : u.Integrand b) (φ : L →ₒ E) : φ (u.directIntegral₂ b) = (u.image φ).directIntegral₂ fun t => φ (b t) :=
  ((h.image φ).hasDirectIntegral_iff.1 fun s V m => by simpa only [image_apply, ← map_sub, ← map_mul, φ.rank_map, law_image] using h.hasDirectIntegral_iff.2 rfl s V m).symm

theorem smul_directIntegral (h : u.Integrand b) (g : Sym) : g • u.directIntegral₂ b = (g • u).directIntegral₂ (g • b) :=
  ((h.smul g).hasDirectIntegral_iff.1 fun s V m => by
    simpa only [smul_apply, Pi.smul_apply, ← smul_sub, ← smul_mul', rank_smul, law_smul] using h.hasDirectIntegral_iff.2 rfl s V m).symm

theorem directIntegral_apart (h : u.Integrand b) (p : u ⫫ z) (q : b ⫫ z) : u.directIntegral₂ b ⫫ z := p.of₂ q fun g e f => by rw [h.smul_directIntegral, e, f]

theorem directIntegral_map {f : T → U} {m : Measurable f} {b : U → L} (s : StronglyMeasurable b) (a : b ⫫ u) : (u.map f m).directIntegral₂ b = u.directIntegral₂ fun t => b (f t) := by
  have h : u.Integrand fun t => b (f t) := ⟨s.comp_measurable m, a.of (by simp +contextual [funext_iff])⟩
  refine (hasDirectIntegral_iff ⟨s, (map_apart a.symm).symm⟩).1 fun t V v => ?_
  have k := integrand_const (a.apply t)
  rw [map_apply _ v, law_map, setIntegral_map (f := (‖b · - b t‖)) v (s.sub stronglyMeasurable_const).norm.aestronglyMeasurable m.aemeasurable]
  refine le_of_eq (.trans ?_ ((h.sub k).norm_mul_directIntegral (m v)))
  rw [h.directIntegral_sub k, (k.hasDirectIntegral_iff (x := b t)).1 (by simp [HasDirectIntegral])]

end Integrand

theorem directIntegral_const (h : x ⫫ u) : (u.directIntegral₂ fun _ => x) = x := (integrand_const h).hasDirectIntegral_iff.1 (by simp [HasDirectIntegral])

theorem HasDirectIntegral.eq (s : StronglyMeasurable b) (h : u.HasDirectIntegral b x) : u.directIntegral₂ b = x := HasDirectIntegral.unique s (Classical.epsilon_spec ⟨x, h⟩) h

theorem directIntegral_indicator (m : MeasurableSet V) : u.directIntegral₂ (V.indicator 1) = u V := by
  refine HasDirectIntegral.eq (stronglyMeasurable_one.indicator m) fun s A a => le_of_eq ?_
  have k {B} (b : MeasurableSet B) : ‖u A * u B‖ = ∫ t in A, B.indicator 1 t ∂u.law := by
    rw [integral_indicator_one b, u.mul a b, u.rank (a.inter b), measureReal_restrict_apply b, inter_comm]
  by_cases h : s ∈ V
  · rw [indicator_of_mem h, Pi.one_apply, ← neg_sub, ← u.compl m, mul_neg, norm_neg, k m.compl]
    congr with t; by_cases t ∈ V <;> simp [*]
  · rw [indicator_of_notMem h, sub_zero, k m]
    congr with t; by_cases t ∈ V <;> simp [*]

theorem directIntegral_step_eq_sum {ι : Type*} [Fintype ι] {f : T → ι} (m : ∀ i, MeasurableSet (f ⁻¹' {i})) {y : ι → L} (a : y ⫫ u) :
    (u.directIntegral₂ fun t => y (f t)) = ∑ i, u (f ⁻¹' {i}) * y i := by
  let s : SimpleFunc T ι := ⟨f, m, toFinite _⟩
  have h : u.Integrand fun t => y (f t) := ⟨(s.map y).stronglyMeasurable, a.of (by simp +contextual [funext_iff])⟩
  rw [tendsto_nhds_unique (h.tendsto (s := fun _ => s.map y) ⟨fun _ _ => a.apply _, fun _ => tendsto_const_nhds⟩) tendsto_const_nhds]
  refine eq_of_fibres (u := u) s fun t V v (e : ∀ r ∈ V, f r = f t) => ?_
  rw [Riemann.mul_sum (s := s.map y) v fun r l => congrArg y (e r l), Finset.mul_sum, Fintype.sum_eq_single (f t)]
  · rw [← mul_assoc, u.mul v (m _), inter_eq_left.2 (show V ⊆ f ⁻¹' {f t} from e)]
  · intro i n
    rw [← mul_assoc, u.mul v (m _), show V ∩ f ⁻¹' {i} = ∅ by ext; simp; grind]; simp

end GaussianFoundations.Laurent.Label
