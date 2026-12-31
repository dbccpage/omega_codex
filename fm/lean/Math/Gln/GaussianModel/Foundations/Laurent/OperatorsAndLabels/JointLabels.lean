import Gln.GaussianModel.Foundations.Laurent.OperatorsAndLabels.Label

noncomputable section
namespace GaussianFoundations.Laurent.Label
open Set Function Filter Topology MeasureTheory
open scoped symmDiff
variable {R : Type} [OpField R] {T U : Type*} [mT : MeasurableSpace T] [MeasurableSpace U] {𝒜 : Set (Set T)} {e : Set T → R}

structure IsAdditive (𝒜 : Set (Set T)) (e : Set T → R) : Prop where
  algebra : IsSetAlgebra 𝒜
  mul {A B} : A ∈ 𝒜 → B ∈ 𝒜 → e A * e B = e (A ∩ B)
  compl {A} : A ∈ 𝒜 → e Aᶜ = 1 - e A

namespace IsAdditive
variable (h : IsAdditive 𝒜 e) {A B : Set T}
include h

section
omit mT

theorem empty : e ∅ = 0 := by
  have a := h.algebra.univ_mem
  rw [← inter_compl_self univ, ← h.mul a (h.algebra.compl_mem a), h.compl a]; simp [mul_sub, h.mul a a]

theorem univ : e univ = 1 := by simpa [h.empty] using h.compl h.algebra.empty_mem

theorem diff (a : A ∈ 𝒜) (b : B ∈ 𝒜) : e (A \ B) = e A - e (A ∩ B) := by
  rw [← h.mul a b, ← mul_one_sub, ← h.compl b, h.mul a (h.algebra.compl_mem b)]; rfl

theorem union (a : A ∈ 𝒜) (b : B ∈ 𝒜) : e (A ∪ B) = 1 - (1 - e A) * (1 - e B) := by
  have c := h.algebra.compl_mem
  rw [← compl_compl (A ∪ B), h.compl (c (h.algebra.union_mem a b)), compl_union, ← h.mul (c a) (c b), h.compl a, h.compl b]

theorem rank_union (a : A ∈ 𝒜) (b : B ∈ 𝒜) (d : Disjoint A B) : ‖e (A ∪ B)‖ = ‖e A‖ + ‖e B‖ := by
  rw [← rank_add] <;> simp [h.mul, h.union, a, b, d.inter_eq, d.symm.inter_eq, h.empty, mul_sub, sub_mul, sub_sub]

end

theorem exists_label (μ : Measure T) [IsFiniteMeasure μ] (gen : mT = .generateFrom 𝒜) (r : ∀ V ∈ 𝒜, ‖e V‖ = μ.real V) :
    ∃ u : Label R T, u.law = μ ∧ ∀ V ∈ 𝒜, u V = e V := by
  have a := h.algebra
  have D := Measure.MeasureDense.of_generateFrom_isSetAlgebra_finite μ a gen
  have d {V W} (X) (v : V ∈ 𝒜) (w : W ∈ 𝒜) : dist (e V) (e W) ≤ μ.real (X ∆ V) + μ.real (X ∆ W) := by
    refine le_trans ?_ (symmDiff_comm V X ▸ measureReal_symmDiff_le W)
    rw [measureReal_symmDiff_eq (D.measurable V v) (D.measurable W w), ← r _ (a.sdiff_mem v w), ← r _ (a.sdiff_mem w v)]
    refine le_trans (le_of_eq ?_) (norm_sub_le ..)
    rw [h.diff v w, h.diff w v, inter_comm]; simp [dist_eq_norm]
  let Near (V : Set T) (W : ℕ → 𝒜) := Tendsto (fun n => μ.real (V ∆ W n)) atTop (𝓝 0)
  have seq {V} (h : MeasurableSet V) : ∃ W, Near V W := by
    choose W w l using fun n : ℕ => D.approx V h (by simp) (1 / (n + 1)) (by positivity)
    exact ⟨fun n => ⟨W n, w n⟩, squeeze_zero (by simp) (fun n => (ENNReal.toReal_lt_of_lt_ofReal (l n)).le) tendsto_one_div_add_atTop_nhds_zero_nat⟩
  have ex V : ∃ X : R, (¬MeasurableSet V → X = 0) ∧ (MeasurableSet V → ∀ W, Near V W → Tendsto (fun n => e (W n)) atTop (𝓝 X)) := by
    by_cases m : MeasurableSet V; swap; · simp [m]
    obtain ⟨W, l⟩ := seq m
    obtain ⟨X, t⟩ := cauchySeq_tendsto_of_complete (u := fun n => e (W n)) <| cauchySeq_iff_tendsto_dist_atTop_0.2 <|
      squeeze_zero (by simp) (fun n => d V (W n.1).2 (W n.2).2) (by simpa [prod_atTop_atTop_eq] using (l.comp tendsto_fst).add (l.comp tendsto_snd))
    exact ⟨X, (absurd m ·), fun _ W' l' => t.congr_dist (squeeze_zero (by simp) (fun n => d V (W n).2 (W' n).2) (by simpa using l.add l'))⟩
  choose f junk lim using ex
  refine ⟨⟨f, μ, fun {V V'} m m' => ?_, fun m => ?_, fun {V} m => ?_, junk _⟩, rfl, fun V v =>
    tendsto_nhds_unique (lim V (D.measurable V v) (fun _ => ⟨V, v⟩) (by simp [Near])) tendsto_const_nhds⟩ <;> obtain ⟨W, l⟩ := seq m
  · obtain ⟨W', l'⟩ := seq m'
    refine tendsto_nhds_unique (((lim _ m _ l).mul (lim _ m' _ l')).congr fun n => h.mul (W n).2 (W' n).2)
      (lim _ (m.inter m') (fun n => ⟨_, a.inter_mem (W n).2 (W' n).2⟩) ?_)
    exact squeeze_zero (by simp) (fun n => (measureReal_mono (by grind)).trans (measureReal_union_le (V ∆ W n) (V' ∆ W' n))) (by simpa using l.add l')
  · exact tendsto_nhds_unique (lim _ m.compl (fun n => ⟨_, a.compl_mem (W n).2⟩) (by simpa [Near]))
      (((lim _ m _ l).const_sub 1).congr fun n => (h.compl (W n).2).symm)
  · refine tendsto_nhds_unique (lim _ m _ l).norm (tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (by simp) (fun n => ?_) l))
    rw [r _ (W n).2, dist_comm]
    exact abs_measureReal_sub_le_measureReal_symmDiff m.nullMeasurableSet (D.measurable _ (W n).2).nullMeasurableSet

theorem exists_of_compact [TopologicalSpace T] [T2Space T] (gen : mT = .generateFrom 𝒜)
    (reg : ∀ V ∈ 𝒜, ∀ ε > 0, ∃ C ∈ 𝒜, IsCompact C ∧ C ⊆ V ∧ ‖e V - e C‖ ≤ ε) : ∃ u : Label R T, ∀ V ∈ 𝒜, u V = e V := by
  have a := h.algebra
  let c : AddContent ENNReal 𝒜 := a.isSetRing.addContent_of_union (fun V => .ofReal ‖e V‖) (by simp [h.empty]) fun v w d => by
    rw [← ENNReal.ofReal_add (by simp) (by simp), h.rank_union v w d]
  have z ⦃V : ℕ → Set T⦄ (v : ∀ n, V n ∈ 𝒜) (anti : Antitone V) (em : ⋂ n, V n = ∅) : Tendsto (fun n => c (V n)) atTop (𝓝 0) := by
    suffices Tendsto (fun n => ‖e (V n)‖) atTop (𝓝 0) from ENNReal.ofReal_zero ▸ ENNReal.tendsto_ofReal this
    refine tendsto_order.2 ⟨fun _ h => .of_forall fun _ => h.trans_le (by simp), fun ε p => ?_⟩
    choose C mem cl sub le using fun n => reg _ (v n) (ε / 2 / 2 / 2 ^ n) (by positivity)
    obtain ⟨s, k⟩ := (cl 0).elim_finite_subfamily_closed C (fun n => (cl n).isClosed) (by simp [subset_eq_empty (iInter_mono sub) em])
    filter_upwards [(eventually_all_finset (insert 0 s)).2 fun i _ => eventually_ge_atTop i] with n l
    have (t : Finset ℕ) : ‖e (⋂ i ∈ t, V i) - e (⋂ i ∈ t, C i)‖ ≤ ∑ i ∈ t, ε / 2 / 2 / 2 ^ i := by
      induction t using Finset.induction with
      | empty => simp
      | insert i t m q =>
        grw [Finset.set_biInter_insert, Finset.set_biInter_insert, ← h.mul (mem i) (a.biInter_mem t fun i _ => mem i),
          ← h.mul (v i) (a.biInter_mem t fun i _ => v i), rank_mul_sub_le, q, le, Finset.sum_insert m]
    have := (this (insert 0 s)).trans (sum_le_hasSum _ (fun _ _ => by positivity) (hasSum_geometric_two' (ε / 2)))
    rw [show ⋂ i ∈ insert 0 s, C i = ∅ by simpa [disjoint_iff_inter_eq_empty] using k, h.empty, sub_zero] at this
    grw [← inter_eq_left.2 (subset_iInter₂ fun i m => anti (l i m)), ← h.mul (v n) (a.biInter_mem _ fun i _ => v i), rank_mul_le_right]
    linarith
  have σ := isSigmaSubadditive_of_addContent_iUnion_eq_tsum a.isSetRing
    (addContent_iUnion_eq_sum_of_tendsto_zero a.isSetRing c (fun _ _ => ENNReal.ofReal_ne_top) z)
  let μ := c.measure a.isSetRing.isSetSemiring gen.le σ
  have q {V} (v : V ∈ 𝒜) : μ V = .ofReal ‖e V‖ := c.measure_eq _ gen σ v
  have : IsProbabilityMeasure μ := ⟨by simp [q a.univ_mem, h.univ]⟩
  exact (h.exists_label μ gen fun V v => by simp [Measure.real, q v]).imp fun _ h => h.2

end IsAdditive

variable {u : Label R T} {v : Label R U}

theorem ext_of_generators {u' : Label R T} (gen : mT = .generateFrom 𝒜) (pi : IsPiSystem 𝒜) (h : ∀ A ∈ 𝒜, u A = u' A) : u = u' := ext fun A a => by
  induction A, a using MeasurableSpace.induction_on_inter gen pi with
  | empty => simp
  | basic A m => exact h A m
  | compl A a k => rw [u.compl a, u'.compl a, k]
  | iUnion B d b k =>
    refine tendsto_nhds_unique (u.tendsto_iUnion b) ((u'.tendsto_iUnion b).congr fun n => ?_)
    simp only [← sum _ (fun i _ => b i) (d.set_pairwise _), k]

protected def Commute (u : Label R T) (v : Label R U) : Prop := ∀ A B, Commute (u A) (v B)

theorem Commute.exists_pair [StandardBorelSpace T] [StandardBorelSpace U] (c : u.Commute v) :
    ∃ w : Label R (T × U), w.map Prod.fst = u ∧ w.map Prod.snd = v := by
  let := upgradeStandardBorel T; let := upgradeStandardBorel U
  let set (f : SimpleFunc T (Set U)) : Set (T × U) := {p | p.2 ∈ f p.1}
  let 𝒜 := set '' {f | ∀ t, MeasurableSet (f t)}
  obtain ⟨e, E⟩ : ∃ e : Set (T × U) → R, ∀ f, e (set f) = ∑ b ∈ f.range, u (f ⁻¹' {b}) * v b :=
    ⟨Function.extend set _ 0, Function.Injective.extend_apply (fun f g h => by ext t s; exact Set.ext_iff.1 h (t, s)) _ _⟩
  have key (f : SimpleFunc T (Set U)) {A} (b) (a : MeasurableSet A) (h : ∀ t ∈ A, f t = b) : u A * e (set f) = u A * v b := by
    obtain rfl | ⟨t, m⟩ := A.eq_empty_or_nonempty; · simp
    simp only [E, Finset.mul_sum, ← mul_assoc, u.mul a (f.measurableSet_fiber _)]
    rw [Finset.sum_eq_single_of_mem b (h t m ▸ f.mem_range_self t) fun d _ n => by simp [show A ∩ f ⁻¹' {d} = ∅ by grind],
      inter_eq_left.2 (show A ⊆ f ⁻¹' {b} from h)]
  have loc (f g : SimpleFunc T (Set U)) {x y : R} (h : ∀ t A, MeasurableSet A → (∀ s ∈ A, f s = f t) → (∀ s ∈ A, g s = g t) → u A * x = u A * y) :
      x = y := by
    have s := u.sum (fun b (_ : b ∈ (f.pair g).range) => (f.pair g).measurableSet_fiber b) (pairwiseDisjoint_fiber ..)
    rw [show ⋃ b ∈ (f.pair g).range, f.pair g ⁻¹' {b} = univ from iUnion₂_eq_univ_iff.2 fun t => ⟨_, SimpleFunc.mem_range_self _ t, rfl⟩, u.univ] at s
    rw [← one_mul x, ← one_mul y, ← s, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl (SimpleFunc.forall_mem_range.2 fun t => h t _ (SimpleFunc.measurableSet_fiber ..) (by simp +contextual) (by simp))
  have a : IsSetAlgebra 𝒜 := ⟨⟨.const T ∅, fun _ => .empty, rfl⟩, by rintro _ ⟨f, m, rfl⟩; exact ⟨f.map (·ᶜ), fun t => (m t).compl, rfl⟩,
    by rintro _ _ ⟨f, m, rfl⟩ ⟨g, k, rfl⟩; exact ⟨f ⊔ g, fun t => (m t).union (k t), rfl⟩⟩
  have add : IsAdditive 𝒜 e := by
    refine ⟨a, ?_, ?_⟩
    · rintro _ _ ⟨f, m, rfl⟩ ⟨g, k, rfl⟩
      refine loc f g fun t A a p q => ?_
      rw [← mul_assoc, key f _ a p, (c _ _).eq, mul_assoc, key g _ a q, (c _ _).symm.left_comm, v.mul (m t) (k t)]
      exact (key (f ⊓ g) _ a (by simp +contextual [p, q])).symm
    · rintro _ ⟨f, m, rfl⟩
      refine loc f f fun t A a p _ => ?_
      rw [mul_one_sub, key f _ a p, ← mul_one_sub, ← v.compl (m t)]
      exact key (f.map (·ᶜ)) _ a (by simpa)
  have box {V W} (h : MeasurableSet V) (k : MeasurableSet W) : V ×ˢ W ∈ 𝒜 ∧ e (V ×ˢ W) = u V * v W := by
    rw [show V ×ˢ W = set (.piecewise V h (.const T W) (.const T ∅)) by ext p; by_cases q : p.1 ∈ V <;> simp [set, q]]
    refine ⟨⟨_, fun t => by by_cases q : t ∈ V <;> simp [q, k], rfl⟩, ?_⟩
    rw [← one_mul (e _), ← add_sub_cancel (u V) 1, ← u.compl h, add_mul, key _ W h (by simp +contextual), key _ ∅ h.compl (by simp +contextual)]
    simp
  have parts f : set f = ⋃ b ∈ f.range, (f ⁻¹' {b}) ×ˢ b := by ext; simp [set]; grind
  have gen : (inferInstance : MeasurableSpace (T × U)) = .generateFrom 𝒜 := by
    refine le_antisymm (generateFrom_prod.ge.trans (MeasurableSpace.generateFrom_mono (image2_subset_iff.2 fun _ h _ k => (box h k).1)))
      (MeasurableSpace.generateFrom_le (forall_mem_image.2 fun f m => ?_))
    exact parts f ▸ Finset.measurableSet_biUnion _ (SimpleFunc.forall_mem_range.2 fun t => (f.measurableSet_fiber _).prod (m t))
  obtain ⟨w, h⟩ := add.exists_of_compact gen <| forall_mem_image.2 fun f m => by
    rw [parts, ← Finset.sup_set_eq_biUnion]
    refine (Finset.sup_induction (s := f.range) (f := fun b : Set U => (f ⁻¹' {b}) ×ˢ b)
      (p := fun V => V ∈ 𝒜 ∧ ∀ ε > 0, ∃ C ∈ 𝒜, IsCompact C ∧ C ⊆ V ∧ ‖e V - e C‖ ≤ ε)
      ⟨a.empty_mem, fun ε p => ⟨∅, a.empty_mem, by simp [p.le]⟩⟩ (fun V h W k => ⟨a.union_mem h.1 k.1, fun ε p => ?_⟩)
      (SimpleFunc.forall_mem_range.2 fun t => ⟨(box (f.measurableSet_fiber _) (m t)).1, fun ε p => ?_⟩)).2
    · obtain ⟨C, c, cl, s, l⟩ := h.2 _ (half_pos p); obtain ⟨C', c', cl', s', l'⟩ := k.2 _ (half_pos p)
      refine ⟨_, a.union_mem c c', cl.union cl', union_subset_union s s', ?_⟩
      grw [show e (V ⊔ W) = _ from add.union h.1 k.1, add.union c c', sub_sub_sub_cancel_left, rank_mul_sub_le]
      simp only [sub_sub_sub_cancel_left]; linarith
    · have h := f.measurableSet_fiber (f t)
      obtain ⟨C, s, cl, l⟩ := h.exists_isCompact_sdiff_lt (μ := u.law) (by simp) (ε := .ofReal (ε / 2)) (by simpa)
      obtain ⟨C', s', cl', l'⟩ := (m t).exists_isCompact_sdiff_lt (μ := v.law) (by simp) (ε := .ofReal (ε / 2)) (by simpa)
      have b := box cl.measurableSet cl'.measurableSet
      refine ⟨_, b.1, cl.prod cl', Set.prod_mono s s', ?_⟩
      grw [b.2, (box h (m t)).2, rank_mul_sub_le, u.rank_sub h cl.measurableSet, v.rank_sub (m t) cl'.measurableSet,
        symmDiff_of_ge s, symmDiff_of_ge s', Measure.real, Measure.real]
      linarith [ENNReal.toReal_lt_of_lt_ofReal l, ENNReal.toReal_lt_of_lt_ofReal l']
  refine ⟨w, ext fun V m => ?_, ext fun V m => ?_⟩
  · simpa [m, prod_univ] using (h _ (box m .univ).1).trans (box m .univ).2
  · simpa [m, univ_prod] using (h _ (box .univ m).1).trans (box .univ m).2

end GaussianFoundations.Laurent.Label
