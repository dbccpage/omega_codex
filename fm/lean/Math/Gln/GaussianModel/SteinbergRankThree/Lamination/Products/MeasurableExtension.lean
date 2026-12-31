import Gln.GaussianModel.SteinbergRankThree.Adic.SaturatedComplete
import Gln.GaussianModel.SteinbergRankThree.Adic.BoundedOperators

namespace SteinbergRankThree

open GaussianFoundations Maass RankTwoForms Filter Topology MeasureTheory Set Function

variable {K : Lin} [Tensor K] [ValuedField K] {X : Type} [mX : MeasurableSpace X] {S : Set Site} {x y : Bop K} {u v : ℕ → Bop K}

namespace Bop

theorem rank_sub_mul (a : x * x = x) (b : y * y = y) (c : Commute x y) : (x - x * y).rank = x.rank - (x * y).rank := by
  have e : x * y * x = x * y := by rw [mul_assoc, ← c, ← mul_assoc, a]
  have f : x * y * y = x * y := by rw [mul_assoc, b]
  rw [eq_sub_iff_add_eq, ← rank_add_of_orthogonal, sub_add_cancel] <;> simp [sub_mul, mul_sub, ← mul_assoc, *]

def Nears (u : ℕ → Bop K) (x : Bop K) : Prop := Tendsto (fun n => (u n - x).rank) atTop (𝓝 0)

namespace Nears

theorem const (x : Bop K) : Nears (fun _ => x) x := by simp [Nears]

theorem mul (h : Nears u x) (k : Nears v y) : Nears (fun n => u n * v n) (x * y) :=
  squeeze_zero (fun _ => rank_nonneg _) (fun _ => rank_mul_sub_mul_le ..) (by simpa using h.add k)

theorem eq (h : Nears u x) (k : Nears v y) (e : ∀ n, u n = v n) : x = y :=
  sub_eq_zero.1 <| rank_eq_zero.1 <| (rank_nonneg _).antisymm' <| ge_of_tendsto' (by simpa using h.add k) fun n => by
    rw [← e, rank_sub_comm (u n)]; exact rank_triangle ..

theorem rank (h : Nears u x) : Tendsto (fun n => (u n).rank) atTop (𝓝 x.rank) :=
  tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun _ => abs_rank_sub_le ..) h)

end Nears

theorem exists_nears [Datum] [SaturatedField K] (o : ∀ n, (u n).On S) (l : ∀ n, ‖u n‖ ≤ 1) {ε : ℕ → ℝ} (t : Tendsto ε atTop (𝓝 0))
    (h : ∀ n, ∀ m ≥ n, (u n - u m).rank ≤ ε n) : ∃ x : Bop K, x.On S ∧ ‖x‖ ≤ 1 ∧ Nears u x := by
  classical
  let f := FreeRing.lift fun n : Option ℕ => fun m => u (n.getD m)
  have : Countable f.range := (countable_range f).to_subtype
  let U (n) : f.range := ⟨fun m => u (Option.getD n m), .of n, FreeRing.lift_of ..⟩
  obtain ⟨φ, k⟩ := exists_limit (.of atTop) f.range (by
    rintro _ ⟨p, rfl⟩
    induction p using FreeRing.induction_on with
    | neg_one => exact ⟨1, by simp⟩
    | of n => exact ⟨1, by simp [f, l]⟩
    | add p q a b => obtain ⟨⟨A, a⟩, B, b⟩ := And.intro a b; exact ⟨A + B, (a.and b).mono fun _ h => map_add f .. ▸ norm_add_le_of_le h.1 h.2⟩
    | mul p q a b => obtain ⟨⟨A, a⟩, B, b⟩ := And.intro a b; exact ⟨A * B, (a.and b).mono fun _ h => map_mul f .. ▸ norm_mul_le_of_le h.1 h.2⟩)
    (fun p => if p.1 = u then S else univ) (fun p => .of_forall fun n => by
      split_ifs with e; exacts [e ▸ o n, (exists_on _).choose_spec.2.mono (subset_univ _)]) countable_empty
  refine ⟨φ (U none), by simpa [U] using (k (U none)).1, (k _).2.1 _ (.of_forall l), squeeze_zero (fun _ => rank_nonneg _) (fun n => ?_) t⟩
  rw [← (k (U n)).2.2.2.1 (u n) (.of_forall fun _ => rfl), ← map_sub]
  exact (k _).2.2.1 _ (Ultrafilter.of_le _ (eventually_atTop.2 ⟨n, h n⟩))

end Bop

namespace Lam

variable {μ : Measure X} [IsFiniteMeasure μ]

theorem tendsto_real_iUnion {Z : ℕ → Set X} (h : Monotone Z) : Tendsto (fun n => μ.real (Z n)) atTop (𝓝 (μ.real (⋃ n, Z n))) :=
  (ENNReal.tendsto_toReal (by finiteness)).comp (tendsto_measure_iUnion_atTop h)

theorem dynkin {p : Set X → Prop} {𝒜 : Set (Set X)} (gen : mX = .generateFrom 𝒜) (pi : IsPiSystem 𝒜) (top : univ ∈ 𝒜) (base : ∀ Z ∈ 𝒜, p Z)
    (diff : ∀ Z Z', MeasurableSet Z → MeasurableSet Z' → Z' ⊆ Z → p Z → p Z' → p (Z \ Z'))
    (lim : ∀ Z : ℕ → Set X, Monotone Z → (∀ n, MeasurableSet (Z n)) → (∀ n, p (Z n)) → p (⋃ n, Z n)) : ∀ Z, MeasurableSet Z → p Z := by
  have c (Z) (m : MeasurableSet Z) (h : p Z) : p Zᶜ := compl_eq_univ_sdiff Z ▸ diff _ _ .univ m (by simp) (base _ top) h
  refine MeasurableSpace.induction_on_inter gen pi (compl_univ (α := X) ▸ c _ .univ (base _ top)) base c fun Z d m h => ?_
  rw [← iUnion_accumulate]
  have a (n) : MeasurableSet (accumulate Z n) := .iUnion fun n => .iUnion fun _ => m n
  refine lim _ monotone_accumulate a fun n => ?_
  induction n with
  | zero => simpa using h 0
  | succ n k =>
    have a := a n
    convert c _ (a.compl.diff (m _)) (diff _ _ a.compl (m _) (disjoint_accumulate d n.lt_add_one).subset_compl_left (c _ a k) (h _)) using 1
    simp [accumulate_succ, compl_sdiff, union_comm]

theorem eq_zero_of_generators {f : Set X → Bop K} {𝒜 : Set (Set X)} (gen : mX = .generateFrom 𝒜) (pi : IsPiSystem 𝒜) (top : univ ∈ 𝒜)
    (base : ∀ Z ∈ 𝒜, f Z = 0) (add : ∀ Z Z', MeasurableSet Z → MeasurableSet Z' → Disjoint Z Z' → f (Z ∪ Z') = f Z + f Z')
    (l : ∀ Z, MeasurableSet Z → (f Z).rank ≤ μ.real Z) : ∀ Z, MeasurableSet Z → f Z = 0 := by
  have e {Z Z'} (m : MeasurableSet Z) (m' : MeasurableSet Z') (l : Z' ⊆ Z) (e : f Z' = 0) : f (Z \ Z') = f Z := by
    rw [← add_zero (f _), ← e, ← add _ _ (m.diff m') m' disjoint_sdiff_left, sdiff_union_of_subset l]
  refine dynkin gen pi top base (fun _ _ m m' l a b => (e m m' l b).trans a) fun Z h m k => ?_
  refine Bop.rank_eq_zero.1 ((Bop.rank_nonneg _).antisymm' (ge_of_tendsto' (tendsto_sub_nhds_zero_iff.2 (tendsto_real_iUnion (μ := μ) h).neg) fun n => ?_))
  rw [← e (.iUnion m) (m n) (subset_iUnion ..) (k n), neg_sub_neg, ← measureReal_sdiff (subset_iUnion ..) (m n)]
  exact l _ (.diff (.iUnion m) (m n))

variable [Datum]

variable (μ S) in
structure CutPair (p q : Set X × Bop K) : Prop where
  measurable : MeasurableSet p.1
  idem : p.2 * p.2 = p.2
  sites : p.2.On S
  norm_le : ‖p.2‖ ≤ 1
  commute : Commute p.2 q.2
  rank_eq : (p.2 * q.2).rank = μ.real (p.1 ∩ q.1)

variable (μ S) in
structure IsCutting (e : Set X → Bop K) : Prop where
  sites (Z) : (e Z).On S
  norm_le (Z) : ‖e Z‖ ≤ 1
  inter {Z Z'} : MeasurableSet Z → MeasurableSet Z' → e (Z ∩ Z') = e Z * e Z'
  union {Z Z'} : MeasurableSet Z → MeasurableSet Z' → Disjoint Z Z' → e (Z ∪ Z') = e Z + e Z'
  rank_eq {Z} : MeasurableSet Z → (e Z).rank = μ.real Z

theorem exists_isCutting [SaturatedField K] {B : Set (Set X × Bop K)} (gen : mX = .generateFrom (Prod.fst '' B)) (pi : IsPiSystem (Prod.fst '' B))
    (top : univ ∈ Prod.fst '' B) (h : ∀ p ∈ B, ∀ q ∈ B, CutPair S μ p q) : ∃ e, IsCutting S μ e ∧ ∀ p ∈ B, e p.1 = p.2 := by
  obtain ⟨M, sub, max⟩ := zorn_subset_nonempty {B : Set (Set X × Bop K) | ∀ p ∈ B, ∀ q ∈ B, CutPair S μ p q} (fun C l c _ =>
    ⟨⋃₀ C, fun p ⟨A, a, m⟩ q ⟨A', b, n⟩ => (c.total a b).elim (fun k => l b _ (k m) _ n) fun k => l a _ m _ (k n), fun _ => subset_sUnion_of_mem⟩) B h
  replace h {Z Z' x y} (a : (Z, x) ∈ M) (b : (Z', y) ∈ M) := max.1 _ a _ b
  have idem {Z x} (a : (Z, x) ∈ M) : x * x = x := (h a a).idem
  have com {Z Z' x y} (a : (Z, x) ∈ M) (b : (Z', y) ∈ M) : Commute x y := (h a b).commute
  have rk₂ {Z Z' x y} (a : (Z, x) ∈ M) (b : (Z', y) ∈ M) : (x * y).rank = μ.real (Z ∩ Z') := (h a b).rank_eq
  have rk {Z x} (a : (Z, x) ∈ M) : x.rank = μ.real Z := by simpa [idem a] using rk₂ a a
  have le {Z Z' x y} (a : (Z, x) ∈ M) (b : (Z', y) ∈ M) (l : Z ⊆ Z') : x * y = x := by
    rw [eq_comm, ← sub_eq_zero, ← Bop.rank_eq_zero, Bop.rank_sub_mul (idem a) (idem b) (com a b), rk₂ a b, rk a, inter_eq_left.2 l, sub_self]
  have new {Z x} (m : MeasurableSet Z) (i : x * x = x) (o : Bop.On S x) (n : ‖x‖ ≤ 1) (r : x.rank = μ.real Z)
      (k : ∀ Z' y, (Z', y) ∈ M → Commute x y ∧ (x * y).rank = μ.real (Z ∩ Z')) : (Z, x) ∈ M := by
    refine max.mem_of_prop_insert ?_
    rintro p (rfl | a) q (rfl | b)
    exacts [⟨m, i, o, n, rfl, by simpa [i]⟩, ⟨m, i, o, n, (k _ _ b).1, (k _ _ b).2⟩,
      { h a a with commute := (k _ _ a).1.symm, rank_eq := by rw [← (k _ _ a).1, (k _ _ a).2, inter_comm] }, h a b]
  have diff {Z Z' x y} (a : (Z, x) ∈ M) (b : (Z', y) ∈ M) (l : Z' ⊆ Z) : (Z \ Z', x - y) ∈ M := by
    have e := le b a l
    have f := (com a b).eq.trans e
    have m := (h b b).measurable
    refine new ((h a a).measurable.diff m) (by simp [sub_mul, mul_sub, idem a, idem b, e, f]) ((h a a).sites.sub (h b b).sites) ?_ ?_
      fun Y w c => ⟨(com a c).sub_left (com b c), ?_⟩
    · rw [sub_eq_add_neg]; exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le (h a a).norm_le (by simpa using (h b b).norm_le))
    · rw [measureReal_sdiff l m (measure_ne_top μ _), ← rk a, ← rk b, ← f, Bop.rank_sub_mul (idem a) (idem b) (com a b)]
    · have g : x * w * y = y * w := by rw [mul_assoc, com c b, ← mul_assoc, f]
      rw [sub_mul, ← g, Bop.rank_sub_mul (IsIdempotentElem.mul_of_commute (com a c) (idem a) (idem c)) (idem b) ((com a b).mul_left (com c b)), g,
        rk₂ a c, rk₂ b c, ← measureReal_sdiff (by gcongr) (m.inter (h c c).measurable) (measure_ne_top μ _)]
      exact congrArg _ (inter_sdiff_distrib_right ..).symm
  have all : ∀ Z, MeasurableSet Z → ∃ x, (Z, x) ∈ M := by
    refine dynkin gen pi top (forall_mem_image.2 fun p m => ⟨_, sub m⟩) (fun _ _ _ _ l ⟨_, a⟩ ⟨_, b⟩ => ⟨_, diff a b l⟩) fun Z l m a => ?_
    choose u a using a
    have t := tendsto_real_iUnion (μ := μ) l
    obtain ⟨x, o, n, k⟩ := Bop.exists_nears (fun n => (h (a n) (a n)).sites) (fun n => (h (a n) (a n)).norm_le) (tendsto_sub_nhds_zero_iff.2 t.neg)
      fun n k e => by
        rw [Bop.rank_sub_comm, rk (diff (a k) (a n) (l e)), measureReal_sdiff (l e) (m n) (measure_ne_top μ _), neg_sub_neg]
        exact sub_le_sub_right (measureReal_mono (subset_iUnion ..) (measure_ne_top μ _)) _
    refine ⟨x, new (.iUnion m) ((k.mul k).eq k fun n => idem (a n)) o n (tendsto_nhds_unique (k.rank.congr fun n => rk (a n)) t) fun Y w c =>
      ⟨(k.mul (.const w)).eq (.mul (.const w) k) fun n => com (a n) c, tendsto_nhds_unique ((k.mul (.const w)).rank.congr fun n => rk₂ (a n) c) ?_⟩⟩
    rw [iUnion_inter]; exact tendsto_real_iUnion (l.inter monotone_const)
  have all (Z) : ∃ x : Bop K, x.On S ∧ ‖x‖ ≤ 1 ∧ (MeasurableSet Z → (Z, x) ∈ M) := by
    by_cases m : MeasurableSet Z
    exacts [(all Z m).imp fun _ a => ⟨(h a a).sites, (h a a).norm_le, fun _ => a⟩, ⟨0, by simp [m]⟩]
  choose e o n k using all
  have eq {Z x} (a : (Z, x) ∈ M) : e Z = x := by
    have b := k _ (h a a).measurable
    rw [← le b a le_rfl, com b a, le a b le_rfl]
  refine ⟨e, ⟨o, n, fun {Z Z'} m m' => ?_, fun {Z Z'} m m' d => ?_, fun m => rk (k _ m)⟩, fun p m => eq (sub m)⟩
  · obtain ⟨a, b, c⟩ := And.intro (k _ m) (And.intro (k _ m') (k _ (m.inter m')))
    have g : e Z * e Z' * e (Z ∩ Z') = e (Z ∩ Z') := by rw [mul_assoc, com b c, le c b (by simp), com a c, le c a (by simp)]
    rw [← g, eq_comm, ← sub_eq_zero, ← Bop.rank_eq_zero, Bop.rank_sub_mul (IsIdempotentElem.mul_of_commute (com a b) (idem a) (idem b)) (idem c)
      ((com a c).mul_left (com b c)), g, rk₂ a b, rk c, sub_self]
  · rw [← sub_eq_iff_eq_add, ← eq (diff (k _ (m.union m')) (k _ m') (by simp)), union_sdiff_right, d.sdiff_eq_left]

end Lam

end SteinbergRankThree
