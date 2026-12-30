import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.SingleFactor

namespace SteinbergRankThree.Picard.Modules

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset Function Divisor

noncomputable section

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var} {𝓛 : LeafFamily v} {h J : ℕ}
  {u : ℕ → ℝ} {β : Profile G}

theorem IsCell.fits (c : IsCell S β) {T : Frame Ω G P} {s : ℝ} (m : T ∈ S.frames) (l : s ≤ T.width) : S.Fits T (s • β) :=
  ⟨m, (tsupport_smul_subset ..).trans (c.small.trans interior_subset), by
    rw [peak_smul]; nlinarith [c.wide, max_le l T.width_pos.le, le_max_right s 0]⟩

namespace Branch.Thin

variable {b : ℕ → Branch 𝓛 J} (x : Branch.Thin u b) (k : Fin J → ℕ) {T : ℕ → Frame Ω G P}

include x

theorem width (j) : ∃ C, ∀ᶠ n in hyperfilter ℕ, (((b n).leaf j).frame (k j)).width ∈ Set.Icc 1 (C * u n) := by
  obtain ⟨c, l⟩ := x.start j
  obtain ⟨d, m⟩ := x.step j
  refine ⟨c + k j * d, ?_⟩
  filter_upwards [l, m, (x.long j).eventually_ge_atTop (k j)] with n ⟨_, _⟩ ⟨_, _⟩ l
  rw [Leaf.width_eq _ l]; constructor <;> nlinarith [(k j).cast_nonneg (α := ℝ)]

theorem peaks (C : ℝ) : ∀ᶠ n in hyperfilter ℕ, (∀ j, C * ((b n).α j).peak ≤ 1) ∧ C * ∑ j, ((b n).α j).peak ≤ 1 :=
  have t (j) := tendsto_peak_thin.comp (x.thin j)
  (eventually_all.2 fun j => ((t j).const_mul C).eventually_le_const (by simp)).and
    (((tendsto_finsetSum univ fun j _ => t j).const_mul C).eventually_le_const (by simp))

variable (top : Tendsto u (hyperfilter ℕ) atTop) (c : IsCell S β) (w : Wide v u T) (d : ∀ n, Disjoint (b n).sites (T n).sites)

include top c w d

theorem hangs : ∀ᶠ n in hyperfilter ℕ, (b n).Hangs k (T n) (u n • β) := by
  obtain ⟨L, m, -⟩ := S.exists_frame one_pos
  filter_upwards [eventually_all.2 fun j => (x.thin j).eventually (S.thin_fits m), top.eventually_ge_atTop 2,
    eventually_all.2 fun j => (x.width k j).choose_spec, x.peaks S.bound] with n f p l s
  refine ⟨w.mem n, d n, c.fits (v.subset (w.mem n)) (w.le n), fun j => ⟨v.subset (Leaf.mem ..), (f j).small, (s.1 j).trans (l j).1⟩, ?_⟩
  rw [peak_smul, max_eq_left (by linarith), x.root]; nlinarith [c.wide]

theorem size : ∃ C, ∀ᶠ n in hyperfilter ℕ, exc ((T n).space ⊓ (b n).space k) ((b n).branchRelations k (T n) (u n • β)) ≤ C * ((T n).unit * u n ^ 2 * (b n).unit) := by
  choose C l using x.width k
  obtain ⟨D, t⟩ := w.order.choose_spec.2.isBoundedUnder_le
  refine ⟨β.area * (2 + D + ∑ j, C j) ^ 2, ?_⟩
  filter_upwards [x.hangs k top c w d, top.eventually_gt_atTop 0, eventually_map.1 t, eventually_all.2 l] with n y p t l
  have := (b n).unit_pos; have := (T n).unit_pos; have := (T n).width_pos; have := S.one_le_bound
  have s := sum_le_sum (s := univ) fun j _ => (l j).2
  have wide := y.wide
  rw [div_le_iff₀ p] at t; rw [← sum_mul] at s; rw [x.root] at wide
  refine y.excess_branchRelations_le.trans <| le_of_le_of_eq (b := (T n).unit * (u n • β).area * (b n).unit * (2 + D + ∑ j, C j) ^ 2) ?_ (by simp [p.le]; ring)
  rw [x.root]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ ?_ 2) (by have := area_nonneg (u n • β); positivity)
  · have := sum_nonneg (s := univ) fun j _ => add_nonneg (zero_le_one.trans (l j).1) (mul_nonneg (zero_le_one.trans this) (peak_nonneg ((b n).α j)))
    have := peak_nonneg (u n • β); positivity
  · rw [div_le_iff₀ p, sum_add_distrib, ← mul_sum]; linarith

end Branch.Thin

variable (𝓛 u) in
structure ThinBranchSequence where
  I : ℕ
  b : ℕ → Branch 𝓛 I
  thin : Branch.Thin u b
  k : Fin I → ℕ

abbrev ThinBranchSequence.raise (B : ThinBranchSequence 𝓛 u) (l : Fin B.I) (e : ℕ) : ThinBranchSequence 𝓛 u := { B with k := B.k + Pi.single l e }

variable {ι Λ : Type} [Fintype ι] [DecidableEq ι]

variable (𝓛 ι Λ h u) in
structure Setup where
  β : Profile G
  M : ℕ → Sheaves v ι Λ
  d : ℕ → Λ
  t : ℕ → ℕ → Fin h → Ω.Map Unit Unit
  r : ι → ℕ → Root Ω G P
  Q : ι → ℕ → Set Site
  pos (n) : 0 < u n
  large : Tendsto u (hyperfilter ℕ) atTop
  cell : IsCell S β
  width {a} (i) : a ≤ h → ∃ w ≥ 1, ∀ n, ((M n).frame (d a) i).width = u n * w
  complex (n) : (M n).IsComplex d (t n)
  lies (i n) : (r i n).Lies v (Q i n)
  root (i n) : (r i n).frame.width = u n
  size (i) : ∃ C, ∀ᶠ n in hyperfilter ℕ, exc (r i n).source (r i n).null ≤ C * (r i n).unit
  flat (i) : IsFlat 𝓛 h u β (fun n a => (M n).frame (d (min a h)) i) (r i)
  flat_leaf {a} (i) : a ≤ h → IsFlat 𝓛 𝓛.h u β (fun n _ => (M n).frame (d a) i) (r i)
  exact (B : ι → ThinBranchSequence 𝓛 u) : (∀ n, (M n).Apart fun i => ((B i).b n).sites) →
    ∀ᶠ n in hyperfilter ℕ, (M n).ExactOn (u n • β) (fun i => (B i).b n) (fun i => (B i).k) d (t n)

namespace Setup

variable (X : Setup 𝓛 h u ι Λ)

def part (n : ℕ) (i : ι) (o : Option (ThinBranchSequence 𝓛 u)) : Part Ω G P := o.elim ((X.r i n).part (u n • X.β) (X.Q i n)) fun B => (B.b n).part B.k (u n • X.β)

omit [Fintype ι] in
theorem part_eq (n i) : X.part n i none = (X.r i n).part (u n • X.β) (X.Q i n) ∧ ∀ B, X.part n i (some B) = (B.b n).part B.k (u n • X.β) := ⟨rfl, fun _ => rfl⟩

def unit (n : ℕ) (i : ι) (o : Option (ThinBranchSequence 𝓛 u)) : ℝ := (X.M n).unit i * u n ^ 2 * (X.part n i o).unit

inductive Diagram : ∀ {g : ℕ}, (ℕ → Λ) → (ℕ → ℕ → Fin g → Ω.Map Unit Unit) → (ℕ → ι → Option (ThinBranchSequence 𝓛 u)) → Prop
  | own (s) : Diagram X.d X.t fun _ => s
  | leaf {a} (s i) (B : ThinBranchSequence 𝓛 u) (l) : a ≤ h →
    Diagram (fun _ => X.d a) (fun n e => ((B.b n).leaf l).op (B.k l + e)) fun e => update s i (some (B.raise l e))

variable {g : ℕ} (d : ℕ → Λ) (t : ℕ → ℕ → Fin g → Ω.Map Unit Unit) (s : ℕ → ι → Option (ThinBranchSequence 𝓛 u))

def Holds : Prop := (∀ n, (X.M n).Apart fun i => (X.part n i (s 0 i)).sites) →
  Nearly t (fun n a => (X.M n).top univ (d a) fun i => X.part n i (s a i)) (fun n a => (X.M n).bot univ (d a) fun i => X.part n i (s a i))
    fun n => ∏ i, X.unit n i (s 0 i)

omit [Fintype ι] in
theorem frame_pos (n i) : 0 < (X.M n).unit i * u n ^ 2 := mul_pos ((X.M n).unit_eq (X.d 0) i ▸ Frame.unit_pos _) (pow_pos (X.pos n) 2)

omit [Fintype ι] in
theorem unit_pos (n i o) : 0 < X.unit n i o := mul_pos (X.frame_pos n i) (o.rec (X.lies i n).unit_pos fun _ => Branch.unit_pos _)

omit [Fintype ι] in
theorem wide {a} (l : a ≤ h) (i) : Wide v u fun n => (X.M n).frame (X.d a) i := by
  obtain ⟨w, p, e⟩ := X.width i l
  exact ⟨fun n => (X.M n).mem .., fun n => e n ▸ le_mul_of_one_le_right (X.pos n).le p, w, by linarith, by simp [e, (X.pos _).ne']⟩

namespace Diagram

variable {X d t s} (x : X.Diagram d t s)

include x

section

omit [Fintype ι]

theorem term {e} (l : e ≤ g) : ∃ a ≤ h, d e = X.d a := by cases x; exacts [⟨e, l, rfl⟩, ⟨_, ‹_›, rfl⟩]

theorem steady (n e i) : (X.part n i (s e i)).sites = (X.part n i (s 0 i)).sites ∧ X.unit n i (s e i) = X.unit n i (s 0 i) ∧ (s e i = none ↔ s 0 i = none) := by
  cases x with
  | own => simp
  | leaf s j => by_cases c : i = j <;> simp [c, part, unit]

theorem flat (j) : IsFlat 𝓛 g u X.β (fun n a => (X.M n).frame (d (min a g)) j) (X.r j) := by cases x; exacts [X.flat j, X.flat_leaf j ‹_›]

theorem hang {j} (z : s 0 j = none) (B) : X.Diagram d t fun e => update (s e) j (some B) := by
  cases x with
  | own => exact .own _
  | leaf s i B' l a =>
    have n : i ≠ j := by rintro rfl; simp at z
    simp only [update_comm n]; exact .leaf _ i B' l a

end

theorem aside [IsRich Ω] (q : ∀ n, (X.M n).Apart fun i => (X.part n i (s 0 i)).sites) {j} (z : s 0 j = none) : ∀ᶠ n in hyperfilter ℕ,
    (X.M n).Aside (univ.erase j) (fun i => (X.part n i (s 0 i)).sites) d (t n) (fun e i => X.part n i (s e i)) j := by
  have off (n a i k) := ((q n).apart i).mono_left ((X.M n).sites_le a k)
  have : ∀ᶠ n in hyperfilter ℕ, ∀ e ≤ g, ∀ i, ∀ B ∈ s e i, (B.b n).Hangs B.k ((X.M n).frame (d e) i) (u n • X.β) := by
    refine (Set.finite_Iic g).eventually_all.2 fun e l => eventually_all.2 fun i => ?_
    obtain ⟨a, l, eq⟩ := x.term l
    have o (n) := (x.steady n e i).1 ▸ (off n (X.d a) i i).symm
    generalize s e i = B at o
    obtain _ | B := B
    · simp
    · simpa [eq] using B.thin.hangs B.k X.large X.cell (X.wide l i) o
  filter_upwards [this] with n y
  have fits (i) := X.cell.fits (v.subset (X.lies i n).mem) (X.root i n).ge
  have root {a i} (l : a ≤ h) (o : Disjoint (X.M n).sites (X.Q i n)) := And.intro ((X.wide l i).mem n)
    (And.intro (X.cell.fits (v.subset ((X.wide l i).mem n)) ((X.wide l i).le n)) (o.symm.mono_right ((X.M n).sites_le (X.d a) i)))
  have fine {e} (l : e ≤ g) (i) : (X.part n i (s e i)).Fine v ((X.M n).frame (d e) i) := by
    have := y e l i
    obtain ⟨a, l, eq⟩ := x.term l
    have o := (x.steady n e i).1 ▸ (q n).apart i
    generalize s e i = B at this o
    obtain _ | B := B; exacts [eq ▸ (X.lies i n).fine (fits i) (root l o).1 (root l o).2.1 (root l o).2.2, (this B rfl).fine]
  replace fine {e} (l : e ≤ g) (i) (_ : i ∈ univ.erase j) := And.intro (fine l i) (x.steady n e i).1
  cases x with
  | own s =>
    have k {a} (c l) := (X.complex n).isSection (a := a) c l
    refine ⟨fine, fun c l => On.mono (k c l).on Set.subset_union_left, fun c l => (k c l).isLocal j,
      fun c l => Lin.Map.image_le_iff.2 fun _ m => Lin.Map.mem_preimage.2 ((k c l).mem m), fun {a} c l i _ => ?_, fun c e l m => (X.complex n).comm c e l m.1⟩
    have o := (q n).apart i; have y₀ := y a l.le i; have y₁ := y (a + 1) l i
    beta_reduce at o y₀ y₁ ⊢
    generalize s i = B at o y₀ y₁
    obtain _ | B := B
    exacts [(X.lies i n).takes (fits i) ((k c l).isLocal i) (k c l).on o (root l.le o) (root l o),
      (y₀ B rfl).takes (y₁ B rfl) ((k c l).isLocal i) (k c l).on o]
  | @leaf a s i B l ah =>
    have m : i ∈ univ.erase j := mem_erase.2 ⟨by rintro rfl; simp at z, mem_univ _⟩
    have le : ((B.b n).leaf l).sites ⊆ (X.part n i (update s i (some (B.raise l 0)) i)).sites := by simpa [part] using (B.b n).leaf_le l
    have o := ((B.b n).leaf l).on_op
    have k (e c j) := IsLocal.of_off (((B.b n).leaf l).isLocal e c).const (o e c) ((off n (X.d a) i j).symm.mono_left le)
    refine ⟨fine, fun c _ => On.mono (o _ c) fun _ x => .inr (Set.mem_biUnion m (le x)), fun c _ => k _ c j,
      fun c _ => image_le_of_off (o _ c) ((X.M n).on _) (((q n).apart i).symm.mono_left le), fun {e} c lt i' _ => ?_, fun {e _} c c' _ p => ?_⟩
    · have y₀ := y e lt.le i'
      obtain rfl | ne := eq_or_ne i' i
      · simpa [part] using (y₀ (B.raise l e) (by simp)).takes_leaf (y (e + 1) lt i' (B.raise l (e + 1)) (by simp)) (j := l)
          (by simp [Pi.single_add, add_assoc]) c
      have dj := ((q n).disjoint ne.symm).mono_left le
      have ap := (q n).apart i'
      simp only [update_of_ne ne] at y₀ dj ap ⊢
      generalize s i' = B' at y₀ dj ap
      obtain _ | B' := B'
      exacts [(X.lies i' n).takes (fits i') (k _ c i') (o _ c) dj (root ah ap) (root ah ap), (y₀ B' rfl).takes (y₀ B' rfl) (k _ c i') (o _ c) dj]
    · have := inf_le (f := fun i' => (X.part n i' (update s i (some (B.raise l e)) i')).space) m p.2
      rw [update_self] at this
      exact ((B.b n).leaf l).acts.comm c c' (by simpa using inf_le (f := fun j => (((B.b n).leaf j).frame ((B.raise l e).k j)).space) (mem_univ l) this.2)

theorem base (z : ∀ i, s 0 i ≠ none) : X.Holds d t s := by
  have p {ε} (e : 0 < ε) (n) : 0 ≤ ε * ∏ i, X.unit n i (s 0 i) := (mul_pos e (prod_pos fun i _ => X.unit_pos ..)).le
  intro q ε e
  choose B eq using fun i => Option.ne_none_iff_exists'.1 (z i)
  cases x with
  | own s =>
    refine (X.exact B (by simpa [eq, part] using q)).mono fun n y => y.own.of_eq (p e n) (fun _ _ => rfl) ?_ ?_ <;>
      simp [eq, part, Sheaves.top, Sheaves.bot, Sheaves.forest, Sheaves.sheafRelations, inf_univ_eq_iInf, sup_univ_eq_iSup]
  | leaf s i B' l a =>
    obtain rfl : B' = B i := by simpa [ThinBranchSequence.raise] using eq i
    have k (n e j) : X.part n j (update s i (some ((B i).raise l e)) j) = ((B j).b n).part (update (fun j => (B j).k) i ((B i).k + Pi.single l e) j) (u n • X.β) := by
      obtain rfl | ne := eq_or_ne j i
      · simp [part]
      · simp [ne, part, show s j = some (B j) by simpa [ne] using eq j]
    refine (X.exact B (by simpa [k] using q)).mono fun n y => (y.leaf i l a).of_eq (p e n) (fun _ _ => rfl) ?_ ?_ <;>
      simp [k, Sheaves.top, Sheaves.bot, Sheaves.forest, Sheaves.sheafRelations, inf_univ_eq_iInf, sup_univ_eq_iSup]

end Diagram

theorem split (n a j) (s : ι → Option (ThinBranchSequence 𝓛 u)) (o) :
    ((X.M n).top univ a fun i => X.part n i (update s j o i)) = ((X.M n).top (univ.erase j) a fun i => X.part n i (s i)) ⊓ (X.part n j o).space ∧
    ((X.M n).bot univ a fun i => X.part n i (update s j o i)) =
      ((X.M n).bot (univ.erase j) a fun i => X.part n i (s i)) ⊔ (X.part n j o).ties ((X.M n).frame a j) := by
  unfold Sheaves.top Sheaves.bot
  constructor <;> conv_lhs => rw [← insert_erase (mem_univ j)]
  · rw [inf_insert, inf_assoc, inf_comm (Part.space _)]; congr 2; exacts [inf_congr rfl (by simp +contextual), by simp]
  · rw [sup_insert, sup_comm]; congr 1; exacts [sup_congr rfl (by simp +contextual), by simp]

theorem prod_update (n j) (s : ι → Option (ThinBranchSequence 𝓛 u)) (o) :
    ∏ i, X.unit n i (update s j o i) = ((X.M n).unit j * u n ^ 2 * ∏ i ∈ univ.erase j, X.unit n i (s i)) * (X.part n j o).unit := by
  rw [← mul_prod_erase _ _ (mem_univ j), update_self, unit, mul_right_comm, prod_congr rfl fun i m => by rw [update_of_ne (ne_of_mem_erase m)]]

variable {X d t s} [IsRich Ω]

theorem Diagram.holds (I : Finset ι) (x : X.Diagram d t s) (z : ∀ i, s 0 i = none → i ∈ I) : X.Holds d t s := by
  induction I using Finset.induction generalizing g d s with
  | empty => exact x.base (by simpa using z)
  | insert j I _ k =>
    by_cases! e : s 0 j ≠ none
    · exact k x fun i m => (mem_insert.1 (z i m)).resolve_left fun y => e (y ▸ m)
    intro q
    have self (a) : update (s a) j none = s a := update_eq_self_iff.2 ((x.steady 0 a j).2.2.2 e).symm
    have := (x.flat j).step (ρ := fun n => (X.M n).unit j * u n ^ 2) (κ := fun i n => X.unit n i (s 0 i)) (notMem_erase j univ) q
      (fun n => by simpa [e, part] using X.lies j n) (x.aside q e) (fun n => mul_pos (X.frame_pos n j) (prod_pos fun _ _ => X.unit_pos ..))
      (fun a l => ?_) (fun a l i => ?_) fun I' b thin off c => ?_
    · convert this using 3 with n a n a n
      exacts [by simpa only [self, X.part_eq, Root.part] using (X.split n (d a) j (s a) none).1, by simpa only [self, X.part_eq, Root.part] using (X.split n (d a) j (s a) none).2,
        by simpa only [self, X.part_eq, Root.part] using X.prod_update n j (s 0) none]
    · obtain ⟨a', l, eq⟩ := x.term l
      obtain ⟨w, -, y⟩ := X.width j l
      exact ⟨w ^ 2, fun n => by rw [eq, Frame.rk_space, y, Sheaves.unit_eq]; linarith⟩
    · obtain ⟨a', l, eq⟩ := x.term l
      obtain ⟨w, -, y⟩ := X.width i l
      have o (n) := (x.steady n a i).1 ▸ ((q n).apart i).mono_left ((X.M n).sites_le (X.d a') i)
      simp only [← (x.steady _ a i).2.1, eq]
      generalize s a i = B at o
      obtain _ | B := B
      · obtain ⟨C, c⟩ := X.size i
        exact ⟨w ^ 2 * C, c.mono fun n c => (((X.lies i n).excess_rootRelations_le (o n) _).trans (mul_le_mul_of_nonneg_left c (rk_nonneg _))).trans_eq <| by
          simp [Frame.rk_space, y, Sheaves.unit_eq, unit, part]; ring⟩
      · simpa [Sheaves.unit_eq, unit, part] using B.thin.size B.k X.large X.cell (X.wide l i) fun n => (o n).symm
    let B : ThinBranchSequence 𝓛 u := ⟨I', b, thin, c⟩
    have few (a B i) (m : update (s a) j (some B) i = none) : i ∈ I := by
      have n : i ≠ j := by rintro rfl; simp at m
      exact (mem_insert.1 (z i ((x.steady 0 a i).2.2.1 (by simpa [n] using m)))).resolve_left n
    have apart (a c n) : (X.M n).Apart fun i => (X.part n i (update (s a) j (some { B with k := c }) i)).sites := by
      have y (i) : (X.part n i (update (s a) j (some { B with k := c }) i)).sites = if i = j then (b n).sites else (X.part n i (s 0 i)).sites := by
        split; exacts [by simp [*, part, B], by simp [(x.steady n a i).1, ‹¬_›]]
      have := off n; have := (b n).countable; obtain ⟨_, _, _⟩ := q n
      simp only [y, Set.disjoint_union_right, Set.disjoint_iUnion_right, mem_erase, mem_univ, and_true, Pairwise] at *
      exact ⟨by grind, by grind [Disjoint.symm], by simp only [Pairwise]; grind [Disjoint.symm]⟩
    refine ⟨?_, fun a l i => ?_⟩
    · simpa only [X.split, X.prod_update, X.part_eq, Branch.part] using k (x.hang e B) (few 0 B) (apart 0 c)
    obtain ⟨a', l, eq⟩ := x.term l
    simpa only [X.split, X.prod_update, X.part_eq, Branch.part, eq, (x.steady _ a _).2.1] using k (.leaf (s a) j B i l) (few a _) (apart a _)

variable (X) in
theorem nearly (q : ∀ n, (X.M n).Apart (X.Q · n)) : Nearly X.t (fun n a => (X.M n).space (X.d a) ⊓ univ.inf fun i => (X.r i n).source)
    (fun n a => univ.sup fun i => (X.r i n).rootRelations ((X.M n).frame (X.d a) i) (u n • X.β)) fun n => ∏ i, (X.M n).unit i * u n ^ 2 * (X.r i n).unit := by
  simpa only [Sheaves.top, Sheaves.bot, unit, X.part_eq, Root.part] using (Diagram.own (X := X) fun _ => Option.none).holds univ (fun _ _ => mem_univ _) q

end Setup

end

end SteinbergRankThree.Picard.Modules
