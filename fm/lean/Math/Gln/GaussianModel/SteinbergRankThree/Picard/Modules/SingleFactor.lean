import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.BranchesRoots

namespace SteinbergRankThree.Picard.Modules

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset Function

noncomputable section

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var} {ι Λ : Type} {h : ℕ}

omit [Tensor Ω] [Complete Ω] in
theorem graph_zero_mem (C : Class Ω) : C (0 : Ω.Map Unit Unit).graph := by rw [← Lin.Map.ofMat_zero]; exact Class.HasMap.ofMat _

namespace Sheaves

variable (M : Sheaves v ι Λ) (s : Finset ι) (a : Λ) (p : ι → Part Ω G P)

def top : Ω.Sub Unit := M.space a ⊓ s.inf fun i => (p i).space

def bot : Ω.Sub Unit := s.sup fun i => (p i).ties (M.frame a i)

def ambient : Ω.Sub Unit := s.inf fun i => (M.frame a i).space ⊓ (p i).space

structure Apart (Q : ι → Set Site) : Prop where
  countable (i) : (Q i).Countable
  apart (i) : Disjoint M.sites (Q i)
  disjoint : Pairwise fun i j => Disjoint (Q i) (Q j)

variable {M} {Q : ι → Set Site}

theorem Apart.factors (x : M.Apart Q) : Pairwise fun i j => Disjoint ((M.frame a i).sites ∪ Q i) ((M.frame a j).sites ∪ Q j) := fun i j n => by
  simp only [Set.disjoint_union_left, Set.disjoint_union_right]
  exact ⟨⟨M.disjoint a n, ((x.apart i).mono_left (M.sites_le a j)).symm⟩, (x.apart j).mono_left (M.sites_le a i), x.disjoint n⟩

variable (M) in
structure Aside (Q : ι → Set Site) (d : ℕ → Λ) (t : ℕ → Fin h → Ω.Map Unit Unit) (p : ℕ → ι → Part Ω G P) (j : ι) : Prop where
  fine {a : ℕ} : a ≤ h → ∀ i ∈ s, (p a i).Fine v (M.frame (d a) i) ∧ (p a i).sites = Q i
  «on» {a : ℕ} (c) : a < h → On (M.sites ∪ ⋃ i ∈ s, Q i) (t a c).graph
  isLocal {a : ℕ} (c) : a < h → IsLocal v (t a c) (M.frame (d a) j) (M.frame (d (a + 1)) j)
  space {a : ℕ} (c) : a < h → (t a c).image (M.space (d a)) ≤ M.space (d (a + 1))
  takes {a : ℕ} (c) : a < h → ∀ i ∈ s, Part.Takes (t a c) (M.frame (d a) i) (M.frame (d (a + 1)) i) (p a i) (p (a + 1) i)
  comm {a : ℕ} {x} (c e) : a + 1 < h → x ∈ M.top s (d a) (p a) → t (a + 1) c (t a e x) = t (a + 1) e (t a c x)

variable {s} {d : ℕ → Λ} {t : ℕ → Fin h → Ω.Map Unit Unit} {p : ℕ → ι → Part Ω G P} {j : ι}

theorem Aside.exists_test (x : M.Aside s Q d t p j) (q : M.Apart Q) (n : j ∉ s) : ∃ X : Test v h, (X.frame = fun a => M.frame (d (min a h)) j) ∧
    X.sites = M.sites ∪ (⋃ i ∈ s, Q i) ∧ (∀ a < h, X.op a = t a) ∧
      ∀ a ≤ h, X.space a = M.top s (d a) (p a) ∧ X.coef a = M.ambient s (d a) (p a) ∧ X.rel a = M.bot s (d a) (p a) := by
  have f (a i m) := (x.fine (min_le_right a h) i m).1
  have e (a i m) := (x.fine (min_le_right a h) i m).2
  have l {i} (m : i ∈ s) : Q i ⊆ M.sites ∪ ⋃ i ∈ s, Q i := Set.subset_union_of_subset_right (Set.subset_biUnion_of_mem (u := Q) m) _
  have o (a b) {i} (m : i ∈ s) : (M.frame b i).sites ∪ (p (min a h) i).sites ⊆ (M.sites ∪ ⋃ i ∈ s, Q i) \ (M.frame b j).sites :=
    e a i m ▸ Set.subset_sdiff.2 ⟨Set.union_subset ((M.sites_le b i).trans Set.subset_union_left) (l m),
      (q.factors b (ne_of_mem_of_not_mem m n)).mono_right Set.subset_union_left⟩
  have w {a} (l : a < h) : min a h = a ∧ min (a + 1) h = a + 1 := by omega
  refine ⟨{
    frame a := M.frame (d (min a h)) j
    space a := M.top s (d (min a h)) (p (min a h))
    coef a := M.ambient s (d (min a h)) (p (min a h))
    rel a := M.bot s (d (min a h)) (p (min a h))
    op a c := if a < h then t a c else 0
    sites := M.sites ∪ ⋃ i ∈ s, Q i
    countable := M.countable.union (s.countable_toSet.biUnion fun i _ => q.countable i)
    mem _ := M.mem ..
    sites_le _ := (M.sites_le ..).trans Set.subset_union_left
    const_space a := Class.inf _ (M.const _) (Class.finsetInf _ fun i m => (f a i m).const_space)
    const_coef a := Class.finsetInf _ fun i m => Class.inf _ (v.const_space (M.mem ..)) (f a i m).const_space
    const_rel a := Class.finsetSup _ fun i m => (f a i m).const_starRelations
    on_space a := Class.inf _ (On.mono (M.on _) Set.subset_union_left) (Class.finsetInf _ fun i m => On.mono (f a i m).on_space (e a i m ▸ l m))
    on_coef a := Class.finsetInf _ fun i m => On.mono (Class.inf _ (On.mono (Frame.on_space _) Set.subset_union_left)
      (On.mono (f a i m).on_space Set.subset_union_right)) (o a _ m)
    on_rel a := Class.finsetSup _ fun i m => On.mono (f a i m).on_ties (o a _ m)
    on_op a c := by split; exacts [x.on c ‹_›, graph_zero_mem _]
    le a := le_inf (inf_le_of_left_le (M.le ..)) (Finset.le_inf fun i m => inf_le_inf (M.le ..) (inf_le m))
    isLocal a c := by
      split
      · simpa only [w ‹_›] using x.isLocal c ‹_›
      · exact ⟨graph_zero_mem _, by simp, by simp⟩
    op_coef a c := by
      split
      · simp only [w ‹_›]; exact image_finsetInf_le fun i m => image_inf_le (x.takes c ‹_› i m).frame (x.takes c ‹_› i m).space
      · simp
    op_rel a c := by
      split
      · simp only [w ‹_›]; exact image_finsetSup_le fun i m => (x.takes c ‹_› i m).ties
      · simp
    acts := ⟨fun {a y} c m => ?_, fun {a y} c c' m => ?_⟩ }, rfl, rfl, fun a l => by simp [l], fun a l => by simp [l]⟩
  · split
    · simp only [w ‹_›] at m ⊢
      exact image_inf_le (x.space c ‹_›) (image_finsetInf_le fun i m => (x.takes c ‹_› i m).space) (Lin.Map.mem_image.2 ⟨y, m, rfl⟩)
    · exact zero_mem _
  · by_cases l : a + 1 < h
    · have k : a < h := by omega
      simp only [w k, l, k, ite_true] at m ⊢; exact x.comm c c' l m
    · simp [l]

theorem Aside.excess_ambient_eq_prod (x : M.Aside s Q d t p j) (q : M.Apart Q) {a} (l : a ≤ h) : exc (M.ambient s (d a) (p a)) (M.bot s (d a) (p a)) =
    ∏ i ∈ s, exc ((M.frame (d a) i).space ⊓ (p a i).space) ((p a i).ties (M.frame (d a) i)) :=
  excess_finsetInf (q.factors (d a)) fun i m => let ⟨f, e⟩ := x.fine l i m
    e ▸ ⟨Class.inf _ (On.mono (Frame.on_space _) Set.subset_union_left) (On.mono f.on_space Set.subset_union_right), f.on_ties⟩

end Sheaves

def Test.zero (T : ℕ → Frame Ω G P) (R : Set Site) (c : R.Countable) (m : ∀ a, T a ∈ v.frames) (l : ∀ a, (T a).sites ⊆ R) : Test v h where
  frame := T
  space _ := ⊥
  coef _ := ⊥
  rel _ := ⊥
  op _ _ := 0
  sites := R
  countable := c
  mem := m
  sites_le := l
  const_space _ := Class.bot _
  const_coef _ := Class.bot _
  const_rel _ := Class.bot _
  on_space _ := Class.bot _
  on_coef _ := Class.bot _
  on_rel _ := Class.bot _
  on_op _ _ := graph_zero_mem _
  le _ := bot_le
  isLocal _ _ := ⟨graph_zero_mem _, by simp, by simp⟩
  op_coef := by simp
  op_rel := by simp
  acts := ⟨fun _ _ => zero_mem _, fun _ _ _ => rfl⟩

def Nearly (t : ℕ → ℕ → Fin h → Ω.Map Unit Unit) (N Z : ℕ → ℕ → Ω.Sub Unit) (κ : ℕ → ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ n in hyperfilter ℕ, Exact (t n) (N n) (Z n) (ε * κ n)

theorem IsFlat.step {𝓛 : LeafFamily v} {u β r} {M : ℕ → Sheaves v ι Λ} {d : ℕ → Λ} {j} (f : IsFlat 𝓛 h u β (fun n a => (M n).frame (d (min a h)) j) r)
    {s : Finset ι} {Q : ℕ → ι → Set Site} {t : ℕ → ℕ → Fin h → Ω.Map Unit Unit} {p : ℕ → ℕ → ι → Part Ω G P} {ρ : ℕ → ℝ} {κ : ι → ℕ → ℝ}
    (ne : j ∉ s) (q : ∀ n, (M n).Apart (Q n)) (lies : ∀ n, (r n).Lies v (Q n j)) (x : ∀ᶠ n in hyperfilter ℕ, (M n).Aside s (Q n) d (t n) (p n) j)
    (pos : ∀ n, 0 < ρ n * ∏ i ∈ s, κ i n) (frame : ∀ a ≤ h, ∃ C, ∀ n, rk ((M n).frame (d a) j).space ≤ C * ρ n)
    (size : ∀ a ≤ h, ∀ i, ∃ C, ∀ᶠ n in hyperfilter ℕ, exc (((M n).frame (d a) i).space ⊓ (p n a i).space) ((p n a i).ties ((M n).frame (d a) i)) ≤ C * κ i n)
    (reg : ∀ (I) (b : ℕ → Branch 𝓛 I), Branch.Thin u b → (∀ n, Disjoint (b n).sites ((M n).sites ∪ ⋃ i ∈ s, Q n i)) → ∀ k,
      Nearly t (fun n a => (M n).top s (d a) (p n a) ⊓ (b n).space k) (fun n a => (M n).bot s (d a) (p n a) ⊔ (b n).branchRelations k ((M n).frame (d a) j) (u n • β))
        (fun n => (ρ n * ∏ i ∈ s, κ i n) * (b n).unit) ∧
      ∀ a ≤ h, ∀ l, Nearly (fun n e => ((b n).leaf l).op (k l + e)) (fun n e => (M n).top s (d a) (p n a) ⊓ (b n).space (k + Pi.single l e))
        (fun n e => (M n).bot s (d a) (p n a) ⊔ (b n).branchRelations (k + Pi.single l e) ((M n).frame (d a) j) (u n • β)) fun n => (ρ n * ∏ i ∈ s, κ i n) * (b n).unit) :
    Nearly t (fun n a => (M n).top s (d a) (p n a) ⊓ (r n).source) (fun n a => (M n).bot s (d a) (p n a) ⊔ (r n).rootRelations ((M n).frame (d a) j) (u n • β))
      fun n => (ρ n * ∏ i ∈ s, κ i n) * (r n).unit := by
  have : ∀ n, ∃ X : Test v h, (X.frame = fun a => (M n).frame (d (min a h)) j) ∧ X.sites = (M n).sites ∪ (⋃ i ∈ s, Q n i) ∧
      ((M n).Aside s (Q n) d (t n) (p n) j → (∀ a < h, X.op a = t n a) ∧ ∀ a ≤ h, X.space a = (M n).top s (d a) (p n a) ∧
        X.coef a = (M n).ambient s (d a) (p n a) ∧ X.rel a = (M n).bot s (d a) (p n a)) := by
    intro n
    by_cases x : (M n).Aside s (Q n) d (t n) (p n) j
    · simpa only [x, true_imp_iff] using x.exists_test (q n) ne
    · exact ⟨.zero _ _ ((M n).countable.union (s.countable_toSet.biUnion fun i _ => (q n).countable i)) (fun _ => (M n).mem ..)
        fun _ => ((M n).sites_le ..).trans Set.subset_union_left, rfl, rfl, fun y => (x y).elim⟩
  choose X fr si eq using this
  have := f X _ fr (fun n => ?_) pos (fun a l => ?_) fun I b thin off k ε e => ?_
  · intro ε e
    filter_upwards [this ε e, x] with n y x
    obtain ⟨o, eq⟩ := eq n x
    exact y.of_eq le_rfl o (fun a l => by simp only [eq a l]) fun a l => by simp only [eq a l, min_eq_left l]
  · have : Q n j ⊆ (X n).sitesᶜ := Disjoint.subset_compl_left <| by
      simpa [si, (q n).apart j] using fun i m => (q n).disjoint (ne_of_mem_of_not_mem m ne)
    exact Set.subset_compl_iff_disjoint_right.1 ((lies n).subset.trans this)
  · obtain ⟨C, c⟩ := frame a l
    choose D k using size a l
    refine ⟨C * ∏ i ∈ s, D i, ?_⟩
    filter_upwards [x, (eventually_all_finset s).2 fun i _ => k i] with n x k
    simp only [(eq n x).2 a l, min_eq_left l, x.excess_ambient_eq_prod (q n) l]
    rw [mul_mul_mul_comm, ← prod_mul_distrib]
    exact mul_le_mul (c n) (Finset.prod_le_prod₀ (fun _ _ => exc_nonneg ..) k) (prod_nonneg fun _ _ => exc_nonneg ..) ((rk_nonneg _).trans (c n))
  obtain ⟨own, leaf⟩ := reg I b thin (fun n => si n ▸ off n) k
  filter_upwards [x, own ε e, (Set.finite_Iic h).eventually_all.2 fun a l => eventually_all.2 fun c => leaf a l c ε e] with n x own leaf
  obtain ⟨o, eq⟩ := eq n x
  exact ⟨own.of_eq le_rfl (fun a l => (o a l).symm) (fun a l => by simp only [eq a l]) fun a l => by simp only [eq a l, fr, min_eq_left l],
    fun {a} c l => by simpa only [eq a l, fr, min_eq_left l] using leaf a l c⟩

end

end SteinbergRankThree.Picard.Modules
