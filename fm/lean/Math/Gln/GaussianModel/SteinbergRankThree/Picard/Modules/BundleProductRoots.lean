import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.ScaleSequences
import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.IntersectionNumbers.SignedCorankSum
import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.IntersectionNumbers.Cancellation
import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.IntersectionNumbers.SingleFactor
import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.IntersectionNumbers.RootModule.NullSpace

namespace SteinbergRankThree.Picard.Modules

open GaussianFoundations Maass Hodge Filter Topology MeasureTheory Numbers

noncomputable section

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var} [v.Pointed] {ι Λ : Type}
  (W : Windows v ι Λ) (𝓛 : LeafFamily v) (d : ℕ) (y : ι → v.variety.Cl) (β : Profile G) (good : Set G → Profile G → Prop) (D : Finset Λ)

structure Grids where
  u : ℕ → ℝ
  root : ι → ℕ → ℕ → ℕ → Root Ω G P
  sites : ι → ℕ → Set Site
  one_le (n) : 1 ≤ u n
  large : Tendsto u (hyperfilter ℕ) atTop
  apart (n) : (W.sheaves D (u n)).Apart (sites · n)
  hung (i a b) : IsBoundedRootSequence v u (sites i) (root i a b)
  size (i) (a b : ℕ) : ∀ᶠ n in hyperfilter ℕ, exc (root i a b n).source (root i a b n).null ≤ (1 + (2 + 2 * (a + b : ℝ)) ^ 2) * (root i a b n).unit
  flat (i h) {a b} {e : ℕ → Λ} : Deep d a b → (∀ k, e k ∈ D) → IsFlat 𝓛 h u β (fun n k => (W.sheaves D (u n)).frame (e k) i) (root i a b)
  counts (i) {a} : a ∈ D → Counts 𝓛 u β (fun n => (W.sheaves D (u n)).frame a i) (sites i) d (y i ⬝ y i) (root i)
  exceeds (i) {a} : a ∈ D → Exceeds S u β (fun n => (W.sheaves D (u n)).frame a i) (W.width a i) (y i ⬝ y i) (root i)
  full {i j} (p : Pair v u β) (a b a' b') : p.Apart (sites i) (sites j) →
    p.Full good (Surface.Var.jointVolume (mixed (y i) a b) (mixed (y j) a' b')) (root i (a + 2) (b + 2)) (root j a' b')

variable {W 𝓛 d y β good D}

namespace Grids

variable (g : Grids W 𝓛 d y β good D)

abbrev run : Run W 𝓛 β (1 + (2 + 2 * (d + 1 + d : ℝ)) ^ 2) D where
  __ := g
  root i e := if e = 1 then g.root i (d + 1) d else g.root i d (d + 1)
  lies i e := by split <;> exact (g.hung ..).lies
  width_eq i e := by split <;> exact (g.hung ..).width
  size i e := by split; exacts [mod_cast g.size i (d + 1) d, by simpa [add_comm] using g.size i d (d + 1)]
  flat i e h _ m := by split <;> exact g.flat i h (by constructor <;> nlinarith) m

omit [IsRich Ω] [v.Pointed] in
theorem _root_.SteinbergRankThree.Picard.Modules.Pair.rank_whole {u Q Q' r r'} {p : Pair v u β} (a : p.Apart Q Q') (x : IsBoundedRootSequence v u Q r) (x' : IsBoundedRootSequence v u Q' r') (n) :
    p.rank p.whole r r' n = (r n).single (p.T n) (u n) β * (r' n).single (p.T' n) (u n) β := by
  have o {r : Root Ω G P} {Q R} {T : Frame Ω G P} (l : r.Lies v Q) (t : T.sites ⊆ R) (q : Q ⊆ R) : On R (T.space ⊓ r.source) ∧ On R (r.rootRelations T (u n • β)) :=
    ⟨Class.inf _ (On.mono T.on_space t) (On.mono l.on_source q),
      Class.sup _ (On.mono (Frame.on_D ..) (Set.union_subset (l.sites_le.trans q) t)) (On.mono l.on_null q)⟩
  have i := o (T := p.T n) (x.lies n) Set.subset_union_left Set.subset_union_right
  have j := o (x'.lies n) ((p.disjoint n).union_left ((a.left n).symm.mono_right (p.le' n))).subset_compl_left
    (((a.right n).mono_left (p.le n)).union_left (a.roots n)).subset_compl_left
  rw [Pair.rank, inf_inf_inf_comm, excess_inf_sup_of_on_compl₂ i.1 i.2 j.1 j.2, Pair.unit, Root.single, Root.single]; ring

end Grids

omit [IsRich Ω] in
variable (S) in
theorem thin_isCell : ∀ᶠ β in thin G, IsCell S β := by
  have s := thin_support (interior_mem_nhds.2 S.nhd_mem)
  filter_upwards [thin_ne_zero, s, Lower.tendsto_star.eventually s, (tendsto_peak_thin.const_mul (100 * S.bound)).eventually_le_const (u := 1) (by simp)]
    with _ a b c d using ⟨a, b, c, d⟩

variable [Fintype ι] [DecidableEq ι] (leafy : W.HasExactLeafNets 𝓛)

include leafy

theorem Grids.thin_single (a i) (m : a ∈ W.good) {ε : ℝ} (e : 0 < ε) : ∀ᶠ β in thin G, IsCell S β → ∀ᶠ D in atTop, ∀ {good} (g : Grids W 𝓛 d y β good D),
    ∀ᶠ n in hyperfilter ℕ, letI s (k l) := (g.root i k l n).single ((W.sheaves D (g.u n)).frame a i) (g.u n) β
      |s (d + 1) d - s d (d + 1)| ≤ ε ∧ max (s (d + 1) d) (s d (d + 1)) ≤ (d + 1 / 2 + (1 + W.width a i)) ^ 2 + y i ⬝ y i + ε := by
  filter_upwards [Modules.thin_single 𝓛 d (y i ⬝ y i) (W.one_le a i) (half_pos e), leafy.eventually_sheaves_exact_on_tests] with β k t cell
  filter_upwards [t a m, eventually_ge_atTop {a}] with D t m _ g
  replace m := Finset.singleton_subset_iff.1 m
  obtain ⟨x, z, s, s', p, q⟩ := k (g.counts i m) (g.exceeds i m) (t _ g.one_le g.large cell i) cell g.large
    (fun n => (W.width_eq i (g.one_le n) m).trans (mul_comm ..)) (fun _ => ⟨rfl, rfl⟩) fun n => ((g.apart n).apart i).symm
  exact ((s.sub s').abs.eventually_le_const (by linarith)).and ((s.max s').eventually_le_const (by linarith))

theorem Grids.nonempty_parameterData (rules : HasRules v.frames) {s : ℝ} (z : s ≠ 0) (small : ∀ i, Small (s • y i)) (pos : 0 < d) {good} (ample : Ample good)
    (g : ∀ β, IsCell S β → ∀ D, Grids W 𝓛 d (s • y ·) β (good β) D) : Nonempty (SignedSumData W 𝓛 y) := by
  classical
  choose N m sum using exists_signed rules
  choose N' m' slim using exists_nhds_hasSmallGraphs S
  refine ⟨fun β => if c : IsCell S β then Run.filter fun D => (g β c D).run else ⊥, -8 * s ^ 2, fun x => N x ∩ N' x, by simpa, fun x => inter_mem (m x) (m' x),
    (thin_isCell S).mono fun β c => by simpa only [c, dite_true] using Run.flattens _ c, fun {a} i e m => ?_, fun {κ} _ e U k ε ε0 => ?_⟩
  · refine ⟨(d + 1 / 2 + (1 + W.width a i)) ^ 2 + (s • y i) ⬝ (s • y i) + 1, ?_⟩
    filter_upwards [thin_isCell S, thin_single (d := d) (y := (s • y ·)) leafy a i m one_pos] with β c l
    simp only [c, dite_true]
    refine (Run.eventually _).2 ((l c).mono fun D l => (l (g β c D)).mono fun n l => ?_)
    obtain rfl | rfl := Int.units_eq_one_or e
    exacts [by simpa [Root.single, Signed.unit, Signed.signedRootRelations, Sheaves.unit_eq] using le_of_max_le_left l.2,
      by simpa [Root.single, Signed.unit, Signed.signedRootRelations, Sheaves.unit_eq] using le_of_max_le_right l.2]
  choose o null x sub using k
  filter_upwards [eventually_pi fun j => ((slim (x j)).filter_mono nhdsWithin_le_nhds).and
    (sum (x j) _ (fun _ m => (sub j m).1) (o j) (null j) ample pos (small (e (.inl j))) (small (e (.inr j))) ε ε0)]
    with θ k a fine two matching δ δ0
  filter_upwards [thin_isCell S, eventually_all.2 (k · |>.2), leafy.whole_pair, leafy.matching,
    eventually_all.2 fun i => thin_single (d := d) (y := (s • y ·)) leafy a i fine (Real.sqrt_pos.2 δ0)] with β c sum whole pairs single
  simp only [c, dite_true, Run.eventually]
  filter_upwards [eventually_ge_atTop {a}, whole a fine, pairs a fine matching fun j => (k j).1 _ fun _ m => (sub j m).2, eventually_all.2 (single · c)]
    with D m whole pairs single
  generalize g β c D = g
  have f (j) : W.Factors β D g.u a (e (.inl j)) (e (.inr j)) := ⟨g.one_le, g.large, c, Finset.singleton_subset_iff.1 m, by simp, two _, two _⟩
  have apart (j) : (f j).pair.Apart (g.sites (e (.inl j))) (g.sites (e (.inr j))) :=
    ⟨fun n => (g.apart n).apart _, fun n => (g.apart n).apart _, fun n => (g.apart n).disjoint (f j).ne⟩
  obtain ⟨X, regular, graph⟩ := pairs g.large f
  filter_upwards [graph, eventually_all.2 (single · g), eventually_all.2 fun j => sum j (f j).pair
    ⟨apart j, g.counts _ (f j).mem, g.counts _ (f j).mem, fun _ _ => g.full _ _ _ _ _ (apart j), regular j, whole (f j)⟩ (graph.mono fun _ x => x.2 j)]
    with n graph single sum
  refine ⟨(X · n), graph.1, fun j => ⟨(graph.2 j).on, le_of_eq_of_le ?_ ((abs_sub ..).trans (add_le_add (sum j) ((abs_mul ..).trans_le
    ((mul_le_mul (single (e (.inl j))).1 (single (e (.inr j))).1 (abs_nonneg _) (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt δ0.le)))))⟩⟩
  have : (g.run.signed n).pair β a (e (.inl j)) (e (.inr j)) (X j n) =
      signed d fun k l k' l' => (f j).pair.rank (X j) (g.root (e (.inl j)) k l) (g.root (e (.inr j)) k' l') n := by
    simp [Signed.pair, signed, Pair.rank, Pair.unit, Signed.unit, Signed.signedRootRelations, Signed.frame, Sheaves.unit_eq]; ring
  rw [this, ← abs_neg]; congr 1
  simp only [signed, Pair.rank_whole (apart j) (g.hung ..) (g.hung ..)]
  simp [integral_const_mul, Surface.Var.shiftCl]; ring

end

end SteinbergRankThree.Picard.Modules
