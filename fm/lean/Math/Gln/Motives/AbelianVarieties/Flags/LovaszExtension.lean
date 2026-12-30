import Gln.Motives.AbelianVarieties.Flags.DecreasingFamilies
import Gln.Motives.AbelianVarieties.Flags.FlatTriangles
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace AbelianMotives.Flags
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped BigOperators NNReal

universe u v
variable {L M N : Type*} [CompleteLattice L] [GaussianFoundations.RankLattice L] [CompleteSpace L] [CompleteLattice M] [GaussianFoundations.RankLattice M] [CompleteSpace M] [CompleteLattice N] [GaussianFoundations.RankLattice N] [CompleteSpace N] {a b c d s t : ℝ}

namespace Lovasz
open GaussianFoundations GaussianFoundations.Flag
variable {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] {f : α → ℝ} {P : α → Prop} {W : ℕ → α} {n : ℕ} {y z : GaussianFoundations.Flag α}

def lay (f : α → ℝ) (y : GaussianFoundations.Flag α) (t : ℝ) : ℝ := f (y t) - if t ≤ 0 then f ⊤ else 0
def piece (f : α → ℝ) (A B : α) (X : Between A B) : ℝ := f X.1 - f A
def Sub (P : α → Prop) (f : α → ℝ) : Prop := ∀ X, P X → ∀ Y, P Y → f (X ⊓ Y) + f (X ⊔ Y) ≤ f X + f Y

theorem piece_bot {A B : α} (h : A ≤ B) : piece f A B ⊥ = 0 := by
  rw [piece, Between.val_bot, inf_eq_left.2 h, sub_self]
theorem piece_top (A B : α) : piece f A B ⊤ = f B - f A := rfl

theorem integrates_const (bot : f ⊥ = 0) (c : ℝ) : Integrates (lay f (const c)) (c * f ⊤) := by
  have k := Flag.integrates_layers (P := Measure.dirac ()) (X := fun _ => c) (f := fun _ => f ⊤) measurable_const measurable_const
    (integrable_const _) (integrable_const _)
  refine k.congr (fun t => ?_) (by rw [integral_dirac, mul_comm])
  rw [lay, const_apply]
  by_cases p : t ≤ c <;> simp [p, bot]

theorem sum_piece (h : Chain P W n) (bot : f ⊥ = 0) (X : α) : ∑ k ∈ .range n, (f (X ⊓ W (k + 1)) - f (X ⊓ W k)) = f X := by
  rw [Finset.sum_range_sub fun k => f (X ⊓ W k), h.top, h.bot, inf_top_eq, inf_bot_eq, bot, sub_zero]

theorem sum_layer_piece_eq_sub (h : Chain P W n) (bot : f ⊥ = 0) (y : GaussianFoundations.Flag α) (t : ℝ) :
    ∑ k ∈ .range n, lay (piece f (W k) (W (k + 1))) (y.map (induce (W k) (W (k + 1)))) t =
      lay f y t - ∑ k ∈ .range n, (f (y t ⊓ W (k + 1)) + f (W k) - (f (y t ⊓ W k) + f (y t ⊓ W (k + 1) ⊔ W k))) := by
  have u := sum_piece h bot (y t)
  have v := sum_piece h bot ⊤
  have e (k : ℕ) : W k ⊓ W (k + 1) = W k := inf_eq_left.2 (h.mono k.le_succ)
  simp only [top_inf_eq] at v
  simp only [lay, piece, map_apply, val_induce, Between.val_top, e]
  split_ifs <;> simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const_zero] at * <;> linarith

theorem sum_layer_piece_eq (h : Chain P W n) (bot : f ⊥ = 0) (r : range y ⊆ range W) (t : ℝ) :
    ∑ k ∈ .range n, lay (piece f (W k) (W (k + 1))) (y.map (induce (W k) (W (k + 1)))) t = lay f y t := by
  rw [sum_layer_piece_eq_sub h bot, Finset.sum_eq_zero fun k _ => ?_, sub_zero]
  obtain ⟨i, e⟩ := r (mem_range_self t)
  have l := h.mono k.le_succ
  rcases le_or_gt i k with p | p
  · have q : y t ≤ W k := e ▸ h.mono p
    rw [inf_eq_left.2 q, inf_eq_left.2 (q.trans l), sup_eq_right.2 q, sub_self]
  · have q : W (k + 1) ≤ y t := e ▸ h.mono p
    rw [inf_eq_right.2 q, inf_eq_right.2 (l.trans q), sup_eq_left.2 l, add_comm, sub_self]

theorem sum_layer_piece_le (h : Chain P W n) (hP : IsLat P) (bot : f ⊥ = 0) (sub : Sub P f) (m : y.In P) (t : ℝ) :
    ∑ k ∈ .range n, lay (piece f (W k) (W (k + 1))) (y.map (induce (W k) (W (k + 1)))) t ≤ lay f y t := by
  rw [sum_layer_piece_eq_sub h bot]
  refine sub_le_self _ (Finset.sum_nonneg fun k _ => sub_nonneg.2 ?_)
  have l := sub _ (hP.inf (m t) (h.mem (k + 1))) _ (h.mem k)
  rwa [inf_assoc, inf_eq_right.2 (h.mono k.le_succ)] at l

theorem integrates_graded {ι : Type*} {x : ι → GaussianFoundations.Flag α} {c : ℕ → ι → ℝ} (h : Graded P x W n c) (f : α → ℝ) (b : ι) :
    Integrates (fun t => ∑ k ∈ .range n, lay (piece f (W k) (W (k + 1))) ((x b).map (induce (W k) (W (k + 1)))) t)
      (∑ k ∈ .range n, c k b * (f (W (k + 1)) - f (W k))) := by
  refine Integrates.sum _ fun k => ?_
  rw [h.const k b]
  exact integrates_const (piece_bot (h.mono k.le_succ)) _

theorem integrates_layer₂ (h : y.IsFinite) (bot : f ⊥ = 0) : Integrates (lay f y) (∫ t, lay f y t) := by
  obtain ⟨W, n, c, g, r⟩ := exists_graded (y := fun _ : Unit => y) isLat_true (fun _ => h) (fun _ _ => trivial) ()
  exact ⟨((integrates_graded g f ()).congr (sum_layer_piece_eq g.toChain bot r) rfl).integrable, rfl⟩

theorem isFinite_map {β : Type*} [Lattice β] [BoundedOrder β] [RankLattice β] (h : y.IsFinite) (g : Map α β) : (y.map g).IsFinite :=
  (Set.Finite.image g h).subset (range_subset_iff.2 fun t => ⟨y t, mem_range_self t, rfl⟩)

variable [CompleteSpace α]

theorem isFinite_add (h : y.IsFinite) (k : z.IsFinite) : (y + z).IsFinite :=
  ((Set.Finite.image2 _ h k).insert ⊤).infClosure.subset (range_subset_iff.2 (h.add_mem k))

theorem in_add (hP : IsLat P) (h : y.IsFinite) (k : z.IsFinite) (hy : y.In P) (hz : z.In P) : (y + z).In P := by
  intro t
  refine infClosure_min (t := {X | P X}) ?_ (fun _ u _ v => hP.inf u v) (h.add_mem k t)
  rintro _ (rfl | ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩)
  exacts [hP.top, hP.sup (hy a) (hz b)]

theorem le_of_const (hP : IsLat P) (bot : f ⊥ = 0) (sub : Sub P f) (h : y.IsFinite) (k : z.IsFinite) (hy : y.In P) (hz : z.In P) {c : ℝ}
    (e : y + z = const c) : c * f ⊤ ≤ (∫ t, lay f y t) + ∫ t, lay f z t := by
  obtain ⟨W, n, d, g, r⟩ := exists_graded (y := fun b : Bool => bif b then y else z) hP (by rintro (_ | _) <;> assumption)
    (by rintro (_ | _) <;> assumption) true
  have u := (integrates_graded g f true).unique (integrates_layer₂ h bot) (sum_layer_piece_eq g.toChain bot r)
  have v := (integrates_graded g f false).le (integrates_layer₂ k bot) (sum_layer_piece_le g.toChain hP bot sub hz)
  have j := g.integral_joint r false fun p => (p.1 + p.2 - c) ^ 2
  have o : ∫ p, (p.1 + p.2 - c) ^ 2 ∂joint y z = 0 := by
    rw [← integral_law_add y z (fun x => (x - c) ^ 2) (by fun_prop), e, const, integral_comp _ _ _ (by fun_prop)]
    simp
  have z0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
    mul_nonneg (sub_nonneg.2 (rk_mono (g.mono i.le_succ))) (sq_nonneg _)).1 (j.symm.trans o)
  have s := sum_piece g.toChain bot ⊤
  simp only [top_inf_eq] at s
  refine le_trans (le_of_eq ?_) (add_le_add u.le v)
  rw [← s, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i m => ?_
  rcases mul_eq_zero.1 (z0 i m) with p | p
  · rw [← eq_of_le_of_rk_le (g.mono i.le_succ) (sub_eq_zero.1 p).le]
    ring
  · rw [← sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 p)]
    ring

theorem add_le (hP : IsLat P) (bot : f ⊥ = 0) (sub : Sub P f) (h : y.IsFinite) (k : z.IsFinite) (hy : y.In P) (hz : z.In P) :
    ∫ t, lay f (y + z) t ≤ (∫ t, lay f y t) + ∫ t, lay f z t := by
  classical
  have fin := isFinite_add h k
  obtain ⟨W, n, d, g, r⟩ := exists_graded (y := fun _ : Unit => y + z) hP (fun _ => fin) (fun _ => in_add hP h k hy hz) ()
  let p (i : ℕ) : Prop := W i ∈ range ⇑(y + z)
  let V (i : ℕ) : α := W (Nat.findGreatest p i)
  have p0 : p 0 := fin.exists_bot.imp fun _ e => e.trans g.bot.symm
  have fix {i : ℕ} (m : p i) : V i = W i := congrArg W (Nat.findGreatest_eq m)
  have step (i : ℕ) : V i ∈ range ⇑(y + z) := Nat.findGreatest_spec (P := p) i.zero_le p0
  have ch : Chain P V n := ⟨fun _ _ l => g.mono (Nat.findGreatest_mono_right p l), (fix p0).trans g.bot,
    (fix (fin.exists_top.imp fun _ e => e.trans g.top.symm)).trans g.top, fun _ => g.mem _⟩
  have rV : range ⇑(y + z) ⊆ range V := fun X m => by
    obtain ⟨i, rfl⟩ := r m
    exact ⟨i, fix m⟩
  have on (i : ℕ) : (y + z).meanOn (V i) = y.meanOn (V i) + z.meanOn (V i) := by
    obtain ⟨t, e⟩ := step i
    refine e ▸ meanOn_add_of_pair (le_of_eq ?_) t
    rw [GaussianFoundations.Flag.pair_self, GaussianFoundations.Flag.norm_add_sq, GaussianFoundations.Flag.pair_comm y (y + z), GaussianFoundations.Flag.pair_comm z (y + z), pair_add_self, add_comm y z, pair_add_self, GaussianFoundations.Flag.pair_comm z y]
    ring
  have each (i : ℕ) : ∫ t, lay (piece f (V i) (V (i + 1))) ((y + z).map (induce (V i) (V (i + 1)))) t ≤
      (∫ t, lay (piece f (V i) (V (i + 1))) (y.map (induce (V i) (V (i + 1)))) t) +
        ∫ t, lay (piece f (V i) (V (i + 1))) (z.map (induce (V i) (V (i + 1)))) t := by
    have l := ch.mono i.le_succ
    obtain ⟨c, e⟩ := eq_const (y := (y + z).map (induce (V i) (V (i + 1)))) fun t => by
      obtain ⟨j, e⟩ := rV (mem_range_self t)
      rcases le_or_gt j i with q | q
      · exact .inr (bot_unique (Between.le_def.2 (sup_le (inf_le_inf_right _ (e ▸ ch.mono q)) le_rfl)))
      · exact .inl (top_unique (Between.le_def.2 (le_sup_of_le_left (le_inf (e ▸ ch.mono q) le_rfl))))
    have low := hP.inf (ch.mem i) (ch.mem (i + 1))
    rw [e, (integrates_const (piece_bot l) c).eq]
    exact le_of_const (P := fun X : Between (V i) (V (i + 1)) => P X.1) ⟨low, ch.mem _, hP.inf, hP.sup⟩ (piece_bot l)
      (fun X u Y v => by have := sub _ u _ v; simp only [piece, Between.val_inf, Between.val_sup]; linarith)
      (isFinite_map h (induce _ _)) (isFinite_map k (induce _ _))
      (fun t => hP.sup (hP.inf (hy t) (ch.mem _)) low) (fun t => hP.sup (hP.inf (hz t) (ch.mem _)) low)
      (((isQuot_induce l).map_add (on i) (on (i + 1))).symm.trans e)
  have int {w : GaussianFoundations.Flag α} (m : w.IsFinite) := Integrates.sum (.range n) fun i =>
    integrates_layer₂ (isFinite_map m (induce (V i) (V (i + 1)))) (piece_bot (f := f) (ch.mono i.le_succ))
  rw [← (int fin).unique (integrates_layer₂ fin bot) (sum_layer_piece_eq ch bot rV)]
  exact ((Finset.sum_le_sum fun i _ => each i).trans_eq Finset.sum_add_distrib).trans
    (add_le_add ((int h).le (integrates_layer₂ h bot) (sum_layer_piece_le ch hP bot sub hy)) ((int k).le (integrates_layer₂ k bot) (sum_layer_piece_le ch hP bot sub hz)))

end Lovasz

section D
variable {y z : GaussianFoundations.Flag L} {D : Set L} {f : L → ℝ}
structure SimpleOn (D : Set L) (y : GaussianFoundations.Flag L) : Prop where
  simple : GaussianFoundations.Flag.IsFinite y
  mem (t : ℝ) : y t ∈ D
structure IsBasisLattice (D : Set L) : Prop where
  sub : IsSublattice D
  bot : ⊥ ∈ D
  top : ⊤ ∈ D

protected theorem _root_.FiniteCoverTheory.Flags.Simple.inf (h : GaussianFoundations.Flag.IsFinite y) (k : GaussianFoundations.Flag.IsFinite z) : GaussianFoundations.Flag.IsFinite (y ⊓ z) :=
  (Set.Finite.image2 (· ⊓ ·) h k).subset (range_subset_iff.2 fun t => mem_image2_of_mem (mem_range_self t) (mem_range_self t))
protected theorem _root_.FiniteCoverTheory.Flags.Simple.sup (h : GaussianFoundations.Flag.IsFinite y) (k : GaussianFoundations.Flag.IsFinite z) : GaussianFoundations.Flag.IsFinite (y ⊔ z) :=
  (Set.Finite.image2 (· ⊔ ·) h k).subset (range_subset_iff.2 fun t => mem_image2_of_mem (mem_range_self t) (mem_range_self t))
protected theorem _root_.FiniteCoverTheory.Flags.Simple.isFinite_add₂ (h : GaussianFoundations.Flag.IsFinite y) (k : GaussianFoundations.Flag.IsFinite z) : GaussianFoundations.Flag.IsFinite (y + z) :=
  Lovasz.isFinite_add h k
protected theorem _root_.FiniteCoverTheory.Flags.Simple.dil (h : GaussianFoundations.Flag.IsFinite y) (s : ℝ) : GaussianFoundations.Flag.IsFinite ((s : ℝ) • y) :=
  ((Set.Finite.insert ⊤ h).insert ⊥).subset (range_subset_iff.2 (y.comp_mem _))
protected theorem _root_.FiniteCoverTheory.Flags.Simple.push (h : GaussianFoundations.Flag.IsFinite y) (g : GaussianFoundations.Flag.Map L M) : GaussianFoundations.Flag.IsFinite (GaussianFoundations.Flag.map y g) :=
  Lovasz.isFinite_map h g

namespace SimpleOn
theorem top_mem (h : SimpleOn D y) : ⊤ ∈ D :=
  h.simple.exists_top.elim fun t e => e ▸ h.mem t
theorem bot_mem (h : SimpleOn D y) : ⊥ ∈ D :=
  h.simple.exists_bot.elim fun t e => e ▸ h.mem t
theorem isLat (h : SimpleOn D y) (l : IsSublattice D) : GaussianFoundations.Flag.IsLat (· ∈ D) :=
  ⟨h.bot_mem, h.top_mem, fun u v => l.infClosed u v, fun u v => l.supClosed u v⟩
theorem mono {E : Set L} (h : SimpleOn D y) (l : D ⊆ E) : SimpleOn E y := by
  obtain ⟨fin, m⟩ := h
  exact ⟨fin, range_subset_iff.1 ((range_subset_iff.2 m).trans l)⟩
protected theorem shift (h : SimpleOn D y) (s : ℝ) : SimpleOn D (GaussianFoundations.Flag.shift y s) :=
  ⟨FiniteCoverTheory.Flags.Simple.shift h.simple s, GaussianFoundations.Flag.In.shift (P := (· ∈ D)) h.mem s⟩
protected theorem inf (h : SimpleOn D y) (k : SimpleOn D z) (l : IsSublattice D) : SimpleOn D (y ⊓ z) :=
  ⟨FiniteCoverTheory.Flags.Simple.inf h.simple k.simple, fun t => l.infClosed (h.mem t) (k.mem t)⟩
protected theorem sup (h : SimpleOn D y) (k : SimpleOn D z) (l : IsSublattice D) : SimpleOn D (y ⊔ z) :=
  ⟨FiniteCoverTheory.Flags.Simple.sup h.simple k.simple, fun t => l.supClosed (h.mem t) (k.mem t)⟩
protected theorem dil (h : SimpleOn D y) (s : ℝ) : SimpleOn D ((s : ℝ) • y) :=
  ⟨FiniteCoverTheory.Flags.Simple.dil h.simple s, fun t =>
    insert_subset h.bot_mem (insert_subset h.top_mem (range_subset_iff.2 h.mem)) (y.comp_mem _ t)⟩
protected theorem clip (h : SimpleOn D y) (a b : ℝ) : SimpleOn D (clip y a b) := by
  refine ⟨FiniteCoverTheory.Flags.Simple.sup (FiniteCoverTheory.Flags.Simple.inf h.simple (simple_anchor b)) (simple_anchor a), fun t => ?_⟩
  rw [FiniteCoverTheory.Flags.clip_apply_eq_ite]
  split_ifs
  exacts [h.top_mem, h.mem t, h.bot_mem]
end SimpleOn

protected theorem SimpleOn.simpleOn_add (h : SimpleOn D y) (k : SimpleOn D z) (l : IsSublattice D) : SimpleOn D (y + z) :=
  ⟨FiniteCoverTheory.Flags.Simple.isFinite_add₂ h.simple k.simple, Lovasz.in_add (h.isLat l) h.simple k.simple h.mem k.mem⟩
protected theorem SimpleOn.chord (h : SimpleOn D y) (k : SimpleOn D z) (l : IsSublattice D) (u : unitInterval) : SimpleOn D (chord y z u) :=
  (h.dil _).simpleOn_add (k.dil _) l

theorem IsBasisLattice.simpleOn_anchor (h : IsBasisLattice D) (a : ℝ) : SimpleOn D (GaussianFoundations.Flag.const a) := by
  refine ⟨simple_anchor a, fun t => ?_⟩
  rw [GaussianFoundations.Flag.const_apply]
  split_ifs
  exacts [h.top, h.bot]
theorem IsBasisLattice.simpleOn_ind (h : IsBasisLattice D) {X : L} (m : X ∈ D) : SimpleOn D (GaussianFoundations.Flag.ind X) := by
  refine ⟨simple_ind X, fun t => ?_⟩
  rw [GaussianFoundations.Flag.ind_apply]
  split_ifs
  exacts [h.top, m, h.bot]

theorem IsBasisLattice.dense_simpleOn (h : IsBasisLattice D) (d : Dense D) : Dense {y : GaussianFoundations.Flag L | SimpleOn D y} := by
  have fin {y : GaussianFoundations.Flag L} (k : y.IsFinite) : y ∈ closure {y : GaussianFoundations.Flag L | SimpleOn D y} := by
    refine k.induction (p := (· ∈ closure {y : GaussianFoundations.Flag L | SimpleOn D y})) (fun c => subset_closure (h.simpleOn_anchor c)) fun z c _ t m => ?_
    exact map_mem_closure₂ (f := fun (z : GaussianFoundations.Flag L) (X : L) => z + c • GaussianFoundations.Flag.ind X)
      (continuous_fst.cadd (continuous_const.dil (FiniteCoverTheory.Flags.continuous_ind.comp continuous_snd))) m (d (y t))
      fun _ u _ v => SimpleOn.simpleOn_add u ((h.simpleOn_ind v).dil c) h.sub
  refine dense_closure.1 fun y => Metric.mem_closure_iff.2 fun ε p => ?_
  obtain ⟨φ, s, r, l⟩ := y.exists_finite (half_pos p)
  exact ⟨_, fin (y.isFinite_comp s r), by rw [dist_comm]; exact l.trans_lt (half_lt_self p)⟩

theorem SimpleOn.spread_add_le_of_submodular (h : SimpleOn D y) (k : SimpleOn D z) (l : IsSublattice D) (bot : f ⊥ = 0)
    (sub : ∀ X ∈ D, ∀ Y ∈ D, f (X ⊓ Y) + f (X ⊔ Y) ≤ f X + f Y) : spread f (y + z) ≤ spread f y + spread f z :=
  Lovasz.add_le (h.isLat l) bot sub h.simple k.simple h.mem k.mem

theorem spread_neg (f : L → ℝ) (y : GaussianFoundations.Flag L) : spread (fun X => -f X) y = -spread f y := by
  rw [spread, spread, ← integral_neg]
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp only [layer]
  split_ifs <;> ring

theorem SimpleOn.le_spread_add_of_supermodular (h : SimpleOn D y) (k : SimpleOn D z) (l : IsSublattice D) (bot : f ⊥ = 0)
    (sup : ∀ X ∈ D, ∀ Y ∈ D, f X + f Y ≤ f (X ⊓ Y) + f (X ⊔ Y)) : spread f y + spread f z ≤ spread f (y + z) := by
  have e := h.spread_add_le_of_submodular (f := fun X => -f X) k l (neg_eq_zero.2 bot) fun X u Y v => by linarith [sup X u Y v]
  simp only [spread_neg] at e
  linarith
end D

end AbelianMotives.Flags
