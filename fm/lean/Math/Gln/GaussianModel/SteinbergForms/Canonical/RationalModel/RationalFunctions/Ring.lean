import Gln.GaussianModel.SteinbergForms.Canonical.RationalModel.RationalFunctions.Defs
import Gln.GaussianModel.SteinbergForms.Canonical.LimitFibre.Fibre.Forms
import Gln.GaussianModel.SteinbergForms.Canonical.NearlyIntegralOperators

noncomputable section

namespace SteinbergForms.Canonical.Model.Const
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Topology Filling
open SteinbergRankThree (Bop)
open SteinbergRankThree.Bop (Deep deep_iff)

variable [SteinbergRankThree.Datum] {n : ℕ} {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {s t c ε δ : ℝ} {S : Set Site} {𝒰 : Ultrafilter ℕ} [Unbounded (𝒰 : Filter ℕ)]
  {V : ValuedPow 𝒰 1 K} {v : SteinbergRankThree.Limit.Scaled V} {a b : ℕ → Y.Pt → Bop K}

variable (Y v) in
abbrev constant : Sequence n V := { scaled := v, Y _ := Y, unit := Y.unit, unit_eq _ := rfl, dim := Y.dim, dim_eq _ := rfl }

variable (L : (constant Y v).Limit)

def Rep (a : ℕ → Y.Pt → Bop K) (f : L.Pt → Bop V.K) : Prop := ∀ᶠ x in L.gauss.mean.ae, Goes V (fun i => a i (L.pt x i)) (f x)

theorem ae_iff {p : (ℕ → Y.Pt) → Prop} : (∀ᶠ x in L.gauss.mean.ae, p (L.pt x)) ↔ ∀ᶠ x in (constant Y v).mean.ae, p x := by
  rw [Sequence.mean, ← L.mean_eq, Weight.ae_map]; rfl

theorem tendsto_mean {f : ℕ → Y.Pt → ℝ} {F : L.Pt → ℝ} {C} (b : ∀ i y, f i y ∈ Set.Icc 0 C)
    (t : ∀ᶠ x in L.gauss.mean.ae, Tendsto (fun i => f i (L.pt x i)) 𝒰 (𝓝 (F x))) (B : Bdd F := by fun_prop) :
    Tendsto (fun i => Y.gauss.mean (f i)) 𝒰 (𝓝 (L.gauss.mean F)) := by
  have := Sequence.tendsto_mean (𝒴 := constant Y v) (F := fun x => F (L.pt.symm x)) (fun i y => (abs_of_nonneg (b i y).1).trans_le (b i y).2)
    ((ae_iff L).1 (by simpa using t)) (B.comp _)
  rw [Sequence.mean, ← L.mean_eq] at this
  simpa [Weight.map_apply] using this

theorem ae_tendsto {C : Type} [Countable C] {f : C → ℕ → Y.Pt → ℝ} (b : ∀ k i y, f k i y ∈ Set.Icc 0 1) (h : ∀ k, Tendsto (fun i => Y.gauss.mean (f k i)) 𝒰 (𝓝 0)) :
    ∀ᶠ x in L.gauss.mean.ae, ∀ k, Tendsto (fun i => f k i (L.pt x i)) 𝒰 (𝓝 0) := by
  refine (ae_iff L (p := fun x => ∀ k, Tendsto (fun i => f k i (x i)) 𝒰 (𝓝 0))).2 ?_
  have B (k i y) : |f k i y| ≤ 1 := (abs_of_nonneg (b k i y).1).trans_le (b k i y).2
  have T (k) (x : ℕ → Y.Pt) := tendsto_ultrafilterLimitMean_of_le (𝒰 := 𝒰) (.of_forall fun i => B k i (x i))
  have bd (k) : Bdd fun x : ℕ → Y.Pt => ultrafilterLimitMean 𝒰 fun i => f k i (x i) := .of_abs_le (g := fun _ => 1) fun _ => Weight.abs_le_const _ fun _ => B ..
  exact (Filling.Limit.ae_forall_eq_zero (w := fun _ => Y.gauss.mean) (fun k => .of_tendsto (T k) (bd k)) (fun k x => ge_of_tendsto' (T k x) fun _ => (b ..).1)
    fun k => tendsto_nhds_unique (Weight.tendsto_ultralimit₃ _ (T k) (bd k)) (h k)).mono fun x z k => z k ▸ T k x

variable {L} {f g : L.Pt → Bop V.K}

theorem exists_rep (h : ∀ i y, Deep t (a i y)) : ∃ f, Rep L a f := by
  choose f h using fun x => exists_goes (t := t) v (.of_forall fun i => by simpa using h i (L.pt x i))
  exact ⟨f, .of_forall h⟩

namespace Rep

theorem congr (h : Rep L a f) (e : f =ᶠ[L.gauss.mean.ae] g) : Rep L a g := (e.and h).mono fun _ h => h.1 ▸ h.2
protected theorem zero : Rep L 0 0 := .of_forall fun _ => .zero
protected theorem one : Rep L 1 1 := .of_forall fun _ => .one
protected theorem add (h : Rep L a f) (k : Rep L b g) : Rep L (a + b) (f + g) := (h.and k).mono fun _ h => h.1.add h.2
protected theorem sub (h : Rep L a f) (k : Rep L b g) : Rep L (a - b) (f - g) := (h.and k).mono fun _ h => h.1.sub h.2
protected theorem mul (h : Rep L a f) (k : Rep L b g) : Rep L (a * b) (f * g) := (h.and k).mono fun _ h => h.1.mul h.2
protected theorem perm (h : Rep L a f) (σ : Equiv.Perm Site) : Rep L (σ • a) (σ • f) := h.mono fun _ h => h.perm σ

protected theorem sum {α : Type*} (u : Finset α) {a : α → _} {f : α → _} (h : ∀ j, Rep L (a j) (f j)) : Rep L (fun i => ∑ j ∈ u, a j i) (∑ j ∈ u, f j) := by
  induction u using Finset.cons_induction with
  | empty => exact .zero
  | cons j _ _ ih => simpa only [Finset.sum_cons] using! (h j).add ih

variable (h : Rep L a f)
include h

theorem tendsto_length (s t) : Tendsto (fun i => Y.gauss.length s t (a i)) 𝒰 (𝓝 (L.gauss.length s t f)) :=
  tendsto_mean L (fun _ _ => Canonical.Limit.lenIn_mem ..) (h.mono fun _ h => by simpa using h.tendsto v s t)

theorem meanValuationCount_lt (l : s < t) (k : meanValuationCount L.toFibre t f < c) : ∀ᶠ i in 𝒰, meanValuationCount Y s (a i) < c :=
  ((h.tendsto_length s t).eventually_lt_const ((length_mem f l.le).2.trans_lt (mul_lt_mul_of_pos_left k (sub_pos.2 l)))).mono fun _ k =>
    lt_of_mul_lt_mul_left ((length_mem _ l.le).1.trans_lt k) (sub_pos.2 l).le

theorem above_iff : Above L.toFibre t f ↔ ∀ s < t, ∀ ε > 0, ∀ᶠ i in 𝒰, meanValuationCount Y s (a i) < ε := by
  refine ⟨fun k s l ε p => let ⟨_, u, w⟩ := exists_between l; h.meanValuationCount_lt u ((k.meanValuationCount_of_above w).trans_lt p), fun k => ?_⟩
  filter_upwards [h, ae_tendsto L (f := fun (s : {s : ℚ // s < t}) i y => (a i y).count s)
    (fun _ _ _ => ⟨Bop.count_nonneg .., (Bop.count_le_rank ..).trans (Bop.rank_le_one _)⟩)
    fun s => tendsto_order.2 ⟨fun _ l => .of_forall fun _ => l.trans_le (meanValuationCount_nonneg ..), k s s.2⟩] with x h k
  obtain ⟨r, low⟩ := h.le
  refine deep_of_forall fun s l => Bop.len_eq_zero_iff.1 (le_antisymm ?_ (len_nonneg ..))
  simpa [Bop.len, Bop.lattice] using le_of_tendsto_of_tendsto (h.tendsto_len v s) ((k ⟨s, l⟩).const_mul (s - min (r * 1) s))
    (low.mono fun _ m => by simpa using! ((deep_iff.2 m).mono (min_le_left _ (s : ℝ))).len_le (min_le_right ..))

theorem above (k : ∀ᶠ i in 𝒰, Above Y t (a i)) : Above L.toFibre t f := h.above_iff.2 fun _ l _ p => k.mono fun _ k => (k.meanValuationCount_of_above l).trans_lt p

theorem eq_iff (k : Rep L b g) : f =ᶠ[L.gauss.mean.ae] g ↔ ∀ t, ∀ ε > 0, ∀ᶠ i in 𝒰, meanValuationCount Y t (a i - b i) < ε := by
  refine ⟨fun e t => (h.sub k).above_iff.1 (Above.zero.congr (e.mono fun _ e => by simp [e])) t (lt_add_one t), fun z => ?_⟩
  filter_upwards [h.sub k, ae_tendsto L (f := fun (s : ℕ) i y => ((a - b) i y).count s)
    (fun _ _ _ => ⟨Bop.count_nonneg .., (Bop.count_le_rank ..).trans (Bop.rank_le_one _)⟩)
    fun s => tendsto_order.2 ⟨fun _ l => .of_forall fun _ => l.trans_le (meanValuationCount_nonneg ..), z s⟩] with x h k
  obtain ⟨r, low⟩ := h.le
  have d (s : ℕ) : Deep s ((f - g) x) := Bop.len_eq_zero_iff.1 <| (len_nonneg ..).antisymm' <| by
    simpa [Bop.len, Bop.lattice] using le_of_tendsto_of_tendsto (h.tendsto_len v s) ((k s).const_mul (s - min (r * 1) s))
      (low.mono fun _ m => by simpa using! ((deep_iff.2 m).mono (min_le_left _ (s : ℝ))).len_le (min_le_right ..))
  exact sub_eq_zero.1 (norm_le_zero_iff.1 (ge_of_tendsto' ((tendsto_rpow_atBot_of_base_gt_one _ Bop.one_lt).comp
    (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)) d))

theorem of_rank (d : ∀ i y, Deep t (b i y)) (z : ∀ ε > 0, ∀ᶠ i in 𝒰, Y.gauss.rank (b i - a i) < ε) : Rep L b f :=
  let ⟨_, k⟩ := exists_rep (L := L) d; k.congr ((k.eq_iff h).2 fun _ ε p => (z ε p).mono fun _ => (meanValuationCount_le_rank ..).trans_lt)

end Rep

theorem exists_trim (h : ∀ s < t, ∀ ε > 0, ∀ᶠ i in 𝒰, meanValuationCount Y s (a i) < ε) : ∃ (b : ℕ → Y.Pt → Bop K) (e : ℕ → ℝ), Tendsto e 𝒰 (𝓝 0) ∧ (∀ i, e i ∈ Set.Ioc 0 1) ∧
    (∀ i y, Deep (t - e i) (b i y)) ∧ ∀ ε > 0, ∀ᶠ i in 𝒰, Y.gauss.rank (b i - a i) < ε := by
  obtain ⟨e, z, m, l⟩ := exists_slow (of_pos fun ε p => h (t - ε) (by linarith) ε p)
  choose r d k using fun i y => Bop.small_count (t - e i) (a i y)
  exact ⟨a - r, e, z, m, d, fun ε p => (l.and (z.eventually_lt_const p)).mono fun i h => (h.1.trans h.2).trans_le' (Y.gauss.mean.mono (by simpa using k i))⟩

theorem Rep.exists_inverse (h : Rep L a f) (i : Above L.toFibre 0 f) (j : Above L.toFibre 0 g) (e : ∀ᶠ x in L.gauss.mean.ae, f x * g x = 1 ∧ g x * f x = 1) :
    ∃ b, Rep L b g ∧ (∀ i y, Deep (-1) (b i y)) ∧ ∀ ε > 0, ∀ᶠ i in 𝒰, Y.gauss.rank (1 - a i * b i) < ε := by
  obtain ⟨t, z, m, l⟩ := exists_slow (𝒰 := 𝒰) (P := fun ε i => 1 - ε < meanValuationCount Y ε (a i)) (of_pos fun ε p => by
    have full : L.gauss.length 0 ε f = ε := .trans (L.gauss.mean.congr_ae (g := fun _ => ε) (by
      filter_upwards [i, j, e] with x i j e
      rw [lenIn, (deep_iff.1 i).antisymm (by simpa [e.1] using j.lattice_mul_le (f x))]; simp [len_ball_ball p.le])) (by simp)
    exact ((h.tendsto_length 0 ε).eventually_const_lt (u := ε * (1 - ε)) (by nlinarith)).mono fun i l => by nlinarith [(length_mem (a i) p.le).2])
  choose b d proj _ r _ using fun i y => (a i y).exists_right_inverse (t i)
  replace d i y : Deep (-1) (b i y) := (d i y).mono (neg_le_neg (m i).2)
  have small : ∀ ε > 0, ∀ᶠ i in 𝒰, Y.gauss.rank (1 - a i * b i) < ε := fun ε p => (l.and (z.eventually_lt_const p)).mono fun i h => by
    simp [Frames.List.rank, Bop.rank_one_sub (proj i _).2, r]; unfold meanValuationCount at h; linarith
  obtain ⟨u, k⟩ := exists_rep (L := L) d
  refine ⟨b, k.congr ?_, d, small⟩
  filter_upwards [e, (Rep.one.eq_iff (h.mul k)).2 fun _ ε p => (small ε p).mono fun _ => (meanValuationCount_le_rank ..).trans_lt] with x e k
  exact (left_inv_eq_right_inv e.2 k.symm).symm

variable (N : Nearly Y)

theorem Nearly.mono {f} (h : N.Near ε f) (l : ε ≤ δ := by linarith) : N.Near δ f := N.trans h (by simpa [Frames.List.rank])

variable (𝒰) in
def Nearly.Seq (a : ℕ → Y.Pt → Bop K) : Prop := ∀ ε > 0, ∀ᶠ i in 𝒰, N.Near ε (a i)

theorem Nearly.seq (h : ∀ i, N.Near 0 (a i)) : N.Seq 𝒰 a := fun _ p => .of_forall fun i => N.mono (h i) p.le

variable {N}

theorem Nearly.Seq.ops (h : N.Seq 𝒰 a) (k : N.Seq 𝒰 b) : N.Seq 𝒰 (a + b) ∧ N.Seq 𝒰 (a * b) := by
  constructor <;> refine fun ε p => ((h _ (half_pos p)).and (k _ (half_pos p))).mono fun _ h => add_halves ε ▸ ?_
  exacts [N.add h.1 h.2, N.mul h.1 h.2]

theorem Nearly.Seq.of_rank (h : N.Seq 𝒰 a) (z : ∀ ε > 0, ∀ᶠ i in 𝒰, Y.gauss.rank (b i - a i) < ε) : N.Seq 𝒰 b := fun ε p =>
  ((h (ε / 3) (by positivity)).and (z (ε / 3) (by positivity))).mono fun _ h => N.trans h.1 (by linarith)

variable (L N) in
def ring : Subring (L.Pt → Bop V.K) :=
  have neg : N.Seq 𝒰 (-1) := N.seq fun _ => N.neg_one
  have one : N.Seq 𝒰 1 := by simpa using (neg.ops neg).2
  { carrier := {f | ∃ t a, Above L.toFibre t f ∧ Rep L a f ∧ N.Seq 𝒰 a}
    one_mem' := ⟨0, 1, .one, .one, one⟩
    zero_mem' := ⟨0, 0, .zero, .zero, by simpa using (one.ops neg).1⟩
    add_mem' := fun ⟨_, _, i, a, h⟩ ⟨_, _, j, b, k⟩ => ⟨_, _, (i.mono inf_le_left).add (j.mono inf_le_right), a.add b, (h.ops k).1⟩
    mul_mem' := fun ⟨_, _, i, a, h⟩ ⟨_, _, j, b, k⟩ => ⟨_, _, i.mul j le_rfl, a.mul b, (h.ops k).2⟩
    neg_mem' := fun ⟨_, a, i, r, h⟩ => ⟨_, -a, i.neg, by simpa using Rep.zero.sub r, by simpa using (neg.ops h).2⟩ }

theorem mem_congr : f ∈ ring L N → f =ᶠ[L.gauss.mean.ae] g → g ∈ ring L N := fun ⟨t, a, i, r, h⟩ e => ⟨t, a, i.congr e, r.congr e, h⟩

theorem smul_mem (σ : Equiv.Perm Site) : f ∈ ring L N → σ • f ∈ ring L N := fun ⟨t, _, i, r, h⟩ =>
  ⟨t, _, i.perm σ, r.perm σ, fun ε p => (h ε p).mono fun _ => N.perm σ⟩

theorem const_mem {a : ℕ → Bop K} {b} (h : Goes V a b) (k : ∀ i, N.Near 0 fun _ => a i) : (fun _ => b) ∈ ring L N :=
  let ⟨t, d⟩ := b.exists_deep; ⟨t, _, .of_forall fun _ => d, .of_forall fun _ => h, N.seq k⟩

theorem inv_mem {D} (z : L.gauss.height D = 0) (e : L.Inverse D f g) : f ∈ ring L N → g ∈ ring L N := fun ⟨_, a, _, r, h⟩ => by
  have j := e.right.above (Y := L.toFibre) (by simpa)
  obtain ⟨b, k, -, l⟩ := r.exists_inverse (e.left.above z) j (L.gauss.ae_le (e.mul.and e.symm.mul))
  exact ⟨0, b, j, k, fun ε p => ((h (ε / 3) (by positivity)).and (l (ε / 3) (by positivity))).mono fun i h => N.mono (N.inverse (b i) h.1)⟩

theorem Rep.mem (h : Rep L a f) (i : Above L.toFibre 0 f) (k : N.Seq 𝒰 b) (z : ∀ t, ∀ ε > 0, ∀ᶠ i in 𝒰, meanValuationCount Y t (b i - a i) < ε) : f ∈ ring L N := by
  obtain ⟨c, e, -, m, d, r⟩ := exists_trim (𝒰 := 𝒰) (a := b) (t := 0) fun s l ε p => ((z s _ (half_pos p)).and (h.above_iff.1 i s l _ (half_pos p))).mono fun i h => by
    have := meanValuationCount_add_le s (b i - a i) (a i); simp at this; linarith
  obtain ⟨g, u⟩ := exists_rep (L := L) (t := -1) fun i y => (d i y).mono (by linarith [(m i).2])
  refine ⟨0, c, i, u.congr ((u.eq_iff h).2 fun t ε p => ((z t _ (half_pos p)).and (r _ (half_pos p))).mono fun i h => ?_), k.of_rank r⟩
  have := meanValuationCount_add_le t (c i - b i) (b i - a i); simp at this; linarith [meanValuationCount_le_rank t (c i - b i)]

variable (L N) in
structure Good (U : Set Site) (t : ℝ) (e : ℕ → ℝ) (a : ℕ → Y.Pt → Bop K) (f : L.Pt → Bop V.K) : Prop where
  rep : Rep L a f
  seq : N.Seq 𝒰 a
  tendsto : Tendsto e 𝒰 (𝓝 0)
  mem (i) : e i ∈ Set.Ioc 0 1
  deep (i y) : Deep (t - e i) (a i y)
  countable : U.Countable
  on (i y) : (a i y).On U

theorem Rep.exists_good (r : Rep L a f) (h : N.Seq 𝒰 a) (i : Above L.toFibre t f) :
    ∃ U e b, Good L N U t e b f ∧ ∀ ε > 0, ∀ᶠ i in 𝒰, Y.gauss.rank (b i - a i) < ε := by
  classical
  obtain ⟨b, e, z, m, d, k⟩ := exists_trim (r.above_iff.1 i)
  have low i y : Deep (t - 1) (b i y) := (d i y).mono (by linarith [(m i).2])
  obtain ⟨η, small, -, near⟩ := exists_slow (of_pos (h.of_rank k))
  choose S c fix using fun i : {i // N.Near (η i) (b i)} => N.sites i.2
  obtain ⟨U, -, u, into⟩ := exists_perm_into (Set.countable_iUnion c) Set.countable_empty (by simp)
  choose T cT on using fun i y => (b i y).exists_on
  choose g eq sub using fun i y => into _ (cT i y)
  have rank : ∀ ε > 0, ∀ᶠ i in 𝒰, Y.gauss.rank ((fun y => g i y • b i y) - b i) < ε := fun ε p => (near.and (small.eventually_lt_const p)).mono fun i h =>
    (fix ⟨i, h.1⟩ _ fun y s m => eq i y s (Set.mem_iUnion_of_mem _ m)).trans_lt h.2
  refine ⟨U, e, _, ⟨(r.of_rank low k).of_rank (fun i y => (low i y).perm _) rank, (h.of_rank k).of_rank rank, z, m, fun i y => (d i y).perm _, u,
    fun i y => ((on i y).perm _).mono (sub i y)⟩, fun ε p => ((rank _ (half_pos p)).and (k _ (half_pos p))).mono fun i h => ?_⟩
  exact ((Y.gauss.mean.mono fun y => Bop.rank_triangle _ (b i y) _).trans_eq (Weight.map_add ..)).trans_lt ((add_lt_add h.1 h.2).trans_eq (add_halves ε))

theorem exists_good (i : Above L.toFibre t f) : f ∈ ring L N → ∃ U e a, Good L N U t e a f := fun ⟨_, _, _, r, h⟩ => let ⟨U, e, a, k, _⟩ := r.exists_good h i; ⟨U, e, a, k⟩

theorem Good.lies {U e} (h : Good L N U t e a f) : ∀ᶠ x in L.gauss.mean.ae, (f x).On U := h.rep.mono fun _ k => k.lies fun _ => h.on ..

theorem exists_off (i : Above L.toFibre t f) (m : f ∈ ring L N) (c : S.Countable) (o : ∀ᶠ x in L.gauss.mean.ae, (f x).On Sᶜ) :
    ∃ U e a, Good L N U t e a f ∧ Disjoint S U := by
  obtain ⟨U, e, a, h⟩ := exists_good i m
  obtain ⟨g, fix, off⟩ := Filling.Limit.exists_perm_away (A := U ∩ Sᶜ) (h.countable.mono Set.inter_subset_left) h.countable c Set.inter_subset_right
  exact ⟨_, e, g • a, ⟨(h.rep.perm g).congr ((h.lies.and o).mono fun _ h => (h.1.inter h.2).fixed fix), fun ε p => (h.seq ε p).mono fun _ => N.perm g, h.tendsto, h.mem,
    fun i y => (h.deep i y).perm g, h.countable.image g, fun i y => (h.on i y).perm g⟩, Set.subset_compl_iff_disjoint_left.1 off⟩

theorem Good.exists_scalar {U e} (h : Good L N U t e a f) : ∃ z ∈ ring L N, ∃ w, L.Inverse 0 z w ∧ Rep L (pw <| e ·) z := by
  have d i : Deep (0 * 1) (Bop.power K (e i)).1 := (Deep.power _).mono (by simpa using (h.mem i).1.le)
  obtain ⟨z, k⟩ := exists_goes v (.of_forall d)
  obtain ⟨w, l⟩ := exists_goes (t := -1) v (.of_forall fun i => (Deep.power_inv (K := K) (e i)).mono (by simpa using (h.mem i).2))
  have r : Rep L (pw <| e ·) fun _ => z := .of_forall fun _ => k
  exact ⟨_, const_mem k fun _ => N.power _, fun _ => w, ⟨.const (Bop.deep_zero_iff.1 (k.deep v (.of_forall d))), (congrArg (L.Integral · _) neg_zero).mpr <| .const
    (Bop.deep_zero_iff.1 (deep_of_forall fun s p => l.deep v ((h.tendsto.eventually_le_const (neg_pos.2 p)).mono fun i _ => (Deep.power_inv _).mono))),
    .of_forall fun _ => (k.mul l).unique .one⟩, r⟩

theorem Good.exists_integral {U e} (h : Good L N U 0 e a f) : ∃ z ∈ ring L N, ∃ w, L.Inverse 0 z w ∧ ∃ b, Rep L b (z * f) ∧ Rep L b (f * z) ∧ N.Seq 𝒰 b ∧
    ∀ i y, Deep 0 (b i y) ∧ (b i y).On U := by
  obtain ⟨z, m, w, i, r⟩ := h.exists_scalar
  refine ⟨z, m, w, i, _, r.mul h.rep, ?_, ((N.seq fun _ => N.power _).ops h.seq).2,
    fun i y => ⟨(Deep.power _).mul (h.deep i y), (Bop.on_power ..).mul (h.on i y)⟩⟩
  convert h.rep.mul r using 1; exact funext fun _ => power_comm₂ ..

end SteinbergForms.Canonical.Model.Const
