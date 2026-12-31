import Gln.GaussianModel.RationalPoints.Construction.Instability.CoolingProperties

noncomputable section
namespace GaussianFoundations.Points.Construction.SlopeInstability
open MeasureTheory Set Filter Topology
open GaussianFoundations.Flag hiding Chain
open scoped ENNReal
variable {α ι : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] {C : α → Prop} {d : α → ℝ} {x y : α} {F G : Flag α} {b u v : ℝ}

def ofCuts (s : Finset ι) (f : ι → ℝ) (Y : Finset ι → α) (mono : Monotone Y) (bot : Y ∅ = ⊥) (top : Y s = ⊤) : Flag α := by
  refine ofSteps (fun u => Y {i ∈ s | u ≤ f i}) ?_ fun t => tendsto_const_nhds.congr' ?_
  · obtain ⟨l, p⟩ := (s.eventually_all.2 fun i _ => eventually_le_atBot (f i)).exists
    obtain ⟨h, q⟩ := (s.eventually_all.2 fun i _ => eventually_gt_atTop (f i)).exists
    exact .of_bounded (a := l) (b := h) (fun _ _ k => mono (s.monotone_filter_right fun _ _ => k.trans)) (by rwa [s.filter_true_of_mem p])
      (by rwa [s.filter_false_of_mem (by simpa)])
  · filter_upwards [nhdsWithin_mono _ Iio_subset_Iic_self (s.eventually_all.2 fun i _ => eventually_le_iff t (f i))] with u e
    rw [s.filter_congr e]

theorem isFinite_ofCuts (s : Finset ι) (f) (Y : Finset ι → α) (p q r) : (ofCuts s f Y p q r).IsFinite :=
  (s.powerset.finite_toSet.image Y).subset (range_subset_iff.2 fun _ => ⟨_, Finset.mem_powerset.2 (s.filter_subset _), rfl⟩)

def ofSummands [Fintype ι] (H : ι → α) (top : Finset.univ.sup H = ⊤) (f : ι → ℝ) : Flag α :=
  ofCuts .univ f (·.sup H) (fun _ _ => Finset.sup_mono) rfl top

theorem ofSummands_apply [Fintype ι] (H : ι → α) (top f u) : ofSummands H top f u = Finset.sup {a | u ≤ f a} H := rfl

variable (d F) in
def degreeSubLevelRank (u : ℝ) (x : α) : ℝ := tilt (weighted d F) u x - tilt (weighted d F) u (F u)

theorem IsMaximisingFlag.penalisedDegree_le_maximiser (k : IsMaximisingFlag C d F G) (u) (m : C x) : degreeSubLevelRank d F u x ≤ degreeSubLevelRank d F u (G u) := sub_le_sub_right (k.le u m) _

theorem IsMaximisingFlag.penalisedDegree_nonneg (k : IsMaximisingFlag C d F G) (m : F.In C) (u) : 0 ≤ degreeSubLevelRank d F u (G u) := sub_nonneg.2 (k.le u (m u))

theorem integrates_penalisedDegree (p : HasDeg d F) (q : HasDeg d G) :
    Integrates (fun u => degreeSubLevelRank d F u (G u)) ((2 * flagDeg d G - 2 * flagDeg d F - d2 F G ^ 2) / 2) :=
  (((q.integrates.add (integrates_pair F G)).sub (integrates_norm_sq G)).sub ((p.integrates.add (integrates_pair F F)).sub (integrates_norm_sq F))).congr
    (fun u => by simp only [degreeSubLevelRank, tilt, weighted]; ring) (by rw [d2_sq, pair_self]; ring)

theorem penalisedDegree_le_of_gap (pos : 0 < b) (gap : ∀ t ∈ Ioc (u - b) (u + b), F t = y) (x) : degreeSubLevelRank d F u x ≤ d x - d y - b * dist x y := by
  have e := gap u ⟨by linarith, by linarith⟩
  have := ((F.integrates_meanOn x).sub (F.integrates_meanOn y)).le ((integrates_step (u - b) (exc x y)).sub (integrates_step (u + b) (exc y x))) fun t => by
    have := excess_swap₂ x y
    obtain p | p := le_or_gt t (u - b)
    · rw [inf_eq_right.2 (e ▸ F.antitone (by linarith) : y ≤ F t)]; split_ifs <;> linarith [rk_mono (inf_le_right (a := F t) (b := x))]
    obtain q | q := le_or_gt t (u + b)
    · rw [gap t ⟨p, q⟩, inf_idem]; split_ifs <;> linarith [excess_eq_rank_sub_rank_inf₂ y x]
    · rw [inf_eq_left.2 (e ▸ F.antitone (by linarith) : F t ≤ y)]; split_ifs <;> linarith [rk_mono (inf_le_left (a := F t) (b := x))]
  simp only [degreeSubLevelRank, tilt, weighted, e, dist_eq_excess_add_excess]; linear_combination this - u * excess_swap₂ x y

namespace Chain
variable (c : Chain C) {l : ℕ → ℝ} {j : ℕ}

def flag (l : ℕ → ℝ) : Flag α := ofCuts (.range c.n) l (c ·.card) (fun _ _ h => c.monotone (Finset.card_mono h)) c.bot (by simp)

theorem isFinite_flag (l) : (c.flag l).IsFinite := isFinite_ofCuts ..
theorem flag_mem (l) : (c.flag l).In C := fun _ => c.mem _

variable (anti : Antitone l)
include anti

theorem exists_flag_eq (u) : ∃ k ≤ c.n, (∀ i < c.n, u ≤ l i ↔ i < k) ∧ c.flag l u = c k := by
  obtain ⟨k, p, q⟩ := exists_cut anti c.n u
  exact ⟨k, p, q, congrArg c ((congrArg Finset.card (by ext; grind)).trans (Finset.card_range k))⟩

theorem flagDeg_flag (bot : d ⊥ = 0) : flagDeg d (c.flag l) = ∑ j ∈ .range c.n, l j * (d (c (j + 1)) - d (c j)) := by
  refine ((Integrates.sum (.range c.n) fun j => integrates_step (l j) (d (c (j + 1)) - d (c j))).congr (fun u => ?_) rfl).eq
  obtain ⟨k, p, q, e⟩ := c.exists_flag_eq anti u
  rw [Finset.sum_sub_distrib, sum_cut p q fun j => d (c j), e, Finset.sum_ite_irrel, Finset.sum_range_sub fun j => d (c j)]; simp [bot]

theorem meanOn_flag (x) : (c.flag l).meanOn x = ∑ j ∈ .range c.n, l j * (rk (c (j + 1) ⊓ x) - rk (c j ⊓ x)) := by
  simpa [flagDeg, meanOn] using c.flagDeg_flag anti (d := fun y => rk (y ⊓ x)) (by simp)

theorem degreeSubLevelRank_flag_eq (bot : d ⊥ = 0) (u x) : degreeSubLevelRank d (c.flag l) u x = ∑ j ∈ .range c.n, let f := tilt d (u - l j)
    f (c (j + 1) ⊓ x) - f (c j ⊓ x) + f (c j) - f (if u - l j ≤ 0 then c (j + 1) else c j) := by
  have H x : tilt (weighted d (c.flag l)) u x = ∑ j ∈ .range c.n, (tilt d (u - l j) (c (j + 1) ⊓ x) - tilt d (u - l j) (c j ⊓ x)) := by
    have := Finset.sum_range_sub (fun j => tilt d u (c j ⊓ x)) c.n
    simp only [tilt, c.top, c.bot, top_inf_eq, bot_inf_eq, bot, rk_bot, mul_zero, sub_zero] at this
    simp only [tilt, weighted]
    rw [add_sub_right_comm, ← this, c.meanOn_flag anti, ← Finset.sum_add_distrib]; congr! 1; ring
  obtain ⟨k, -, q, e⟩ := c.exists_flag_eq anti u
  rw [degreeSubLevelRank, H, H, e, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j m => ?_
  simp only [sub_nonpos, q j (Finset.mem_range.1 m), ← c.monotone.map_inf]
  split_ifs
  exacts [by rw [min_eq_left (by omega), min_eq_left (by omega)]; ring, by rw [min_eq_right (by omega), min_eq_right (by omega)]; ring]

theorem integral_penalisedDegree_le_chainInstability (deg : IsDegree C d) (m : G.In C) (i : Integrates (fun u => degreeSubLevelRank d (c.flag l) u (G u)) (v / 2)) : .ofReal v ≤ c.heat d := by
  have H u : .ofReal (degreeSubLevelRank d (c.flag l) u (G u)) ≤ ∑ j ∈ .range c.n, tail C d (c j) (c (j + 1)) (u - l j) := by
    rw [c.degreeSubLevelRank_flag_eq anti deg.bot]
    refine (Finset.le_sum_of_subadditive _ ENNReal.ofReal_zero.le (fun _ _ => ENNReal.ofReal_add_le) _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    have n := deg.isLat.inf (c.mem (j + 1)) (m u)
    have := (deg.tilt (u - l j)).super (c.mem j) n
    rw [← inf_assoc, inf_eq_left.2 (c.le_succ j)] at this
    exact le_gain (deg.isLat.sup (c.mem j) n) le_sup_left (sup_le (c.le_succ j) inf_le_left) (by dsimp only; linarith)
  have := i.ofReal_le.trans (lintegral_mono H)
  rw [lintegral_finsetSum _ fun _ _ => by fun_prop] at this
  simp only [lintegral_sub_right_eq_self] at this
  simpa only [heat, pieceMeanSquareSlope_eq, two_mul, Finset.sum_add_distrib] using ofReal_le_add this this (add_halves v).ge

theorem sum_lintegral_tail_le_integral_penalisedDegree (bot : d ⊥ = 0) (k : IsMaximisingFlag C d (c.flag l) G) (gap : ∀ i j, i < j → l j + 2 * b ≤ l i)
    (i : Integrates (fun u => degreeSubLevelRank d (c.flag l) u (G u)) (v / 2)) :
    0 ≤ v ∧ ∑ j ∈ .range c.n, 2 * ∫⁻ u in Ioo (-b) b, tail C d (c j) (c (j + 1)) u ≤ .ofReal v := by
  have pos := k.penalisedDegree_nonneg (c.flag_mem l)
  have H u : ∑ j ∈ .range c.n, (Ioo (-b) b).indicator (tail C d (c j) (c (j + 1))) (u - l j) ≤ .ofReal (degreeSubLevelRank d (c.flag l) u (G u)) := by
    by_cases! e : ∀ j ∈ Finset.range c.n, u - l j ∉ Ioo (-b) b
    · rw [Finset.sum_eq_zero fun j m => indicator_of_notMem (e j m) _]; exact bot_le
    obtain ⟨j, m, n⟩ := e
    rw [Finset.sum_eq_single_of_mem j m fun i _ e => indicator_of_notMem (fun p => by
      obtain e | e := e.lt_or_gt <;> linarith [gap _ _ e, p.1, p.2, n.1, n.2]) _, indicator_of_mem n]
    refine gain_le fun x p q r => ENNReal.ofReal_le_ofReal (le_of_eq_of_le ?_ (k.penalisedDegree_le_maximiser u p))
    rw [c.degreeSubLevelRank_flag_eq anti bot, Finset.sum_eq_single_of_mem j m fun i _ e => ?_]
    · simp [q, r]
    obtain e | e := e.lt_or_gt
    · have : u ≤ l i := by linarith [gap _ _ e, n.1, n.2]
      simp [this, (c.monotone e.le).trans q, (c.monotone (Nat.add_one_le_of_lt e)).trans q]
    · have : ¬u ≤ l i := by linarith [gap _ _ e, n.1, n.2]
      simp [this, r.trans (c.monotone (Nat.add_one_le_of_lt e)), r.trans (c.monotone (Nat.add_le_add_right e.le 1))]
  have := (lintegral_mono H).trans_eq (i.lintegral pos)
  rw [lintegral_finsetSum _ fun _ _ => by exact (measurable_tail.indicator measurableSet_Ioo).comp (measurable_sub_const _)] at this
  simp only [lintegral_sub_right_eq_self, lintegral_indicator measurableSet_Ioo] at this
  refine ⟨by linarith [Integrates.zero.le i pos], ?_⟩
  grw [← Finset.mul_sum, this, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two, mul_div_cancel₀ _ two_ne_zero]

end Chain

theorem IsMaximisingFlag.exists_interpolatedMark {c : Chain C} (k : IsMaximisingFlag C d (c.flag fun j => -(2 * b * j)) G) (pos : 0 < b) {l h} (L : Levels G l h) :
    ∃ c' : Chain C, c'.n = c.n ∧ range c' ⊆ range G ∧ ∀ j, d (c j) + b * dist (c' j) (c j) ≤ d (c' j) := by
  let y (j : ℕ) := if j = 0 then ⊥ else if c.n ≤ j then ⊤ else G (b - 2 * b * j)
  have m j : y j ∈ range G := by simp only [y]; split_ifs; exacts [⟨_, L.bot⟩, ⟨_, L.top⟩, ⟨_, rfl⟩]
  refine ⟨⟨c.n, y, monotone_nat_of_le_succ fun j => ?_, rfl, ?_, fun j => let ⟨_, e⟩ := m j; e ▸ k.mem _⟩, rfl, range_subset_iff.2 m, fun j => ?_⟩
  · simp only [y]; split_ifs <;> first | omega | contradiction | exact bot_le | exact le_top | exact G.antitone (by push_cast; linarith)
  · have := c.top; simp only [y]; split_ifs <;> simp_all
  simp only [y]; split_ifs with p q
  · simp [p]
  · simp [c.eq_top q]
  have := penalisedDegree_le_of_gap (d := d) (F := c.flag fun j => -(2 * b * j)) (u := b - 2 * b * j) (y := c j) pos (fun t m => by
    obtain ⟨i, le, r, e⟩ := c.exists_flag_eq (l := fun j => -(2 * b * j)) (fun _ _ _ => by dsimp only; gcongr) t
    refine e.trans (congrArg c (le_antisymm (not_lt.1 fun n => ?_) (not_lt.1 fun n => ((r i (by omega)).1 ?_).false)))
    · linarith [(r j (by omega)).2 n, m.1]
    · nlinarith [m.2, show (i + 1 : ℝ) ≤ j from mod_cast n]) (G (b - 2 * b * j))
  linarith [k.penalisedDegree_nonneg (c.flag_mem _) (b - 2 * b * j)]

end GaussianFoundations.Points.Construction.SlopeInstability
