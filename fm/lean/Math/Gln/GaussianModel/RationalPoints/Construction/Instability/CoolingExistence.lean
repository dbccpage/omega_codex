import Gln.GaussianModel.RationalPoints.Construction.Instability.Chains
import Gln.GaussianModel.Foundations.Slopes.HarderNarasimhanSteps
import Gln.GaussianModel.Foundations.Flag.Steps

noncomputable section
namespace GaussianFoundations.Points.Construction.SlopeInstability
open MeasureTheory Set Filter Topology
open GaussianFoundations.Flag hiding Chain
variable {α β : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [Lattice β] [BoundedOrder β] [RankLattice β] {C : α → Prop} {d f : α → ℝ}
  {a b x : α} {F F' G G' : Flag α} {l h u v : ℝ}

structure Levels (F : Flag α) (l h : ℝ) : Prop where
  le : l ≤ h
  top : F l = ⊤
  bot : F h = ⊥

theorem Levels.eq_top (L : Levels F l h) (k : u ≤ l) : F u = ⊤ := top_unique (L.top ▸ F.antitone k)
theorem Levels.eq_bot (L : Levels F l h) (k : h ≤ u) : F u = ⊥ := bot_unique (L.bot ▸ F.antitone k)
theorem Levels.mono (L : Levels F l h) (p : u ≤ l) (q : h ≤ v) : Levels F u v := ⟨p.trans (L.le.trans q), L.eq_top p, L.eq_bot q⟩

theorem exists_levels (k : F.IsFinite) : ∃ l h, Levels F l h := by
  obtain ⟨l, p⟩ := k.isClosed.mem_of_tendsto F.tendsto_atBot (.of_forall mem_range_self)
  obtain ⟨h, q⟩ := k.isClosed.mem_of_tendsto F.tendsto_atTop (.of_forall mem_range_self)
  exact ⟨l, max l h, le_max_left .., p, bot_unique (q ▸ F.antitone (le_max_right ..))⟩

theorem meanOn_add_le (k : F ≤ F') (a b : α) : F.meanOn a + F'.meanOn b ≤ F'.meanOn (a ⊔ b) + F.meanOn (a ⊓ b) := by
  refine ((F.integrates_meanOn a).add (F'.integrates_meanOn b)).le ((F'.integrates_meanOn _).add (F.integrates_meanOn _)) fun u => ?_
  have p : rk (F u ⊓ a ⊔ F' u ⊓ b) ≤ rk (F' u ⊓ (a ⊔ b)) := rk_mono (sup_le (inf_le_inf (k u) le_sup_left) (inf_le_inf_left _ le_sup_right))
  have q : rk (F u ⊓ a ⊓ (F' u ⊓ b)) ≤ rk (F u ⊓ (a ⊓ b)) := rk_mono (by order)
  split_ifs <;> linarith [rk_sup_add_inf (F u ⊓ a) (F' u ⊓ b), rk_sup_add_inf a b]

theorem integrates_step (l r : ℝ) : Integrates (fun u => (if u ≤ l then r else 0) - if u ≤ 0 then r else 0) (l * r) := by
  simpa using integrates_affine l r 0

theorem Levels.meanOn_sub (L : Levels F l h) (k : a ≤ b) : F.meanOn b - F.meanOn a ∈ Icc (l * (rk b - rk a)) (h * (rk b - rk a)) := by
  have I := (F.integrates_meanOn b).sub (F.integrates_meanOn a)
  refine ⟨(integrates_step ..).le I fun u => ?_, I.le (integrates_step ..) fun u => ?_⟩
  · have := rk_mono (inf_le_inf_left (F u) k)
    by_cases p : u ≤ l <;> simp only [p, L.eq_top, top_inf_eq, ite_true, ite_false] <;> split_ifs <;> linarith
  · have := rectangle (le_top (a := F u)) k
    simp only [top_inf_eq] at this
    by_cases p : u ≤ h
    · split_ifs <;> linarith
    · simp only [L.eq_bot (not_le.1 p).le, bot_inf_eq]; split_ifs <;> linarith

theorem IsDegree.add (k : IsDegree C d) (super : ∀ a b, f a + f b ≤ f (a ⊔ b) + f (a ⊓ b)) (bdd : ∃ K, ∀ a, f a ≤ K) (bot : f ⊥ = 0) :
    IsDegree C fun a => d a + f a :=
  ⟨k.isLat, by simp [k.bot, bot], fun {a b} p q => by linarith [k.super p q, super a b],
    let ⟨_, p⟩ := k.bdd; let ⟨_, q⟩ := bdd; ⟨_, fun a m => add_le_add (p a m) (q a)⟩⟩

theorem IsClosedDegree.add (k : IsClosedDegree C d) (cont : Continuous f) (super : ∀ a b, f a + f b ≤ f (a ⊔ b) + f (a ⊓ b)) (bdd : ∃ K, ∀ a, f a ≤ K)
    (bot : f ⊥ = 0) : IsClosedDegree C fun a => d a + f a := by
  refine ⟨k.toIsDegree.add super bdd bot, fun K => IsSeqClosed.isClosed fun y a m t => ?_⟩
  have H r (lt : f a < r) : C a ∧ K - r ≤ d a := (k.closed (K - r)).mem_of_tendsto t <| (((cont.tendsto a).comp t).eventually_lt_const lt).mono
    fun i (p : f _ < _) => ⟨(m i).1, by linarith [(m i).2]⟩
  exact ⟨(H _ (lt_add_one _)).1, le_of_forall_pos_le_add fun ε p => by linarith [(H _ (lt_add_of_pos_right _ p)).2]⟩

theorem IsClosedDegree.weighted (k : IsClosedDegree C d) (F : Flag α) : IsClosedDegree C (weighted d F) :=
  k.add F.continuous_meanOn (meanOn_add_le le_rfl) ⟨‖F‖ * √(rk (⊤ : α)), fun a => (le_abs_self _).trans ((F.abs_meanOn_le a).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (rk_le_top a)) F.norm_nonneg))⟩ F.meanOn_bot

def IsDegree.hn (k : IsDegree C d) : HarderNarasimhanLattice C rk d := .ofRank (fun p q => ⟨k.isLat.sup p q, k.isLat.inf p q, k.super p q⟩) k.bdd

theorem IsClosedDegree.isComplete [CompleteSpace α] (k : IsClosedDegree C d) : k.hn.IsComplete := HarderNarasimhanLattice.isComplete_of_closed _ k.closed

theorem IsClosedDegree.isGreatest_step [CompleteSpace α] (k : IsClosedDegree C d) (p : HarderNarasimhanLattice.Pair C a b) (u : ℝ) :
    IsGreatest (maximisers (fun x => C x ∧ a ≤ x ∧ x ≤ b) (tilt d u)) (k.hn.step a b u) := by
  have := k.isComplete
  have e := k.hn.h0_step p u
  have m := And.intro (k.hn.step_mem p u) (And.intro (k.hn.le_step p u) (k.hn.step_le p u))
  refine ⟨⟨m, fun x m => ?_⟩, fun x n => k.hn.le_step_of_max p n.1.1 n.1.2.1 n.1.2.2 ?_⟩
  · simp only [tilt]; linarith [k.hn.le_h0 p m.1 m.2.1 m.2.2 (-u)]
  · have := n.2 _ m; simp only [tilt] at this; linarith

theorem IsClosedDegree.exists_greatest_between [CompleteSpace α] (k : IsClosedDegree C d) (cont : Continuous f)
    (super : ∀ a b, f a + f b ≤ f (a ⊔ b) + f (a ⊓ b)) (bdd : ∃ K, ∀ a, f a ≤ K) (p : HarderNarasimhanLattice.Pair C a b) :
    ∃ y, IsGreatest (maximisers (fun x => C x ∧ a ≤ x ∧ x ≤ b) fun x => d x + f x) y := by
  have := (k.add (f := (f · - f ⊥)) (by fun_prop) (fun a b => by linarith [super a b])
    (let ⟨K, l⟩ := bdd; ⟨K - f ⊥, by simpa⟩) (sub_self _)).isGreatest_step p 0
  simp only [maximisers, tilt_zero, ← add_sub_assoc, sub_le_sub_iff_right] at this
  exact ⟨_, this⟩

theorem IsClosedDegree.exists_greatest [CompleteSpace α] (k : IsClosedDegree C d) (cont : Continuous f)
    (super : ∀ a b, f a + f b ≤ f (a ⊔ b) + f (a ⊓ b)) (bdd : ∃ K, ∀ a, f a ≤ K) : ∃ y, IsGreatest (maximisers C fun x => d x + f x) y := by
  simpa using k.exists_greatest_between cont super bdd ⟨k.isLat.bot, k.isLat.top, le_top⟩

theorem rk_inf_super (y a b : α) : rk (y ⊓ a) + rk (y ⊓ b) ≤ rk (y ⊓ (a ⊔ b)) + rk (y ⊓ (a ⊓ b)) := by
  simpa using meanOn_add_le (le_refl (ind y)) a b

theorem dist_submodular (y a b : α) : dist (a ⊔ b) y + dist (a ⊓ b) y ≤ dist a y + dist b y := by
  simp only [dist_comm _ y, dist_eq_two_mul_excess y, excess_eq_rank_sub_rank_inf₂]; linarith [rk_inf_super y a b, rk_sup_add_inf a b]

theorem IsClosedDegree.exists_greatest_dist [CompleteSpace α] (k : IsClosedDegree C d) (a : α) {t : ℝ} (p : 0 ≤ t) :
    ∃ y, IsGreatest (maximisers C fun x => d x - t * dist x a) y :=
  k.exists_greatest (f := fun x => -(t * dist x a)) (by fun_prop) (fun x y => by nlinarith [dist_submodular a x y])
    ⟨0, fun _ => neg_nonpos.2 (by positivity)⟩

theorem Bounded.eventually (k : Bounded C d a) : ∀ᶠ K in atTop, ∀ x, C x → d x ≤ d a + K * dist x a :=
  let ⟨K, p⟩ := k; (eventually_ge_atTop K).mono fun _ l x m => (p x m).trans (by gcongr)

namespace IsMaximisingFlag
variable (k : IsMaximisingFlag C d F G)
include k

theorem mem : G.In C := fun u => (k u).1.1

theorem le (u) (m : C x) : weighted d F x - u * rk x ≤ weighted d F (G u) - u * rk (G u) := (k u).1.2 x m

theorem unique (k' : IsMaximisingFlag C d F G') : G = G' := Flag.ext fun u => (k u).unique (k' u)

theorem maximiserFlag_eq : maximiserFlag C d F = G := by
  have e : ∃ G, IsMaximisingFlag C d F G := ⟨G, k⟩
  simpa [maximiserFlag, e] using e.choose_spec.unique k

theorem mono (k' : IsMaximisingFlag C d F' G') (deg : IsDegree C d) (le : F ≤ F') : G ≤ G' := fun u =>
  le_sup_left.trans <| (k' u).2 ⟨deg.isLat.sup (k.mem u) (k'.mem u), fun x m => (k'.le u m).trans <| by
    have := k.le u (deg.isLat.inf (k.mem u) (k'.mem u))
    simp only [weighted] at this ⊢
    linear_combination this + deg.super (k.mem u) (k'.mem u) + meanOn_add_le le (G u) (G' u) + u * rk_sup_add_inf (G u) (G' u)⟩

protected theorem shift (t : ℝ) : IsMaximisingFlag C d (F.shift t) (G.shift t) := fun u => by
  rw [shift_apply]; convert k (u - t) using 3 with a
  simp only [weighted, ← pair_ind, pair_shift_left, mean_ind]; ring

protected theorem map {C' : β → Prop} {d' : β → ℝ} {φ : Map α β} (emb : φ.IsEmb) (onto : Function.Surjective φ) (fin : ∀ a, C' (φ a) ↔ C a)
    (deg : ∀ a, C a → d' (φ a) = d a) : IsMaximisingFlag C' d' (F.map φ) (G.map φ) := fun u => by
  have H a : φ a ∈ maximisers C' (fun a => weighted d' (F.map φ) a - u * rk a) ↔ a ∈ maximisers C fun a => weighted d F a - u * rk a := by
    simp +contextual [maximisers, onto.forall, fin, weighted, deg, emb.meanOn, emb.rk_eq]
  exact ⟨(H _).2 (k u).1, onto.forall.2 fun a m => φ.mono ((k u).2 ((H a).1 m))⟩

theorem bounded (L : Levels F l h) (u) : Bounded C d (G u) := ⟨|u - l| + |h - u|, fun x m => by
  have := k.le u m
  have p := sub_nonneg.2 (rk_mono (inf_le_left (a := x) (b := G u)))
  have q := sub_nonneg.2 (rk_mono (inf_le_right (a := x) (b := G u)))
  simp only [weighted, dist_eq_two_mul_excess, excess_eq_rank_sub_rank_inf₂] at this ⊢
  nlinarith [(L.meanOn_sub (inf_le_left (a := x) (b := G u))).1, (L.meanOn_sub (inf_le_right (a := x) (b := G u))).2, abs_nonneg (u - l),
    abs_nonneg (h - u), le_abs_self (u - l), le_abs_self (h - u)]⟩

end IsMaximisingFlag

variable (C d) in
structure IsBoundedMixtureDegree : Prop extends IsClosedDegree C d where
  bounded_bot : Bounded C d ⊥
  bounded_top : Bounded C d ⊤

theorem IsBoundedMixtureDegree.exists_meanPreservingPlacing [CompleteSpace α] (k : IsBoundedMixtureDegree C d) (L : Levels F l h) : ∃ G, IsMaximisingFlag C d F G ∧ ∃ l h, Levels G l h := by
  have w := k.toIsClosedDegree.weighted F
  have := w.isComplete
  have p : HarderNarasimhanLattice.Pair C ⊥ ⊤ := ⟨k.isLat.bot, k.isLat.top, le_top⟩
  obtain ⟨K, pos, A, B⟩ := ((eventually_ge_atTop 0).and (k.bounded_bot.eventually.and k.bounded_top.eventually)).exists
  have top : w.hn.step ⊥ ⊤ (l - K) = ⊤ := (w.hn.step_eq_right p).2 fun x m _ le => by
    have := B x m
    rw [dist_of_le le] at this; simp only [weighted]; linarith [(L.meanOn_sub le).1]
  have bot : w.hn.step ⊥ ⊤ (h + K + 1) = ⊥ := w.hn.step_eq_left p (fun x m le _ => by
    have := A x m
    rw [dist_comm, dist_of_le le] at this; simp only [weighted]; linarith [(L.meanOn_sub le).2]) (lt_add_one _)
  exact ⟨ofSteps _ (.of_bounded (w.hn.step_anti p) top bot) fun t => (w.hn.tendsto_step p t).mono_left (nhdsWithin_mono _ Iio_subset_Iic_self),
    fun u => by simpa [tilt, maximisers] using w.isGreatest_step p u, _, _, by linarith [L.le], top, bot⟩

theorem IsBoundedMixtureDegree.isCooling [CompleteSpace α] (k : IsBoundedMixtureDegree C d) (L : Levels F l h) : IsMaximisingFlag C d F (maximiserFlag C d F) := by
  obtain ⟨G, g, -⟩ := k.exists_meanPreservingPlacing L; rwa [g.maximiserFlag_eq]

theorem IsBoundedMixtureDegree.levels [CompleteSpace α] (k : IsBoundedMixtureDegree C d) (L : Levels F l h) (g : IsMaximisingFlag C d F G) : ∃ l h, Levels G l h := by
  obtain ⟨G', g', e⟩ := k.exists_meanPreservingPlacing L; rwa [g.unique g']

end GaussianFoundations.Points.Construction.SlopeInstability
