import Gln.GaussianModel.RationalPoints.Construction.Instability.CoolingProperties

noncomputable section
namespace GaussianFoundations.Points.Construction.GaussianMixingBounds
open Finset SlopeInstability GaussianFoundations.Flag MeasureTheory
variable {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] {C : α → Prop} {d : α → ℝ} {A B M X : α} {l h u : ℝ}

variable (C d) in
structure Super : Prop where
  isLat : IsLat C
  bot : d ⊥ = 0
  super {a b} : C a → C b → d a + d b ≤ d (a ⊔ b) + d (a ⊓ b)

variable (C d) in
structure IsStep (A B : α) (u : ℝ) (M : α) : Prop where
  mem : C M
  ge : A ≤ M
  le : M ≤ B
  max {X : α} : C X → A ≤ X → X ≤ B → d X - u * rk X ≤ d M - u * rk M

namespace Super
variable (k : Super C d)
include k

theorem tilt (u : ℝ) : Super C fun a => d a - u * rk a :=
  ⟨k.isLat, by simp [k.bot], fun {a b} p q => by linear_combination k.super p q + u * rk_sup_add_inf a b⟩

theorem grade {P : Type*} [LinearOrder P] [Fintype P] {U : P → α} (m : ∀ a, C (U a)) (e : univ.sup U = ⊤) (x : C X) :
    d X - d ⊤ ≤ ∑ a, (d ((X ⊔ Finset.sup {b | b < a} U) ⊓ U a) - d (U a)) := by
  suffices ∀ s : Finset P, d X - d (X ⊔ s.sup U) ≤ ∑ a ∈ s, (d ((X ⊔ {b ∈ s | b < a}.sup U) ⊓ U a) - d (U a)) by simpa only [e, sup_top_eq] using this univ
  intro s
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s lt ih =>
    rw [sum_insert fun m => (lt a m).false, sum_congr rfl fun b m => by rw [filter_insert, ite_eq_right (lt b m).not_gt], filter_insert,
      ite_eq_right (lt_irrefl a), filter_true_of_mem lt, sup_insert, sup_comm (U a), ← sup_assoc]
    linarith [k.super (k.isLat.sup x (sup_induction (s := s) k.isLat.bot (fun _ p _ q => k.isLat.sup p q) fun b _ => m b)) (m a)]

theorem window (s : IsStep C d A B u M) (x : C X) (le : X ≤ B) : d X - d (M ⊓ X) ≤ u * (rk X - rk (M ⊓ X)) := by
  linear_combination k.super s.mem x + s.max (k.isLat.sup s.mem x) (s.ge.trans le_sup_left) (sup_le s.le le) + u * rk_sup_add_inf M X

variable {Y : ℝ → α} (anti : Antitone Y) (step : ∀ t, IsStep C d A B t (Y t))
include anti step

theorem le_integral (x : C X) (le : l ≤ h) :
    d (Y l ⊓ X) - d (Y h ⊓ X) ≤ l * rk (Y l ⊓ X) - h * rk (Y h ⊓ X) + ∫ t in l..h, rk (Y t ⊓ X) :=
  sub_le_integral (ψ := fun t => d (Y t ⊓ X)) (n := fun t => rk (Y t ⊓ X)) (fun _ _ p => rk_mono (inf_le_inf_right _ (anti p))) (fun u v p => by
    simpa only [← inf_assoc, inf_eq_left.2 (anti p)] using k.window (step v) (k.isLat.inf (step u).mem x) (inf_le_left.trans (step u).le)) le

theorem le_of_tight (x : C X) (lo : l ≤ u) (hi : u ≤ h) (top : X ⊔ M ≤ Y l) (bot : Y h ⊓ X = Y h ⊓ M)
    (tight : ∀ s t, s ≤ t → s * (rk (Y s ⊓ M) - rk (Y t ⊓ M)) ≤ d (Y s ⊓ M) - d (Y t ⊓ M))
    (below : M ≤ Y u ⊔ X) (above : Y u ⊓ X ≤ M) : d X - u * rk X ≤ d M - u * rk M := by
  have n (X) : Antitone fun t => rk (Y t ⊓ X) := fun _ _ p => rk_mono (inf_le_inf_right _ (anti p))
  have i (X a b) : IntervalIntegrable (fun t => rk (Y t ⊓ X)) volume a b := (n X).intervalIntegrable
  have p := k.le_integral anti step x (lo.trans hi)
  have q := integral_le_sub (ψ := fun t => d (Y t ⊓ M)) (n M) tight (lo.trans hi)
  have a := intervalIntegral.integral_mono_on hi (i X _ _) (i M _ _) fun t m =>
    rk_mono (le_inf inf_le_left ((inf_le_inf_right _ (anti m.1)).trans above))
  have b := intervalIntegral.integral_mono_on lo (i X _ _) ((i M _ _).add (intervalIntegrable_const (c := rk X - rk M))) fun t m => by
    linarith [rk_sup_add_inf (Y t) X, rk_sup_add_inf (Y t) M, rk_mono (sup_le le_sup_left (below.trans (sup_le_sup_right (anti m.2) X)))]
  rw [intervalIntegral.integral_add (i ..) (by simp), intervalIntegral.integral_const, smul_eq_mul] at b
  rw [← intervalIntegral.integral_add_adjacent_intervals (i _ l u) (i _ u h)] at p q
  rw [sup_le_iff] at top
  simp only [inf_eq_right.2 top.1, inf_eq_right.2 top.2, bot] at p q
  linarith

end Super

theorem Super.le_meanOn (k : Super C d) (le : A ≤ B) {G : Flag (Between A B)} (L : Levels G l h) (step : ∀ t, IsStep C d A B t (G t).1) {X : Between A B}
    (x : C X.1) : d X.1 - d A ≤ G.meanOn X := by
  have p := k.le_integral (Y := fun t => (G t).1) (fun _ _ p => G.antitone p) step x L.le
  have i : IntervalIntegrable (fun t => rk ((G t).1 ⊓ X.1)) volume l h :=
    Antitone.intervalIntegrable fun _ _ p => rk_mono (inf_le_inf_right _ (G.antitone p))
  have q := (G.integrates_meanOn X).unique (L.integrates (d := fun a => rk (a ⊓ X)) (by simp) (i.sub intervalIntegrable_const)) (by simp)
  have g : A ≤ X.1 := (inf_eq_left.2 le).ge.trans X.ge
  simp only [L.top, L.bot, Between.rk_def, Between.val_inf, Between.val_top, Between.val_bot, inf_eq_left.2 le, inf_eq_left.2 g, inf_eq_right.2 X.le] at p q
  rw [intervalIntegral.integral_sub i (by simp), intervalIntegral.integral_const, smul_eq_mul] at q
  linarith

theorem Super.mean_eq (k : Super C d) (le : A ≤ B) {G : Flag (Between A B)} (L : Levels G l h) (step : ∀ t, IsStep C d A B t (G t).1) :
    G.mean = d B - d A := by
  refine le_antisymm ?_ (by simpa using k.le_meanOn le L step (X := ⊤) (L.top ▸ (step l).mem))
  have n : Antitone fun t => rk (G t) := fun _ _ p => rk_mono (G.antitone p)
  have p := integral_le_sub (ψ := fun t => d (G t).1) n (fun s t _ => by
    simp only [Between.rk_def]; linarith [(step s).max (step t).mem (step t).ge (step t).le]) L.le
  rw [G.integrates_mean.unique (L.integrates rk_bot n.intervalIntegrable) fun _ => rfl]
  simpa [L.top, L.bot, le] using p

theorem exists_steps [CompleteSpace α] (k : IsClosedDegree C d) (a : C A) (b : C B) (le : A ≤ B) (lt : l < h)
    (upper : ∀ X, C X → A ≤ X → X ≤ B → d X - d A ≤ (h - 1) * (rk X - rk A))
    (lower : ∀ X, C X → A ≤ X → X ≤ B → l * (rk B - rk X) ≤ d B - d X) :
    ∃ G : Flag (Between A B), Levels G l h ∧ ∀ t, IsGreatest {M | IsStep C d A B t M} (G t).1 := by
  have e := inf_eq_left.2 le
  have ge (X : Between A B) : A ≤ X.1 := e.ge.trans X.ge
  have can : IsBoundedMixtureDegree (fun X : Between A B => C X.1) fun X => d X.1 - d A := by
    refine ⟨⟨⟨⟨by simpa [le], b, k.isLat.inf, k.isLat.sup⟩, by simp [le], fun p q => by simp; linarith [k.super p q], ?_⟩, fun r => ?_⟩,
      ⟨h - 1, fun X m => ?_⟩, ⟨-l, fun X m => ?_⟩⟩
    · exact k.bdd.elim fun K p => ⟨K - d A, fun X m => by linarith [p _ m]⟩
    · simpa [le_sub_iff_add_le] using (k.closed (r + d A)).preimage (Between.isometry (A := A) (B := B)).continuous
    · rw [dist_comm, dist_of_le bot_le]; simpa [Between.rk_def, le] using upper _ m (ge X) X.le
    · rw [dist_of_le le_top]; simp only [Between.rk_def, Between.val_top]; linarith [lower _ m (ge X) X.le]
  obtain ⟨G, g, -⟩ := can.exists_meanPreservingPlacing (F := 0) (l := 0) (h := 1) ⟨zero_le_one, by simp [Flag.zero_apply], by simp [Flag.zero_apply]⟩
  have great (t) : IsGreatest {M | IsStep C d A B t M} (G t).1 := by
    refine ⟨⟨g.mem t, ge _, (G t).le, fun {X} m p q => ?_⟩, fun M s => mem_upperBounds.1 (g t).2 ⟨M, e.le.trans s.ge, s.le⟩ ⟨s.mem, fun X m => ?_⟩⟩
    · have := g.le t (x := ⟨X, e.le.trans p, q⟩) m
      simp only [weighted, meanOn_zero, Between.rk_def] at this; linarith
    · simp only [weighted, meanOn_zero, Between.rk_def]; linarith [s.max m (ge X) X.le]
  refine ⟨G, ⟨lt.le, top_unique ((great l).2 ⟨b, le, le_rfl, fun m p q => ?_⟩), rk_eq_zero.1 (le_antisymm ?_ (rk_nonneg _))⟩, great⟩
  · simp only [Between.val_top]; linarith [lower _ m p q]
  · rw [Between.rk_def, e]; linarith [(great h).1.max a le_rfl le, upper _ (g.mem h) (ge _) (G h).le]

end GaussianFoundations.Points.Construction.GaussianMixingBounds
