import Gln.GaussianModel.Foundations.Flag.Main

noncomputable section
namespace GaussianFoundations.Nullstellensatz.Spectrum
open Set Filter Topology GaussianFoundations.Flag

variable {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] {G e : α → α → ℝ} {d d' : α → ℝ}

def Modular (d : α → ℝ) : Prop := ∀ X Y, d (X ⊔ Y) + d (X ⊓ Y) = d X + d Y

def IsChainSubadditive (e : α → α → ℝ) : Prop := ∀ ⦃X Y Z⦄, X ≤ Y → Y ≤ Z → e X Z ≤ e X Y + e Y Z

structure Cuts (G : α → α → ℝ) : Prop where
  nonneg {X Y} : X ≤ Y → 0 ≤ G X Y
  le {X Y} : X ≤ Y → G X Y ≤ rk Y - rk X
  split {X Y} (Z) : X ≤ Y → G (X ⊓ Z) (Y ⊓ Z) + G (X ⊔ Z) (Y ⊔ Z) ≤ G X Y

theorem Cuts.add (h : Cuts G) {X Y Z} (l : X ≤ Y) (k : Y ≤ Z) : G X Y + G Y Z ≤ G X Z := by simpa [l, k] using h.split Y (l.trans k)

structure IsMean (G : α → α → ℝ) (d : α → ℝ) : Prop where
  bot : d ⊥ = 0
  modular : Modular d
  le {X Y} : X ≤ Y → d Y - d X ≤ G X Y
  greatest (e : α → α → ℝ) {X Y} : IsChainSubadditive e → (∀ X Y, X ≤ Y → e X Y ≤ G X Y) → X ≤ Y → e X Y ≤ d Y - d X

theorem Cuts.exists_mean (h : Cuts G) : ∃ d, IsMean G d := by
  let E := {e : α → α → ℝ // IsChainSubadditive e ∧ ∀ X Y, X ≤ Y → e X Y ≤ G X Y}
  have : Nonempty E := ⟨0, by simp [IsChainSubadditive], fun _ _ => h.nonneg⟩
  let D X Y := ⨆ e : E, e.1 X Y
  have le {X Y} (l : X ≤ Y) : D X Y ≤ G X Y := ciSup_le fun e => e.2.2 _ _ l
  have ge (e : E) {X Y} (l : X ≤ Y) : e.1 X Y ≤ D X Y := le_ciSup (f := fun e : E => e.1 X Y) ⟨_, forall_mem_range.2 fun e => e.2.2 _ _ l⟩ e
  have sub : IsChainSubadditive D := fun X Y Z l k => ciSup_le fun e => (e.2.1 l k).trans (add_le_add (ge e l) (ge e k))
  have split {X Y} (Z) (l : X ≤ Y) : D (X ⊓ Z) (Y ⊓ Z) + D (X ⊔ Z) (Y ⊔ Z) ≤ D X Y :=
    ge ⟨fun X Y => D (X ⊓ Z) (Y ⊓ Z) + D (X ⊔ Z) (Y ⊔ Z), fun _ _ _ l k => by
      linarith [sub (inf_le_inf_right Z l) (inf_le_inf_right Z k), sub (sup_le_sup_right l Z) (sup_le_sup_right k Z)],
      fun _ _ l => (add_le_add (le (inf_le_inf_right Z l)) (le (sup_le_sup_right l Z))).trans (h.split Z l)⟩ l
  have add {X Y} (l : X ≤ Y) : D X Y = D ⊥ Y - D ⊥ X := by
    have := split X (bot_le (a := Y)); simp [l] at this; linarith [sub bot_le l]
  refine ⟨D ⊥, by simpa using add (le_refl ⊥), fun X Y => ?_, fun l => add l ▸ le l, fun e _ _ s g l => add l ▸ ge ⟨e, s, g⟩ l⟩
  have a := split Y (bot_le (a := X)); have b := split Y (le_top (a := X)); simp at a b
  linarith [add (le_sup_right : Y ≤ X ⊔ Y), add (inf_le_right : X ⊓ Y ≤ Y), add (le_top : X ⊔ Y ≤ ⊤), add (le_top : X ≤ ⊤)]

variable {X Y : α}

namespace IsMean

omit [RankLattice α] in
theorem ge (h : IsMean G d) (f : α → ℝ) (g : ∀ X Y, X ≤ Y → f Y - f X ≤ G X Y) (l : X ≤ Y) : f Y - f X ≤ d Y - d X :=
  h.greatest (fun X Y => f Y - f X) (by simp [IsChainSubadditive]) g l

omit [RankLattice α] in
theorem eq (h : IsMean G d) (f : α → ℝ) (g : ∀ X Y, X ≤ Y → f Y - f X ≤ G X Y) (b : f ⊥ = 0) (t : d ⊤ ≤ f ⊤) (X) : f X = d X := by
  linarith [h.ge f g (bot_le (a := X)), h.ge f g (le_top (a := X)), h.bot]

theorem mono (h : IsMean G d) (c : Cuts G) : Monotone d := fun _ _ l => by simpa using h.ge 0 (fun _ _ l => by simpa using c.nonneg l) l

theorem abs_le (h : IsMean G d) (c : Cuts G) (X Y) : |d X - d Y| ≤ dist X Y := by
  have l : X ⊓ Y ≤ X ⊔ Y := inf_le_sup
  have m := h.mono c
  rw [dist_eq_rk, abs_sub_le_iff]
  constructor <;> linarith [h.le l, c.le l, m (le_sup_left : X ≤ X ⊔ Y), m (le_sup_right : Y ≤ X ⊔ Y), m (inf_le_left : X ⊓ Y ≤ X),
    m (inf_le_right : X ⊓ Y ≤ Y)]

theorem sum {J : Type*} {G : J → α → α → ℝ} {d : J → α → ℝ} (c : ∀ j, Cuts (G j)) (h : ∀ j, IsMean (G j) (d j)) (s : Finset J)
    (a : IsChainSubadditive e) (g : ∀ X Y, X ≤ Y → e X Y ≤ ∑ j ∈ s, (G j X Y - (d j Y - d j X))) (l : X ≤ Y) : e X Y ≤ 0 := by
  classical
  induction s using Finset.induction with
  | empty => simpa using g _ _ l
  | insert j s n ih =>
    refine ih fun X Y l => ?_
    have := (h j).greatest (fun X Y => e X Y + (d j Y - d j X) - ∑ j ∈ s, (G j X Y - (d j Y - d j X))) (fun X Y Z l k => ?_)
      (fun X Y l => by have := g X Y l; rw [Finset.sum_insert n] at this; linarith) l
    · linarith
    have := Finset.sum_le_sum fun j (_ : j ∈ s) => (c j).add l k
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at this ⊢; linarith [a l k]

end IsMean

theorem meanOn_slice (y : Flag α) (l : X ≤ Y) {s t : ℝ} (k : s ≤ t) :
    let m t := rk (Y ⊓ y t) - rk (X ⊓ y t)
    let e t := y.meanOn (Y ⊓ y t) - y.meanOn (X ⊓ y t)
    e s - e t ∈ Icc ((m s - m t) * s) ((m s - m t) * t) := by
  intro m e
  have anti : Antitone m := fun _ _ h => rectangle l (y.step_le h)
  have i t : Integrates (fun r => m (max r t) - if r ≤ 0 then m t else 0) (e t) :=
    ((y.integrates_meanOn _).sub (y.integrates_meanOn _)).congr (fun r => by
      simp only [m, y.antitone.map_sup, inf_left_comm (y r)]; split <;> ring) rfl
  have c t : Integrates (fun r => (if r ≤ t then 1 else 0) - if r ≤ 0 then 1 else 0) t := by
    have j {a b : ℝ} (h : a ≤ b) : Integrates ((Ioc a b).indicator 1) (b - a) :=
      ⟨(MeasureTheory.integrable_indicator_iff measurableSet_Ioc).2 (MeasureTheory.integrableOn_const (by simp)), by simp [h]⟩
    exact ((j (min_le_left t 0)).sub (j (min_le_right t 0))).congr (fun r => by simp only [indicator_apply, Pi.one_apply]; grind) (by simp)
  refine ⟨((c s).mul _).le ((i s).sub (i t)) fun r => ?_, ((i s).sub (i t)).le ((c t).mul _) fun r => ?_⟩ <;>
    have := @anti s r <;> have := @anti r t <;> clear i c anti <;> clear_value m <;> clear e <;> split_ifs <;> grind

theorem eq_of_meanOn {y z : Flag α} (h : ∀ X, y.meanOn X = z.meanOn X) : y = z := by
  have p (w) : pair y w = pair z w := (integrates_pair y w).unique (integrates_pair z w) (by simp [h, ← meanOn_top])
  exact eq_of_le_pair (by linarith [p y, p z, pair_self y, pair_self z, Flag.pair_comm y z])

variable [CompleteSpace α]

theorem add_eq_zero_of_meanOn {y z : Flag α} (h : ∀ X, z.meanOn X = -y.meanOn X) : y + z = 0 := by
  have p (w) : pair y w + pair z w = 0 := ((integrates_pair y w).add (integrates_pair z w)).unique .zero fun t => by
    simp only [h, ← meanOn_top]; split <;> ring
  exact add_eq_zero_iff_pair.2 (by linarith [p y, p z, pair_self y, pair_self z, Flag.pair_comm y z])

theorem Modular.exists_min (m : Modular d) (c : Continuous d) (b : BddBelow (range d)) : ∃ X, ∀ Y, d X ≤ d Y := by
  choose X x using fun n : ℕ => exists_lt_of_ciInf_lt (lt_add_of_pos_right (⨅ X, d X) (by positivity : 0 < (2⁻¹ : ℝ) ^ n))
  have s (n k) : d (partialSups (fun k => X (n + k)) k) ≤ (⨅ X, d X) + 2 * 2⁻¹ ^ n - 2⁻¹ ^ (n + k) := by
    induction k with
    | zero => simp only [partialSups_zero, add_zero]; linarith [x n]
    | succ k ih =>
      rw [partialSups_add_one]
      linear_combination ih + (x (n + (k + 1))).le + m (partialSups (fun k => X (n + k)) k) (X (n + (k + 1))) +
        ciInf_le b (partialSups (fun k => X (n + k)) k ⊓ X (n + (k + 1)))
  choose Y y using fun n => Flag.exists_tendsto (.inl (partialSups fun k => X (n + k)).monotone)
  obtain ⟨Z, z⟩ := Flag.exists_tendsto (Y := Y) <| .inr <| antitone_nat_of_succ_le fun n => le_of_tendsto' (y (n + 1)) fun k =>
    partialSups_le _ _ _ fun i _ => le_trans (by rw [add_assoc]; exact le_partialSups (fun k => X (n + k)) (1 + i))
      ((partialSups _).monotone.ge_of_tendsto (y n) _)
  refine ⟨Z, fun W => le_trans ?_ (ciInf_le b W)⟩
  simpa using le_of_tendsto_of_tendsto' ((c.tendsto Z).comp z)
    (((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ)) (by norm_num) (by norm_num)).const_mul 2).const_add (⨅ X, d X))
    fun n => le_of_tendsto' ((c.tendsto _).comp (y n)) fun k => (s n k).trans (sub_le_self _ (by positivity))

theorem Modular.exists_flag (m : Modular d) (h : ∀ X Y, |d X - d Y| ≤ dist X Y) :
    ∃ y : Flag α, y (-2) = ⊤ ∧ y 2 = ⊥ ∧ ∀ t X, t * rk (y t) - d (y t) ≤ t * rk X - d X := by
  have c : Continuous d := (LipschitzWith.mk_one h).continuous
  choose Z z using fun t : ℝ => Modular.exists_min (d := fun X => t * rk X - d X)
    (fun X Y => by linear_combination t * rk_sup_add_inf X Y - m X Y) (by fun_prop) ⟨-(|t| + 1) * rk (⊤ : α) - d ⊥, forall_mem_range.2 fun X => by
      have := (abs_le.1 (h ⊥ X)).1; rw [dist_of_le bot_le, rk_bot] at this
      nlinarith [rk_le_top X, rk_nonneg X, abs_nonneg t, neg_abs_le t]⟩
  have top {X} (l : -2 * rk X - d X ≤ -2 * rk (⊤ : α) - d ⊤) : X = ⊤ :=
    eq_of_le_of_rk_le le_top (by linarith [(abs_le.1 (h X ⊤)).2, dist_of_le (le_top (a := X))])
  have bot {X} (l : 2 * rk X - d X ≤ 2 * rk (⊥ : α) - d ⊥) : X = ⊥ :=
    (eq_of_le_of_rk_le bot_le (by linarith [(abs_le.1 (h ⊥ X)).1, dist_of_le (bot_le (a := X))])).symm
  have T : Tame Z := .of_bounded (antitone_iff_forall_lt.2 fun s t l => inf_eq_right.1 <| eq_of_le_of_rk_le inf_le_right <|
    le_of_mul_le_mul_left (by linear_combination z s (Z s ⊔ Z t) + z t (Z s ⊓ Z t) + s * rk_sup_add_inf (Z s) (Z t) - m (Z s) (Z t)) (sub_pos.2 l))
    (top (z _ _)) (bot (z _ _))
  have k (t X) : t * rk (reg Z T t) - d (reg Z T t) ≤ t * rk X - d X :=
    (isClosed_le (f := fun p : ℝ × α => p.1 * rk p.2 - d p.2) (g := fun p => p.1 * rk X - d X) (by fun_prop) (by fun_prop)).mem_of_tendsto
      ((tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds (tendsto_reg T t)) (.of_forall fun s => z s X)
  exact ⟨_, top (k _ _), bot (k _ _), k⟩

end GaussianFoundations.Nullstellensatz.Spectrum
