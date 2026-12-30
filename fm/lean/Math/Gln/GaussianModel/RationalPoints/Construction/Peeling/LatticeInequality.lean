import Gln.GaussianModel.RationalPoints.Construction.Peeling.Basic
import Gln.GaussianModel.RationalPoints.Construction.Instability.BogomolovInequality

noncomputable section
namespace GaussianFoundations.Points.Construction.Peel
open Filter Topology MeasureTheory Set SlopeInstability
variable {α γ Dir E : Type*} [Lattice α] [OrderBot α] [RankLattice α] [Lattice γ] [BoundedOrder γ] [RankLattice γ] [AddCommGroup E] [Module ℝ E]
  {D : Deg α} {A : Along α} {Y Y' S : α} {n q : α → ℝ} {w : Weights α} {G : ℝ → α} {l s t B : ℝ}

theorem Deg.Bounded.of_between (y : D.Bounded Y) (y' : D.Bounded Y') (m : D.C S) (a : Y ≤ S) (b : S ≤ Y') {K : ℝ}
    (h : ∀ X, D.C X → Y ≤ X → X ≤ Y' → D.d X ≤ D.d S + K * dist X S) : D.Bounded S := by
  obtain ⟨J, p, q⟩ := (y.eventually.and y'.eventually).exists
  have n := p.nonneg
  refine ⟨|K| + J, m, by positivity, fun {X} x => ?_⟩
  have u := D.sup x p.mem
  have i := p.le (D.inf x p.mem)
  have j := q.le (D.sup x q.mem)
  have c := D.super u q.mem
  have k := h _ (D.inf u q.mem) (by order) inf_le_right
  have e := (dist_inf_inf (X ⊔ Y) Y' (S ⊔ Y) Y').trans (add_le_add_left (dist_sup_sup ..) _)
  rw [sup_eq_left.2 a, inf_eq_left.2 b] at e
  grw [dist_of_le inf_le_right, inf_comm, ← excess_eq_rank_sub_rank_inf₂, excess_mono₃ a le_rfl, inf_comm] at i
  grw [dist_comm, dist_of_le le_sup_right, ← exc, excess_mono₃ le_rfl b] at j
  rw [sup_assoc, sup_eq_right.2 (a.trans b)] at c
  grw [le_abs_self K, e] at k
  simp only [dist_self] at k; rw [dist_eq_excess_add_excess] at k ⊢; linarith [D.super x p.mem]

theorem Windows.mono (W : Windows D n q) (y : D.Bounded Y) (y' : D.Bounded Y') (l : Y ≤ Y') : n Y ≤ n Y' := by
  by_contra! c
  obtain ⟨K, p, k⟩ := (y.eventually.and ((tendsto_id.atTop_mul_const_of_neg (sub_neg.2 c)).eventually_lt_atBot (q Y' - q Y))).exists
  exact k.not_ge (by simpa using W (w := []) (l := K) (by simp) y y' l fun S m a _ => by simpa [dist_comm S, dist_of_le a, add_comm] using p.le m)

variable (w G l) in
def balance (f : α → ℝ) (t : ℝ) : ℝ := w.sum (fun F => f (G t ⊓ F)) - (t - l) * f (G t) + ∫ u in 0..t, f (G u)

variable (D w G l) in
structure IsMaximizingFiltration : Prop where
  anti : Antitone G
  mem : w.WeightsInClass D.C
  bounded (t : ℝ) : D.Bounded (G t)
  le {S : α} {s s' : ℝ} (t : ℝ) : D.C S → G s ≤ S → S ≤ G s' → (D.weigh w).d S - (t - l) * rk S ≤ (D.weigh w).d (G t) - (t - l) * rk (G t)

theorem integral_sub_mem {f : ℝ → ℝ} (a : Antitone f) (h : t ≤ s) : (∫ u in 0..s, f u) - ∫ u in 0..t, f u ∈ Icc ((s - t) * f s) ((s - t) * f t) := by
  rw [intervalIntegral.integral_interval_sub_left a.intervalIntegrable a.intervalIntegrable]
  exact ⟨by simpa using intervalIntegral.integral_mono_on (μ := volume) h intervalIntegrable_const a.intervalIntegrable fun _ m => a m.2,
    by simpa using intervalIntegral.integral_mono_on (μ := volume) h a.intervalIntegrable intervalIntegrable_const fun _ m => a m.1⟩

namespace IsMaximizingFiltration
variable (k : IsMaximizingFiltration D w G l)
include k

theorem anti_n (W : Windows D n q) : Antitone fun u => n (G u) := fun _ _ h => W.mono (k.bounded _) (k.bounded _) (k.anti h)

theorem sections (W : Windows D n q) (h : t ≤ s) : q (G t) + balance w G l n t ≤ q (G s) + balance w G l n s :=
  neg_le_neg_iff.1 <| HarderNarasimhanLattice.le_of_increments (f := fun t => -(q (G t) + balance w G l n t)) (m := fun t => -n (G t)) h fun t s _ h _ => by
    have := W (l := s - l) k.mem (k.bounded s) (k.bounded t) (k.anti h) fun S m a b => by
      have := k.le s m a b; simp only [Deg.weigh, Weights.sum_sub] at *; linarith
    rw [Weights.sum_sub] at this; unfold balance; linarith [(integral_sub_mem (k.anti_n W) h).1]

theorem degrees (h : t ≤ s) : D.d (G s) + balance w G l rk s ≤ D.d (G t) + balance w G l rk t :=
  HarderNarasimhanLattice.le_of_increments (f := fun t => D.d (G t) + balance w G l rk t) (m := fun t => -rk (G t)) h fun t s _ h _ => by
    have := k.le t (k.bounded s).mem le_rfl le_rfl
    simp only [Deg.weigh, balance] at *; linarith [(integral_sub_mem (f := fun u => rk (G u)) (fun _ _ h => rk_mono (k.anti h)) h).2]

theorem limit (fin : ∀ u, A.C (G u)) (fin' : w.WeightsInClass A.C) (low : ∃ K, ∀ u, K ≤ A.d (G u)) (h : t ≤ s)
    (H : ∃ᶠ a : ℕ in atTop, ∃ q, Windows D (A.h0 ⊥ · a) q ∧ a * (D.d (G t) - D.d (G s)) + B ≤ q (G t) - q (G s)) :
    B ≤ balance w G l A.d s - balance w G l A.d t := by
  obtain ⟨a, mono, H⟩ := extraction_of_frequently_atTop H
  choose q W b using H
  obtain ⟨K, low⟩ := low
  have r : Antitone fun u => rk (G u) := fun _ _ h => rk_mono (k.anti h)
  have T {Y} (y : A.C Y) := (A.large y).comp mono.tendsto_atTop
  have I (i t) : IntervalIntegrable (fun u => A.h0 ⊥ (G u) (a i) - a i * rk (G u)) volume 0 t :=
    (k.anti_n (W i)).intervalIntegrable.sub (r.intervalIntegrable.const_mul _)
  have lim (t) : Tendsto (fun i => balance w G l (fun Y => A.h0 ⊥ Y (a i) - a i * rk Y) t) atTop (𝓝 (balance w G l A.d t)) :=
    ((tendsto_list_sum _ fun p m => (T (A.inf (fin t) (fin' p m))).const_mul _).sub ((T (fin t)).const_mul _)).add <|
      intervalIntegral.tendsto_integral_filter_of_dominated_convergence _ (.of_forall fun i => (I i t).def'.aestronglyMeasurable)
        (.of_forall fun i => .of_forall fun u _ => by
          have := A.anti (fin u) (mono.monotone i.zero_le); have := (low u).trans ((A.anti (fin u)).le_of_tendsto (A.large (fin u)) (a i))
          rw [Real.norm_eq_abs]; grind)
        ((I 0 t).abs.add (intervalIntegrable_const (c := |K|))) (.of_forall fun u _ => T (fin u))
  refine ge_of_tendsto' ((lim s).sub (lim t)) fun i => ?_
  have x := k.sections (W i) h; have y := k.degrees h
  simp only [balance, Weights.sum_sub, Weights.sum_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (k.anti_n (W i)).intervalIntegrable ((r.intervalIntegrable (μ := volume)).const_mul _)] at x y ⊢
  linear_combination x + (a i : ℝ) * y + b i

end IsMaximizingFiltration

theorem exists_weights {F : Flag γ} (f : F.IsFinite) (h : l ≤ t) : ∃ w : Weights γ, w.WeightsInClass (· ∈ range F) ∧ ∀ f : γ → ℝ, ∫ u in l..t, f (F u) = w.sum f := by
  have m (X) : MeasurableSet (F ⁻¹' {X}) := (ordConnected_singleton.preimage_anti F.antitone).measurableSet
  refine ⟨f.toFinset.toList.map fun X => (.mk ((volume.restrict (Ioc l t)).real (F ⁻¹' {X})) measureReal_nonneg, X),
    List.forall_mem_map.2 fun X m => f.mem_toFinset.1 (Finset.mem_toList.1 m), fun g => ?_⟩
  have e (u) : g (F u) = ∑ X ∈ f.toFinset, (F ⁻¹' {X}).indicator (fun _ => g X) u := by
    rw [Finset.sum_eq_single_of_mem (F u) (f.mem_toFinset.2 ⟨u, rfl⟩) fun X _ n => by simp [n.symm]]; simp
  rw [intervalIntegral.integral_of_le h, funext e, integral_finsetSum _ fun X _ => (integrable_const _).indicator (m X)]
  simp [Weights.sum, m, Function.comp_def]

variable {X : Directions Dir E} (V : DegreeData γ X) (P : Construction.Mixture Dir) (x : Dir)

variable (D A) in
structure Inside (j : γ → α) (u : ℝ) : Prop where
  pos : 0 < u
  map_inf (a b) : j (a ⊓ b) = j a ⊓ j b
  rk_eq (a) : rk (j a) = rk (j ⊥) + u * rk a
  onto {S : α} : D.C S → j ⊥ ≤ S → S ≤ j ⊤ → ∃ a, V.Fin a ∧ j a = S
  mem {a} : V.Fin a → D.C (j a) ∧ A.C (j a)
  d_eq {a} : V.Fin a → D.d (j a) = D.d (j ⊥) + u * V.along (X.mix P) a
  along_eq {a} : V.Fin a → A.d (j a) = A.d (j ⊥) + u * V.along (X.ev x) a
  bot : D.Bounded (j ⊥)
  top : D.Bounded (j ⊤)

variable {V P x} {j : γ → α} {u : ℝ}

theorem Inside.dist_eq (I : Inside D A V P x j u) (a b) : dist (j a) (j b) = u * dist a b := by
  simp only [dist_eq_excess_add_excess, excess_eq_rank_sub_rank_inf₂, ← I.map_inf]; rw [I.rk_eq a, I.rk_eq b, I.rk_eq (a ⊓ b), I.rk_eq (b ⊓ a)]; ring

theorem Inside.le_flagDeg [CompleteSpace γ] (I : Inside D A V P x j u) (bd : V.BoundedSlopes) (pos : P.Positive X.forms) {F G : Flag γ}
    (finite : F.IsFinite) (mem : F.In V.Fin) (cooling : IsMaximisingFlag V.Fin (V.along (X.mix P)) F G) (c : Chain V.Fin) (steps : range c ⊆ range G)
    (χ : α → ℝ) (big : u * B ≤ χ (j ⊤) - χ (j ⊥))
    (H : ∀ a b g, V.Fin a → V.Fin b → a ≤ b → D.Bounded (j a) → D.Bounded (j b) → (rk b - rk a) • g = V.deg b - V.deg a → ∀ δ > 0,
      ∃ᶠ n : ℕ in atTop, ∃ q, Windows D (A.h0 ⊥ · n) q ∧
        n * (D.d (j b) - D.d (j a)) + (χ (j b) - χ (j a) + u * (rk b - rk a) * P.eval (X.mixed x · g g) - δ) ≤ q (j b) - q (j a)) :
    B + V.mean c (fun g => P.eval (X.mixed x · g g)) + flagDeg (V.along (X.ev x)) F ≤ flagDeg (V.along (X.ev x)) G := by
  have : Nonempty Dir := ⟨x⟩
  have z := I.pos
  have mono : Monotone j := .of_map_inf I.map_inf
  obtain ⟨l, h, L⟩ := exists_levels finite
  obtain ⟨w, i, e⟩ := exists_weights finite L.le
  have fin (t) : V.Fin (G t) := (cooling t).1.1
  have W (f : α → ℝ) : Weights.sum (w.map (Prod.map id j)) f = w.sum fun a => f (j a) := by simp [Weights.sum, Function.comp_def]
  have i' : w.WeightsInClass V.Fin := i.mono (forall_mem_range.2 mem)
  have wd {a} (m : V.Fin a) (t) : (D.weigh (w.map (Prod.map id j))).d (j a) - (t - l) * rk (j a) =
      D.d (j ⊥) + rk (j ⊥) * (w.total - t + l) + u * (weighted (V.along (X.mix P)) F a - t * rk a) := by
    have := (F.integrates_meanOn a).unique (L.integrates (d := fun b => rk (a ⊓ b)) (by simp [rk_bot])
      (Antitone.intervalIntegrable fun _ _ _ => by gcongr)) (by simp [inf_comm])
    simp only [Deg.weigh, W, ← I.map_inf, weighted, this, e fun b => rk (a ⊓ b), inf_top_eq, I.d_eq m, I.rk_eq a, I.rk_eq (a ⊓ _), Weights.sum_add,
      Weights.sum_mul, Weights.sum_const]; ring
  have k : IsMaximizingFiltration D (w.map (Prod.map id j)) (fun t => j (G t)) l := by
    refine ⟨mono.comp_antitone G.antitone, List.forall_mem_map.2 fun p m => (I.mem (i' p m)).1, fun t => ?_, fun t m a b => ?_⟩
    · obtain ⟨K, k⟩ := cooling.bounded L t
      refine I.bot.of_between (K := K) I.top (I.mem (fin t)).1 (mono bot_le) (mono le_top) fun S m a b => ?_
      obtain ⟨S, f, rfl⟩ := I.onto m a b
      rw [I.d_eq f, I.d_eq (fin t), I.dist_eq]; linear_combination u * k _ f
    · obtain ⟨a, f, rfl⟩ := I.onto m ((mono bot_le).trans a) (b.trans (mono le_top))
      rw [wd f, wd (fin t)]; linear_combination u * (cooling t).1.2 _ f
  choose! t ht using fun a (m : a ∈ range c) => steps m
  replace ht (i) := ht (c i) ⟨i, rfl⟩
  let Θ (a) := -balance (w.map (Prod.map id j)) (fun t => j (G t)) l A.d (t a) - χ (j a)
  have step (i) : u * (c.rank i * P.eval fun v => X.mixed x v (V.chern c i) (V.chern c i)) ≤ Θ (c (i + 1)) - Θ (c i) := by
    obtain o | o := le_total (t (c i)) (t (c (i + 1)))
    · simp [Chain.rank, (c.le_succ i).antisymm (by simpa only [ht] using G.antitone o)]
    refine le_of_forall_pos_le_add fun δ p => ?_
    have H := H (c i) (c (i + 1)) _ (c.mem _) (c.mem _) (c.le_succ i) (ht i ▸ k.bounded _) (ht (i + 1) ▸ k.bounded _) (V.smul_chern c i) δ p
    have := k.limit (A := A) (fun t => (I.mem (fin t)).2) (List.forall_mem_map.2 fun p m => (I.mem (i' p m)).2)
      ((bd.bddBelow pos L cooling x).imp' (A.d (j ⊥) + u * ·) fun K b t => by grw [I.along_eq (fin t), b t]) o (by simp only [ht]; exact H)
    simp only [Θ, Chain.rank]; linarith
  have S := Finset.sum_le_sum fun i (_ : i ∈ Finset.range c.n) => step i
  rw [← Finset.mul_sum, Finset.sum_range_sub fun i => Θ (c i), c.top, c.bot] at S
  have g0 : G (t ⊥) = ⊥ := c.bot ▸ ht 0
  have g1 : G (t ⊤) = ⊤ := c.top ▸ ht c.n
  have b0 : V.along (X.ev x) ⊥ = 0 := (V.isDegree x).bot
  obtain o | o := le_total (t ⊥) (t ⊤)
  · have : Subsingleton γ := subsingleton_of_top_le_bot (g0 ▸ g1 ▸ G.antitone o)
    rw [Flag.ext (y := F) (z := G) fun _ => Subsingleton.elim ..]
    rw [Subsingleton.elim (⊤ : γ) ⊥, sub_self] at S big
    exact le_of_mul_le_mul_left (by unfold DegreeData.mean; linarith) z
  have dG := bd.hasDeg pos L cooling x
  have iG : IntervalIntegrable (fun s => V.along (X.ev x) (G s)) volume (t ⊤) (t ⊥) ∧ ∀ r, IntervalIntegrable (fun s => V.along (X.ev x) (G s)) volume 0 r := by
    have this (a b : ℝ) : IntervalIntegrable (fun s => V.along (X.ev x) (G s)) volume a b := by
      simpa using (Integrable.intervalIntegrable dG).add ((Antitone.intervalIntegrable (u := fun s : ℝ => if s ≤ 0 then (1 : ℝ) else 0) (a := a) (b := b)
        fun _ _ _ => by grind).mul_const (V.along (X.ev x) ⊤))
    exact ⟨this _ _, this 0⟩
  rw [dG.flagDeg_eq ⟨o, g1, g0⟩ b0, (hasDeg_of_finite finite b0).flagDeg_eq L b0, e, ← intervalIntegral.integral_interval_sub_left (iG.2 _) (iG.2 _)]
  simp only [Θ, balance, W, ← I.map_inf, g0, g1, top_inf_eq, bot_inf_eq] at S
  simp only [I.along_eq (fin _), i'.sum_eq fun _ => I.along_eq, I.along_eq (g1 ▸ fin _), Weights.sum_add, Weights.sum_mul, Weights.sum_const,
    intervalIntegral.integral_add intervalIntegrable_const ((iG.2 _).const_mul u), intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at S
  exact le_of_mul_le_mul_left (by unfold DegreeData.mean; linarith) z

end GaussianFoundations.Points.Construction.Peel
