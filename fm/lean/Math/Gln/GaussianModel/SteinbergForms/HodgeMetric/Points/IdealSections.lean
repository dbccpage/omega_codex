import Gln.GaussianModel.SteinbergForms.HodgeMetric.Points.SectionValuations

noncomputable section

namespace SteinbergForms.Cover.Points

open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Lin.Sub Filling Filling.FilledFibreForms
open SteinbergRankThree (Bop)
open Divisor (deg std)

variable {n : ℕ} {K : Lin} [Tensor K] [ValuedField K]

section
variable {ι κ : Type} [Finite ι] [Finite κ] {A B : K.Mod ι} {t : ℝ}

theorem gens_sup_sup (A B A' B' : K.Mod ι) : gens (A ⊔ B) (A' ⊔ B') ≤ gens A A' + gens B B' :=
  (gens_sup_le ..).trans (add_le_add (gens_anti _ (le_sup_of_le_right le_sup_left)) (gens_anti _ le_sup_right))

theorem gens_inf_inf (a : A ≤ ball 0) (b : B ≤ ball 0) (A' B') : gens (A ⊓ B) (A' ⊓ B') ≤ gens A A' + gens B B' := by
  refine (gens_triangle _ (A ⊓ B ⊓ A') _).trans (add_le_add ((gens_inf ..).trans_le (gens_mono inf_le_left le_rfl)) ?_)
  exact (gens_anti _ (inf_le_inf_right B' inf_le_right)).trans ((gens_inf ..).trans_le (gens_mono (inf_le_left.trans inf_le_right) le_rfl))

theorem gens_act_le (a : A ≤ ball 0) (f : K.Map ι κ) (B) : gens (f.act A) (f.act B) ≤ gens A B :=
  gens_le_of_len fun t _ => by rw [← act_twist, ← act_sup]; exact len_act_le ..

theorem gens_lat_lat (X X' : K.Sub ι) : gens (lat X) (lat X') = exc X X' := by
  rw [gens_lat, lat_inf_sub, fib_lat, red.rk_eq, inf_comm, excess_eq_rank_sub_rank_inf₂]

theorem len_le_gens (a : A ≤ ball 0) (b : B ≤ ball 0) (p : 0 ≤ t) : len A (ball t) ≤ len B (ball t) + t * gens A B := by
  have := (len_le_mul_gens (Y := A) (Z := B ⊔ ball t) p (by grw [a]; simp)).trans (mul_le_mul_of_nonneg_left (gens_anti A le_sup_left) p)
  linarith [len_triangle A (B ⊔ ball t) (ball t), len_sup B (ball t)]

@[fun_prop] theorem bdd_gens {P : Type} (A B : P → K.Mod ι) : Bdd fun y => gens (A y) (B y) := .of_le (fun _ => gens_nonneg ..) fun _ => gens_le_rk ..

end

variable [SteinbergRankThree.Datum] [NeZero n] {Y : Fibre n K} {G : Type} [Group G] (T : Y.Toric G) (R : Set (Y.Pt → Bop K))

variable (n) in
def toric : Submodule ℝ (Divisor n) := Finsupp.supported ℝ ℝ {l | ∃ k i, .coord k i = l}

omit [NeZero n] in
theorem single_toric (k i t) : .single (.coord k i) t ∈ toric n := Finsupp.single_mem_supported _ _ ⟨k, i, rfl⟩

theorem std_toric (w) : std n w ∈ toric n := Divisor.std_apply (n := n) w ▸ sum_mem fun _ _ => single_toric ..

inductive Built : ∀ D : Divisor n, K.Mod (Fin (Y.dim D)) → Prop
  | frame {D} : D ∈ toric n → Built D (sub (Y.frame D))
  | lattice (r) {D} : D ∈ toric n → Built D ((deep T r).lattice D)
  | sup {D A B} : Built D A → Built D B → Built D (A ⊔ B)
  | inf {D A B} : Built D A → Built D B → Built D (A ⊓ B)
  | twist (t) {D A} : Built D A → Built D (twist t A)
  | act {D E a A} : Built D A → E ∈ toric n → a ∈ insert 1 R → Y.Acts D E a → Built E ((Y.act D E a).act A)
  | restrict {D E A} : Built E A → D ∈ toric n → D ≤ E → Built D (sub (Y.frame D) ⊓ (Y.act D E 1).submodulePreimage A)

variable (V : Set Y.Vertex) (w : Fin 2 → ℝ)

def Spans (ε : ℝ) (X : Y.Pt → K.Sub Unit) : Prop :=
  ∃ a ∈ R, IsForm Y.toFrames (std n w) a ∧ ∀ v ∈ V, (v.mean fun y => dist (Bop.val (a y)).range (X y)) ≤ ε

inductive Peak : (Y.Pt → K.Mod Unit) → (K.Mod (Fin (Y.dim (std n w))) → K.Mod (Fin (Y.dim (std n w)))) → ℝ → Prop
  | base {b a ε} {X : Y.Pt → K.Sub Unit} : a ∈ R → Y.Acts (std n b) (std n w) a → b ≤ w → (1 - ε) * rk (Y.frame (std n w)) ≤ rk (Y.frame (std n b)) →
    (∀ v ∈ V, (v.mean fun y => dist (Bop.val (a y)).range (X y)) ≤ ε) → Peak (fun y => lat (X y)) (sub (Y.act (std n b) (std n w) a).range ⊓ ·) ε
  | act {I B ε} {m : Bop K} : Peak I B ε → (fun _ => m) ∈ R → m.On Y.sitesᶜ → m.lattice ≤ ball 0 →
    Peak (fun y => (Bop.val m).act (I y)) (fun L => (Y.act _ _ fun _ => m).act (B L)) ε
  | sup {I J A B ε δ} : Peak I A ε → Peak J B δ → Peak (fun y => I y ⊔ J y) (fun L => A L ⊔ B L) (ε + δ)
  | inf {I J A B ε δ} : Peak I A ε → Peak J B δ → Peak (fun y => I y ⊓ J y) (fun L => A L ⊓ B L) (ε + δ)
  | cut {I B ε} (t) : Peak I B ε → Peak (fun y => twist t (I y) ⊓ ball 0) (fun L => twist t (B L) ⊓ L) ε

namespace Peak

variable {R V w} {I : Y.Pt → K.Mod Unit} {B : K.Mod (Fin (Y.dim (std n w))) → K.Mod (Fin (Y.dim (std n w)))} {ε t : ℝ} {v : Y.Vertex} (h : Peak R V w I B ε)
include h

theorem built {L} (l : Built T R _ L) : Built T R _ (B L) := by
  induction h with
  | base m a => simpa only [act_sub, a.image_frame] using ((Built.frame (std_toric _)).act (std_toric _) (.inr m) a).inf l
  | act _ m o _ i => exact i.act (std_toric _) (.inr m) (.const o)
  | sup _ _ i j => exact i.sup j
  | inf _ _ i j => exact i.inf j
  | cut t _ i => exact (i.twist t).inf l

theorem twist_le {L L'} (l : twist t L ≤ L') : twist t (B L) ≤ B L' := by
  induction h with
  | base => grw [Hom.map_inf, twist_sub, l]
  | act _ _ _ _ i => grw [← act_twist, i]
  | sup _ _ i j => grw [Hom.map_sup, i, j]
  | inf _ _ i j => grw [Hom.map_inf, i, j]
  | cut _ _ i => grw [Hom.map_inf, twist_comm, i, l]

theorem le_ball (y) : I y ≤ ball 0 := by
  induction h with
  | base => simp
  | act _ _ _ l i => exact (act_mono _ i).trans l
  | sup _ _ i j => exact sup_le i j
  | inf _ _ i => exact inf_le_left.trans i
  | cut => exact inf_le_right

theorem le_above (v) : B (above v _ 0) ≤ above v _ 0 := by
  induction h with
  | base | cut => exact inf_le_right
  | act _ _ o l i =>
    refine (act_mono _ i).trans ?_
    simpa [above] using v.act_le (D := std n w) (E := std n w) (t := 0) ⟨(Frames.Acts.const o).1, by simp [Frames.List.weight, Bop.norm_le_one_iff.2 l]⟩ fun _ => o
  | sup _ _ i j => exact sup_le i j
  | inf _ _ i => exact inf_le_left.trans i

theorem disjoint (v) : Disjoint (span (B (above v _ 0))) (v.jet (std n w) (std n w)).ker :=
  (disjoint_jet v le_rfl).mono_left (span_le_iff.2 ((h.le_above v).trans (above_le v)))

theorem reads (m : v ∈ V) : ∃ (A : Y.Pt → K.Mod Unit) (M : ∀ F, K.Mod (Fin (Y.dim F))), (∀ y, A y ≤ ball 0) ∧
    (∀ F, w ≤ deg F → v.Reads F A (M F) ∧ M F ≤ ball 0 ∧ (v.jet _ F).act (B (above v _ 0)) ≤ M F) ∧
    (v.mean fun y => gens (A y) (I y) + gens (I y) (A y)) ≤ ε ∧ gens (M (std n w)) ((v.jet _ _).act (B (above v _ 0))) ≤ ε * rk (Y.frame (std n w)) := by
  have W : w ≤ deg (std n w) := by simp
  have inj {A B} (a : A ≤ sub (Y.frame (std n w))) (b : B ≤ sub (Y.frame (std n w))) :=
    act_inf' ((disjoint_jet v le_rfl).mono_left (span_le_iff.2 (sup_le a b)))
  have jet {F} (l : w ≤ deg F) : (v.jet (std n w) F).act (above v _ 0) ≤ lat (v.jets F) := by simpa using jet_le v (t := 0) (D := std n w) (F := F) (by simpa)
  induction h with
  | @base b a ε X _ o l r d =>
    have le (F) : (v.jet _ F).image (Y.act (std n b) (std n w) a).range ≤ (v.onJets F a).image (v.jets F) := by
      rw [← Lin.Map.image_comp, v.jet_act F o.1 o.2, Lin.Map.image_comp]; exact Lin.Map.image_mono _ (v.range_le ..)
    have R (F) := Frames.List.Reads.act (v := v.toList) (E := F) .top o.1 o.2
    refine ⟨fun y => lat (Bop.val (a y)).range, fun F => sub ((v.onJets F a).image (v.jets F)) ⊓ lat (v.jets F), by simp, fun F l =>
      ⟨by simpa only [show (⊤ : K.Mod Unit) = sub ⊤ by simp, act_sub, twist_zero] using! (R F).inf (.ball 0), inf_le_right.trans (lat_le_ball _),
        le_inf ((act_mono _ inf_le_left).trans (by grw [act_sub, le])) ((act_mono _ inf_le_right).trans (jet l))⟩, by simpa only [gens_lat_lat] using! d v m, ?_⟩
    have e := (R (std n w)).rk_eq
    simp only [span_act, span_sub, show span (⊤ : K.Mod Unit) = ⊤ by simp] at e
    replace e : _ = _ * v.rank a := e
    have u : v.rank a ∈ Set.Icc 0 1 := v.mean.mem_Icc fun _ => ⟨Bop.rank_nonneg _, Bop.rank_le_one _⟩
    have z := mul_nonneg ((v.mean.nonneg fun _ => dist_nonneg).trans (d v m)) (rk_nonneg (Y.frame (std n w)))
    beta_reduce
    grw [inj (sub.mono (o.image_le _)) (above_le v), jet_above, twist_zero, act_sub, inf_comm, lat_inf_sub, inf_comm (sub _), lat_inf_sub, gens_lat_lat,
      excess_inf_inf, excess_self₃, excess_eq_rank_sub_rank_inf₂, inf_eq_right.2 (le _)]
    nlinarith [v.rk_jet (o.image_le ⊤), v.le_rk_act o, u.1, u.2]
  | @act I B ε c h _ o l i =>
    obtain ⟨A, M, a, f, p, q⟩ := i
    have e (F X) : (v.jet (std n w) F).act ((Y.act (std n w) _ fun _ => c).act X) = (v.onJets F fun _ => c).act ((v.jet _ F).act X) := by
      rw [← act_comp, v.jet_act F (Frames.Acts.const o).1 fun _ => o, act_comp]
    refine ⟨_, _, fun y => (act_mono _ (a y)).trans l, fun F u => ⟨(f F u).1.act (Y.const_mem c) fun _ => o,
      by simpa [Frames.List.onJets, v.value_const o] using diag_le_ball l (f F u).2.1, by grw [e, (f F u).2.2]⟩,
      (v.mean.mono fun y => add_le_add (gens_act_le (a y) ..) (gens_act_le (h.le_ball y) ..)).trans p, by grw [e, gens_act_le (f _ W).2.1, q]⟩
  | sup _ _ i j =>
    obtain ⟨⟨A, M, a, f, p, q⟩, A', M', a', f', p', q'⟩ := And.intro i j
    refine ⟨_, _, fun y => sup_le (a y) (a' y), fun F u => ⟨(f F u).1.sup (f' F u).1, sup_le (f F u).2.1 (f' F u).2.1, by grw [act_sup, (f F u).2.2, (f' F u).2.2]⟩,
      ?_, by grw [act_sup, gens_sup_sup, q, q', add_mul]⟩
    grw [← p, ← p', ← v.mean.map_add]
    exact v.mean.mono fun y => by grw [gens_sup_sup, gens_sup_sup, add_add_add_comm]
  | inf h k i j =>
    obtain ⟨⟨A, M, a, f, p, q⟩, A', M', a', f', p', q'⟩ := And.intro i j
    refine ⟨_, _, fun y => inf_le_left.trans (a y), fun F u => ⟨(f F u).1.inf (f' F u).1, inf_le_left.trans (f F u).2.1,
      le_inf ((act_mono _ inf_le_left).trans (f F u).2.2) ((act_mono _ inf_le_right).trans (f' F u).2.2)⟩, ?_, ?_⟩
    · grw [← p, ← p', ← v.mean.map_add]
      exact v.mean.mono fun y => by grw [gens_inf_inf (a y) (a' y), gens_inf_inf (h.le_ball y) (k.le_ball y), add_add_add_comm]
    grw [inj ((h.le_above v).trans (above_le v)) ((k.le_above v).trans (above_le v)), gens_inf_inf (f _ W).2.1 (f' _ W).2.1, q, q', add_mul]
  | cut t h i =>
    obtain ⟨A, M, a, f, p, q⟩ := i
    have g {ι : Type} [Finite ι] {A : K.Mod ι} (a : A ≤ ball 0) (B L) : gens (twist t A ⊓ L) (twist t B ⊓ L) ≤ gens A B :=
      (gens_anti _ (le_inf inf_le_right (inf_le_left.trans inf_le_right))).trans ((gens_inf ..).trans_le ((gens_mono inf_le_left le_rfl).trans_eq (gens_twist ..)))
    refine ⟨_, _, fun _ => inf_le_right, fun F u => ⟨(reads_twist v (f F u).1 t).inf (.ball 0), inf_le_right.trans (by simp),
      le_inf ((act_mono _ inf_le_left).trans (by grw [act_twist, (f F u).2.2])) ((act_mono _ inf_le_right).trans (by grw [jet u, twist_zero]))⟩,
      (v.mean.mono fun y => add_le_add (g (a y) ..) (g (h.le_ball y) ..)).trans p, ?_⟩
    grw [inj (twist_le_sub.2 ((h.le_above v).trans (above_le v))) (above_le v), jet_above, act_twist, g (f _ W).2.1, q]

theorem length (m : v ∈ V) {E a} (f : IsForm Y.toFrames E a) (d : 0 ≤ deg E) (l : ∀ᶠ y in v.mean.full, (a y).lattice ≤ ball 0) (p : 0 ≤ t) :
    let μ := v.mean fun y => len ((Bop.val (a y)).act (I y) ⊓ ball 0) (ball t)
    len (B (above v _ 0)) (productValuationModule v _ E a t) ∈ Set.Icc (rk (Y.frame (std n w)) * (μ - 2 * (t * ε))) (rk (Y.frame (std n w + E)) * (μ + t * ε)) := by
  obtain ⟨A, M, b, r, u, q⟩ := h.reads m
  have c {A B : Y.Pt → K.Mod Unit} (i : ∀ y, A y ≤ ball 0) (j : ∀ y, B y ≤ ball 0) (u : (v.mean fun y => gens (A y) (B y) + gens (B y) (A y)) ≤ ε) :
      (v.mean fun y => len ((Bop.val (a y)).act (A y) ⊓ ball 0) (ball t)) ≤ (v.mean fun y => len ((Bop.val (a y)).act (B y) ⊓ ball 0) (ball t)) + t * ε := by
    grw [← u, ← v.mean.const_mul, ← v.mean.map_add]
    refine v.mean.mono_ae (l.mono fun y l => ?_)
    have x := (act_mono _ (i y)).trans l
    have z := (act_mono _ (j y)).trans l
    grw [inf_eq_left.2 x, inf_eq_left.2 z, len_le_gens x z p, gens_act_le (i y), ← gens_nonneg (B y), add_zero]
  have int (F) (o : w ≤ deg F) : (v.onJets F a).act (M F) ≤ ball 0 :=
    le_of_reads v ((r F o).1.act f.1 f.2) (diag_within _ (r F o).2.1.within) (l.mono fun y => (act_mono _ (b y)).trans)
  have eq (F) (o : w ≤ deg F) := inf_eq_left.2 (int F o) ▸ ((r F o).1.act f.1 f.2).len_eq 0 t
  have s := h.le_above v
  have w₁ : B (above v _ 0) ≲ productValuationModule v _ E a t := (s.trans_within (above_within v _ 0 t)).trans_le (above_le_vanishingModule v f l)
  have k (F) (o : w ≤ deg F) := Eq.symm <| FilledFibreForms.len_act_eq ((v.onJets F a).comp (v.jet _ F)) (B (above v _ 0)) (ball t)
    (within_ball (s := 0) (by grw [act_comp, (r F o).2.2, int F o]) _)
  constructor
  · have o : w ≤ deg (std n w) := by simp
    have := len_le_gens (int _ o) ((act_mono _ (r _ o).2.2).trans (int _ o)) p
    grw [gens_act_le (r _ o).2.1, q, eq _ o, ← act_comp, ← k _ o, len_mono_right _ (vanishingModule_le_preact_ball v f d) w₁] at this
    nlinarith [c h.le_ball b (by simpa only [add_comm] using u), rk_nonneg (Y.frame (std n w))]
  have o : w ≤ deg (std n w + E) := by simpa
  rw [vanishingModule_eq_inf_preact v f le_rfl, inf_comm, len_inf_of_le (s.trans (above_le v)), ← preact_comp, k _ o, act_comp]
  exact (len_mono_left (act_mono _ (r _ o).2.2) _ (within_ball (int _ o) _)).trans ((eq _ o).trans_le (mul_le_mul_of_nonneg_left (c b h.le_ball u) (rk_nonneg _)))

end Peak

end SteinbergForms.Cover.Points
