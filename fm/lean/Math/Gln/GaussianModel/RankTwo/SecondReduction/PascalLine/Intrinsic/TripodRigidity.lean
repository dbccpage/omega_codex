import Gln.GaussianModel.RankTwo.SecondReduction.PascalLine.Intrinsic.FrameFlip

noncomputable section
namespace RankTwoForms.Integers.Pascal.Intrinsic
open GaussianFoundations Maass Planes Filter Topology Set
variable {τ : Scale} {L : Lin} [World L] {ε : ℝ} {S : Set Site}

abbrev Var := ℕ × Option Fld × ℝ

def whole : Set Var := {v | v.2.2 ∈ Icc 0 1 ∧ ∀ b ∈ v.2.1, ∃ a : FldInt, a = b}

inductive Poly {C : Type*} (s : Set C) : ((C → L.Sub Unit) → (Var → L.Sub Unit) → L.Sub Unit) → Prop
  | bot : Poly s fun _ _ => ⊥
  | top : Poly s fun _ _ => ⊤
  | const {c} : c ∈ s → Poly s fun A _ => A c
  | var {v} : v ∈ whole → Poly s fun _ X => X v
  | sup {f g} : Poly s f → Poly s g → Poly s fun A X => f A X ⊔ g A X
  | inf {f g} : Poly s f → Poly s g → Poly s fun A X => f A X ⊓ g A X

namespace Poly
variable {C C' : Type*} {s : Set C} {s' : Set C'} {f} (h : Poly (L := L) s f)
include h

theorem bind {a : C → _} {x : Var → _} (p : ∀ c ∈ s, Poly s' (a c)) (q : ∀ v ∈ whole, Poly s' (x v)) : Poly s' fun A X => f (a · A X) (x · A X) := by
  induction h
  exacts [bot, top, p _ ‹_›, q _ ‹_›, sup ‹_› ‹_›, inf ‹_› ‹_›]

theorem map (e : L.Sub Unit ≃o L.Sub Unit) {A B} (k : ∀ c ∈ s, e (A c) = B c) (X) : e (f A X) = f B fun v => e (X v) := by
  induction h <;> simp_all

theorem mem (K : Class L) {A X} (a : ∀ c ∈ s, K (A c)) (x : ∀ v, K (X v)) : K (f A X) := by
  induction h
  exacts [K.bot, K.top, a _ ‹_›, x _, K.sup ‹_› ‹_›, K.inf ‹_› ‹_›]

theorem dist_le : ∃ u ⊆ s, ∃ w ⊆ whole, u.Finite ∧ w.Finite ∧ ∀ ε > 0, ∀ᶠ δ in 𝓝 0, ∀ ⦃A B X Y⦄,
    (∀ c ∈ u, dist (A c) (B c) ≤ δ) → (∀ v ∈ w, dist (X v) (Y v) ≤ δ) → dist (f A X) (f B Y) ≤ ε := by
  induction h with
  | bot | top => exact ⟨∅, by simp, ∅, by simp +contextual [le_of_lt]⟩
  | @const c m => exact ⟨{c}, by simpa, ∅, by simp, by simp, by simp, fun ε e => (eventually_le_nhds e).mono fun _ l _ _ _ _ h _ => (h c rfl).trans l⟩
  | @var v m => exact ⟨∅, by simp, {v}, by simpa, by simp, by simp, fun ε e => (eventually_le_nhds e).mono fun _ l _ _ _ _ _ h => (h v rfl).trans l⟩
  | sup _ _ h k | inf _ _ h k =>
    obtain ⟨⟨u, a, w, b, c, d, h⟩, u', a', w', b', c', d', k⟩ := And.intro h k
    refine ⟨_, union_subset a a', _, union_subset b b', c.union c', d.union d', fun ε e => ?_⟩
    filter_upwards [h _ (half_pos e), k _ (half_pos e)] with δ h k A B X Y a x
    refine le_trans ?_ ((add_le_add (h (a · <| .inl ·) (x · <| .inl ·)) (k (a · <| .inr ·) (x · <| .inr ·))).trans_eq (add_halves ε))
    first | with_reducible exact dist_sup_sup .. | exact dist_inf_inf ..

end Poly

variable {W : AllFields τ L} {M M' : Width τ}

variable (W M) in
structure Legs where
  frame : ℕ → Frame W M
  apart : Pairwise fun i j => Disjoint (frame i).sites (frame j).sites

namespace Legs
variable (P : Legs W M) (P' : Legs W M')

def sites : Set Site := ⋃ i, (P.frame i).sites
def steps (v : Var) : L.Sub Unit := step (P.frame v.1) v.2.1 v.2.2

theorem countable : P.sites.Countable := countable_iUnion fun i => (P.frame i).finite.countable
theorem subset (i) : (P.frame i).sites ⊆ P.sites := subset_iUnion (fun i => (P.frame i).sites) i
theorem on [M.Linear] (v) : On P.sites (P.steps v) := On.mono (on_step ..) (P.subset _)

theorem exists_fresh (F : Frame W M) (c : S.Countable) : ∃ P : Legs W M, Disjoint S P.sites := by
  obtain ⟨g, h, d⟩ := exists_copies ℕ countable_empty F.finite.countable c (by simp)
  exact ⟨⟨fun i => F.move (g i), by simpa using h.pairwise⟩, by simpa [sites] using d⟩

theorem exists_unit [M.Linear] [M'.Linear] (c : S.Countable) (d : Disjoint S P.sites) (d' : Disjoint S P'.sites) (p : 0 < M'.scale) (e : ε ∈ Ioc 0 1)
    (near : |M.scale / M'.scale - 1| ≤ ε / 24) {w} (s : w ⊆ whole) (f : w.Finite) :
    ∃ U : (L.Map Unit Unit)ˣ, (On Sᶜ).HasMap U.1 ∧ ∀ v ∈ w, dist (P.steps v) (back U (P'.steps v)) ≤ ε := by
  obtain ⟨k, le⟩ := (f.image Prod.fst).bddAbove
  replace e : ε / 24 ∈ Ioc 0 1 := by constructor <;> linarith [e.1, e.2]
  have key {M : Width τ} [M.Linear] (P : Legs W M) (P' : Legs W M') (d : Disjoint S P.sites) (d' : Disjoint S P'.sites) (a : Disjoint P.sites P'.sites)
      (near : |M.scale / M'.scale - 1| ≤ ε / 24) : ∃ U : (L.Map Unit Unit)ˣ, (On Sᶜ).HasMap U.1 ∧ ∀ v ∈ w, dist (P.steps v) (back U (P'.steps v)) ≤ 12 * (ε / 24) := by
    replace a i j := a.mono (P.subset i) (P'.subset j)
    choose U o h using fun i => exists_flip _ _ (a i i) p e near
    refine (exists_prod (fun i j n => by simp [P.apart n, P'.apart n, a, (a ..).symm]) o
      (fun i => (d.mono_right (P.subset i)).union_right (d'.mono_right (P'.subset i))) (k + 1)).imp fun V => .imp_right fun e v m => ?_
    rw [e v.1 (Nat.lt_succ_of_le (le ⟨v, m, rfl⟩)) (P'.steps v) (On.inr (on_step ..))]; exact h _ _ _ (s m).1
  obtain ⟨G, g⟩ := exists_fresh (P'.frame 0) (c.union (P.countable.union P'.countable))
  simp only [disjoint_union_left] at g
  obtain ⟨U, u, a⟩ := key P G d g.1 g.2.1 near
  obtain ⟨V, v, b⟩ := key G P' g.1 d' g.2.2.symm (by simp [p.ne', e.1.le])
  refine ⟨V * U, v.comp u, fun v m => ?_⟩
  rw [back_mul]; exact (dist_triangle ..).trans ((add_le_add (a v m) (dist_back.trans_le (b v m))).trans (by linarith))

end Legs

theorem excess_inf_sup_eq_mul_rank_of_indep {X Y Z : L.Sub Unit} (x : Indep X Z) (y : Indep Y Z) : exc (X ⊓ (Y ⊔ Z)) Y = exc X Y * rk Z := by
  have e : exc X (Y ⊔ Z) = exc X Y * (1 - rk Z) := by simpa [exc, sup_assoc] using excess_sup_pow₂ x y
  rw [excess_eq_rank_sub_rank_inf₂, inf_assoc, inf_eq_right.2 (le_sup_left (a := Y))]
  linarith [excess_eq_rank_sub_rank_inf₂ X Y, excess_eq_rank_sub_rank_inf₂ X (Y ⊔ Z)]

theorem exists_round {n : ℕ} (big : 12 ≤ n) {t : ℝ} (m : t ∈ Icc 0 1) : ∃ c : ℕ, c + 12 ≤ n ∧ c / n ≤ t ∧ t ≤ (c + 12) / n := ⟨min ⌊t * n⌋₊ (n - 12), by omega, by
  have n0 : (0 : ℝ) < n := by positivity
  rw [div_le_iff₀ n0, le_div_iff₀ n0, Nat.cast_min, Nat.cast_sub big, ← min_add_add_right]
  exact ⟨min_le_of_left_le (Nat.floor_le (mul_nonneg m.1 n0.le)), le_min (by linarith [Nat.lt_floor_add_one (t * n)]) (by simpa using mul_le_of_le_one_left n0.le m.2)⟩⟩

def tripod : Set (Option Fld × ℝ) := {none, some 0, some 1} ×ˢ Icc 0 1

theorem exists_poly (b) {t} (m : t ∈ Icc (0 : ℝ) 1) (e : 0 < ε) : ∃ f, Poly (L := L) tripod f ∧ ∀ (M : Width τ) [M.Linear] (F : Frame W M) (P : Legs W M),
    Disjoint F.sites P.sites → dist (step F b t) (f (fun j => step F j.1 j.2) P.steps) ≤ ε := by
  by_cases h : (b, t) ∈ tripod
  · exact ⟨_, .const h, by simp [e.le, -step]⟩
  obtain ⟨b, q, z, rfl⟩ : ∃ a q : FldInt, (q : Fld) ≠ 0 ∧ b = some (0 - 1 / (q : Fld) * a) := by
    obtain _ | b := b
    · exact (h ⟨by simp, m⟩).elim
    obtain ⟨a, q, z, rfl⟩ := IsFractionRing.div_surjective (A := FldInt) b
    exact ⟨-a, q, by simpa using z, by simp [div_eq_inv_mul]⟩
  obtain ⟨n, big, fine⟩ := ((eventually_ge_atTop 12).and (tendsto_one_div_atTop_nhds_zero_nat.eventually_le_const (show 0 < ε / 120 by positivity))).exists
  have n0 : (0 : ℝ) < n := by positivity
  have unit {k : ℕ} (l : k ≤ n) : (k / n : ℝ) ∈ Icc 0 1 := ⟨by positivity, div_le_one_of_le₀ (mod_cast l) n.cast_nonneg⟩
  obtain ⟨j, small⟩ := exists_pow_lt_of_lt_one (half_pos e) (sub_lt_self 1 (one_div_pos.2 n0))
  obtain ⟨c, l, le, ge⟩ := exists_round big m
  let f (j) (A : Option Fld × ℝ → L.Sub Unit) (X : Var → _) := (Finset.range j).inf fun i => expr (fun o k => A (o, k / n)) (fun o k => X (i, o, k / n)) n 0 b 1 q c
  have poly (j) : Poly tripod (f j) := by
    induction j with
    | zero => exact .top
    | succ j h =>
      simp only [f, Finset.range_add_one, Finset.inf_insert]
      refine .inf (expr_rel (I := _ × (Var → _)) (X := fun x o k => x.1 (o, (k / n : ℝ))) (Y := fun x o k => x.2 (j, o, k / n)) (X' := ⊥) (Y' := ⊥)
        (fun f (_ : Prop) => Poly (L := L) tripod fun A X => f (A, X)) l .bot .sup .inf (fun o m k l => .const ⟨by simpa [used] using m, unit l⟩)
        fun o m k l => .var ⟨unit l, ?_⟩) h
      obtain rfl | rfl | rfl | rfl := m <;> simp
  refine ⟨_, poly j, fun M _ F P d => ?_⟩
  replace d i := d.mono_right (P.subset i)
  have key i := expr_step F _ (d i) l 0 b 1 z
  generalize (0 - 1 / (q : Fld) * b) = x at key ⊢
  let D (j) := (Finset.range j).inf fun i => step F (some x) (c / n) ⊔ step (P.frame i) (some 0) ((1 : ℕ) / n)
  have one := unit (k := 1) (by omega)
  have hi (j) : exc (D j) (step F (some x) (c / n)) ≤ (1 - (1 : ℕ) / n) ^ j := by
    induction j with
    | zero => exact (excess_le_rk₂ ..).trans (by simp [D])
    | succ j h =>
      have o : On (P.frame j).sitesᶜ (D j) := Finset.inf_induction (Class.top _) (fun _ a _ b => Class.inf _ a b) fun i m =>
        Class.sup _ (On.compl (on_step ..) (d j).symm) (On.compl (on_step ..) (P.apart (Finset.mem_range.1 m).ne'))
      simp only [D, Finset.range_add_one, Finset.inf_insert]
      rw [inf_comm, excess_inf_sup_eq_mul_rank_of_indep (On.indep o (on_step ..) disjoint_compl_left) (On.indep (on_step ..) (on_step ..) (d j)), rk_step _ _ one.1 one.2, pow_succ]
      exact mul_le_mul_of_nonneg_right h (sub_nonneg.2 one.2)
  replace hi := (excess_triangle₄ ..).trans (add_le_add ((excess_mono₃ (Finset.inf_mono_fun fun i _ => (key i).2) le_rfl).trans (hi j))
    ((excess_le_dist₂ ..).trans_eq (dist_step F _ (unit (by omega)) m)))
  have top : exc (step F (some x) t) (step F none (↑(n - 4) / n)) ≤ 4 / n := (excess_mono₃ le_top le_rfl).trans_eq (by
    rw [excess_of_ge₂ le_top, rk_step_eq F _ (unit (by omega)), Nat.cast_sub (by omega)]; simp [sub_div, n0.ne'])
  have lo := (excess_mono₃ le_rfl (Finset.le_inf (s := .range j) fun i _ => (key i).1)).trans
    ((excess_inf_le₂ ..).trans (add_le_add ((excess_le_dist₂ ..).trans_eq (dist_step F _ m (unit l))) top))
  refine (dist_eq_excess_add_excess ..).trans_le ((add_le_add lo hi).trans ?_)
  push_cast; rw [abs_of_nonpos (sub_nonpos.2 ge), abs_of_nonpos (sub_nonpos.2 le)]
  simp only [div_eq_mul_inv _ (n : ℝ)] at fine small ⊢
  linarith

theorem exists_rigid (b) {t} (m : t ∈ Icc (0 : ℝ) 1) (e : 0 < ε) : ∃ f, Poly (L := L) tripod f ∧ ∀ᶠ δ in 𝓝 0,
    ∀ ⦃M M' : Width τ⦄ [M.Linear] [M'.Linear] (F : Frame W M) (P : Legs W M') ⦃S U A⦄, 0 < M.scale → M'.scale = M.scale → S.Countable → Disjoint S P.sites →
      (∀ j, On S (A j)) → (∀ j ∈ tripod, dist (step F j.1 j.2) (back U (A j)) ≤ δ) → dist (step F b t) (back U (f A P.steps)) ≤ ε := by
  replace e : 0 < ε / 7 := by positivity
  obtain ⟨f, p, h⟩ := exists_poly (W := W) b m e
  obtain ⟨u, sub, w, sub', -, fin, cont⟩ := p.dist_le
  obtain ⟨η, pos, one, cont'⟩ := ((eventually_le_nhds one_pos).and (cont _ e)).exists_gt
  refine ⟨f, p, (cont _ e).mono fun δ cont M M' _ _ F P S U A scale eq c d o near => ?_⟩
  obtain ⟨T, c', o'⟩ := exists_on U.1.graph
  have key {R : Set Site} (c : R.Countable) : ∃ G : Legs W M, Disjoint R G.sites ∧ dist (U.1.image (step F b t)) (f A G.steps) ≤ ε / 7 + ε / 7 := by
    obtain ⟨G, g⟩ := Legs.exists_fresh F (c.union (F.finite.countable.union c'))
    simp only [disjoint_union_left] at g
    refine ⟨G, g.1, ?_⟩
    rw [dist_image, p.map _ fun _ _ => rfl]
    refine (dist_triangle ..).trans (add_le_add (h M F G g.2.1) (cont (fun j m => near j (sub m)) fun v _ => ?_))
    rw [back_eq o' (G.on v) g.2.2, dist_self]; exact dist_nonneg.trans (near (none, 0) (by simp [tripod]))
  obtain ⟨G, g, a⟩ := key c
  obtain ⟨G', g', a'⟩ := key (G.countable.union P.countable)
  rw [disjoint_union_left] at g'
  obtain ⟨V, v, k⟩ := P.exists_unit G (c.union G'.countable) (d.union_left g'.2.symm) (g.union_left g'.1.symm) scale ⟨pos, one⟩
    (by simp [eq, scale.ne']; positivity) sub' fin
  replace k := cont' (A := A) (B := A) (by simp [pos.le]) k
  rw [← p.map (back V) fun j _ => back_eq v (On.inl (o j)) disjoint_compl_left] at k
  have x := (dist_back (U := V)).trans_le ((dist_triangle_left ..).trans (add_le_add a a'))
  rw [back_eq v (X := f A G'.steps) (p.mem _ (fun j _ => On.inl (o j)) fun v => On.inr (G'.on v)) disjoint_compl_left] at x
  rw [← dist_image, dist_comm]; rw [dist_comm] at a'
  exact (dist_triangle4 ..).trans ((add_le_add_three k x a').trans (by linarith))

end RankTwoForms.Integers.Pascal.Intrinsic
