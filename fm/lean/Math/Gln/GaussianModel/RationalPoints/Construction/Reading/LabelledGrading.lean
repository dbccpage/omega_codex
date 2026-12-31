import Gln.GaussianModel.RationalPoints.Construction.Reading.InnerProducts
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Grading.Basic

noncomputable section
namespace GaussianFoundations.Points.Construction
open Lin.Sub MeasureTheory Galois Topology
open Filter hiding mem_bot mem_top mem_map mem_comap mem_sup map comap pi ker
open Zeros (Spectrum)
variable {Z : Flow} {S : Spectrum Z} {k : Type} [Field k] [Ground k] {ι κ σ τ E U X : Type} [Finite ι] [Finite κ] [Fintype σ] [Fintype τ] [Variety k X]
  [AddCommGroup E] [Module ℝ E] [ShiftRightModule S E] [AddCommGroup U] [Module ℝ U] [ShiftRightModule S U] {K : Lin} [Ranked K] [Module k K.M] [Linear k K]
  [Uncountable k] {K' : Lin} [Ranked K'] [Module k K'.M] [Linear k K'] {I : Type}

namespace FlatSheafReading
open Finset FlatSheaf
variable {W : FlatSheaf k (_root_.Fin 2 → E) K} {W' : FlatSheaf k (_root_.Fin 2 → E) K'} {y : FlatSheafReading σ W} {a : σ → GaussianInt} {u : E} {G : ℝ → K.Sub Unit}
  {𝒢 : I → W.Grading} {𝒱 : Ultrafilter I}

theorem exists_graded (g : Graded 𝒢 𝒱 W') (h : ∀ m l, y.Invariant ((𝒢 m).step l)) : ∃ y' : FlatSheafReading σ W', y.Induces g.gr.toLax y' := by
  refine y.exists_induces (fun H => ⟨fun _ => g.gr.rk_eq _, fun f A B a b e => .trans (g.lim_congr fun m l => ?_) (g.lim_scalarMap ..)⟩) g.fin_gr g.neutral_gr
  have i := (scalarMap₂_mono f ((𝒢 m).piece_le l (y.div H A))).trans (scalarMap_le_iff_le_scalarComap.2 (pow_le_scalarComap f _))
  rw [Grading.piece, Grading.piece, inf_of_le_left i, ((h m _).2 H).image f a b e, Grading.piece, scalarMap_sup, sup_assoc, sup_of_le_right (scalarMap_le_iff_le_scalarComap.2 (pow_le_scalarComap f _))]

theorem Induces.invariant_event {g : Graded 𝒢 𝒱 W'} {y' : FlatSheafReading σ W'} (h : y.Induces g.gr.toLax y') (B) : y'.Invariant (g.event B) := by
  refine ⟨fun _ => g.neutral_event B, fun H j => ?_⟩
  have e := g.lim_split (fun _ _ => (y.div H).lines j) B
  rw [← g.gr_apply, LPoint.lines, ← h H] at e
  rw [LPoint.lines]; rw [← (y'.div H).point_line (.proj j)] at e ⊢
  generalize (y'.div H).point _ = P at e
  have le G := (P.coords.line.rk_inf_le G).1.ge.trans (rk_mono (P.coords.line.rk_inf_le G).2)
  have r := rk_sup_add_inf (g.event B) (g.event fun m => (B m)ᶜ)
  simp [(g.isCompl_event B).sup_eq_top, (g.isCompl_event B).inf_eq_bot] at r
  linarith [le (g.event B), le (g.event fun m => (B m)ᶜ), (congrArg rk e).ge.trans (rk_sup_le ..), P.rk_line]

variable (G 𝒢 𝒱) in
structure Refines : Prop where
  mem (m l) : (𝒢 m).step l ∈ insert ⊤ (Set.range G)
  dense {s t} : s < t → ∃ r ∈ Set.Ioo s t, ∀ᶠ m in 𝒱, ∃ l, (𝒢 m).step l = G r

namespace Peaks
variable (h : y.Peaks 1 a u G)
include h

theorem exists_refines : ∃ 𝒢 : ℕ → W.Grading, ∀ 𝒱 : Ultrafilter ℕ, ↑𝒱 ≤ (atTop : Filter ℕ) → Refines G 𝒢 𝒱 := by
  refine ⟨fun m => ⟨m * m.factorial + 1, fun l => if l ≤ m * m.factorial then G (l / m.factorial - 1) else ⊤, fun a b l => ?_, by simp [h.bot], by simp,
    fun l x => by split <;> simp [(h.1 _).1 x]⟩, fun 𝒱 v => ⟨fun m l => by dsimp; split <;> simp, fun {s t} l => ?_⟩⟩
  · dsimp; split_ifs
    exacts [h.mono (by gcongr), le_top, by omega, le_rfl]
  obtain ⟨q, i⟩ := exists_rat_btwn l
  refine ⟨q, i, v ?_⟩
  obtain z | z := lt_or_ge q 0
  · exact univ_mem' fun m => ⟨0, by simp [h.bot, z]⟩
  obtain ⟨r, e⟩ : ∃ r : ℚ≥0, r - 1 = q := ⟨⟨q + 1, by positivity⟩, add_sub_cancel_right ..⟩
  filter_upwards [eventually_ge_atTop r.num, eventually_ge_atTop r.den] with m a b
  refine ⟨r.num * (m.factorial / r.den), (ite_eq_left_iff.2 fun n => (n (Nat.mul_le_mul a (Nat.div_le_self ..))).elim).trans (congrArg G ?_)⟩
  rw [← e, Nat.cast_mul, Nat.cast_div_charZero (Nat.dvd_factorial r.den_pos b)]; simp [NNRat.cast_def]; field

theorem invariant_of_mem {N} (m : N ∈ insert ⊤ (Set.range G)) : y.Invariant N := by obtain rfl | ⟨s, rfl⟩ := m; exacts [.top, h.1 s]

variable [FiniteDimensional ℝ E] [S.Growth] (flat : W.IsFlat)
include flat

theorem sum_h0_le (C : W.Grading) (mem : ∀ l, C.step l ∈ insert ⊤ (Set.range G)) {r n} (e : C.step n = G r) :
    C.h0 (Pi.single 0 u) (fun _ => ⊥) (fun _ => y.point 1 0 a pencil) r ≤ r * rk (G r) - y.eta 1 a (G r) u ∧
      (0 ≤ r → C.h0 (Pi.single 0 u) (fun _ => y.point 1 0 a pencil) (fun _ => ⊤) (-r) ≤ y.eta 1 a ⊤ u - y.eta 1 a (G r) u) := by
  let F N := r * rk (N ⊓ G r) - y.eta 1 a (N ⊓ G r) u
  let F' N := y.eta 1 a N u - y.eta 1 a (N ⊓ G r) u
  suffices key : ∀ {N N'}, N ∈ insert ⊤ (Set.range G) → N' ∈ insert ⊤ (Set.range G) → N ≤ N' → N' ≤ G r ∨ G r ≤ N →
      W.h0 (Pi.single 0 u) (N.pow _) (y.piece 1 0 a N N') r ≤ F N' - F N ∧ (0 ≤ r → W.h0 (Pi.single 0 u) (y.piece 1 0 a N N') (N'.pow _) (-r) ≤ F' N' - F' N) by
    have key l := key (mem l) (mem (l + 1)) (C.mono l.le_succ) (e ▸ (lt_or_ge l n).imp (C.mono ·) (C.mono ·))
    simp only [Grading.h0, Grading.piece_bot, Grading.piece_top]
    exact ⟨((sum_le_sum fun l _ => (key l).1).trans (sum_range_sub (F ∘ C.step) _).le).trans (by simp [F, C.zero, C.last]),
      fun p => ((sum_le_sum fun l _ => (key l).2 p).trans (sum_range_sub (F' ∘ C.step) _).le).trans (by simp [F', C.zero, C.last])⟩
  intro N N' m m' l side
  have i := h.invariant_of_mem m
  have i' := h.invariant_of_mem m'
  have q := i.subquotient_point_inf (x := Pi.single 0 u) (H := 1) (i := 0) (a := a) i' l
  have q' := i.isSubbundlePair_piece_pow (x := Pi.single 0 u) (H := 1) (i := 0) (a := a) i' l
  have below {N r} (m : N ∈ insert ⊤ (Set.range G)) (l : N ≤ G r) : ∃ s ≤ r, G s = N := by
    obtain rfl | ⟨s, rfl⟩ := m
    exacts [⟨r, le_rfl, top_unique l⟩, ⟨min s r, by simp, by simpa [h.mono.map_inf]⟩]
  rw [← i.h0_piece i' l]
  obtain o | o := side
  · simp only [F, F', inf_of_le_left o, inf_of_le_left (l.trans o), sub_self]
    obtain ⟨s, b, rfl⟩ := below m' o
    obtain ⟨t, c, rfl⟩ := below m l
    have := W.h0_sub_h1 q r
    simp only [i.ht_pencil, i'.ht_pencil, i.rk_pencil, i'.rk_pencil, Pi.single_eq_same] at this
    exact ⟨by linarith [W.h1_quot_le (W.isBundleQuotientAlong_bot q.1) q r, W.h1_eq_zero (W.isBundleQuotientAlong_bot q.2) (h.2 0 s).h1_eq b],
      fun _ => (W.h0_eq_zero q' (h.h0_piece flat c) (neg_le_neg b)).le⟩
  simp only [F, F', inf_of_le_right o, inf_of_le_right (o.trans l), sub_self]
  refine ⟨?_, fun p => by simpa [p, i.ht_piece i' l] using W.h0_le_ht q' (-r)⟩
  obtain rfl | ⟨s, rfl⟩ := m
  · rw [top_unique l, W.h0_self q.1]
  have e : G (max s r) = G s := by simpa [h.mono.map_sup]
  exact (W.h0_eq_zero q (e ▸ h.h0_low i' (e ▸ l)) (le_max_right s r)).le

theorem best (ref : Refines G 𝒢 𝒱) : Grading.Best 𝒢 𝒱 (Pi.single 0 u) fun _ _ => y.point 1 0 a pencil := by
  refine ⟨fun _ _ => y.fin_point, fun ε p => ?_⟩
  obtain ⟨s, big⟩ : ∃ s, y.eta 1 a ⊤ u - ε / 2 < y.eta 1 a (G s) u := by
    by_contra! l
    have c : Continuous fun G : K.Sub Unit => y.point 1 0 a pencil ⊓ G.pow _ := by fun_prop
    have := (W.fin_of_tendsto (x := fun _ => u) ((c.tendsto _).comp h.top) tendsto_const_nhds (.of_forall fun t => ⟨(h.1 t).fin_inf, (h.1 t).ht_pencil.trans_le (l t)⟩)).2
    rw [Invariant.top.ht_pencil] at this; linarith
  obtain ⟨r, ⟨l, -⟩, e⟩ := ref.dense (lt_add_one (max s 0))
  rw [max_lt_iff] at l
  refine ⟨r, e.mono fun m ⟨n, e⟩ => ?_⟩
  obtain ⟨x, z⟩ := h.sum_h0_le flat _ (ref.mem m) e
  have f := (h.2 0 r).top
  have := (𝒢 m).h0_sub_h1 (fun _ => W.isBundleQuotientAlong_bot f) r
  have o : (𝒢 m).ht (Pi.single 0 u) (fun _ => (⊥ : K.Sub (_root_.Fin 2))) = 0 := by simp [Grading.ht, W.ht_of_neutral ((𝒢 m).neutral_pow _)]
  rw [Grading.excess_const_bot, Point.rk_pencil_eq] at this
  have one := Invariant.top.ht_pencil (y := y) (x := Pi.single 0 u) (H := 1) (i := 0) (a := a)
  rw [pow_top, inf_top_eq, Pi.single_eq_same] at one
  linarith [z l.2.le, (𝒢 m).ht_const_le f, (h.1 s).eta_mono (H := 1) (a := a) (u := u) (h.1 r) (h.mono l.1.le), mul_le_of_le_one_right l.2.le (rk_le_one (G r))]

theorem split_graded [Complete K'] (flat' : W'.IsFlat) (ref : Refines G 𝒢 𝒱) {g : Graded 𝒢 𝒱 W'} {y' : FlatSheafReading σ W'} (ind : y.Induces g.gr.toLax y') {G'}
    (h' : y'.Peaks 1 a u G') : Split y'.Invariant G' := (h'.scale flat').split_of_span y'.closed_invariant fun s t l c max => by
  obtain ⟨r, l, e⟩ := ref.dense l
  have top := le_of_tendsto (g.tendsto_h0 Grading.best_bot (h.best flat ref) (fun _ _ => bot_le) r) (e.mono fun m ⟨n, e⟩ => (h.sum_h0_le flat _ (ref.mem m) e).1)
  rw [g.lim_bot, ← g.gr_apply, ← ind.pencil] at top
  have ht := g.ht_gr_le (h.2 0 r).fin
  have rank := (g.gr.rk_eq _).trans ((h.1 r).rk_pencil (H := 1) (i := 0) (a := a))
  have le := g.gr.inf_le (y.point 1 0 a pencil) ((G r).pow _)
  rw [← ind.pencil, Lax.map_pow] at le; rw [(h.1 r).ht_pencil, Pi.single_eq_same] at ht
  have f := g.fin_gr (h.2 0 r).fin
  have key s := excess_step_le₃ ⟨f, y'.fin_point, le.trans inf_le_left⟩ s r
  simp only [← (h'.2 0 _).eq, (W'.ev _).exc_apply_apply f (h'.2 0 _).fin, (W'.ev _).exc_apply_apply (h'.2 0 _).fin f, rank] at key
  have low := excess_eq_zero₂.1 ((nonpos_of_mul_nonpos_right ((key s).1.trans (by linarith)) (sub_pos.2 l.1)).antisymm (exc_nonneg ..))
  have high := excess_eq_zero₂.1 ((nonpos_of_mul_nonpos_right ((key t).2.trans (by linarith)) (sub_pos.2 l.2)).antisymm (exc_nonneg ..))
  have incl {Y} {N N' : K'.Sub Unit} (r : rk Y = rk N) (l : Y ≤ y'.point 1 0 a pencil ⊓ N.pow _) (l' : Y ≤ y'.point 1 0 a pencil ⊓ N'.pow _) : N ≤ N' :=
    have p := (y'.point 1 0 a).coords.pencil.rk_inf_le (N ⊓ N')
    inf_eq_left.1 (eq_of_le_of_rk_le inf_le_left (r.ge.trans ((rk_mono (by rw [pow_inf]; order)).trans (p.1.ge.trans (rk_mono p.2)))))
  let B m := {l | (𝒢 m).step (l + 1) ≤ G r}
  have same : ∀ᶠ m in 𝒱, ∀ l, (𝒢 m).piece l (Grading.splice B (fun _ _ => ⊤) (fun _ _ => ⊥) m l) = (𝒢 m).piece l (G r) := e.mono fun m ⟨n, e⟩ l => by
    by_cases b : (𝒢 m).step (l + 1) ≤ G r <;> simp [Grading.splice, Grading.piece, B, b]
    exact inf_le_of_left_le (e ▸ (𝒢 m).mono (not_lt.1 fun i => b (e ▸ (𝒢 m).mono i)))
  have i := g.isCompl_event B
  rw [show g.event B = g.gr (G r) from (g.lim_le (same.mono fun _ h l _ => (h l).le)).antisymm (g.lim_le (same.mono fun _ h l _ => (h l).ge))] at i
  exact i.sup_eq_top.ge.trans (sup_le_sup (incl (rank.trans (g.gr.rk_eq _).symm) le high)
    (max _ (ind.invariant_event _) (i.1.symm.mono_right (incl (h'.1 s).rk_pencil le_rfl (low.trans le)))))

end Peaks

theorem exists_gradings [Complete K] [FiniteDimensional ℝ E] [S.Growth] (y : FlatSheafReading Unit W) (flat : W.IsFlat) (u : E) : ∃ 𝒢 : ℕ → W.Grading,
    (∀ m l, y.Invariant ((𝒢 m).step l)) ∧ ∀ 𝒱 : Ultrafilter ℕ, ↑𝒱 ≤ (atTop : Filter ℕ) → ∀ (K' : Lin) [Ranked K'] [Complete K'] [Module k K'.M] [Linear k K']
      (W' : FlatSheaf k (_root_.Fin 2 → E) K') (g : Graded 𝒢 𝒱 W'), W'.IsFlat →
        ∃ (y' : FlatSheafReading Unit W') (η : _), y.Induces g.gr.toLax y' ∧ y'.Labelled u η ∧ y'.eta 1 1 ⊤ u = y.eta 1 1 ⊤ u := by
  obtain ⟨G, h⟩ := y.exists_peaks flat 1 1 u
  obtain ⟨𝒢, ref⟩ := h.exists_refines
  have inv m l := h.invariant_of_mem ((ref _ Nat.hyperfilter_le_atTop).mem m l)
  refine ⟨𝒢, inv, fun 𝒱 v K' _ _ _ _ W' g flat' => ?_⟩
  obtain ⟨y', ind⟩ := exists_graded g inv
  obtain ⟨η, lab⟩ := y'.exists_labelled flat' fun _ _ => h.split_graded flat flat' (ref 𝒱 v) ind
  refine ⟨y', η, ind, lab, ?_⟩
  have e m : (𝒢 m).ht (Pi.single 0 u) (fun _ => y.point 1 0 1 pencil) = y.eta 1 1 ⊤ u :=
    ((sum_congr rfl fun l _ => (inv m l).ht_piece (inv m _) ((𝒢 m).mono l.le_succ)).trans (sum_range_sub (fun l => y.eta 1 1 ((𝒢 m).step l) u) _)).trans
      (by simp [(𝒢 m).zero, (𝒢 m).last])
  have := g.tendsto_ht (h.best flat (ref 𝒱 v))
  simp only [e, tendsto_const_nhds_iff] at this
  rw [this, ← g.gr_apply, ← ind.pencil]; simpa using (Invariant.top.ht_pencil (y := y') (x := Pi.single 0 u) (i := 0)).symm

end FlatSheafReading
end GaussianFoundations.Points.Construction
