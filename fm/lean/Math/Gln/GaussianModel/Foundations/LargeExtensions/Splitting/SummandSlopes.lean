import Gln.GaussianModel.Foundations.LargeExtensions.Splitting.NearbyTilts
import Gln.GaussianModel.Foundations.LargeExtensions.Splitting.FreeObjectsToBundles

namespace GaussianFoundations.Splitting
open Lin.Sub Roots Topology MeasureTheory Set
open Filter hiding map comap
variable {L : Lin} [World L] {ι κ α : Type} [Finite ι] [Finite κ] {S : Set Site}

namespace C4
variable (h : C4 L) {t : Tilt (L.Sub ι)} {t' : Tilt (L.Sub κ)} (D : ι → L.Div) (E : κ → L.Div) (o : t.All (On S).Mem) (o' : t'.All (On Sᶜ).Mem)
include h o o'

theorem tens_le_step (x y) : (t.step D x).tens (t'.step E y) ≤ (t.tens t').step (fun p => D p.1 + E p.2) (x + y) :=
  have k := h D E o o' (On _).bot (o.on_step D x) (On _).bot (o'.on_step E y) (isSubbundlePair_bot (t.bundle_tilt_step D x)) (isSubbundlePair_bot (t'.bundle_tilt_step E y))
  (k.ge (HarderNarasimhanLattice.ge_step _ whole x) (HarderNarasimhanLattice.ge_step _ whole y)).le_step whole k.pair (by simp) le_top

theorem le_share {C : L.Sub (ι × κ)} {q : ℝ} (q0 : 0 ≤ q)
    (H : ∀ x y, rk ((t.step D x).tens (t'.step E y) ⊓ C) = q * (rk (t.step D x) * rk (t'.step E y))) (r) :
    q * rk ((t.tens t').step (fun p => D p.1 + E p.2) r) ≤ rk ((t.tens t').step (fun p => D p.1 + E p.2) r ⊓ C) := by
  set Z := (t.tens t').step fun p => D p.1 + E p.2
  suffices ∀ r' < r, q * rk (Z r) ≤ rk (Z r' ⊓ C) by
    refine le_of_add_le_add_right (ge_of_tendsto (((t.tens t').tendsto_rk_step (fun p => D p.1 + E p.2) r).const_add _)
      (eventually_nhdsWithin_of_forall fun r' l => ?_))
    linarith [this r' l, rk_le_rk_add_excess (Z r' ⊓ C) (Z r ⊓ C), excess_inf_right_le (Z r') (Z r) C, excess_of_ge₂ (show Z r ≤ Z r' from Tilt.step_anti _ _ l.le)]
  intro r' l
  have p := sub_pos.2 l
  let A (x : ℝ) (n : ℕ) := {p : ℝ × ℝ | r ≤ p.1 + p.2 ∧ x ≤ p.1 ∧ p.1 < x + n * (r - r')}
  have stair n x : q * ((t.law D).prod (t'.law E)).real (A x n) ≤ rk (Z r' ⊓ C ⊓ (t.step D x).left κ) := by
    induction n generalizing x with
    | zero => simp [show A x 0 = ∅ by ext; simp [A]]
    | succ n ih =>
      have le := le_add_of_nonneg_right (a := x) p.le
      have m := (measureReal_mono (μ := (t.law D).prod (t'.law E)) (show A x (n + 1) ⊆ Ico x (x + (r - r')) ×ˢ Ici (r' - x) ∪ A (x + (r - r')) n by
        simp only [A, Nat.cast_succ]; grind)).trans (measureReal_union_le ..)
      rw [measureReal_prod_prod, HarderNarasimhanLattice.law_Ico _ whole le, t'.law_Ici] at m
      have z : _ ≤ Z r' := add_sub_cancel x r' ▸ h.tens_le_step D E o o' x (r' - x)
      have s := left_mono (κ := κ) (t.step_anti D le)
      have k : rk (Z r' ⊓ C ⊓ (t.step D (x + (r - r'))).left κ) + rk ((t.step D x).tens (t'.step E (r' - x)) ⊓ C) ≤
          rk (Z r' ⊓ C ⊓ (t.step D x).left κ) + rk ((t.step D (x + (r - r'))).tens (t'.step E (r' - x)) ⊓ C) := by
        rw [← rk_sup_add_inf]; unfold tens at z ⊢
        refine add_le_add (rk_mono ?_) (rk_mono ?_) <;> clear * - z s <;> order
      rw [H, H] at k
      linear_combination q * m + k + ih (x + (r - r'))
  rw [← Tilt.law_Ici, Tilt.law, (h.free.adds D E o o').law_eq, Measure.conv, map_measureReal_apply (by fun_prop) measurableSet_Ici]
  refine le_of_tendsto' (((ENNReal.tendsto_toReal (by simp)).comp (tendsto_measure_of_tendsto_indicator_of_isFiniteMeasure atTop _
    (As := fun n : ℕ => A (-(n * (r - r'))) (n + n)) (fun _ => by simp only [A]; measurability) fun x => ?_)).const_mul q)
      fun n => (stair _ _).trans (rk_mono inf_le_left)
  filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const p).eventually_gt_atTop |x.1|] with n k
  simp only [A, Nat.cast_add]; grind

theorem rk_part_step {c : Cut L} (H : ∀ x y, c.Even ((t.step D x).tens (t'.step E y))) (r) :
    rk (c.part ((t.tens t').step (fun p => D p.1 + E p.2) r)) = rk c.E * rk ((t.tens t').step (fun p => D p.1 + E p.2) r) := by
  have e x y := rk_tens ⟨S, o.on_step D x, o'.on_step E y⟩
  have a := h.le_share D E o o' (rk_nonneg c.E) (fun x y => e x y ▸ (H x y).rk_eq) r
  have b := h.le_share D E o o' (rk_nonneg c.symm.E) (fun x y => e x y ▸ (H x y).symm.rk_eq) r
  generalize (t.tens t').step _ r = Z at *
  have := (c.rk_sup (X := Z) (Y := Z)).ge.trans (rk_mono (sup_le inf_le_left inf_le_left))
  rw [c.rk_symm] at b; unfold Cut.part at *; linarith

end C4

structure Tilt.Shared (t : Tilt (L.Sub ι)) (D : ι → L.Div) (c : Cut L) : Prop where
  splits : t.All c.Splits
  rk_eq (s) : rk (c.part (t.step D s)) = rk c.E * rk (t.step D s)

theorem Tilt.law_eq_of_summands {t : Tilt α} {f g : α → L.Sub ι} {D} (H : ∀ ε > 0, ∃ c : Cut L, 0 < rk c.E ∧ (t.map f).Shared D c ∧ (t.map g).Shared D c ∧
    t.All fun Z => dist (c.part (f Z)) (c.part (g Z)) ≤ ε * rk c.E) : (t.map f).law D = (t.map g).law D := by
  refine Measure.ext_of_Ici _ _ fun s => (measureReal_eq_measureReal_iff (by simp) (by simp)).1 ?_
  have k s' (l : s' < s) ε (e : 0 < ε) :
      rk ((t.map f).step D s) ≤ rk ((t.map g).step D s') + ε ∧ rk ((t.map g).step D s) ≤ rk ((t.map f).step D s') + ε := by
    have l := sub_pos.2 l
    obtain ⟨δ, p, q⟩ := exists_pos_mul_lt (mul_pos l e) (2 * t.weight)
    obtain ⟨c, p, a, b, d⟩ := H δ p
    have k {f g} (a : (t.map f).Shared D c) (b : (t.map g).Shared D c) (d : t.All fun Z => dist (c.part (f Z)) (c.part (g Z)) ≤ δ * rk c.E) :
        rk ((t.map f).step D s) ≤ rk ((t.map g).step D s') + ε := le_of_mul_le_mul_left (by
      linear_combination excess_part_step_le D a.1 b.1 d s s' + rk c.E * q.le +
        (s - s') * (rk_le_rk_add_excess (c.part ((t.map f).step D s)) (c.part ((t.map g).step D s')) + (b.2 s' - a.2 s))) (mul_pos l p)
    exact ⟨k a b d, k b a (d.imp fun _ => (dist_comm ..).trans_le)⟩
  rw [law_Ici, law_Ici]
  apply le_antisymm <;> refine ge_of_tendsto (tendsto_rk_step ..) (eventually_nhdsWithin_of_forall fun s' l => le_of_forall_pos_le_add fun ε e => ?_)
  exacts [(k s' l ε e).1, (k s' l ε e).2]

end GaussianFoundations.Splitting
