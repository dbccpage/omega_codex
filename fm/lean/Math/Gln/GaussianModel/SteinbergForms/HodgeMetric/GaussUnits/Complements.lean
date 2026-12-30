import Gln.GaussianModel.SteinbergForms.HodgeMetric.GaussUnits.SpanningForms

noncomputable section

namespace SteinbergForms.Atom

open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Filling Lin.Sub HodgeMetricFramesVote FilledFibreForms
open SteinbergRankThree (Bop)
open SteinbergRankThree.Bop (Deep)
open Tame (wt)

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {a b : Y.Pt → Bop K} {ε θ s t w : ℝ} {J : Type} [Fintype J]

theorem const_ring (c : Bop K) : (fun _ => c) ∈ Y.ring := ⟨0, Y.const_mem c⟩

theorem rk_preimage_eq (f : K.Map Unit Unit) (X) : rk (f.preimage X) = rk X + (1 - rk (f.range ⊔ X)) := by
  have := FilledFibreForms.excess_preimage₄ f ⊤ X
  simp only [exc, top_sup_eq] at this; simp at this; linarith

theorem exists_complement (h : a ∈ Y.ring) (e : 0 < ε) : ∃ b ∈ Y.ring, ∃ d ∈ defects Y, Y.gauss.mean d ≤ ε ∧
    (∀ᶠ y in Y.large, (a y).rank + (b y).rank ≤ 1 + d y) ∧ 1 - ε ≤ Y.gauss.mean fun y => rk (rg (a y) ⊔ rg (b y)) := by
  have ker := definable_preimage h .bot
  have ap {A : Y.Pt → K.Sub Unit} (h : Definable A) (f : Mat (Unit ⊕ Unit) Unit) : Approx Y {Y.gauss.mean} fun y => (Lin.Map.ofMat f).preimage (A y) := by
    simpa only [ev_mat] using (Approx.of_definable (𝓕 := {Y.gauss.mean}) (A := A) (by intro; convert h)).preimage
      (g := .of fun k i _ => (f.row k i : Bop K)) fun _ _ => Y.const_mem _
  obtain ⟨c, g, eq, small⟩ := Approx.general (Set.mem_singleton _) ((ap (definable_range h) .fst).inf (ap ker .snd)) (half_pos e)
  let N (y) := (Bop.val (a y)).preimage ⊥
  let P (y) := (Bop.val (c (.inl ()))).preimage (rg (a y))
  let Q (y) := (Bop.val (c (.inr ()))).preimage (N y)
  have rN (y) : rk (N y) = 1 - rk (rg (a y)) := by rw [rk_preimage_eq]; simp
  replace small : (Y.gauss.mean fun y => rk (P y ⊓ Q y)) ≤ ε / 2 := by
    refine le_of_eq_of_le (Weight.congr _ fun y => ?_) small
    rw [ite_eq_left, ← congrFun eq y]
    · congr 1; ext x; simp [P, Q, N]
    rw [show _ ⊓ _ = (rg (a y)).prod (N y) by simp [Lin.Sub.prod, N]]; simp [exc, rN]; norm_num
  obtain ⟨b, r, le, big⟩ := exists_inner (definable_preimage (const_ring (c (.inr ()))) ker) (half_pos e)
  obtain ⟨d, m, low, mean⟩ := exists_corank ((definable_range (const_ring (c (.inr ())))).sup ker) (half_pos e)
  have rP (y) : rk (rg (a y)) ≤ rk (P y) := by rw [rk_preimage_eq]; simp [rk_le_one]
  have rQ (y) : rk (Q y) = _ := rk_preimage_eq ..
  refine ⟨_, mul_mem (const_ring (c (.inl ()))) r, d, m, mean.trans (le_of_le_of_eq (add_le_add (.trans (Weight.mono _ fun y => ?_) small) le_rfl) (add_halves ε)), ?_, ?_⟩
  · have := rk_sup_add_inf (P y) (Q y); have := rk_le_one (P y ⊔ Q y)
    linarith [rP y, rQ y, rN y]
  · filter_upwards [le, low] with y le low
    grw [Pi.mul_apply, Bop.rank_mul_le_right]; simp only [Bop.rank]; linarith [rk_mono le, rQ y, rN y]
  have := Y.gauss.mean.const_le (c := 1) (f := fun y => rk (rg (a y) ⊔ rg (c (.inl ()) * b y)) + rk (P y ⊓ Q y) + exc (Q y) (rg (b y))) fun y => by
    have x : exc (rg (b y)) (P y) = exc (rg (c (.inl ()) * b y)) (rg (a y)) := by rw [FilledFibreForms.excess_preimage₄, rg, Lin.Map.range, ← Lin.Map.image_comp]; rfl
    have z := excess_triangle₄ (Q y) (rg (b y)) (P y)
    have := rk_le_one (rg (c (.inr ())) ⊔ N y)
    rw [x, excess_eq_rank_sub_rank_inf₂ (Q y) (P y), inf_comm] at z; nth_rw 2 [exc] at z; rw [sup_comm] at z; linarith [rQ y, rN y]
  simp only [Weight.map_add] at this; simp only [Pi.mul_apply]; linarith

theorem exists_tight (h : Y.gauss.Integral (wt n w) a) (q : 0 ≤ θ) (e : 0 < ε) : ∃ t > 0, ∃ w b, Y.gauss.Integral (wt n w) b ∧
    (∀ᶠ y in Y.large, Flat y → twist t (b y).lattice ≤ (a y).lattice) ∧ θ * Y.gauss.rank a ≤ Y.gauss.length 0 θ b + ε := by
  obtain ⟨t, p, big⟩ := ((eventually_gt_atTop 0).and (((Y.gauss.tendsto_length h.1 0).const_mul θ).eventually_const_le (sub_lt_self _ (half_pos e)))).exists
  obtain ⟨w, b, i, l, k⟩ := exists_saturated h p q (half_pos e)
  exact ⟨t, p, w, b, i, l, by linear_combination big + k⟩

theorem len_le_of_twist {M N : K.Mod Unit} (l : twist t M ≤ N) (p : 0 ≤ t) (θ) (w : N ≲ ball 0) : len M (ball θ) ≤ len N (ball θ) + t := by
  have := len_le_mul_card p l; have : M ≲ N := ⟨t, l⟩
  have := len_triangle M N (ball θ); simp at *; linarith

theorem exists_fill (h : Y.gauss.Integral (wt n w) a) (p : 0 < θ) (e : 0 < ε) : ∃ v ∈ integralFormColengthConeCost Y, ∃ d ∈ defects Y, Y.gauss.mean (v θ) ≤ θ * ε ∧ Y.gauss.mean d ≤ ε ∧
    ∃ t, ∀ᶠ x in Y.large, Flat x → ∀ Θ ≥ 0, len (lat (rg (a x))) ((a x).lattice ⊔ ball Θ) ≤ Θ * d x + v Θ x + t := by
  obtain ⟨b', r, d, m, small, le, big⟩ := exists_complement ⟨_, h.1⟩ (show 0 < ε / 3 by positivity)
  obtain ⟨s, l, b, i, eq⟩ := ((eventually_ge_atTop w).and (eventually_standard r)).exists
  obtain ⟨c, j, sub, full⟩ := exists_single (f := (cond · a b)) (Bool.rec i.1 (widen h l).1) (show 0 < ε / 3 by positivity)
  obtain ⟨t, pos, _, f, k, tight, long⟩ := exists_tight j p.le (show 0 < θ * (ε / 3) by positivity)
  simp only [Fintype.univ_bool, Finset.sup_insert, Finset.sup_singleton, cond] at sub full
  refine ⟨_, Submodule.subset_span ⟨f, ⟨⟨_, k.1⟩, (ae_deep k).mono fun _ => Bop.deep_zero_iff.1⟩, rfl⟩, d, m, ?_, by linarith, t, ?_⟩
  · have := Y.gauss.mean.mono_ae (f := fun y => rk (rg (a y) ⊔ rg (b' y))) (g := fun y => (c y).rank + exc (rg (a y) ⊔ rg (b y)) (rg (c y)))
      (Y.gauss.ae_le (eq.mono fun y e => e ▸ rk_le_rk_add_excess ..))
    rw [Weight.map_add] at this
    have : 1 - 2 * (ε / 3) ≤ Y.gauss.rank c := by unfold Frames.List.rank; linarith
    simp only [cost, Weight.map_sub, Weight.const, Weight.IsMean.mass_eq]; unfold Frames.List.length at long; nlinarith
  filter_upwards [le, eq, tight, deep_of_flat h.vanishes, deep_of_flat i.vanishes, deep_of_flat k.vanishes] with x le eq tight h i k flat Θ o
  have := (a x).lattice_within; have := (b x).lattice_within
  have u := len_le_of_twist ((tight flat).trans (sub x)) pos.le Θ (by within)
  have v := len_eq_of_le_left (le_lat_span (Bop.deep_iff.1 (h flat))) (ball Θ)
  grw [len_sup_le (a x).lattice (b x).lattice (ball Θ), len_ball_le (Bop.deep_iff.1 (i flat)) o] at u
  rw [len_lat_ball _ o] at v; simp only [Bop.span_lattice] at u v
  simp only [cost, lenIn_deep (k flat), Bop.len]; rw [Bop.rank, Bop.rank, ← rg, ← rg, ← eq] at le; nlinarith

theorem exists_defects {f : J → Y.Pt → Bop K} (h : ∀ j, f j ∈ Y.ring) (k : b ∈ Y.ring) (e : 0 < ε) : ∃ d ∈ defects Y,
    (∀ᶠ y in Y.large, ∀ j, exc (rg (f j y)) (rg (b y)) ≤ d y) ∧
      Y.gauss.mean d ≤ (Y.gauss.mean fun y => exc (Finset.univ.sup fun j => rg (f j y)) (rg (b y))) + ε := by
  obtain ⟨δ, p, small⟩ := exists_pos_mul_lt e (2 * Fintype.card J + 1)
  obtain ⟨a, i, l, big⟩ := exists_single (Y.exists_divisor h).choose_spec.2 p
  obtain ⟨d, m, le, mean⟩ := exists_defect ⟨_, i.1⟩ k p
  choose c x y z using fun j => exists_defect (h j) ⟨_, i.1⟩ p
  refine ⟨fun y => ∑ j, c j y + d y, by simpa [Finset.sum_fn] using! add_mem (sum_mem fun j (_ : j ∈ Finset.univ) => x j) m, ?_, ?_⟩
  · filter_upwards [le, eventually_all.2 y] with y le k j
    exact (excess_triangle₄ _ (rg (a y)) _).trans (add_le_add ((k j).trans (Finset.single_le_sum (fun j _ => (bdd_and_nonneg_of_mem_defects (x j)).2 y) (Finset.mem_univ j))) le)
  have := fun j => (bdd_and_nonneg_of_mem_defects (x j)).1; have := (bdd_and_nonneg_of_mem_defects m).1
  replace z (j) : Y.gauss.mean (c j) ≤ δ + δ := (z j).trans (add_le_add (.trans (Weight.mono _ fun y => by
    gcongr; exact Finset.le_sup_of_le (Finset.mem_univ j) le_rfl) big) le_rfl)
  have := Y.gauss.mean.mono (f := fun y => exc (rg (a y)) (rg (b y))) (g := fun y => exc (Finset.univ.sup fun j => rg (f j y)) (rg (b y)))
    fun y => by gcongr; exact operatorRange_le_sup_of_lattice_le (l y)
  grw [Weight.map_add, Weight.map_sum, Finset.sum_le_sum fun j _ => z j]; simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; linarith

end SteinbergForms.Atom
