import Gln.GaussianModel.SteinbergForms.Canonical.Purity.Translates.SpreadFamilies
import Gln.GaussianModel.SteinbergForms.Canonical.CoveringMap.TranslateIdeal
import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.Lift

namespace SteinbergForms.Canonical.Folding.Based
open GaussianFoundations Maass RankTwoForms ValuedField Lin.Sub Finset Filling Filling.FilledFibreForms Cover.Flags
open SteinbergRankThree (Bop)
open Filling.Divisor (deg)

variable {K : Lin} [Tensor K] [ValuedField K] {ι α : Type} [Finite ι] [DecidableEq α] {S : Set Site} {U : α → Set Site} {t τ Θ ρ γ ε : ℝ}

theorem len_twist_lat {M : K.Mod ι} {V} (l : M ≤ sub V) (t) : len M (twist t (lat V)) = len M (ball t) := by rw [twist_lat, inf_comm, len_inf_of_le l]

theorem le_fib_inf {M N : K.Mod Unit} (a : Lies Sᶜ M) (b : Lies S N) : fib M ⊓ fib N ≤ fib (M ⊓ N) := by
  obtain ⟨A, sA, cA, a⟩ := Lies.exists_countable a
  obtain ⟨B, sB, cB, b⟩ := Lies.exists_countable b
  obtain ⟨X, A', c, -, d, o, l, e⟩ := exists_lift_fresh cA cB a (Lies.fib a) le_rfl
  obtain ⟨Z, B', -, -, d', o', l', e'⟩ := exists_lift_fresh cB (cA.union c) b (Lies.fib b) le_rfl
  have := red.map_inf_pow (On.indep o o' (by grind))
  simp only [pow_unit] at this
  rw [← e, ← e', ← this]
  exact red_le_fib ((lat_inf ..).trans_le (inf_le_inf l l'))

noncomputable def thresholdIntersectionSumVote {L : Lin} (M : L.Sub ι) (A : α → L.Sub ι) (s : Finset α) (b : ℕ) := (s.powerset.filter (#· < b)).sup fun Z => M ⊓ (s \ Z).inf A

theorem one_sub_rank_thresholdIntersectionSumVote_le {L : Lin} [Tensor L] {A : α → L.Sub Unit} (o : ∀ i, On (U i) (A i)) (d : Pairwise fun i j => Disjoint (U i) (U j)) (s b) :
    (1 - rk (thresholdIntersectionSumVote ⊤ A s b)) * 2 ^ b ≤ ∏ i ∈ s, (2 - rk (A i)) := by
  have zero (s : Finset α) : (1 - rk (thresholdIntersectionSumVote ⊤ A s 0)) * 2 ^ 0 ≤ ∏ i ∈ s, (2 - rk (A i)) :=
    le_trans (by simp) (prod_le_prod₀ (f := 1) (by simp) fun i _ => show (1 : ℝ) ≤ _ by linarith [rk_le_one (A i)])
  induction s using Finset.induction generalizing b with
  | empty =>
    obtain _ | b := b; exact zero _
    simp [show thresholdIntersectionSumVote ⊤ A ∅ (b + 1) = ⊤ from top_unique (le_sup_of_le (b := ∅) (by simp) (by simp))]
  | insert i s m ih =>
    obtain _ | b := b; exact zero _
    have x {X} (h : On (U i)ᶜ X) : rk (X ⊓ A i) = rk X * rk (A i) := have := o i; Indep.rk_inf (by sites)
    have y (Z) : On (U i)ᶜ (⊤ ⊓ (s \ Z).inf A) := Class.inf _ (Class.top _) (Class.finsetInf _ fun j k =>
      On.mono (o j) (d fun e => m (e ▸ (mem_sdiff.1 k).1) : Disjoint (U j) (U i)).subset_compl_right)
    have z (t : Finset _) := Class.finsetSup (s := t) _ fun Z _ => y Z
    have sup {X Z} (h : On (U i)ᶜ X) (k : On (U i)ᶜ Z) := x (Class.inf _ h k)
    have left : thresholdIntersectionSumVote ⊤ A s b ≤ thresholdIntersectionSumVote ⊤ A (insert i s) (b + 1) := Finset.sup_le fun Z k => by
      simp only [mem_filter, mem_powerset] at k
      exact le_sup_of_le (b := insert i Z) (mem_filter.2 ⟨mem_powerset.2 (insert_subset_insert _ k.1), by have := card_insert_le i Z; omega⟩)
        (inf_le_inf_left _ (inf_mono fun j => by simp; tauto))
    have distrib (t : Finset _) : (t.sup fun Z => ⊤ ⊓ (s \ Z).inf A) ⊓ A i = t.sup fun Z => ⊤ ⊓ (s \ Z).inf A ⊓ A i := by
      induction t using Finset.cons_induction with
      | empty => simp
      | cons Z t _ h =>
        rw [sup_cons, sup_cons, ← h]
        refine (eq_of_le_of_rk_le (sup_le (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _ le_sup_right)) ?_).symm
        rw [x (Class.sup _ (y Z) (z t)), eq_sub_of_add_eq (rk_sup_add_inf ..), eq_sub_of_add_eq (rk_sup_add_inf ..), ← inf_inf_distrib_right, x (y Z), x (z t), sup (y Z) (z t)]
        linarith
    have right : thresholdIntersectionSumVote ⊤ A s (b + 1) ⊓ A i ≤ thresholdIntersectionSumVote ⊤ A (insert i s) (b + 1) := (distrib _).trans_le <| Finset.sup_le fun Z k => by
      simp only [mem_filter, mem_powerset] at k
      refine le_sup_of_le (b := Z) (mem_filter.2 ⟨mem_powerset.2 (k.1.trans (subset_insert ..)), k.2⟩) (le_inf le_top ?_)
      rw [top_inf_eq, inf_comm, ← inf_insert]; exact inf_mono fun j => by simp; tauto
    have e := rk_sup_add_inf (thresholdIntersectionSumVote ⊤ A s (b + 1) ⊓ A i) (thresholdIntersectionSumVote ⊤ A s b)
    rw [inf_right_comm, x (X := thresholdIntersectionSumVote ..) (z _), sup (X := thresholdIntersectionSumVote ..) (Z := thresholdIntersectionSumVote ..) (z _) (z _)] at e
    have p := mul_le_mul_of_nonneg_left (ih (b + 1)) (rk_nonneg (A i))
    have q := mul_le_mul_of_nonneg_left (ih b) (sub_nonneg.2 (rk_le_one (A i)))
    grw [prod_insert m, ← rk_mono (sup_le right left), eq_sub_of_add_eq e, rk_mono (inf_le_right (a := thresholdIntersectionSumVote ⊤ A s (b + 1)))]
    exacts [by linear_combination p + 2 * q, rk_nonneg _]

theorem vote_lead_le_lead_vote {A : α → K.Mod Unit} (o : ∀ i, Lies (U i) (A i)) (d : Pairwise fun i j => Disjoint (U i) (U j)) (l : t ≤ τ) (s b) :
    thresholdIntersectionSumVote ⊤ (fun i => lead τ (A i)) s b ≤ lead τ (thresholdIntersectionSumVote (ball t) A s b) := Finset.sup_le fun Z m => by
  refine le_trans ?_ (lead_mono le_rfl (le_sup_of_le m le_rfl))
  induction s \ Z using Finset.cons_induction with
  | empty => simpa using lead_mono (le_refl τ) (ball_le_ball (K := K) (ι := Unit) l)
  | cons i s m ih =>
    grw [inf_cons, inf_cons, inf_comm (A i), inf_comm (lead τ (A i)), ← inf_assoc, ← inf_assoc, ih]
    have x := o i
    have y : Lies (U i)ᶜ (s.inf A) := Class.finsetInf _ fun j k => Lies.mono (o j) (d fun e => m (e ▸ k) : Disjoint (U j) (U i)).subset_compl_right
    rw [lead, lead, lead, Hom.map_inf _ _ (A i)]
    exact le_fib_inf (S := U i) (by sites) (by sites)

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {Y : Fibre n K} {D F : Filling.Divisor n}

theorem spread_of_mean [Fintype α] {f : α → Y.Pt → Bop K} {b : ℕ} (int : ∀ i, Y.gauss.Integral (F - D) (f i) ∧ Off Y.sites (f i)) (p : 0 ≤ Θ) (pγ : 0 ≤ γ)
    (few : b ≤ Fintype.card α * γ + 1) (long : Θ - ε ≤ Y.gauss.mean fun y =>
      len (thresholdIntersectionSumVote (ball (-Y.gauss.height F)) (fun i => (Bop.val (f i y)).act (ball (-Y.gauss.height D))) univ b ⊓ ball (-Y.gauss.height F)) (ball (Θ - Y.gauss.height F))) :
    Spread (Y.gauss.lattice F) Θ γ (rk (Y.frame F) * ε + Θ * |rk (Y.frame F) - rk (Y.frame D)|) fun i => (Y.act D F (f i)).act (Y.gauss.lattice D) := by
  have r (i) := Frames.List.Reads.act (v := Y.gauss.toList) (E := F) (.ball (-Y.gauss.height D)) (int i).1.mem (int i).2
  have acts (i) : Y.Acts D F (f i) := ⟨(int i).1.mem, (int i).2⟩
  have onto := Y.gauss.onto (D := F) le_rfl
  have inside : (Y.gauss.jet F F).act (Y.gauss.lattice F) ≤ sub (Y.gauss.jets F) := onto.trans_le (twist_le_sub.2 (lat_le_sub _))
  have same {M} (l : M ≤ (Y.gauss.jet F F).act (Y.gauss.lattice F)) : len M (twist Θ ((Y.gauss.jet F F).act (Y.gauss.lattice F))) = len M (ball (Θ - Y.gauss.height F)) := by
    rw [onto, twist_twist, len_twist_lat (l.trans inside), sub_eq_add_neg]
  let S (i) := (Y.gauss.onJets F (f i)).act (twist (-Y.gauss.height D) (lat (Y.gauss.jets F)))
  refine .pull (f := Y.gauss.jet F F) (S' := S) (.vote_spread_of_nearly_spanning_parts (s := univ.powerset.filter (#· < b)) (Z := id) (P := fun Z => (Y.gauss.jet F F).act (Y.gauss.lattice F) ⊓ (univ \ Z).inf S) pγ
    (fun Z m => ⟨inf_le_left, ?_, fun i h => inf_le_right.trans (inf_le (by simpa))⟩) ?_) (by simpa [disjoint_iff] using Y.gauss.frame_inf_ker F)
    (fun i => Y.gauss.act_le_lattice (int i).1 (int i).2) p fun i => ?_
  · exact le_of_add_le_add_right (few.trans' (by exact_mod_cast (mem_filter.1 m).2))
  · have le : thresholdIntersectionSumVote ((Y.gauss.jet F F).act (Y.gauss.lattice F)) S univ b ≤ _ := Finset.sup_le fun _ _ => inf_le_left
    have a := len_eq_of_le_left le _ ⟨Θ, le_rfl⟩
    have c := (Frames.List.Reads.finsetSup (v := Y.gauss) (fun Z => .inf (.ball (-Y.gauss.height F))
      (.finsetInf (M := S) (fun i => (inf_eq_right.2 (r i).le).symm ▸ r i) (univ \ Z))) (univ.powerset.filter (#· < b))).len_eq (-Y.gauss.height F) (Θ - Y.gauss.height F)
    simp only [← onto, ← inf_assoc, inf_eq_left.2 inside] at c
    rw [← thresholdIntersectionSumVote, inf_eq_left.2 (le.trans (by simp [onto, twist_lat]))] at c
    rw [same le, c, len_twist_self _ p (Y.gauss.jet_within _ le_rfl.within), onto] at a
    simp only [span_twist, span_lat, Frames.Vertex.rk_jets, thresholdIntersectionSumVote] at a long
    rw [onto]; nlinarith [rk_nonneg (Y.frame F)]
  have le : S i ≤ (Y.gauss.jet F F).act (Y.gauss.lattice F) := by
    rw [onto, twist_lat]
    exact le_inf (r i).le ((diag_le_ball ((Y.gauss.vanishes_iff_value (int i).1.mem (int i).2).1 (int i).1.vanishes) ((twist_lat ..).trans_le inf_le_right)).trans (ball_le_ball (by simp)))
  have sub : (Y.gauss.jet F F).act ((Y.act D F (f i)).act (Y.gauss.lattice D)) ≤ S i := (Y.gauss.act_jet (acts i) ..).trans_le (act_mono _ (Y.gauss.jet_le ..))
  have a := len_eq_of_le_left sub (twist Θ _) (le.trans_within ⟨Θ, le_rfl⟩)
  rw [same le, same (sub.trans le), ← Y.gauss.len_eq_jet _ (Y.gauss.act_within (acts i)), Y.gauss.len_twisted (acts i), ← Y.gauss.depth_eq_value (int i).1 (int i).2] at a
  have small : Y.gauss.depth (F - D) Θ (f i) ≤ Θ := (Y.gauss.length_le (by linarith) _).trans ((mul_le_of_le_one_right (by linarith) (Y.gauss.rank_le_one _)).trans_eq (by ring))
  rw [act_sup, act_twist]
  exact ⟨le, by linarith [Y.gauss.le_len_act (int i).1 (int i).2 Θ, mul_le_mul (le_abs_self (rk (Y.frame F) - rk (Y.frame D))) small (Y.gauss.length_nonneg ..) (abs_nonneg _)]⟩

theorem spread_narrow {l m : ℕ} {g : Fin (l + 1) → _} {u : Y.Pt → Bop K} {σ : Fin m × Fin (l + 1) → Equiv.Perm Site} (mix : Y.Mixes (ρ * ε) g) (mem : u ∈ Y.forms (F - D))
    (int : ∀ j, Y.gauss.Integral (F - D) (σ j • u ∘ g j.2) ∧ Off Y.sites (σ j • u ∘ g j.2)) (o : ∀ y, (u y).On S) (d : Pairwise fun i j => Disjoint (σ i '' S) (σ j '' S))
    (pρ : 0 < ρ) (pτ : 0 < τ) (le : τ ≤ Θ) (many : 1 ≤ ε * (ρ * m)) (long : (1 - ρ) * τ ≤ Y.gauss.depth (F - D) τ u) :
    Spread (Y.gauss.lattice F) Θ (6 * ρ) (rk (Y.frame F) * (τ + 2 * ε * Θ) + Θ * |rk (Y.frame F) - rk (Y.frame D)|)
      fun j => (Y.act D F (σ j • u ∘ g j.2)).act (Y.gauss.lattice D) := by
  have pε : 0 < ε := pos_of_mul_pos_left (one_pos.trans_le many) (by positivity)
  have le' := sub_nonneg.2 le
  refine spread_of_mean (b := ⌈m * (l + 1) * (6 * ρ)⌉₊) int (by linarith) (by positivity) (by simpa using (Nat.ceil_lt_add_one (by positivity)).le) ?_
  replace mix := mix _ u mem (-Y.gauss.height (F - D)) (τ - Y.gauss.height (F - D))
  rw [sub_neg_eq_add, sub_add_cancel, abs_of_pos pτ, mul_right_comm, ← div_le_iff₀' (by positivity), ← Frames.List.depth] at mix
  refine le_trans (b := Y.gauss.mean fun y => (Θ - τ) * (1 - (ε + |(∑ j, lenIn (-Y.gauss.height (F - D)) (τ - Y.gauss.height (F - D)) (u (g j y))) / (l + 1) -
    Y.gauss.depth (F - D) τ u| / (ρ * τ)))) (le_trans (b := (Θ - τ) * (1 - (ε + ε))) (by nlinarith) ?_) (Weight.mono _ fun y => ?_)
  · nth_grw 2 [← mix]; simp
  refine le_trans ?_ ((mul_rk_lead_le _ (s := τ - Y.gauss.height F) (by linarith)).trans (len_mono_left (inf_le_inf_left _ (ball_le_ball (by linarith))) _))
  rw [sub_sub_sub_cancel_right]
  refine mul_le_mul_of_nonneg_left (sub_le_comm.1 ?_) le'
  have lies (j) : Lies (σ j '' S) ((Bop.val ((σ j • u ∘ g j.2) y)).act (ball (-Y.gauss.height D))) :=
    Lies.act (lies_ball ..) (by simpa [Bop.val_perm, Class.HasMap] using On.image (o (g j.2 y)) (σ j))
  grw [← rk_mono (vote_lead_le_lead_vote lies d (by linarith) _ _)]
  have key := one_sub_rank_thresholdIntersectionSumVote_le (U := (σ · '' S)) (A := fun j => lead (τ - Y.gauss.height F) ((Bop.val ((σ j • u ∘ g j.2) y)).act (ball (-Y.gauss.height D))))
    (fun j => have := lies j; by sites) d univ ⌈m * (l + 1) * (6 * ρ)⌉₊
  replace key := key.trans <| prod_le_prod₀ (g := fun j => Real.exp (1 - lenIn (-Y.gauss.height (F - D)) (τ - Y.gauss.height (F - D)) (u (g j.2 y)) / τ))
    (fun j _ => sub_nonneg.2 ((rk_le_one _).trans one_le_two)) fun j _ => (Real.add_one_le_exp _).trans' <| by
      have := le_mul_rk_lead ((Bop.val ((σ j • u ∘ g j.2) y)).act (ball (-Y.gauss.height D))) (s := -Y.gauss.height F) (t := τ - Y.gauss.height F) (by linarith)
      rw [sub_add_eq_add_sub, one_add_one_eq_two, sub_le_sub_iff_left, div_le_iff₀' pτ, ← lenIn_smul (g := σ j)]
      refine le_of_eq_of_le ?_ (this.trans_eq (by ring))
      rw [act_ball, len_twist_inf_ball, lenIn, map_sub]; congr 2 <;> ring_nf
  rw [← Real.exp_sum, Fintype.sum_prod_type] at key
  simp only [sum_const, sum_sub_distrib, ← sum_div, card_univ, Fintype.card_fin, nsmul_eq_mul] at key
  obtain ⟨z, e⟩ : ∃ z, ∑ j, lenIn (-Y.gauss.height (F - D)) (τ - Y.gauss.height (F - D)) (u (g j y)) = z * (τ * (l + 1)) := ⟨_, (div_mul_cancel₀ _ (by positivity)).symm⟩
  rw [e] at key ⊢
  rw [← mul_assoc z, mul_div_cancel_right₀ _ (by positivity)]
  rw [mul_left_comm z, mul_div_cancel_left₀ _ pτ.ne'] at key
  generalize (thresholdIntersectionSumVote ⊤ _ (univ : Finset (Fin m × Fin (l + 1))) _ : K.Res.Sub Unit) = V at key ⊢
  obtain bad | good := le_total z (1 - 2 * ρ)
  · grw [← (one_le_div (by positivity)).2 (le_trans (by nlinarith) (neg_le_abs (z * τ - _)))]; linarith [rk_nonneg V]
  refine le_add_of_le_of_nonneg (le_of_mul_le_mul_right (key.trans ?_) (by positivity)) (by positivity)
  grw [← Real.exp_log two_pos, ← Real.exp_nat_mul, ← (show 1 / 2 ≤ Real.log 2 by linarith [Real.one_sub_inv_le_log_of_pos two_pos]), ← Nat.le_ceil]
  replace many := many.trans (mul_le_mul_of_nonneg_left ((lt_add_one _).le.trans (Real.add_one_le_exp _)) pε.le)
  refine (le_mul_of_one_le_left (Real.exp_nonneg _) many).trans ?_
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) pε.le
  push_cast; linarith [mul_le_mul_of_nonneg_left good (show 0 ≤ m * (l + 1 : ℝ) by positivity), show 0 ≤ ρ * m * l by positivity]

end SteinbergForms.Canonical.Folding.Based
