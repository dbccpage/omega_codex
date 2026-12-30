import Gln.GaussianModel.SteinbergForms.HodgeMetric.Lengths.VarietyAxioms
import Gln.GaussianModel.SteinbergForms.HodgeMetric.Lengths.Jets
import Gln.GaussianModel.SteinbergForms.Crossing.Sections.FrameFarNumber
import Gln.GaussianModel.SteinbergForms.Crossing.Stokes.ModuleCopies
import Gln.GaussianModel.SteinbergForms.Crossing.Gauge.MeanOfNumbers

noncomputable section
namespace SteinbergForms.Cover
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Topology Filling Lin.Sub Lengths HodgeMetricFramesVote
open SteinbergRankThree (Bop)
open Filling.Divisor (std deg)
open Maass.Reduction.ValuationRanks.Valuations (diag diag_apply diag_mem)
open Lin.Map (mem_image image_le_iff)
variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {D E : Filling.Divisor n} {A A' : Y.Pt → K.Sub Unit}
  {B B' : K.Sub Unit} {U : Set Site} {a : Y.Pt → Bop K} {ε δ : ℝ}

omit [n.AtLeastTwo] in
theorem _root_.SteinbergForms.Filling.Forms.exists_fixing (Y : Filling.Forms n K) {α : Type} [Countable α] {a : α → _} {S : Set Site} (m : ∀ j, a j ∈ Y.ring) (u : U.Countable)
    (c : S.Countable) (d : Disjoint U S) : ∃ g : Equiv.Perm Site, (∀ s ∈ U, g s = s) ∧ ∀ j, Off S (g • a j) := by
  obtain ⟨T, t, oT⟩ := Y.exists_sites m
  obtain ⟨g, fix, off⟩ := exists_copy u (t.mono (Set.sdiff_subset (t := U))) c Set.disjoint_sdiff_right
  refine ⟨g, fix, fun j y => On.mono (show Bop.On (g '' T) (g • a j y) by simpa [Bop.On, Bop.val_perm] using On.image (oT j y) g) ?_⟩
  rintro _ ⟨x, m, rfl⟩
  by_cases l : x ∈ U
  · rw [fix x l]; exact d.notMem_of_mem_left l
  · exact off.notMem_of_mem_right ⟨x, ⟨m, l⟩, rfl⟩

theorem rank_le_of_depth (h : Y.gauss.Integral D a) (o : Off Y.sites a) {r} (l : ∀ k : ℕ, Y.gauss.depth D (k + 1) a ≤ (k + 1) * r) : Y.gauss.rank a ≤ r := by
  have b : twist (Y.gauss.height D) (Y.gauss.value a).lattice ≤ ball 0 := by grw [(Y.gauss.vanishes_iff_value h.mem o).1 h.vanishes]; simp
  refine le_of_eq_of_le ((Y.gauss.rank_value h.mem o).symm.trans ?_) (le_of_tendsto' ((tendsto_rkMod_atTop (twist (Y.gauss.height D) (Y.gauss.value a).lattice)).comp
    (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := 1)))) fun k => ?_)
  · simp [Bop.rank, Bop.lattice, Lin.Map.range]
  · rw [Function.comp_apply, rkMod, inf_of_le_left b, div_le_iff₀' (by positivity)]
    refine le_of_eq_of_le ?_ (l k)
    rw [Y.gauss.depth_eq_value h o, ← len_twist (Y.gauss.height D) (Y.gauss.value a).lattice (ball (k + 1 - _))]; simp

namespace Lengths.Reads
variable (r : Reads Y A B)
include r

theorem sections_mono (s : Reads Y A' B') (l : ∀ y, A y ≤ A' y) : sections Y D A ≤ sections Y D A' := by
  rw [sections, sections, r.value_eq, s.value_eq]
  exact inf_le_inf_left _ (iInf_mono fun _ => Lin.Map.preimage_mono _ fun _ m => mem_pow.2 fun _ => r.mono s l (mem_pow.1 m _))

theorem sections_preimage (p : Y.Acts D E a) : sections Y D (fun y => (Bop.val (a y)).preimage (A y)) = Y.frame D ⊓ (Y.act D E a).preimage (sections Y E A) := by
  refine eq_of_forall_le_iff fun X => ?_
  simp only [sections, (SteinbergForms.Sections.reads_form ⟨⟨_, p.mem⟩, p.off⟩ r).2.value_eq, r.value_eq, le_inf_iff, ← image_le_iff, le_iInf_iff, p.image_le, true_and,
    ← SteinbergForms.Sections.preimage_pow, Fibre.Valued.jet_image p]

theorem rk_sections_le : rk (sections Y D A) ≤ rk (Y.frame D) * Y.gauss.mean fun y => rk (A y) := by
  rw [← r.rk_eq, ← r.rk_jets, ← Y.gauss.rk_jet (X := sections Y D A) inf_le_left]
  have : (Y.gauss.jet D D).image (sections Y D A) ≤ B.pow _ := image_le_iff.2 (inf_le_right.trans (r.value_eq ▸ iInf_le _ D))
  exact le_of_eq_of_le (by simp) (rk_mono (a := ((Y.gauss.jet D D).image (sections Y D A)).right Unit) fun x m =>
    mem_tens.2 ⟨mem_pow.1 (this (mem_right.1 m ())), fun i => Lin.Map.image_mono _ le_top (mem_right.1 m i)⟩)

theorem exists_general (u : U.Countable) (o : ∀ y, On U (A y)) {α : Type} [Finite α] {c : α → Y.Pt → Bop K} {F : α → _}
    (h : ∀ i, Y.gauss.Integral (F i - D) (c i) ∧ Off Y.sites (c i)) : ∃ s ∈ Y.forms D, ∀ i,
      rk ((Y.act D (F i) (c i)).image (sections Y D A)) ≤ rk (Y.frame (F i)) * Y.gauss.rank (c i * s) ∧
      Y.gauss.rank (c i * s) ≤ Y.gauss.mean fun y => rk ((Bop.val (c i y)).image (A y)) := by
  obtain ⟨X, eq⟩ := FilledFibreForms.exists_act_ball (M := Y.gauss.lattice D ⊓ sub (sections Y D A)) (inf_le_left.trans_within (Y.gauss.bounded D))
  obtain ⟨T, t, oT⟩ := Y.exists_sites (a := c) fun i => ⟨_, (h i).1.mem⟩
  have p (i) : Y.Acts D (F i) (c i) := ⟨(h i).1.mem, (h i).2⟩
  have reads (i) := (SteinbergForms.Sections.reads_form ⟨⟨_, (p i).mem⟩, (p i).off⟩ r).1
  have le (i) : ((Y.act D (F i) (c i)).comp X).act (ball 0) ≤ Y.gauss.lattice (F i) := by grw [act_comp, eq, inf_le_left, Y.gauss.act_le_lattice (h i).1 (h i).2]
  have span (i) : span (((Y.act D (F i) (c i)).comp X).act (ball 0)) = (Y.act D (F i) (c i)).image (sections Y D A) := by
    rw [act_comp, span_act, eq, Hom.map_inf, Y.gauss.span_lattice, span_sub, sections, inf_left_idem]
  let ρ (i) := Y.gauss.mean fun y => rk ((Bop.val (c i y)).image (A y))
  obtain ⟨s, hs, k⟩ := Y.gauss.exists_of_near (J := Unit) (A := α × ℕ) (D := fun _ => D) 0 (c := fun i _ => c i.1) (f := fun _ => 0) (fun i => -Y.gauss.height (F i.1))
    (fun i => i.2 + 1 - Y.gauss.height (F i.1)) (fun i d => max (len (((Y.act D (F i.1) (c i.1)).comp X).act (ball 0)) (twist (i.2 + 1) (Y.gauss.lattice _)) -
      rk (Y.frame (F i.1)) * d) (d - (i.2 + 1) * ρ i.1)) Y.countable (fun i _ => ⟨_, (h _).1.1⟩) (fun _ => zero_mem _) (by fun_prop) fun w δ d => by
      obtain ⟨z, pz, wide⟩ := ((eventually_gt_atTop 0).and ((eventually_all_finset w).2 fun i _ =>
        (((Filling.Divisor.ample_std (n := n)).tendsto_volume (F i.1)).mul_const ((i.2 + 1) * ρ i.1)).eventually_le_const (u := (i.2 + 1) * ρ i.1 + δ / 2) (by simpa))).exists
      have ample := (Filling.Divisor.ample_std (n := n)).smul pz
      generalize z • std n 1 = E at wide ample
      have pos := Y.rk_frame_pos ample
      obtain ⟨s, hs, k⟩ := Y.sections (J := Unit) (A := w) (F := (F ·.1.1)) (E := fun _ => E) (X := fun _ => X) (c := fun i _ => c i.1.1) (θ := (·.1.2 + 1))
        (lt_min d (mul_pos pos (half_pos d))) (fun _ => by positivity) (u.union t) (fun _ => eq.trans_le inf_le_left) fun _ _ => h _
      refine ⟨0, 1, s, by simpa using d.le, by simp [Frames.List.Integral.one], by simpa using hs, by simp [Y.gauss.depth_one, d.le], fun i m => ?_⟩
      replace k := k ⟨i, m⟩
      simp only [zero_mul, sub_zero, Fintype.sum_unique] at k ⊢
      refine max_le (sub_le_iff_le_add'.2 (k.1.trans (by grw [min_le_left]; rfl))) (le_of_mul_le_mul_left ?_ pos)
      have hull := k.2 (Y.gauss.lattice _ ⊓ sub (sections Y _ fun y => (Bop.val (c i.1 y)).image (A y))) inf_le_left fun b int off => le_inf
        (by grw [le, Y.gauss.act_le_lattice (by simpa) off.left]) <| span_le_iff.1 <| by
          rw [span_act, span]
          refine (Lin.Map.image_mono _ (image_le_iff.2 ((r.sections_mono (SteinbergForms.Sections.reads_form ⟨⟨_, (p i.1).mem⟩, (p i.1).off⟩ (reads i.1)).2 fun _ => image_le_iff.1 le_rfl).trans
            (((reads i.1).sections_preimage (p i.1)).trans_le inf_le_right)))).trans ((reads i.1).act_sections (.of_mem int.mem off.left) fun y => ?_)
          exact (On.indep_compl (Class.HasMap.image (On.inr (oT _ y)) (On.inl (o y))) (off.right y)).symm
      grw [FilledFibreForms.length_le_excess (A := ⊥) (θ := i.2 + 1) (by positivity) (twist_le_twist le_rfl inf_le_left) (by simp), excess_bot₂, rk_mono (span_le_iff.2 inf_le_right),
        (reads i.1).rk_sections_le, min_le_right] at hull
      have := wide i m
      rw [div_mul_eq_mul_div, div_le_iff₀ ample.volume_pos] at this
      have pu := Y.unit_pos
      simp only [Y.rk_frame, Frames.List.depth] at hull ⊢; linear_combination hull + Y.unit * this
  simp only [sub_zero, max_le_iff, sub_nonpos, Fintype.sum_unique] at k
  refine ⟨s default, (hs _).1.mem, fun i => ⟨?_, ?_⟩⟩; swap
  · have int : Y.gauss.Integral (F i) (c i * s default) := (h i).1.mul (hs _).1 (sub_add_cancel ..)
    exact rank_le_of_depth int ((h i).2.mul (hs _).2) fun j => (k (i, j)).2
  rw [← span]
  exact le_of_tendsto' ((Y.gauss.tendsto_len_div (le i).within).comp (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := 1)))) fun j =>
    (div_le_iff₀ (by positivity)).2 ((k (i, j)).1.trans ((mul_le_mul_of_nonneg_left (Y.gauss.length_le (by simp; positivity) _) (rk_nonneg _)).trans_eq (by ring)))

set_option maxHeartbeats 600000 in
theorem spanned (u : U.Countable) (o : ∀ y, On U (A y)) (ample : D.Ample) (many : rk (Y.frame D) * (Y.gauss.mean (fun y => rk (A y)) - ε) ≤ rk (sections Y D A))
    (pos : 0 < ε) : Y.gauss.Spanned D (6 * ε) A := by
  classical
  obtain ⟨κ, _, g, mem, near⟩ := r.exists_range pos
  have := Fintype.ofFinite κ
  rw [(Reads.top.image mem).dist_eq r] at near
  obtain ⟨E, nef, forms⟩ := Y.exists_divisor (a := g ()) fun k => (mem () k).1
  obtain ⟨t, big, int⟩ := ((eventually_ge_atTop 0).and (eventually_all.2 fun k : Option κ =>
    Y.gauss.eventually_integral (a := k.elim 1 (g ())) (k.rec (Y.one_mem nef) forms))).exists
  obtain ⟨T, count, oT⟩ := Y.exists_sites (a := g ()) fun k => (mem () k).1
  obtain ⟨P⟩ := FilledFibreForms.nonempty_packing (K := K) (ι := Option κ) (Y.countable.union (u.union count))
  have off {c : Bop K} (o : c.On (Y.sites ∪ (U ∪ T))ᶜ) : c.On Y.sitesᶜ := On.mono o (by simp)
  obtain ⟨H, hH⟩ : ∃ H : Y.Pt → _, ∀ y, H y = Finset.univ.sup fun k => (Bop.val (g () k y)).range := ⟨_, fun _ => rfl⟩
  replace near : (Y.gauss.mean fun y => dist (H y) (A y)) ≤ ε := by simpa only [hH, ← range_row] using near
  have oH (y) : On (U ∪ T) (H y) := hH y ▸ Class.finsetSup _ fun k _ => Class.HasMap.image (On.inr (oT k y)) (Class.top _)
  have small {X Z : K.Sub Unit} (o : On (U ∪ T) X) (l : Z ≤ X) (k : ∀ x ∈ Z, Bop.val P.q x = x) : rk Z ≤ P.q.rank * rk X :=
    (rk_mono fun x m => mem_image.2 ⟨x, l m, funext fun _ => by simpa [diag_apply] using congrFun (k x m) ()⟩).trans_eq (rk_diag_proj P.on_q P.norm_q P.q_q (On.inr o))
  have stable {X : K.Sub Unit} {c : Bop K} {x} (o : On (U ∪ T) X) (k : c.On (Y.sites ∪ (U ∪ T))ᶜ) (m : x ∈ X) : Bop.val c x ∈ X := by
    simpa using! diag_mem (On.indep_compl (On.inr o) k) m
  have comm {c : Bop K} (o : c.On (Y.sites ∪ (U ∪ T))ᶜ) (k y) : c * g () k y = g () k y * c :=
    congrFun (Off.commute (a := fun _ => c) (fun _ => o) fun y => On.inr (On.inr (oT k y))).eq y
  have pw : Y.Acts D D fun _ => P.w none := .const (off (P.on_w _))
  obtain ⟨W, cW, oW⟩ := exists_on (Bop.val (P.w none)).graph
  let c : Y.Pt → Bop K := ∑ k, (fun _ => P.w k) * k.elim 1 (g ())
  have apply (y x) : Bop.val (c y) x = Bop.val (P.w none) x + ∑ k, Bop.val (g () k y) (Bop.val (P.w k) x) := by simp [c, comm (P.on_w _)]
  obtain ⟨s, form, test⟩ := (SteinbergForms.Sections.reads_form ⟨⟨_, pw.mem⟩, pw.off⟩ r).2.exists_general (D := D) (u.union cW)
    (fun y => Class.HasMap.preimage (On.inr oW) (On.inl (o y))) (c := ![1, fun _ => P.w none, Filling.pw t * c]) (F := ![D, D, D + E]) (by
      refine Fin.forall_fin_succ.2 ⟨by simp [Frames.List.Integral.one], Fin.forall_fin_two.2 ⟨⟨by simpa using .const (P.norm_w none), pw.off⟩, ?_,
        Off.pw.mul (.sum fun k _ => .mul (fun _ => off (P.on_w k)) (k.rec .one fun k => (mem () k).2))⟩⟩
      change Y.gauss.Integral (D + E - D) (Filling.pw t * ∑ k, _)
      rw [Finset.mul_sum]; exact .sum fun k _ => by rw [← mul_assoc, power_comm₂, mul_assoc]; exact (Frames.List.Integral.const (P.norm_w k)).mul (int k) (by abel))
  have _ : 0 ≤ P.q.rank := rk_nonneg _
  have first : Y.gauss.rank ((fun _ => P.w none) * s) ≤ P.q.rank * Y.gauss.mean fun y => rk (A y) := (test 1).2.trans <| by
    rw [← Weight.const_mul]; gcongr with y
    exact small (On.inl (o y)) (image_le_iff.2 le_rfl) fun _ m => (mem_image.1 m).elim fun x e => e.2 ▸ by simpa using congr(Bop.val $(P.q_w none) x)
  have second : Y.gauss.rank (c * s) ≤ P.q.rank * (Y.gauss.mean (fun y => rk (A y)) + ε) := by
    grw [← Y.gauss.rank_power_mul₂ (t := t), ← mul_assoc, ← near, ← Weight.map_add, ← Weight.const_mul]
    refine (test 2).2.trans ?_
    gcongr with y
    refine (small (Class.sup _ (oH y) (On.inl (o y))) (image_le_iff.2 fun x m => ?_) fun _ m => (mem_image.1 m).elim fun x e => e.2 ▸ ?_).trans
      (mul_le_mul_of_nonneg_left (by linarith [excess_le_dist₂ (H y) (A y), show exc (H y) (A y) = _ - _ from rfl]) (rk_nonneg _))
    · have : Bop.val (c y) x ∈ H y ⊔ A y := apply y x ▸ add_mem (le_sup_right (a := H y) (Lin.Map.mem_preimage.1 m)) (sum_mem fun k l => le_sup_left (b := A y)
        ((Finset.le_sup (f := fun k => (Bop.val (g () k y)).range) l).trans (hH y).ge (mem_image.2 ⟨_, mem_top, rfl⟩)))
      simpa using stable (Class.sup _ (oH y) (On.inl (o y))) (Bop.on_power _ t) this
    · have : P.q * (c * Filling.pw t : Y.Pt → Bop K) y = (c * Filling.pw t : Y.Pt → Bop K) y := by simp [c, ← mul_assoc, Finset.mul_sum, P.q_w, -Fintype.sum_option]
      rw [← power_comm₂] at this; simpa using congr(Bop.val $this x)
  have third : 1 - P.q.rank * (1 - Y.gauss.mean (fun y => rk (A y)) + ε) ≤ Y.gauss.rank s := by
    refine le_of_mul_le_mul_left (le_trans (b := rk ((Y.act D D 1).image (sections Y D fun y => (Bop.val (P.w none)).preimage (A y)))) ?_
      (by exact (test 0).1.trans_eq (congrArg (_ * Y.gauss.rank ·) (one_mul s)))) (Y.rk_frame_pos ample)
    have on : On (Y.sites ∪ (U ∪ T)) (sections Y D A) := r.on_sections (u.union count) fun y => On.inl (o y)
    have sub : (diag _ (Bop.val P.q)).image (sections Y D A) ≤ (diag _ (Bop.val P.q)).image (Y.frame D) := Lin.Map.image_mono _ inf_le_left
    have := excess_mono₃ (a := (Y.act D D fun _ => P.w none).image (Y.frame D)) (c := (diag _ (Bop.val P.q)).image (Y.frame D))
      (b := sections Y D A) (d := (diag _ (Bop.val P.q)).image (sections Y D A))
      (by rw [← P.q_w, ← Pi.mul_def (fun _ => P.q), pw.act_const_mul (off P.on_q), Lin.Map.image_comp]; exact Lin.Map.image_mono _ (pw.image_le _))
      (image_le_iff.2 fun _ m => Lin.Map.mem_preimage.2 (diag_mem (On.indep_compl on P.on_q) m))
    rw [Filling.excess_image_eq₃, GaussianFoundations.excess_eq_rank_sub_rank_inf₂, ← r.sections_preimage (a := fun _ => P.w none) (D := D) (E := D) pw, exc, sup_eq_left.2 sub, rk_diag_proj P.on_q P.norm_q P.q_q on,
      rk_diag_proj P.on_q P.norm_q P.q_q (On.inl (Y.on_frame D))] at this
    refine le_trans (by linear_combination this + P.q.rank * many) (rk_mono (a := sections Y D fun y => (Bop.val (P.w none)).preimage (A y)) fun x m => ?_)
    obtain ⟨z, -, e⟩ := mem_image.1 m.1
    exact mem_image.2 ⟨x, m, e ▸ congr($((Frames.Acts.one le_rfl).comp_one) z)⟩
  have key (y) : exc (H y) (Finset.univ.sup fun k => (Bop.val (P.u k * (P.w none * s y))).range) ≤
      Nat.card (Option κ) * ((c y * s y).rank + 1 - P.q.rank - (s y).rank) := by
    have one (k) : exc ((Bop.val (P.w k)).image (H y)) (Bop.val (P.w none * s y)).range ≤ (c y * s y).rank + 1 - P.q.rank - (s y).rank := by
      have gen (j x) : Bop.val (g () j y) (Bop.val P.q x) ∈ (Bop.val (c y)).image (Bop.val (P.w none)).ker := by
        have e (i) : Bop.val (P.w i) (Bop.val (P.u j) x) = if i = some j then Bop.val P.q x else 0 := by
          split_ifs with h; exacts [by simpa [h] using congr(Bop.val $(P.w_u j) x), by simpa using congr(Bop.val $(P.w_u_ne h) x)]
        exact mem_image.2 ⟨Bop.val (P.u j) x, by simp [e], by simp [apply, e, apply_ite]⟩
      replace gen (j k x) : Bop.val (g () j y) (Bop.val (P.w k) x) ∈ (Bop.val (c y)).image (Bop.val (P.w none)).ker := by
        rw [← P.q_w k]; simpa using gen j (Bop.val (P.w k) x)
      have a : (Bop.val (P.w k)).image (H y) ⊔ (Bop.val (P.w none * s y)).range ≤ (Bop.val (c y)).image (Bop.val (P.w none)).ker ⊔ (Bop.val (c y * s y)).range := by
        refine sup_le (le_sup_of_le_left (image_le_iff.2 ((hH y).trans_le (Finset.sup_le fun j _ => image_le_iff.2 fun x _ => ?_)))) (image_le_iff.2 fun x _ => ?_)
        · have : Bop.val (P.w k) (Bop.val (g () j y) x) = Bop.val (g () j y) (Bop.val (P.w k) x) := by simpa using congr(Bop.val $(comm (P.on_w k) j y) x)
          exact Lin.Map.mem_preimage.2 (Lin.Map.mem_preimage.2 (this ▸ gen ..))
        · exact Lin.Map.mem_preimage.2 (mem_sup.2 ⟨_, neg_mem (sum_mem (t := .univ) fun j _ => gen j j (Bop.val (s y) x)), _, mem_image.2 ⟨x, mem_top, rfl⟩, by simp [apply]⟩)
      have b := Filling.excess_image_eq₃ (Bop.val (c y)) (Bop.val (P.w none)).ker ((Bop.val (c y)).image (Bop.val (s y)).range)
      have e := excess_mono₃ (le_refl (Bop.val (P.w none)).ker) ((image_le_iff (f := Bop.val (c y)) (X := (Bop.val (s y)).range)).1 le_rfl)
      have f := Lin.Map.rk_image (Bop.val (P.w none)) (Bop.val (s y)).range
      have h : P.q.rank ≤ (P.w none).rank := by rw [← P.w_u none]; exact rk_mono (by rw [map_mul]; exact (Lin.Map.image_comp ..).trans_le (Lin.Map.image_mono _ le_top))
      have i := Lifting.rk_image_add (Bop.val (P.w none)) ⊤
      have mul (a : Bop K) : (Bop.val (a * s y)).range = (Bop.val a).image (Bop.val (s y)).range := by rw [map_mul]; exact Lin.Map.image_comp ..
      replace a := rk_mono a
      simp only [Bop.rank, mul, exc, sup_comm (Bop.val (s y)).range, top_inf_eq, rk_top, Nat.card_unique, Nat.cast_one] at *; linarith
    refine (excess_mono₃ (c := Finset.univ.sup fun k => (Bop.val (P.u k)).image ((Bop.val (P.w k)).image (H y))) (fun x m => ?_) le_rfl).trans
      ((Filling.exc_sup_le_sum₂ ..).trans ((Finset.sum_le_sum fun k l => le_trans ?_ (one k)).trans_eq (by simp only [Finset.sum_const, nsmul_eq_mul]; simp)))
    · rw [show x = ∑ k, Bop.val (P.u k) (Bop.val (P.w k) x) by simpa [-Fintype.sum_option] using congr(Bop.val $P.sum.symm x)]
      exact sum_mem fun k l => Finset.le_sup (f := fun k => (Bop.val (P.u k)).image ((Bop.val (P.w k)).image (H y))) l (mem_image.2 ⟨_, mem_image.2 ⟨x, m, rfl⟩, rfl⟩)
    · rw [Filling.excess_image_eq₃ (Bop.val (P.u k))]
      exact excess_mono₃ le_rfl (image_le_iff.1 (Finset.le_sup_of_le l (by rw [map_mul _ (P.u k)]; exact (Lin.Map.image_comp ..).ge)))
  refine ⟨Option κ, inferInstance, .of fun _ k => (fun _ => P.u k) * ((fun _ => P.w none) * s), fun _ k => Y.mul_mem' (Y.const_mem _) (Y.mul_mem (Y.const_mem _) form), ?_⟩
  refine le_trans (b := Y.gauss.mean fun y => 2 * dist (H y) (A y) + Nat.card (Option κ) * (2 * ((c y * s y).rank + 1 - P.q.rank - (s y).rank) + (P.w none * s y).rank) - rk (A y)) ?_ ?_
  · gcongr with y
    rw [toMap_eq, range_row]
    change dist (Finset.univ.sup fun k => (Bop.val (P.u k * (P.w none * s y))).range) _ ≤ _
    have : rk (Finset.univ.sup fun k => (Bop.val (P.u k * (P.w none * s y))).range) ≤ Nat.card (Option κ) * (P.w none * s y).rank :=
      (by simpa using Filling.exc_sup_le_sum₂ .univ (fun k => (Bop.val (P.u k * (P.w none * s y))).range) ⊥ : _ ≤ ∑ k, rk (Bop.val (P.u k * (P.w none * s y))).range).trans ((Finset.sum_le_sum fun k _ => show _ ≤ (P.w none * s y).rank by
        rw [map_mul]; exact (congrArg rk (Lin.Map.image_comp ..)).trans_le (Lin.Map.rk_image_le ..)).trans_eq (by simp))
    have k := key y
    generalize (Finset.univ.sup fun k => (Bop.val (P.u k * (P.w none * s y))).range) = Z at *
    linarith [dist_comm Z (A y), dist_eq_two_mul_excess (A y) Z, excess_triangle₄ (A y) (H y) Z, excess_le_dist₂ (A y) (H y), dist_comm (A y) (H y)]
  · simp only [Weight.map_sub, Weight.map_add, Weight.const_mul, Weight.const, Weight.IsMean.mass_eq, Frames.List.rank, Pi.mul_apply] at first second third ⊢
    linear_combination 2 * near + (Nat.card (Option κ) : ℝ) * (first + 2 * second + 2 * third) + (4 * ε + Y.gauss.mean fun y => rk (A y)) * P.rank_q

end Lengths.Reads

variable {P : Type} {G : DimGroup} [MulAction G P] {V : Variety K G P} {pt : Y.Pt → P} {N : Frame K G P} {ψ : Cell G} {Φ : Width →L[ℝ] Width}

theorem Algebraic.excess_frame_mixed_eq_add (alg : Algebraic Y pt N) (d : Disjoint Y.sites N.sites) (D ψ) :
    exc (Y.frame D) (mixed Y pt D N ψ) = exc (Y.frame D ⊓ N.space.pow _) (mixed Y pt D N ψ) + rk (Y.frame D) * (1 - rk N.space) := by
  rw [exc, exc, sup_eq_left.2 (alg.mixed_le d D ψ), sup_eq_left.2 ((alg.mixed_le d D ψ).trans inf_le_left), rk_inf_pow (On.indep (Y.on_frame D) N.on_space d)]; ring

namespace Framed
variable (F : Framed Y V pt) (inv : ∀ w, F.width (Φ w) = w)
include inv

theorem pull_eq : ∃ (σ : Equiv.Perm (Fin 2)) (c : Width), c.Pos ∧ ∀ w, Φ w = fun k => c k * w (σ k) := by
  obtain ⟨σ, c, p, e⟩ := F.diagonal
  exact ⟨σ.symm, fun k => (c (σ.symm k))⁻¹, fun _ => inv_pos.2 (p _), fun w => funext fun k => by simp [← congrFun (inv w) (σ.symm k), e, (p _).ne']⟩

theorem pull_mono : Monotone Φ := fun _ _ l k => let ⟨_, _, p, e⟩ := F.pull_eq inv; by simpa only [e] using mul_le_mul_of_nonneg_left (l _) (p k).le

theorem pull_pos {w : Width} (q : w.Pos) : (Φ w).Pos := fun k => let ⟨_, _, p, e⟩ := F.pull_eq inv; by simpa only [e] using mul_pos (p k) (q _)

theorem fits_std (f : V.full.Fits N ψ) {d} (l : Φ N.width ≤ d) : F.Fits (std n d) ψ := by
  refine ⟨fun k => by simpa using (F.pull_pos inv N.width_pos k).trans_le (l k), f.small, f.wide.trans ((inv _).ge.trans fun k => ?_)⟩
  obtain ⟨σ, c, p, e⟩ := F.diagonal
  simpa [e] using mul_le_mul_of_nonneg_left (l (σ k)) (p k).le

theorem excess_std (alg : Algebraic Y pt N) (off : Disjoint Y.sites N.sites) (f : V.full.Fits N ψ) {d} (l : Φ N.width ≤ d) :
    exc (Y.frame (std n d) ⊓ N.space.pow _) (mixed Y pt _ N ψ) ∈ Set.Icc ((std n (d + Φ (N.width - V.bound • ψ.peak))).volume * (Y.unit * (N.unit * ψ.area)))
      ((std n (d + Φ (N.width + V.bound • ψ.peak))).volume * (Y.unit * (N.unit * ψ.area))) := by
  have fits := F.fits_std inv f l
  have e {w} (p : 0 ≤ w) : (std n (d + Φ w)).volume * Y.unit = F.degree * G.vol (F.width d + w) := by
    simpa [Y.rk_frame, inv, mul_comm Y.unit] using F.rk_frame (D := std n (d + Φ w)) fun k => by
      simpa using add_pos_of_pos_of_nonneg (fits.ample k) (by simpa using F.pull_mono inv p k)
  rw [← mul_assoc _ Y.unit, ← mul_assoc _ Y.unit, e (w := N.width - V.bound • ψ.peak) (sub_nonneg.2 f.wide),
    e (add_nonneg (N.width_pos · |>.le) (smul_nonneg (zero_le_one.trans V.one_le_bound) ψ.peak_nonneg))]
  simpa [add_assoc, add_sub_assoc] using F.excess_mixed_mem_volume_interval alg off fits f

end Framed
end SteinbergForms.Cover
