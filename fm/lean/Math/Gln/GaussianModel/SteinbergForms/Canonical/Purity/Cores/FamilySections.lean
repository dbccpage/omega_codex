import Gln.GaussianModel.SteinbergForms.HodgeMetric.GaussUnits.SectionForms
import Gln.GaussianModel.SteinbergForms.Canonical.Purity.Generation.Corners

namespace SteinbergForms.Atom

open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Filling Lin.Sub FilledFibreForms Cover.Lengths
open SteinbergRankThree (Bop)
open Tame (wt)
open Frames (rowImage)
open Filling.Divisor (std)

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {ι J I : Type} [Finite ι] [Fintype J] {U : Set Site} {ε : ℝ}

theorem wt_eq_std (t : ℝ) : wt n t = std n fun _ => t := by
  rw [show (fun _ : Fin 2 => t) = t • 1 by ext; simp, map_smul]; rfl

theorem integral_const_std {c : Bop K} {s : Fin 2 → ℝ} {t : ℝ} (h : ‖c‖ ≤ 1) (l : ∀ k, s k ≤ t) : Y.gauss.Integral (wt n t - std n s) fun _ => c :=
  Canonical.Folding.Generate.widen (.const h) (by rw [wt_eq_std, sub_nonneg]; exact Canonical.Folding.Generate.std_mono l) (by simp [wt_eq_std])

section

variable {d : J → Fin 2 → ℝ} {F : I → Filling.Divisor n} {c : I → J → Y.Pt → Bop K} {A : J → Y.Pt → K.Sub Unit}
  (h : ∀ i j, Y.gauss.Integral (F i - std n (d j)) (c i j) ∧ Off Y.sites (c i j)) (plain : ∀ j, Plain (A j)) (e : 0 < ε) {t : ℝ} (pos : 0 < t)
include h plain e pos

set_option maxHeartbeats 600000 in
theorem exists_valued_std [Countable I] (X : ∀ j, K.Map ι (Fin (Y.dim (std n (d j))))) (x : ∀ j, (X j).act (ball 0) ≤ lat (sections Y _ (A j))) :
    ∃ s : J → Y.Pt → Bop K, (∀ j, Y.gauss.Integral (std n (d j)) (s j) ∧ (Y.gauss.mean fun y => exc (rg (s j y)) (A j y)) ≤ ε) ∧ ∀ i,
      (∀ θ : ℚ, rowImage (F i) (c i) X ≤ twist θ (Y.gauss.lattice (F i)) → Y.gauss.Vanishes (F i) θ (∑ j, c i j * s j)) ∧
        len (rowImage (F i) (c i) X) (twist t (Y.gauss.lattice (F i))) ≤ rk (Y.frame (F i)) * Y.gauss.depth (F i) t (∑ j, c i j * s j) := by
  classical
  have spans (j) : ∀ᶠ w in atTop, ∃ a, Y.gauss.Integral (wt n w) a ∧ Off Y.sites a ∧ (Y.gauss.mean fun y => dist (rg (a y)) (A j y)) ≤ ε / 5 := by
    obtain ⟨w, -, a, i, l⟩ := exists_spanning (plain j).1 rfl (show 0 < ε / 5 by positivity)
    obtain ⟨g, fix, o⟩ := (plain j).exists_off ⟨_, i.1⟩
    exact (eventually_ge_atTop w).mono fun _ k => ⟨_, (widen i k).perm g, o, (Weight.congr _ fun y => by nth_rw 1 [← fix y]; rw [Pi.smul_apply, operatorRange_perm_smul, Emb.dist_eq]).trans_le l⟩
  obtain ⟨w, w0, spans⟩ := ((eventually_ge_atTop 0).and (eventually_all.2 spans)).exists
  choose ζ int off near using spans
  obtain ⟨E, E0, wide, ratio⟩ := ((eventually_gt_atTop 0).and ((eventually_all.2 fun j => eventually_all.2 fun k => eventually_ge_atTop (d j k)).and
    (((Divisor.ample_std (n := n)).tendsto_volume (wt n w)).eventually_le_const (show 1 < 1 + ε / 5 by linarith)))).exists
  have sites (j) : ∃ U : Set Site, U.Countable ∧ Disjoint Y.sites U ∧ ∀ y, On U (rg (ζ j y)) ∧ On U (A j y) :=
    let ⟨U, u, d, o⟩ := (plain j).2; let ⟨V, v, k⟩ := Y.exists_on (int j).1
    ⟨U ∪ V \ Y.sites, u.union (v.mono Set.sdiff_subset), d.union_right Set.disjoint_sdiff_right, fun y =>
      ⟨On.mono (Class.HasMap.image ((k y).inter (off j y)) (Class.top _)) le_sup_right, On.mono (o y) le_sup_left⟩⟩
  choose U cU dU on using sites
  have P (j) := (nonempty_packing (K := K) (ι := Bool) (Y.countable.union (cU j))).some
  have out {j} {a : Bop K} (o : a.On (Y.sites ∪ U j)ᶜ) : a.On Y.sitesᶜ ∧ a.On (U j)ᶜ := ⟨o.mono (by simp), o.mono (by simp)⟩
  let B (j y) := A j y ⊔ rg (ζ j y)
  have onB (j y) : On (U j) (B j y) := Class.sup _ (on j y).2 (on j y).1
  have big (j) : Plain (B j) := ⟨(plain j).1.sup (.val (int j).1), U j, cU j, dU j, onB j⟩
  have half (j) : Plain fun y => B j y ⊓ rg (P j).q :=
    let ⟨V, l, v, o⟩ := On.exists_countable (show On Y.sitesᶜ (rg (P j).q) from Class.HasMap.image (out (P j).on_q).1 (Class.top _))
    ⟨(big j).1.inf (.const _), _, (cU j).union v, (dU j).union_right (Set.subset_compl_iff_disjoint_left.1 l), fun y =>
      Class.inf _ (On.mono (onB j y) le_sup_left) (On.mono o le_sup_right)⟩
  obtain ⟨Z, hZ⟩ := exists_act_ball (Y.gauss.bounded (wt n E))
  let D (o : Option J) := o.elim (wt n E) fun j => std n (d j)
  obtain ⟨X', x₀, x₁⟩ : ∃ X' : ∀ o, K.Map (ι ⊕ Fin (Y.dim (wt n E))) (Fin (Y.dim (D o))), X' none = Z.comp (.ofMat .snd) ∧ ∀ j, X' (some j) = (X j).comp (.ofMat .fst) :=
    ⟨Option.rec (Z.comp (.ofMat .snd)) fun j => (X j).comp (.ofMat .fst), rfl, fun _ => rfl⟩
  have split (F c) : rowImage F c X' = rowImage F (c <| some ·) X ⊔ (Y.act (wt n E) F (c none)).act (Y.gauss.lattice _) := by
    rw [rowImage, rowImage, ← hZ, ← act_comp, ← act_copair, Fintype.sum_option, add_comm]; simp only [x₀, x₁]
    change (∑ j, (Y.act (std n (d j)) F _).comp ((X j).comp (.ofMat .fst)) + (Y.act (wt n E) F _).comp (Z.comp (.ofMat .snd))).act _ = _
    congr 1; ext1; simp
  let f (j) : Option Bool → Bop K := (·.elim 1 (cond · ((P j).w true) ((P j).w true + (P j).w false)))
  have hf (j) : ∀ o, ‖f j o‖ ≤ 1 ∧ (f j o).On (Y.sites ∪ U j)ᶜ := Option.rec ⟨by simp [f], .one⟩ <|
    Bool.rec ⟨(IsUltrametricDist.norm_add_le_max ..).trans (max_le ((P j).norm_w _) ((P j).norm_w _)), ((P j).on_w _).add ((P j).on_w _)⟩ ⟨(P j).norm_w _, (P j).on_w _⟩
  let α (j l) : Y.Pt → Bop K := fun _ => (P j).u true * (P j).w l
  have hα (j l) : Y.gauss.Integral (wt n (w + E) - std n (d j)) (α j l) ∧ Off Y.sites (α j l) :=
    ⟨integral_const_std (by simpa using norm_mul_le_of_le ((P j).norm_u true) ((P j).norm_w l)) (fun k => by linarith [wide j k]), fun _ => (out (((P j).on_u _).mul ((P j).on_w l))).1⟩
  let r (j l) (o : Option J) := o.elim (ζ j) (Pi.single j (α j l))
  have hr (j l) : ∀ o, Y.gauss.Integral (wt n (w + E) - D o) (r j l o) ∧ Off Y.sites (r j l o) := Option.rec ⟨by simpa [D, r] using int j, off j⟩ fun k => by
    obtain rfl | e := eq_or_ne k j; exacts [by simpa [r, D] using hα k l, by simpa [r, e] using .zero]
  have le (j) : (X j).act (ball 0) ≤ Y.gauss.lattice _ := (x j).trans ((lat_mono inf_le_left).trans (Y.gauss_lattice _).ge)
  have e₀ : (X' none).act (ball 0) = Y.gauss.lattice (wt n E) := x₀ ▸ (act_comp ..).trans (by simpa using! hZ)
  have e₁ (j) : (X' (some j)).act (ball 0) = (X j).act (ball 0) := x₁ j ▸ (act_comp ..).trans (by simp; rfl)
  obtain ⟨s, hs, k⟩ := exists_bounded (I := I ⊕ J × Bool × Option Bool) (F := Sum.elim F fun _ => wt n (w + E))
    (c := Sum.elim (fun i => (·.elim 0 (c i))) fun i o => (fun _ => f i.1 i.2.2) * r i.1 i.2.1 o) X' (Option.rec e₀.le fun j => (e₁ j).trans_le (le j))
    (Sum.rec (fun i => Option.rec ⟨.zero, .zero⟩ (h i)) fun i o => ⟨(Frames.List.Integral.const (hf ..).1).mul (hr ..).1 (zero_add _), .mul (fun _ => (out (hf ..).2).1) (hr ..).2⟩)
    (A := Sum.elim (fun _ _ => ⊤) fun i y => B i.1 y ⊓ rg (P i.1).q) (Sum.rec (fun _ => .top) (half ·.1)) t
  refine ⟨(s <| some ·), fun j => ⟨hs (some j), ?_⟩, fun i => ?_⟩; swap
  · have a : rowImage (F i) (·.elim 0 (c i)) X' = rowImage (F i) (c i) X := by simp [split]
    have b : ∑ o : Option J, o.elim 0 (c i) * s o = ∑ j, c i j * s (some j) := by simp
    rw [← a, ← b]; exact ⟨(k (.inl i)).1, (k (.inl i)).2.1 pos⟩
  have row (l) : rowImage (wt n (w + E)) (r j l) X' = (Y.act _ _ (α j l)).act ((X j).act (ball 0)) ⊔ (Y.act _ _ (ζ j)).act (Y.gauss.lattice (wt n E)) := by
    rw [split, rowImage, Fintype.sum_eq_single j fun _ h => by simp [r, h], act_comp]; simp [r]
  have lands (l) : Lands (value Y (B j)) _ (rowImage (wt n (w + E)) (r j l) X') := fun F => by
    rw [row, act_sup]; refine sup_le (Lands.act (fun F => ?_) (plain j).reads (big j).reads ⟨(hα j l).1.1, (hα j l).2⟩ (fun y => ?_) F)
      (Lands.act (by simp [Lands]) .top (big j).reads ⟨(hr j l none).1.1, off j⟩ (fun _ => le_sup_right) F)
    · grw [x j, lat_le_sub, act_sub, sub_le_sub_iff_le, Lin.Map.image_le_iff]; exact inf_le_of_right_le (iInf_le _ F)
    exact le_sup_of_le_left (image_le_self (out (((P j).on_u _).mul ((P j).on_w l))).2 (on j y).2)
  let p (l) := α j l * s (some j) + ζ j * s none
  have form (l o) : ∑ k, (fun _ => f j o) * r j l k * s k = (fun _ => f j o) * p l := by simp [p, r, mul_assoc, Pi.single_apply, mul_add, add_comm]
  have up (l b) : Y.gauss.rank ((fun _ => f j (some b)) * p l) ≤ (Y.gauss.rank (ζ j) + ε / 5) / 2 := by
    have act : Y.Acts (wt n (w + E)) _ _ := .const (out (hf j (some b)).2).1
    refine form l _ ▸ ((k (.inr (j, l, some b))).2.2.2 ?_).trans ?_
    · refine Eq.subst (motive := Lands _ _) ?_ ((lands l).act (big j).reads (half j).reads act fun y => le_inf (image_le_self (out (hf ..).2).2 (onB j y)) ?_)
      · exact act_rowImage act (fun o => ⟨(hr j l o).1.1, (hr j l o).2⟩) X'
      rw [show f j (some b) = (P j).q * f j (some b) by cases b <;> simp [f, mul_add, Packing.q_w]]
      exact (Lin.Map.image_comp ..).trans_le (Lin.Map.image_mono _ le_top)
    grw [← near j, Frames.List.rank, ← Weight.map_add, ← Weight.div_const]
    refine Weight.mono _ fun y => (On.indep (onB j y) (Class.HasMap.image (out (P j).on_q).2 (Class.top _)) disjoint_compl_right).rk_inf.trans_le ?_
    have := rk_nonneg (rg (P j).q)
    grw [rk_le_rk_add_excess (B j y) (rg (ζ j y)), excess_sup_le₂, excess_self₃, add_zero, excess_le_dist₂, dist_comm, div_eq_mul_inv]
    exact (congrArg _ (eq_inv_of_mul_eq_one_right (by simpa using! (P j).rank_q))).le
  have low (l) : Y.gauss.rank (ζ j) ≤ Y.gauss.rank (p l) + ε / 5 := by
    have a : rk (span (rowImage (wt n (w + E)) (r j l) X')) ≤ rk (Y.frame (wt n (w + E))) * Y.gauss.rank (p l) := by
      rw [← (form l none).trans (one_mul _)]; exact (k (.inr (j, l, none))).2.2.1
    have act : Y.Acts (wt n E) (wt n (w + E)) (ζ j) := ⟨(hr j l none).1.1, off j⟩
    grw [row, ← le_sup_right, span_act, Y.gauss.span_lattice, act.image_frame, ← Y.gauss.le_rk_act act, Y.rk_frame_eq (ample_wt E0) (wt n (w + E)), mul_assoc] at a
    have := (le_of_mul_le_mul_left a (Y.rk_frame_pos (ample_wt E0))).trans (mul_le_mul_of_nonneg_right (map_add (wt n) .. ▸ ratio) (Y.gauss.rank_nonneg _))
    nlinarith [Y.gauss.rank_le_one (p l)]
  refine (Y.gauss.mean.mono fun y => (excess_triangle₄ _ (rg (ζ j y)) _).trans (add_le_add (excess_le_packing_halves (P j) (t := ζ j y * s none y) (On.mono (on j y).1 le_sup_right)
    ((range_mul_eq_image ..).trans_le (Lin.Map.image_mono _ le_top))) (excess_le_dist₂ ..))).trans ?_
  simp only [Weight.map_add, Weight.map_sum, Weight.map_sub]
  refine (add_le_add (Finset.sum_le_sum fun l _ => sub_le_sub (add_le_add (up l true) (up l false)) (sub_le_iff_le_add.2 (low l))) (near j)).trans ?_
  simp only [Fintype.sum_bool]; linarith


end

theorem operatorRange_mul_le (a b : Bop K) : rg (a * b) ≤ rg a := (range_mul_eq_image a b).trans_le (Lin.Map.image_mono _ le_top)

theorem rank_halves (P : Packing K Bool U) {a b : Bop K} (p : a.On U) (q : b.On U) : 2 * (P.w true * a + P.w false * b).rank = rk (rg a ⊔ rg b) := by
  have comm {x z : Bop K} (o : x.On Uᶜ) (k : z.On U) : x * z = z * x := congrFun (Off.commute (P := Unit) (a := fun _ => x) (b := fun _ => z) (fun _ => o) fun _ => k) ()
  have e : rg (P.w true * a + P.w false * b) = (Bop.val P.q).image (rg a ⊔ rg b) := by
    rw [Lin.Map.image_sup, ← range_mul_eq_image, ← range_mul_eq_image]
    refine le_antisymm ((operatorRange_add_le_sup ..).trans (sup_le_sup ?_ ?_)) (sup_le (le_of_eq_of_le ?_ (operatorRange_mul_le _ (P.u true))) (le_of_eq_of_le ?_ (operatorRange_mul_le _ (P.u false))))
    · rw [← P.q_w, mul_assoc, comm (P.on_w _) p, ← mul_assoc]; exact operatorRange_mul_le ..
    · rw [← P.q_w, mul_assoc, comm (P.on_w _) q, ← mul_assoc]; exact operatorRange_mul_le ..
    all_goals rw [add_mul, mul_assoc, mul_assoc, ← comm (P.on_u _) p, ← comm (P.on_u _) q]; simp [← mul_assoc, P.w_u, P.w_u_ne]
  have o : On U (rg a ⊔ rg b) := Class.sup _ (Class.HasMap.image p (Class.top _)) (Class.HasMap.image q (Class.top _))
  have k : (Bop.val P.q).image (rg a ⊔ rg b) = (rg a ⊔ rg b) ⊓ rg P.q := le_antisymm (le_inf (image_le_self P.on_q o) (Lin.Map.image_mono _ le_top)) fun x m => by
    obtain ⟨z, -, rfl⟩ := Lin.Map.mem_image.1 m.2
    exact Lin.Map.mem_image.2 ⟨_, m.1, by simpa using congr(Bop.val $P.q_q z)⟩
  have r : 2 * rk (rg P.q) = 1 := by simpa using! P.rank_q
  change 2 * rk (rg _) = _
  rw [e, k, (On.indep o (Class.HasMap.image P.on_q (Class.top _)) disjoint_compl_right).rk_inf]
  linear_combination rk (rg a ⊔ rg b) * r

end SteinbergForms.Atom
