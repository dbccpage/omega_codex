import Gln.GaussianModel.SteinbergForms.FilledFibre.Forms.Main

noncomputable section
namespace SteinbergForms.Filling.Fibre
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Lin.Sub
open SteinbergRankThree (Bop)
open Divisor (volume)

variable [SteinbergRankThree.Datum] {n : ℕ} {K : Lin} [Tensor K] [ValuedField K] (Y : Fibre n K) {A C E : Divisor n} {a c : Y.Pt → Bop K}

theorem exists_row {J M : Type} [Fintype J] [Finite M] {D : J → Divisor n} {F : M → Divisor n} {r : J → Y.Pt → Bop K} {c : M → J → Y.Pt → Bop K}
    (hr : ∀ j, Y.Acts (D j) E (r j)) (hc : ∀ m j, Y.Acts (D j) (F m) (c m j)) {Z : K.Sub (Fin (Y.dim E))}
    (h : ∀ z ∈ Z, ∃ w : ∀ j, Fin (Y.dim (D j)) → K.M, ∑ j, Y.act (D j) E (r j) (w j) = z ∧ ∀ m, ∑ j, Y.act (D j) (F m) (c m j) (w j) = 0) :
    ∃ x : J → Y.Pt → Bop K, (∀ j, x j ∈ Y.forms (D j)) ∧ (∀ m, ∑ j, c m j * x j =ᶠ[Y.large] 0) ∧ rk Z ≤ rk (Y.frame E) * Y.gauss.rank (∑ j, r j * x j) := by
  let π (j) : K.Map (Σ j, Fin (Y.dim (D j))) _ := .ofMat (.pull (⟨j, ·⟩))
  obtain ⟨p, mem, fix, k⟩ := exists_proj_act (ball 0) (sigma (Y.frame <| D ·) ⊓ inter fun m => (∑ j, (Y.act (D j) (F m) (c m j)).comp (π j)).ker)
  obtain ⟨x, form, H⟩ := Y.gauss.exists_forms (F := Option.elim' E F) (c := Option.elim' r c) (fun j => (π j).comp p)
    (fun j => by
      rw [Y.gauss_lattice, act_comp, k, act_ofMat, inf_comm]
      exact (lat_map_le ..).trans (lat_mono (map_le_iff.2 fun x m => by simpa using mem_sigma.1 m.1 j))) (Option.forall.2 ⟨hr, hc⟩)
  refine ⟨x, fun j => (form j).1.mem, fun m => ?_, le_trans (rk_mono fun z m => ?_) (H none).2.1⟩
  · have z : ∑ j, (Y.act (D j) (F m) (c m j)).comp ((π j).comp p) = 0 := Lin.Map.ext fun x => by simpa using mem_inter.1 (mem x).2 m
    exact Frames.List.Vanishes.eq_zero fun t => (H (some m)).1 t
      (show (∑ j, (Y.act (D j) (F m) (c m j)).comp ((π j).comp p)).act (ball 0) ≤ twist t (Y.gauss.lattice (F m)) by simp [z])
  obtain ⟨w, rfl, z⟩ := h z m
  have one {D E a} (h : Y.Acts D E a) (x) : Y.act D E a (Y.act D D 1 x) = Y.act D E a x := congr($h.comp_one x)
  change _ ∈ span ((∑ j, (Y.act (D j) E (r j)).comp ((π j).comp p)).act (ball 0))
  have := fix (fun j => Y.act (D j.1) (D j.1) 1 (w j.1) j.2) ⟨mem_sigma.2 fun j => Lin.Map.mem_image.2 ⟨w j, trivial, rfl⟩,
    mem_inter.2 fun m => by simpa [π, one (hc m _)] using z m⟩
  rw [span_act, span_ball]
  exact Lin.Map.mem_image.2 ⟨fun j => Y.act (D j.1) (D j.1) 1 (w j.1) j.2, trivial, by simp [this, π, one (hr _)]⟩

theorem exists_ore (ha : a ∈ Y.forms A) (hc : c ∈ Y.forms C) (E) : ∃ e ∈ Y.forms E, ∃ f ∈ Y.forms (A + E - C), a * e =ᶠ[Y.large] c * f ∧
    volume E * (1 - Y.gauss.rank e) ≤ volume (A + E) - volume (A + E - C) * Y.gauss.rank c := by
  wlog o : Off Y.sites a ∧ Off Y.sites c
  · obtain ⟨g, o⟩ := Y.exists_off_family (b := ![a, c]) Y.countable (Fin.forall_fin_two.2 ⟨⟨_, ha⟩, _, hc⟩)
    obtain ⟨e, he, f, hf, q, r⟩ := this Y (Y.perm_mem g ha) (Y.perm_mem g hc) E ⟨o 0, o 1⟩
    exact ⟨_, Y.perm_mem g⁻¹ he, _, Y.perm_mem g⁻¹ hf, q.mono fun _ q => by simpa using congr(g⁻¹ • $q), by simpa using r⟩
  have p : Y.Acts E (A + E) a := .of_mem ha o.1
  have q : Y.Acts (A + E - C) (A + E) c := .of_mem hc o.2
  obtain ⟨x, m, z, r⟩ := Y.exists_row (J := Bool) (M := Unit) (E := E) (D := (cond · E (A + E - C))) (F := fun _ => A + E) (r := (cond · 1 0))
    (c := fun _ j => cond j a (-c)) (Z := Y.frame E ⊓ (Y.act E (A + E) a).preimage (Y.act (A + E - C) (A + E) c).range)
    (Bool.rec .zero (.one le_rfl)) (fun _ => Bool.rec q.neg p) fun z ⟨m, k⟩ => by
      obtain ⟨u, -, e⟩ := Lin.Map.mem_image.1 (Lin.Map.mem_preimage.1 k)
      obtain ⟨z, -, rfl⟩ := Lin.Map.mem_image.1 m
      refine ⟨Bool.rec u (Y.act E E 1 z), ?_, fun _ => ?_⟩ <;> rw [Fintype.sum_bool]
      · change Y.act E E 1 (Y.act E E 1 z) + Y.act (A + E - C) E 0 u = _
        simpa using congr($((Frames.Acts.one (Y := Y.toFrames) (le_refl E)).comp_one) z)
      · change Y.act E (A + E) a (Y.act E E 1 z) + Y.act (A + E - C) (A + E) (-c) u = _
        simp [q.act_neg, e]
  refine ⟨x true, m true, x false, m false, (z ()).mono fun _ e => by simpa [add_neg_eq_zero] using e, le_of_mul_le_mul_left ?_ Y.unit_pos⟩
  have s := (FilledFibreForms.excess_preimage₄ (Y.act E (A + E) a) (Y.frame E) (Y.act (A + E - C) (A + E) c).range).trans_le (excess_mono₃ (p.image_le _) le_rfl)
  have t := Y.gauss.le_rk_act q
  rw [excess_eq_rank_sub_rank_inf₂, excess_of_ge₂ (q.image_le _)] at s
  simp only [Fintype.sum_bool, Bool.cond_true, Bool.cond_false, one_mul, zero_mul, add_zero, Y.rk_frame] at r s t
  linarith

theorem exists_ore_near (ha : a ∈ Y.ring) (hc : c ∈ Y.ring) {ε : ℝ} (p : 0 < ε) :
    ∃ e f : Y.ring, a * e.1 =ᶠ[Y.large] c * f.1 ∧ Y.gauss.rank c - ε ≤ Y.gauss.rank e.1 := by
  have := Y.gauss.neZero
  obtain ⟨A, ha⟩ := ha
  obtain ⟨C, hc⟩ := hc
  have h := Divisor.ample_std (n := n)
  obtain ⟨t, l, pos⟩ := ((((h.tendsto_volume A).sub ((h.tendsto_volume (A - C)).mul_const (Y.gauss.rank c))).eventually_lt_const
    (lt_add_of_pos_right _ p)).and (eventually_gt_atTop 0)).exists
  obtain ⟨e, he, f, hf, q, r⟩ := Y.exists_ore ha hc (t • .std n 1)
  have v := (h.smul pos).volume_pos
  rw [div_mul_eq_mul_div, ← sub_div, div_lt_iff₀ v, sub_add_eq_add_sub] at l
  exact ⟨⟨e, _, he⟩, ⟨f, _, hf⟩, q, by nlinarith⟩

end SteinbergForms.Filling.Fibre
