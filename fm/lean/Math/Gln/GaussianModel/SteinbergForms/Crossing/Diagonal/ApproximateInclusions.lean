import Gln.GaussianModel.SteinbergForms.Crossing.Diagonal.BistableLattice

noncomputable section
namespace SteinbergForms.Crossing.Diagonal
open GaussianFoundations Maass RankTwoForms ValuedField Finset Lin.Sub

variable {K : Lin} [Tensor K] [ValuedField K] {ι κ α : Type} [Finite ι] [Finite κ] {X Y Z X' Y' : K.Mod ι} {A B : K.Sub ι} {e f : ℝ × ℝ} {t : ℝ}

structure Near (e : ℝ × ℝ) (X Y : K.Mod ι) : Prop where
  nonneg : 0 ≤ e.1
  spec : ∃ E, rk E ≤ e.2 ∧ twist e.1 X ≤ Y ⊔ sub E

namespace Near

theorem pos (h : Near e X Y) : 0 ≤ e := ⟨h.nonneg, h.spec.elim fun _ k => (rk_nonneg _).trans k.1⟩

theorem of_le (l : X ≤ Y) : Near 0 X Y := ⟨le_rfl, ⊥, by simp, by simpa⟩

protected theorem refl (X : K.Mod ι) : Near 0 X X := of_le le_rfl

theorem weaken (h : Near e X Y) (l : e ≤ f := by
    constructor <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_zero, Prod.snd_zero, smul_eq_mul] <;> linarith) : Near f X Y :=
  ⟨h.nonneg.trans l.1, h.spec.imp fun _ k => ⟨k.1.trans l.2, (twist_le_twist l.1 le_rfl).trans k.2⟩⟩

theorem mono (h : Near e X Y) (l : X' ≤ X) (k : Y ≤ Y') : Near e X' Y' := ⟨h.1, h.spec.imp fun _ h => ⟨h.1, by grw [l, h.2, k]⟩⟩

theorem left (h : Near e X Y) (l : X' ≤ X) : Near e X' Y := h.mono l le_rfl

theorem right (h : Near e X Y) (l : Y ≤ Y') : Near e X Y' := h.mono le_rfl l

protected theorem trans : Near e X Y → Near f Y Z → Near (e + f) X Z := fun ⟨p, E, r, l⟩ ⟨q, F, s, k⟩ =>
  ⟨add_nonneg p q, F ⊔ E, by grw [rk_sup_le, r, s]; exact (add_comm ..).le, by
    grw [Prod.fst_add, add_comm, ← twist_twist, l, Hom.map_sup, k]; simp [sup_assoc]⟩

protected theorem sup : Near e X Y → Near f X' Y' → Near (e + f) (X ⊔ X') (Y ⊔ Y') := fun ⟨p, E, r, l⟩ ⟨q, F, s, k⟩ =>
  ⟨add_nonneg p q, E ⊔ F, (rk_sup_le ..).trans (add_le_add r s), by
    rw [Hom.map_sup, Hom.map_sup, sup_sup_sup_comm]
    exact sup_le_sup (l.trans' (twist_le_twist (by simpa) le_rfl)) (k.trans' (twist_le_twist (by simpa) le_rfl))⟩

theorem add (h : Near e X Y) (Z) : Near e (X ⊔ Z) (Y ⊔ Z) := add_zero e ▸ h.sup (.refl Z)

theorem absorb (h : Near e X Y) (l : Z ≤ Y) : Near e (X ⊔ Z) Y := (h.add Z).right (sup_le le_rfl l)

protected theorem twist (h : Near e X Y) (t) : Near e (twist t X) (twist t Y) := ⟨h.1, h.spec.imp fun _ h => ⟨h.1, by grw [twist_comm, h.2]; simp⟩⟩

protected theorem act (h : Near e X Y) (a : K.Map ι κ) : Near e (a.act X) (a.act Y) := let ⟨p, E, r, l⟩ := h
  ⟨p, a.image E, (Lin.Map.rk_image_le ..).trans r, by grw [← act_twist, l, act_sup, act_sub]⟩

theorem iff : Near e X Y ↔ 0 ≤ e.1 ∧ ∃ a : K.Map ι ι, rk a.range ≤ e.2 ∧ twist e.1 X ⊓ sub a.ker ≤ Y := by
  have split {M : K.Mod ι} {a : K.Map ι ι} (h : a.act M ≤ M) : (1 - a).act M ≤ M := by grw [act_sub_le, h]; simp
  refine ⟨fun ⟨p, E, r, l⟩ => ⟨p, ?_⟩, fun ⟨p, b, r, l⟩ => ⟨p, ?_⟩⟩
  · obtain ⟨a, m, fix, k⟩ := exists_proj_act Y E
    refine ⟨a, (rk_mono fun _ h => by obtain ⟨x, -, rfl⟩ := Lin.Map.mem_image.1 h; exact m x).trans r, ?_⟩
    rw [← act_one (_ ⊓ _), act_congr (b := 1 - a) (by rw [sub_sub_cancel, span_le_iff]; exact inf_le_right)]
    grw [inf_le_left, l, act_sup, split (k.trans_le inf_le_left), act_sub, show (1 - a).image E ≤ ⊥ from Lin.Map.image_le_iff.2 fun x h => by simp [fix x h]]
    simp
  obtain ⟨a, m, fix, k⟩ := exists_proj_act (twist e.1 X) b.ker
  refine ⟨(1 - a).range, ?_, ?_⟩
  · linarith [b.rk_ker_add_range, (1 - a).rk_ker_add_range, rk_mono (show b.ker ≤ (1 - a).ker from fun x h => by simp [fix x h])]
  conv_lhs => rw [← act_one (twist e.1 X), ← add_sub_cancel a 1]
  grw [act_add_le, k, l, (show twist e.1 X ≤ sub ⊤ by simp), act_sub]

protected theorem inf (h : Near e X Y) (Z) : Near e (Z ⊓ X) (Z ⊓ Y) := iff.2 ⟨h.1, (iff.1 h).2.imp fun _ k => ⟨k.1, by
  grw [Hom.map_inf, inf_assoc, k.2, twist_le _ h.1]⟩⟩

protected theorem approxInclusion_preact (h : Near e X Y) (a : K.Map κ ι) : Near e (a.submodulePreimage X) (a.submodulePreimage Y) := by
  obtain ⟨p, b, r, l⟩ := iff.1 h
  obtain ⟨c, m, fix, -⟩ := exists_proj_act ⊥ (b.comp a).ker
  have k : (1 - c).ker = (b.comp a).ker := le_antisymm (fun x h => (show c x = x from (sub_eq_zero.1 (by simpa using h)).symm) ▸ m x) fun x h => by simp [fix x h]
  refine iff.2 ⟨p, 1 - c, ?_, ?_⟩
  · linarith [(b.comp a).rk_ker_add_range, k ▸ (1 - c).rk_ker_add_range, rk_mono (show (b.comp a).range ≤ b.range from fun x => by simp; grind)]
  rw [k, ← preact_twist, show (b.comp a).ker = a.preimage b.ker by ext; simp, ← preact_sub]
  exact fun x h => (mem_preact _).2 (l (by simpa [mem_preact, -preact_sub, -preact_twist] using h))

protected theorem relImage (h : Near e X Y) (R : K.Mod (ι ⊕ κ)) : Near e (R.relImage X) (R.relImage Y) := by
  simpa [Lin.Sub.relImage, Lin.Map.submodulePreimage, inf_comm] using ((h.approxInclusion_preact (.ofMat .fst)).inf R).act (.ofMat .snd)

protected theorem relPreimage (h : Near e X Y) (R : K.Mod (κ ⊕ ι)) : Near e (R.relPreimage X) (R.relPreimage Y) := by
  simpa [Lin.Sub.relPreimage, Lin.Map.submodulePreimage, inf_comm] using ((h.approxInclusion_preact (.ofMat .snd)).inf R).act (.ofMat .fst)

theorem finsetSup [Fintype α] {X : α → K.Mod ι} (h : ∀ i, Near e (X i) Y) : Near ((Fintype.card α : ℝ) • e) (univ.sup X) Y := by
  rw [← card_univ]; generalize (univ : Finset α) = s
  induction s using cons_induction with
  | empty => simpa using of_le bot_le
  | cons i s _ ih => simpa [add_smul, add_comm] using (h i).sup ih

theorem near_of_excess_le₂ (p : 0 ≤ e.1) (h : exc A B ≤ e.2) : Near e (sub A) (sub B) := by
  obtain ⟨a, m, fix, -⟩ := exists_proj_act ⊥ B
  refine ⟨p, (1 - a).image A, ?_, ?_⟩
  · grw [Lin.Map.rk_image, ← h, show B ≤ (1 - a).ker from fun x h => by simp [fix x h]]
  rw [twist_sub, ← Hom.map_sup, sub_le_sub_iff_le]
  exact fun x h => Lin.Sub.mem_sup.2 ⟨_, m x, _, Lin.Map.mem_image.2 ⟨x, h, rfl⟩, by simp⟩

theorem excess_span_le_of_near (h : Near e X Y) : exc (span X) (span Y) ≤ e.2 := by
  obtain ⟨E, r, l⟩ := h.spec
  grw [show span X ≤ span Y ⊔ E by simpa using l.within.span_le, excess_sup_le₂, excess_le_rk₂ E, r]; simp

theorem rk_le (h : Near e X Y) : rk (span X) ≤ rk (span Y) + e.2 := by linarith [h.excess_span_le_of_near, rk_le_rk_add_excess (span X) (span Y)]

theorem of_out (w : X ≲ ball 0) (p : 0 < e.1) (l : e.1 ≤ t) (h : out t X Y ≤ e.1 * e.2) : Near e X Y := by
  obtain ⟨E, -, k, r⟩ := exists_generators (twist e.1 X) Y
  refine ⟨p.le, span E, le_of_mul_le_mul_left ?_ p, by grw [k, ← span_le_iff.1 le_rfl]⟩
  grw [r, le_len_sup_twist _ _ p.le, ← h]
  exact len_mono_right _ (by grw [twist_le_twist l le_rfl])

theorem out_le (h : Near e X Y) (p : 0 ≤ t) : out t X Y ≤ len X (twist e.1 X) + t * e.2 := by
  obtain ⟨q, a, r, k⟩ := iff.1 h
  have w {Z} : twist e.1 X ≲ twist t (twist e.1 X) ⊔ Z := (within_twist ..).trans_le le_sup_left
  refine (len_triangle X (twist e.1 X) _ (within_twist ..) (w.trans_le (sup_le (by grw [twist_le X q]; exact le_sup_right) bot_le))).trans (add_le_add le_rfl ?_)
  refine le_trans ?_ ((len_le_mul_rk (Y := a.act (twist e.1 X)) p le_rfl).trans (by grw [span_act, le_top (a := span _), r]))
  rw [← act_twist, len_act_act _ _ _ w, ← len_inf' _ (_ ⊔ sub a.ker), sup_inf_assoc_of_le _ (twist_le _ p)]
  exact len_mono_right _ (by grw [inf_comm, k, twist_le X q, sup_comm]) w

end Near
end SteinbergForms.Crossing.Diagonal
