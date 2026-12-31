import Gln.GaussianModel.Foundations.Zeros.Crossings.TriangleRule
import Gln.GaussianModel.Foundations.Sheaves.MonoidAction
import Gln.GaussianModel.Foundations.Sites.Packing

noncomputable section
namespace GaussianFoundations.Cross
open Filter Topology Rules Square Sheaf Lin.Sub
variable {L : Lin} [World L] [Sheaves L] {Z : Flow} {C : Square L Z} {B B' X Y : L.Sub Unit} {I J : L.Sheaf Unit} {w : ℝ} {S : Set Site}

macro "lies" : tactic => `(tactic| repeat' first
  | with_reducible first | assumption | apply Class.inf | apply Class.sup
  | ((with_reducible apply lies_sheaf); member))

theorem height_inf_sheaf (a : Sheaf.Apart I (sheaf X)) (b : Bdl X) : height (I ⊓ sheaf X) = rk X * height I + rk (sat I) * ht X := by
  rw [← mul_sheaf a, height_mul a, sat_sheaf b, height_sheaf b]

theorem height_sup_sheaf (a : Sheaf.Apart I (sheaf X)) (b : Bdl X) : height (I ⊔ sheaf X) = (1 - rk X) * height I + (1 - rk (sat I)) * ht X := by
  linarith [height_inf_sheaf a b, height_sup_add_inf I (sheaf X), height_sheaf b]

theorem sheaf_sup_indep (i : Indep X Y) (x : Bdl X) (y : Bdl Y) : sheaf (X ⊔ Y) = sheaf X ⊔ sheaf Y := by
  have e : sat (sheaf X ⊔ sheaf Y) = X ⊔ Y := by simp [x, y]
  rw [← e, sheaf_sat_eq_iff, e, height_sup_sheaf (apart_sheaf i) y, i.ht_sup x y, height_sheaf x, sat_sheaf x]

theorem exists_frame (C : Square L Z) (c : S.Countable) : ∃ e₁ e₂ e₃ : L.Sub Unit, (C.Const ⊓ On Sᶜ) e₁ ∧ (C.Const ⊓ On Sᶜ) e₂ ∧
    (C.Const ⊓ On Sᶜ) e₃ ∧ IsCompl e₁ e₂ ∧ IsCompl e₁ e₃ ∧ IsCompl e₂ e₃ := by
  obtain ⟨Φ, p, k, o⟩ := C.ample.exists_packing (Unit ⊕ Unit) c
  have m (f : Mat (Unit ⊕ Unit) Unit) : (C.Const ⊓ On Sᶜ) (pack Φ (ker f)) := Class.pack _ ⟨k, o⟩ (Class.comap _ (Class.bot _))
  have h (f g : Mat (Unit ⊕ Unit) Unit) (i : ker f ⊓ ker g = (⊥ : L.Sub _)) (s : ker f ⊔ ker g = (⊤ : L.Sub _)) :
      IsCompl (pack Φ (ker f)) (pack Φ (ker g)) := by
    have j (f : Mat (Unit ⊕ Unit) Unit) : Indep (ker f) (packBase Φ) := Indep.of_apart (Class.comap _ (Class.bot _))
    exact .of_eq (by rw [← p.packs.pack_inf, i, p.packs.pack_bot]) (by rw [← p.packs.pack_sup (j f) (j g), s, p.packs.pack_top])
  refine ⟨_, _, _, m .fst, m .snd, m (.fst - .snd), h _ _ ?_ ?_, h _ _ ?_ ?_, h _ _ ?_ ?_⟩
  any_goals (show _ ⊓ _ = _; ext x; simp [funext_iff, sub_eq_zero, Unique.forall_iff] <;> grind)
  all_goals refine eq_top_iff.2 fun x _ => Lin.Sub.mem_sup.2 ?_
  · exact ⟨Sum.elim 0 fun _ => x (.inr ()), by simp [funext_iff], _, by simp [funext_iff], add_sub_cancel _ x⟩
  · exact ⟨Sum.elim 0 fun _ => x (.inr ()) - x (.inl ()), by simp [funext_iff], _, by simp [funext_iff], add_sub_cancel _ x⟩
  · exact ⟨Sum.elim (fun _ => x (.inl ()) - x (.inr ())) 0, by simp [funext_iff], _, by simp [funext_iff], add_sub_cancel _ x⟩

theorem mix_eq {α : Type*} [Lattice α] [OrderBot α] [IsModularLattice α] {a b e f : α} (l : a ≤ e) (l' : b ≤ f) (d : e ⊓ f = ⊥) :
    (a ⊔ f) ⊓ (b ⊔ e) = a ⊔ b := by
  rw [sup_inf_assoc_of_le _ (le_sup_of_le_right l), inf_comm, sup_inf_assoc_of_le _ l', d, sup_bot_eq]

theorem exists_mix (c : S.Countable) (r : C.Reg B) (r' : C.Reg B') (b : Bdl B) (b' : Bdl B') (o : On S B) (o' : On S B') :
    ∃ M X : L.Sub Unit, C.Reg M ∧ Bdl M ∧ C.Const X ∧ On Sᶜ X ∧ rk X = 1 / 2 ∧ sheaf M ⊔ sheaf X = sheaf B ⊔ sheaf B' ⊔ sheaf X ∧
      (∀ w, h1 ⊥ M w ≤ (h1 ⊥ B w + h1 ⊥ B' w) / 2) ∧ ∃ T ⊆ Sᶜ, T.Countable ∧ ∀ F : Factor C, Disjoint T F.sites →
        On F.sitesᶜ B → On F.sitesᶜ B' → On F.sitesᶜ M ∧ F.Γ M ⊔ X = F.Γ B ⊔ F.Γ B' ⊔ X := by
  obtain ⟨e, f, X, ⟨ce, oe⟩, ⟨cf, of⟩, ⟨cx, ox⟩, ef, ex, fx⟩ := exists_frame C c
  have be := C.subbundle_of_const ce; have bf := C.subbundle_of_const cf; have bx := C.subbundle_of_const cx
  have rk' {e f : L.Sub Unit} (h : IsCompl e f) : rk e + rk f = 1 := by simp [← rk_sup_add_inf, h.sup_eq_top, h.inf_eq_bot, rk_bot]
  have r₁ := rk' ef; have r₂ := rk' ex; have r₃ := rk' fx
  obtain ⟨T, s, cT, oT⟩ := On.exists_countable_family (S := Sᶜ) (X := ![e, f, X]) (by simp [Fin.forall_fin_succ, oe, of, ox])
  have te : On T e := oT 0; have tf : On T f := oT 1; have tx : On T X := oT 2
  have tB := On.mono o (Set.subset_compl_comm.1 s); have tB' := On.mono o' (Set.subset_compl_comm.1 s)
  have ind {B e : L.Sub Unit} (o : On Tᶜ B) (te : On T e) : Indep B e := (On.indep_compl te o).symm
  have key {B e f : L.Sub Unit} (o : On Tᶜ B) (te : On T e) (tf : On T f) (h : IsCompl e f) : B ⊓ e ⊔ f = B ⊔ f := by
    refine le_antisymm (by gcongr; exact inf_le_left) (sup_le ?_ le_sup_right)
    have := (ind o te).inf_sup (ind o tf); rw [h.sup_eq_top, inf_top_eq] at this
    exact this.le.trans (by gcongr _ ⊔ ?_; exact inf_le_right)
  have key' {B e f : L.Sub Unit} (b : Bdl B) (o : On Tᶜ B) (ce : C.Const e) (cf : C.Const f) (te : On T e) (tf : On T f) (h : IsCompl e f) :
      sheaf B ⊓ sheaf e ⊔ sheaf f = sheaf B ⊔ sheaf f := by
    refine le_antisymm (by gcongr ?_ ⊔ _; exact inf_le_left) (sup_le ?_ le_sup_right)
    have := (apart_sheaf (ind o te)).mul_sup (apart_sheaf (ind o tf))
    rw [← sheaf_sup (C.const_neutral ce) (C.const_neutral cf), h.sup_eq_top, sheaf_top, mul_top] at this
    exact this.le.trans (sup_le_sup (mul_le_inf ..) ((mul_le_inf ..).trans inf_le_right))
  have mix {B B' : L.Sub Unit} (o : On Tᶜ B) (o' : On Tᶜ B') : (B ⊔ f) ⊓ (B' ⊔ e) = B ⊓ e ⊔ B' ⊓ f := by
    rw [← key o te tf ef, ← key o' tf te ef.symm, mix_eq inf_le_right inf_le_right ef.inf_eq_bot]
  refine ⟨(B ⊔ f) ⊓ (B' ⊔ e), X, by member, by member, cx, ox, by linarith, ?_, fun w => ?_, T, s, cT, fun F d o o' => ?_⟩
  · rw [sheaf_inf (by member) (by member), sheaf_sup_indep (ind tB tf) b bf, sheaf_sup_indep (ind tB' te) b' be, ← key' b tB ce cf te tf ef,
      ← key' b' tB' cf ce tf te ef.symm, mix_eq inf_le_right inf_le_right (by rw [← sheaf_inf be bf, ef.inf_eq_bot, sheaf_bot]),
      sup_sup_distrib_right, key' b tB ce cx te tx ex, key' b' tB' cf cx tf tx fx, ← sup_sup_distrib_right]
  · have h {B e : L.Sub Unit} (b : Bdl B) (c : C.Const e) (i : Indep B e) : h1 ⊥ (B ⊓ e) w = rk e * h1 ⊥ B w := by
      simpa [rk_bot] using ((adds_sub_sub b (C.subbundle_of_const c) i).alike_left (Class.bot _) (C.const_neutral c)).h1_eq w
    grw [mix tB tB', h1_sup (by member) (by member), h b ce (ind tB te), h b' cf (ind tB' tf), show rk e = 1 / 2 by linarith, show rk f = 1 / 2 by linarith]
    linarith
  · have := On.compl te d.symm; have := On.compl tf d.symm
    have g := F.on_Γ d.subset_compl_left tB; have g' := F.on_Γ d.subset_compl_left tB'
    refine ⟨by member, ?_⟩
    rw [F.Γ_inf, sup_comm B, sup_comm B', F.Γ_sup_const (ind tB tf).symm, F.Γ_sup_const (ind tB' te).symm, sup_comm f, sup_comm e, mix g g',
      sup_sup_distrib_right, key g te tx ex, key g' tf tx fx, ← sup_sup_distrib_right]

theorem generate (F : Factor C) (b : Bdl B) (b' : Bdl B') (p : 0 ≤ w) (l : w ≤ F.width) (o : F.Off B := by member) (o' : F.Off B' := by member) :
    F.width * exc (F.Γ (B ⊔ B')) (F.Γ (B ⊔ B') ⊓ F.T w ⊔ (F.Γ B ⊔ F.Γ B')) ≤ h1 ⊥ B w + h1 ⊥ B' w := by
  obtain ⟨S, c, s, s', sF⟩ := Site.exists_large ((eventually_on B).and ((eventually_on B').and (Site.eventually_subset F.countable)))
  obtain ⟨M, X, r, bM, cx, ox, half, e, h, T, sT, -, H⟩ := exists_mix c o.1 o'.1 b b' s s'
  obtain ⟨oM, eΓ⟩ := H F (Set.disjoint_of_subset sT sF disjoint_compl_left) o.2 o'.2
  have := F.lead r bM oM cx (On.mono ox (Set.compl_subset_compl.2 sF)) p l le_rfl
  have e : M ⊔ X = B ⊔ B' ⊔ X := by simpa [b, b', bM, C.subbundle_of_const cx] using congrArg (sat ·) e
  rw [F.T_width, inf_top_eq, exc, exc, e, ← sup_assoc, eΓ, sup_right_comm _ X, sup_comm X, (On.indep_compl (by member) ox).rk_sup,
    (On.indep_compl (X := _ ⊔ F.T w) (by member) ox).rk_sup, (On.indep_compl (X := F.T w) (by member) ox).rk_sup, half] at this
  have le : F.Γ B ⊔ F.Γ B' ≤ F.Γ (B ⊔ B') := sup_le (F.Γ_mono le_sup_left) (F.Γ_mono le_sup_right)
  have off : F.Off (B ⊔ B') := ⟨Class.sup _ o.1 o'.1, Class.sup _ o.2 o'.2⟩
  have a := rk_sup_add_inf (F.Γ B ⊔ F.Γ B') (F.Γ (B ⊔ B') ⊓ F.T w)
  rw [← inf_assoc, inf_eq_left.2 le, sup_comm] at a
  have g := h0_le_add (isSubbundlePair_bot₂ (Class.sup _ b b')) l
  rw [← F.rk_Γ _ off, ← F.rk_Γ_T _ l off, rk_bot] at g
  rw [excess_of_ge₂ (sup_le inf_le_left le)]
  linarith [h w, congrArg (F.width * ·) a, congrArg (F.width * ·) (rk_sup_add_inf (F.Γ B ⊔ F.Γ B') (F.T w))]

def Sec (I : L.Sheaf Unit) (N : Factor C → L.Sub Unit) : Prop :=
  ∃ t : Finset (L.Sub Unit), (∀ B ∈ t, C.Reg B ∧ Bdl B) ∧ I = t.sup sheaf ∧ ∀ᶠ F in wide C, N F = t.sup F.Γ

variable {N N' : Factor C → L.Sub Unit}

theorem Sec.of (C : Square L Z) (b : Bdl B) (r : C.Reg B := by member) : Sec (sheaf B) fun F : Factor C => F.Γ B := ⟨{B}, by simp [r, b]⟩

theorem Sec.const (c : C.Const X) : Sec (sheaf X) fun _ : Factor C => X :=
  ⟨{X}, by simp [C.const_reg c, C.subbundle_of_const c], by simp, (wide_off X).mono fun F o => by simp [F.Γ_const c o]⟩

theorem Sec.sup : Sec I N → Sec J N' → Sec (I ⊔ J) fun F => N F ⊔ N' F := fun ⟨t, h, e, k⟩ ⟨t', h', e', k'⟩ => by
  classical exact ⟨t ∪ t', Finset.forall_mem_union.2 ⟨h, h'⟩, by rw [e, e', Finset.sup_union], (k.and k').mono fun F h => by simp [h, Finset.sup_union]⟩

theorem tendsto_ht (r : C.Reg B) (b : Bdl B) : Tendsto (fun F => F.width * (rk B - rk (F.Γ B))) (wide C) (𝓝 (ht B)) := by
  have := ((tendsto_h1 (isSubbundlePair_bot₂ b)).comp (tendsto_width (C := C))).const_sub (ht B)
  rw [sub_zero] at this
  exact this.congr' ((wide_off B).mono fun F o => by simp only [mul_sub, F.rk_Γ B, h0_eq, Function.comp]; ring)

theorem Sec.height (h : Sec I N) : Tendsto (fun F => F.width * (rk (sat I) - rk (N F))) (wide C) (𝓝 (height I)) := by
  classical
  obtain ⟨t, h, e, k⟩ := h
  obtain ⟨S, c, o⟩ := Site.exists_large (t.eventually_all.2 fun B _ => eventually_on B)
  obtain ⟨M, X, r, b, cx, ox, lt, eM, kM⟩ : ∃ M X : L.Sub Unit, C.Reg M ∧ Bdl M ∧ C.Const X ∧ On Sᶜ X ∧ rk X < 1 ∧
      sheaf M ⊔ sheaf X = t.sup sheaf ⊔ sheaf X ∧ ∀ᶠ F in wide C, F.Γ M ⊔ X = t.sup F.Γ ⊔ X := by
    clear e k
    induction t using Finset.induction with
    | empty => exact ⟨⊥, ⊥, Class.bot _, Class.bot _, Class.bot _, Class.bot _, by simp [rk_bot], by simp, by simp⟩
    | insert B t _ ih =>
      rw [Finset.forall_mem_insert] at h o
      obtain ⟨M, X, r, b, cx, ox, lt, e, k⟩ := ih h.2 o.2
      obtain ⟨S', c', oM, oX, s⟩ := Site.exists_large ((eventually_on M).and ((eventually_on X).and (Site.eventually_subset c)))
      obtain ⟨M', X', r', b', cx', ox', half, e', -, T, -, cT, H⟩ := exists_mix c' h.1.1 r h.1.2 b (On.mono o.1 s) oM
      refine ⟨M', X' ⊔ X, r', b', Class.sup _ cx' cx, Class.sup _ (On.mono ox' (Set.compl_subset_compl.2 s)) ox, ?_, ?_, ?_⟩
      · rw [(On.indep_compl oX ox').symm.rk_sup, half]; linarith
      · rw [sheaf_sup (C.const_neutral cx') (C.const_neutral cx), ← sup_assoc, e', sup_right_comm, sup_assoc (sheaf B), e, Finset.sup_insert]; ac_rfl
      · filter_upwards [k, wide_disjoint cT, wide_off B, wide_off M] with F k d o o'
        rw [← sup_assoc, (H F d o o').2, sup_right_comm, sup_assoc (F.Γ B), k, Finset.sup_insert]; ac_rfl
  have bx := C.subbundle_of_const cx
  have li : Lies S I := e ▸ Class.finsetSup _ fun B m => lies_sheaf (o B m)
  rw [← e] at eM
  have eh := congrArg Sheaf.height eM
  rw [height_sheaf_sup b bx, height_sup_sheaf (Lies.apart_compl li (lies_sheaf ox)) bx, C.const_ht cx] at eh
  have er : rk (M ⊔ X) = rk (sat I ⊔ X) := by simpa [b, bx] using congrArg (rk <| sat ·) eM
  rw [(On.indep_compl (Lies.on_sat li) ox).rk_sup] at er
  have := ((tendsto_ht r b).sub (tendsto_ht (Class.inf _ r (C.const_reg cx)) (Class.inf _ b bx))).div_const (1 - rk X)
  rw [show (ht M - ht (M ⊓ X)) / (1 - rk X) = Sheaf.height I by rw [div_eq_iff (sub_pos.2 lt).ne']; linarith] at this
  refine this.congr' ?_
  filter_upwards [k, kM, wide_off X] with F k kM oX
  have i : Indep (N F) X := k ▸ On.indep_compl (S := S ∪ F.sites)
    (Class.finsetSup _ fun B m => F.on_Γ Set.subset_union_right (On.inl (o B m))) (Set.compl_union .. ▸ On.inter ox oX)
  have a := rk_sup_add_inf (F.Γ M) X
  rw [kM, ← k, i.rk_sup] at a
  rw [div_eq_iff (sub_pos.2 lt).ne', F.Γ_inf, F.Γ_const cx oX]
  linear_combination F.width * (a + er - rk_sup_add_inf M X)

theorem Sec.len (h : Sec I N) (h' : Sec J N') (s : sat I ≤ sat J) : Tendsto (fun F => F.width * exc (N F) (N' F)) (wide C) (𝓝 (Sheaf.len I J)) :=
  (h'.height.sub (h.sup h').height).congr fun F => by rw [Hom.map_sup, sup_eq_right.2 s, exc]; ring

end GaussianFoundations.Cross
