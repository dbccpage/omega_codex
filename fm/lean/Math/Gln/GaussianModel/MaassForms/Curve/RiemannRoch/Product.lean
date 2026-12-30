import Gln.GaussianModel.MaassForms.Curve.MarkedSections

noncomputable section

namespace Maass.Roch

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Function Divisor

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {ι κ : Type} [Finite ι] [Finite κ]
  {C : Curve Ω G P} (v : C.Var) {T T' : Frame Ω G P} {E : Divisor G P} {A S X Y Z : Ω.Sub ι} {ε r c : ℝ} {M : Marking Ω G P ι}

theorem excess_sections_div_rk_le (m : T ∈ v.frames) (a : On T.sitesᶜ A) {R : Set Site} (cR : R.Countable) (d : Disjoint R T.sites) (o : On Rᶜ A) (p : 0 < ε) :
    ∃ δ > 0, ∀ Q S V, v.const Q → On R Q → 0 < rk Q → v.const S → S ≤ Q.pow ι → S ≤ (T.K 0).pow ι → On T.sitesᶜ V → V ≤ Q.pow ι →
      Sec T v.pt S V → exc V A / rk Q ≤ δ → exc S (v.Γ T A) / rk Q ≤ ε := by
  refine ((approx_Γ v m a).excess_le_of_section p).imp fun δ => .imp_right fun h Q S V q oQ z s l k f le sec e => ?_
  obtain ⟨L, cL, oS, oV, oA, oT⟩ := Site.exists_large ((eventually_on S).and ((eventually_on V).and ((eventually_on A).and
    (Site.eventually_subset T.countable))))
  obtain ⟨c, i, new⟩ := v.rich.exists_cancel (Class.bot _) q (bot_lt_iff_ne_bot.2 (rk_eq_zero.not.1 z.ne')) cR (by simp) oQ cL
  have sub := (d.union_left (new.mono_right oT)).subset_compl_left
  have t (E) : On (R ∪ c.new)ᶜ ((T.K E).pow ι) := Class.pow _ (On.mono (T.on_K E) sub)
  have b : On (R ∪ c.new)ᶜ A := Set.compl_union .. ▸ On.inter o (On.compl oA new)
  have ex {X Y : Ω.Sub ι} (x : On L X) (l : X ≤ Q.pow ι) (y : On (R ∪ c.new)ᶜ Y) : exc (c.down X) Y = exc X Y / rk Q := by
    rw [c.excess_down_left_eq_div (On.compl x new) y, inf_eq_left.2 l, pow_bot, sup_bot_eq, rk_bot, sub_zero]
  rw [← ex oS l (On.mono (on_Γ v T b) (Set.union_subset sub le_rfl))]
  refine h _ (c.down V) (i.down (Class.bot _) s) ((c.down_mono k).trans_eq (c.down_off (t 0))) (sec.of_excess_le_mul (rk Q - rk (⊥ : Ω.Sub Unit))⁻¹ fun E => ?_)
    (c.on_down_of_subset f d.subset_compl_right (new.mono_right oT).subset_compl_right) ((ex oV le b).trans_le e)
  rw [← c.down_sup_off (On.compl oV new) (t E) le]
  exact c.excess_down_le (On.compl oS new) (Class.sup _ (On.compl oV new) (On.mono (t E) (by simp)))

theorem Level.excess_le_excess_div {v : C.Var} {g} (h : Level v T Z g) (val : Val T v.pt Z X) (p : 0 < T.width) (q : 0 < r) (e : ∀ t ∈ Set.Ioc 0 r, g t = t * c)
    (s : v.const S) (sec : Sec T v.pt (Z ⊓ S) Y) (o : On T.sitesᶜ Y) : exc X Y ≤ exc Z S / T.unit / r := by
  have t := (((tendsto_mass_thin.mul_const (Nat.card ι : ℝ)).add_const (exc Z S / T.unit)).div_const r).add sec
  rw [zero_mul, zero_add, add_zero] at t
  refine le_of_tendsto_of_tendsto (val.tendsto p o) t ((thin_Ioo q).mono fun α i => (valueExcess_triangle _).trans (add_le_add ?_ le_rfl))
  have := h.deviation_le (Class.inf _ h.const s) inf_le_left q i.1
  rwa [e _ ⟨i.1, i.2.le⟩, e r ⟨q, le_rfl⟩, mul_div_cancel_left₀ _ q.ne', mul_div_cancel_left₀ _ i.1.ne', sub_self, zero_add, excess_self_inf₂] at this

variable (m : T ∈ v.frames) (m' : T' ∈ v.frames) (d : Disjoint T.sites T'.sites)
include m m' d

theorem small_sections (b : v.Div E) (p : 0 < E.mass) (e : E.mass = T.width) (k : v.IsMarking M) (z : v.const Z) (l : X ≤ (T.K 0).pow ι)
    (x : On T'.sitesᶜ X) (a : On T.sitesᶜ A) (a' : On T'.sitesᶜ A) (s' : Sec T' v.pt Z X) (s : Sec T v.pt X A)
    (h : Small fun α => exc Z (T'.marks M ⊓ (T.K (cut E α)).pow ι ⊔ (diag v T T' α).pow ι)) :
    Small fun α => exc Z (v.Γ T' A ⊓ T'.marks M ⊔ (diag v T T' α).pow ι) := by
  let Y α := (Z ⊔ (diag v T T' α).pow ι) ⊓ (T'.marks M ⊓ (T.K (cut E α)).pow ι)
  have y (α) : Y α ≤ T'.marks M := inf_le_right.trans inf_le_left
  have f (E) : On T'.sitesᶜ (T.K E) := On.compl (T.on_K E) d.symm
  refine (h.add (g := fun α => exc (Y α) (v.Γ T' A)) fun η q => ?_).mono (.of_forall fun α => ?_)
  · obtain ⟨δ, pos, h⟩ := excess_sections_div_rk_le v m' a' T.countable d a (div_pos q T.unit_pos)
    filter_upwards [thin_cut p, thin_mass_pos, s.small pos] with α i n j
    have c := const_diag v m m' α; have := const_marks m' k; have r := v.const_K m (b.mono (cut_le E α))
    have n := mul_pos T.unit_pos n
    have := h _ (Y α) (value v T α (cut E α) X) r (T.on_K _)
    rw [rk_K_cut (i.trans e), excess_value v (b.mono (cut_le E α)) (i.trans e) l a, div_le_iff₀ n (a := _ / _), ← mul_assoc,
      div_mul_cancel₀ _ T.unit_pos.ne', value] at this
    exact this n (by unfold Y; in_class) (inf_le_right.trans inf_le_right) ((y α).trans marks_le) (by in_class) inf_le_right
      ((s'.sup (sec_diag v m m' d α).pow).inf (.of_le inf_le_right) (by in_class) (by in_class)) j
  · have a := excess_sup_right_le (Y α) (v.Γ T' A ⊓ T'.marks M) ((diag v T T' α).pow ι)
    rw [excess_inf_of_le₂ (y α)] at a
    refine (excess_triangle₄ _ (Y α ⊔ (diag v T T' α).pow ι) _).trans (add_le_add ?_ a)
    unfold Y; rw [inf_sup_assoc_of_le _ le_sup_right, inf_comm (Z ⊔ _), excess_inf_of_le₂ (S := Z) le_sup_left]

theorem sec_of_small {g} (b : v.Div E) (h : Level v (T'.sub E) Z g) (val : Val (T'.sub E) v.pt Z X) (p : 0 < (T'.sub E).width) (q : 0 < r)
    (e : ∀ t ∈ Set.Ioc 0 r, g t = t * c) (s : v.const S) (sec : Sec T' v.pt S Y) (o : On T'.sitesᶜ Y)
    (small : Small fun α => exc Z (S ⊔ (diag v T T' α).pow ι)) : Sec T v.pt X Y := .of_small fun ε z => by
  have := T.unit_pos; have := T'.unit_pos
  filter_upwards [small (ε * T.unit * r * T'.unit) (by positivity)] with α l
  have f : On T'.sitesᶜ (Y ⊔ (T.K (α.about v.pt)).pow ι) := Class.sup _ o (Class.pow _ (On.compl (T.on_K _) d.symm))
  refine div_le_of_le_mul₀ (cell_nonneg T α) z.le ((h.excess_le_excess_div val p q e (Class.sup _ s (Class.pow _ (const_diag v m m' α))) ?_ f).trans ?_)
  · exact .of_bound (sec.sup (sec_diag v m m' d α).pow) fun β =>
      (valueExcess_subframe (inf_le_left.trans (by simpa using h.le)) f (v.disjoint_about b β)).trans_le (valueExcess_mono inf_le_right le_rfl)
  · rw [Frame.sub_unit, div_le_iff₀ q, div_le_iff₀ T'.unit_pos]; linarith

theorem tens_le_of_frames {N : Marking Ω G P κ} {L : Marking Ω G P (ι × κ)} {B : Ω.Sub κ} {R R' : Set Site}
    (k : v.IsMarking M) (n : v.IsMarking N) (l : v.IsMarking L)
    (h : ∀ p ∈ L, ∃ m ∈ insert (0, ⊥) M, ∃ n ∈ insert (0, ⊥) N, p = (m.1 + n.1, m.2.left κ ⊔ n.2.right ι))
    (a : v.field A) (b : v.field B) (oA : On R A) (oB : On R' B) (oM : ∀ m ∈ M, On R m.2) (oN : ∀ m ∈ N, On R' m.2) (apart : Disjoint R R')
    (f : Disjoint T.sites (R ∪ R')) (f' : Disjoint T'.sites (R ∪ R')) (p : 0 < T.width) {s : ℝ} (q : 0 < s) (w : s < T'.width - T.width) :
    (v.markedStep M A s).tens (v.markedStep N B T.width) ≤ v.markedStep L (A.tens B) T'.width := by
  obtain ⟨E, div, e, free⟩ := exists_free v k (sub_le_self T'.width p.le)
  rw [sub_right_inj] at e
  have w' : s < (T'.sub E).width := by rwa [Frame.sub_width, e]
  have oX := on_stepm v k a oA oM s
  have o₁ := On.compl (On.inl oX) f'
  have o₂ m i := On.compl (On.inl (oM m i)) f'
  have lev := level_Γ v (v.sub_mem m' div) o₁ k o₂
  have val' := val_Γ v k (field_stepm v k a s) (v.sub_mem m' div) o₁ o₂
  rw [stepm_stepm v k a, min_eq_left w'.le] at val'
  have val := val_Γ v n b m (On.compl (On.inr oB) f) fun m i => On.compl (On.inr (oN m i)) f
  set S' := v.Γ (T'.sub E) (v.markedStep M A s) ⊓ (T'.sub E).marks M
  set S := v.Γ T B ⊓ T.marks N
  have oS' : On (T'.sites ∪ R) S' := Class.inf _ (on_Γ v (T'.sub E) oX) (on_marks Set.subset_union_left fun m i => On.inr (oM m i))
  have oS : On (T.sites ∪ R') S := Class.inf _ (on_Γ v _ oB) (on_marks Set.subset_union_left fun m i => On.inr (oN m i))
  have sep : Disjoint (T'.sites ∪ R) (T.sites ∪ R') := by
    rw [Set.disjoint_union_right] at f f'; exact (d.symm.union_right f'.2).union_left (f.1.symm.union_right apart)
  have i := On.indep oS' oS sep
  have j := On.indep (On.inr oX) oS sep
  have off := On.compl oS (sep.mono_left Set.subset_union_left)
  have lev := lev.tens (Class.inf _ (const_Γ ..) (const_marks m n)) i off
  have val' := val'.tens i j off
  have val := (val.tens j.symm (On.indep (on_stepm v n b oB oN _) oX apart.symm) (On.compl (On.inl oX) f)).reindex (.prodComm κ ι)
  rw [tens_comm, tens_comm] at val
  have oL : ∀ m ∈ L, On (R ∪ R') m.2 := fun p z => by
    obtain ⟨m, x, n, y, rfl⟩ := h p z
    exact Class.sup _ (Class.left _ (On.inl (x.elim (· ▸ Class.bot _) (oM m)))) (Class.right _ (On.inr (y.elim (· ▸ Class.bot _) (oN n))))
  have oL' m i := On.compl (oL m i) f'
  have oP : On (R ∪ R') (A.tens B) := Class.tens _ (On.inl oA) (On.inr oB)
  have goal := val_Γ v l (Class.tens _ a b) m' (On.compl oP f') oL'
  have right : ∀ n ∈ insert (0, ⊥) N, S'.tens S ≤ n.2.right ι ⊔ (T.K n.1).pow _ := fun n y => by
    rw [← pow_right, ← right_sup]
    exact inf_le_right.trans (right_mono (y.elim (· ▸ le_sup_of_le_right (inf_le_right.trans marks_le)) ((le_marks.1 inf_le_right).2 n)))
  have left (α) : ∀ n ∈ insert (0, ⊥) M, S'.tens S ≤ n.2.left κ ⊔ (T'.K (cut E α + n.1)).pow _ := fun n y => by
    have z : S' ≤ n.2 ⊔ ((T'.sub E).K n.1).pow ι := y.elim (· ▸ le_sup_of_le_right (inf_le_right.trans marks_le)) ((le_marks.1 inf_le_right).2 n)
    rw [← pow_left, ← left_sup]
    exact inf_le_left.trans (left_mono (z.trans (sup_le_sup_left (pow_mono (T'.K_anti (add_le_add (cut_le E α) le_rfl))) _)))
  refine excess_eq_zero₂.1 (tendsto_nhds_unique (val.tendsto p (On.compl (on_stepm v l (Class.tens _ a b) oP oL _) f)) ?_)
  refine sec_of_small v m m' d (c := rk (v.markedStep M A s) * rk S) div lev val' (q.trans w') (sub_pos.2 w') (fun t z => ?_)
    (Class.inf _ (const_Γ ..) (const_marks m' l)) goal.sec goal.off ?_
  · rw [h0m_stepm_of_ge v k a w'.le, h0m_stepm_of_ge v k a (le_sub_comm.1 z.2)]; ring
  refine small_sections v m m' d div (e ▸ p) e l lev.const val.le val'.off (On.compl oP f) (On.compl oP f')
    (Tendsto.congr (fun α => valueExcess_subframe (by simpa using lev.le) val'.off (v.disjoint_about div α)) val'.sec)
    (val.sec.mono le_rfl (tens_mono (stepm_le v a _) (stepm_le v b _))) ?_
  refine small_marks v m m' d (X := fun _ => S'.tens S) (e ▸ p) e (by linarith) l.finite (fun m i => ⟨On.compl (oL m i) f, oL' m i⟩)
    (fun _ => by simpa using right _ (.inl rfl)) (fun α => by simpa using left α _ (.inl rfl)) fun p z => ?_
  obtain ⟨m, x, n, y, rfl⟩ := h p z
  exact ⟨n.1, m.1, add_comm .., fun _ => (right n y).trans (sup_le_sup_right le_sup_right _), fun α => (left α m x).trans (sup_le_sup_right le_sup_left _)⟩

end Roch

namespace Curve

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {ι κ : Type} [Finite ι] [Finite κ]
  {C : Curve Ω G P} {M : Marking Ω G P ι} {N : Marking Ω G P κ} {L : Marking Ω G P (ι × κ)} {A : Ω.Sub ι} {B : Ω.Sub κ} {R : Set Site}

theorem Var.markedStep_tens_le (v : C.Var) (k : v.IsMarking M) (n : v.IsMarking N) (l : v.IsMarking L)
    (h : ∀ p ∈ L, ∃ m ∈ insert (0, ⊥) M, ∃ n ∈ insert (0, ⊥) N, p = (m.1 + n.1, m.2.left κ ⊔ n.2.right ι))
    (a : v.field A) (b : v.field B) (oA : On R A) (oB : On Rᶜ B) (oM : ∀ m ∈ M, On R m.2) (oN : ∀ m ∈ N, On Rᶜ m.2) (s t : ℝ) :
    (v.markedStep M A s).tens (v.markedStep N B t) ≤ v.markedStep L (A.tens B) (s + t) := by
  obtain p | p := le_or_gt s 0; · simp [Roch.stepm_of_nonpos v p]
  obtain q | q := le_or_gt t 0; · simp [Roch.stepm_of_nonpos v q]
  obtain ⟨U, c, x, y⟩ := Roch.exists_sites k.finite A
  obtain ⟨V, c', x', y'⟩ := Roch.exists_sites n.finite B
  have c : (R ∩ U ∪ Rᶜ ∩ V).Countable := (c.mono Set.inter_subset_right).union (c'.mono Set.inter_subset_right)
  obtain ⟨T, m, rfl, f⟩ := v.exists_frame t c
  obtain ⟨T', m', w, f'⟩ := v.exists_frame (s + T.width) (T.countable.union c)
  rw [Set.disjoint_union_right] at f'
  refine le_of_tendsto (x := 𝓝[<] s) (tendsto_tens ((v.tendsto_markedStep_left k a s).mono_left (nhdsWithin_mono _ Set.Iio_subset_Iic_self)) tendsto_const_nhds) ?_
  filter_upwards [Ioo_mem_nhdsLT p] with r i
  exact w ▸ Roch.tens_le_of_frames v m m' f'.1.symm k n l h a b (On.inter oA x) (On.inter oB x') (fun m i => On.inter (oM m i) (y m i))
    (fun m i => On.inter (oN m i) (y' m i)) (disjoint_compl_right.mono Set.inter_subset_left Set.inter_subset_left) f f'.2 q i.1 (by linarith [i.2])

end Curve

end Maass
