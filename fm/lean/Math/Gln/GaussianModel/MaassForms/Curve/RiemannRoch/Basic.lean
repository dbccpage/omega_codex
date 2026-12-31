import Gln.GaussianModel.MaassForms.Curve.RiemannRoch.Defs

noncomputable section

namespace Maass.Roch

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Function Divisor

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {ι κ : Type} [Finite ι] [Finite κ]
  {T : Frame Ω G P} {x : P} {α : Profile G} {E E' : Divisor G P} {S S' X Y : Ω.Sub ι} {M N : Marking Ω G P ι} {R : Set Site} {ε : ℝ}

theorem excess_sup_of_le₂ (h : Y ≤ X) : exc (S ⊔ Y) X = exc S X := by rw [exc, exc, sup_assoc, sup_eq_right.2 h]

theorem excess_inf_of_le₂ (h : S ≤ Y) : exc S (X ⊓ Y) = exc S X := by rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, inf_comm X, ← inf_assoc, inf_eq_left.2 h]

theorem excess_self_inf₂ (S X : Ω.Sub ι) : exc S (S ⊓ X) = exc S X := by rw [inf_comm, excess_inf_of_le₂ le_rfl]

theorem sup_pow_inf {Q Q' : Ω.Sub Unit} (i : Indep X Q) (j : Indep X Q') : X ⊔ (Q ⊓ Q').pow ι = (X ⊔ Q.pow ι) ⊓ (X ⊔ Q'.pow ι) := by
  simpa [iInf_bool_eq] using sup_pow_iInf (Y := X) (R := fun b => bif b then Q else Q') (by simp [i, j])

theorem indep_K (o : On T.sitesᶜ X) (E) : Indep X (T.K E) := (On.indep_compl (T.on_K E) o).symm

theorem mark_eq (T : Frame Ω G P) (E) (X : Ω.Sub ι) : T.mark E X = (X ⊔ (T.K E).pow ι) ⊓ (T.K 0).pow ι := by
  rw [Frame.mark, sup_comm X, sup_inf_assoc_of_le _ (pow_mono (T.K_le E))]

def dev (T : Frame Ω G P) (x : P) (S X : Ω.Sub ι) (α : Profile G) : ℝ := exc S (X ⊔ (T.K (α.about x)).pow ι) / (T.unit * α.mass)

theorem cell_nonneg (T : Frame Ω G P) (α : Profile G) : 0 ≤ T.unit * α.mass := mul_nonneg T.unit_pos.le α.mass_nonneg

theorem deviation_nonneg₂ : 0 ≤ dev T x S X α := div_nonneg (exc_nonneg ..) (cell_nonneg T α)

theorem jets_eq (l : S ≤ (T.K 0).pow ι) : T.jets (α.about x) S X / α.mass = dev T x S X α := by
  rw [Frame.jets, mark_eq, excess_inf_of_le₂ l, div_div, dev]

theorem valueExcess_mono (l : S ≤ S') (h : Y ≤ X) : dev T x S X α ≤ dev T x S' Y α :=
  div_le_div_of_nonneg_right (by gcongr) (cell_nonneg T α)

theorem valueExcess_eq_zero_of_le (l : S ≤ X) : dev T x S X α = 0 := by rw [dev, excess_eq_zero₂.2 (le_sup_of_le_left l), zero_div]

theorem valueExcess_triangle (X) : dev T x S Y α ≤ dev T x S X α + dev T x X Y α := by
  rw [dev, dev, dev, ← add_div, ← excess_sup_of_le₂ (S := X) le_sup_right]
  exact div_le_div_of_nonneg_right (excess_triangle₄ ..) (cell_nonneg T α)

theorem valueExcess_sup_le : dev T x (S ⊔ S') X α ≤ dev T x S X α + dev T x S' X α := by
  rw [dev, dev, dev, ← add_div]; exact div_le_div_of_nonneg_right (excess_sup_le₂ ..) (cell_nonneg T α)

theorem valueExcess_inf_le (o : On T.sitesᶜ X) (o' : On T.sitesᶜ Y) : dev T x S (X ⊓ Y) α ≤ dev T x S X α + dev T x S Y α := by
  rw [dev, dev, dev, ← add_div, inf_sup_pow (indep_K o _) (indep_K o' _)]
  exact div_le_div_of_nonneg_right (excess_inf_le₂ ..) (cell_nonneg T α)

theorem valueExcess_inf_kernel_pow (l : S ≤ (T.K 0).pow ι) : dev T x S (X ⊓ (T.K 0).pow ι) α = dev T x S X α := by
  rw [← jets_eq l, ← jets_eq l]; simp [Frame.jets, Frame.mark]

theorem excess_layer (o : On T.sitesᶜ X) (o' : On T.sitesᶜ Y) (E) :
    exc (X ⊓ (T.K 0).pow ι) (Y ⊔ (T.K E).pow ι) = exc X Y * exc (T.K 0) (T.K E) := by
  rw [excess_of_ge₂ (T.K_le E), ← exc_pow_sup_inf_pow (indep_K o _) (indep_K o _) (indep_K o' _) (indep_K o' _) (T.K_le E),
    sup_comm _ (X ⊓ _), excess_sup_of_le₂ le_sup_left, ← Frame.mark, mark_eq, excess_inf_of_le₂ inf_le_right]

theorem valueExcess_inf_kernel_le_excess (o : On T.sitesᶜ X) (o' : On T.sitesᶜ Y) : dev T x (X ⊓ (T.K 0).pow ι) Y α ≤ exc X Y := by
  refine div_le_of_le_mul₀ (cell_nonneg T α) (exc_nonneg ..) ?_
  rw [excess_layer o o']; exact mul_le_mul_of_nonneg_left (by simpa using T.excess_kernel_le 0 (α.about x)) (exc_nonneg ..)

theorem valueExcess_inf_kernel_eq_excess (o : On T.sitesᶜ X) (o' : On T.sitesᶜ Y) (h : α.mass ∈ Set.Ioo 0 T.width) : dev T x (X ⊓ (T.K 0).pow ι) Y α = exc X Y := by
  rw [dev, excess_layer o o', excess_of_ge₂ (T.K_le _), T.rk_K_of_le (by simpa using (h.1.trans h.2).le), T.rk_K_of_le (by simpa using h.2.le),
    div_eq_iff (mul_pos T.unit_pos h.1).ne', mass_zero, mass_about]; ring

theorem thin_Ioo (p : 0 < ε) : ∀ᶠ α in thin G, α.mass ∈ Set.Ioo 0 ε := thin_mass_pos.and (tendsto_mass_thin.eventually_lt_const p)

theorem deviation_le_add (l : S ≤ (T.K 0).pow ι) (o : On T.sitesᶜ X) (o' : On T.sitesᶜ Y) : dev T x S Y α ≤ dev T x S X α + exc X Y :=
  (valueExcess_triangle _).trans (add_le_add (valueExcess_inf_kernel_pow l).le (valueExcess_inf_kernel_le_excess o o'))

theorem valueExcess_le_card (l : S ≤ (T.K 0).pow ι) : dev T x S X α ≤ Nat.card ι :=
  (valueExcess_mono (le_inf le_top l) bot_le).trans ((valueExcess_inf_kernel_le_excess (by simp) (by simp)).trans (by simp))

theorem valueExcess_subframe (l : S ≤ (T.K E).pow ι) (o : On T.sitesᶜ X) (d : Disjoint (α.about x) E) : dev (T.sub E) x S X α = dev T x S X α := by
  rw [dev, dev, Frame.sub_K, add_comm, T.K_add d, sup_pow_inf (indep_K o _) (indep_K o _), excess_inf_of_le₂ (le_sup_of_le_right l)]; rfl

theorem valueExcess_move_perm (g) : dev (T.move g) x (perm g S) (perm g X) = dev T x S X := by
  ext α; rw [dev, dev, ← (perm g).excess_hom_eq S]; simp [-Emb.excess_hom_eq]

theorem move_eq {g : Equiv.Perm Site} (h : ∀ s ∈ T.sites, g s = s) : T.move g = T :=
  Frame.ext (funext fun E => On.fixed (T.on_K E) h) rfl rfl (Site.image_of_fix h)

def Sec (T : Frame Ω G P) (x : P) (S X : Ω.Sub ι) : Prop := Tendsto (dev T x S X) (thin G) (𝓝 0)

namespace Sec

theorem of_bound {f : Profile G → ℝ} (t : Tendsto f (thin G) (𝓝 0)) (h : ∀ α, dev T x S X α ≤ f α) : Sec T x S X :=
  squeeze_zero (fun _ => deviation_nonneg₂) h t

theorem of_add {f g : Profile G → ℝ} (t : Tendsto f (thin G) (𝓝 0)) (t' : Tendsto g (thin G) (𝓝 0)) (h : ∀ α, dev T x S X α ≤ f α + g α) :
    Sec T x S X := of_bound (by simpa using t.add t') h

theorem of_small (h : ∀ ε > 0, ∀ᶠ α in thin G, dev T x S X α ≤ ε) : Sec T x S X :=
  tendsto_order.2 ⟨fun _ p => .of_forall fun _ => p.trans_le deviation_nonneg₂, fun _ p => (h _ (half_pos p)).mono fun _ l => l.trans_lt (half_lt_self p)⟩

theorem small (h : Sec T x S X) (p : 0 < ε) : ∀ᶠ α in thin G, dev T x S X α ≤ ε := Tendsto.eventually_le_const p h

theorem of_le (l : S ≤ X) : Sec T x S X := of_bound tendsto_const_nhds fun _ => (valueExcess_eq_zero_of_le l).le

theorem mono (h : Sec T x S' Y) (l : S ≤ S') (l' : Y ≤ X) : Sec T x S X := of_bound h fun _ => valueExcess_mono l l'

theorem trans (h : Sec T x S X) (h' : Sec T x X Y) : Sec T x S Y := of_add h h' fun _ => valueExcess_triangle _

theorem sup (h : Sec T x S X) (h' : Sec T x S' Y) : Sec T x (S ⊔ S') (X ⊔ Y) :=
  of_add (h.mono le_rfl le_sup_left) (h'.mono le_rfl le_sup_right) fun _ => valueExcess_sup_le

theorem inf (h : Sec T x S X) (h' : Sec T x S' Y) (o : On T.sitesᶜ X) (o' : On T.sitesᶜ Y) : Sec T x (S ⊓ S') (X ⊓ Y) :=
  of_add (h.mono inf_le_left le_rfl) (h'.mono inf_le_right le_rfl) fun _ => valueExcess_inf_le o o'

theorem of_excess_le_mul (h : Sec T x S X) {S' X' : Ω.Sub κ} (c : ℝ) (l : ∀ E, exc S' (X' ⊔ (T.K E).pow κ) ≤ exc S (X ⊔ (T.K E).pow ι) * c) :
    Sec T x S' X' := of_bound (by simpa using Tendsto.mul_const c h) fun α => by
  rw [dev, dev, div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right (l _) (cell_nonneg T α)

theorem map (h : Sec T x S X) (f : Mat ι κ) : Sec T x (S.map f) (X.map f) := h.of_excess_le_mul 1 fun E => by
  rw [mul_one]; refine le_trans ?_ (excess_map_le₃ f ..)
  rw [Lin.Sub.map_sup]; gcongr; exact map_le_iff.2 (pow_le_comap _ f)

theorem comap (h : Sec T x S X) (o : On T.sitesᶜ X) (f : Mat κ ι) : Sec T x (S.comap f) (X.comap f) := h.of_excess_le_mul 1 fun E => by
  rw [mul_one, ← comap_sup_pow (indep_K o E)]; exact excess_comap_le₄ ..

theorem pow {Q Q' : Ω.Sub Unit} (h : Sec T x Q Q') : Sec T x (Q.pow ι) (Q'.pow ι) := h.of_excess_le_mul (Nat.card ι) fun E => by
  rw [← pow_sup, excess_pow, pow_unit, mul_comm]

theorem tens (h : Sec T x S X) {Y : Ω.Sub κ} (i : Indep S Y) (j : Indep X Y) (o : On T.sitesᶜ Y) : Sec T x (S.tens Y) (X.tens Y) :=
  h.of_excess_le_mul (rk Y) fun E => by
    have := (indep_K o E).symm
    rw [← exc_tens_left_eq_mul_rk i (by indep), sup_tens j (by indep)]; gcongr
    exact inf_le_left.trans (pow_left _).le

end Sec

structure Val (T : Frame Ω G P) (x : P) (S X : Ω.Sub ι) : Prop where
  le : S ≤ (T.K 0).pow ι
  off : On T.sitesᶜ X
  sec : Sec T x S X
  full : Sec T x (X ⊓ (T.K 0).pow ι) S

namespace Val

theorem of_rk (l : S ≤ (T.K 0).pow ι) (o : On T.sitesᶜ X) (s : Sec T x S X) (h : ∀ ε > 0, ∀ᶠ α in thin G, rk X ≤ dev T x S ⊥ α + ε) :
    Val T x S X := ⟨l, o, s, .of_small fun ε p => by
  filter_upwards [h _ (half_pos p), s.small (half_pos p)] with α a b
  have e (Y) : dev T x Y S α = dev T x S Y α + dev T x Y ⊥ α - dev T x S ⊥ α := by
    simp only [dev, exc, bot_sup_eq, sup_left_comm Y]; ring
  have := valueExcess_inf_kernel_le_excess (x := x) (α := α) o (Class.bot _)
  rw [excess_bot₂] at this; rw [e, valueExcess_inf_kernel_pow l]; linarith⟩

variable (h : Val T x S X)
include h

theorem tendsto (p : 0 < T.width) (o : On T.sitesᶜ Y) : Tendsto (dev T x S Y) (thin G) (𝓝 (exc X Y)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using Tendsto.const_sub (exc X Y) h.full)
    (by simpa using Tendsto.add_const (exc X Y) h.sec) ((thin_Ioo p).mono fun α m => ?_) (.of_forall fun _ => deviation_le_add h.le h.off o)
  exact sub_le_iff_le_add'.2 ((valueExcess_inf_kernel_eq_excess h.off o m).ge.trans (valueExcess_triangle _))

theorem dist : Tendsto (fun α : Profile G => dist (S ⊔ (T.K (α.about x)).pow ι) (T.mark (α.about x) X) / α.mass) (thin G) (𝓝 0) := by
  have := (Tendsto.add h.sec h.full).const_mul T.unit
  rw [add_zero, mul_zero] at this
  refine this.congr fun α => ?_
  rw [← valueExcess_inf_kernel_pow h.le, dev, dev, dist_eq_excess_add_excess, Frame.mark, sup_comm _ (X ⊓ _), excess_sup_of_le₂ le_sup_right, excess_sup_of_le₂ le_sup_right,
    ← add_div, ← mul_div_assoc, mul_div_mul_left _ _ T.unit_pos.ne']

theorem tens {Y : Ω.Sub κ} (i : Indep S Y) (j : Indep X Y) (o : On T.sitesᶜ Y) : Val T x (S.tens Y) (X.tens Y) := by
  have := (indep_K o 0).symm
  refine ⟨inf_le_left.trans ((left_mono h.le).trans (pow_left _).le), Class.tens _ h.off o, h.sec.tens i j o,
    (h.full.tens (by indep) i o).mono ?_ le_rfl⟩
  rw [Lin.Sub.tens, Lin.Sub.tens, left_inf, pow_left, inf_right_comm]

theorem reindex (e : ι ≃ κ) : Val T x (S.reindex e) (X.reindex e) := by
  have k {S X : Ω.Sub ι} (h : Sec T x S X) : Sec T x (S.reindex e) (X.reindex e) := by simpa only [reindex_eq_map] using h.map _
  exact ⟨by simpa using reindex_mono (e := e) h.le, Class.reindex _ h.off, k h.sec, by simpa [reindex_inf] using k h.full⟩

end Val

theorem le_marks : S ≤ T.marks M ↔ S ≤ (T.K 0).pow ι ∧ ∀ m ∈ M, S ≤ m.2 ⊔ (T.K m.1).pow ι := by
  simp +contextual only [Frame.marks, mark_eq, le_inf_iff, le_iInf_iff, and_congr_right_iff, and_true, implies_true]

theorem marks_le : T.marks M ≤ (T.K 0).pow ι := inf_le_left

theorem marks_le_mark {m} (h : m ∈ M) : T.marks M ≤ T.mark m.1 m.2 := inf_le_right.trans (iInf₂_le m h)

@[simp] theorem marks_empty : T.marks (∅ : Marking Ω G P ι) = (T.K 0).pow ι := by simp [Frame.marks]

theorem marks_anti (h : N ⊆ M) : T.marks M ≤ T.marks N := inf_le_inf_left _ (biInf_mono h)

theorem marks_union : T.marks (M ∪ N) = T.marks M ⊓ T.marks N := by rw [Frame.marks, iInf_union, inf_inf_distrib_left]; rfl

theorem K_le_marks (h : ∀ m ∈ M, m.1 ≤ E) : (T.K E).pow ι ≤ T.marks M :=
  le_marks.2 ⟨pow_mono (T.K_le E), fun m k => le_sup_of_le_right (pow_mono (T.K_anti (h m k)))⟩

theorem marks_sub (o : ∀ m ∈ M, On T.sitesᶜ m.2) (d : ∀ m ∈ M, Disjoint m.1 E) : (T.sub E).marks M = T.marks M ⊓ (T.K E).pow ι :=
  eq_of_forall_le_iff fun S => by
    have k (m) (h : m ∈ M) (l : S ≤ (T.K E).pow ι) : S ≤ m.2 ⊔ (T.K (E + m.1)).pow ι ↔ S ≤ m.2 ⊔ (T.K m.1).pow ι := by
      rw [add_comm, T.K_add (d m h), sup_pow_inf (indep_K (o m h) _) (indep_K (o m h) _), le_inf_iff, and_iff_left (le_sup_of_le_right l)]
    simp only [le_marks, le_inf_iff, Frame.sub_K, add_zero]
    exact ⟨fun ⟨l, h⟩ => ⟨⟨l.trans (pow_mono (T.K_le E)), fun m i => (k m i l).1 (h m i)⟩, l⟩, fun ⟨h, l⟩ => ⟨l, fun m i => (k m i l).2 (h.2 m i)⟩⟩

theorem marks_mem {Q : Class Ω} (c : Q.Closed) (z : Q (T.K 0)) (h : ∀ m ∈ M, Q (T.K m.1) ∧ Q m.2) : Q (T.marks M) :=
  Q.inf (Q.pow z) (c.iInf_mem fun m => c.iInf_mem fun i => Q.sup (Q.pow (h m i).1) (Q.inf (h m i).2 (Q.pow z)))

theorem on_marks (s : T.sites ⊆ R) (o : ∀ m ∈ M, On R m.2) : On R (T.marks M) :=
  marks_mem (On.closed R) (On.mono (T.on_K _) s) fun m i => ⟨On.mono (T.on_K _) s, o m i⟩

theorem marks_move (g) : (T.move g).marks ((fun m => (m.1, perm g m.2)) '' M) = perm g (T.marks M) := by
  simp only [Frame.marks, iInf_image, Frame.mark]; simp

variable {C : Curve Ω G P} {F : C.Ground}

theorem const_marks (m : T ∈ F.frames) (k : F.IsMarking M) : F.const (T.marks M) :=
  marks_mem F.const.closed (F.const_K_zero m) fun n i => ⟨F.const_K m (k.div n i), k.const n i⟩

theorem marking_empty : F.IsMarking (∅ : Marking Ω G P ι) := ⟨by simp, by simp, by simp⟩

theorem marking_mono (k : F.IsMarking M) (s : N ⊆ M) : F.IsMarking N := ⟨k.finite.subset s, fun m i => k.div m (s i), fun m i => k.const m (s i)⟩

theorem marking_union (k : F.IsMarking M) (n : F.IsMarking N) : F.IsMarking (M ∪ N) :=
  ⟨k.finite.union n.finite, fun m i => i.elim (k.div m) (n.div m), fun m i => i.elim (k.const m) (n.const m)⟩

theorem exists_above (k : F.IsMarking M) : ∃ E, F.Div E ∧ ∀ m ∈ M, m.1 ≤ E :=
  ⟨∑ m ∈ k.finite.toFinset, m.1, Finset.sum_induction _ F.Div (fun _ _ => .add) F.div_zero fun m i => k.div m (by simpa using i),
    fun m i => Finset.single_le_sum (f := Prod.fst) (by simp) (by simpa)⟩

theorem exists_sites (f : M.Finite) (X : Ω.Sub κ) : ∃ R : Set Site, R.Countable ∧ On R X ∧ ∀ m ∈ M, On R m.2 :=
  Site.exists_large ((eventually_on X).and (f.eventually_all.2 fun m _ => eventually_on m.2))

theorem exists_off (k : F.IsMarking M) (X : Ω.Sub ι) (Y : Ω.Sub κ) (w : ℝ) :
    ∃ T ∈ F.frames, T.width = w ∧ On T.sitesᶜ X ∧ On T.sitesᶜ Y ∧ ∀ m ∈ M, On T.sitesᶜ m.2 := by
  obtain ⟨R, c, a, b, o⟩ := Site.exists_large ((eventually_on X).and ((eventually_on Y).and (k.finite.eventually_all.2 fun m _ => eventually_on m.2)))
  obtain ⟨T, m, e, d⟩ := F.exists_frame w c
  exact ⟨T, m, e, On.compl a d, On.compl b d, fun m i => On.compl (o m i) d⟩

end Maass.Roch
