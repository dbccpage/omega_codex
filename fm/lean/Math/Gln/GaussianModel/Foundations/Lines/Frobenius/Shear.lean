import Gln.GaussianModel.Foundations.Lines.Frobenius.Plane

noncomputable section
namespace GaussianFoundations.Lines.Frobenius
open Set Grading

theorem isClosed_near {E : Type} [TopologicalSpace E] {V : Set (ℝ × ℝ)} (c : IsClosed V) (f g : E → ℝ) (δ : ℝ)
    (hf : Continuous f := by fun_prop) (hg : Continuous g := by fun_prop) : IsClosed {q | ∃ u, (f q, u) ∈ V ∧ |u - g q| ≤ δ} := by
  convert isClosedMap_fst_of_compactSpace _ (c.preimage (f := fun x : E × Icc (-δ) δ => (f x.1, g x.1 + x.2)) (by fun_prop))
  ext q
  exact ⟨fun ⟨u, m, l⟩ => ⟨(q, ⟨u - g q, abs_le.1 l⟩), by simpa using m, rfl⟩,
    fun ⟨x, m, e⟩ => e ▸ ⟨_, m, by simpa using abs_le.2 x.2.2⟩⟩

variable {N L : Type} [CompleteLattice L] [Legs (N × Fin 8) L] {r : N} (A : Line L r) {Y : L} {c w δ : ℝ}

def shear (w δ : ℝ) (Y : L) : L := span {(r, 2)} ⊥ (A.rem 2 1 δ (lift (A.tripod 0).1 (A.tripod 2) w w δ Y))

theorem lies_shear (h : Lies {(r, 0), (r, 1)} Y) : Lies {(r, 0), (r, 1)} (shear A w δ Y) := by unfold shear; legs

abbrev cube := ((A.tripod 2).plane (A.tripod 1).1).prod (A.tripod 0).grading

theorem cube_maps_pl : (cube A).Maps (fun q => (q.2, q.1.2)) (pl A) := maps_snd.prod (maps_fst.trans (Graded.plane_snd ..))

theorem para_eq_cube : para (A.tripod 0).1 (A.tripod 2) w w δ = cube A {q | q.2 < w ∧ w ≤ q.2 + q.1.1 ∧ q.2 + q.1.1 < w + δ} := by
  have ne : (r, (0 : Fin 8)) ≠ (r, 2) := by simp
  have m : (cube A).Maps (fun q => (q.2, q.1.1)) ((A.tripod 0).plane (A.tripod 2).1 ne) :=
    maps_snd.prod (maps_fst.trans (Graded.plane_fst ..))
  rw [para, ← (A.tripod 0).plane_deg (A.tripod 2).1 ne, ← Graded.plane_strip _ _ ne, ← Grading.inter _ _ _, m.eq _]
  rfl

theorem of_terms_shear {p} (m : p ∈ (pl A).terms (shear A w δ Y)) : ∃ u, (p.1, u) ∈ (pl A).terms Y ∧ |u - (p.2 - w + p.1)| ≤ δ := by
  have cl := (pl A).isClosed_terms Y
  have near := isClosed_near cl Prod.fst (fun p => p.2 - w + p.1) δ
  refine ((pl A).terms_subset_iff near).2 ?_ m
  have l : lift (A.tripod 0).1 (A.tripod 2) w w δ Y ≤ cube A ((fun q => (q.2, q.1.2)) ⁻¹' (pl A).terms Y) :=
    Splits.proj_le_part (para_eq_cube A ▸ splits_part _ _ _) (((cube_maps_pl A).respects_of_lies ((A.tripod 2).m δ)).splits _)
      (disjoint_para_m (by simp)) (((pl A).le_terms Y).trans ((cube_maps_pl A).eq _).le)
  replace l := le_inf l (lift_le.trans (para_eq_cube A).le)
  rw [← Grading.inter _ _ _] at l
  rw [((A.tripod 1).plane_swap (A.tripod 0).1 mk_zero_ne_mk_one.symm).eq _]
  refine (A.isGraph (k := 2) (l := 1) (by decide)).span_rem_le _ (by legs) (by legs) (near.preimage continuous_swap) ?_ l
  rintro q ⟨m, -, a, b⟩ e ⟨c, d⟩
  exact ⟨_, m, abs_le.2 (by dsimp; constructor <;> linarith)⟩

theorem terms_shear (hδ : 0 < δ) (hw : Y ≤ (A.tripod 0).deg w) (hY : Lies {(r, 0), (r, 1)} Y) {p} (m : p ∈ (pl A).terms Y) :
    ∃ u, (p.1, u) ∈ (pl A).terms (shear A w δ Y) ∧ |u - (p.2 + w - p.1)| ≤ δ := by
  have d := A.isGraph (k := 2) (l := 1) (by decide)
  set X := lift (A.tripod 0).1 (A.tripod 2) w w δ Y
  set W := (pl A).terms (shear A w δ Y)
  have cl : IsClosed W := isClosed_terms ..
  have near := isClosed_near cl Prod.fst (fun p => p.2 + w - p.1) δ
  set S : Set ((ℝ × ℝ) × ℝ) := {q | ∃ u, (q.2, u) ∈ W ∧ |u - (q.1.1 + q.1.2 - δ / 2)| ≤ δ / 2}
  have hom : (cube A).Splits S (A.diag 2 1 δ) := Graded.respects_of_hom _ _ d.ne (d.hom δ) maps_fst maps_snd (by legs)
    (isClosed_near cl Prod.snd (fun p : ℝ × ℝ => p.1 - δ / 2) (δ / 2)).measurableSet
  have rem : A.rem 2 1 δ X ≤ cube A S := by
    have : A.rem 2 1 δ X ≤ pl A W ⊓ (A.tripod 2).grading (Icc 0 δ) :=
      le_inf ((le_span {(r, 2)} _).trans (le_terms ..)) (proj_le.trans (by simp [(A.tripod 2).flag_x.top]))
    have f : (cube A).Maps (fun q => q.1.1) (A.tripod 2).grading := maps_fst.trans (Graded.plane_fst ..)
    rw [(cube_maps_pl A).eq _, f.eq _, ← Grading.inter _ _ _] at this
    exact this.trans (Grading.mono _ fun q ⟨m, a, b⟩ => ⟨_, m, abs_le.2 (by dsimp at a b ⊢; constructor <;> linarith)⟩)
  have inj : Disjoint (para (A.tripod 0).1 (A.tripod 2) w w δ) (A.diag 2 1 δ) :=
    (disjoint_strip (A.tripod 0).1 (A.tripod 2).1 (by simp) fun _ _ => d.disjoint).mono_left inf_le_right
  have l : X ≤ cube A S := Splits.le_part (para_eq_cube A ▸ splits_part _ _ _ hom.measurable) hom inj lift_le
    ((le_proj_sup (d.isCompl δ)).trans (sup_le_sup_right rem _))
  replace l := le_inf l (lift_le.trans (para_eq_cube A).le)
  rw [← Grading.inter _ _ _] at l
  refine ((pl A).terms_subset_iff near).2 ?_ m
  refine Exact.le_of_le_sup {(r, 0), (r, 1)} (W := (A.tripod 2).m δ) ?_ ((1 : A.Point).step_ne_top 2 hδ)
  refine (le_lift_sup (by simp) le_rfl hw).trans (sup_le_sup_right (l.trans ?_) _)
  rw [(cube_maps_pl A).eq _]
  refine Grading.mono _ fun q ⟨⟨u, m, e⟩, _, a, b⟩ => ⟨u, m, ?_⟩
  rw [abs_le] at e ⊢
  dsimp; constructor <;> linarith

theorem order_shear [Infinite A.Point] {a b : A.Point} (hδ : 0 ≤ δ) (h : Y ≤ total (a.step 0) (b.step 1) c) :
    shear A w δ Y ≤ total ((a * b).step 0) (b.step 1) (c - 2 * δ) := by
  refine (le_total_iff (by decide)).2 fun u => span_le (le_sup_of_le_left ?_)
  have l : lift (A.tripod 0).1 (A.tripod 2) w w δ Y ≤ (a * b).step 0 u ⊔ total (b.step 2) (b.step 1) (c - δ - u) := by
    have e : total (b.step 2) (b.step 1) (c - δ - u) = ⨅ v, b.step 2 v ⊔ b.step 1 (c - δ - u - v) :=
      (b.graded 2).total_x_eq_iInf (b.graded 1) (by simp) _
    rw [e, Exact.sup_iInf {(r, 2), (r, 1)}]
    refine le_iInf fun v => (lift_le_sup (le_sup_of_total h (u + v + δ) (c - δ - u - v))).trans ?_
    rw [← sup_assoc]
    exact sup_le_sup_right (le_sup_of_total (lift_step (by decide) hδ a b (u + v)) u v) _
  obtain ⟨z, n⟩ := exists_ne b
  have d := (A.about b z n.symm).isGraph (k := 2) (l := 1) (by decide)
  have compl := (A.isGraph (k := 2) (l := 1) (by decide)).isCompl δ
  refine (proj_mono l).trans ?_
  rw [proj_sup compl]
  refine sup_le_sup (Exact.proj_le {(r, 2), (r, 1)} compl.disjoint le_rfl) ?_
  exact le_of_disjoint {(r, 2)} (C := (A.tripod 2).deg δ) (X := b.step 2 δ) ((b.graded 2).isCompl δ).disjoint
    (le_sup_of_le_left proj_le) (le_sup_of_total (a := b) (b := b) (d.rem_total_x δ le_rfl) δ _)

end GaussianFoundations.Lines.Frobenius
