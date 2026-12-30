import Gln.GaussianModel.SteinbergForms.Descent.Classes.PairingRankLimit
import Gln.GaussianModel.SteinbergForms.Cycles.NearlyFlatTerms.PairingContraction
import Gln.GaussianModel.SteinbergForms.Cycles.Flatness.Paths

noncomputable section
namespace SteinbergForms.Cyc
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

set_option linter.unusedSectionVars false

variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P : Type} [MulAction G P] {S : Variety Ω G P} [S.Smooth] {F : S.Ground} [Tensor K]
  [Complete K] [IsRich K] {j : PartialFieldEmb F.const K} {U V : Set Site} {M M' N N' : Frame Ω G P} {v w x : ℝ} {g : G} {y z : Cyc K F} {Y Z : Term K F} {α β : Cell G}

variable (S) in
def FitsUnitWidthFrames (α : Cell G) : Prop := α.supp ⊆ S.nhd ∧ ∀ a, 2 * S.bound * α.peak a ≤ 1

variable (F) in
structure Fresh (M : Frame Ω G P) (w : ℝ) (U : Set Site) : Prop where
  mem : M ∈ F.frames
  width : M.width = fun _ => w
  off : Disjoint U M.sites
  one : 1 ≤ w

variable (F) in
theorem exists_fresh (u : U.Countable) (l : 1 ≤ w) : ∃ M, Fresh F M w U :=
  (F.exists_frame_off u (w := fun _ => w) fun _ => one_pos.trans_le l).imp fun _ h => ⟨h.1, h.2.1, h.2.2.symm, l⟩

variable (S) in
theorem exists_tendsto_thin_fitsUnitWidthFrames : ∃ β : ℕ → Cell G, Tendsto β atTop G.thin ∧ ∀ n, FitsUnitWidthFrames S (β n) ∧ β n ≠ 0 :=
  exists_seq_forall_of_frequently (((Cell.thin_support S.nhd_mem).and (eventually_all.2 fun a =>
    ((tendsto_pi_nhds.1 (Cell.tendsto_peak_thin (G := G)) a).const_mul (2 * S.bound)).eventually_le_const (u := 1) (by simp))).and Cell.thin_ne_zero).frequently

namespace Fresh
variable (h : Fresh F M w U)
include h

theorem mono (l : V ⊆ U) : Fresh F M w V := { h with off := h.off.mono_left l }

theorem fits (s : FitsUnitWidthFrames S α) : S.Fits M α := ⟨F.subset h.mem, s.1, fun a => by simp [h.width]; linarith [s.2 a, h.one]⟩

theorem root (s : FitsUnitWidthFrames S α) (l : V ⊆ U) : Root F M α V := ⟨h.mem, h.fits s, h.off.mono_left l⟩

theorem carries (b : y.IsBundle j v) (k : v ≤ w) (l : V ⊆ U) : Root F M y.cell V := ⟨h.mem, b.fits_of h.mem (by simpa [h.width]), h.off.mono_left l⟩

theorem isFresh (R : F.Over j) : (R.tuple M).IsFresh R.ground U fun _ _ => w :=
  ⟨fun _ => R.hom.mem h.mem, fun _ => by simp [R.hom.width_eq h.mem, h.width], R.tuple_sites h.mem ▸ h.off⟩

theorem isSlim (R : F.Over j) (s : FitsUnitWidthFrames S α) : Cycle.Stop.IsSlim ⟨R.tuple M, fun _ => α⟩ R.ground w :=
  ⟨fun _ => R.hom.mem h.mem, by simp [R.hom.width_eq h.mem, h.width, h.one], fun _ => R.like.nhd_eq ▸ s.1, fun _ => R.like.bound_eq ▸ s.2⟩

end Fresh

theorem Term.pairing_comm : Y.pairing j M g Z = Z.pairing j (M.translate g⁻¹) g⁻¹ Y := by
  simp only [pairing, inv_inv, Frame.translate_translate, inv_mul_cancel, Frame.translate_one, Frame.translate_space]; congr 1 <;> ac_rfl

theorem distrib_aux {α : Type} [Lattice α] {T N T' R D R' D' C E : α} (p : R ≤ T) (q : D ≤ N) (p' : R' ≤ T') (q' : D' ≤ N ⊓ E) (t : T' = C ⊓ E)
    (a : (R ⊓ N ⊔ T ⊓ D) ⊓ T' = R ⊓ N ⊓ T' ⊔ T ⊓ D ⊓ T') (b : (R' ⊓ N ⊔ T' ⊓ D') ⊓ T = R' ⊓ N ⊓ T ⊔ T' ⊓ D' ⊓ T)
    (e : letI W := T ⊓ N ⊓ T'; letI A := W ⊓ R ⊔ W ⊓ D; A ⊓ (W ⊓ R' ⊔ W ⊓ D') = A ⊓ (W ⊓ R') ⊔ A ⊓ (W ⊓ D')) :
    (R ⊓ N ⊔ T ⊓ D) ⊓ (R' ⊓ N ⊔ T' ⊓ D') = (R ⊓ N ⊔ T ⊓ D) ⊓ R' ⊔ (R ⊓ N ⊔ T ⊓ D) ⊓ D' ⊓ C := by
  rw [show T ⊓ N ⊓ T' ⊓ R = R ⊓ N ⊓ T' by clear * - p; order, show T ⊓ N ⊓ T' ⊓ D = T ⊓ D ⊓ T' by clear * - q; order,
    show T ⊓ N ⊓ T' ⊓ R' = R' ⊓ N ⊓ T by clear * - p'; order, show T ⊓ N ⊓ T' ⊓ D' = T' ⊓ D' ⊓ T by clear * - q'; order, ← a, ← b] at e
  have l : R ⊓ N ⊔ T ⊓ D ≤ T ⊓ N := sup_le (inf_le_inf_right _ p) (inf_le_inf_left _ q)
  have k : R' ⊓ N ⊔ T' ⊓ D' ≤ T' := sup_le (inf_le_left.trans p') inf_le_left
  generalize R ⊓ N ⊔ T ⊓ D = A, R' ⊓ N ⊔ T' ⊓ D' = B at *
  refine .trans ?_ (e.trans (congrArg₂ _ ?_ ?_)) <;> clear a b e <;> order

namespace Term.Valid
variable (h : Y.Valid j U)
include h

theorem «over» (R : F.Over j) : (R.term Y).Valid R.ground U :=
  ⟨fun _ => R.hom.mem Y.mem, fun _ => (R.fits_iff Y.mem).2 h.fits, ⟨R.const_eq.ge (R.emb.range_self _), R.const_eq.ge (R.emb.range_self _)⟩,
    (R.tuple_sites Y.mem).trans_subset h.sites, by erw [R.tuple_sites Y.mem]; exact R.emb.on h.source, R.emb.on h.on, R.term_top ▸ R.emb.mono h.le⟩

theorem pairing_le (r : Root F M Y.cell U) : Z.pairing j M g Y ≤ M.unit * G.vol (M.width + Y.frame.width + S.bound • Y.cell.peak) * (Y.frame.unit * Y.cell.area) := by
  have t := r.translate g⁻¹
  refine le_trans ?_ (S.excess_diagonal_le₃ t.fits h.fits (t.off.mono_left h.sites).symm :)
  rw [← j.exc_apply_apply (F.const.inf (F.const_space t.mem) (F.const_space Y.mem)) (h.const_D t), j.map_inf (F.const_space t.mem) (F.const_space Y.mem)]
  trans exc (Z.top j ⊓ j M.space ⊓ Y.top j) (j ((M.translate g⁻¹).D Y.frame Y.cell))
  · rw [pairing, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]; gcongr _ - rk ?_
    exact le_inf inf_le_left (le_sup_of_le_right (le_inf (le_sup_of_le_right (inf_le_inf_right _ inf_le_right)) fun _ m => m.1.1.1))
  gcongr exc ?_ _; exact inf_le_inf inf_le_right inf_le_right

theorem tendsto_pairing (k : Z.Valid j V) (d : Disjoint U V) (u : (U ∪ V).Countable) (m : Fresh F M w (U ∪ V)) (n : Fresh F N x (U ∪ V ∪ M.sites))
    (n' : Fresh F N' (x + w) (U ∪ V)) (f : S.Fits M Z.cell) (f' : S.Fits N Y.cell) {β : ℕ → Cell G} (t : Tendsto β atTop G.thin) (s : ∀ i, FitsUnitWidthFrames S (β i)) :
    Tendsto (fun i => Y.pairing j N g (Z.hang j (β i) m.mem) / N.unit / (M.unit * (β i).area)) atTop (𝓝 (Y.pairing j N' g Z / N'.unit)) := by
  obtain ⟨R⟩ : Nonempty (F.Over j) := inferInstance
  have r : Root F M Z.cell V := ⟨m.mem, f, m.off.mono_left Set.subset_union_right⟩
  have big {M α t W} (f : S.Fits M α) (e : M.width = fun _ => t) (l : t ≤ x + w) (s : W ⊆ U ∪ V) : Root F N' α W :=
    ⟨n'.mem, ⟨F.subset n'.mem, f.small, f.wide.trans (by rw [e, n'.width]; exact fun _ => l)⟩, n'.off.mono_left s⟩
  convert Cycle.Joint.Sides.tendsto_dot (R := U ∪ V) ⟨_, _, k.over R, h.over R, d.symm, (Set.union_comm ..).le⟩ u t (.of_forall fun i => m.isSlim R (s i))
    ((R.fits_iff m.mem).2 f) ((R.fits_iff n.mem).2 f') (m.isFresh R) (N := R.tuple N) ((R.tuple_sites m.mem).symm ▸ n.isFresh R) (n'.isFresh R) (g, 1) using 3
  · rw [R.term_hang k r, ←  R.term_pairing h ⟨n.mem, f', n.off.mono_left (by sites)⟩ (k.hang r (m.fits (s _))) (n.root (s _) (by sites))]; exact Cycle.Term.pairing_comm
  · rw [R.tuple_unit m.mem]
  rw [← R.term_pairing h (big f' n.width (by linarith [m.one]) Set.subset_union_left) k (big f m.width (by linarith [n.one]) Set.subset_union_right)]
  exact Cycle.Term.pairing_comm

theorem rk_add (k : Z.Valid j V) (d : Disjoint U V) (r : Root F N Y.cell U) (s : Root F N Z.cell V) {R : F.Over j}
    (f : (R.term Y).Flat₂ [] (R.term Z) [] (R.tuple N) id (fun _ => 1) id fun _ => g) :
    rk (Y.null j N ⊓ Z.null j (N.translate g⁻¹)) + rk (Y.null j N ⊓ (Z.rel ⊓ j ((N.translate g⁻¹).D Z.frame Z.cell))) =
      rk (Y.null j N) * rk Z.rel + rk (Y.null j N ⊓ j ((N.translate g⁻¹).D Z.frame Z.cell)) * rk Z.source := by
  have t := s.translate g⁻¹
  have l : j ((N.translate g⁻¹).D Z.frame Z.cell) ≤ j N.space ⊓ j Z.frame.space := (k.D_le (j := j) t :)
  have o : On (N.sites ∪ Z.frame.sites) (j ((N.translate g⁻¹).D Z.frame Z.cell)) := j.on (k.const_D t) ((N.translate g⁻¹).on_D Z.frame Z.cell)
  have a := h.null_le r
  obtain ⟨L, m, e⟩ := f
  simp only [Set.subset_def, Set.mem_ofPred_eq, Cycle.Term.marks, Cycle.Term.whole, Cycle.Term.along, List.foldl_nil, Cycle.edges, List.getLastD_nil, List.nil_append,
    List.cons_append, List.forall_mem_map, List.forall_mem_cons, R.relations_term_eq_emb_diagonal h r, R.relations_term_eq_emb_diagonal k s, R.term_top, R.tuple_space r.mem, inv_one, Frame.translate_one] at m
  replace e := e _ (L.supClosed m.1 m.2.1) _ m.2.2.1 _ m.2.2.2.1
  simp only [Variety.Ground.Over.term, ← Hom.map_inf, ← Hom.map_sup, R.emb.eq_iff] at e
  rw [null.eq_1 j (N.translate g⁻¹), Frame.translate_space]
  clear m; generalize j ((N.translate g⁻¹).D Z.frame Z.cell) = D at *
  have i {X W} (x : On (U ∪ N.sites) X) (w : On V W) : Indep (X : K.Sub Unit) (W : K.Sub Unit) := On.indep_compl x (On.mono w (d.union_left s.off.symm).subset_compl_left)
  have two {A B C : K.Sub Unit} (a : Indep A C) (b : Indep B C) : (A ⊔ B) ⊓ C = A ⊓ C ⊔ B ⊓ C := by
    simpa using Cycle.finsetSup_inf (s := .univ) (A := (cond · A B)) (Bool.forall_bool.2 ⟨b, a⟩)
  have i' {X : K.Sub Unit} (x : On (V ∪ N.sites) X) := On.indep_compl x (On.mono h.on_top (d.symm.union_left r.off.symm).subset_compl_left)
  have dist : Y.null j N ⊓ _ = Y.null j N ⊓ Z.rel ⊔ Y.null j N ⊓ D ⊓ Z.source := distrib_aux h.le ((h.D_le r).trans inf_le_left) k.le l rfl
    (two (i (Class.inf _ (On.inl h.on) (On.inr (on_space r.mem))) k.on_top) (i (Class.inf _ (On.inl h.on_top) (j.on (h.const_D r) h.on_D)) k.on_top))
    (two (i' (Class.inf _ (On.inl k.on) (On.inr (on_space r.mem))))
      (i' (Class.inf _ (On.inl k.on_top) (On.mono o (Set.union_subset Set.subset_union_right (k.sites.trans Set.subset_union_left)))))) e
  have := rk_sup_add_inf (Y.null j N ⊓ Z.rel) (Y.null j N ⊓ D ⊓ Z.source)
  rw [← dist, (i (h.on_null r) k.on).rk_inf, (On.indep_compl (Class.inf _ (On.inl (h.on_null r)) (On.inr o))
    (On.mono k.source (by have := s.off; clear * - this d; grind))).rk_inf] at this
  have p : Z.rel ≤ Z.source := k.le.trans inf_le_left
  rw [← this]; congr 2; clear * - p; generalize Y.null j N = A; order

end Term.Valid

variable (G) in
theorem exists_flat (v : ℝ) : ∃ w ≥ max 1 v, ∀ {Ω K : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] [Tensor K] [Complete K] [IsRich K] {P : Type} [MulAction G P]
    {S : Variety Ω G P} [S.Smooth] {F : S.Ground} {j : PartialFieldEmb F.const K} {y z : Cyc K F} {U V M M' N x α β} (R : F.Over j) (m : Fresh F M w (U ∪ V))
    (m' : Fresh F M' w (U ∪ V ∪ M.sites)), Fresh F N x (U ∪ V ∪ M.sites ∪ M'.sites) → w ≤ x → y.IsBundle j v → z.IsBundle j v → y.Valid U → z.Valid V →
    Disjoint U V → FitsUnitWidthFrames S α → FitsUnitWidthFrames S β → ∀ g g', (R.term ((y.term j).hang j α m.mem)).Flat₂ [] (R.term ((z.term j).hang j β m'.mem)) [] (R.tuple N) id g id g' := by
  obtain ⟨w, h⟩ := Cycle.Flat.exists_flat₂ G (size G Unit v) 0
  refine ⟨max (max 1 v) w, le_max_left .., fun {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ U V M M' N _ α β} R m m' n l b c p q d s t => ?_⟩
  rw [← R.term_hang p.term (m.carries b (by simp) Set.subset_union_left :),
    ← R.term_hang q.term (m'.carries c (by simp) (V := V) (by sites) :), ← R.sheaf_term, ← R.sheaf_term]
  refine h (l := []) (l' := []) (b.sheaf R) (c.sheaf R) (R.liesOn p) (R.liesOn q) d ⟨m.isSlim R s, (m.isFresh R).off, m'.isSlim R t, ?_, trivial⟩ ?_ le_rfl le_rfl
    fun _ => ⟨R.hom.mem n.mem, fun _ => ?_⟩
  · simpa only [R.tuple_sites m.mem] using (m'.isFresh R).off
  · simpa [Cycle.sitesOf, R.tuple_sites m.mem, R.tuple_sites m'.mem, and_assoc] using (n.isFresh R).off
  · simp [R.hom.width_eq m.mem, R.hom.width_eq m'.mem, R.hom.width_eq n.mem, m.width, m'.width, n.width, le_of_max_le_right l]

end SteinbergForms.Cyc
