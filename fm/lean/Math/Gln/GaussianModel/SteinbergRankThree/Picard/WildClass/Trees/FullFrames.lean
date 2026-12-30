import Gln.GaussianModel.SteinbergRankThree.Picard.WildClass.Trees.FullFrames.Rescaling
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.Odometer.DimensionMultiplicative
import Gln.GaussianModel.SteinbergRankThree.Lamination.Cells.Frame
import Gln.GaussianModel.SteinbergRankThree.Surface.Copies.Basic

noncomputable section

namespace SteinbergRankThree

open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Half Filter Topology MeasureTheory Set MulOpposite
open scoped Pointwise

theorem Frame.IsCopy.of_map {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] (x : P)
    {T T' : Frame Ω G P} {Q : Ω.Sub Unit} (a : Ω.Map Unit Unit) (w : T'.width = T.width) (o : On T.sitesᶜ Q) (u : T.unit * rk Q = T'.unit)
    (i : T.space ⊓ Q ⊓ a.ker = ⊥) (k : ∀ x ψ, T.space ⊓ Q ⊓ a.preimage (T'.K x ψ) = T.K x ψ ⊓ Q) : T.IsCopy T' := by
  have e : a.image (T.space ⊓ Q) = T'.space := by
    refine eq_of_le_of_rk_le (a.image_le_iff.2 (by simpa only [K_zero, inf_eq_left] using k x 0)) ?_
    have := a.rk_exact (T.space ⊓ Q)
    rw [i, (On.indep_compl T.on_space o).rk_inf, T.rk_space, rk_bot] at this
    rw [T'.rk_space, ← u, w]; linarith
  have r (x y) : (a.graph ⊓ (T.space ⊓ Q).comap .fst).Rel x y ↔ a x = y ∧ x ∈ T.space ⊓ Q := by rw [← a.rel_graph]; simp [Lin.Sub.Rel]
  refine .of_iso (Θ := a.graph ⊓ (T.space ⊓ Q).comap .fst) w o ?_ fun x ψ => ?_
  · constructor <;> ext <;> simp only [Lin.Sub.mem_map_fst, Lin.Sub.mem_map_snd, mem_comap_inl, mem_comap_inr, r]
    exacts [by simp, by rw [← i]; simp [and_comm], by simp [← e, and_comm], by simp [eq_comm]]
  · rw [← k, ← inf_eq_right.2 (T'.K_le x ψ), ← e]
    ext; simp only [Lin.Sub.mem_relImage, r, Lin.Sub.mem_inf, Lin.Map.mem_image, Lin.Map.mem_preimage]; grind

namespace Lam

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {V : Set G} {w : ℝ} {b c q : Bop K}

theorem Cuts.Block.rank_op {L : Cuts K Hs G} {n} (e : L.Block n) : (n + 1) * e.op.rank = 1 := by
  have l (a b) : (e.entry a a).rank ≤ (e.entry b b).rank := by
    simpa [e.mul] using (Bop.rank_mul_le_left _ (e.entry b a)).trans (Bop.rank_mul_le_right (e.entry a b) (e.entry b b))
  suffices ∀ s : Finset _, s.card * e.op.rank = (∑ a ∈ s, e.entry a a).rank by simpa [e.sum] using this .univ
  refine Finset.cons_induction (by simp) fun a s m h => ?_
  rw [Finset.sum_cons, Bop.rank_add_of_orthogonal, ← h, (l a 0).antisymm (l ..), e.corner] <;>
    simp [Finset.mul_sum, Finset.sum_mul, e.mul, m, add_mul, add_comm]

namespace Label

variable (L L' : Label K Hs Γ G)

theorem rdim_sections_canonical (p : 0 < w) : realModuleDim₂ (L.sections (canonical w)) = L.cellUnit * (rate * w) ^ 2 := by
  obtain ⟨n, e, T, -⟩ := L.exists_block_source (canonical w) countable_empty
  rw [L.realDim_sections_block _ e, ← T.rk_space, T.rk_canonical p]
  simp only [Cuts.cellUnit]; linear_combination L.unit * haarRatio / 2 * (rate * w) ^ 2 * e.rank_op

theorem nonempty_source (p : 0 < w) (l : L.cellUnit * (rate * w) ^ 2 ≤ 1) : Nonempty (L.Source (canonical w)) :=
  (L.exists_source _ ((ENNReal.toReal_le_toReal (L.dim_sections_ne_top _) ENNReal.one_ne_top).1 ((L.rdim_sections_canonical p).trans_le l)) countable_empty).nonempty

theorem mem_cellKer_of_only {j s x ψ} (h : s ∈ L.sections j) (o : IsOpen V) (n : V.Nonempty) (l : V ⊆ L.window)
    (k : L.only V s ∈ L.cellKer x ψ) : s ∈ L.cellKer x ψ := Cuts.mem_cellKer.2 fun u z e t Z m b => by
  obtain ⟨_, c⟩ := IsLamination.cocompact (P := Hs) (Γ := Γ) o n
  obtain ⟨F, f⟩ := L.bounded.elim_finite_subcover _ (fun γ : Γ => o.smul γ⁻¹) fun g _ =>
    mem_iUnion.2 ((c g z).imp fun γ h => mem_inv_smul_set_iff.2 h.1)
  refine (Cuts.Le.of_cover (F := F) (by rw [Cuts.jetsOn_apply, Cuts.only_only .univ m, univ_inter]) (fun γ _ => (o.smul γ⁻¹).measurableSet)
    (fun g x => by simpa using f (subset_closure x)) fun γ _ => ?_).eq_zero
  have a := Cuts.mem_cellKer.1 k (toGt γ * u) (γ • z) (by rw [mul_smul, e, ← point_smul, Γ.smul_eq_unitMat]) t _ (m.const_smul γ) <| by
    rintro _ ⟨g, m, rfl⟩; simpa [onLeaf, Γ.smul_G, mul_assoc] using b g m
  rw [Cuts.jetsOn_apply, ← Cuts.only_app _ (isOper_taylorPoly (.expo _) _), Cuts.only_only (m.const_smul γ) o.measurableSet] at a
  replace a := L.jetsOn_smul h ((m.const_smul γ).inter o.measurableSet) (inter_subset_right.trans l) a γ⁻¹
  rw [smul_set_inter, inv_smul_smul, inv_smul_smul, inter_comm] at a
  rw [Cuts.jetsOn_apply, Cuts.only_only (o.smul γ⁻¹).measurableSet m, ← Cuts.jetsOn_apply, a]
  exact .zero

variable {L L'} {Φ : L.Fun →ₗ[(Bop K)ᵐᵒᵖ] L'.Fun}

variable (L L' b Φ) in
structure Joins : Prop where
  apply (s z) : Φ s z = b * s z
  app {A} : IsOper A → Φ ∘ₗ L.app A = L'.app A ∘ₗ Φ
  window : L'.window ⊆ L.window
  cut {Z} : MeasurableSet Z → b * L.cut Z = L'.cut Z * b
  move (γ z) : L'.move γ z * b = b * L.move γ z * L.cut L'.window

theorem Joins.only (h : Joins b L L' Φ) {Z} (m : MeasurableSet Z) (s) : Φ (L.only Z s) = L'.only Z (Φ s) :=
  Jets.Fun.ext fun _ => by simp only [h.apply, Cuts.only_apply, ← mul_assoc, h.cut m]

theorem Joins.mem (h : Joins b L L' Φ) {j s} (m : s ∈ L.sections j) : Φ s ∈ L'.sections j := by
  refine mem_sections.2 ⟨by rw [← h.only .univ, (mem_sections.1 m).1], fun γ => ?_⟩
  rw [← h.only (L'.measurable_window.const_smul γ), ← act_only_of_mem m γ L'.measurable_window h.window, act_eq, act_eq]
  refine (congrArg _ (Jets.Fun.ext fun z => ?_)).trans congr($(h.app (j.isMult γ).isOper) _).symm
  simp only [push_apply, h.apply, Cuts.only_apply, ← mul_assoc, h.move]

end Label

namespace Framing

variable (F : Framing K)

theorem isCopy_of_joins {L : Label K Hs Γ G} (T : L.Source (canonical F.w)) {Φ} (h : Label.Joins b F.label L Φ) (o : q.On F.source.sitesᶜ)
    (e : c * b * q = F.label.cut L.window * q) (u : F.label.unit * q.rank = L.unit) : F.frame.IsCopy (mk L F.w F.pos T).frame := by
  let N := Submodule.span (Bop K)ᵐᵒᵖ {op q • F.source.sec}
  have m := Submodule.smul_mem _ (op q) F.source.sec_mem
  have n : F.source.sub N = F.source.space ⊓ q.val.range := by
    rw [F.source.sub_span m, map_smul]; exact F.source.on_proj.range_mul o disjoint_compl_right
  have l : N ≤ F.label.sections _ := (Submodule.span_singleton_le_iff_mem ..).2 m
  have k {A B} (k : ∀ s ∈ N, Φ s ∈ B ↔ s ∈ A) :
      F.source.space ⊓ q.val.range ⊓ (T.code (Φ F.source.sec)).val.preimage (T.sub B) = F.source.sub A ⊓ q.val.range := by
    have := congrArg F.source.sub (SetLike.ext fun s => and_congr_left (k s) : B.comap Φ ⊓ N = A ⊓ N)
    rw [F.source.sub_inf, F.source.sub_inf, F.source.sub_comap T (h.mem F.source.sec_mem), n, ← inf_assoc (F.source.sub A),
      inf_eq_left.2 (F.source.sub_le A)] at this
    rw [← this]; ac_rfl
  have z {Ψ : F.label.End} (p : ∀ z, (Ψ F.source.sec z).On F.source.sites) {s} (m : s ∈ N) (z : Φ (Ψ s) = 0) : F.label.only L.window (Ψ s) = 0 := by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 m
    refine Jets.Fun.ext fun y => Eq.trans ?_ (congr(c * $z y).trans (mul_zero c))
    simp only [h.apply, Cuts.only_apply]
    simp only [map_smul, Jets.smul_apply, MulOpposite.unop_op, ((p y).commute o disjoint_compl_right).eq, ← mul_assoc, e]
  refine .of_map (point Classical.ofNonempty) _ rfl o.on_range (by simp only [frame_unit, Cuts.cellUnit, ← u, Bop.rank]; ring) ?_
    fun x ψ => k fun s m => ?_
  · simpa using k (A := ⊥) (B := ⊥) fun s m => ⟨fun a => Label.eq_zero_of_only (l m) L.isOpen_window
      (by simpa [inter_eq_left.2 h.window] using L.nonempty) (z (Ψ := 1) F.source.on_sec m a), by simp +contextual⟩
  have t (y : Hs) (t) := isOper_taylorPoly (.expo (σ := σ) t) y
  have j {Z} (m : MeasurableSet Z) (y r) : L.jetsOn Z y r (Φ s) = Φ (F.label.jetsOn Z y r s) :=
    congr(L.only Z ($(h.app (t y r)) s)).symm.trans (h.only m _).symm
  refine ⟨fun a => F.label.mem_cellKer_of_only (l m) L.isOpen_window L.nonempty h.window ?_, fun a => ?_⟩ <;>
    refine Cuts.mem_cellKer.2 fun u y p r Z v w => ?_ <;> replace a := Cuts.mem_cellKer.1 a u y p r Z v w
  · rw [Cuts.jetsOn_apply, ← Cuts.only_app _ (t ..), Cuts.only_only v L.measurable_window, inter_comm, ← Cuts.only_only L.measurable_window v]
    exact z (F.source.on_only_app Z (t y r)) m ((j v ..).symm.trans a)
  · rw [j v, a, map_zero]

theorem unit_le : F.label.cellUnit * (rate * F.w) ^ 2 ≤ 1 := F.frame.rk_space.ge.trans (rk_le_one _)

theorem exists_narrow (o : IsOpen V) (n : V.Nonempty) (l : V ⊆ F.label.window) : ∃ F' : Framing K, F'.label.window = V ∧ F.frame.IsCopy F'.frame := by
  obtain ⟨T⟩ := (F.label.narrow o n l).nonempty_source F.pos F.unit_le
  have v := o.measurableSet
  have a := F.label.off_cut V
  refine ⟨⟨_, _, F.pos, T⟩, rfl, F.isCopy_of_joins T (c := 1) (Φ := F.label.only V)
    ⟨a.left_apply, a.commute_app, l, fun m => ?_, fun γ z => ?_⟩ .one (by simp) (by simp)⟩
  · dsimp only; rw [← F.label.cut_inter v m, ← F.label.cut_inter (m.inter v) v]; congr 1; grind
  · simp only [F.label.cut_mul_move v, mul_assoc, F.label.cut_inter (v.const_smul γ⁻¹) v, ← F.label.cut_inter v v, inter_self]

theorem exists_shrink {r} (p : 0 < r) (l : r ≤ rk F.frame.space) :
    ∃ F' : Framing K, F'.label.window = F.label.window ∧ rk F'.frame.space = r ∧ F.frame.IsCopy F'.frame := by
  have q := p.trans_le l
  obtain ⟨e, t, d⟩ := F.label.exists_part (div_pos p q) ((div_le_one q).2 l) F.source.countable
  have u : (F.label.shrink e).cellUnit * (rate * F.w) ^ 2 = r := by
    simp only [← (eq_div_iff q.ne').1 t, F.frame.rk_space, frame_unit, frame_width, Cuts.cellUnit]; ring
  obtain ⟨T⟩ := Label.nonempty_source _ F.pos (u.trans_le (l.trans (rk_le_one _)))
  have a := F.label.off_part e
  have c {x : Bop K} (o : x.On F.label.allSites) := (o.commute e.on_op e.disjoint).eq
  refine ⟨⟨_, _, F.pos, T⟩, rfl, (Frame.rk_space _).trans u, F.isCopy_of_joins T (c := F.label.cut F.label.window) (Φ := F.label.left e.op)
    ⟨a.left_apply, a.commute_app, le_rfl, fun _ => ?_, fun γ z => ?_⟩ (e.on_op.mono d.subset_compl_left) (by rw [mul_assoc, e.idem]) rfl⟩
  · simp only [mul_assoc, e.idem, ← c (F.label.cut_on_allSites _)]
  · simp only [mul_assoc, e.idem, F.label.cut_window, ← c (F.label.on_move ..), ← c (F.label.cut_on_allSites _)]
    rw [← mul_assoc, (F.label.inner_move ..).right]

theorem exists_double (J : F.label.Second) (l : rk F.frame.space * 2 ≤ 1) :
    ∃ F' : Framing K, F'.label.window = F.label.window ∧ rk F'.frame.space = rk F.frame.space * 2 ∧ F'.frame.IsCopy F.frame := by
  have u : J.label.cellUnit * (rate * F.w) ^ 2 = rk F.frame.space * 2 := by simp only [F.frame.rk_space, frame_unit, frame_width, Cuts.cellUnit]; ring
  obtain ⟨T⟩ := Label.nonempty_source _ F.pos (u.trans_le l)
  obtain ⟨e, d⟩ := J.label.exists_block 1 T.countable
  have c {x : Bop K} (o : x.On J.label.allSites) (a b) := o.commute (e.on_entry a b) e.disjoint
  have o (a b) := Jets.Off.of_on (J := F.label.toJets) (e.on_entry a b) (e.disjoint.symm.mono_right subset_union_right)
  have a := ((o 0 0).mul (F.label.off_cut univ)).add ((o 1 0).mul (.of_on J.on_v J.disjoint))
  set b := e.entry 0 0 * F.label.cut univ + e.entry 1 0 * J.v
  have k {x} (i : F.label.Inner x) (o : x.On F.label.allSites) : b * J.twice x = x * b := by
    simp only [b, add_mul, mul_add, mul_assoc, J.cut_twice i, J.v_twice i, (c (o.mono (union_subset_union_left _ J.subset)) ..).left_comm, i.right]
  refine ⟨⟨_, _, F.pos, T⟩, rfl, (Frame.rk_space _).trans u, isCopy_of_joins ⟨_, _, F.pos, T⟩ F.source (Φ := F.label.left b)
    (c := e.entry 0 0 + J.u * F.label.cut univ * e.entry 0 1) ⟨a.left_apply, a.commute_app, le_rfl,
      fun m => k (F.label.inner_cut m) (F.label.cut_on_allSites _), fun γ z => ?_⟩ (e.on_op.mono d.subset_compl_left) ?_ ?_⟩
  · exact (k (F.label.inner_move ..) (F.label.on_move ..)).symm.trans
      (show b * J.label.move γ z = b * J.label.move γ z * J.label.cut J.label.window by rw [mul_assoc, Cuts.cut_window, (J.label.inner_move ..).right])
  · have p := (c ((F.label.on_cut univ).mono (J.subset.trans subset_union_left)) 0 0).eq
    have q := (c (J.on_v.mono subset_union_left) 0 0).eq
    simp [b, Label.Second.twice, F.label.cut_window, ← e.corner, add_mul, mul_add, mul_assoc, ← mul_assoc (e.entry _ _) (e.entry _ _), e.mul, p, q]
  · have := e.rank_op
    push_cast at this ⊢; linear_combination F.label.unit * this

end Framing

variable (K) in
theorem exists_full : ∃ w, ∀ T ∈ frames K, w ≤ T.width → ∃ T' ∈ frames K, T'.space = ⊤ ∧ T'.IsCopy T := by
  obtain ⟨V, m, o, v⟩ := (volume : Measure G).exists_isOpen_measure_lt_top 1
  have := haarRatio_pos
  obtain ⟨w, h⟩ := eventually_atTop.1 (((tendsto_pow_atTop two_ne_zero).const_mul_atTop (half_pos this)).eventually_ge_atTop (volume.real V))
  have k (n : ℕ) (F : Framing K) (a : w ≤ F.frame.width) (b : volume.real F.label.window ≤ volume.real V) (r : rk F.frame.space = 2⁻¹ ^ n) :
      ∃ F' : Framing K, F'.frame.space = ⊤ ∧ F'.frame.IsCopy F.frame := by
    induction n generalizing F with
    | zero => exact ⟨F, eq_of_le_of_rk_le le_top (r ▸ rk_le_one _), .refl _⟩
    | succ n ih =>
      have e : rk F.frame.space * 2 = 2⁻¹ ^ n := by rw [r]; ring
      have l := e.trans_le (pow_le_one₀ (by simp) (by norm_num))
      obtain ⟨J⟩ := F.label.nonempty_second <| by
        have := F.label.unit_pos
        rw [F.frame.rk_space, F.frame_unit, Cuts.cellUnit] at l
        grw [F.label.rank_cut_le, b, h _ a]; linarith
      obtain ⟨F', x, y, c⟩ := F.exists_double J l
      exact (ih F' (a.trans c.width.le) (x ▸ b) (y.trans e)).imp fun _ => .imp_right (·.trans c)
  refine ⟨w, ?_⟩
  rintro _ ⟨F, u, rfl⟩ l
  obtain ⟨g, n⟩ := F.label.nonempty
  obtain ⟨F₁, a, c⟩ := F.exists_narrow (F.label.isOpen_window.inter (o.smul g)) ⟨g, n, 1, m, mul_one g⟩ inter_subset_left
  obtain ⟨n, s⟩ := exists_pow_lt_of_lt_one (F₁.frame.rk_space ▸ mul_pos F₁.frame.unit_pos (pow_pos F₁.frame.width_pos 2)) two_inv_lt_one
  obtain ⟨F₂, b, r, d⟩ := F₁.exists_shrink (by positivity) s.le
  obtain ⟨F', t, e⟩ := k n F₂ (l.trans (c.trans d).width.ge)
    (by rw [b, a]; exact ENNReal.toReal_mono v.ne ((measure_mono inter_subset_right).trans_eq (measure_smul ..))) r
  exact ⟨_, ⟨F', u, rfl⟩, t, (e.trans (c.trans d).symm).translate u⟩

theorem Label.eventually_full (L : Label K Hs Γ G) : ∀ᶠ w in atTop, ∃ F : Framing K, F.w = w ∧ F.source.space = ⊤ := by
  obtain ⟨v, h⟩ := exists_full K
  filter_upwards [eventually_gt_atTop 0, (tendsto_id.const_mul_atTop rate_pos).eventually_ge_atTop v] with w p l
  obtain ⟨F, rfl, -⟩ := L.exists_framing p
  obtain ⟨_, ⟨F', u, rfl⟩, t, c⟩ := h _ F.frame_mem l
  exact ⟨F', mul_left_cancel₀ rate_pos.ne' c.width.symm, t⟩

end Lam

end SteinbergRankThree
