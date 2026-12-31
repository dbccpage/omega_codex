import Gln.GaussianModel.SteinbergForms.Variety.Jets.GenericCells
noncomputable section
namespace SteinbergForms.Variety.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Jets Cell

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P : Type} [MulAction G P] {ι κ : Type} [Finite ι] [Finite κ]
  {S : Variety Ω G P} (v : S.Var) {T T' : Frame Ω G P} {E E' α ψ : Cell G} {A B X Y Z : Ω.Sub ι} {ε : ℝ}

theorem dom_act (a : v.dom T A) (g : G) : v.dom T (v.act g A) := ⟨v.act.mem g a.1, on_emb _ a.1 a.2⟩

theorem spans_const (m : T ∈ v.frames) (c : v.const X) (o : On T.sitesᶜ X) : v.Spans T (X ⊓ T.space.pow ι) X :=
  ⟨v.isSection_const m c, v.dom_const c o, fun p => ⟨X, v.dom_const c o, by simp [p.le], .of_forall fun _ u A _ _ _ => by
    rw [v.act_const u c]; exact le_sup_of_le_left (inf_le_inf_left _ (T.K_pow_le ..))⟩⟩

theorem spans_K (m : T ∈ v.frames) (m' : T' ∈ v.frames) (d : Disjoint T.sites T'.sites) (f : S.Fits T ψ) (f' : S.Fits T' ψ) :
    v.Spans T (T.D T' ψ) (T'.K v.pt ψ) := by
  refine ⟨v.isSection_D m m' d f f', v.dom_K m' d ψ, fun {ε} p => ?_⟩
  obtain ⟨φ, i, -, -, l⟩ := ψ.exists_outside univ_mem (div_pos p T'.unit_pos)
  refine ⟨_, v.dom_K m' d φ, (T'.exc_le _ i.le).trans ((le_div_iff₀' T'.unit_pos).1 (by linarith)), ?_⟩
  filter_upwards [S.thin_le_D_sup i] with α h u A C c l
  rw [v.act_K u m', Lin.Sub.pow_unit, Lin.Sub.pow_unit, inf_comm]
  exact (h f f' d _ u c l).trans (sup_le_sup_left inf_le_left _)

namespace Spans
variable {v}

theorem sup (h : v.Spans T Y A) (k : v.Spans T Z B) : v.Spans T (Y ⊔ Z) (A ⊔ B) := by
  refine ⟨h.1.sup k.1, Class.sup _ h.dom k.dom, fun p => ?_⟩
  obtain ⟨A', a, _, h⟩ := h.layers (half_pos p)
  obtain ⟨B', b, _, k⟩ := k.layers (half_pos p)
  refine ⟨A' ⊔ B', Class.sup _ a b, by grw [excess_sup_sup]; linarith, ?_⟩
  filter_upwards [h, k] with α h k u D C c l
  rw [PHom.map_sup _ a.1 b.1, sup_inf_pow (Frame.off_indep_K _ _ (v.dom_act a u).2) (Frame.off_indep_K _ _ (v.dom_act b u).2),
    sup_sup_distrib_right]
  exact sup_le_sup (h u D C c l) (k u D C c l)

theorem map (h : v.Spans T Z B) (f : Mat ι κ) : v.Spans T (Z.map f) (B.map f) := by
  refine ⟨h.1.map f, Class.map _ h.dom, fun p => ?_⟩
  obtain ⟨B', b, e, h⟩ := h.layers p
  refine ⟨B'.map f, Class.map _ b, (excess_map_le₃ ..).trans e, h.mono fun α h u D C c l => ?_⟩
  grw [PHom.map_map _ _ b.1, ← map_inf_pow (Frame.off_indep_K _ _ (v.dom_act b u).2), h u D C c l, Lin.Sub.map_sup]
  exact sup_le_sup_left (map_le_iff.2 (pow_le_comap ..)) _

theorem prod {Z B : Ω.Sub κ} (h : v.Spans T Y A) (k : v.Spans T Z B) : v.Spans T (Y.prod Z) (A.prod B) := by
  simpa only [prod_eq_sup] using (h.map .inl).sup (k.map .inr)

theorem le_excess_of_spans (h : v.Spans T Z B) (e : S.Fits T E) : T.unit * E.area * rk B ≤ exc Z ((T.K v.pt E).pow ι) := by
  refine le_of_small (f := fun ε => T.unit * E.area * (rk B - ε)) (g := fun _ => exc Z ((T.K v.pt E).pow ι)) fun ε p => ?_
  obtain ⟨B', b, _, h⟩ := h.layers p
  refine (mul_le_mul_of_nonneg_left (c := rk B') (by linarith [rk_le_rk_add_excess B B']) (mul_nonneg T.unit_pos.le E.area_nonneg)).trans ?_
  refine thin_layer_induction E.zero_le (p := fun E => T.unit * E.area * rk B' ≤ exc Z ((T.K v.pt E).pow ι)) (by simp) ?_
  filter_upwards [h] with α h D D' u _ a l i ih
  replace h := h u D _ (e.mono l) i
  have k := T.K_anti v.pt a
  have k' := Lin.Sub.pow_mono (κ := ι) k
  have o := (v.dom_act b u).2
  have r := rk_mono (le_inf (sup_le le_sup_right h) (sup_le k' inf_le_right))
  rw [rk_layer_pow (Frame.off_indep_K _ _ o) (Frame.off_indep_K _ _ o) k, ← excess_of_ge₂ k, S.excess_kernel_kernel (e.mono l) _ a,
    PartialRankEmbedding.rk_eq _ b.1, ← rk_pow] at r
  have s := rk_sup_add_inf (Z ⊔ (T.K v.pt D').pow ι) ((T.K v.pt D).pow ι)
  rw [sup_assoc, sup_eq_right.2 k'] at s
  rw [exc] at ih ⊢; linarith

end Spans

theorem exists_compl_K (m : T ∈ v.frames) (f : S.Fits T α) {R : Set Site} (c : R.Countable) (d : Disjoint T.sites R) :
    ∃ Q, v.const Q ∧ On Rᶜ Q ∧ T.K v.pt α ⊓ Q = ⊥ ∧ T.K v.pt α ⊔ Q = T.space ∧ rk Q = T.unit * α.area := by
  obtain ⟨Q, q, -, i, s, r⟩ := v.rich.exists_compl_in (v.field_le_overfield_const (v.field_K m α)) (v.const_space m)
  obtain ⟨g, N, h, -, -, n, o⟩ := exists_perm_fresh T.countable c Q
  refine ⟨perm g Q, v.const.perm_mem g q, On.compl o (Set.disjoint_union_right.2 ⟨d.symm, n⟩), ?_, ?_, by simp [r, S.exc_K f]⟩
  · simpa [On.fixed (T.on_K ..) h] using congr(perm g $i)
  · simpa [On.fixed (T.on_K ..) h, On.fixed T.on_space h] using congr(perm g $s)

theorem exists_excess_wide_le (m : T ∈ v.frames) (f : S.Fits T α) (s : E.supp ⊆ S.nhd) (c : v.const Y) : ∃ C w, ∀ T' ∈ v.frames,
    w ≤ T'.width.least → S.Fits T' α → Disjoint T'.sites T.sites → On T'.sitesᶜ Y →
      exc (Y ⊓ T'.space.pow ι) ((T'.D T α ⊔ T'.K v.pt E).pow ι) ≤ T'.unit * (E.area * exc Y ((T.K v.pt α).pow ι) + C / T'.width.least) := by
  obtain ⟨C, p, w, h⟩ := v.exists_le_excess_grid s
  obtain ⟨D, k⟩ := S.exists_le_rk_D f
  refine ⟨C * (Nat.card ι * D), w, fun T' m' l f' d o => ?_⟩
  obtain ⟨e, h⟩ := h T' m' l
  have y := v.isSection_const m' c
  have z := (v.isSection_D m' m d f' f).pow (ι := ι)
  have b : v.dom T' ((T.K v.pt α).pow ι) := Class.pow _ (v.dom_K m d α)
  replace h := h (y.inf z o b.2) (Class.inf _ (v.dom_const c o) b)
  have r : rk (Y ⊓ (T.K v.pt α).pow ι) - rk (Y ⊓ T'.space.pow ι ⊓ (T'.D T α).pow ι) / rk T'.space ≤ Nat.card ι * (D / T'.width.least) := by
    rw [sub_le_comm, le_div_iff₀ T'.rk_pos]
    have a₁ := (y.sup z).rk_le m' (Class.sup _ o b.2)
    have a₂ := rk_sup_add_inf (Y ⊓ T'.space.pow ι) ((T'.D T α).pow ι)
    have a₃ := congr(rk T'.space * $(rk_sup_add_inf Y ((T.K v.pt α).pow ι)))
    have a₄ := mul_le_mul_of_nonneg_left (k T' e.mem d v.pt) (Nat.card ι).cast_nonneg
    simp only [rk_pow, rk_inf_pow (Frame.off_indep_space o)] at a₂ a₃
    linarith
  have u : exc (Y ⊓ T'.space.pow ι) _ ≤ _ := (excess_mono₃ le_sup_right le_rfl).trans (S.excess_mark_kernel e v.pt o).le
  grw [Lin.Sub.pow_sup, ← inf_le_right (a := Y ⊓ T'.space.pow ι) (b := (T'.D T α).pow ι), excess_sup_eq_sub₄, sup_inf_self, u, ← h, excess_eq_rank_sub_rank_inf₂ Y]
  have := mul_le_mul_of_nonneg_left r (mul_pos T'.unit_pos p).le
  simp only [div_eq_mul_inv] at this ⊢; linarith

theorem excess_diagonal_kernel (f : S.Fits T ψ) (f' : S.Fits T' ψ) (d : Disjoint T.sites T'.sites) (e : S.Fits T E) :
    exc (T.D T' ψ) (T.K v.pt E) = T.unit * E.area * (rk T'.space - T'.unit * ψ.area) := by
  have h := S.excess_diagonal_jets f f' d e v.pt
  have o := On.compl T'.on_space d
  have k := excess_inf_pow₃ (Frame.off_indep_space o).symm (Frame.off_indep_K v.pt E o).symm
  rw [Lin.Sub.pow_unit, S.exc_K e] at k
  rw [excess_sup_eq_sub₄, sup_eq_left.2 (T.D_le ..), k, excess_inf_of_le₅ (T.D_le_right ..)] at h
  linarith

theorem inf_D_sup_le (f : S.Fits T α.star) (f' : S.Fits T' α.star) (d : Disjoint T.sites T'.sites) (e : S.Fits T E) (i : Margin α.star E E') :
    (T'.D T α ⊔ T'.K v.pt E') ⊓ T.space ≤ T.D T' α.star ⊔ T.K v.pt E := by
  rw [← T'.D_star, sup_inf_assoc_of_le _ (T.D_le_left ..), inf_comm, ← T.K_zero v.pt]
  exact sup_le le_sup_left ((S.le_D_sup f f' d e v.pt (by rwa [Cell.sub_zero])).trans (sup_le_sup_left inf_le_left _))

theorem excess_kernel_mul_le (m : T ∈ v.frames) (e : S.Fits T E) (c : v.const Y) (l : Y ≤ T.space.pow ι) (f : S.Fits T α) (f' : S.Fits T α.star)
    (i : Margin α.star E E') (s : E'.supp ⊆ S.nhd) : exc Y ((T.K v.pt E).pow ι) * α.area ≤ E'.area * exc Y ((T.K v.pt α).pow ι) := by
  obtain ⟨C, w, h⟩ := v.exists_excess_wide_le m f s c
  obtain ⟨R, -, r, y⟩ := On.exists_countable (on_univ Y)
  rw [← add_zero (E'.area * _)]
  refine ge_of_tendsto (((tendsto_const_nhds (x := C)).div_atTop tendsto_id).const_add _) ?_
  filter_upwards [eventually_ge_atTop w, eventually_ge_atTop ‖T.width‖, eventually_gt_atTop 0] with t a b p
  obtain ⟨T', m', t', d⟩ := v.exists_frame_off (T.countable.union r) (Width.pos_const.2 p)
  obtain rfl : T'.width.least = t := by simp [t']
  replace b := Width.le_of_norm_le b
  have ⟨d₁, d₂⟩ := Set.disjoint_union_right.1 d
  have g := f'.of_width_le (v.subset m') b
  obtain ⟨Q, q, o, -, u, n⟩ := v.exists_compl_K m' g (T.countable.union r) d
  have o' : On T.sitesᶜ Q := On.mono o (by simp)
  have k : T.K v.pt E = (T.D T' α.star ⊔ T.K v.pt E) ⊓ T.mark v.pt E Q := by
    refine eq_of_le_of_rk_le (le_inf le_sup_right (by simp [Frame.mark])) ?_
    have a₁ := ((v.spans_K m m' d₁.symm f' g).sup (v.spans_const m q o')).le_excess_of_spans e
    have a₂ := rk_sup_add_inf (T.D T' α.star ⊔ T.K v.pt E) (T.mark v.pt E Q)
    have a₃ := v.excess_diagonal_kernel f' g d₁.symm e
    have a₄ : T.D T' α.star ⊔ T.K v.pt E ⊔ T.mark v.pt E Q = T.D T' α.star ⊔ Q ⊓ T.space ⊔ T.K v.pt E := by
      simp only [Frame.mark, Lin.Sub.pow_unit]; ac_rfl
    simp only [exc, a₄, S.rk_mark e _ o', Lin.Sub.pow_unit, u, n] at a₁ a₂ a₃
    linarith
  have j : (T'.D T α ⊔ T'.K v.pt E') ⊓ (T.space ⊓ Q) ≤ T.K v.pt E := by
    refine (le_inf ((inf_le_inf_left _ inf_le_left).trans (v.inf_D_sup_le f' g d₁.symm e i)) (le_sup_of_le_right ?_)).trans k.ge
    rw [Lin.Sub.pow_unit, inf_comm Q]; exact inf_le_right
  refine le_of_mul_le_mul_left (le_trans ?_ (h T' m' a (f.of_width_le g.mem b) d₁ (On.compl y d₂))) T'.unit_pos
  rw [mul_left_comm, ← α.area_star, ← n, ← excess_inf_pow₃ (On.indep_compl (On.inr y) o) (On.indep_compl (Class.pow _ (T.on_K ..)) o'), excess_inf_of_le₅ inf_le_right]
  grw [← j, Lin.Sub.pow_inf, Lin.Sub.pow_inf, excess_inf_of_le₅ (inf_le_inf_right _ l), ← u]
  gcongr; exact le_sup_right

variable {v} in
theorem Spans.excess_eq_of_spans (h : v.Spans T Z B) (m : T ∈ v.frames) (e : S.Fits T E) : exc Z ((T.K v.pt E).pow ι) = T.unit * E.area * rk B := by
  refine le_antisymm ?_ (h.le_excess_of_spans e)
  have t := ((by fun_prop : Continuous fun Q => exc Z (pow ι Q)).tendsto _).comp (T.tendsto_K_lower v.pt E)
  refine le_of_tendsto (t.mono_left nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall (s := .Ioi 0) fun δ d => ?_)
  dsimp only [Function.comp]
  refine le_of_small (f := fun _ => exc Z ((T.K v.pt (E.lower δ)).pow ι)) (g := fun ε => E.area * (T.unit * rk B + ε)) fun ε p => ?_
  obtain ⟨α, a, z, f, f', i⟩ := ((h.1.eventually_thin_excess_le m h.dom.2 p).and <| thin_ne_zero.and <| (S.thin_fits e.mem).and <|
    tendsto_star_thin.eventually ((S.thin_fits e.mem).and (E.inside_lower d).margin_left)).exists
  refine le_of_mul_le_mul_right ((v.excess_kernel_mul_le m (e.lower δ) h.const h.le f f' i e.small).trans ?_) (Cell.area_pos.2 z)
  nlinarith [E.area_nonneg]

end SteinbergForms.Variety.Var
