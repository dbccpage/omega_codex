import Gln.GaussianModel.SteinbergRankThree.Surface.Jets.SpanningSections
noncomputable section
namespace SteinbergRankThree.Surface.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Jets

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {ι κ : Type} [Finite ι] [Finite κ]
  {S : Surface Ω G P} (v : S.Var) {T T' : Frame Ω G P} {E E' α ψ : Profile G} {A B X Y Z : Ω.Sub ι} {U : Level G} {ε : ℝ}

theorem mem_of_near_mark {F : SubField Ω} (l : v.const ≤ F) (m : T ∈ v.frames) (o : On T.sitesᶜ A)
    (h : ∀ ε > 0, ∃ α X, α ≠ 0 ∧ S.Fits T α ∧ F (T.K v.pt α) ∧ F X ∧ dist X (T.mark v.pt α A) ≤ ε * α.area) : F A := by
  refine F.closed.of_dist fun ε p => ?_
  have u := T.unit_pos
  obtain ⟨α, X, z, f, k, x, h⟩ := h (ε * T.unit / 2) (by positivity)
  have a := Divisor.area_pos.2 z
  obtain ⟨R, -, r, oa⟩ := On.exists_countable (on_univ A)
  obtain ⟨R', -, r', ox⟩ := On.exists_countable (on_univ X)
  have e := S.rk_sub_rk_K f v.pt
  obtain ⟨c, i, d⟩ := v.rich.exists_cancel (v.field_le_overfield_const (v.field_K m α)) (v.const_space m)
    ((T.K_le ..).lt_of_ne fun n => by rw [n] at e; nlinarith) T.countable (T.on_K ..) T.on_space (r.union r')
  refine ⟨c.down X, (i.mono l).down k x, ?_⟩
  have n : On c.newᶜ A := On.compl (On.inl oa) d
  have s : c.down (T.mark v.pt α A) = A := by
    rw [Frame.mark_eq, c.down_inf_source, c.down_sup_kernel, c.down_off (Set.compl_union .. ▸ On.inter o n)]
  rw [dist_comm, ← s]
  refine (c.dist_down_le (On.compl (On.inr ox) d)
    (Class.sup _ (Class.pow _ (c.off_new (T.on_K ..))) (Class.inf _ n (Class.pow _ (c.off_new T.on_space))))).trans_lt ?_
  rw [e, div_lt_iff₀ (by positivity)]
  exact h.trans_lt (by linarith [mul_pos p (mul_pos u a)])

variable {v} in
theorem Spans.thin_dist (s : v.Spans T Z B) (m : T ∈ v.frames) (p : 0 < ε) :
    ∀ᶠ α in Maass.thin G, dist (Z ⊔ (T.K v.pt α).pow ι) (T.mark v.pt α B) ≤ ε * α.area := by
  filter_upwards [S.thin_fits (v.subset m), s.thin (half_pos p)] with α e t
  have r := s.excess_eq_of_spans₂ m e
  rw [exc] at r
  grw [dist_eq_two_mul_excess, excess_sup_le₂, S.rk_mark e _ s.dom.2]
  linarith [excess_eq_zero₂.2 (T.K_le_mark v.pt α (A := B))]

theorem field_le_of_thin {F : SubField Ω} (l : v.const ≤ F) (h : ∀ T ∈ v.frames, ∀ᶠ α in thin G, F (T.K v.pt α)) : v.field ≤ F := by
  refine v.field_le_of_fits l univ_mem fun T' m' ψ f' _ => ?_
  obtain ⟨T, m, f, -, d⟩ := v.exists_fits_off T'.countable f'.small 0
  have s := v.spans_K m m' d f f'
  refine v.mem_of_near_mark l m s.dom.2 fun ε p => ?_
  obtain ⟨α, z, e, k, t⟩ := (thin_ne_zero.and <| (S.thin_fits f.mem).and <| (h T m).and (s.thin_dist m p)).exists
  exact ⟨α, _, z, e, k, Class.sup _ (l s.const) (Class.pow _ k), t⟩

def exprs (m : T ∈ v.frames) : Class Ω where
  Mem {ι} _ A := ∃ (κ : Type) (_ : Finite κ) (f : Mat ι κ) (Z B : Ω.Sub κ), v.Spans T Z B ∧ A = B.comap f
  top := ⟨_, ‹_›, 1, _, _, v.spans_const m (Class.top _) (Class.top _), rfl⟩
  inf := by rintro _ _ _ _ ⟨_, _, f, _, _, s, rfl⟩ ⟨_, _, g, _, _, t, rfl⟩; exact ⟨_, inferInstance, f.pair g, _, _, s.prod t, (comap_pair_prod ..).symm⟩
  comap := by rintro _ _ _ _ g _ ⟨_, _, f, _, _, s, rfl⟩; exact ⟨_, _, f.comp g, _, _, s, Lin.Sub.comap_comap ..⟩
  map := by
    rintro ι κ _ _ g _ ⟨μ, _, f, Z, B, s, rfl⟩
    refine ⟨μ ⊕ κ, inferInstance, .inr, _, _, (s.map .inl).sup ((v.spans_const m (Class.top _) (Class.top _)).map (f.pair g)), ?_⟩
    ext y
    simp only [Lin.Sub.mem_map, Lin.Sub.mem_comap, Lin.Sub.mem_sup]
    constructor
    · rintro ⟨x, b, rfl⟩
      exact ⟨_, ⟨_, neg_mem b, rfl⟩, _, ⟨x, trivial, rfl⟩, by ext (_ | _) <;> simp⟩
    · rintro ⟨_, ⟨b, h, rfl⟩, _, ⟨x, -, rfl⟩, e⟩
      refine ⟨x, ?_, funext fun k => by simpa using congr_fun e (.inr k)⟩
      convert neg_mem h
      exact funext fun k => eq_neg_of_add_eq_zero_right (by simpa using congr_fun e (.inl k))

theorem exprs_le (m : T ∈ v.frames) : v.exprs m ≤ v.dom T := by rintro _ _ _ ⟨_, _, f, _, _, s, rfl⟩; exact Class.comap _ s.dom

variable {v} in
theorem Spans.exprs (s : v.Spans T Z B) (m : T ∈ v.frames) : v.exprs m B := ⟨_, _, 1, _, _, s, by simp⟩

theorem dom_le_closure (m : T ∈ v.frames) : v.dom T ≤ (v.exprs m).closure := by
  refine fun ι _ A a => Class.closure_iff.2 fun ε p => ?_
  let K (q : {q : Frame Ω G P × Profile G // q.1 ∈ v.frames ∧ S.Fits q.1 q.2 ∧ S.Fits T q.2}) := q.1.1.K v.pt q.1.2
  have l := v.field_le_of_thin (v.const.le_adjoin K) fun T' m' => ((S.thin_fits (v.subset m')).and (S.thin_fits (v.subset m))).mono
    fun α f => v.const.adjoin_self K ⟨(T', α), m', f⟩
  obtain ⟨n, π, q, R, c, h⟩ := SubField.exists_expr_pi (l a.1) p
  obtain ⟨N, s, cN, oA⟩ := On.exists_countable a.2
  obtain ⟨M, -, cM, oR⟩ := On.exists_countable (on_univ R)
  obtain ⟨g, f, d⟩ := exists_perm_disjoint cN (cM.union (Set.countable_iUnion fun i => ((q i).1.1.move (π i)).countable)) T.countable
    (Set.subset_compl_iff_disjoint_left.1 s)
  rw [Set.image_union, Set.disjoint_union_right, Set.image_iUnion, Set.disjoint_iUnion_right] at d
  rw [← (perm g).dist_eq, On.fixed oA f, Hom.map_relImage, Lax.map_pi] at h
  refine ⟨_, Class.relImage _ ((v.spans_const m (v.const.perm_mem g c) (On.compl (On.image oR g) d.1)).exprs m) (Class.pi _ fun i => ?_), h⟩
  exact (v.spans_K m (v.move_mem (v.move_mem (q i).2.1 (π i)) g) (d.2 i) (q i).2.2.2 (((q i).2.2.1.move _).move g)).exprs m

end SteinbergRankThree.Surface.Var
