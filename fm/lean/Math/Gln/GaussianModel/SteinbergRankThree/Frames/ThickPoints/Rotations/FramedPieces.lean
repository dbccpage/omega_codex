import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.Rotations.ProductErrors
import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.Rotations.Presentation

namespace SteinbergRankThree.Surface.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Rotations

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} (v : S.Var)

section
variable {p q : JetPiece Ω} {R : Set Site} {X Y Z A : Ω.Sub Unit} {E : Profile G} {ε : ℝ}

theorem exists_near_pad (r : R.Countable) (a : v.field A) (o : On Rᶜ A) (e : 0 < ε) : ∃ B, v.BoundedDeficitClass B ∧ On Rᶜ B ∧ (v.const A → B = A) ∧
    ∀ᶠ β : Profile G in thin G, ∀ᶠ T in v.fresh, dist (T.K v.pt β ⊔ v.Γ T B) (T.K v.pt β ⊔ A ⊓ T.space) ≤ T.unit * β.area * ε := by
  replace e : 0 < ε / 4 := by positivity
  obtain ⟨B, b, oB, c, d⟩ : ∃ B, v.BoundedDeficitClass B ∧ On Rᶜ B ∧ (v.const A → B = A) ∧ dist B A < ε / 4 := by
    by_cases c : v.const A
    · exact ⟨A, v.boundedDeficitClass_const c, o, fun _ => rfl, by rwa [dist_self]⟩
    obtain ⟨B, b, d⟩ := v.exists_boundedDeficitClass_dist_lt a e
    obtain ⟨g, x, o⟩ := Maass.exists_perm_off r o B
    exact ⟨_, v.boundedDeficitClass_perm b g, o, c.elim, by rwa [← x, (perm g).dist_eq, dist_comm]⟩
  refine ⟨B, b, oB, c, ?_⟩
  filter_upwards [(v.tendsto_acts_thin b.1).eventually_le_const e, S.thin_isCell] with β n s
  obtain ⟨D, w, h⟩ := v.exc_jets_sections_le s.small
  obtain ⟨w', k⟩ := BoundedDeficitClass.exists_wide b D (mul_pos s.pos e)
  filter_upwards [v.fresh_mem, v.fresh_fits s.small, v.fresh_wide w, v.fresh_wide w', v.fresh_dom b.1, v.fresh_off A] with T m f l l' y x
  have i : v.Γ T B ⊔ (T.K v.pt β).pow Unit ≤ v.jets T β B := sup_le (v.Γ_le_jets m f y) (v.K_le_jets ..)
  have t := dist_triangle4 (v.Γ T B ⊔ (T.K v.pt β).pow Unit) (v.jets T β B) (T.mark v.pt β B) (T.mark v.pt β A)
  have := T.unit_pos
  have := s.pos
  grw [GaussianFoundations.dist_of_le i, ← excess_of_ge₂ i, h T m l y, v.dist_jets_mark m f y, S.dist_mark f _ y.2 x, n, d, mul_right_comm D, k T m l' y.2] at t
  simp only [Frame.mark, pow_unit, sup_comm (v.Γ T B)] at t; linarith

theorem exists_near_piece (r : R.Countable) (f : q.In v.field.toClass) (o : q.In (On Rᶜ)) (e : 0 < ε) :
    ∃ (Y Z A : Ω.Sub Unit) (Q : Set Site), v.BoundedDeficitClass A ∧ On Rᶜ Y ∧ On Rᶜ Z ∧ On Rᶜ A ∧ (v.const q.src → Y = q.src) ∧ (v.const q.rel → Z = q.rel) ∧ Q.Countable ∧
      ∀ᶠ β : Profile G in thin G, ∀ᶠ T' in v.fresh, ∀ C, On (R ∪ Q)ᶜ C → C ⊓ T'.space = ⊥ → ∀ᶠ T in v.fresh,
        ∀ {E} {p : JetPiece Ω}, S.IsCell E → v.field p.ker → p.In (On R) →
          |v.sizeOn E (p * JetPiece.mk ((C ⊔ v.Γ T' Y) ⊓ T.space) ((C ⊔ (T'.K v.pt β ⊔ v.Γ T' Z)) ⊓ T.space) (T.K v.pt β ⊔ v.Γ T A)) -
            T.unit * β.area * (T'.unit * β.area) * v.sizeOn E (p * q)| ≤ T.unit * β.area * (T'.unit * β.area) * ε := by
  replace e : 0 < ε / 3 := by positivity
  obtain ⟨Y, -, oY, cY, hY⟩ := v.exists_near_pad r f.src o.src e
  obtain ⟨Z, -, oZ, cZ, hZ⟩ := v.exists_near_pad r f.rel o.rel e
  obtain ⟨A, a, oA, -, hA⟩ := v.exists_near_pad r f.ker o.ker e
  obtain ⟨Q, sQ, cQ, oQ⟩ := On.exists_countable_family (X := ![q.src, q.rel, q.ker, Y, Z, A]) (S := Rᶜ)
    (by simpa [Fin.forall_fin_succ] using ⟨o.src, o.rel, o.ker, oY, oZ, oA⟩)
  refine ⟨Y, Z, A, Q, a, oY, oZ, oA, cY, cZ, cQ, ?_⟩
  filter_upwards [hY, hZ, hA, S.thin_isCell] with β hY hZ hA s
  filter_upwards [hY, hZ, v.fresh_fits s.small, v.fresh_disjoint (r.union cQ)] with T' hY hZ f' d' C oC i
  obtain ⟨V, sV, cV, oC⟩ := On.exists_countable oC
  obtain ⟨dR', dQ'⟩ := Set.disjoint_union_right.1 (d'.union_left (Set.subset_compl_iff_disjoint_right.1 sV))
  replace cV := T'.countable.union cV
  replace oC : On (T'.sites ∪ V) C := On.inr oC
  filter_upwards [hA, v.fresh_mem, v.fresh_fits s.small, v.fresh_disjoint r, v.fresh_disjoint cQ, v.fresh_disjoint cV] with T hA m fT dR dQ dV E p c fp op
  let w : Pads Ω := ⟨Q, T.sites, T'.sites ∪ V, T.space, T.K v.pt β, C ⊔ T'.space, C ⊔ T'.K v.pt β, ⟨T.on_space, T.on_K ..⟩,
    ⟨Class.sup _ oC (On.inl T'.on_space), Class.sup _ oC (On.inl (T'.on_K ..))⟩, T.K_le .., sup_le_sup_left (T'.K_le ..) _, dV.union_right dQ, dV.symm.union_right dQ'⟩
  have le (T) (X : Ω.Sub Unit) : v.Γ T X ≤ T.space := by simpa using v.Γ_le T X
  have on {X : Ω.Sub Unit} (x : On Q X) : On (T'.sites ∪ V ∪ Q) (v.Γ T' X) := On.mono (v.on_Γ T' x) (Set.union_subset_union_left _ Set.subset_union_left)
  have h := v.abs_sizeOn_padded (a := ⟨C ⊔ v.Γ T' Y, C ⊔ (T'.K v.pt β ⊔ v.Γ T' Z), T.K v.pt β ⊔ v.Γ T A⟩) c w (v.const_space m) (v.field_K m β)
    ⟨Class.sup _ (On.inl oC) (on (oQ 3)), Class.sup _ (On.inl oC) (Class.sup _ (On.inl (On.inl (T'.on_K ..))) (on (oQ 4))),
      Class.sup _ (On.inl (T.on_K ..)) (v.on_Γ T (oQ 5)), sup_le_sup_left (le ..) _,
      ⟨sup_le_sup_left le_sup_left _, sup_le_sup_left (sup_le (T'.K_le ..) (le ..)) _⟩, le_sup_left, sup_le (T.K_le ..) (le ..)⟩
    (Class.sup _ (v.field_K m β) (v.const_le (v.const_Γ T A))) f.ker fp ⟨oQ 0, oQ 1, oQ 2⟩ op (r.union ((T.countable.union cV).union cQ))
    ((dR.union_left dR').union_left (Set.subset_compl_iff_disjoint_right.1 sQ))
  have x : exc (C ⊔ T'.space) (C ⊔ T'.K v.pt β) = T'.unit * β.area := by
    have : exc (C ⊔ T'.space) (C ⊔ T'.K v.pt β) = exc T'.space (T'.K v.pt β ⊔ C) := by unfold exc; congr 2 <;> ac_rfl
    rw [this, ← Jets.excess_inf_of_le₈ le_rfl, sup_inf_assoc_of_le _ (T'.K_le ..), i, sup_bot_eq, S.exc_K f']
  have d {X : Ω.Sub Unit} (o : On Q X) (W) : dist (C ⊔ W) (C ⊔ (T'.K v.pt β ⊔ X ⊓ (C ⊔ T'.space))) ≤ dist W (T'.K v.pt β ⊔ X ⊓ T'.space) := by
    rw [(On.indep_compl o (On.compl oC dQ'.symm)).inf_sup (On.indep_compl o (On.compl (On.inl T'.on_space) dQ'.symm)), sup_left_comm (T'.K _ _),
      ← sup_assoc C, sup_eq_left.2 (inf_le_right (a := X))]
    exact (GaussianFoundations.dist_sup_sup ..).trans (by rw [dist_self, zero_add])
  simp only [w, Pads.gap, Pads.mark, x, S.exc_K fT, sup_assoc] at h
  rw [sup_left_comm _ C (v.Γ T' Y), sup_left_idem] at h
  have := T.unit_pos
  have := T'.unit_pos
  have := s.pos
  grw [d (X := q.src) (oQ 0), d (X := q.rel) (oQ 1), hY, hZ, hA] at h
  rw [abs_le] at h ⊢; constructor <;> linarith [h.1, h.2]

theorem sizeOn_mul_cut {N : Ω.Sub Unit} (e : S.IsCell E) (a : v.field A) (f : v.field p.ker) (n : v.const N) (o : p.In (On R)) (oN : On Rᶜ N)
    (x : X ≤ N) (l : A ≤ N) (i : Indep Z N) : v.sizeOn E (p * JetPiece.mk X (N ⊓ Z) A) = v.sizeOn E (p * JetPiece.mk X Z A) := by
  obtain ⟨Q, -, r, u⟩ := On.exists_countable_family (X := ![p.src, p.rel, p.ker, X, Z, A, N]) (S := .univ) (by simp)
  obtain ⟨V, D, d⟩ := v.exists_jetEmb e r
  replace u (i) := On.mono (u i) d.subset_compl_left
  have up : p.In (On Vᶜ) := ⟨u 0, u 1, u 2⟩
  have uA : On Vᶜ A := u 5
  have uN : On Vᶜ N := u 6
  have h := exc_sup_inf_eq_of_indep (inf_le_of_right_le (a := p.src) x) ((D.emb.mono (X := A) (Y := N) ⟨a, uA⟩ ⟨v.const_le n, uN⟩ l).trans (D.const n uN).le)
    (On.indep_compl (Class.sup _ (On.inr o.rel) (D.on f up.ker o.ker)) (Set.compl_union .. ▸ On.inter uN oN)) i
  rw [D.sizeOn_eq (p := p * JetPiece.mk X (N ⊓ Z) A) (Class.sup _ f a) (up.mul ⟨u 3, Class.inf _ uN (u 4), uA⟩),
    D.sizeOn_eq (p := p * JetPiece.mk X Z A) (Class.sup _ f a) (up.mul ⟨u 3, u 4, uA⟩)]
  simp only [JetPiece.mul_src, JetPiece.mul_rel, JetPiece.mul_ker, D.emb.map_sup ⟨f, up.ker⟩ ⟨a, uA⟩]
  convert h using 2 <;> ac_rfl

theorem sizeOn_mul_le_of_const (e : S.IsCell E) (a : v.field A) (f : v.field p.ker) (x : v.const X) (y : v.const Y) (o : On R p.src)
    (oY : On Rᶜ Y) (oZ : On Rᶜ Z) (oA : On Rᶜ A) : v.sizeOn E (p * JetPiece.mk X Z A) ≤ exc X (Y ⊔ A) + v.sizeOn E (p * JetPiece.mk Y Z A) := by
  have c (q : JetPiece Ω) : p * q = q * p := JetPiece.ext (inf_comm ..) (sup_comm ..) (sup_comm ..)
  grw [c, c, v.sizeOn_mul_le_add e a f oY oZ oA (by simpa), v.sizeOn_le_of_le (X := X) (Z := Z ⊔ Y) e a a le_rfl le_sup_right le_rfl, sizeOn,
    v.acts_const_left e a (Class.sup _ x y), v.acts_const_left e a y, excess_sup_sub]

end

variable {F : Set (Frame Ω G P)} (l : F ⊆ v.frames) (h : ∀ (w : ℝ) (R : Set Site), R.Countable → ∃ T ∈ F, w ≤ T.width ∧ Disjoint T.sites R)
include l h

theorem exists_of_fresh {p : Frame Ω G P → Prop} : (∀ᶠ T in v.fresh, p T) → ∃ T ∈ F, p T := fun ⟨R, r, w, k⟩ =>
  let ⟨T, m, a, b⟩ := h w R r; ⟨T, m, k T (l m) b a⟩

variable {q : JetPiece Ω} {R : Set Site} (r : R.Countable) (f : q.In v.field.toClass) (o : q.In (On Rᶜ)) (w : ℝ) {ε : ℝ} (e : 0 < ε)
include r f o e

theorem exists_framed :
    ∀ᶠ β : Profile G in thin G, ∃ T ∈ F, ∃ T' ∈ F, ∃ Y Z, w ≤ T.width ∧ S.Fits T β ∧ S.Fits T' β ∧
      Disjoint T.sites R ∧ Disjoint T'.sites R ∧ Disjoint T.sites T'.sites ∧ (∀ X ∈ [Y, Z], v.const X ∧ On Rᶜ X ∧ X ≤ T.space) ∧
        (q.src = ⊤ → Y = T.space) ∧ ∃ κ > 0, ∀ {E p}, S.IsCell E → p.In v.field.toClass → p.In (On R) →
          |v.sizeOn E (p * v.framed T T' β Y Z) - κ * v.sizeOn E (p * q)| ≤ κ * ε := by
  obtain ⟨Y, Z, A, Q, -, oY, oZ, oA, top, -, cQ, H⟩ := v.exists_near_piece r f o e
  filter_upwards [H, S.thin_isCell] with β H s
  obtain ⟨T', m', H, f', d'⟩ := v.exists_of_fresh l h (H.and <| (v.fresh_fits s.small).and (v.fresh_disjoint (r.union cQ)))
  obtain ⟨C, c, oC, i⟩ := v.rich.exists_isCompl_off (le_baseConstantPart (v.const_space (l m'))) (r.union cQ) (On.compl T'.on_space d'.symm)
  obtain ⟨T, m, H, fT, d, dT, wide, tC, tZ⟩ := v.exists_of_fresh l h ((H C oC i.symm.inf_eq_bot).and <| (v.fresh_fits s.small).and <| (v.fresh_disjoint r).and <|
    (v.fresh_disjoint T'.countable).and <| (v.fresh_wide w).and <| (v.fresh_off (C ⊔ v.Γ T' Z)).and (v.fresh_off (T'.K v.pt β)))
  replace d' := (Set.disjoint_union_right.1 d').1
  have g {X : Ω.Sub Unit} (x : On Rᶜ X) : (v.const.toClass ⊓ On Rᶜ) ((C ⊔ v.Γ T' X) ⊓ T.space) :=
    Class.inf _ (Class.sup _ ⟨c, On.mono oC (by simp)⟩ ⟨v.const_Γ .., On.mono (v.on_Γ T' x) (Set.union_subset d'.subset_compl_right le_rfl)⟩)
      ⟨v.const_space (l m), On.compl T.on_space d.symm⟩
  refine ⟨T, m, T', m', (C ⊔ v.Γ T' Y) ⊓ T.space, (C ⊔ v.Γ T' Z) ⊓ T.space ⊔ v.Γ T A, wide, fT, f', d, d', dT, ?_, fun t => ?_, _,
    mul_pos (mul_pos T.unit_pos s.pos) (mul_pos T'.unit_pos s.pos), fun {E p} c fp op => ?_⟩
  · simp only [List.forall_mem_cons]
    exact ⟨⟨(g oY).1, (g oY).2, inf_le_right⟩, ⟨Class.sup _ (g oZ).1 (v.const_Γ ..),
      Class.sup _ (g oZ).2 (On.mono (v.on_Γ T oA) (Set.union_subset d.subset_compl_right le_rfl)), sup_le inf_le_right (by simpa using v.Γ_le T A)⟩, by simp⟩
  · rw [top (t ▸ Class.top _), t, v.Γ_const (l m') (Class.top _) (Class.top _), top_inf_eq, pow_unit, i.symm.sup_eq_top, top_inf_eq]
  have k := v.sizeOn_const (p := p * v.framed T T' β ((C ⊔ v.Γ T' Y) ⊓ T.space) ((C ⊔ v.Γ T' Z) ⊓ T.space)) c
    (Class.sup _ fp.ker (v.field_K (l m) β)) (v.const_Γ T A)
  replace H := H c fp.ker op
  rw [sup_left_comm C, (Frame.off_indep_space tZ).sup_inf (Frame.off_indep_space tC)] at H
  refine le_of_eq_of_le (congrArg (|· - _|) ((congrArg _ ?_).trans (k.trans (congrArg _ ?_)))) H <;>
    apply JetPiece.ext <;> simp only [JetPiece.mul_src, JetPiece.mul_rel, JetPiece.mul_ker, framed] <;> ac_rfl

theorem exists_framed_free (z : q.rel = ⊥) :
    ∀ᶠ β : Profile G in thin G, ∃ T ∈ F, ∃ T' ∈ F, ∃ Y Z, w ≤ T.width ∧ S.Fits T β ∧ S.Fits T' β ∧
      Disjoint T.sites R ∧ Disjoint T'.sites R ∧ Disjoint T.sites T'.sites ∧ (∀ X ∈ [Y, Z], v.const X ∧ On Rᶜ X ∧ X ≤ T.space) ∧
        Z = ⊥ ∧ ∃ κ > 0, ∀ {E p}, S.IsCell E → p.In v.field.toClass → p.In (On R) →
          |v.sizeOn E (p * v.framed T T' β Y Z) - κ * v.sizeOn E (p * q)| ≤ κ * ε := by
  obtain ⟨Y, Z, A, Q, a, oY, -, oA, -, bot, -, H⟩ := v.exists_near_piece r f o (half_pos e)
  obtain rfl := (bot (z ▸ Class.bot _)).trans z
  obtain ⟨C, c, oC, i⟩ := v.rich.exists_isCompl_off (v.field_le_overfield_const a.1) r oA
  filter_upwards [H, S.thin_isCell] with β H s
  obtain ⟨T', m', H, f', d', uA, uC⟩ := v.exists_of_fresh l h (H.and <| (v.fresh_fits s.small).and <| (v.fresh_disjoint r).and <| (v.fresh_off A).and (v.fresh_off C))
  obtain ⟨w', split⟩ := v.exists_wide_split s.small a c i (mul_pos (mul_pos s.pos (mul_pos T'.unit_pos s.pos)) (half_pos e))
  obtain ⟨T, m, H, fT, d, dT, wide, wide', tA, tC, tY⟩ := v.exists_of_fresh l h ((H ⊥ (Class.bot _) (bot_inf_eq _)).and <| (v.fresh_fits s.small).and <|
    (v.fresh_disjoint r).and <| (v.fresh_disjoint T'.countable).and <| (v.fresh_wide w).and <| (v.fresh_wide w').and <| (v.fresh_dom a.1).and <|
      (v.fresh_off C).and (v.fresh_off (v.Γ T' Y)))
  have g {T : Frame Ω G P} {X : Ω.Sub Unit} (d : Disjoint T.sites R) (x : On Rᶜ X) : (v.const.toClass ⊓ On Rᶜ) (v.Γ T X) :=
    ⟨v.const_Γ .., On.mono (v.on_Γ T x) (Set.union_subset d.subset_compl_right le_rfl)⟩
  have x : (v.const.toClass ⊓ On Rᶜ) (v.Γ T' Y ⊓ T.space) := Class.inf _ (g d' oY) ⟨v.const_space (l m), On.compl T.on_space d.symm⟩
  have y : (v.const.toClass ⊓ On Rᶜ) ((v.Γ T' Y ⊓ T.space ⊔ v.Γ T A) ⊓ C) := Class.inf _ (Class.sup _ x (g d oA)) ⟨c, oC⟩
  have le : v.Γ T A ≤ T.space := by simpa using v.Γ_le T A
  refine ⟨T, m, T', m', (v.Γ T' Y ⊓ T.space ⊔ v.Γ T A) ⊓ C, ⊥, wide, fT, f', d, d', dT, ?_, rfl, _,
    mul_pos (mul_pos T.unit_pos s.pos) (mul_pos T'.unit_pos s.pos), fun {E p} cell fp op => ?_⟩
  · simp only [List.forall_mem_cons]
    exact ⟨⟨y.1, y.2, inf_le_of_left_le (sup_le inf_le_right le)⟩, ⟨Class.bot _, Class.bot _, bot_le⟩, by simp⟩
  have k := v.field_K (l m) β
  have oK := On.compl (T.on_K v.pt β) d.symm
  have b : v.field (T.K v.pt β ⊔ v.Γ T A) := Class.sup _ k (v.const_le (v.const_Γ ..))
  have oB : On Rᶜ (T.K v.pt β ⊔ v.Γ T A) := Class.sup _ oK (g d oA).2
  have oZ : On Rᶜ (T.space ⊓ T'.K v.pt β) := Class.inf _ (On.compl T.on_space d.symm) (On.compl (T'.on_K ..) d'.symm)
  have meet : C ⊓ (T.K v.pt β ⊔ v.Γ T A) ≤ T.K v.pt β := by
    have j := v.jets_inf (l m) fT (v.dom_const c tC) tA
    rw [i.symm.inf_eq_bot, v.jets_bot (l m) fT, v.jets_const (l m) fT c tC, Frame.mark, pow_unit, pow_unit] at j
    exact (le_inf (le_sup_of_le_right (inf_le_inf_left _ (sup_le (T.K_le ..) le)))
      (inf_le_of_right_le (sup_le (by simpa using v.K_le_jets T β A) (v.Γ_le_jets (l m) fT tA)))).trans j.ge
  have same : v.sizeOn E (p * JetPiece.mk ((v.Γ T' Y ⊓ T.space ⊔ v.Γ T A) ⊓ C) (T.space ⊓ T'.K v.pt β) (T.K v.pt β)) =
      v.sizeOn E (p * JetPiece.mk ((v.Γ T' Y ⊓ T.space ⊔ v.Γ T A) ⊓ C) (T.space ⊓ T'.K v.pt β) (T.K v.pt β ⊔ v.Γ T A)) := by
    have u {X : Ω.Sub Unit} (x : On Rᶜ X) (y : On T'.sitesᶜ X) : On (R ∪ T'.sites)ᶜ X := Set.compl_union .. ▸ On.inter x y
    have uK := On.compl (T.on_K v.pt β) dT.symm
    have n := On.compl T.on_space d.symm
    have s : (v.Γ T' Y ⊓ T.space ⊔ v.Γ T A) ⊓ C ≤ T.space := inf_le_of_left_le (sup_le inf_le_right le)
    rw [v.sizeOn_mul_cut cell k fp.ker (v.const_space (l m)) op n s (T.K_le ..) (Frame.off_indep_space (On.compl (T'.on_K ..) dT)),
      v.sizeOn_mul_cut cell b fp.ker (v.const_space (l m)) op n s (sup_le (T.K_le ..) le) (Frame.off_indep_space (On.compl (T'.on_K ..) dT))]
    exact v.sizeOn_of_inf_le (R := R ∪ T'.sites) cell fp.ker k b c le_sup_left meet (inf_le_of_right_le inf_le_right)
      (Class.sup _ (On.inl op.rel) (On.inr (T'.on_K ..))) (On.inl op.ker) (u oC uC) (u oK uK)
      (u oB (Class.sup _ uK (On.mono (v.on_Γ T uA) (Set.union_subset dT.subset_compl_right le_rfl))))
  have h₁ := v.sizeOn_mul_le_of_const cell b fp.ker x.1 y.1 op.src y.2 oZ oB
  have h₂ := v.sizeOn_mul_le_of_const cell b fp.ker y.1 x.1 op.src x.2 oZ oB
  have h₃ := (excess_mono₃ (a := v.Γ T' Y ⊓ T.space) (b := (v.Γ T' Y ⊓ T.space ⊔ v.Γ T A) ⊓ C ⊔ (T.K v.pt β ⊔ v.Γ T A)) le_rfl (by
    rw [sup_comm (T.K _ _), ← sup_assoc, inf_sup_assoc_of_le C le_sup_right]
    exact sup_le_sup_right (le_inf (le_sup_of_le_left (inf_le_inf_left _ (sup_le inf_le_right le))) (inf_le_of_right_le (sup_le_sup_right inf_le_left _))) _)).trans
      (split T (l m) wide' tA.2 tC _ (v.const_Γ T' Y) tY)
  rw [excess_eq_zero₂.2 (inf_le_of_left_le (sup_le_sup_left le_sup_right _))] at h₂
  replace H := H cell fp.ker op
  rw [v.Γ_const (l m') (Class.bot _) (Class.bot _)] at H
  simp only [framed, bot_inf_eq, bot_sup_eq, sup_bot_eq, inf_comm (T'.K _ _), same, abs_le] at H ⊢
  constructor <;> linarith [H.1, H.2]

end SteinbergRankThree.Surface.Var
