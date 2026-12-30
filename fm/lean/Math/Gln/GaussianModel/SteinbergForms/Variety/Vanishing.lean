import Gln.GaussianModel.SteinbergForms.Variety.Jets
noncomputable section
namespace SteinbergForms.Variety.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Jets Cell

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P : Type} [MulAction G P] {ι κ : Type} [Finite ι] [Finite κ]
  {S : Variety Ω G P} (v : S.Var) {T T' : Frame Ω G P} {E E' α ψ : Cell G} {A B X Y Z : Ω.Sub ι} {ε : ℝ}

theorem excess_jets_le_area_mul_excess_mark (m : T ∈ v.frames) (e : S.Fits T E) (a : v.dom T A) (p : 0 < ε) :
    ∀ᶠ α in G.thin, ∀ v' : S.Var, v.toGround.GroundFieldLe v'.toGround → v'.pt = v.pt → ∀ Y, v'.const Y →
      Y ≤ T.space.pow ι → exc Y (v.jets T E A) ≤ E.area * (exc Y (T.mark v.pt α A) / α.area) + ε := by
  obtain ⟨δ, q, r⟩ := exists_pos_mul_lt p (E.area + 1)
  filter_upwards [excess_jets_le_area_mul_excess_jets ι e q, v.thin_dist_jets m a q, Cell.thin_ne_zero, S.thin_fits e.mem] with α h k z f v' l x Y c y
  replace h := h v' (l.frames m) A Y Y ⟨by rw [field, x]; exact l.adjoin_le _ a.1, a.2⟩ (v'.vanishes_of_le c (v'.const_le c) le_rfl) y
  rw [v.jets_eq_of_le m e l x a, v.jets_eq_of_le m f l x a] at h
  have := E.area_nonneg
  have := Cell.area_pos.2 z
  grw [h, excess_triangle₄ Y (T.mark v.pt α A), excess_le_dist₂ (T.mark ..), dist_comm, k, add_div, mul_div_cancel_right₀ _ this.ne']
  linarith

theorem exc_inf_space_pow_jets_eq (m : T ∈ v.frames) (e : S.Fits T E) (a : v.dom T A) (c : v.const Y) (o : On T.sitesᶜ Y) :
    exc (Y ⊓ T.space.pow ι) (v.jets T E A) = T.unit * E.area * exc Y A := by
  rw [← v.excess_jets_eq_mul m e (v.dom_const c o) a, v.jets_const m e c o, exc, exc, Frame.mark, sup_assoc,
    sup_eq_right.2 (le_sup_of_le_right (v.K_le_jets ..))]

theorem vanishes_jets (m : T ∈ v.frames) (e : S.Fits T E) (f : S.Fits T α) (i : Margin α E' E) (a : v.dom T A) :
    v.Vanishes E' (v.jets T E A) (v.jets T α A) := by
  let p {ι : Type} [Finite ι] (A : Ω.Sub ι) := ∃ R : Set Site, R.Countable ∧ ∀ T' ∈ v.frames, Disjoint T'.sites R → T.width ≤ T'.width →
    v.dom T' (v.jets T α A) ∧ v.VanishesIn T' E' (v.jets T E A) (v.jets T α A)
  suffices p A from let ⟨R, c, h⟩ := this; ⟨v.field_jets m f a, R, c, _, fun T' m d w => (h T' m d (Width.le_of_norm_le w)).2⟩
  refine v.dom_induction m (p := p) a (fun {ι} _ Z B s => ?_) (fun g B b ⟨R, c, h⟩ => ?_) fun B b t h => ?_
  · obtain ⟨R, -, c, o⟩ := On.exists_countable (on_univ Z)
    refine ⟨_, T.countable.union c, fun T' m' d w => ?_⟩
    have ⟨d, n⟩ := Set.disjoint_union_right.1 d
    have z := v.dom_const s.const (On.compl o n)
    have k := v.dom_K m d
    have f' := f.of_width_le (v.subset m') w
    rw [v.jets_of_spans m e s, v.jets_of_spans m f s]
    refine ⟨by in_class, fun C D c l => ?_⟩
    rw [sup_inf_pow (Frame.off_indep_K _ _ z.2) (Frame.off_indep_K _ _ (Class.pow _ (k E).2)), v.jets_sup m' c z (Class.pow _ (k α)),
      v.jets_const m' c s.const z.2, v.jets_pow m' c (k α), v.jets_K m' c m d f' f, ← Lin.Sub.pow_inf, inf_comm (T.K ..)]
    exact sup_le_sup (le_sup_of_le_right (inf_le_inf_left _ (T'.K_pow_le ..))) <| Lin.Sub.pow_mono <|
      (S.le_D_sup f' f d c _ (i.mono le_rfl l le_rfl)).trans (sup_le_sup_left inf_le_left _)
  · refine ⟨_, T.countable.union c, fun T' m' d w => ?_⟩
    have ⟨d, n⟩ := Set.disjoint_union_right.1 d
    obtain ⟨j, h⟩ := h T' m' n w
    have N := v.dom_const (v.const_space m) (On.compl T.on_space d)
    rw [v.jets_comap m e b, v.jets_comap m f b]
    refine ⟨by in_class, fun C D c l => ?_⟩
    rw [v.jets_inf m' c (Class.comap _ j) (Class.pow _ N), v.jets_const m' c (Class.pow _ (v.const_space m)) (Class.pow _ N.2), inf_inf_distrib_right]
    exact inf_le_inf (h.comap m' j g C D c l) (le_sup_of_le_right (inf_le_inf_left _ (T'.K_pow_le ..)))
  · choose R c h using h
    refine ⟨_, Set.countable_iUnion c, fun T' m' d w => ?_⟩
    replace h (n : ℕ) := h n T' m' (Set.disjoint_iUnion_right.1 d n) w
    have k := v.tendsto_jets m f a b t
    have j := (v.closed_dom T').of_tendsto k (.of_forall fun n => (h n).1)
    exact ⟨j, fun C D c l => le_of_tendsto_of_tendsto' ((v.tendsto_jets m e a b t).inf_nhds tendsto_const_nhds)
      (v.tendsto_jets m' c j (fun n => (h n).1) k) fun n => (h n).2 C D c l⟩

theorem thin_vanishes_jets (m : T ∈ v.frames) (e : S.Fits T E) (i : E'.Inside E) :
    ∀ᶠ α in G.thin, ∀ v' : S.Var, T ∈ v'.frames → ∀ {ι : Type} [Finite ι] {A : Ω.Sub ι}, v'.dom T A →
      v'.Vanishes E' (v'.jets T E A) (v'.jets T α A) := by
  filter_upwards [S.thin_fits (v.subset m), i.margin_left] with α f i v' m _ _ _ a using v'.vanishes_jets m e f i a

theorem vanishes_K (m : T ∈ v.frames) (e : S.Fits T E) (f : S.Fits T α) (i : Margin α E' E) : v.Vanishes E' (T.K v.pt E) (T.K v.pt α) := by
  simpa [v.jets_bot m, e, f] using v.vanishes_jets m e f i (A := (⊥ : Ω.Sub Unit)) (Class.bot _)

namespace Vanishes
variable {v}

theorem exc_K_mul_area_le₂ {Y A : Ω.Sub Unit} (h : v.Vanishes E' Y A) (m : T ∈ v.frames) (e : S.Fits T E) (l : Y ≤ T.space) (f : S.Fits T α)
    (f' : S.Fits T α.star) (i : Margin α.star E E') (s : E'.supp ⊆ S.nhd) : exc Y (T.K v.pt E) * α.area ≤ E'.area * exc A (T.K v.pt α) := by
  simpa [v.jets_bot m, e, f] using v.excess_jets_le_of_vanishes m e (Class.bot _) h (by simpa) f f' i s

theorem le_jets (h : v.Vanishes E Y A) (m : T ∈ v.frames) (e : S.Fits T E) (a : On T.sitesᶜ A) : Y ⊓ T.space.pow ι ≤ v.jets T E A :=
  have c : v.const (T.space.pow ι) := Class.pow _ (v.const_space m)
  v.le_jets_of_mark m e ⟨h.1, a⟩ (h.inf (v.vanishes_of_le c (v.const_le c) le_rfl)) inf_le_right fun _ p => .of_forall fun α =>
    (excess_eq_zero₂.2 le_sup_right).trans_le (mul_nonneg p.le α.area_nonneg)

protected theorem perm (h : v.Vanishes E Y A) (g) : v.Vanishes E (perm g Y) (perm g A) := by
  obtain ⟨R, c, w, k⟩ := (v.fresh_dom h.1).and h.2
  refine ⟨v.field.perm_mem g h.1, g '' R, c.image g, w, fun T m d l C D e i => ?_⟩
  have m' := v.move_mem m g⁻¹
  obtain ⟨a, k⟩ := k _ m' ((Set.disjoint_image_iff g.injective).1 (by simpa [Set.image_image] using d)) l
  have := (perm g).mono (k C D (e.move _) i)
  rw [← v.jets_move m' (e.move _) a] at this
  simpa using this

theorem mul {Y Y' A A' : Ω.Sub Unit} (h : v.Vanishes E Y A) (k : v.Vanishes E' Y' A') (i : Indep A Y') (s : ψ - E ≤ E') :
    v.Vanishes ψ (Y ⊓ Y') (A ⊔ A') := by
  refine ⟨Class.sup _ h.1 k.1, ?_⟩
  obtain ⟨R, r, o⟩ := i
  filter_upwards [v.fresh_mem, h.2, k.2, v.fresh_dom h.1, v.fresh_dom k.1, v.fresh_off Y'] with T m h k a b y C D e l
  replace h := h C (D - E') (e.mono (D.sub_le _)) (Cell.sub_right_comm .. ▸ (Cell.sub_mono l le_rfl).trans (Cell.sub_le_comm.1 s))
  replace k := k (D - E') D e (Cell.sub_le_comm.1 le_rfl)
  have n : On (T.sites ∪ R)ᶜ Y' := Set.compl_union .. ▸ On.inter y o
  rw [Lin.Sub.pow_unit] at h k ⊢
  grw [inf_right_comm, h, v.jets_of_le m e a (D.sub_le _), Lin.Sub.pow_unit,
    (On.indep_compl (v.on_jets m e a r) n).sup_inf (On.indep_compl (On.inl (T.on_K ..)) n), v.jets_sup m e a b]
  exact sup_le_sup inf_le_left (by rwa [inf_comm])

theorem mul_simplex {Y Y' A A' : Ω.Sub Unit} {t : Width} {f g : Profile G} (h : v.Vanishes (t • simplex f) Y A)
    (k : v.Vanishes (t • simplex g) Y' A') (i : Indep A Y') (p : t.Pos) : v.Vanishes (t • simplex (f + g)) (Y ⊓ Y') (A ⊔ A') :=
  h.mul k i (scale_sub p .. ▸ scale_mono t (simplex_add_sub_le f g))

theorem mul_cube {Y Y' A A' : Ω.Sub Unit} {t : Width} {f g c : Profile G} (h : v.Vanishes (t • cube f) Y A)
    (k : v.Vanishes (t • cube g) Y' A') (i : Indep A Y') (p : t.Pos) (l : ∀ u, 2 * c u ≤ f u + g u) : v.Vanishes (t • cube c) (Y ⊓ Y') (A ⊔ A') :=
  h.mul k i <| (scale_sub p ..).ge.trans <| scale_mono t <| Cell.sub_le_iff.2 fun u a b p q m => by
    have := p 0; have := p 1; have := q 0; have := q 1; have := l u
    simp only [mem_cube, p, q, true_and, Fin.forall_fin_two, Pi.add_apply] at m ⊢; grind

end Vanishes
end SteinbergForms.Variety.Var
