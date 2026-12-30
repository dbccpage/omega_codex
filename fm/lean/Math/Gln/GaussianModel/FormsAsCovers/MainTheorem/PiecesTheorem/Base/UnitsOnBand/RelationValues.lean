import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Base.Equidistribution
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Bands.Equation
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Base.Main
noncomputable section
namespace FormsAsCovers.Summit.Prime
open GaussianFoundations GaussianFoundations.Laurent Lin.Sub Powers.Bands
open Maass (GraphIso mem_comap_inl mem_comap_inr)
open Maass.Falls renaming rk_fst_inr → rk_rel
variable {Ω : Lin} [Tensor Ω] {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {γ : ℝ} (φ : Spec Ω Ω) {Q : Ω.Sub Unit}

theorem exc_relComp_le_rk (S : Ω.Sub (κ ⊕ μ)) (R : Ω.Sub (ι ⊕ κ)) : exc (φ (S.relComp R)) ((φ S).relComp (φ R)) ≤ rk ((φ R).comap .inr ⊓ (φ S).comap .inl) := by
  have {J J' : Ω.Sub ((ι ⊕ μ) ⊕ κ)} (l : φ J ≤ J') : exc (φ (J.map .fst)) (J'.map .fst) ≤ rk (J'.comap .inr) := by
    grw [excess_mono₃ le_rfl (Lin.Sub.map_mono _ l), excess_of_ge₂ (φ.map_le ..), φ.rk_eq, ← l]; linarith [rk_rel J, rk_rel (φ J), φ.rk_eq J, rk_nonneg (J.comap .inr)]
  let J (S : Ω.Sub (κ ⊕ μ)) (R : Ω.Sub (ι ⊕ κ)) : Ω.Sub ((ι ⊕ μ) ⊕ κ) := R.comap (.pair (.comp .fst .fst) .snd) ⊓ S.comap (.pair .snd (.comp .snd .fst))
  have mem (S R x y) : (J S R).Rel x y ↔ R.Rel (x <| .inl ·) y ∧ S.Rel y (x <| .inr ·) := by simp [J, Lin.Sub.Rel]
  have eq (S R) : S.relComp R = (J S R).map .fst := Lin.Sub.ext fun _ => by rw [mem_map_fst, mem_iff_rel, rel_relComp]; simp only [mem]
  rw [eq, eq]
  exact (this (J := J S R) (J' := J (φ S) (φ R)) ((φ.inf_le _ _).trans (inf_le_inf (φ.comap_le R _) (φ.comap_le S _)))).trans
    (rk_mono fun y m => ((mem _ _ 0 y).1 (mem_comap_inr.1 m)).imp mem_comap_inr.2 mem_comap_inl.2)

theorem val_relComp {S : Ω.Sub (κ ⊕ μ)} {R : Ω.Sub (ι ⊕ κ)} (h : (φ R).comap .inr ⊓ (φ S).comap .inl ≤ ⊥) : φ (S.relComp R) ≤ (φ S).relComp (φ R) :=
  excess_eq_zero₂.1 ((exc_nonneg ..).antisymm' (((exc_relComp_le_rk φ S R).trans (rk_mono h)).trans_eq rk_bot))

theorem val_ratio {K : Ω.Sub ι} {Φ Ψ x y} (a : (φ Φ).comap .inl = ⊥) (b : (φ Ψ).comap .inl = ⊥) (m : (φ (ratio K Φ Ψ)).Rel x y) :
    ∃ u v, (φ Φ).Rel u x ∧ (φ Ψ).Rel v y ∧ u - v ∈ φ K := by
  have symm {x y} (h : (φ Φ.relSymm).Rel x y) : (φ Φ).Rel y x := rel_relSymm.1 (φ.comap_le _ _ h)
  obtain ⟨v, m, r⟩ := rel_relComp.1 (val_relComp φ (inf_le_right.trans b.le) m)
  obtain ⟨u, s, m⟩ := rel_relComp.1 (val_relComp φ (inf_le_of_left_le fun _ m => a.le (mem_comap_inl.2 (symm (mem_comap_inr.1 m)))) m)
  exact ⟨u, v, symm s, r, by simpa using φ.comap_le _ _ m⟩

theorem mem_pow_iff {Φ : Ω.Sub (ι ⊕ Unit)} {X v y} (h : GraphIso Φ ⊥ X ⊥ ⊤) (i : Indep Φ Q) (r : Φ.Rel v y) : v ∈ Q.pow ι ↔ y ∈ Q := by
  have key {ι κ : Type} [Finite ι] [Finite κ] {Φ : Ω.Sub (ι ⊕ κ)} {v y} (h : Φ.comap .inr = ⊥) (i : Indep Φ Q) (r : Φ.Rel v y) (q : v ∈ Q.pow ι) : y ∈ Q.pow κ := by
    have := comap_sup_pow i (.inr : Mat κ _)
    rw [h, bot_sup_eq] at this
    exact this.le (mem_comap_inr.2 (Lin.Sub.mem_sup.2 ⟨_, r, Sum.elim (-v) 0, by rw [pow_sum]; exact rel_prod.2 ⟨neg_mem q, zero_mem _⟩, by ext (_ | _) <;> simp⟩))
  simpa only [pow_unit] using Iff.intro (key h.slack i r) (key h.symm.slack (i.imp fun _ => .imp_left (Class.relSymm _)) (rel_relSymm.2 r))

theorem exc_ratio_value_le {K X X' : Ω.Sub ι} {Φ Ψ} (a : GraphIso (φ Φ) ⊥ X ⊥ ⊤) (b : GraphIso (φ Ψ) ⊥ X' ⊥ ⊤) (i : Indep (φ Φ) Q) (j : Indep (φ Ψ) Q)
    (unit : (φ K ⊔ Q.pow ι) ⊓ X' ≤ Q.pow ι) : (φ (ratio K Φ Ψ)).relImage Q ≤ Q ∧ exc ((φ (ratio K Φ Ψ)).map .snd) Q ≤ exc X (φ K ⊔ Q.pow ι) := by
  refine ⟨fun y m => ?_, le_trans (excess_mono₃ (fun y m => ?_) fun y m => ?_) ((((b.excess_relImage inf_le_right bot_le).trans_le (excess_mono₃ le_rfl unit)).trans
    (excess_inf_right_le (X ⊔ φ K) ..)).trans ((excess_sup_le₂ ..).trans_eq (add_eq_left.2 (excess_eq_zero₂.2 le_sup_left))))⟩
  · obtain ⟨x, q, m⟩ := mem_relImage.1 m
    obtain ⟨u, v, s, r, m⟩ := val_ratio φ a.kernel b.kernel m
    exact (mem_pow_iff b j r).1 (unit ⟨Lin.Sub.mem_sup.2 ⟨_, neg_mem m, u, (mem_pow_iff a i s).2 q, by simp⟩, b.mem_source.2 ⟨_, r⟩⟩)
  · obtain ⟨x, m⟩ := mem_map_snd.1 m
    obtain ⟨u, v, s, r, m⟩ := val_ratio φ a.kernel b.kernel m
    exact mem_relImage.2 ⟨v, ⟨Lin.Sub.mem_sup.2 ⟨u, a.mem_source.2 ⟨_, s⟩, _, neg_mem m, by simp⟩, b.mem_source.2 ⟨_, r⟩⟩, r⟩
  exact (mem_relImage.1 m).elim fun v h => (mem_pow_iff b j h.2).1 h.1

theorem exc_image_le_add_rk (U X W : Ω.Sub (Unit ⊕ Unit)) : exc ((φ U).map .snd) ((φ X).map .snd) ≤ exc U (X.relComp W) + rk ((φ W).comap .inr) := by
  grw [excess_mono₃ le_rfl (show ((φ X).relComp (φ W)).map .snd ≤ _ by grw [← relImage_top, relImage_relComp, ← relImage_top (R := φ X)]; gcongr; exact le_top),
    excess_map_le₃, excess_triangle₄ _ (φ (X.relComp W)), φ.excess_spec_le, exc_relComp_le_rk, inf_le_left]

theorem exc_image_le_of_nearIso (U : Ω.Sub (Unit ⊕ Unit)) {W} (w : NearIso W γ) (h : rk ((φ W).comap .inr) ≤ γ) :
    exc ((φ U).map .snd) ((φ (U.relComp W.relSymm)).map .snd) ≤ 3 * γ := by
  have le : U ⊓ (W.map .fst).comap .fst ≤ (U.relComp W.relSymm).relComp W := rel_le_iff.2 fun a b h =>
    rel_relComp.2 ((mem_map_fst.1 (rel_comap_fst.1 h.2)).imp fun _ k => ⟨k, rel_relComp.2 ⟨a, rel_relSymm.2 k, h.1⟩⟩)
  have := excess_comap_le₄ (.fst : Mat (Unit ⊕ Unit) Unit) ⊤ (W.map .fst)
  grw [exc_image_le_add_rk φ U _ W, ← le, excess_eq_rank_sub_rank_inf₂, inf_left_idem, ← excess_eq_rank_sub_rank_inf₂, excess_mono₃ (show U ≤ Lin.Sub.comap .fst ⊤ from fun _ _ => trivial) le_rfl, this, excess_of_ge₂ le_top]
  simp; linarith [rk_rel W, w.1, w.2.2]

theorem exc_range_of_nearIso_zero {X U : Ω.Sub (Unit ⊕ Unit)} (x : NearIso X 0) (u : rk (U.comap .inr) ≤ γ) : letI n := X.relSymm.relComp U
    rk n ≤ 1 + γ ∧ exc ((φ U).map .snd) ((φ X).map .snd) ≤ γ + rk (n.map .fst) - rk ((φ n).map .fst) := by
  have zero {Y : Ω.Sub Unit} (h : rk Y ≤ 0) := rk_eq_zero.1 (h.antisymm (rk_nonneg _))
  have iso : GraphIso X ⊥ _ ⊥ _ := ⟨rfl, zero x.2.1, rfl, zero x.2.2⟩
  have top : X.map .snd = ⊤ := eq_of_le_of_rk_le le_top (by have := iso.rk_sub; simp at this ⊢; linarith [rk_rel X, x.1, x.2.2])
  have slack : rk ((X.relSymm.relComp U).comap .inr) ≤ γ := by
    grw [← relImage_bot, relImage_relComp, iso.symm.rk_relImage, excess_bot₂, inf_le_left, relImage_bot, u]; simp
  have le : U ≤ X.relComp (X.relSymm.relComp U) := rel_le_iff.2 fun a b h =>
    rel_relComp.2 ((mem_map_snd.1 (top.ge trivial)).imp fun _ k => ⟨rel_relComp.2 ⟨b, h, rel_relSymm.2 k⟩, k⟩)
  generalize X.relSymm.relComp U = n at *
  exact ⟨by linarith [rk_rel n, show rk (n.map .fst) ≤ 1 by simpa using rk_le_card (n.map .fst)],
    by linarith [rk_rel n, rk_rel (φ n), φ.rk_eq n, exc_image_le_add_rk φ U X n, excess_eq_zero₂.2 le]⟩

theorem range_le_value {u t t' s : Op Ω} (a : Bound.Base.Has φ t t') (b : Bound.Base.Has φ (u * t) s) : s.range ≤ (φ u.graph).map .snd := fun w m => by
  obtain ⟨x, e⟩ := Op.mem_range.1 m
  exact Lin.Sub.mem_map.2 ⟨_, Bound.Base.transfer (X := (⊤ : Ω.Sub Unit)) (Y := u.graph) (x := Sum.elim (fun _ : Unit => t) fun _ : Unit => u * t) (x' := Sum.elim (fun _ => t') fun _ => s)
    (Sum.rec (fun _ => a) fun _ => b) (.pull fun _ => ()) 1 (fun _ _ => mem_graph_iff.2 (by simp)) (show (fun _ => x) ∈ _ by simp), by ext; simpa⟩

end FormsAsCovers.Summit.Prime
