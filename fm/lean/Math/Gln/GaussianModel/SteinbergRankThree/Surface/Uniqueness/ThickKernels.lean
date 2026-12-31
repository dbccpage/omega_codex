import Gln.GaussianModel.SteinbergRankThree.Surface.FatPointVanishing
import Gln.GaussianModel.MaassForms.Variety.Hull.Product
noncomputable section
namespace SteinbergRankThree.Surface.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var}
  {T L : Frame Ω G P} {E E' α β γ : Profile G} {A B Q Y : Ω.Sub Unit}

theorem Vanishes.const_image (h : v.Vanishes E Y A) {Θ : Ω.Sub (Unit ⊕ Unit)} (c : v.const Θ) : v.Vanishes E (Θ.relImage Y) (Θ.relImage A) := by
  have e (X) : Θ.relImage X = (Θ ⊓ X.comap .fst).map .snd := by ext; rw [mem_map_snd]; simp [and_comm]
  simp only [e]
  exact ((v.vanishes_of_le c (v.const_le c) le_rfl).inf (h.comap _)).map _

variable (v)

private theorem jets_inf_le (m : T ∈ v.frames) (e : S.Fits T E) (a : v.dom T A) (q : v.const Q) (o : On T.sitesᶜ Q) (z : A ⊓ Q = ⊥) :
    v.jets T E A ⊓ Q ≤ T.K v.pt E := by
  have h := v.jets_inf m e a (v.dom_const q o)
  rw [z, v.jets_bot m e, v.jets_const m e q o, pow_unit] at h
  exact h ▸ le_inf inf_le_left (le_sup_of_le_right (le_inf inf_le_right (inf_le_left.trans (v.jets_le ..))))

private theorem jets_product_le {W : Frame Ω G P} (m : T ∈ v.frames) (n : L ∈ v.frames) (w : W ∈ v.frames) (d : Disjoint T.sites L.sites)
    (dT : Disjoint W.sites T.sites) (dL : Disjoint W.sites L.sites) (e : S.Fits T E) (a : S.Fits T α) (a' : S.Fits T α.star) (b : S.Fits L β)
    (we : S.Fits W E') (wa : S.Fits W α) (wa' : S.Fits W α.star) (wb : S.Fits W β) (i : Margin α.star E E') :
    v.dom T (W.D L β ⊔ W.K v.pt α.star) ∧ v.jets W E' (L.K v.pt β ⊔ T.K v.pt α) ⊓ T.space ≤ v.jets T E (W.D L β ⊔ W.K v.pt α.star) := by
  have kD := v.const_D w n dL wb b
  have oD : On T.sitesᶜ (W.D L β) := On.compl (W.on_D L β) (Set.disjoint_union_right.2 ⟨dT.symm, d⟩)
  have oK (ψ) := v.dom_K w dT.symm ψ
  refine ⟨Class.sup _ (v.dom_const kD oD) (oK _), ?_⟩
  rw [v.jets_sup w we (v.dom_K n dL _) (v.dom_K m dT _), v.jets_K w we n dL wb b, v.jets_K w we m dT wa a,
    v.jets_sup m e (v.dom_const kD oD) (oK _), v.jets_K m e w dT.symm a' wa', v.jets_const m e kD oD, ← sup_sup_distrib_right,
    sup_comm (W.D L β), sup_assoc]
  have x := sup_inf_pow (Frame.off_indep_space oD) (Frame.off_indep_space (oK E').2)
  simp only [pow_unit] at x
  grw [← v.inf_D_sup_le a' wa' dT.symm e i]
  rw [sup_inf_assoc_of_le _ (W.D_le_right ..), sup_inf_assoc_of_le _ (W.D_le_right ..), x, sup_left_comm, Frame.mark, pow_unit, pow_unit]
  exact sup_le_sup_right le_sup_right _

theorem excess_thick_kernel_le_of_pad (m : T ∈ v.frames) (n : L ∈ v.frames) (d : Disjoint T.sites L.sites) (e : S.Fits T E) (s : tsupport E' ⊆ S.nhd)
    (a : S.Fits T α) (a' : S.Fits T α.star) (b : S.Fits L β) (b' : S.Fits L β.star) (c : S.Fits L γ) (i : Margin α.star E E')
    (j : Margin β.star γ α.star) (q : v.const Q) (o : On T.sitesᶜ Q) (l : Q ≤ L.space) (z : L.K v.pt γ ⊓ Q = ⊥) (y : Y ≤ T.space ⊓ Q)
    (h : v.Vanishes E' Y B) : exc Y (T.K v.pt E) * β.area ≤ E'.area * exc B (L.K v.pt β ⊔ T.K v.pt α) := by
  obtain ⟨R, -, r, oY⟩ := On.exists_countable (on_univ Y)
  have r' := (T.countable.union L.countable).union r
  obtain ⟨W, w, we, wa, wa', wb, wb', dis, dom, van⟩ := (v.fresh_mem.and <| (v.fresh_fits s).and <| (v.fresh_fits a.small).and <|
    (v.fresh_fits a'.small).and <| (v.fresh_fits b.small).and <| (v.fresh_fits b'.small).and <| (v.fresh_disjoint r').and <|
    (v.fresh_dom h.1).and h.2).exists
  obtain ⟨C, k, oC, zC, sum, rank⟩ := v.exists_compl_K w wb' r' dis
  simp only [Set.disjoint_union_right] at dis
  obtain ⟨⟨dT, dL⟩, -⟩ := dis
  have h₁ : (W.D L β ⊔ W.K v.pt α.star) ⊓ (Q ⊓ C) = ⊥ := by
    refine le_bot_iff.1 (z ▸ le_inf ?_ (inf_le_right.trans inf_le_left))
    grw [← v.jets_inf_le n c (v.dom_K w dL.symm _) k (On.mono oC (by grind)) zC, v.jets_K n c w dL.symm b' wb',
      ← v.inf_D_sup_le b' wb' dL.symm c j, l, inf_assoc]
  obtain ⟨x, h₂⟩ := v.jets_product_le m n w d dT dL e a a' b we wa wa' wb i
  have h₃ : Y ⊓ C ⊓ v.jets W E' (L.K v.pt β ⊔ T.K v.pt α) ≤ T.K v.pt E := by
    grw [← v.jets_inf_le m e x (Class.inf _ q k) (Class.inf _ o (On.mono oC (by grind))) h₁, ← h₂, y]
    exact le_of_eq (by ac_rfl)
  have h₄ : Y ⊓ C ≤ v.jets W E' B := by
    grw [← van 0 E' we (by simp), W.K_zero, pow_unit, ← sum, ← le_sup_right]
  refine le_of_mul_le_mul_left ?_ W.unit_pos
  rw [mul_left_comm, ← β.area_star, ← rank, ← excess_inf_eq_mul_rk₂ (On.inr oY) (On.inl (On.inl (T.on_K ..))) oC, ← mul_assoc,
    ← v.excess_jets_jets w we dom (Class.sup _ (v.dom_K n dL _) (v.dom_K m dT _))]
  grw [← h₃, Hulls.excess_self_inf₃, h₄]

end SteinbergRankThree.Surface.Var
