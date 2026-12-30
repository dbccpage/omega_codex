import Gln.GaussianModel.SteinbergRankThree.Frames.Inclusions.ConstantMaps
import Gln.GaussianModel.SteinbergRankThree.Surface.Polarisation.Multiplicities
import Gln.GaussianModel.SteinbergRankThree.Surface.Extension.Basic

noncomputable section

namespace SteinbergRankThree

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

variable {K Ω : Lin} [Tensor K] [Tensor Ω] {G : HaarGroup} {P₀ P : Type} [MulAction G P₀] [MulAction G P]

theorem Frame.box_eq_inf_sup (T T' : Frame Ω G P) (x A B) : T.box T' x A B = T.space ⊓ T'.space ⊓ (T.K x A ⊔ T'.K x B) := by
  rw [inf_comm (_ ⊓ _), ← inf_assoc, sup_inf_assoc_of_le _ (T.K_le x A), sup_comm, sup_inf_assoc_of_le _ (inf_le_of_left_le (T'.K_le x B)), sup_comm,
    inf_comm _ T.space, Frame.box]

private theorem le_image_sup {f : Ω.Map Unit Unit} {N N' A B B' : Ω.Sub Unit} (l : f.image N ≤ N') (i : N ⊓ f.preimage B ≤ A)
    (g : exc (f.image N) B ≤ exc (f.image N) B') (e : exc N' B' = exc N A) : N' ≤ f.image N ⊔ B' := by
  have h : exc N A ≤ exc (f.image N) B := by rw [Including.excess_image_eq_excess_preimage₄, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]; linarith [rk_mono (le_inf inf_le_left i)]
  refine excess_eq_zero₂.1 (le_antisymm ?_ (exc_nonneg ..))
  simp only [exc, ← sup_assoc, sup_eq_left.2 l] at *; linarith

namespace Surface.Ext

variable [Complete K] [Complete Ω] [IsRich Ω] {S₀ : Surface K G P₀} {S : Surface Ω G P} (e : S₀.Ext S) {v : S.Var}
  (c : e.emb.range ≤ v.const) (m : ∀ {T}, T ∈ S₀.frames → e.frame T ∈ v.frames) {T T' U U' : Frame K G P₀} {f : K.Map Unit Unit} {α β : Profile G}

theorem le_of_forall_pt [IsRich K] {A B : Ω.Sub Unit} {Y Z} (a : v.Values A Y) (b : v.Values B Z) (h : ∀ x, Y (e.pt x) ≤ Z (e.pt x)) : A ≤ B :=
  excess_eq_zero₂.1 (tendsto_nhds_unique ((v.tendsto_excess₂ a b).comp e.tendsto_generic) (tendsto_const_nhds.congr fun x => (excess_eq_zero₂.2 (h x)).symm))

include c

omit [IsRich Ω] in
theorem const_onMap (f : K.Map Unit Unit) : v.const (e.emb.onMap f).graph := c ⟨f.graph, by simp⟩

include m

theorem image_K [IsRich K] (t : T ∈ S₀.frames) (u : U ∈ S₀.frames) (h : ∀ x, f.image (T.K x β) ≤ U.K x β) :
    (e.emb.onMap f).image ((e.frame T).K v.pt β) ≤ (e.frame U).K v.pt β :=
  e.le_of_forall_pt (Y := fun x => (e.emb.onMap f).image ((e.frame T).K x β)) (v.values_relImage (e.const_onMap c f) (v.values_K (m t) β))
    (v.values_K (m u) β) fun x => by simpa only [e.K_eq t, e.K_eq u, Hom.map_image] using e.emb.le_iff.2 (h x)

theorem image_K_inf [IsRich K] (t : T ∈ S₀.frames) (t' : T' ∈ S₀.frames) (u : U ∈ S₀.frames) (u' : U' ∈ S₀.frames)
    (h : ∀ x, f.image (T.K x β ⊓ T'.K x α) ≤ U.K x β ⊓ U'.K x α) :
    (e.emb.onMap f).image ((e.frame T).K v.pt β ⊓ (e.frame T').K v.pt α) ≤ (e.frame U).K v.pt β ⊓ (e.frame U').K v.pt α :=
  e.le_of_forall_pt (Y := fun x => (e.emb.onMap f).image ((e.frame T).K x β ⊓ (e.frame T').K x α))
    (v.values_relImage (e.const_onMap c f) (Tracks.inf (v.values_K (m t) β) (v.values_K (m t') α)))
    (Tracks.inf (v.values_K (m u) β) (v.values_K (m u') α)) fun x => by
      simpa only [e.K_eq t, e.K_eq u, e.K_eq t', e.K_eq u', Hom.map_image, Hom.map_inf] using e.emb.le_iff.2 (h x)

theorem onto_K (t : S₀.Fits T β) (u : S₀.Fits U β) (o : U.unit = T.unit) (l : f.image T.space ≤ U.space) {x}
    (h : T.space ⊓ f.preimage (U.K x β) ≤ T.K x β) : (e.frame U).space ≤ (e.emb.onMap f).image (e.frame T).space ⊔ (e.frame U).K v.pt β := by
  refine le_image_sup (A := (e.frame T).K (e.pt x) β) (B := (e.frame U).K (e.pt x) β) ?_ ?_ ?_ ?_
  · simpa only [e.space_eq t.1, e.space_eq u.1, Hom.map_image] using e.emb.le_iff.2 l
  · simpa only [e.space_eq t.1, e.K_eq t.1, e.K_eq u.1, Hom.map_preimage, Hom.map_inf] using e.emb.le_iff.2 h
  · simpa [Stars.kernels, e.space_eq t.1] using v.excess_kernels_le_generic (ι := Unit) (fun _ => m u.1) (fun _ => e.fits u) Subsingleton.pairwise
      (Y := e.emb (f.image T.space)) (c ⟨f.image T.space, by simp⟩) (e.pt x)
  · rw [S.exc_K (e.fits t), S.exc_K (e.fits u), e.unit_eq t.1, e.unit_eq u.1, o]

theorem onto_box (t : S₀.Fits T β) (t' : S₀.Fits T' α) (u : S₀.Fits U β) (u' : S₀.Fits U' α) (o : U.unit = T.unit) (o' : U'.unit = T'.unit)
    (d : Disjoint T.sites T'.sites) (d' : Disjoint U.sites U'.sites) (l : f.image (T.space ⊓ T'.space) ≤ U.space ⊓ U'.space) {x}
    (h : T.space ⊓ T'.space ⊓ f.preimage (U.box U' x β α) ≤ T.box T' x β α) : (e.frame U).space ⊓ (e.frame U').space ≤
      (e.emb.onMap f).image ((e.frame T).space ⊓ (e.frame T').space) ⊔ (e.frame U).box (e.frame U') v.pt β α := by
  rw [← e.disjoint t.1 t'.1] at d; rw [← e.disjoint u.1 u'.1] at d'
  have k : v.const (e.emb (f.image (T.space ⊓ T'.space))) := c ⟨f.image (T.space ⊓ T'.space), by simp⟩
  rw [← e.emb.le_iff] at l h
  simp only [Hom.map_image, Hom.map_preimage, Hom.map_inf, ← e.space_eq t.1, ← e.space_eq t'.1, ← e.space_eq u.1, ← e.space_eq u'.1,
    ← e.box_eq t.1 t'.1, ← e.box_eq u.1 u'.1] at l h k
  refine le_image_sup l h ?_ ?_
  · simpa [Stars.kernels, Frame.box_eq_inf_sup, excess_eq_rank_sub_rank_inf₂, ← inf_assoc _ (_ ⊓ _), inf_eq_left.2 l, Finset.univ_fin2] using
      v.excess_kernels_le_generic (L := ![e.frame U, e.frame U']) (α := ![β, α]) (Fin.forall_fin_two.2 ⟨m u.1, m u'.1⟩)
        (Fin.forall_fin_two.2 ⟨e.fits u, e.fits u'⟩) (by simp [Pairwise, d', d'.symm]) k (e.pt x)
  · rw [Frame.excess_box₃ d, Frame.excess_box₃ d', S.exc_K (e.fits t), S.exc_K (e.fits u), S.exc_K (e.fits t'), S.exc_K (e.fits u'), e.unit_eq t.1,
      e.unit_eq u.1, e.unit_eq t'.1, e.unit_eq u'.1, o, o']

end Surface.Ext

end SteinbergRankThree
