import Gln.GaussianModel.SteinbergRankThree.Surface.Jets

namespace SteinbergRankThree.Picard.Modules.Layers

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} (v : S.Var)
  {ι : Type} [Finite ι] {T : Frame Ω G P} {B C : Profile G} {A A' : Ω.Sub ι} {ε : ℝ}

noncomputable def layer (T : Frame Ω G P) (B C : Profile G) (u : G) (A : Ω.Sub ι) : Ω.Sub ι :=
  (T.K v.pt C).pow ι ⊔ v.act u A ⊓ (T.K v.pt B).pow ι

theorem rk_layer (a : v.dom T A) (l : B ≤ C) (u) : rk (layer v T B C u A) = rk ((T.K v.pt C).pow ι) + rk A * exc (T.K v.pt B) (T.K v.pt C) := by
  have o := (v.dom_act a u).2
  have k := T.K_anti v.pt l
  rw [layer, rk_layer_pow (Frame.off_indep_K _ _ o) (Frame.off_indep_K _ _ o) k, ← excess_of_ge₂ k, PartialRankEmbedding.rk_eq _ a.1, rk_pow]

theorem excess_layer₃ (a : v.dom T A) (b : v.dom T A') (l : B ≤ C) (u) :
    exc (layer v T B C u A) (layer v T B C u A') = exc A A' * exc (T.K v.pt B) (T.K v.pt C) := by
  have o ψ := Frame.off_indep_K v.pt ψ (v.dom_act a u).2
  have o' ψ := Frame.off_indep_K v.pt ψ (v.dom_act b u).2
  have k := T.K_anti v.pt l
  rw [layer, layer, exc_pow_sup_inf_pow (o _) (o _) (o' _) (o' _) k, ← excess_of_ge₂ k, PartialRankEmbedding.exc_apply_apply _ a.1 b.1]

variable (m : T ∈ v.frames)
include m

theorem rk_jets_inf (f : S.Fits T C) (a : v.dom T A) (l : B ≤ C) :
    rk (v.jets T C A ⊓ (T.K v.pt B).pow ι) = rk ((T.K v.pt C).pow ι) + rk A * exc (T.K v.pt B) (T.K v.pt C) := by
  have h := rk_sup_add_inf (v.jets T C A) ((T.K v.pt B).pow ι)
  rw [← v.jets_of_le m f a l, v.rk_jets m f a, v.rk_jets m (f.mono l) a] at h
  rw [S.excess_kernel_kernel f _ l]; linarith

theorem excess_jets_inf_eq_mul (f : S.Fits T C) (a : v.dom T A) (b : v.dom T A') (l : B ≤ C) :
    exc (v.jets T C A ⊓ (T.K v.pt B).pow ι) (v.jets T C A' ⊓ (T.K v.pt B).pow ι) = exc A A' * exc (T.K v.pt B) (T.K v.pt C) := by
  rw [excess_eq_rank_sub_rank_inf₂, ← inf_inf_distrib_right, ← v.jets_inf m f a b, rk_jets_inf v m f a l, rk_jets_inf v m f (Class.inf _ a b) l, excess_eq_rank_sub_rank_inf₂ A]; ring

theorem eventually_thin_excess_layer_le (a : v.dom T A) : ∀ ε > 0, ∀ᶠ α : Profile G in thin G, ∀ (u : G) (B C), S.Fits T C → B ≤ C → C ≤ B + α.about u →
    exc (layer v T B C u A) (v.jets T C A ⊓ (T.K v.pt B).pow ι) ≤ ε * exc (T.K v.pt B) (T.K v.pt C) := by
  refine v.dom_induction m (p := fun {ι} _ A => ∀ ε > 0, ∀ᶠ α : Profile G in thin G, ∀ (u : G) (B C), S.Fits T C → B ≤ C → C ≤ B + α.about u →
    exc (layer v T B C u A) (v.jets T C A ⊓ (T.K v.pt B).pow ι) ≤ ε * exc (T.K v.pt B) (T.K v.pt C)) a
    (fun Z A s ε p => ?_) (fun g A a h ε p => ?_) (fun A' b t h ε p => ?_)
  · obtain ⟨A', b, e, h⟩ := s.layers p
    filter_upwards [h] with α h u B C f l i
    have : layer v T B C u A' ≤ v.jets T C A ⊓ (T.K v.pt B).pow _ :=
      le_inf (v.jets_of_spans m f s ▸ sup_le le_sup_right (h u B C f i)) (sup_le (Lin.Sub.pow_mono (T.K_anti _ l)) inf_le_right)
    exact (excess_mono₃ le_rfl this).trans ((excess_layer₃ v s.dom b l u).trans_le (mul_le_mul_of_nonneg_right e (exc_nonneg ..)))
  · filter_upwards [h ε p] with α h u B C f l i
    refine le_trans ?_ (h u B C f l i)
    rw [layer, PHom.map_comap _ _ a.1, ← layer_pow_comap (Frame.off_indep_K _ _ (v.dom_act a u).2) (T.K_anti _ l), v.jets_comap m f a,
      inf_assoc, inf_of_le_right (a := T.space.pow _) (T.K_pow_le v.pt B)]
    grw [excess_inf_inf, excess_comap_le₄, excess_self₃, add_zero]
    exact excess_mono₃ le_rfl inf_le_left
  · obtain ⟨n, d⟩ := (Metric.tendsto_nhds.1 t (ε / 3) (by positivity)).exists
    filter_upwards [h n (ε / 3) (by positivity)] with α h u B C f l i
    have := exc_nonneg (T.K v.pt B) (T.K v.pt C)
    grw [excess_triangle₄ _ (layer v T B C u (A' n)), excess_triangle₄ (layer v T B C u (A' n)) (v.jets T C (A' n) ⊓ (T.K v.pt B).pow ι), h u B C f l i,
      excess_layer₃ v a (b n) l, excess_jets_inf_eq_mul v m f (b n) a l, excess_le_dist₂ A, excess_le_dist₂ (A' n), dist_comm A, d.le]
    linarith

theorem eventually_thin_excess_jets_le (a : v.dom T A) (p : 0 < ε) : ∀ᶠ α : Profile G in thin G, ∀ (u : G) (B C), S.Fits T C → B ≤ C → C ≤ B + α.about u →
    exc (v.jets T C A ⊓ (T.K v.pt B).pow ι) ((T.K v.pt C).pow ι ⊔ v.act u A) ≤ ε * exc (T.K v.pt B) (T.K v.pt C) := by
  filter_upwards [eventually_thin_excess_layer_le v m a ε p] with α h u B C f l i
  refine (excess_mono₃ le_rfl (show layer v T B C u A ≤ _ from sup_le_sup_left inf_le_left _)).trans (le_of_eq_of_le ?_ (h u B C f l i))
  rw [exc, exc, sup_comm, rk_layer v a l, rk_jets_inf v m f a l]

end SteinbergRankThree.Picard.Modules.Layers
