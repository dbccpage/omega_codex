import Gln.GaussianModel.SteinbergRankThree.Surface.Jets

namespace SteinbergRankThree.Surface.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Jets

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {ι : Type} [Finite ι] {S : Surface Ω G P}
  (v : S.Var) {T : Frame Ω G P} {D E : Profile G} {A B : Ω.Sub ι} {ε : ℝ}

omit [IsRich Ω] in
theorem excess_graded_sup_inf_eq_mul (e : S.Fits T E) (l : D ≤ E) (a : On T.sitesᶜ A) (b : On T.sitesᶜ B) :
    exc ((T.K v.pt E).pow ι ⊔ A ⊓ (T.K v.pt D).pow ι) ((T.K v.pt E).pow ι ⊔ B ⊓ (T.K v.pt D).pow ι) = exc A B * (T.unit * (E.area - D.area)) := by
  rw [exc_pow_sup_inf_pow (Frame.off_indep_K _ _ a) (Frame.off_indep_K _ _ a) (Frame.off_indep_K _ _ b) (Frame.off_indep_K _ _ b) (T.K_anti _ l),
    ← excess_of_ge₂ (T.K_anti _ l), S.excess_kernel_kernel e _ l]

variable (m : T ∈ v.frames)
include m

theorem rk_graded_jets (e : S.Fits T E) (l : D ≤ E) (a : v.dom T A) :
    rk (v.jets T E A ⊓ (T.K v.pt D).pow ι) = rk ((T.K v.pt E).pow ι) + rk A * (T.unit * (E.area - D.area)) := by
  have h := rk_sup_add_inf (v.jets T E A) ((T.K v.pt D).pow ι)
  rw [← v.jets_of_le m e a l, v.rk_jets m e a, v.rk_jets m (e.mono l) a] at h
  linarith

theorem excess_graded_jets_eq_mul (e : S.Fits T E) (l : D ≤ E) (a : v.dom T A) (b : v.dom T B) :
    exc (v.jets T E A ⊓ (T.K v.pt D).pow ι) (v.jets T E B ⊓ (T.K v.pt D).pow ι) = exc A B * (T.unit * (E.area - D.area)) := by
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, ← inf_inf_distrib_right, ← v.jets_inf m e a b, v.rk_graded_jets m e l a, v.rk_graded_jets m e l (Class.inf _ a b)]
  ring

theorem thin_graded_jets (a : v.dom T A) (p : 0 < ε) : ∀ᶠ α : Profile G in thin G, ∀ (u : G) (D E), S.Fits T E → D ≤ E → E ≤ D + α.about u →
    exc (v.jets T E A ⊓ (T.K v.pt D).pow ι) ((T.K v.pt E).pow ι ⊔ v.act u A ⊓ (T.K v.pt D).pow ι) ≤ ε * (T.unit * (E.area - D.area)) := by
  have pos {D E : Profile G} (l : D ≤ E) : 0 ≤ T.unit * (E.area - D.area) := mul_nonneg T.unit_pos.le (sub_nonneg.2 (Divisor.area_mono l))
  revert ε
  refine v.dom_induction m (p := fun {ι} _ A => ∀ {ε}, 0 < ε → ∀ᶠ α : Profile G in thin G, ∀ (u : G) (D E), S.Fits T E → D ≤ E → E ≤ D + α.about u →
    exc (v.jets T E A ⊓ (T.K v.pt D).pow ι) ((T.K v.pt E).pow ι ⊔ v.act u A ⊓ (T.K v.pt D).pow ι) ≤ ε * (T.unit * (E.area - D.area))) a
    (fun {ι} _ Z B s ε p => ?_) (fun {ι κ} _ _ f B b h ε p => ?_) fun B b t h ε p => ?_
  · obtain ⟨B', b, k, h⟩ := s.layers p
    filter_upwards [h] with α h u D E e l c
    have o := (v.dom_act s.dom u).2
    have i := T.K_anti v.pt l
    have r := rk_layer_pow (Frame.off_indep_K _ _ o) (Frame.off_indep_K _ _ o) i
    rw [← excess_of_ge₂ i, S.excess_kernel_kernel e _ l, PartialRankEmbedding.rk_eq _ s.dom.1, ← rk_pow, ← v.rk_graded_jets m e l s.dom] at r
    have := pos l
    grw [← k, ← (v.act u).exc_apply_apply s.dom.1 b.1, ← v.excess_graded_sup_inf_eq_mul e l o (v.dom_act b u).2, exc, r, sup_comm, ← exc]
    refine excess_mono₃ le_rfl (le_inf ?_ (sup_le (Lin.Sub.pow_mono i) inf_le_right))
    exact v.jets_of_spans m e s ▸ sup_le le_sup_right (h u D E e c)
  · filter_upwards [h p] with α h u D E e l c
    have i : v.jets T E (B.comap f) ⊓ (T.K v.pt D).pow κ ≤ (v.jets T E B ⊓ (T.K v.pt D).pow ι).comap f ⊓ (T.K v.pt D).pow κ := by
      rw [v.jets_comap m e b, Lin.Sub.comap_inf]
      exact le_inf (inf_le_inf inf_le_left (pow_le_comap ..)) inf_le_right
    grw [i, PHom.map_comap _ _ b.1, ← layer_pow_comap (Frame.off_indep_K _ _ (v.dom_act b u).2) (T.K_anti _ l), excess_inf_inf, excess_comap_le₄]
    simpa using h u D E e l c
  · have q : 0 < ε / 3 := by positivity
    obtain ⟨n, d⟩ := (Metric.tendsto_nhds.1 t _ q).exists
    filter_upwards [h n q] with α h u D E e l c
    grw [excess_triangle₄ _ (v.jets T E (B n) ⊓ (T.K v.pt D).pow ι), v.excess_graded_jets_eq_mul m e l a (b n),
      excess_triangle₄ (_ ⊓ _) ((T.K v.pt E).pow ι ⊔ v.act u (B n) ⊓ (T.K v.pt D).pow ι), h u D E e l c,
      v.excess_graded_sup_inf_eq_mul e l (v.dom_act (b n) u).2 (v.dom_act a u).2, (v.act u).exc_apply_apply (b n).1 a.1]
    rw [dist_eq_excess_add_excess] at d
    nlinarith [pos l]

end SteinbergRankThree.Surface.Var
